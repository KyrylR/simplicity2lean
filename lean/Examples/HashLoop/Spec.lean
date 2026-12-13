import Examples.Common
import Examples.HashLoop.Live
import Examples.HashLoop.Policy

open Simplicity Simplicity2Lean Examples.Common CoreJet

namespace Examples.HashLoop

/-! ### Compositional `for_while` specification

`HashLoop` has no witnesses or hidden branches. Describing each `for_while`
layer by the byte batch and stop flag it produces proves both `live` and (via
`wp_of_eval`) `certified` without arithmetic indexing. -/

local notation "ETerm" => Term ElementsJet
local notation "ev" => Simplicity.eval ElementsJet.jetSem
local notation "trOf" => evalTrace ElementsJet.jetSem

private abbrev Batch := Ctx8.Bytes × Bool

private def join (l r : Batch) : Batch :=
  cond l.2 l (l.1 ++ r.1, r.2)

private def enumerate : (d : Nat) → {C : Ty} →
    ((Ty.prod C (.word d)).Sem → Batch) → C.Sem → Batch
  | 0, _, f, c => join (f (c, .inl ())) (f (c, .inr ()))
  | d + 1, C, f, c =>
    enumerate d (C := C)
      (enumerate d (C := .prod C (.word d)) fun ((a, hi), lo) => f (a, hi, lo)) c

private def byte : (Ty.prod .unit (.word 3)).Sem → Batch := fun (_, w) =>
  let b := (Ty.wordEquiv 3).toFun w
  ([b], b == ~~~0#8)

private theorem order : enumerate 3 (C := .unit) byte () = (allBytes, true) := by
  decide +kernel

private def fw0T {A B C : Ty} (g : ETerm (.prod A (.prod C (.word 0))) (.sum B A)) :
    ETerm (.prod A C) (.sum B A) :=
  .comp (.pair (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injl .unit))) g) (.drop .iden))
    (.case (.injl (.take .iden))
      (.comp (.pair (.take .iden) (.pair (.drop .iden) (.injr .unit))) g))

private def adaptT {A B C : Ty} {n : Nat} (g : ETerm (.prod A (.prod C (.word (n + 1)))) B) :
    ETerm (.prod A (.prod (.prod C (.word n)) (.word n))) B :=
  .comp (.pair (.take .iden) (.pair (.drop (.take (.take .iden)))
    (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))) g

private def forWhile {A B : Ty} :
    (d : Nat) → {C : Ty} → ETerm (.prod A (.prod C (.word d))) (.sum B A) →
    ETerm (.prod A C) (.sum B A)
  | 0, _, g => fw0T g
  | d + 1, _, g => forWhile d (forWhile d (adaptT g))

private def bodyT : ETerm (.prod ctx8Ty (.prod .unit (.word 3))) (.sum (.word 8) ctx8Ty) :=
  .comp (.pair (.comp (.pair (.take .iden) (.drop (.drop .iden)))
      (.jet (.core (.sha256Ctx8Add .b1)))) .iden)
    (.comp (.pair (.comp (.drop (.drop (.drop .iden))) (.jet (.core (.scalar (.all .w8))))) .iden)
      (.case (.injr (.drop (.take .iden)))
        (.injl (.comp (.drop (.take .iden)) (.jet (.core .sha256Ctx8Finalize))))))

private def tailT : ETerm (.prod (.sum (.word 8) ctx8Ty) (.prod ctx8Ty .unit)) .unit :=
  .comp (.pair (.comp .unit (.word 8 expectedHash.toBitVec)) .iden)
    (.comp (.pair (.comp (.comp (.pair (.take .iden) (.comp (.drop (.take .iden))
        (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))))
      (.jet (.core .eq256))) (.jet (.core .verify))) .unit) (.drop .iden))

private def wrap {S X : Ty} (init : ETerm .unit S) (loop : ETerm (.prod S .unit) X)
    (tail : ETerm (.prod X (.prod S .unit)) .unit) : ETerm .unit .unit :=
  .comp (.pair (.comp .unit init) .iden)
    (.comp (.pair (.comp (.pair (.take .iden) .unit) loop) .iden) tail)

private def EvalLayer {C : Ty} (f : C.Sem → Batch)
    (t : ETerm (.prod ctx8Ty C) (.sum (.word 8) ctx8Ty)) : Prop :=
  ∀ (env : ElementsEnv) (c : C.Sem) (s s' : Ctx8State) (tr : ElementsTrace),
    s.Valid → ctx8Add s (f c).1 = some s' →
    ev env t (ctx8Encode s, c) =
      some (cond (f c).2 (.inl (ofHash256 (ctx8Finalize s'))) (.inr (ctx8Encode s'))) ∧
    ((f c).2 = true →
      ⟨.core .sha256Ctx8Finalize, ctx8Encode s', ofHash256 (ctx8Finalize s')⟩ ∈
        trOf env t (ctx8Encode s, c) tr)

private theorem ev_fw0 {C : Ty} {f : (Ty.prod C (.word 0)).Sem → Batch}
    {g : ETerm (.prod ctx8Ty (.prod C (.word 0))) (.sum (.word 8) ctx8Ty)}
    (h : EvalLayer f g) : EvalLayer (fun c => join (f (c, .inl ())) (f (c, .inr ()))) (fw0T g) := by
  intro env c s s' tr hs hadd
  dsimp only [join] at hadd ⊢
  cases hl : (f (c, .inl ())).2 with
  | true =>
    simp only [hl, cond_true] at hadd ⊢
    have ⟨e₁, f₁⟩ := h env (c, .inl ()) s s' tr hs hadd
    simp only [hl, cond_true] at e₁ f₁
    refine ⟨?_, fun _ => ?_⟩
    · simp only [fw0T, Simplicity.eval, Option.bind_some]; erw [e₁]; rfl
    · simp only [fw0T, evalTrace, Simplicity.eval, Option.bind_some]; erw [e₁]; exact f₁ trivial
  | false =>
    simp only [hl, cond_false, ctx8Add_append] at hadd ⊢
    obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hadd
    have ⟨e₁, _⟩ := h env (c, .inl ()) s s₁ tr hs h₁
    simp only [hl, cond_false] at e₁
    let tr₁ := trOf env g (ctx8Encode s, (c, .inl ())) tr
    have ⟨e₂, f₂⟩ := h env (c, .inr ()) s₁ s' tr₁ (ctx8Add_valid hs h₁) h₂
    refine ⟨?_, fun hlast => ?_⟩
    · simp only [fw0T, Simplicity.eval, Option.bind_some]; erw [e₁]; exact e₂
    · simp only [fw0T, evalTrace, Simplicity.eval, Option.bind_some]; erw [e₁]; exact f₂ hlast

private theorem ev_forWhile : ∀ {d : Nat} {C : Ty} {f : (Ty.prod C (.word d)).Sem → Batch}
    {g : ETerm (.prod ctx8Ty (.prod C (.word d))) (.sum (.word 8) ctx8Ty)},
    EvalLayer f g → EvalLayer (enumerate d f) (forWhile d g)
  | 0, _, _, _, h => ev_fw0 h
  | d + 1, C, f, g, h =>
    ev_forWhile (d := d) (C := C)
      (ev_forWhile (d := d) (C := .prod C (.word d))
        (f := fun ((a, hi), lo) => f (a, hi, lo)) (g := adaptT g)
        fun env ⟨⟨a, hi⟩, lo⟩ s s' tr hs hadd => h env (a, hi, lo) s s' tr hs hadd)

private theorem ev_body : EvalLayer byte bodyT := by
  intro env ⟨(), w⟩ s s' tr hs hadd
  have hadd' : ElementsJet.jetSem.sem (.core (.sha256Ctx8Add .b1)) env (ctx8Encode s, w) =
      some (ctx8Encode s') := by
    change ((ctx8Decode (ctx8Encode s)).bind fun t => ctx8Add t (Ctx8.wordBytes 0 w)).map ctx8Encode = _
    rw [ctx8Decode_encode s hs, Option.bind_some]; exact congrArg (Option.map ctx8Encode) hadd
  have hall : ElementsJet.jetSem.sem (.core (.scalar (.all .w8))) env w =
      some (ofBit ((Ty.wordEquiv 3).toFun w == ~~~0#8)) := rfl
  have hfin : ElementsJet.jetSem.sem (.core .sha256Ctx8Finalize) env (ctx8Encode s') =
      some (ofHash256 (ctx8Finalize s')) := by
    change (ctx8Decode (ctx8Encode s')).map _ = _
    rw [ctx8Decode_encode s' (ctx8Add_valid hs hadd)]; rfl
  dsimp only [byte]
  cases hb : ((Ty.wordEquiv 3).toFun w == ~~~0#8) with
  | true =>
    rw [hb] at hall
    refine ⟨?_, fun _ => ?_⟩
    · simp only [bodyT, Simplicity.eval, Option.bind_some]; erw [hadd']; simp only [Option.bind_some]
      erw [hall]; simp only [Option.bind_some, ofBit, Simplicity.eval]; erw [hfin]; rfl
    · simp only [bodyT, evalTrace, Simplicity.eval, Option.bind_some]; erw [hadd']; simp only [Option.bind_some]
      erw [hall]; simp only [Option.bind_some, ofBit, Simplicity.eval, evalTrace]; erw [hfin]; exact List.mem_cons_self
  | false =>
    rw [hb] at hall
    exact ⟨by simp only [bodyT, Simplicity.eval, Option.bind_some]; erw [hadd']; simp only [Option.bind_some]; erw [hall]; rfl,
      fun h => nomatch h⟩

/-- The only computation left to the kernel: SHA-256 of the 256 counter bytes. -/
theorem hash_all : SHA256.hashBytes allBytes = expectedHash := by decide +kernel

private theorem eval_shape {S X : Ty} {env : ElementsEnv} {s : S.Sem} {x : X.Sem}
    {init : ETerm .unit S} {loop : ETerm (.prod S .unit) X} {tail : ETerm (.prod X (.prod S .unit)) .unit}
    (hi : ev env init () = some s) (hl : ev env loop (s, ()) = some x) (ht : ev env tail (x, (s, ())) = some ()) :
    ev env (wrap init loop tail) () = some () ∧
    trOf env loop (s, ()) (trOf env init () []) ⊆ trOf env (wrap init loop tail) () [] := by
  simp only [wrap, Simplicity.eval, evalTrace, Option.bind_some, hi, hl, ht]
  exact ⟨trivial, evalTrace_subset⟩

private theorem eval_prog (env : ElementsEnv) :
    ev env (prog ⟨⟩) () = some () ∧ Policy env (trOf env (prog ⟨⟩) () []) := by
  have hlen : allBytes.length < 2 ^ 61 := by
    rw [allBytes, List.length_map, List.length_range]; decide
  let s := allBytes.foldl Ctx8State.push ctx8Init
  have hadd : ctx8Add ctx8Init allBytes = some s := by
    rw [ctx8Add, if_pos (by simpa [ctx8Init] using hlen)]
  have hfin : ctx8Finalize s = expectedHash := by
    have h := ctx8Finalize_hashBytes allBytes hlen
    rw [hadd, Option.map_some, hash_all] at h
    exact Option.some.inj h
  have ⟨hev, hf⟩ := ev_forWhile ev_body env () ctx8Init s (trOf env (.jet (.core .sha256Ctx8Init)) () [])
    ⟨rfl, by decide⟩ (by rw [order]; exact hadd)
  rw [order, hfin] at hev hf
  dsimp only [cond] at hev
  have htail : ev env tailT (.inl (ofHash256 expectedHash), (ctx8Encode ctx8Init, ())) = some () := by
    simp only [tailT, Simplicity.eval, Option.bind_some]
    erw [show ElementsJet.jetSem.sem (.core .eq256) env
        (ofHash256 expectedHash, ofHash256 expectedHash) = some (ofBit true) by
      change some (ofBit (decide (toHash256 (ofHash256 expectedHash) = toHash256 (ofHash256 expectedHash)))) = _
      rw [decide_eq_true rfl]]
    rfl
  have ⟨he, hsub⟩ := eval_shape (init := .jet (.core .sha256Ctx8Init))
    (loop := forWhile 3 bodyT) (tail := tailT) (s := ctx8Encode ctx8Init) rfl hev htail
  rw [show prog ⟨⟩ = wrap (.jet (.core .sha256Ctx8Init)) (forWhile 3 bodyT) tailT from rfl]
  exact ⟨he, hash_all, ctx8Encode s, hsub (hf rfl)⟩

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun env _ _ =>
    let ⟨he, hp⟩ := eval_prog env
    wp_of_eval (t := prog ⟨⟩) (by decide) (prog_agree ⟨⟩) he hp

theorem sound : ElementsSound cmr skel Policy :=
  elements_certified_sound certified

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, ⟨⟩, testEnv_wf cmr, rfl, prog_agree ⟨⟩, (eval_prog _).1⟩

end Examples.HashLoop
