import Examples.Common
import Examples.HashLoop.Live
import Examples.HashLoop.Policy

open Simplicity Simplicity2Lean Examples.Common CoreJet

namespace Examples.HashLoop

/-! ### Compositional `for_while` specification

The extracted `HashLoop` skeleton contains no `.witness` or `.hidden` nodes.
Describing each `for_while` layer by the byte batch and stop flag it produces proves
both `live` and (via `wp_of_eval`) `certified` without arithmetic indexing. -/

private abbrev ETerm := Term ElementsJet
private abbrev ev := Simplicity.eval ElementsJet.jetSem
private abbrev trOf := evalTrace ElementsJet.jetSem

/-- Bytes accumulated by a `for_while` slice together with a stop flag (`true` once
the body hits `0xff#8`, finalizes, and short-circuits remaining iterations). -/
private abbrev Batch := Ctx8.Bytes × Bool
private def join (l r : Batch) : Batch := cond l.2 l (l.1 ++ r.1, r.2)
private def enumerate : (d : Nat) → {C : Ty} →
    ((Ty.prod C (.word d)).Sem → Batch) → C.Sem → Batch
  | 0, _, f, c => join (f (c, .inl ())) (f (c, .inr ()))
  | d + 1, C, f, c => enumerate d (C := C)
      (enumerate d (C := .prod C (.word d)) fun ((a, hi), lo) => f (a, hi, lo)) c
private def byte : (Ty.prod .unit (.word 3)).Sem → Batch
  | (_, w) => let b := (Ty.wordEquiv 3).toFun w; ([b], b == 0xff#8)
private theorem order : enumerate 3 (C := .unit) byte () = (allBytes, true) := by decide +kernel

private abbrev letT {A B C} (e : ETerm A B) (k : ETerm (.prod B A) C) := Term.comp (e.pair .iden) k
private def fw0T {A B C : Ty} (g : ETerm (.prod A (.prod C (.word 0))) (.sum B A)) :
    ETerm (.prod A C) (.sum B A) :=
  let call (b : ETerm _ (.word 0)) := .comp (.pair (.take .iden) (.pair (.drop .iden) b)) g
  .comp (.pair (call (.injl .unit)) (.drop .iden)) (.case (.injl (.take .iden)) (call (.injr .unit)))
/-- Pass the nested loops' high and low counter halves to `g` as one word. -/
private def adaptT {A B C : Ty} {n : Nat} (g : ETerm (.prod A (.prod C (.word (n + 1)))) B) :
    ETerm (.prod A (.prod (.prod C (.word n)) (.word n))) B :=
  .comp (.pair (.take .iden) (.pair (.drop (.take (.take .iden)))
    (.pair (.drop (.take (.drop .iden))) (.drop (.drop .iden))))) g
private def forWhile {A B : Ty} : (d : Nat) → {C : Ty} →
    ETerm (.prod A (.prod C (.word d))) (.sum B A) → ETerm (.prod A C) (.sum B A)
  | 0, _, g => fw0T g
  | d + 1, _, g => forWhile d (forWhile d (adaptT g))
private def bodyT : ETerm (.prod ctx8Ty (.prod .unit (.word 3))) (.sum (.word 8) ctx8Ty) :=
  letT (.comp (.pair (.take .iden) (.drop (.drop .iden))) (.jet (.core (.sha256Ctx8Add .b1)))) <|
  letT (.comp (.drop (.drop (.drop .iden))) (.jet (.core (.scalar (.all .w8))))) <|
  .case (.injr (.drop (.take .iden)))
    (.injl (.comp (.drop (.take .iden)) (.jet (.core .sha256Ctx8Finalize))))
/-- Unwrap the finalized digest from the loop result and assert equality with `expectedHash`. -/
private def tailT : ETerm (.prod (.sum (.word 8) ctx8Ty) (.prod ctx8Ty .unit)) .unit :=
  letT (.comp .unit (.word 8 expectedHash.toBitVec)) <|
  .comp (.pair (.comp (.comp (.pair (.take .iden) (.comp (.drop (.take .iden))
      (.comp (.pair .iden .unit) (.case (.take .iden) (.fail .zero .zero)))))
    (.jet (.core .eq256))) (.jet (.core .verify))) .unit) (.drop .iden)
private def wrap {S X : Ty} (init : ETerm .unit S) (loop : ETerm (.prod S .unit) X)
    (tail : ETerm (.prod X (.prod S .unit)) .unit) : ETerm .unit .unit :=
  letT (.comp .unit init) (letT (.comp (.pair (.take .iden) .unit) loop) tail)

/-- Big-step evaluation relation tracking result value and a predicate on the accumulated trace. -/
private abbrev Runs {A B : Ty} (env : ElementsEnv) (t : ETerm A B) (x : A.Sem) (tr : ElementsTrace)
    (y : B.Sem) (P : ElementsTrace → Prop) : Prop := ev env t x = some y ∧ P (trOf env t x tr)
private theorem Runs.bind {A B C D env tr P} {t : ETerm A B} {r : ETerm A C}
    {k : ETerm (.prod B C) D} {x y u z}
    (ht : ev env t x = some y) (hr : Runs env r x (trOf env t x tr) u (· = trOf env t x tr))
    (hk : Runs env k (y, u) (trOf env t x tr) z P) : Runs env (.comp (.pair t r) k) x tr z P := by
  dsimp only [Runs, ev, trOf] at ht hr ⊢
  have hp : Simplicity.eval ElementsJet.jetSem env (.pair t r) x = some (y, u) := by
    change (Simplicity.eval _ env t x).bind _ = _; rw [ht, Option.bind_some, hr.1]; rfl
  exact ⟨by change (Simplicity.eval _ env (.pair t r) x).bind _ = _; rw [hp]; exact hk.1,
         by rw [evalTrace, hp, evalTrace, ht, hr.2]; exact hk.2⟩
private theorem Runs.injl_jet {A B C env tr} {j : ElementsJet A B} {x y}
    (h : ElementsJet.jetSem.sem j env x = some y) :
    Runs env (.injl (C := C) (.jet j)) x tr (.inl y) (⟨j, x, y⟩ ∈ ·) :=
  ⟨by change (ElementsJet.jetSem.sem j env x).bind _ = _; rw [h]; rfl,
   by change _ ∈ evalTrace ElementsJet.jetSem env (.jet j) x tr; rw [evalTrace, h]; exact .head _⟩

private def EvalLayer {C : Ty} (f : C.Sem → Batch)
    (t : ETerm (.prod ctx8Ty C) (.sum (.word 8) ctx8Ty)) : Prop :=
  ∀ env c s s' tr, s.Valid → ctx8Add s (f c).1 = some s' → s'.Valid ∧
    Runs env t (ctx8Encode s, c) tr
      (cond (f c).2 (.inl (ofHash256 (ctx8Finalize s'))) (.inr (ctx8Encode s')))
      fun tr' => cond (f c).2
        (⟨.core .sha256Ctx8Finalize, ctx8Encode s', ofHash256 (ctx8Finalize s')⟩ ∈ tr') True

private theorem ev_fw0 {C : Ty} {f : (Ty.prod C (.word 0)).Sem → Batch}
    {g : ETerm (.prod ctx8Ty (.prod C (.word 0))) (.sum (.word 8) ctx8Ty)}
    (h : EvalLayer f g) : EvalLayer (fun c => join (f (c, .inl ())) (f (c, .inr ()))) (fw0T g) := by
  intro env c s s' tr hs hadd; dsimp only [join] at hadd ⊢
  cases hl : (f (c, .inl ())).2 with
  | true =>
    simp only [hl, cond_true] at hadd ⊢
    have ⟨hs', e₁, f₁⟩ := h env (c, .inl ()) s s' tr hs hadd
    simp only [hl, cond_true] at e₁ f₁
    exact ⟨hs', Runs.bind e₁ ⟨rfl, rfl⟩ ⟨rfl, f₁⟩⟩
  | false =>
    simp only [hl, cond_false, ctx8Add_append] at hadd ⊢
    obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hadd
    have ⟨hs₁, e₁, _⟩ := h env (c, .inl ()) s s₁ tr hs h₁; simp only [hl, cond_false] at e₁
    exact (h env (c, .inr ()) s₁ s' _ hs₁ h₂).imp_right (Runs.bind e₁ ⟨rfl, rfl⟩)

private theorem ev_forWhile : ∀ {d : Nat} {C : Ty} {f : (Ty.prod C (.word d)).Sem → Batch}
    {g : ETerm (.prod ctx8Ty (.prod C (.word d))) (.sum (.word 8) ctx8Ty)},
    EvalLayer f g → EvalLayer (enumerate d f) (forWhile d g)
  | 0, _, _, _, h => ev_fw0 h
  | d + 1, C, f, g, h => ev_forWhile (d := d) (C := C)
      (ev_forWhile (d := d) (C := .prod C (.word d)) (f := fun ((a, hi), lo) => f (a, hi, lo))
        (g := adaptT g) fun env ⟨⟨a, hi⟩, lo⟩ => h env (a, hi, lo))

private theorem ev_body : EvalLayer byte bodyT := by
  intro env ⟨(), w⟩ s s' tr hs hadd
  have hs' : s'.Valid := by
    change (if s.bytes + 1 < 2 ^ 61 then some (s.push _) else none) = _ at hadd
    split at hadd; · next hlt =>
      cases Option.some.inj hadd; have := hs.1; unfold Ctx8State.push; split
      · exact ⟨by simp only [List.length_nil]; omega, hlt⟩
      · exact ⟨by simp only [List.length_append, List.length_singleton]; omega, hlt⟩
    · cases hadd
  have hadd' : ev env (.jet (.core (.sha256Ctx8Add .b1))) (ctx8Encode s, w) = some (ctx8Encode s') :=
    (congrArg (fun o => (o.bind fun t => ctx8Add t (Ctx8.wordBytes 0 w)).map ctx8Encode)
      (ctx8Decode_encode s hs)).trans (congrArg (Option.map ctx8Encode) hadd)
  dsimp only [byte]; refine ⟨hs', Runs.bind hadd' ⟨rfl, rfl⟩
    (Runs.bind (y := ofBit ((Ty.wordEquiv 3).toFun w == 0xff#8)) rfl ⟨rfl, rfl⟩ ?_)⟩
  cases ((Ty.wordEquiv 3).toFun w == 0xff#8) with
  | true => exact Runs.injl_jet (j := .core .sha256Ctx8Finalize) (C := ctx8Ty) <|
      congrArg (Option.map (ofHash256 ∘ ctx8Finalize)) (ctx8Decode_encode s' hs')
  | false => exact ⟨rfl, trivial⟩

/-- SHA-256 of the 256 counter bytes `0x00..0xff`, checked by the kernel. -/
theorem hash_all : SHA256.hashBytes allBytes = expectedHash := by decide +kernel

private theorem eval_shape {S X env s x} {init : ETerm .unit S} {loop : ETerm (.prod S .unit) X}
    {tail : ETerm (.prod X (.prod S .unit)) .unit}
    (hi : ev env init () = some s) (hl : ev env loop (s, ()) = some x)
    (ht : ev env tail (x, (s, ())) = some ()) :
    Runs env (wrap init loop tail) () [] () (trOf env loop (s, ()) (trOf env init () []) ⊆ ·) :=
  Runs.bind hi ⟨rfl, rfl⟩ (Runs.bind hl ⟨rfl, rfl⟩ ⟨ht, evalTrace_subset⟩)

private theorem eval_prog (env : ElementsEnv) :
    ev env (prog ⟨⟩) () = some () ∧ Policy env (trOf env (prog ⟨⟩) () []) := by
  have hlen : allBytes.length < 2 ^ 61 :=
    ((List.length_map _).trans List.length_range).symm ▸ (by decide : 256 < 2 ^ 61)
  let s := allBytes.foldl Ctx8State.push ctx8Init
  have hadd : ctx8Add ctx8Init allBytes = some s := if_pos (by simpa [ctx8Init] using hlen)
  have hfin : ctx8Finalize s = expectedHash :=
    Option.some.inj (by simpa [hadd, hash_all] using ctx8Finalize_hashBytes allBytes hlen)
  let init : ETerm .unit ctx8Ty := .jet (.core .sha256Ctx8Init); let exp := ofHash256 expectedHash
  have ⟨_, hev, hf⟩ := ev_forWhile ev_body env () ctx8Init s (trOf env init () [])
    ⟨rfl, by decide⟩ (by rw [order]; exact hadd)
  rw [order, hfin] at hev hf; dsimp only [cond] at hev hf
  have htail : ev env tailT (.inl exp, (ctx8Encode ctx8Init, ())) = some () :=
    (Runs.bind (tr := []) (P := fun _ => True) rfl ⟨rfl, rfl⟩ <| Runs.bind (by
      exact congrArg (fun b => (some (ofBit b)).bind (ev env (.jet (.core .verify))))
        (decide_eq_true (rfl : toHash256 exp = toHash256 exp))) ⟨rfl, rfl⟩ ⟨rfl, trivial⟩).1
  have ⟨he, hsub⟩ := eval_shape (init := init) rfl hev htail
  rw [show prog ⟨⟩ = wrap init (forWhile 3 bodyT) tailT from rfl]
  exact ⟨he, hash_all, ctx8Encode s, hsub hf⟩

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun env _ _ =>
    (eval_prog env).elim (wp_of_eval (t := prog ⟨⟩) (by decide) (prog_agree ⟨⟩))

theorem sound : ElementsSound cmr skel Policy := elements_certified_sound certified

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, ⟨⟩, testEnv_wf cmr, rfl, prog_agree ⟨⟩, (eval_prog _).1⟩

end Examples.HashLoop
