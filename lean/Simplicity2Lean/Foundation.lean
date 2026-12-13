import Simplicity2Lean.Elements

open Simplicity Simplicity2Lean CoreJet

namespace Simplicity2Lean

section
variable {env : ElementsEnv} {tr : ElementsTrace} {Q : UVal → ElementsTrace → Prop}

/-- A successful BIP-340 verification records a valid signature in the trace. -/
theorem wp_verify {pk : BitVec 256} {sig : UVal}
    (next : ∀ tr', SignedBy pk.toNat env tr' → Q .unit tr') :
    wp ElementsJet.jetSem env (.jet (.core (.curve .bip0340Verify))) Q
      (.pair (.pair (toU_word 8 pk) (toU (ofHash256 env.sigAllHash))) sig) tr := by
  rintro ⟨⟨key, msg⟩, r, s⟩ ⟨⟩ h he
  obtain ⟨hk, hm⟩ := UVal.pair.inj (UVal.pair.inj h).1

  have key_eq : toU key = toU (SecpJet.write pk.toNat) := by
    dsimp only [SecpJet.write]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact hk
  cases toU_inj key_eq
  cases toU_inj hm

  change CurveJet.verify (Secp.bip0340Verify _ _ (SecpJet.read r) (SecpJet.read s)) = some () at he
  dsimp only [CurveJet.verify, SecpJet.read, SecpJet.write, ofHash256] at he
  simp only [Bijection.right_inv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pk.isLt] at he

  split at he
  next valid => exact next _ ⟨r, s, List.mem_cons_self, valid⟩
  · contradiction

/-- Both direct verification and SimplicityHL's `checksig` reduce to the same call on any preceding trace. -/
theorem jet_signed {pk : BitVec 256} {sig : UVal} {P : (Ty.prod geTy geTy).Sem → Ty.unit.Sem → Prop}
    (next : ∀ a, let call : JetCall ElementsJet := ⟨.core (.curve .bip0340Verify), a, ()⟩
      (∀ tr, SignedBy pk.toNat env (call :: tr)) → P a ()) :
    ∀ a b, toU a = .pair (.pair (toU_word 8 pk) (toU (ofHash256 env.sigAllHash))) sig →
      ElementsJet.jetSem.sem (.core (.curve .bip0340Verify)) env a = some b → P a b :=
  fun a b h he => next a fun _ =>
    wp_verify (Q := fun _ => SignedBy pk.toNat env) (fun _ signed => signed) a b h he

theorem wp_verify_bit : ∀ {b : Bool}, (∀ tr', tr ⊆ tr' → b = true → Q .unit tr') →
    wp ElementsJet.jetSem env (.jet (.core .verify)) Q (toU (ofBit b)) tr
  | false, _ => jet_wp_elim fun _ hv => nomatch hv
  | true, next => jet_wp_elim fun _ _ => next _ (List.subset_cons_self _ _) rfl

theorem wp_assert {A : Ty} (j : CoreJet A (.word 0)) (a : A.Sem) (b : Bool)
    (h : j.eval a = some (ofBit b)) (next : ∀ tr', tr ⊆ tr' → b = true → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core j)) (.jet (.core .verify))) Q (toU a) tr :=
  jet_wp_val h (wp_verify_bit fun tr' sub => next tr' ((List.subset_cons_self _ _).trans sub))

theorem wp_eq (w : BitWidth) {x y : BitVec (2 ^ w.exp)}
    (next : ∀ tr', tr ⊆ tr' → x = y → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.eq w)))) (.jet (.core .verify)))
      Q (.pair (toU (w.write x)) (toU (w.write y))) tr :=
  wp_assert (.scalar (.eq w)) (w.write x, w.write y) (x == y) (by
    dsimp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write]
    simp only [Bijection.right_inv]) fun tr' sub h => next tr' sub (eq_of_beq h)

theorem wp_le (w : WordWidth) {x y : BitVec (2 ^ w.bit.exp)}
    (next : ∀ tr', x.toNat ≤ y.toNat → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core (.scalar (.le w)))) (.jet (.core .verify)))
      Q (.pair (toU (w.bit.write x)) (toU (w.bit.write y))) tr :=
  wp_assert (.scalar (.le w)) (w.bit.write x, w.bit.write y) (decide (x.toNat ≤ y.toNat)) (by
    dsimp only [CoreJet.eval, WordJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write]
    simp only [Bijection.right_inv]) fun tr' _ h => next tr' (of_decide_eq_true h)

theorem wp_eq256 {x y : Hash256} (next : ∀ tr', x = y → Q .unit tr') :
    wp ElementsJet.jetSem env (.comp (.jet (.core .eq256)) (.jet (.core .verify)))
      Q (.pair (toU (ofHash256 x)) (toU (ofHash256 y))) tr :=
  wp_assert .eq256 (ofHash256 x, ofHash256 y) (decide (x = y)) (by
    dsimp only [CoreJet.eval, toHash256, ofHash256]
    simp only [Bijection.right_inv, Hash256.ofBitVec_toBitVec])
    fun tr' _ h => next tr' (of_decide_eq_true h)

end

theorem jet_wp_map {α : Type} {B : Ty} {o : Option α} {f : α → B.Sem}
    {Q : Ty.unit.Sem → B.Sem → Prop} (h : ∀ x, o = some x → Q () (f x)) :
    ∀ a b, toU (A := .unit) a = .unit → o.map f = some b → Q a b :=
  fun () _ _ hm =>
    let ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp hm
    e ▸ h x hx

theorem jet_wp_word_unary {env : ElementsEnv} {w : BitWidth} {B : Ty} {op : WordJet w .unary B}
    {x : BitVec (2 ^ w.exp)} {Q : w.word.Sem → B.Sem → Prop}
    (next : Q (w.write x) (op.eval false (x, 0, 0, 0))) :
    ∀ a b, toU a = toU (w.write x) →
      ElementsJet.jetSem.sem (.core (.scalar op)) env a = some b → Q a b :=
  jet_wp_val (by
    change CoreJet.eval (.scalar op) (w.write x) = some _
    dsimp only [CoreJet.eval, Inputs.unpack, BitWidth.read, BitWidth.write]
    simp only [Bijection.right_inv]) next

theorem jet_lookup {α : Type} {A B : Ty} {g : A.Sem → Option (Tx.opt B).Sem} {a : A.Sem}
    {f : α → B.Sem} {o : Option α} {x : α} {Q : A.Sem → (Tx.opt B).Sem → Prop}
    (hj : g a = some (Tx.optional f o)) (ho : o = some x) (next : Q a (.inr (f x))) :
    ∀ a' b, toU a' = toU a → g a' = some b → Q a' b :=
  jet_wp_val (hj.trans (by
    rw [ho]
    rfl)) next

end Simplicity2Lean
