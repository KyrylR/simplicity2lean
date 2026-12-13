import SimplicityCore.Spec.Jets.Elements

open Simplicity

namespace Simplicity2Lean

/-- A commitment tree with types and witness values erased. -/
inductive Skel (J : Ty → Ty → Type) where
  | iden | unit | witness
  | injl (t : Skel J) | injr (t : Skel J) | take (t : Skel J) | drop (t : Skel J)
  | comp (s t : Skel J) | case (s t : Skel J) | pair (s t : Skel J)
  | fail (h₁ h₂ : Hash256) | hidden (h : Hash256)
  | word (n : Nat) (w : BitVec (2 ^ n))
  | jet {A B : Ty} (j : J A B)

variable {J : Ty → Ty → Type}

def Skel.cmr (jr : Merkle.JetRoot J) : Skel J → Hash256
  | .iden => Merkle.cmrIden | .unit => Merkle.cmrUnit | .witness => Merkle.cmrWitness
  | .injl t => Merkle.cmrInjl (t.cmr jr) | .injr t => Merkle.cmrInjr (t.cmr jr)
  | .take t => Merkle.cmrTake (t.cmr jr) | .drop t => Merkle.cmrDrop (t.cmr jr)
  | .comp s t => Merkle.cmrComp (s.cmr jr) (t.cmr jr)
  | .case s t => Merkle.cmrCase (s.cmr jr) (t.cmr jr)
  | .pair s t => Merkle.cmrPair (s.cmr jr) (t.cmr jr)
  | .fail h₁ h₂ => Merkle.cmrFail h₁ h₂ | .hidden h => h
  | .word n w => Merkle.wordCmr n w | .jet j => jr.cmr j

/-- Structural agreement between an erased skeleton `k` and a typed term `t`.
Combinators match node-for-node, `case` matches an assertion whose pruned branch shares its commitment, and `hidden h` matches any subtree with commitment `h`. -/
inductive Agree (jr : Merkle.JetRoot J) : Skel J → {A B : Ty} → Term J A B → Prop where
  | iden {A} : Agree jr .iden (.iden (A := A))
  | comp {A B C l r} {s : Term J A B} {t : Term J B C} :
      Agree jr l s → Agree jr r t → Agree jr (.comp l r) (.comp s t)
  | unit {A} : Agree jr .unit (.unit (A := A))
  | injl {A B C k} {t : Term J A B} : Agree jr k t → Agree jr (.injl k) (.injl (C := C) t)
  | injr {A B C k} {t : Term J A C} : Agree jr k t → Agree jr (.injr k) (.injr (B := B) t)
  | case {A B C D l r} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      Agree jr l s → Agree jr r t → Agree jr (.case l r) (.case s t)
  | pair {A B C l r} {s : Term J A B} {t : Term J A C} :
      Agree jr l s → Agree jr r t → Agree jr (.pair l r) (.pair s t)
  | take {A B C k} {t : Term J A C} : Agree jr k t → Agree jr (.take k) (.take (B := B) t)
  | drop {A B C k} {t : Term J B C} : Agree jr k t → Agree jr (.drop k) (.drop (A := A) t)
  | case_assertl {A B C D l r} {s : Term J (.prod A C) D} {h} :
      Agree jr l s → r.cmr jr = h → Agree jr (.case l r) (.assertl (B := B) s h)
  | case_assertr {A B C D l r} {t : Term J (.prod B C) D} {h} :
      l.cmr jr = h → Agree jr r t → Agree jr (.case l r) (.assertr (A := A) h t)
  | fail {A B h₁ h₂} : Agree jr (.fail h₁ h₂) (.fail (A := A) (B := B) h₁ h₂)
  | witness {A} {B : Ty} {b : B.Sem} : Agree jr .witness (.witness (A := A) b)
  | word {n w} : Agree jr (.word n w) (.word n w)
  | jet {A B} {j : J A B} : Agree jr (.jet j) (.jet j)
  | hidden {A B} {t : Term J A B} {h} : Merkle.cmr jr t = h → Agree jr (.hidden h) t

/-- A single successful jet invocation executed during evaluation. -/
structure JetCall (J : Ty → Ty → Type) where
  {A B : Ty}
  jet : J A B
  arg : A.Sem
  res : B.Sem

variable {Env : Type}

/-- Collect successful jet invocations along an evaluation of `t` on `x` in reverse execution order, including successful prefixes of failed runs. -/
def evalTrace (js : JetSem J Env) (env : Env) :
    {A B : Ty} → Term J A B → A.Sem → List (JetCall J) → List (JetCall J)
  | _, _, .iden, _, tr => tr
  | _, _, .unit, _, tr => tr
  | _, _, .fail _ _, _, tr => tr
  | _, _, .witness _, _, tr => tr
  | _, _, .word _ _, _, tr => tr
  | _, _, .injl t, x, tr => evalTrace js env t x tr
  | _, _, .injr t, x, tr => evalTrace js env t x tr
  | _, _, .take t, (a, _), tr => evalTrace js env t a tr
  | _, _, .drop t, (_, b), tr => evalTrace js env t b tr
  | _, _, .case s _, (.inl a, c), tr => evalTrace js env s (a, c) tr
  | _, _, .case _ t, (.inr b, c), tr => evalTrace js env t (b, c) tr
  | _, _, .assertl s _, (.inl a, c), tr => evalTrace js env s (a, c) tr
  | _, _, .assertl _ _, (.inr _, _), tr => tr
  | _, _, .assertr _ _, (.inl _, _), tr => tr
  | _, _, .assertr _ t, (.inr b, c), tr => evalTrace js env t (b, c) tr
  | _, _, .comp s t, x, tr =>
    let tr₁ := evalTrace js env s x tr
    match eval js env s x with | some y => evalTrace js env t y tr₁ | none => tr₁
  | _, _, .pair s t, x, tr =>
    let tr₁ := evalTrace js env s x tr
    match eval js env s x with | some _ => evalTrace js env t x tr₁ | none => tr₁
  | _, _, .disconnect s t, x, tr =>
    let arg := ((Ty.wordEquiv 8).invFun (Merkle.cmr js.toJetRoot t).toBitVec, x)
    let tr₁ := evalTrace js env s arg tr
    match eval js env s arg with | some (_, mid) => evalTrace js env t mid tr₁ | none => tr₁
  | _, _, .jet j, x, tr =>
    match js.sem j env x with | some y => ⟨j, x, y⟩ :: tr | none => tr

/-- One step of the commitment computation.
Only the left child of a disconnect is committed, and assertions use the same head as `case`. -/
inductive CmrHead (Jet : Type) where
  | iden | unit | witness
  | injl (h : Hash256) | injr (h : Hash256) | take (h : Hash256) | drop (h : Hash256)
  | disconnect (h : Hash256)
  | comp (l r : Hash256) | case (l r : Hash256) | pair (l r : Hash256) | fail (h₁ h₂ : Hash256)
  | word (n : Nat) (w : BitVec (2 ^ n))
  | jet (j : Jet)
  deriving DecidableEq

def CmrHead.hash (jr : Merkle.JetRoot J) : CmrHead (Σ A B, J A B) → Hash256
  | .iden => Merkle.cmrIden | .unit => Merkle.cmrUnit | .witness => Merkle.cmrWitness
  | .injl h => Merkle.cmrInjl h | .injr h => Merkle.cmrInjr h
  | .take h => Merkle.cmrTake h | .drop h => Merkle.cmrDrop h
  | .disconnect h => Merkle.cmrDisconnect h
  | .comp l r => Merkle.cmrComp l r | .case l r => Merkle.cmrCase l r
  | .pair l r => Merkle.cmrPair l r | .fail h₁ h₂ => Merkle.cmrFail h₁ h₂
  | .word n w => Merkle.wordCmr n w | .jet ⟨_, _, j⟩ => jr.cmr j

/-- Leaves distinguished by `JetInjective` for jets and by computation for the fixed `iden`, `unit`, and `witness` commitments. -/
def CmrHead.isJetOrConstLeaf {Jet : Type} : CmrHead Jet → Bool
  | .iden | .unit | .witness | .jet _ => true
  | _ => false

def head (jr : Merkle.JetRoot J) : {A B : Ty} → Term J A B → CmrHead (Σ A B, J A B)
  | _, _, .iden => .iden | _, _, .unit => .unit | _, _, .witness _ => .witness
  | _, _, .injl t => .injl (Merkle.cmr jr t) | _, _, .injr t => .injr (Merkle.cmr jr t)
  | _, _, .take t => .take (Merkle.cmr jr t) | _, _, .drop t => .drop (Merkle.cmr jr t)
  | _, _, .disconnect s _ => .disconnect (Merkle.cmr jr s)
  | _, _, .comp s t => .comp (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .case s t => .case (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .pair s t => .pair (Merkle.cmr jr s) (Merkle.cmr jr t)
  | _, _, .assertl s h => .case (Merkle.cmr jr s) h
  | _, _, .assertr h t => .case h (Merkle.cmr jr t)
  | _, _, .fail h₁ h₂ => .fail h₁ h₂ | _, _, .word n w => .word n w
  | _, _, .jet j => .jet ⟨_, _, j⟩

def Skel.head (jr : Merkle.JetRoot J) : Skel J → Option (CmrHead (Σ A B, J A B))
  | .iden => some .iden | .unit => some .unit | .witness => some .witness
  | .injl t => some (.injl (t.cmr jr)) | .injr t => some (.injr (t.cmr jr))
  | .take t => some (.take (t.cmr jr)) | .drop t => some (.drop (t.cmr jr))
  | .comp s t => some (.comp (s.cmr jr) (t.cmr jr))
  | .case s t => some (.case (s.cmr jr) (t.cmr jr))
  | .pair s t => some (.pair (s.cmr jr) (t.cmr jr))
  | .fail h₁ h₂ => some (.fail h₁ h₂) | .word n w => some (.word n w)
  | .jet j => some (.jet ⟨_, _, j⟩) | .hidden _ => none

def HeadCollision (jr : Merkle.JetRoot J) (h₁ h₂ : CmrHead (Σ A B, J A B)) : Prop :=
  h₁ ≠ h₂ ∧ h₁.hash jr = h₂.hash jr ∧
    ¬ (h₁.isJetOrConstLeaf = true ∧ h₂.isJetOrConstLeaf = true)

/-- A path to unequal heads with the same hash.
At a binary node the sibling commitment must also match, even if the sibling was pruned. -/
inductive Collision (jr : Merkle.JetRoot J) : Skel J → {A B : Ty} → Term J A B → Prop where
  | here {A B k} {t : Term J A B} {h} :
      k.head jr = some h → HeadCollision jr h (head jr t) → Collision jr k t
  | compL {A B C l r} {s : Term J A B} {t : Term J B C} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.comp l r) (.comp s t)
  | compR {A B C l r} {s : Term J A B} {t : Term J B C} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.comp l r) (.comp s t)
  | injl {A B C k} {t : Term J A B} : Collision jr k t → Collision jr (.injl k) (.injl (C := C) t)
  | injr {A B C k} {t : Term J A C} : Collision jr k t → Collision jr (.injr k) (.injr (B := B) t)
  | caseL {A B C D l r} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.case l r) (.case s t)
  | caseR {A B C D l r} {s : Term J (.prod A C) D} {t : Term J (.prod B C) D} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.case l r) (.case s t)
  | pairL {A B C l r} {s : Term J A B} {t : Term J A C} :
      Collision jr l s → r.cmr jr = Merkle.cmr jr t → Collision jr (.pair l r) (.pair s t)
  | pairR {A B C l r} {s : Term J A B} {t : Term J A C} :
      l.cmr jr = Merkle.cmr jr s → Collision jr r t → Collision jr (.pair l r) (.pair s t)
  | take {A B C k} {t : Term J A C} : Collision jr k t → Collision jr (.take k) (.take (B := B) t)
  | drop {A B C k} {t : Term J B C} : Collision jr k t → Collision jr (.drop k) (.drop (A := A) t)
  | assertl {A B C D l r} {s : Term J (.prod A C) D} {h} :
      Collision jr l s → r.cmr jr = h → Collision jr (.case l r) (.assertl (B := B) s h)
  | assertr {A B C D l r} {t : Term J (.prod B C) D} {h} :
      l.cmr jr = h → Collision jr r t → Collision jr (.case l r) (.assertr (A := A) h t)

abbrev ElementsEnv := Simplicity.Elements.Run

def ElementsEnv.scriptCmr (env : ElementsEnv) : Hash256 := env.tap.scriptCmr

/-- Conditions on the spec view of a prepared Elements run.
Raw buffers and the fee table are implementation details erased by the view.
Both explicit and confidential amounts are admitted by preparation. -/
structure ElementsEnv.WF (env : ElementsEnv) : Prop where
  inputs : ∀ i ∈ env.cache.tx.inputs, ∃ b p a v r, i = Elements.prepareInput b p a v r
  outputs : ∀ o ∈ env.cache.tx.outputs, ∃ a v n s r p, o = Elements.prepareOutput a v n s r p
  counts : env.cache.tx.inputs.length < 2 ^ 32 ∧ env.cache.tx.outputs.length < 2 ^ 32
  hashes : env.cache = Elements.prepareCache env.cache.tx
  current : env.ix.toNat < env.cache.tx.inputs.length
  path : env.tap.path.length ≤ 128
  computed : env = Elements.run env.cache env.tap env.genesis env.ix

abbrev ElementsTrace := List (JetCall ElementsJet)

/-- A valid BIP-340 signature by `pk` over `env.sigAllHash` was verified during execution. -/
def SignedBy (pk : Nat) (env : ElementsEnv) (tr : ElementsTrace) : Prop :=
  ∃ r s, ⟨.core (.curve .bip0340Verify),
    ((SecpJet.write pk, CoreJet.ofHash256 env.sigAllHash), r, s), ()⟩ ∈ tr ∧
    Secp.bip0340Verify pk env.sigAllHash.toBitVec.toNat (SecpJet.read r) (SecpJet.read s) = true

abbrev ElementsSound (H : Hash256) (k : Skel ElementsJet)
    (P : ElementsEnv → ElementsTrace → Prop) : Prop :=
  ∀ (env : ElementsEnv) (t : Term ElementsJet .unit .unit),
    env.WF → env.scriptCmr = H → Merkle.cmr ElementsJet.jetRoot t = H →
    eval ElementsJet.jetSem env t () = some () →
    P env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot k t

/-- What the reviewer asks of one commitment and policy.
The same skeleton must support both universal safety and a successful execution.
The latter rules out vacuous safety. It is an execution in the model, not a claim
about transaction admission, economic value, or the availability of every path. -/
def Claim (H : Hash256) (P : ElementsEnv → ElementsTrace → Prop) : Prop :=
  ∃ k : Skel ElementsJet, k.cmr ElementsJet.jetRoot = H ∧ ElementsSound H k P ∧
    ∃ (env : ElementsEnv) (t : Term ElementsJet .unit .unit),
      env.WF ∧ env.scriptCmr = H ∧ Merkle.cmr ElementsJet.jetRoot t = H ∧
      Agree ElementsJet.jetRoot k t ∧ eval ElementsJet.jetSem env t () = some () ∧
      P env (evalTrace ElementsJet.jetSem env t () [])

-- Generate equation lemmas here so downstream modules cannot acquire them.
private theorem eqns_owned : True :=
  let _ := @Skel.cmr.eq_1
  let _ := @Skel.cmr.eq_def
  let _ := @evalTrace.eq_1
  let _ := @evalTrace.eq_def
  let _ := @instDecidableEqCmrHead.eq_1
  let _ := @instDecidableEqCmrHead.eq_def
  let _ := @instDecidableEqCmrHead.decEq.eq_1
  let _ := @instDecidableEqCmrHead.decEq.eq_def
  let _ := @CmrHead.hash.eq_1
  let _ := @CmrHead.hash.eq_def
  let _ := @CmrHead.isJetOrConstLeaf.eq_1
  let _ := @CmrHead.isJetOrConstLeaf.eq_def
  let _ := @head.eq_1
  let _ := @head.eq_def
  let _ := @Skel.head.eq_1
  let _ := @Skel.head.eq_def
  let _ := @HeadCollision.eq_1
  let _ := @HeadCollision.eq_def
  let _ := @ElementsEnv.eq_1
  let _ := @ElementsEnv.eq_def
  let _ := @ElementsEnv.scriptCmr.eq_1
  let _ := @ElementsEnv.scriptCmr.eq_def
  let _ := @ElementsTrace.eq_1
  let _ := @ElementsTrace.eq_def
  let _ := @SignedBy.eq_1
  let _ := @SignedBy.eq_def
  let _ := @ElementsSound.eq_1
  let _ := @ElementsSound.eq_def
  let _ := @Claim.eq_1
  let _ := @Claim.eq_def
  trivial

end Simplicity2Lean
