import Examples.P2PK.Live
import Examples.P2PK.Policy
import Examples.Schnorr

open Simplicity Simplicity2Lean Examples.Schnorr

namespace Examples.P2PK

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env _ _ _ _ _ he sig
  cases Option.some.inj he
  exact wp_verify env _ sig _ fun _ _ h => h

theorem sound (env : ElementsEnv) (t : Term ElementsJet .unit .unit)
    (wf : env.WF) (hs : env.scriptCmr = cmr) (h : Merkle.cmr ElementsJet.jetRoot t = cmr)
    (he : eval ElementsJet.jetSem env t () = some ()) :
    Policy env (evalTrace ElementsJet.jetSem env t () []) ∨ Collision ElementsJet.jetRoot skel t :=
  elements_certified_sound certified env t wf hs h he

-- BIP-340 with d = 1, zero auxiliary randomness and (testEnv cmr).sigAllHash.
private def witness : Witness :=
  ⟨(SecpJet.write 0x0c03b5b9d8012458358e03770ac6aeaace67f8c330b602bf4ef1e4756a2355a4,
    SecpJet.write 0x888ba5837f4f47f72be73fff9a503a0887a883c73e273a0b5a1e7d81e10a71cf)⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, witness, testEnv_wf cmr, rfl, prog_agree witness, by decide +kernel⟩

end Examples.P2PK
