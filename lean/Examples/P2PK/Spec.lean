import Examples.Common
import Examples.P2PK.Live
import Examples.P2PK.Policy

open Simplicity Simplicity2Lean Examples.Common

namespace Examples.P2PK

theorem certified : ElementsCertified cmr skel Policy := by
  apply elements_certified_of_wp skel_cmr
  intro env _ _ _ _ _ he sig
  cases Option.some.inj he
  exact wp_verify env _ sig _ fun _ h => h

theorem sound : ElementsSound cmr skel Policy :=
  elements_certified_sound certified

-- BIP-340 with d = 1, zero auxiliary randomness and (testEnv cmr).sigAllHash.
private def witness : Witness :=
  ⟨(SecpJet.write 0x0c03b5b9d8012458358e03770ac6aeaace67f8c330b602bf4ef1e4756a2355a4,
    SecpJet.write 0x888ba5837f4f47f72be73fff9a503a0887a883c73e273a0b5a1e7d81e10a71cf)⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, witness, testEnv_wf cmr, rfl, prog_agree witness, by decide +kernel⟩

end Examples.P2PK
