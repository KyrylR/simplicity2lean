import Examples.Common
import Examples.P2PK.Live
import Examples.P2PK.Policy

open Simplicity Simplicity2Lean Examples.Common

namespace Examples.P2PK

theorem certified : ElementsCertified cmr skel Policy :=
  elements_certified_of_wp skel_cmr fun _ _ _ =>
    jet_wp_unit rfl fun _ => jet_signed fun _ signed => signed _

theorem sound : ElementsSound cmr skel Policy := elements_certified_sound certified

private def witness : Witness := ⟨testSig (testEnv cmr) .one⟩

theorem live : ElementsLive cmr skel prog :=
  ⟨testEnv cmr, witness, testEnv_wf cmr, rfl, prog_agree witness, by decide +kernel⟩

end Examples.P2PK
