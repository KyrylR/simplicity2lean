import Simplicity2Lean.Elements
open Simplicity
namespace Examples.HashLoop


def n0 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n0 : n0.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n1 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.sha256Ctx8Init))
theorem cmr_n1 : n1.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2772203129))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3819832135))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3570897190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2814895258))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3235825932))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3750975385))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3453704410))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2403636964)) := by decide +kernel

def n2 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n0 n1
theorem cmr_n2 : n2.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 542744179))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3455479887))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2899994554))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1562260683))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3127004819))
  (BitVec.ofNat (nat_lit 32) (nat_lit 614290513))
  (BitVec.ofNat (nat_lit 32) (nat_lit 618337321))
  (BitVec.ofNat (nat_lit 32) (nat_lit 100107218)) := (congr (congrArg Merkle.cmrComp cmr_n0) cmr_n1).trans (by decide +kernel)

def n3 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n3 : n3.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n4 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n2 n3
theorem cmr_n4 : n4.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1784655886))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1208779137))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3707278558))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3575833159))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2781462817))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4228744857))
  (BitVec.ofNat (nat_lit 32) (nat_lit 609263708))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879927370)) := (congr (congrArg Merkle.cmrPair cmr_n2) cmr_n3).trans (by decide +kernel)

def n5 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n5 : n5.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n6 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n6 : n6.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n7 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n7 : n7.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n8 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n6 n7
theorem cmr_n8 : n8.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2615026691))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1090035205))
  (BitVec.ofNat (nat_lit 32) (nat_lit 48341085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2217331633))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3392673849))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2124639051))
  (BitVec.ofNat (nat_lit 32) (nat_lit 474891620))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2349965275)) := (congr (congrArg Merkle.cmrPair cmr_n6) cmr_n7).trans (by decide +kernel)

def n9 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n3
theorem cmr_n9 : n9.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n3).trans (by decide +kernel)

def n10 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n7
theorem cmr_n10 : n10.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n7).trans (by decide +kernel)

def n11 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n9 n10
theorem cmr_n11 : n11.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n9) cmr_n10).trans (by decide +kernel)

def n12 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n6 n11
theorem cmr_n12 : n12.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n6) cmr_n11).trans (by decide +kernel)

def n13 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n13 : n13.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n14 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n14 : n14.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n15 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n14
theorem cmr_n15 : n15.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n14).trans (by decide +kernel)

def n16 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n16 : n16.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n17 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n16
theorem cmr_n17 : n17.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n16).trans (by decide +kernel)

def n18 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n15 n17
theorem cmr_n18 : n18.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n15) cmr_n17).trans (by decide +kernel)

def n19 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n13 n18
theorem cmr_n19 : n19.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n13) cmr_n18).trans (by decide +kernel)

def n20 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n20 : n20.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n21 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n3
theorem cmr_n21 : n21.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n3).trans (by decide +kernel)

def n22 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n21
theorem cmr_n22 : n22.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n21).trans (by decide +kernel)

def n23 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n22
theorem cmr_n23 : n23.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n22).trans (by decide +kernel)

def n24 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n24 : n24.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n25 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n25 : n25.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n26 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n25
theorem cmr_n26 : n26.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n25).trans (by decide +kernel)

def n27 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n26
theorem cmr_n27 : n27.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255242528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135605130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248120294))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246307828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3831789386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621664838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 571890172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605887940)) := (congrArg Merkle.cmrDrop cmr_n26).trans (by decide +kernel)

def n28 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n28 : n28.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n29 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n28
theorem cmr_n29 : n29.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n28).trans (by decide +kernel)

def n30 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n27 n29
theorem cmr_n30 : n30.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907497069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172987412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120515062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 293422770))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494626682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822354393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2490440994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2480800179)) := (congr (congrArg Merkle.cmrPair cmr_n27) cmr_n29).trans (by decide +kernel)

def n31 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n23 n30
theorem cmr_n31 : n31.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 930892726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 432573330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2738785332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1385729238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350856569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3126079632))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4290893771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2973230425)) := (congr (congrArg Merkle.cmrPair cmr_n23) cmr_n30).trans (by decide +kernel)

def n32 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n20 n31
theorem cmr_n32 : n32.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1103143096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411879736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318769197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3324704346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2052092304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219057678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217771058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4106873210)) := (congr (congrArg Merkle.cmrPair cmr_n20) cmr_n31).trans (by decide +kernel)

def n33 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n33 : n33.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n34 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n34 : n34.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n35 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n34
theorem cmr_n35 : n35.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n34).trans (by decide +kernel)

def n36 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n36 : n36.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n37 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n36
theorem cmr_n37 : n37.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n36).trans (by decide +kernel)

def n38 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n35 n37
theorem cmr_n38 : n38.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n35) cmr_n37).trans (by decide +kernel)

def n39 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n33 n38
theorem cmr_n39 : n39.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n33) cmr_n38).trans (by decide +kernel)

def n40 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n40 : n40.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n41 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n41 : n41.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n42 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n41
theorem cmr_n42 : n42.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n41).trans (by decide +kernel)

def n43 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n43 : n43.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n44 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n43
theorem cmr_n44 : n44.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n43).trans (by decide +kernel)

def n45 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n42 n44
theorem cmr_n45 : n45.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n42) cmr_n44).trans (by decide +kernel)

def n46 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n40 n45
theorem cmr_n46 : n46.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n40) cmr_n45).trans (by decide +kernel)

def n47 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n47 : n47.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n48 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n34
theorem cmr_n48 : n48.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n34).trans (by decide +kernel)

def n49 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n48
theorem cmr_n49 : n49.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n48).trans (by decide +kernel)

def n50 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n49
theorem cmr_n50 : n50.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n49).trans (by decide +kernel)

def n51 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n51 : n51.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n52 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n51
theorem cmr_n52 : n52.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n51).trans (by decide +kernel)

def n53 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n52
theorem cmr_n53 : n53.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255242528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135605130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248120294))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246307828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3831789386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621664838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 571890172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605887940)) := (congrArg Merkle.cmrDrop cmr_n52).trans (by decide +kernel)

def n54 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n54 : n54.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n55 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n54
theorem cmr_n55 : n55.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n54).trans (by decide +kernel)

def n56 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n53 n55
theorem cmr_n56 : n56.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907497069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172987412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120515062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 293422770))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494626682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822354393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2490440994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2480800179)) := (congr (congrArg Merkle.cmrPair cmr_n53) cmr_n55).trans (by decide +kernel)

def n57 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n50 n56
theorem cmr_n57 : n57.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 930892726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 432573330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2738785332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1385729238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350856569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3126079632))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4290893771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2973230425)) := (congr (congrArg Merkle.cmrPair cmr_n50) cmr_n56).trans (by decide +kernel)

def n58 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n47 n57
theorem cmr_n58 : n58.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1103143096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411879736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318769197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3324704346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2052092304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219057678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217771058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4106873210)) := (congr (congrArg Merkle.cmrPair cmr_n47) cmr_n57).trans (by decide +kernel)

def n59 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n59 : n59.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n60 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n3
theorem cmr_n60 : n60.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n3).trans (by decide +kernel)

def n61 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n60
theorem cmr_n61 : n61.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n60).trans (by decide +kernel)

def n62 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n61
theorem cmr_n62 : n62.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n61).trans (by decide +kernel)

def n63 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n63 : n63.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n64 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n63
theorem cmr_n64 : n64.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n63).trans (by decide +kernel)

def n65 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n64
theorem cmr_n65 : n65.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n64).trans (by decide +kernel)

def n66 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n65
theorem cmr_n66 : n66.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255242528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135605130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248120294))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246307828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3831789386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621664838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 571890172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605887940)) := (congrArg Merkle.cmrDrop cmr_n65).trans (by decide +kernel)

def n67 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n63
theorem cmr_n67 : n67.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n63).trans (by decide +kernel)

def n68 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n67
theorem cmr_n68 : n68.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n67).trans (by decide +kernel)

def n69 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n66 n68
theorem cmr_n69 : n69.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907497069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172987412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120515062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 293422770))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494626682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822354393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2490440994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2480800179)) := (congr (congrArg Merkle.cmrPair cmr_n66) cmr_n68).trans (by decide +kernel)

def n70 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n62 n69
theorem cmr_n70 : n70.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 930892726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 432573330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2738785332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1385729238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350856569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3126079632))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4290893771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2973230425)) := (congr (congrArg Merkle.cmrPair cmr_n62) cmr_n69).trans (by decide +kernel)

def n71 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n59 n70
theorem cmr_n71 : n71.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1103143096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411879736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318769197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3324704346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2052092304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219057678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217771058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4106873210)) := (congr (congrArg Merkle.cmrPair cmr_n59) cmr_n70).trans (by decide +kernel)

def n72 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n72 : n72.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n73 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n73 : n73.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n74 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n73
theorem cmr_n74 : n74.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n73).trans (by decide +kernel)

def n75 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n75 : n75.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n76 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n75
theorem cmr_n76 : n76.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n75).trans (by decide +kernel)

def n77 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n74 n76
theorem cmr_n77 : n77.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n74) cmr_n76).trans (by decide +kernel)

def n78 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n72 n77
theorem cmr_n78 : n78.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n72) cmr_n77).trans (by decide +kernel)

def n79 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n79 : n79.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n80 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n80 : n80.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n81 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n80
theorem cmr_n81 : n81.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n80).trans (by decide +kernel)

def n82 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n82 : n82.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n83 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n82
theorem cmr_n83 : n83.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n82).trans (by decide +kernel)

def n84 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n81 n83
theorem cmr_n84 : n84.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n81) cmr_n83).trans (by decide +kernel)

def n85 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n79 n84
theorem cmr_n85 : n85.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n79) cmr_n84).trans (by decide +kernel)

def n86 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n86 : n86.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n87 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n73
theorem cmr_n87 : n87.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n73).trans (by decide +kernel)

def n88 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n87
theorem cmr_n88 : n88.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n87).trans (by decide +kernel)

def n89 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n88
theorem cmr_n89 : n89.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n88).trans (by decide +kernel)

def n90 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n90 : n90.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n91 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n90
theorem cmr_n91 : n91.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n90).trans (by decide +kernel)

def n92 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n91
theorem cmr_n92 : n92.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255242528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135605130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248120294))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246307828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3831789386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621664838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 571890172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605887940)) := (congrArg Merkle.cmrDrop cmr_n91).trans (by decide +kernel)

def n93 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n93 : n93.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n94 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n93
theorem cmr_n94 : n94.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n93).trans (by decide +kernel)

def n95 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n92 n94
theorem cmr_n95 : n95.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907497069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172987412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120515062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 293422770))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494626682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822354393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2490440994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2480800179)) := (congr (congrArg Merkle.cmrPair cmr_n92) cmr_n94).trans (by decide +kernel)

def n96 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n89 n95
theorem cmr_n96 : n96.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 930892726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 432573330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2738785332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1385729238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350856569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3126079632))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4290893771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2973230425)) := (congr (congrArg Merkle.cmrPair cmr_n89) cmr_n95).trans (by decide +kernel)

def n97 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n86 n96
theorem cmr_n97 : n97.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1103143096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411879736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318769197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3324704346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2052092304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219057678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217771058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4106873210)) := (congr (congrArg Merkle.cmrPair cmr_n86) cmr_n96).trans (by decide +kernel)

def n98 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n98 : n98.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n99 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n99 : n99.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n100 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n99
theorem cmr_n100 : n100.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n99).trans (by decide +kernel)

def n101 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n101 : n101.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n102 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n101
theorem cmr_n102 : n102.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n101).trans (by decide +kernel)

def n103 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n100 n102
theorem cmr_n103 : n103.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n100) cmr_n102).trans (by decide +kernel)

def n104 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n98 n103
theorem cmr_n104 : n104.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n98) cmr_n103).trans (by decide +kernel)

def n105 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n105 : n105.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n106 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n106 : n106.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n107 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n106
theorem cmr_n107 : n107.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n106).trans (by decide +kernel)

def n108 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n108 : n108.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n109 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n108
theorem cmr_n109 : n109.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := (congrArg Merkle.cmrInjl cmr_n108).trans (by decide +kernel)

def n110 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n107 n109
theorem cmr_n110 : n110.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1047159029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225540079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788795156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116735214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3033413116))
  (BitVec.ofNat (nat_lit 32) (nat_lit 185243477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649003181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176636258)) := (congr (congrArg Merkle.cmrPair cmr_n107) cmr_n109).trans (by decide +kernel)

def n111 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n105 n110
theorem cmr_n111 : n111.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3828348207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680399225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 179105752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3255806008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 951639152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431568978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 745392526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518875225)) := (congr (congrArg Merkle.cmrPair cmr_n105) cmr_n110).trans (by decide +kernel)

def n112 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n112 : n112.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n113 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n99
theorem cmr_n113 : n113.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n99).trans (by decide +kernel)

def n114 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n113
theorem cmr_n114 : n114.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n113).trans (by decide +kernel)

def n115 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n114
theorem cmr_n115 : n115.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n114).trans (by decide +kernel)

def n116 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n116 : n116.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n117 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n116
theorem cmr_n117 : n117.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n116).trans (by decide +kernel)

def n118 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n117
theorem cmr_n118 : n118.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255242528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135605130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248120294))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246307828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3831789386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621664838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 571890172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605887940)) := (congrArg Merkle.cmrDrop cmr_n117).trans (by decide +kernel)

def n119 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n24
theorem cmr_n119 : n119.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n24).trans (by decide +kernel)

def n120 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n119
theorem cmr_n120 : n120.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n119).trans (by decide +kernel)

def n121 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n118 n120
theorem cmr_n121 : n121.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907497069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172987412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120515062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 293422770))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494626682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822354393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2490440994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2480800179)) := (congr (congrArg Merkle.cmrPair cmr_n118) cmr_n120).trans (by decide +kernel)

def n122 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n115 n121
theorem cmr_n122 : n122.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 930892726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 432573330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2738785332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1385729238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350856569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3126079632))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4290893771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2973230425)) := (congr (congrArg Merkle.cmrPair cmr_n115) cmr_n121).trans (by decide +kernel)

def n123 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n112 n122
theorem cmr_n123 : n123.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1103143096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411879736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318769197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3324704346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2052092304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219057678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217771058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4106873210)) := (congr (congrArg Merkle.cmrPair cmr_n112) cmr_n122).trans (by decide +kernel)

def n124 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n124 : n124.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n125 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n73
theorem cmr_n125 : n125.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n73).trans (by decide +kernel)

def n126 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n125
theorem cmr_n126 : n126.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n125).trans (by decide +kernel)

def n127 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n126
theorem cmr_n127 : n127.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n126).trans (by decide +kernel)

def n128 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n63
theorem cmr_n128 : n128.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n63).trans (by decide +kernel)

def n129 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n128
theorem cmr_n129 : n129.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n128).trans (by decide +kernel)

def n130 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n129
theorem cmr_n130 : n130.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255242528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135605130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248120294))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246307828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3831789386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621664838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 571890172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605887940)) := (congrArg Merkle.cmrDrop cmr_n129).trans (by decide +kernel)

def n131 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n63
theorem cmr_n131 : n131.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n63).trans (by decide +kernel)

def n132 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n131
theorem cmr_n132 : n132.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n131).trans (by decide +kernel)

def n133 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n130 n132
theorem cmr_n133 : n133.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907497069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172987412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120515062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 293422770))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494626682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822354393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2490440994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2480800179)) := (congr (congrArg Merkle.cmrPair cmr_n130) cmr_n132).trans (by decide +kernel)

def n134 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n127 n133
theorem cmr_n134 : n134.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 930892726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 432573330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2738785332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1385729238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350856569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3126079632))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4290893771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2973230425)) := (congr (congrArg Merkle.cmrPair cmr_n127) cmr_n133).trans (by decide +kernel)

def n135 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n124 n134
theorem cmr_n135 : n135.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1103143096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411879736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318769197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3324704346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2052092304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219057678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217771058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4106873210)) := (congr (congrArg Merkle.cmrPair cmr_n124) cmr_n134).trans (by decide +kernel)

def n136 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n136 : n136.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n137 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n3
theorem cmr_n137 : n137.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n3).trans (by decide +kernel)

def n138 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n137
theorem cmr_n138 : n138.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n137).trans (by decide +kernel)

def n139 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n138
theorem cmr_n139 : n139.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n138).trans (by decide +kernel)

def n140 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n140 : n140.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n141 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n140
theorem cmr_n141 : n141.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n140).trans (by decide +kernel)

def n142 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n141
theorem cmr_n142 : n142.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n141).trans (by decide +kernel)

def n143 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n142
theorem cmr_n143 : n143.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255242528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135605130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248120294))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246307828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3831789386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621664838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 571890172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605887940)) := (congrArg Merkle.cmrDrop cmr_n142).trans (by decide +kernel)

def n144 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n140
theorem cmr_n144 : n144.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n140).trans (by decide +kernel)

def n145 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n144
theorem cmr_n145 : n145.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n144).trans (by decide +kernel)

def n146 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n143 n145
theorem cmr_n146 : n146.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907497069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172987412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120515062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 293422770))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494626682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822354393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2490440994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2480800179)) := (congr (congrArg Merkle.cmrPair cmr_n143) cmr_n145).trans (by decide +kernel)

def n147 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n139 n146
theorem cmr_n147 : n147.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 930892726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 432573330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2738785332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1385729238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350856569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3126079632))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4290893771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2973230425)) := (congr (congrArg Merkle.cmrPair cmr_n139) cmr_n146).trans (by decide +kernel)

def n148 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n136 n147
theorem cmr_n148 : n148.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1103143096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411879736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318769197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3324704346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2052092304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219057678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217771058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4106873210)) := (congr (congrArg Merkle.cmrPair cmr_n136) cmr_n147).trans (by decide +kernel)

def n149 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n149 : n149.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n150 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n150 : n150.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n151 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n150
theorem cmr_n151 : n151.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n150).trans (by decide +kernel)

def n152 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n151
theorem cmr_n152 : n152.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n151).trans (by decide +kernel)

def n153 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n149 n152
theorem cmr_n153 : n153.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3879788934))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3027762737))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3082422292))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3169019873))
  (BitVec.ofNat (nat_lit 32) (nat_lit 963733494))
  (BitVec.ofNat (nat_lit 32) (nat_lit 569614835))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1783113040))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2916876112)) := (congr (congrArg Merkle.cmrPair cmr_n149) cmr_n152).trans (by decide +kernel)

def n154 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.sha256Ctx8Add .b1))
theorem cmr_n154 : n154.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 923167847))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2912232605))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1269227905))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1154091585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1570538282))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2796946984))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3917256318))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2977510275)) := by decide +kernel

def n155 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n153 n154
theorem cmr_n155 : n155.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1573468458))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1775119130))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1810070241))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1620155518))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1005994394))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1315401961))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4032979985))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4101291215)) := (congr (congrArg Merkle.cmrComp cmr_n153) cmr_n154).trans (by decide +kernel)

def n156 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n156 : n156.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n157 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n155 n156
theorem cmr_n157 : n157.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1570780930))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3559042024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 730257379))
  (BitVec.ofNat (nat_lit 32) (nat_lit 985330637))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1913232065))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1789184516))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1163980021))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4054754587)) := (congr (congrArg Merkle.cmrPair cmr_n155) cmr_n156).trans (by decide +kernel)

def n158 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n152
theorem cmr_n158 : n158.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3530064248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3647230454))
  (BitVec.ofNat (nat_lit 32) (nat_lit 241413410))
  (BitVec.ofNat (nat_lit 32) (nat_lit 54506480))
  (BitVec.ofNat (nat_lit 32) (nat_lit 645952942))
  (BitVec.ofNat (nat_lit 32) (nat_lit 284460970))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2654016664))
  (BitVec.ofNat (nat_lit 32) (nat_lit 511373447)) := (congrArg Merkle.cmrDrop cmr_n152).trans (by decide +kernel)

def n159 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.scalar (.all .w8)))
theorem cmr_n159 : n159.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 490653691))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1778877564))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2461575576))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3791041656))
  (BitVec.ofNat (nat_lit 32) (nat_lit 832374026))
  (BitVec.ofNat (nat_lit 32) (nat_lit 947274484))
  (BitVec.ofNat (nat_lit 32) (nat_lit 53292925))
  (BitVec.ofNat (nat_lit 32) (nat_lit 771915725)) := by decide +kernel

def n160 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n158 n159
theorem cmr_n160 : n160.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1743297132))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1783328169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1887841286))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1838326379))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1051026184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2205633866))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4184446650))
  (BitVec.ofNat (nat_lit 32) (nat_lit 742297781)) := (congr (congrArg Merkle.cmrComp cmr_n158) cmr_n159).trans (by decide +kernel)

def n161 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n161 : n161.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n162 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n160 n161
theorem cmr_n162 : n162.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1869974303))
  (BitVec.ofNat (nat_lit 32) (nat_lit 582456749))
  (BitVec.ofNat (nat_lit 32) (nat_lit 378125868))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1594890393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2970211084))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3940152534))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2494121260))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1612241972)) := (congr (congrArg Merkle.cmrPair cmr_n160) cmr_n161).trans (by decide +kernel)

def n163 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n5
theorem cmr_n163 : n163.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n5).trans (by decide +kernel)

def n164 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n163
theorem cmr_n164 : n164.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n163).trans (by decide +kernel)

def n165 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n164
theorem cmr_n165 : n165.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2918637499))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2563135627))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1701385539))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1766714344))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2009587945))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3241972274))
  (BitVec.ofNat (nat_lit 32) (nat_lit 385865114))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3543813744)) := (congrArg Merkle.cmrInjr cmr_n164).trans (by decide +kernel)

def n166 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.sha256Ctx8Finalize))
theorem cmr_n166 : n166.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3417972509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2325195597))
  (BitVec.ofNat (nat_lit 32) (nat_lit 531196014))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2062479462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4217107088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1903078928))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3876282777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2529531284)) := by decide +kernel

def n167 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n164 n166
theorem cmr_n167 : n167.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 560081164))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4056249892))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2941548419))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1393525516))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3098234227))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2442880581))
  (BitVec.ofNat (nat_lit 32) (nat_lit 258905085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4095918462)) := (congr (congrArg Merkle.cmrComp cmr_n164) cmr_n166).trans (by decide +kernel)

def n168 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n167
theorem cmr_n168 : n168.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4135474218))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1848410257))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3482092803))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2883354722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 350061500))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1495542587))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3471955438))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1768760860)) := (congrArg Merkle.cmrInjl cmr_n167).trans (by decide +kernel)

def n169 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n165 n168
theorem cmr_n169 : n169.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 471142559))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4165135160))
  (BitVec.ofNat (nat_lit 32) (nat_lit 844412487))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1369315773))
  (BitVec.ofNat (nat_lit 32) (nat_lit 93505476))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2812673269))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2578501474))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3310102026)) := (congr (congrArg Merkle.cmrCase cmr_n165) cmr_n168).trans (by decide +kernel)

def n170 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n162 n169
theorem cmr_n170 : n170.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 151692969))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2315122882))
  (BitVec.ofNat (nat_lit 32) (nat_lit 514773537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3469876112))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113132802))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3268035913))
  (BitVec.ofNat (nat_lit 32) (nat_lit 269397461))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2350897257)) := (congr (congrArg Merkle.cmrComp cmr_n162) cmr_n169).trans (by decide +kernel)

def n171 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n157 n170
theorem cmr_n171 : n171.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 499150726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2918455958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 899244426))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3473986944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 354344348))
  (BitVec.ofNat (nat_lit 32) (nat_lit 894097728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1811009529))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3827177926)) := (congr (congrArg Merkle.cmrComp cmr_n157) cmr_n170).trans (by decide +kernel)

def n172 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n148 n171
theorem cmr_n172 : n172.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 42342490))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3682927963))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3849157170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3025772798))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1527703583))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2861657776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1903811482))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4169431553)) := (congr (congrArg Merkle.cmrComp cmr_n148) cmr_n171).trans (by decide +kernel)

def n173 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n135 n172
theorem cmr_n173 : n173.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1416613442))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1407797860))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1492136826))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1560002134))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4087598349))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3321727904))
  (BitVec.ofNat (nat_lit 32) (nat_lit 863913454))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1397616494)) := (congr (congrArg Merkle.cmrComp cmr_n135) cmr_n172).trans (by decide +kernel)

def n174 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n123 n173
theorem cmr_n174 : n174.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1467521447))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2481436803))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2917561218))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3612821728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3343138940))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2053087629))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3205938475))
  (BitVec.ofNat (nat_lit 32) (nat_lit 982218971)) := (congr (congrArg Merkle.cmrComp cmr_n123) cmr_n173).trans (by decide +kernel)

def n175 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n111 n174
theorem cmr_n175 : n175.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1408152072))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2188615653))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1181904323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1225991208))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2940135843))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2074243460))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1925916053))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1909701940)) := (congr (congrArg Merkle.cmrComp cmr_n111) cmr_n174).trans (by decide +kernel)

def n176 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n175 n107
theorem cmr_n176 : n176.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3946336272))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3563966086))
  (BitVec.ofNat (nat_lit 32) (nat_lit 737166966))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2058150399))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4228283659))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2146314708))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3378614096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1566745830)) := (congr (congrArg Merkle.cmrPair cmr_n175) cmr_n107).trans (by decide +kernel)

def n177 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n177 : n177.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n178 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n178 : n178.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n179 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n178
theorem cmr_n179 : n179.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n178).trans (by decide +kernel)

def n180 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n108
theorem cmr_n180 : n180.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n108).trans (by decide +kernel)

def n181 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n107 n180
theorem cmr_n181 : n181.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n107) cmr_n180).trans (by decide +kernel)

def n182 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n105 n181
theorem cmr_n182 : n182.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n105) cmr_n181).trans (by decide +kernel)

def n183 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n182 n174
theorem cmr_n183 : n183.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 338831507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1360908644))
  (BitVec.ofNat (nat_lit 32) (nat_lit 487914181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3045468051))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700860624))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3862934220))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3792395769))
  (BitVec.ofNat (nat_lit 32) (nat_lit 152681382)) := (congr (congrArg Merkle.cmrComp cmr_n182) cmr_n174).trans (by decide +kernel)

def n184 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n179 n183
theorem cmr_n184 : n184.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1911955004))
  (BitVec.ofNat (nat_lit 32) (nat_lit 53255457))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1293845088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 783587259))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2112516443))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3009133661))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3432644029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1615502979)) := (congr (congrArg Merkle.cmrCase cmr_n179) cmr_n183).trans (by decide +kernel)

def n185 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n176 n184
theorem cmr_n185 : n185.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2255694023))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2614431503))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3093430028))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2464948726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288206549))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2444966334))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2657844967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2954043802)) := (congr (congrArg Merkle.cmrComp cmr_n176) cmr_n184).trans (by decide +kernel)

def n186 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n104 n185
theorem cmr_n186 : n186.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4204034548))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2854212871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2598438721))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2294447259))
  (BitVec.ofNat (nat_lit 32) (nat_lit 286715275))
  (BitVec.ofNat (nat_lit 32) (nat_lit 450767922))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1267042251))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3148075011)) := (congr (congrArg Merkle.cmrComp cmr_n104) cmr_n185).trans (by decide +kernel)

def n187 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n186 n100
theorem cmr_n187 : n187.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2233627975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4144910519))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3647557454))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1551015839))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3077404780))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1028182922))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2821679044))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2689700916)) := (congr (congrArg Merkle.cmrPair cmr_n186) cmr_n100).trans (by decide +kernel)

def n188 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n188 : n188.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n189 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n188
theorem cmr_n189 : n189.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n188).trans (by decide +kernel)

def n190 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n101
theorem cmr_n190 : n190.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n101).trans (by decide +kernel)

def n191 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n100 n190
theorem cmr_n191 : n191.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n100) cmr_n190).trans (by decide +kernel)

def n192 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n98 n191
theorem cmr_n192 : n192.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n98) cmr_n191).trans (by decide +kernel)

def n193 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n192 n185
theorem cmr_n193 : n193.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 966365873))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1005028483))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2022595153))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1363145861))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1048983336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2284463187))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3268886784))
  (BitVec.ofNat (nat_lit 32) (nat_lit 272148793)) := (congr (congrArg Merkle.cmrComp cmr_n192) cmr_n185).trans (by decide +kernel)

def n194 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n189 n193
theorem cmr_n194 : n194.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1350662764))
  (BitVec.ofNat (nat_lit 32) (nat_lit 518421886))
  (BitVec.ofNat (nat_lit 32) (nat_lit 368023489))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2055780489))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2210855022))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3961281308))
  (BitVec.ofNat (nat_lit 32) (nat_lit 871339138))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3229310159)) := (congr (congrArg Merkle.cmrCase cmr_n189) cmr_n193).trans (by decide +kernel)

def n195 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n187 n194
theorem cmr_n195 : n195.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3280753696))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1482317791))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1740250782))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3377394921))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1390651780))
  (BitVec.ofNat (nat_lit 32) (nat_lit 433728424))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2016156707))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3902993856)) := (congr (congrArg Merkle.cmrComp cmr_n187) cmr_n194).trans (by decide +kernel)

def n196 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n97 n195
theorem cmr_n196 : n196.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3924151154))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3440746596))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3059475088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 911300251))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4150930295))
  (BitVec.ofNat (nat_lit 32) (nat_lit 917746383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2458323403))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1618830043)) := (congr (congrArg Merkle.cmrComp cmr_n97) cmr_n195).trans (by decide +kernel)

def n197 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n85 n196
theorem cmr_n197 : n197.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 300271314))
  (BitVec.ofNat (nat_lit 32) (nat_lit 861561710))
  (BitVec.ofNat (nat_lit 32) (nat_lit 286886686))
  (BitVec.ofNat (nat_lit 32) (nat_lit 709098596))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2613899825))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788877411))
  (BitVec.ofNat (nat_lit 32) (nat_lit 387104383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3940397874)) := (congr (congrArg Merkle.cmrComp cmr_n85) cmr_n196).trans (by decide +kernel)

def n198 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n197 n81
theorem cmr_n198 : n198.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2662945346))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3518509046))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3053689610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2970974858))
  (BitVec.ofNat (nat_lit 32) (nat_lit 466707645))
  (BitVec.ofNat (nat_lit 32) (nat_lit 382633741))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3678783518))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3668688053)) := (congr (congrArg Merkle.cmrPair cmr_n197) cmr_n81).trans (by decide +kernel)

def n199 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n199 : n199.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n200 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n199
theorem cmr_n200 : n200.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n199).trans (by decide +kernel)

def n201 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n82
theorem cmr_n201 : n201.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n82).trans (by decide +kernel)

def n202 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n81 n201
theorem cmr_n202 : n202.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n81) cmr_n201).trans (by decide +kernel)

def n203 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n79 n202
theorem cmr_n203 : n203.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n79) cmr_n202).trans (by decide +kernel)

def n204 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n203 n196
theorem cmr_n204 : n204.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 958530534))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1563173910))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2884779025))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3875211132))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1394482269))
  (BitVec.ofNat (nat_lit 32) (nat_lit 898546621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 183020982))
  (BitVec.ofNat (nat_lit 32) (nat_lit 762478491)) := (congr (congrArg Merkle.cmrComp cmr_n203) cmr_n196).trans (by decide +kernel)

def n205 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n200 n204
theorem cmr_n205 : n205.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3916925665))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3684711600))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2948048864))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649387323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 766518875))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3199375457))
  (BitVec.ofNat (nat_lit 32) (nat_lit 398969740))
  (BitVec.ofNat (nat_lit 32) (nat_lit 377369504)) := (congr (congrArg Merkle.cmrCase cmr_n200) cmr_n204).trans (by decide +kernel)

def n206 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n198 n205
theorem cmr_n206 : n206.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3657858573))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3364199871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1435457013))
  (BitVec.ofNat (nat_lit 32) (nat_lit 698594083))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3876463854))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2414988424))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1636607531))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1337581310)) := (congr (congrArg Merkle.cmrComp cmr_n198) cmr_n205).trans (by decide +kernel)

def n207 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n78 n206
theorem cmr_n207 : n207.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116430081))
  (BitVec.ofNat (nat_lit 32) (nat_lit 821982741))
  (BitVec.ofNat (nat_lit 32) (nat_lit 674892886))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1643637494))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1526823858))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120993878))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4166109458))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1285105337)) := (congr (congrArg Merkle.cmrComp cmr_n78) cmr_n206).trans (by decide +kernel)

def n208 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n207 n74
theorem cmr_n208 : n208.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 783698121))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4067251903))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2871743643))
  (BitVec.ofNat (nat_lit 32) (nat_lit 328047449))
  (BitVec.ofNat (nat_lit 32) (nat_lit 981779399))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3005488635))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3287084963))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1912523757)) := (congr (congrArg Merkle.cmrPair cmr_n207) cmr_n74).trans (by decide +kernel)

def n209 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n209 : n209.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n210 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n209
theorem cmr_n210 : n210.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n209).trans (by decide +kernel)

def n211 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n75
theorem cmr_n211 : n211.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n75).trans (by decide +kernel)

def n212 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n74 n211
theorem cmr_n212 : n212.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n74) cmr_n211).trans (by decide +kernel)

def n213 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n72 n212
theorem cmr_n213 : n213.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n72) cmr_n212).trans (by decide +kernel)

def n214 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n213 n206
theorem cmr_n214 : n214.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1146853880))
  (BitVec.ofNat (nat_lit 32) (nat_lit 494350847))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2354938514))
  (BitVec.ofNat (nat_lit 32) (nat_lit 53570196))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1378653741))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2928133817))
  (BitVec.ofNat (nat_lit 32) (nat_lit 25295913))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1963582449)) := (congr (congrArg Merkle.cmrComp cmr_n213) cmr_n206).trans (by decide +kernel)

def n215 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n210 n214
theorem cmr_n215 : n215.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2796434172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 289416305))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3644504775))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1853741917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1041047562))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2796155653))
  (BitVec.ofNat (nat_lit 32) (nat_lit 966404214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1442834467)) := (congr (congrArg Merkle.cmrCase cmr_n210) cmr_n214).trans (by decide +kernel)

def n216 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n208 n215
theorem cmr_n216 : n216.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 807473766))
  (BitVec.ofNat (nat_lit 32) (nat_lit 492478725))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1081356194))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1522745430))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3047992571))
  (BitVec.ofNat (nat_lit 32) (nat_lit 76784075))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2709166627))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3147959503)) := (congr (congrArg Merkle.cmrComp cmr_n208) cmr_n215).trans (by decide +kernel)

def n217 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n71 n216
theorem cmr_n217 : n217.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 315026028))
  (BitVec.ofNat (nat_lit 32) (nat_lit 94828528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3888404752))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4207104387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2521454621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 682632227))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1825959423))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1981983889)) := (congr (congrArg Merkle.cmrComp cmr_n71) cmr_n216).trans (by decide +kernel)

def n218 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n58 n217
theorem cmr_n218 : n218.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3616924959))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2298090531))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1573299634))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605174208))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2367316709))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1176508959))
  (BitVec.ofNat (nat_lit 32) (nat_lit 63023543))
  (BitVec.ofNat (nat_lit 32) (nat_lit 589498633)) := (congr (congrArg Merkle.cmrComp cmr_n58) cmr_n217).trans (by decide +kernel)

def n219 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n46 n218
theorem cmr_n219 : n219.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2493115783))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3245028137))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4167352951))
  (BitVec.ofNat (nat_lit 32) (nat_lit 688757373))
  (BitVec.ofNat (nat_lit 32) (nat_lit 280607483))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2601586400))
  (BitVec.ofNat (nat_lit 32) (nat_lit 553372739))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2870603446)) := (congr (congrArg Merkle.cmrComp cmr_n46) cmr_n218).trans (by decide +kernel)

def n220 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n219 n42
theorem cmr_n220 : n220.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4280185211))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2369852651))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2581056560))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3461737329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2286918962))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2641301701))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1282687769))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1611081437)) := (congr (congrArg Merkle.cmrPair cmr_n219) cmr_n42).trans (by decide +kernel)

def n221 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n221 : n221.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n222 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n221
theorem cmr_n222 : n222.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n221).trans (by decide +kernel)

def n223 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n43
theorem cmr_n223 : n223.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n43).trans (by decide +kernel)

def n224 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n42 n223
theorem cmr_n224 : n224.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n42) cmr_n223).trans (by decide +kernel)

def n225 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n40 n224
theorem cmr_n225 : n225.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n40) cmr_n224).trans (by decide +kernel)

def n226 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n225 n218
theorem cmr_n226 : n226.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3121513877))
  (BitVec.ofNat (nat_lit 32) (nat_lit 740164157))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3684982709))
  (BitVec.ofNat (nat_lit 32) (nat_lit 175542342))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1782989239))
  (BitVec.ofNat (nat_lit 32) (nat_lit 726006101))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3283376493))
  (BitVec.ofNat (nat_lit 32) (nat_lit 107959068)) := (congr (congrArg Merkle.cmrComp cmr_n225) cmr_n218).trans (by decide +kernel)

def n227 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n222 n226
theorem cmr_n227 : n227.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 747594600))
  (BitVec.ofNat (nat_lit 32) (nat_lit 456105679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288710305))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3570540624))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2576231056))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4239196360))
  (BitVec.ofNat (nat_lit 32) (nat_lit 131789016))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4251288204)) := (congr (congrArg Merkle.cmrCase cmr_n222) cmr_n226).trans (by decide +kernel)

def n228 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n220 n227
theorem cmr_n228 : n228.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 118776678))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4216139027))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3513868944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1092033753))
  (BitVec.ofNat (nat_lit 32) (nat_lit 219104491))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1811047815))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4233208686))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3370590289)) := (congr (congrArg Merkle.cmrComp cmr_n220) cmr_n227).trans (by decide +kernel)

def n229 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n39 n228
theorem cmr_n229 : n229.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1608335371))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1916503016))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2948255703))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2761701471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3039864923))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1647205459))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339122925))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2498375828)) := (congr (congrArg Merkle.cmrComp cmr_n39) cmr_n228).trans (by decide +kernel)

def n230 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n229 n35
theorem cmr_n230 : n230.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1957794172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1952359824))
  (BitVec.ofNat (nat_lit 32) (nat_lit 885836641))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1066785424))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4031775322))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3556392961))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3305634375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1765675675)) := (congr (congrArg Merkle.cmrPair cmr_n229) cmr_n35).trans (by decide +kernel)

def n231 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n231 : n231.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n232 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n231
theorem cmr_n232 : n232.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n231).trans (by decide +kernel)

def n233 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n36
theorem cmr_n233 : n233.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n36).trans (by decide +kernel)

def n234 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n35 n233
theorem cmr_n234 : n234.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n35) cmr_n233).trans (by decide +kernel)

def n235 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n33 n234
theorem cmr_n235 : n235.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n33) cmr_n234).trans (by decide +kernel)

def n236 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n235 n228
theorem cmr_n236 : n236.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1224953427))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2968660899))
  (BitVec.ofNat (nat_lit 32) (nat_lit 747212296))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2827370898))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4236071373))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2859658341))
  (BitVec.ofNat (nat_lit 32) (nat_lit 936720936))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2254630499)) := (congr (congrArg Merkle.cmrComp cmr_n235) cmr_n228).trans (by decide +kernel)

def n237 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n232 n236
theorem cmr_n237 : n237.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4281919637))
  (BitVec.ofNat (nat_lit 32) (nat_lit 286091686))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930412136))
  (BitVec.ofNat (nat_lit 32) (nat_lit 331997548))
  (BitVec.ofNat (nat_lit 32) (nat_lit 11235363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2509643433))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3564021387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3817352209)) := (congr (congrArg Merkle.cmrCase cmr_n232) cmr_n236).trans (by decide +kernel)

def n238 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n230 n237
theorem cmr_n238 : n238.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3649543123))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3814419211))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2596511042))
  (BitVec.ofNat (nat_lit 32) (nat_lit 329502943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3185314890))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1302642566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3226354254))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1419588628)) := (congr (congrArg Merkle.cmrComp cmr_n230) cmr_n237).trans (by decide +kernel)

def n239 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n32 n238
theorem cmr_n239 : n239.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 71202757))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4189294244))
  (BitVec.ofNat (nat_lit 32) (nat_lit 191931881))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1994813738))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1273781063))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3673519077))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4162366539))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1309578994)) := (congr (congrArg Merkle.cmrComp cmr_n32) cmr_n238).trans (by decide +kernel)

def n240 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n19 n239
theorem cmr_n240 : n240.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1117496898))
  (BitVec.ofNat (nat_lit 32) (nat_lit 975957734))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2854693041))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1220431547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3899911597))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1317250424))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1429940978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1054543517)) := (congr (congrArg Merkle.cmrComp cmr_n19) cmr_n239).trans (by decide +kernel)

def n241 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n240 n15
theorem cmr_n241 : n241.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2476126450))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3155312525))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2968179572))
  (BitVec.ofNat (nat_lit 32) (nat_lit 712214159))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3480342220))
  (BitVec.ofNat (nat_lit 32) (nat_lit 854459231))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2340376765))
  (BitVec.ofNat (nat_lit 32) (nat_lit 469978239)) := (congr (congrArg Merkle.cmrPair cmr_n240) cmr_n15).trans (by decide +kernel)

def n242 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n242 : n242.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n243 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n242
theorem cmr_n243 : n243.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n242).trans (by decide +kernel)

def n244 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n16
theorem cmr_n244 : n244.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n16).trans (by decide +kernel)

def n245 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n15 n244
theorem cmr_n245 : n245.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n15) cmr_n244).trans (by decide +kernel)

def n246 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n13 n245
theorem cmr_n246 : n246.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n13) cmr_n245).trans (by decide +kernel)

def n247 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n246 n239
theorem cmr_n247 : n247.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1030410474))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2174507357))
  (BitVec.ofNat (nat_lit 32) (nat_lit 71881120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4093418634))
  (BitVec.ofNat (nat_lit 32) (nat_lit 262079318))
  (BitVec.ofNat (nat_lit 32) (nat_lit 522247966))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2112086653))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3552537375)) := (congr (congrArg Merkle.cmrComp cmr_n246) cmr_n239).trans (by decide +kernel)

def n248 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n243 n247
theorem cmr_n248 : n248.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3737116180))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2907457739))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2864142191))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1194956779))
  (BitVec.ofNat (nat_lit 32) (nat_lit 715842575))
  (BitVec.ofNat (nat_lit 32) (nat_lit 937896640))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3381802992))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3011156372)) := (congr (congrArg Merkle.cmrCase cmr_n243) cmr_n247).trans (by decide +kernel)

def n249 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n241 n248
theorem cmr_n249 : n249.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3888933620))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2919495620))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1535533089))
  (BitVec.ofNat (nat_lit 32) (nat_lit 214700720))
  (BitVec.ofNat (nat_lit 32) (nat_lit 352195761))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2677889572))
  (BitVec.ofNat (nat_lit 32) (nat_lit 488683307))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2188718405)) := (congr (congrArg Merkle.cmrComp cmr_n241) cmr_n248).trans (by decide +kernel)

def n250 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n12 n249
theorem cmr_n250 : n250.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2734869305))
  (BitVec.ofNat (nat_lit 32) (nat_lit 780243868))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1461337951))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3866055495))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1649438683))
  (BitVec.ofNat (nat_lit 32) (nat_lit 572264029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1679433287))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1680037465)) := (congr (congrArg Merkle.cmrComp cmr_n12) cmr_n249).trans (by decide +kernel)

def n251 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n250 n9
theorem cmr_n251 : n251.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1163003711))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4164585360))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975838941))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2511294125))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3656204627))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2053101822))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4021641302))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1810192842)) := (congr (congrArg Merkle.cmrPair cmr_n250) cmr_n9).trans (by decide +kernel)

def n252 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n252 : n252.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n253 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injl n252
theorem cmr_n253 : n253.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 801500844))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496507078))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648249944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007530383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 489404448))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865285452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2957003507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935939387)) := (congrArg Merkle.cmrInjl cmr_n252).trans (by decide +kernel)

def n254 : Simplicity2Lean.Skel Simplicity.ElementsJet := .injr n7
theorem cmr_n254 : n254.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := (congrArg Merkle.cmrInjr cmr_n7).trans (by decide +kernel)

def n255 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n9 n254
theorem cmr_n255 : n255.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597653781))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318189671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629831214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2976367343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2025700943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4080141975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 568061169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2061748469)) := (congr (congrArg Merkle.cmrPair cmr_n9) cmr_n254).trans (by decide +kernel)

def n256 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n6 n255
theorem cmr_n256 : n256.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2507738811))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170775384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3319103846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001889585))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1211797621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2535495722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1938554363))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2113636104)) := (congr (congrArg Merkle.cmrPair cmr_n6) cmr_n255).trans (by decide +kernel)

def n257 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n256 n249
theorem cmr_n257 : n257.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3038381849))
  (BitVec.ofNat (nat_lit 32) (nat_lit 141851660))
  (BitVec.ofNat (nat_lit 32) (nat_lit 855194182))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3257285552))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1335827296))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4094661255))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1945796219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1909930646)) := (congr (congrArg Merkle.cmrComp cmr_n256) cmr_n249).trans (by decide +kernel)

def n258 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n253 n257
theorem cmr_n258 : n258.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 774865365))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3792489512))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2154165731))
  (BitVec.ofNat (nat_lit 32) (nat_lit 667351362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2643048810))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2600878473))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1739398079))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3248816079)) := (congr (congrArg Merkle.cmrCase cmr_n253) cmr_n257).trans (by decide +kernel)

def n259 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n251 n258
theorem cmr_n259 : n259.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1380822250))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2446369359))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3580442082))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4075318458))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1764237640))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4059606981))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1952807199))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2438395195)) := (congr (congrArg Merkle.cmrComp cmr_n251) cmr_n258).trans (by decide +kernel)

def n260 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n8 n259
theorem cmr_n260 : n260.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1365732096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2092359719))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1947843292))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3789546431))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2355388823))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3830535326))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3805798152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1128163105)) := (congr (congrArg Merkle.cmrComp cmr_n8) cmr_n259).trans (by decide +kernel)

def n261 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n261 : n261.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n262 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n260 n261
theorem cmr_n262 : n262.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 161826615))
  (BitVec.ofNat (nat_lit 32) (nat_lit 811437756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4186974979))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4073401376))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1127270785))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3258043941))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1312964128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 104997698)) := (congr (congrArg Merkle.cmrPair cmr_n260) cmr_n261).trans (by decide +kernel)

def n263 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n263 : n263.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel
private theorem ty0 : Merkle.typeRoot (.word 0) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2287608542))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1054555968))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3674606018))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1076047935))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3966207934))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1296638436))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1592383875))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2897598621)) := by decide +kernel
private theorem s0 : Merkle.scribeWordCmr 0 0b0 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := by decide +kernel
private theorem s1 : Merkle.scribeWordCmr 0 0b1 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := by decide +kernel
private theorem ty1 : Merkle.typeRoot (.word 1) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1428339228))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2458471922))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1461964779))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1525832180))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3311033596))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2181092763))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2903073945))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2140875524)) := (congr (congrArg Merkle.tmrProd ty0) ty0).trans (by decide +kernel)
private theorem s2 : Merkle.scribeWordCmr 1 0b01 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3366780190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3275105875))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3574689412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 517064790))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1453437248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1260857436))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3579327122))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2258484896)) := (congr (congrArg Merkle.cmrPair s0) s1).trans (by decide +kernel)
private theorem s3 : Merkle.scribeWordCmr 1 0b00 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3623783859))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1287522299))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3149803003))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1603532408))
  (BitVec.ofNat (nat_lit 32) (nat_lit 905085521))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3312033129))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2119379377))
  (BitVec.ofNat (nat_lit 32) (nat_lit 160322941)) := (congr (congrArg Merkle.cmrPair s0) s0).trans (by decide +kernel)
private theorem ty2 : Merkle.typeRoot (.word 2) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4196973215))
  (BitVec.ofNat (nat_lit 32) (nat_lit 252163322))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3839723043))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1631654655))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001368546))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2621529390))
  (BitVec.ofNat (nat_lit 32) (nat_lit 203346884))
  (BitVec.ofNat (nat_lit 32) (nat_lit 324085984)) := (congr (congrArg Merkle.tmrProd ty1) ty1).trans (by decide +kernel)
private theorem s4 : Merkle.scribeWordCmr 2 0b0100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3299123140))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3467496642))
  (BitVec.ofNat (nat_lit 32) (nat_lit 884593386))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2883297375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4001769397))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2839058682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 461069140))
  (BitVec.ofNat (nat_lit 32) (nat_lit 920444709)) := (congr (congrArg Merkle.cmrPair s2) s3).trans (by decide +kernel)
private theorem s5 : Merkle.scribeWordCmr 2 0b0000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2481198529))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2171957509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1032193022))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2237159488))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3829164785))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1772076131))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1946257256))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2006151487)) := (congr (congrArg Merkle.cmrPair s3) s3).trans (by decide +kernel)
private theorem ty3 : Merkle.typeRoot (.word 3) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3544442069))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4205104804))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1270288879))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1260099255))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3774555855))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2824508932))
  (BitVec.ofNat (nat_lit 32) (nat_lit 968524888))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3233203651)) := (congr (congrArg Merkle.tmrProd ty2) ty2).trans (by decide +kernel)
private theorem s6 : Merkle.scribeWordCmr 3 0b01000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 933718769))
  (BitVec.ofNat (nat_lit 32) (nat_lit 860702557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605511757))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3384173793))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2754038794))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1615030771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2395739332))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3287042625)) := (congr (congrArg Merkle.cmrPair s4) s5).trans (by decide +kernel)
private theorem s7 : Merkle.scribeWordCmr 1 0b10 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3227387552))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1501191334))
  (BitVec.ofNat (nat_lit 32) (nat_lit 939735034))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2665885292))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1969979577))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2384915502))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1289258317))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1403337953)) := (congr (congrArg Merkle.cmrPair s1) s0).trans (by decide +kernel)
private theorem s8 : Merkle.scribeWordCmr 2 0b1010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 85181008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2964715736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1038529004))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4275379020))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3849749161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1517862973))
  (BitVec.ofNat (nat_lit 32) (nat_lit 115246550))
  (BitVec.ofNat (nat_lit 32) (nat_lit 874594187)) := (congr (congrArg Merkle.cmrPair s7) s7).trans (by decide +kernel)
private theorem s9 : Merkle.scribeWordCmr 1 0b11 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3403674914))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3996601394))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2678604928))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2059589863))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1077200367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 430178371))
  (BitVec.ofNat (nat_lit 32) (nat_lit 346016797))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1578418891)) := (congr (congrArg Merkle.cmrPair s1) s1).trans (by decide +kernel)
private theorem s10 : Merkle.scribeWordCmr 2 0b1111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 982852974))
  (BitVec.ofNat (nat_lit 32) (nat_lit 940387512))
  (BitVec.ofNat (nat_lit 32) (nat_lit 741923136))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1060471928))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1877968037))
  (BitVec.ofNat (nat_lit 32) (nat_lit 148708826))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1054790588))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2481035451)) := (congr (congrArg Merkle.cmrPair s9) s9).trans (by decide +kernel)
private theorem s11 : Merkle.scribeWordCmr 3 0b10101111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2176357103))
  (BitVec.ofNat (nat_lit 32) (nat_lit 616006184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 392765424))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1163891207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4181851083))
  (BitVec.ofNat (nat_lit 32) (nat_lit 298418401))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1170610097))
  (BitVec.ofNat (nat_lit 32) (nat_lit 35096665)) := (congr (congrArg Merkle.cmrPair s8) s10).trans (by decide +kernel)
private theorem ty4 : Merkle.typeRoot (.word 4) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1653356063))
  (BitVec.ofNat (nat_lit 32) (nat_lit 164310619))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2866398903))
  (BitVec.ofNat (nat_lit 32) (nat_lit 648673941))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3520751481))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2128760015))
  (BitVec.ofNat (nat_lit 32) (nat_lit 21040279))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2470024448)) := (congr (congrArg Merkle.tmrProd ty3) ty3).trans (by decide +kernel)
private theorem s12 : Merkle.scribeWordCmr 4 0b0100000010101111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 73236553))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3593719722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1652698171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1526885196))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1252058638))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2986599381))
  (BitVec.ofNat (nat_lit 32) (nat_lit 382111354))
  (BitVec.ofNat (nat_lit 32) (nat_lit 479776948)) := (congr (congrArg Merkle.cmrPair s6) s11).trans (by decide +kernel)
private theorem s13 : Merkle.scribeWordCmr 2 0b0010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2048009122))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2328130264))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3327066175))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2295898833))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2164547404))
  (BitVec.ofNat (nat_lit 32) (nat_lit 851008468))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2669539871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 924670640)) := (congr (congrArg Merkle.cmrPair s3) s7).trans (by decide +kernel)
private theorem s14 : Merkle.scribeWordCmr 3 0b11110010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2618919385))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2143726931))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3581967122))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1839145707))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2166409063))
  (BitVec.ofNat (nat_lit 32) (nat_lit 202406744))
  (BitVec.ofNat (nat_lit 32) (nat_lit 8959536))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1528496000)) := (congr (congrArg Merkle.cmrPair s10) s13).trans (by decide +kernel)
private theorem s15 : Merkle.scribeWordCmr 2 0b1110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3107795993))
  (BitVec.ofNat (nat_lit 32) (nat_lit 430838909))
  (BitVec.ofNat (nat_lit 32) (nat_lit 811288442))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1264195368))
  (BitVec.ofNat (nat_lit 32) (nat_lit 798183444))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473434367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3370079795))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1693906006)) := (congr (congrArg Merkle.cmrPair s9) s7).trans (by decide +kernel)
private theorem s16 : Merkle.scribeWordCmr 2 0b1001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1888545787))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2721843340))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3568502026))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4204143726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3201992128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879980773))
  (BitVec.ofNat (nat_lit 32) (nat_lit 993140521))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1685100528)) := (congr (congrArg Merkle.cmrPair s7) s2).trans (by decide +kernel)
private theorem s17 : Merkle.scribeWordCmr 3 0b11101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3198293565))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3565555715))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1571261409))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2807320582))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552179546))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2448609741))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2917282712))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3730427637)) := (congr (congrArg Merkle.cmrPair s15) s16).trans (by decide +kernel)
private theorem s18 : Merkle.scribeWordCmr 4 0b1111001011101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2057559797))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4230578562))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4093019408))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2731072256))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3783719190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3760423490))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424316307))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2644438158)) := (congr (congrArg Merkle.cmrPair s14) s17).trans (by decide +kernel)
private theorem ty5 : Merkle.typeRoot (.word 5) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2980706664))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2016664644))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3163494355))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3418510775))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2856950392))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4274543817))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2316055388))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2263688937)) := (congr (congrArg Merkle.tmrProd ty4) ty4).trans (by decide +kernel)
private theorem s19 : Merkle.scribeWordCmr 5 0b01000000101011111111001011101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1179715179))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2260280371))
  (BitVec.ofNat (nat_lit 32) (nat_lit 501165216))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3257117296))
  (BitVec.ofNat (nat_lit 32) (nat_lit 337681256))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2510281118))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3115887433))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3212703050)) := (congr (congrArg Merkle.cmrPair s12) s18).trans (by decide +kernel)
private theorem s20 : Merkle.scribeWordCmr 2 0b1101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3588043569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4076835863))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1618655625))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2434895125))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3137951580))
  (BitVec.ofNat (nat_lit 32) (nat_lit 49067999))
  (BitVec.ofNat (nat_lit 32) (nat_lit 469505093))
  (BitVec.ofNat (nat_lit 32) (nat_lit 342764176)) := (congr (congrArg Merkle.cmrPair s9) s2).trans (by decide +kernel)
private theorem s21 : Merkle.scribeWordCmr 3 0b11010010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 978148093))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4236121144))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2464220642))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3295823473))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3229018663))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4276522121))
  (BitVec.ofNat (nat_lit 32) (nat_lit 507906029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1208089136)) := (congr (congrArg Merkle.cmrPair s20) s13).trans (by decide +kernel)
private theorem s22 : Merkle.scribeWordCmr 2 0b1000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3974482466))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3803294027))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3507119278))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1931096611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4096678846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1609258443))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1161516164))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3679991712)) := (congr (congrArg Merkle.cmrPair s7) s3).trans (by decide +kernel)
private theorem s23 : Merkle.scribeWordCmr 3 0b11011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 853652277))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1790350085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 139592823))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4291428504))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1660759651))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3480251717))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2529551057))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3090235599)) := (congr (congrArg Merkle.cmrPair s20) s22).trans (by decide +kernel)
private theorem s24 : Merkle.scribeWordCmr 4 0b1101001011011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 901125869))
  (BitVec.ofNat (nat_lit 32) (nat_lit 128285552))
  (BitVec.ofNat (nat_lit 32) (nat_lit 730840443))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2070894552))
  (BitVec.ofNat (nat_lit 32) (nat_lit 830343515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1452455008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1329072419))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1465228602)) := (congr (congrArg Merkle.cmrPair s21) s23).trans (by decide +kernel)
private theorem s25 : Merkle.scribeWordCmr 3 0b10010010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135722932))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1581612284))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496890096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2611614656))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711279112))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3483535183))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3766909420))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3579278422)) := (congr (congrArg Merkle.cmrPair s16) s13).trans (by decide +kernel)
private theorem s26 : Merkle.scribeWordCmr 3 0b00101110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3203469704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 151629409))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2536666669))
  (BitVec.ofNat (nat_lit 32) (nat_lit 310414836))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3837981436))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2893075925))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1680513387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 978762960)) := (congr (congrArg Merkle.cmrPair s13) s15).trans (by decide +kernel)
private theorem s27 : Merkle.scribeWordCmr 4 0b1001001000101110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3535219865))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3924754990))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1061678464))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1361189323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4281785175))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1477222886))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2681605447))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4158210603)) := (congr (congrArg Merkle.cmrPair s25) s26).trans (by decide +kernel)
private theorem s28 : Merkle.scribeWordCmr 5 0b11010010110110001001001000101110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1860265093))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3698075507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1494805450))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1163490232))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4226429427))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2362400210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2062665091))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2955248946)) := (congr (congrArg Merkle.cmrPair s24) s27).trans (by decide +kernel)
private theorem ty6 : Merkle.typeRoot (.word 6) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4252351704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411387876))
  (BitVec.ofNat (nat_lit 32) (nat_lit 618697352))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2895033385))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1112755905))
  (BitVec.ofNat (nat_lit 32) (nat_lit 161182398))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3457065669))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1201402855)) := (congr (congrArg Merkle.tmrProd ty5) ty5).trans (by decide +kernel)
private theorem s29 : Merkle.scribeWordCmr 6 0b0100000010101111111100101110100111010010110110001001001000101110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3028827824))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1327360586))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4263505744))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3531021957))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4218560234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 430123221))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3820588753))
  (BitVec.ofNat (nat_lit 32) (nat_lit 766600602)) := (congr (congrArg Merkle.cmrPair s19) s28).trans (by decide +kernel)
private theorem s30 : Merkle.scribeWordCmr 2 0b0111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3489762936))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2364297590))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2473099047))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1120431369))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4157043871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2975704608))
  (BitVec.ofNat (nat_lit 32) (nat_lit 141687738))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2291424883)) := (congr (congrArg Merkle.cmrPair s2) s9).trans (by decide +kernel)
private theorem s31 : Merkle.scribeWordCmr 3 0b01000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1930933060))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879817382))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2978697706))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2206872031))
  (BitVec.ofNat (nat_lit 32) (nat_lit 679492280))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2845924517))
  (BitVec.ofNat (nat_lit 32) (nat_lit 992672127))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2485653549)) := (congr (congrArg Merkle.cmrPair s4) s30).trans (by decide +kernel)
private theorem s32 : Merkle.scribeWordCmr 4 0b0100011110101111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773619672))
  (BitVec.ofNat (nat_lit 32) (nat_lit 513911151))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3446652318))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2007020471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 824460111))
  (BitVec.ofNat (nat_lit 32) (nat_lit 191198387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 928959311))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3992121305)) := (congr (congrArg Merkle.cmrPair s31) s11).trans (by decide +kernel)
private theorem s33 : Merkle.scribeWordCmr 3 0b11010100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1738074268))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3158089451))
  (BitVec.ofNat (nat_lit 32) (nat_lit 864301649))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2418006054))
  (BitVec.ofNat (nat_lit 32) (nat_lit 883658408))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3768650328))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2308020622))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1270317493)) := (congr (congrArg Merkle.cmrPair s20) s4).trans (by decide +kernel)
private theorem s34 : Merkle.scribeWordCmr 2 0b0110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2073925156))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2837535200))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3223586915))
  (BitVec.ofNat (nat_lit 32) (nat_lit 69152841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 319777125))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2818106295))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2151106203))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4189104497)) := (congr (congrArg Merkle.cmrPair s2) s7).trans (by decide +kernel)
private theorem s35 : Merkle.scribeWordCmr 3 0b01100100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 140932846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3153912068))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2944670849))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496467872))
  (BitVec.ofNat (nat_lit 32) (nat_lit 383043711))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2771589084))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3168440198))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2222613159)) := (congr (congrArg Merkle.cmrPair s34) s4).trans (by decide +kernel)
private theorem s36 : Merkle.scribeWordCmr 4 0b1101010001100100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 578235061))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1221323906))
  (BitVec.ofNat (nat_lit 32) (nat_lit 453186052))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2249922201))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3393388454))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2612178022))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3921687506))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1999608710)) := (congr (congrArg Merkle.cmrPair s33) s35).trans (by decide +kernel)
private theorem s37 : Merkle.scribeWordCmr 5 0b01000111101011111101010001100100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 475299734))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3937360443))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4052975865))
  (BitVec.ofNat (nat_lit 32) (nat_lit 669097395))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2782984105))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1201616750))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2919519869))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2545175356)) := (congr (congrArg Merkle.cmrPair s32) s36).trans (by decide +kernel)
private theorem s38 : Merkle.scribeWordCmr 3 0b10001110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2096890673))
  (BitVec.ofNat (nat_lit 32) (nat_lit 178513602))
  (BitVec.ofNat (nat_lit 32) (nat_lit 782995221))
  (BitVec.ofNat (nat_lit 32) (nat_lit 190385743))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2494606385))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1066811493))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2374242885))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3724208643)) := (congr (congrArg Merkle.cmrPair s22) s15).trans (by decide +kernel)
private theorem s39 : Merkle.scribeWordCmr 3 0b01101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3171343160))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1658273237))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2263793393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1302347688))
  (BitVec.ofNat (nat_lit 32) (nat_lit 915663429))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822988873))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2862593869))
  (BitVec.ofNat (nat_lit 32) (nat_lit 145250717)) := (congr (congrArg Merkle.cmrPair s34) s16).trans (by decide +kernel)
private theorem s40 : Merkle.scribeWordCmr 4 0b1000111001101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3423137453))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1857706421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1608871478))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3980561989))
  (BitVec.ofNat (nat_lit 32) (nat_lit 27467903))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2336081842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2625670771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 766475827)) := (congr (congrArg Merkle.cmrPair s38) s39).trans (by decide +kernel)
private theorem s41 : Merkle.scribeWordCmr 3 0b01100111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3532675739))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3846288782))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3201242212))
  (BitVec.ofNat (nat_lit 32) (nat_lit 132046742))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1467661691))
  (BitVec.ofNat (nat_lit 32) (nat_lit 202811707))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3310614612))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2983719582)) := (congr (congrArg Merkle.cmrPair s34) s30).trans (by decide +kernel)
private theorem s42 : Merkle.scribeWordCmr 3 0b01001001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 280779439))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2922012131))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1942487064))
  (BitVec.ofNat (nat_lit 32) (nat_lit 963907808))
  (BitVec.ofNat (nat_lit 32) (nat_lit 678377524))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3212710403))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2758963280))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2125876805)) := (congr (congrArg Merkle.cmrPair s4) s16).trans (by decide +kernel)
private theorem s43 : Merkle.scribeWordCmr 4 0b0110011101001001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 901772091))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1893767791))
  (BitVec.ofNat (nat_lit 32) (nat_lit 33069269))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4170927712))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2516678959))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2156648660))
  (BitVec.ofNat (nat_lit 32) (nat_lit 789672882))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2649667860)) := (congr (congrArg Merkle.cmrPair s41) s42).trans (by decide +kernel)
private theorem s44 : Merkle.scribeWordCmr 5 0b10001110011010010110011101001001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1403512342))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1165055964))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2905180826))
  (BitVec.ofNat (nat_lit 32) (nat_lit 739203609))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3942559865))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1335822670))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4224917261))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221114563)) := (congr (congrArg Merkle.cmrPair s40) s43).trans (by decide +kernel)
private theorem s45 : Merkle.scribeWordCmr 6 0b0100011110101111110101000110010010001110011010010110011101001001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 391140354))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1824322179))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1999514181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3008155881))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1167245293))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1666799997))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2514805682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3878037010)) := (congr (congrArg Merkle.cmrPair s37) s44).trans (by decide +kernel)
private theorem ty7 : Merkle.typeRoot (.word 7) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3818181280))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1366127501))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1845778873))
  (BitVec.ofNat (nat_lit 32) (nat_lit 464575815))
  (BitVec.ofNat (nat_lit 32) (nat_lit 487434871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2524030257))
  (BitVec.ofNat (nat_lit 32) (nat_lit 996283406))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3339330158)) := (congr (congrArg Merkle.tmrProd ty6) ty6).trans (by decide +kernel)
private theorem s46 : Merkle.scribeWordCmr 7 0b01000000101011111111001011101001110100101101100010010010001011100100011110101111110101000110010010001110011010010110011101001001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 727650362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2559696284))
  (BitVec.ofNat (nat_lit 32) (nat_lit 542791712))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1469254151))
  (BitVec.ofNat (nat_lit 32) (nat_lit 63294068))
  (BitVec.ofNat (nat_lit 32) (nat_lit 453605595))
  (BitVec.ofNat (nat_lit 32) (nat_lit 471050859))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1834540147)) := (congr (congrArg Merkle.cmrPair s29) s45).trans (by decide +kernel)
private theorem s47 : Merkle.scribeWordCmr 2 0b0001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2769263315))
  (BitVec.ofNat (nat_lit 32) (nat_lit 796629248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1276973908))
  (BitVec.ofNat (nat_lit 32) (nat_lit 481501227))
  (BitVec.ofNat (nat_lit 32) (nat_lit 552455098))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3746615394))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4038370541))
  (BitVec.ofNat (nat_lit 32) (nat_lit 192157001)) := (congr (congrArg Merkle.cmrPair s3) s2).trans (by decide +kernel)
private theorem s48 : Merkle.scribeWordCmr 3 0b01110001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2356212287))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3177483837))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2181833431))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4206498106))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2926405157))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3912081152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3041143831))
  (BitVec.ofNat (nat_lit 32) (nat_lit 791470303)) := (congr (congrArg Merkle.cmrPair s30) s47).trans (by decide +kernel)
private theorem s49 : Merkle.scribeWordCmr 2 0b0101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1625328528))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2326556233))
  (BitVec.ofNat (nat_lit 32) (nat_lit 606792365))
  (BitVec.ofNat (nat_lit 32) (nat_lit 361247088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1302817426))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3273224660))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3094887863))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2008915161)) := (congr (congrArg Merkle.cmrPair s2) s2).trans (by decide +kernel)
private theorem s50 : Merkle.scribeWordCmr 3 0b01011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 56576179))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2829180668))
  (BitVec.ofNat (nat_lit 32) (nat_lit 630454327))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3412393588))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3846761393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1768334992))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2328760762))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1387282268)) := (congr (congrArg Merkle.cmrPair s49) s22).trans (by decide +kernel)
private theorem s51 : Merkle.scribeWordCmr 4 0b0111000101011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 815136841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2071861759))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2311101736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 693712334))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2179814249))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3185457550))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3493628056))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4137723520)) := (congr (congrArg Merkle.cmrPair s48) s50).trans (by decide +kernel)
private theorem s52 : Merkle.scribeWordCmr 3 0b01111000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1263213312))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2105842768))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4085176704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1486994879))
  (BitVec.ofNat (nat_lit 32) (nat_lit 740302543))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3723911799))
  (BitVec.ofNat (nat_lit 32) (nat_lit 623145189))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2422299224)) := (congr (congrArg Merkle.cmrPair s30) s22).trans (by decide +kernel)
private theorem s53 : Merkle.scribeWordCmr 3 0b01011111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1814170986))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1660811649))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2871196944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255046860))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1123296624))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2099260364))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2340838113))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2885180823)) := (congr (congrArg Merkle.cmrPair s49) s10).trans (by decide +kernel)
private theorem s54 : Merkle.scribeWordCmr 4 0b0111100001011111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3237183562))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2566289827))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3129397274))
  (BitVec.ofNat (nat_lit 32) (nat_lit 182101522))
  (BitVec.ofNat (nat_lit 32) (nat_lit 837845824))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2159194936))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1542140681))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4239702495)) := (congr (congrArg Merkle.cmrPair s52) s53).trans (by decide +kernel)
private theorem s55 : Merkle.scribeWordCmr 5 0b01110001010110000111100001011111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1318964082))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424444637))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2617119335))
  (BitVec.ofNat (nat_lit 32) (nat_lit 569633353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 626544236))
  (BitVec.ofNat (nat_lit 32) (nat_lit 201815322))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144733167))
  (BitVec.ofNat (nat_lit 32) (nat_lit 784416147)) := (congr (congrArg Merkle.cmrPair s51) s54).trans (by decide +kernel)
private theorem s56 : Merkle.scribeWordCmr 2 0b1011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1397439627))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3779437364))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1998977330))
  (BitVec.ofNat (nat_lit 32) (nat_lit 337628164))
  (BitVec.ofNat (nat_lit 32) (nat_lit 82881107))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1122900207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2784795211))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3327795911)) := (congr (congrArg Merkle.cmrPair s7) s9).trans (by decide +kernel)
private theorem s57 : Merkle.scribeWordCmr 3 0b10111101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1009328710))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1647990880))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1680669505))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4095694549))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2652484421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1810866969))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3073873837))
  (BitVec.ofNat (nat_lit 32) (nat_lit 357795956)) := (congr (congrArg Merkle.cmrPair s56) s20).trans (by decide +kernel)
private theorem s58 : Merkle.scribeWordCmr 3 0b00011101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2693620788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 56557767))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1113345612))
  (BitVec.ofNat (nat_lit 32) (nat_lit 884742191))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2282252657))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1770099605))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2240834727))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1944443783)) := (congr (congrArg Merkle.cmrPair s47) s20).trans (by decide +kernel)
private theorem s59 : Merkle.scribeWordCmr 4 0b1011110100011101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1475476615))
  (BitVec.ofNat (nat_lit 32) (nat_lit 479186823))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2509301168))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3885833735))
  (BitVec.ofNat (nat_lit 32) (nat_lit 424907538))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3827123204))
  (BitVec.ofNat (nat_lit 32) (nat_lit 151809919))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1432660389)) := (congr (congrArg Merkle.cmrPair s57) s58).trans (by decide +kernel)
private theorem s60 : Merkle.scribeWordCmr 3 0b10101000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 209914304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3390017016))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1058448046))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1908447056))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369901613))
  (BitVec.ofNat (nat_lit 32) (nat_lit 386868434))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3348448739))
  (BitVec.ofNat (nat_lit 32) (nat_lit 677166875)) := (congr (congrArg Merkle.cmrPair s8) s22).trans (by decide +kernel)
private theorem s61 : Merkle.scribeWordCmr 3 0b01110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3391743732))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3097462431))
  (BitVec.ofNat (nat_lit 32) (nat_lit 540615558))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3821677509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2125481612))
  (BitVec.ofNat (nat_lit 32) (nat_lit 401839169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1782872444))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2702713419)) := (congr (congrArg Merkle.cmrPair s30) s5).trans (by decide +kernel)
private theorem s62 : Merkle.scribeWordCmr 4 0b1010100001110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 827191056))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3150021735))
  (BitVec.ofNat (nat_lit 32) (nat_lit 10272303))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2557468377))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1340089466))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3572002176))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3764689903))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2020285547)) := (congr (congrArg Merkle.cmrPair s60) s61).trans (by decide +kernel)
private theorem s63 : Merkle.scribeWordCmr 5 0b10111101000111011010100001110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1527120159))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3119291875))
  (BitVec.ofNat (nat_lit 32) (nat_lit 433655869))
  (BitVec.ofNat (nat_lit 32) (nat_lit 273162575))
  (BitVec.ofNat (nat_lit 32) (nat_lit 27956367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4155119240))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3986750022))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3982323647)) := (congr (congrArg Merkle.cmrPair s59) s62).trans (by decide +kernel)
private theorem s64 : Merkle.scribeWordCmr 6 0b0111000101011000011110000101111110111101000111011010100001110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3655393646))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2551558525))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2366844980))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2747426548))
  (BitVec.ofNat (nat_lit 32) (nat_lit 448999298))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3437313369))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2672117773))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2374641142)) := (congr (congrArg Merkle.cmrPair s55) s63).trans (by decide +kernel)
private theorem s65 : Merkle.scribeWordCmr 3 0b11100111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3549762742))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3881751110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3768939213))
  (BitVec.ofNat (nat_lit 32) (nat_lit 480858658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 712829120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2043464861))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1212330459))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3382027898)) := (congr (congrArg Merkle.cmrPair s15) s30).trans (by decide +kernel)
private theorem s66 : Merkle.scribeWordCmr 3 0b00010001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2263794184))
  (BitVec.ofNat (nat_lit 32) (nat_lit 561568149))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1520998195))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1785875449))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1711120227))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907761753))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001413277))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1359306114)) := (congr (congrArg Merkle.cmrPair s47) s47).trans (by decide +kernel)
private theorem s67 : Merkle.scribeWordCmr 4 0b1110011100010001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 906164475))
  (BitVec.ofNat (nat_lit 32) (nat_lit 272673855))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2387717451))
  (BitVec.ofNat (nat_lit 32) (nat_lit 868992094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1556662677))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3363274277))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2166671290))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1569780090)) := (congr (congrArg Merkle.cmrPair s65) s66).trans (by decide +kernel)
private theorem s68 : Merkle.scribeWordCmr 3 0b00000010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2807002067))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1905412741))
  (BitVec.ofNat (nat_lit 32) (nat_lit 875366566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 142792004))
  (BitVec.ofNat (nat_lit 32) (nat_lit 984730307))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3737001861))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3448581002))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1895801524)) := (congr (congrArg Merkle.cmrPair s5) s13).trans (by decide +kernel)
private theorem s69 : Merkle.scribeWordCmr 3 0b01100110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2027930149))
  (BitVec.ofNat (nat_lit 32) (nat_lit 964528104))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2455284475))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2964232570))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3620972071))
  (BitVec.ofNat (nat_lit 32) (nat_lit 103326509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2118431393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 892058815)) := (congr (congrArg Merkle.cmrPair s34) s34).trans (by decide +kernel)
private theorem s70 : Merkle.scribeWordCmr 4 0b0000001001100110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2005768290))
  (BitVec.ofNat (nat_lit 32) (nat_lit 218234587))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3743838413))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3791213324))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2448807298))
  (BitVec.ofNat (nat_lit 32) (nat_lit 527492413))
  (BitVec.ofNat (nat_lit 32) (nat_lit 144738284))
  (BitVec.ofNat (nat_lit 32) (nat_lit 711809036)) := (congr (congrArg Merkle.cmrPair s68) s69).trans (by decide +kernel)
private theorem s71 : Merkle.scribeWordCmr 5 0b11100111000100010000001001100110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1590339066))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1430232609))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4240157546))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1187049127))
  (BitVec.ofNat (nat_lit 32) (nat_lit 132226329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2922692906))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1337894498))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3591557603)) := (congr (congrArg Merkle.cmrPair s67) s70).trans (by decide +kernel)
private theorem s72 : Merkle.scribeWordCmr 3 0b10111111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2574005347))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1041129315))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2533830839))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3241839114))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3864708104))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1216523030))
  (BitVec.ofNat (nat_lit 32) (nat_lit 996730348))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3462489632)) := (congr (congrArg Merkle.cmrPair s56) s10).trans (by decide +kernel)
private theorem s73 : Merkle.scribeWordCmr 3 0b10010100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941329993))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3884166339))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3345397054))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3300413874))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3087884049))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3978438899))
  (BitVec.ofNat (nat_lit 32) (nat_lit 189784944))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1808733754)) := (congr (congrArg Merkle.cmrPair s16) s4).trans (by decide +kernel)
private theorem s74 : Merkle.scribeWordCmr 4 0b1011111110010100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 63476529))
  (BitVec.ofNat (nat_lit 32) (nat_lit 512478411))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4270813645))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3617793707))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3565531845))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1121137820))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3605435983))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2391801938)) := (congr (congrArg Merkle.cmrPair s72) s73).trans (by decide +kernel)
private theorem s75 : Merkle.scribeWordCmr 3 0b01001000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1492904521))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1510307231))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2294489493))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597805871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2636983191))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1168861589))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4198707452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 321609471)) := (congr (congrArg Merkle.cmrPair s4) s22).trans (by decide +kernel)
private theorem s76 : Merkle.scribeWordCmr 3 0b10000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2252964121))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1489901524))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4037223429))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4275695422))
  (BitVec.ofNat (nat_lit 32) (nat_lit 904978267))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2282347594))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2703287934))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1038813250)) := (congr (congrArg Merkle.cmrPair s22) s5).trans (by decide +kernel)
private theorem s77 : Merkle.scribeWordCmr 4 0b0100100010000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1685861145))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3620167662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2217605631))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1782133226))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2056169008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3127230147))
  (BitVec.ofNat (nat_lit 32) (nat_lit 365036890))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3799792228)) := (congr (congrArg Merkle.cmrPair s75) s76).trans (by decide +kernel)
private theorem s78 : Merkle.scribeWordCmr 5 0b10111111100101000100100010000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 151082015))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3640878485))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3545642646))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1134908221))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3951093765))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692524569))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1956729176))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1025069664)) := (congr (congrArg Merkle.cmrPair s74) s77).trans (by decide +kernel)
private theorem s79 : Merkle.scribeWordCmr 6 0b1110011100010001000000100110011010111111100101000100100010000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1975588495))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4057644998))
  (BitVec.ofNat (nat_lit 32) (nat_lit 107351644))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3842181774))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2110434774))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3402867846))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3871779071))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2734716876)) := (congr (congrArg Merkle.cmrPair s71) s78).trans (by decide +kernel)
private theorem s80 : Merkle.scribeWordCmr 7 0b01110001010110000111100001011111101111010001110110101000011100001110011100010001000000100110011010111111100101000100100010000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1235572364))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1159079902))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1755948434))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1081308983))
  (BitVec.ofNat (nat_lit 32) (nat_lit 819798964))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2294431549))
  (BitVec.ofNat (nat_lit 32) (nat_lit 547934932))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2027886766)) := (congr (congrArg Merkle.cmrPair s64) s79).trans (by decide +kernel)
private theorem ty8 : Merkle.typeRoot (.word 8) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3838079629))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2271693246))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192742551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3752711212))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3798484048))
  (BitVec.ofNat (nat_lit 32) (nat_lit 227984873))
  (BitVec.ofNat (nat_lit 32) (nat_lit 341923664))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2394491279)) := (congr (congrArg Merkle.tmrProd ty7) ty7).trans (by decide +kernel)
private theorem s81 : Merkle.scribeWordCmr 8 0b0100000010101111111100101110100111010010110110001001001000101110010001111010111111010100011001001000111001101001011001110100100101110001010110000111100001011111101111010001110110101000011100001110011100010001000000100110011010111111100101000100100010000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3342313137))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3398826729))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1536105377))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1903581703))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2533564604))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1641656262))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001278364))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2310877916)) := (congr (congrArg Merkle.cmrPair s46) s80).trans (by decide +kernel)
private theorem mid81 : SHA256.compressHalf Merkle.identityIv (Merkle.scribeWordCmr 8 0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2636708780))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2019804248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2796138033))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2736286171))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2170309360))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3877452465))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3936292539))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3109795598)) :=
  (congrArg (SHA256.compressHalf Merkle.identityIv) s81).trans (by decide +kernel)
private theorem ihr81 : Merkle.ihrFinalize (Merkle.scribeWordCmr 8 0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880) (Merkle.typeRoot .unit) (Merkle.typeRoot (.word 8)) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3958392378))
  (BitVec.ofNat (nat_lit 32) (nat_lit 652152834))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1540484727))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4281206722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 922294726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2755737237))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1529361046))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1822604667)) :=
  (congr (congrArg (fun x => SHA256.compress2x32 x Merkle.tmrUnit) mid81) ty8).trans (by decide +kernel)

def n264 : Simplicity2Lean.Skel Simplicity.ElementsJet := .word 8 0x40aff2e9d2d8922e47afd4648e6967497158785fbd1da870e7110266bf944880
theorem cmr_n264 : n264.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2257289113))
  (BitVec.ofNat (nat_lit 32) (nat_lit 528938665))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1866842885))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3906239704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1351501640))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1074187831))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3415660915))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3234098653)) := (congrArg (Merkle.cmrJet 256) ihr81).trans (by decide +kernel)

def n265 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n263 n264
theorem cmr_n265 : n265.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1202193865))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2214704295))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2494460545))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1307190954))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2686421202))
  (BitVec.ofNat (nat_lit 32) (nat_lit 11574963))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1493907236))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1683896256)) := (congr (congrArg Merkle.cmrComp cmr_n263) cmr_n264).trans (by decide +kernel)

def n266 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n266 : n266.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n267 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n265 n266
theorem cmr_n267 : n267.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 35540856))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3526151907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2429459571))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3988921129))
  (BitVec.ofNat (nat_lit 32) (nat_lit 802947591))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1875248525))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2334581126))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2622184830)) := (congr (congrArg Merkle.cmrPair cmr_n265) cmr_n266).trans (by decide +kernel)

def n268 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n177
theorem cmr_n268 : n268.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n177).trans (by decide +kernel)

def n269 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n269 : n269.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748))
  (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n270 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n269
theorem cmr_n270 : n270.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n269).trans (by decide +kernel)

def n271 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n270
theorem cmr_n271 : n271.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n270).trans (by decide +kernel)

def n272 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n272 : n272.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n273 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n269 n272
theorem cmr_n273 : n273.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 591155893))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3746694514))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3289689025))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3917944817))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3499127464))
  (BitVec.ofNat (nat_lit 32) (nat_lit 360118238))
  (BitVec.ofNat (nat_lit 32) (nat_lit 389617046))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2172003701)) := (congr (congrArg Merkle.cmrPair cmr_n269) cmr_n272).trans (by decide +kernel)
private theorem zeroFail : Merkle.cmrFail .zero .zero = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1950562760))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1508376431))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2368993711))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2805413089))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3372771407))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4007431245))
  (BitVec.ofNat (nat_lit 32) (nat_lit 174133971))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3207992087)) := by decide +kernel

def n274 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n252 (.fail .zero .zero)
theorem cmr_n274 : n274.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3098665939))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2168984826))
  (BitVec.ofNat (nat_lit 32) (nat_lit 259038183))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3380201344))
  (BitVec.ofNat (nat_lit 32) (nat_lit 667959162))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2236070096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2429835161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2176622240)) := (congr (congrArg Merkle.cmrCase cmr_n252) zeroFail).trans (by decide +kernel)

def n275 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n273 n274
theorem cmr_n275 : n275.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 91545395))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1713984152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 291866655))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2813585575))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2961843750))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1218723073))
  (BitVec.ofNat (nat_lit 32) (nat_lit 942001837))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2602162569)) := (congr (congrArg Merkle.cmrComp cmr_n273) cmr_n274).trans (by decide +kernel)

def n276 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n271 n275
theorem cmr_n276 : n276.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 94270461))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1905113606))
  (BitVec.ofNat (nat_lit 32) (nat_lit 760454908))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3829215695))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3952839046))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3864705700))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3458991879))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2223776683)) := (congr (congrArg Merkle.cmrComp cmr_n271) cmr_n275).trans (by decide +kernel)

def n277 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n268 n276
theorem cmr_n277 : n277.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 202249703))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1179752551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2300822688))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3419669185))
  (BitVec.ofNat (nat_lit 32) (nat_lit 644353246))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1069170003))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1308827799))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3247361483)) := (congr (congrArg Merkle.cmrPair cmr_n268) cmr_n276).trans (by decide +kernel)

def n278 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.eq256))
theorem cmr_n278 : n278.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2005734662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3342193271))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1804930988))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4022426038))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2027864120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 684655219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4008338601))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3667444012)) := by decide +kernel

def n279 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n277 n278
theorem cmr_n279 : n279.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3602607649))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3381378892))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1804172794))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1931789181))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4105721462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3350017509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2365231857))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2571901761)) := (congr (congrArg Merkle.cmrComp cmr_n277) cmr_n278).trans (by decide +kernel)

def n280 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.verify))
theorem cmr_n280 : n280.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 876506561))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1799312104))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1044073676))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2579023609))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1778864099))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2570222323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1690052702))
  (BitVec.ofNat (nat_lit 32) (nat_lit 697779618)) := by decide +kernel

def n281 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n279 n280
theorem cmr_n281 : n281.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2272984112))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3722075484))
  (BitVec.ofNat (nat_lit 32) (nat_lit 649173362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2970240202))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3287646487))
  (BitVec.ofNat (nat_lit 32) (nat_lit 552940043))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2510575137))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3861855214)) := (congr (congrArg Merkle.cmrComp cmr_n279) cmr_n280).trans (by decide +kernel)

def n282 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n282 : n282.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756))
  (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n283 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n281 n282
theorem cmr_n283 : n283.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4246971717))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1696295871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2476944673))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2475414430))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4016463504))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2750217218))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3520785025))
  (BitVec.ofNat (nat_lit 32) (nat_lit 918410901)) := (congr (congrArg Merkle.cmrPair cmr_n281) cmr_n282).trans (by decide +kernel)

def n284 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n3
theorem cmr_n284 : n284.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n3).trans (by decide +kernel)

def n285 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n283 n284
theorem cmr_n285 : n285.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 609665414))
  (BitVec.ofNat (nat_lit 32) (nat_lit 736516361))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1449034239))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1080995017))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3967561170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2446170421))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2918647713))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2712962752)) := (congr (congrArg Merkle.cmrComp cmr_n283) cmr_n284).trans (by decide +kernel)

def n286 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n267 n285
theorem cmr_n286 : n286.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2031486041))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1230015782))
  (BitVec.ofNat (nat_lit 32) (nat_lit 76163381))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2188258700))
  (BitVec.ofNat (nat_lit 32) (nat_lit 177894155))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3049192999))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2084025949))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3984281068)) := (congr (congrArg Merkle.cmrComp cmr_n267) cmr_n285).trans (by decide +kernel)

def n287 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n262 n286
theorem cmr_n287 : n287.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1791514715))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1429699387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4095671643))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3711378201))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2055271859))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1617596256))
  (BitVec.ofNat (nat_lit 32) (nat_lit 997722602))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3490951795)) := (congr (congrArg Merkle.cmrComp cmr_n262) cmr_n286).trans (by decide +kernel)

def n288 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n4 n287
theorem cmr_n288 : n288.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2559339898))
  (BitVec.ofNat (nat_lit 32) (nat_lit 475005216))
  (BitVec.ofNat (nat_lit 32) (nat_lit 676478443))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3370932060))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3915980996))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1782969955))
  (BitVec.ofNat (nat_lit 32) (nat_lit 85631792))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2674902329)) := (congr (congrArg Merkle.cmrComp cmr_n4) cmr_n287).trans (by decide +kernel)

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2559339898))
  (BitVec.ofNat (nat_lit 32) (nat_lit 475005216))
  (BitVec.ofNat (nat_lit 32) (nat_lit 676478443))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3370932060))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3915980996))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1782969955))
  (BitVec.ofNat (nat_lit 32) (nat_lit 85631792))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2674902329))
def skel : Simplicity2Lean.Skel Simplicity.ElementsJet := n288
theorem skel_cmr : skel.cmr Simplicity.ElementsJet.jetRoot = cmr := cmr_n288

end Examples.HashLoop
