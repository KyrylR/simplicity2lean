import Simplicity2Lean.Elements
open Simplicity
namespace Examples.P2MS


def n0 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n0 : n0.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830)) (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319)) (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679)) (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756)) (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel
private theorem ty0 : Merkle.typeRoot (.word 0) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2287608542)) (BitVec.ofNat (nat_lit 32) (nat_lit 1054555968))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3674606018)) (BitVec.ofNat (nat_lit 32) (nat_lit 1076047935))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3966207934)) (BitVec.ofNat (nat_lit 32) (nat_lit 1296638436))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1592383875)) (BitVec.ofNat (nat_lit 32) (nat_lit 2897598621)) := by decide +kernel
private theorem s0 : Merkle.scribeWordCmr 0 0b0 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290200565)) (BitVec.ofNat (nat_lit 32) (nat_lit 369934537))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4176276184)) (BitVec.ofNat (nat_lit 32) (nat_lit 3020028567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4009098336)) (BitVec.ofNat (nat_lit 32) (nat_lit 1965988050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1196825165)) (BitVec.ofNat (nat_lit 32) (nat_lit 2798556766)) := by decide +kernel
private theorem s1 : Merkle.scribeWordCmr 0 0b1 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2688781170)) (BitVec.ofNat (nat_lit 32) (nat_lit 910717563))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1059919967)) (BitVec.ofNat (nat_lit 32) (nat_lit 3449121248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 581191566)) (BitVec.ofNat (nat_lit 32) (nat_lit 2992627621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 954910109)) (BitVec.ofNat (nat_lit 32) (nat_lit 2172399900)) := by decide +kernel
private theorem ty1 : Merkle.typeRoot (.word 1) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1428339228)) (BitVec.ofNat (nat_lit 32) (nat_lit 2458471922))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1461964779)) (BitVec.ofNat (nat_lit 32) (nat_lit 1525832180))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3311033596)) (BitVec.ofNat (nat_lit 32) (nat_lit 2181092763))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2903073945)) (BitVec.ofNat (nat_lit 32) (nat_lit 2140875524)) := (congr (congrArg Merkle.tmrProd ty0) ty0).trans (by decide +kernel)
private theorem s2 : Merkle.scribeWordCmr 1 0b01 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3366780190)) (BitVec.ofNat (nat_lit 32) (nat_lit 3275105875))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3574689412)) (BitVec.ofNat (nat_lit 32) (nat_lit 517064790))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1453437248)) (BitVec.ofNat (nat_lit 32) (nat_lit 1260857436))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3579327122)) (BitVec.ofNat (nat_lit 32) (nat_lit 2258484896)) := (congr (congrArg Merkle.cmrPair s0) s1).trans (by decide +kernel)
private theorem s3 : Merkle.scribeWordCmr 1 0b11 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3403674914)) (BitVec.ofNat (nat_lit 32) (nat_lit 3996601394))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2678604928)) (BitVec.ofNat (nat_lit 32) (nat_lit 2059589863))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1077200367)) (BitVec.ofNat (nat_lit 32) (nat_lit 430178371))
  (BitVec.ofNat (nat_lit 32) (nat_lit 346016797)) (BitVec.ofNat (nat_lit 32) (nat_lit 1578418891)) := (congr (congrArg Merkle.cmrPair s1) s1).trans (by decide +kernel)
private theorem ty2 : Merkle.typeRoot (.word 2) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4196973215)) (BitVec.ofNat (nat_lit 32) (nat_lit 252163322))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3839723043)) (BitVec.ofNat (nat_lit 32) (nat_lit 1631654655))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1001368546)) (BitVec.ofNat (nat_lit 32) (nat_lit 2621529390))
  (BitVec.ofNat (nat_lit 32) (nat_lit 203346884)) (BitVec.ofNat (nat_lit 32) (nat_lit 324085984)) := (congr (congrArg Merkle.tmrProd ty1) ty1).trans (by decide +kernel)
private theorem s4 : Merkle.scribeWordCmr 2 0b0111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3489762936)) (BitVec.ofNat (nat_lit 32) (nat_lit 2364297590))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2473099047)) (BitVec.ofNat (nat_lit 32) (nat_lit 1120431369))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4157043871)) (BitVec.ofNat (nat_lit 32) (nat_lit 2975704608))
  (BitVec.ofNat (nat_lit 32) (nat_lit 141687738)) (BitVec.ofNat (nat_lit 32) (nat_lit 2291424883)) := (congr (congrArg Merkle.cmrPair s2) s3).trans (by decide +kernel)
private theorem s5 : Merkle.scribeWordCmr 1 0b10 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3227387552)) (BitVec.ofNat (nat_lit 32) (nat_lit 1501191334))
  (BitVec.ofNat (nat_lit 32) (nat_lit 939735034)) (BitVec.ofNat (nat_lit 32) (nat_lit 2665885292))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1969979577)) (BitVec.ofNat (nat_lit 32) (nat_lit 2384915502))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1289258317)) (BitVec.ofNat (nat_lit 32) (nat_lit 1403337953)) := (congr (congrArg Merkle.cmrPair s1) s0).trans (by decide +kernel)
private theorem s6 : Merkle.scribeWordCmr 2 0b1001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1888545787)) (BitVec.ofNat (nat_lit 32) (nat_lit 2721843340))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3568502026)) (BitVec.ofNat (nat_lit 32) (nat_lit 4204143726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3201992128)) (BitVec.ofNat (nat_lit 32) (nat_lit 1879980773))
  (BitVec.ofNat (nat_lit 32) (nat_lit 993140521)) (BitVec.ofNat (nat_lit 32) (nat_lit 1685100528)) := (congr (congrArg Merkle.cmrPair s5) s2).trans (by decide +kernel)
private theorem ty3 : Merkle.typeRoot (.word 3) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3544442069)) (BitVec.ofNat (nat_lit 32) (nat_lit 4205104804))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1270288879)) (BitVec.ofNat (nat_lit 32) (nat_lit 1260099255))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3774555855)) (BitVec.ofNat (nat_lit 32) (nat_lit 2824508932))
  (BitVec.ofNat (nat_lit 32) (nat_lit 968524888)) (BitVec.ofNat (nat_lit 32) (nat_lit 3233203651)) := (congr (congrArg Merkle.tmrProd ty2) ty2).trans (by decide +kernel)
private theorem s7 : Merkle.scribeWordCmr 3 0b01111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 407599946)) (BitVec.ofNat (nat_lit 32) (nat_lit 2670493697))
  (BitVec.ofNat (nat_lit 32) (nat_lit 795120834)) (BitVec.ofNat (nat_lit 32) (nat_lit 2582366867))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2477375349)) (BitVec.ofNat (nat_lit 32) (nat_lit 410903681))
  (BitVec.ofNat (nat_lit 32) (nat_lit 28526094)) (BitVec.ofNat (nat_lit 32) (nat_lit 1497990888)) := (congr (congrArg Merkle.cmrPair s4) s6).trans (by decide +kernel)
private theorem s8 : Merkle.scribeWordCmr 2 0b1011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1397439627)) (BitVec.ofNat (nat_lit 32) (nat_lit 3779437364))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1998977330)) (BitVec.ofNat (nat_lit 32) (nat_lit 337628164))
  (BitVec.ofNat (nat_lit 32) (nat_lit 82881107)) (BitVec.ofNat (nat_lit 32) (nat_lit 1122900207))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2784795211)) (BitVec.ofNat (nat_lit 32) (nat_lit 3327795911)) := (congr (congrArg Merkle.cmrPair s5) s3).trans (by decide +kernel)
private theorem s9 : Merkle.scribeWordCmr 2 0b1110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3107795993)) (BitVec.ofNat (nat_lit 32) (nat_lit 430838909))
  (BitVec.ofNat (nat_lit 32) (nat_lit 811288442)) (BitVec.ofNat (nat_lit 32) (nat_lit 1264195368))
  (BitVec.ofNat (nat_lit 32) (nat_lit 798183444)) (BitVec.ofNat (nat_lit 32) (nat_lit 473434367))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3370079795)) (BitVec.ofNat (nat_lit 32) (nat_lit 1693906006)) := (congr (congrArg Merkle.cmrPair s3) s5).trans (by decide +kernel)
private theorem s10 : Merkle.scribeWordCmr 3 0b10111110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3284018048)) (BitVec.ofNat (nat_lit 32) (nat_lit 3139579072))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3802764892)) (BitVec.ofNat (nat_lit 32) (nat_lit 584723081))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1311567816)) (BitVec.ofNat (nat_lit 32) (nat_lit 854004990))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2249143445)) (BitVec.ofNat (nat_lit 32) (nat_lit 4031470489)) := (congr (congrArg Merkle.cmrPair s8) s9).trans (by decide +kernel)
private theorem ty4 : Merkle.typeRoot (.word 4) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1653356063)) (BitVec.ofNat (nat_lit 32) (nat_lit 164310619))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2866398903)) (BitVec.ofNat (nat_lit 32) (nat_lit 648673941))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3520751481)) (BitVec.ofNat (nat_lit 32) (nat_lit 2128760015))
  (BitVec.ofNat (nat_lit 32) (nat_lit 21040279)) (BitVec.ofNat (nat_lit 32) (nat_lit 2470024448)) := (congr (congrArg Merkle.tmrProd ty3) ty3).trans (by decide +kernel)
private theorem s11 : Merkle.scribeWordCmr 4 0b0111100110111110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2145395132)) (BitVec.ofNat (nat_lit 32) (nat_lit 482679048))
  (BitVec.ofNat (nat_lit 32) (nat_lit 875649706)) (BitVec.ofNat (nat_lit 32) (nat_lit 3004435518))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692346489)) (BitVec.ofNat (nat_lit 32) (nat_lit 3879968009))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2146663825)) (BitVec.ofNat (nat_lit 32) (nat_lit 1586514662)) := (congr (congrArg Merkle.cmrPair s7) s10).trans (by decide +kernel)
private theorem s12 : Merkle.scribeWordCmr 2 0b0110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2073925156)) (BitVec.ofNat (nat_lit 32) (nat_lit 2837535200))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3223586915)) (BitVec.ofNat (nat_lit 32) (nat_lit 69152841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 319777125)) (BitVec.ofNat (nat_lit 32) (nat_lit 2818106295))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2151106203)) (BitVec.ofNat (nat_lit 32) (nat_lit 4189104497)) := (congr (congrArg Merkle.cmrPair s2) s5).trans (by decide +kernel)
private theorem s13 : Merkle.scribeWordCmr 3 0b01100110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2027930149)) (BitVec.ofNat (nat_lit 32) (nat_lit 964528104))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2455284475)) (BitVec.ofNat (nat_lit 32) (nat_lit 2964232570))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3620972071)) (BitVec.ofNat (nat_lit 32) (nat_lit 103326509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2118431393)) (BitVec.ofNat (nat_lit 32) (nat_lit 892058815)) := (congr (congrArg Merkle.cmrPair s12) s12).trans (by decide +kernel)
private theorem s14 : Merkle.scribeWordCmr 3 0b01111110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2434783251)) (BitVec.ofNat (nat_lit 32) (nat_lit 2528987010))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3802784475)) (BitVec.ofNat (nat_lit 32) (nat_lit 2860168645))
  (BitVec.ofNat (nat_lit 32) (nat_lit 388815689)) (BitVec.ofNat (nat_lit 32) (nat_lit 1321521909))
  (BitVec.ofNat (nat_lit 32) (nat_lit 631057434)) (BitVec.ofNat (nat_lit 32) (nat_lit 3518097470)) := (congr (congrArg Merkle.cmrPair s4) s9).trans (by decide +kernel)
private theorem s15 : Merkle.scribeWordCmr 4 0b0110011001111110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 234839780)) (BitVec.ofNat (nat_lit 32) (nat_lit 719059525))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3311916715)) (BitVec.ofNat (nat_lit 32) (nat_lit 2800198812))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3120308642)) (BitVec.ofNat (nat_lit 32) (nat_lit 3199291284))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1369369100)) (BitVec.ofNat (nat_lit 32) (nat_lit 1824260960)) := (congr (congrArg Merkle.cmrPair s13) s14).trans (by decide +kernel)
private theorem ty5 : Merkle.typeRoot (.word 5) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2980706664)) (BitVec.ofNat (nat_lit 32) (nat_lit 2016664644))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3163494355)) (BitVec.ofNat (nat_lit 32) (nat_lit 3418510775))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2856950392)) (BitVec.ofNat (nat_lit 32) (nat_lit 4274543817))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2316055388)) (BitVec.ofNat (nat_lit 32) (nat_lit 2263688937)) := (congr (congrArg Merkle.tmrProd ty4) ty4).trans (by decide +kernel)
private theorem s16 : Merkle.scribeWordCmr 5 0b01111001101111100110011001111110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1741372987)) (BitVec.ofNat (nat_lit 32) (nat_lit 292446222))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3143210261)) (BitVec.ofNat (nat_lit 32) (nat_lit 1849117140))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3426978872)) (BitVec.ofNat (nat_lit 32) (nat_lit 1430358152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 537586551)) (BitVec.ofNat (nat_lit 32) (nat_lit 308892792)) := (congr (congrArg Merkle.cmrPair s11) s15).trans (by decide +kernel)
private theorem s17 : Merkle.scribeWordCmr 2 0b1111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 982852974)) (BitVec.ofNat (nat_lit 32) (nat_lit 940387512))
  (BitVec.ofNat (nat_lit 32) (nat_lit 741923136)) (BitVec.ofNat (nat_lit 32) (nat_lit 1060471928))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1877968037)) (BitVec.ofNat (nat_lit 32) (nat_lit 148708826))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1054790588)) (BitVec.ofNat (nat_lit 32) (nat_lit 2481035451)) := (congr (congrArg Merkle.cmrPair s3) s3).trans (by decide +kernel)
private theorem s18 : Merkle.scribeWordCmr 3 0b11111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2598817177)) (BitVec.ofNat (nat_lit 32) (nat_lit 243120764))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1480029334)) (BitVec.ofNat (nat_lit 32) (nat_lit 2887944849))
  (BitVec.ofNat (nat_lit 32) (nat_lit 601774352)) (BitVec.ofNat (nat_lit 32) (nat_lit 605591424))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2607574380)) (BitVec.ofNat (nat_lit 32) (nat_lit 3234807251)) := (congr (congrArg Merkle.cmrPair s17) s6).trans (by decide +kernel)
private theorem s19 : Merkle.scribeWordCmr 2 0b1101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3588043569)) (BitVec.ofNat (nat_lit 32) (nat_lit 4076835863))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1618655625)) (BitVec.ofNat (nat_lit 32) (nat_lit 2434895125))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3137951580)) (BitVec.ofNat (nat_lit 32) (nat_lit 49067999))
  (BitVec.ofNat (nat_lit 32) (nat_lit 469505093)) (BitVec.ofNat (nat_lit 32) (nat_lit 342764176)) := (congr (congrArg Merkle.cmrPair s3) s2).trans (by decide +kernel)
private theorem s20 : Merkle.scribeWordCmr 1 0b00 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3623783859)) (BitVec.ofNat (nat_lit 32) (nat_lit 1287522299))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3149803003)) (BitVec.ofNat (nat_lit 32) (nat_lit 1603532408))
  (BitVec.ofNat (nat_lit 32) (nat_lit 905085521)) (BitVec.ofNat (nat_lit 32) (nat_lit 3312033129))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2119379377)) (BitVec.ofNat (nat_lit 32) (nat_lit 160322941)) := (congr (congrArg Merkle.cmrPair s0) s0).trans (by decide +kernel)
private theorem s21 : Merkle.scribeWordCmr 2 0b1100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3863637097)) (BitVec.ofNat (nat_lit 32) (nat_lit 2980824834))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2719480489)) (BitVec.ofNat (nat_lit 32) (nat_lit 2524930137))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3900986975)) (BitVec.ofNat (nat_lit 32) (nat_lit 3707007743))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3935264591)) (BitVec.ofNat (nat_lit 32) (nat_lit 2594587352)) := (congr (congrArg Merkle.cmrPair s3) s20).trans (by decide +kernel)
private theorem s22 : Merkle.scribeWordCmr 3 0b11011100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 271002415)) (BitVec.ofNat (nat_lit 32) (nat_lit 2041579890))
  (BitVec.ofNat (nat_lit 32) (nat_lit 891698265)) (BitVec.ofNat (nat_lit 32) (nat_lit 284164630))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2097624506)) (BitVec.ofNat (nat_lit 32) (nat_lit 1697594008))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2135258938)) (BitVec.ofNat (nat_lit 32) (nat_lit 576514278)) := (congr (congrArg Merkle.cmrPair s19) s21).trans (by decide +kernel)
private theorem s23 : Merkle.scribeWordCmr 4 0b1111100111011100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3930331193)) (BitVec.ofNat (nat_lit 32) (nat_lit 1494599283))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3929378762)) (BitVec.ofNat (nat_lit 32) (nat_lit 3430950428))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3762050502)) (BitVec.ofNat (nat_lit 32) (nat_lit 3053222515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2408926878)) (BitVec.ofNat (nat_lit 32) (nat_lit 913061164)) := (congr (congrArg Merkle.cmrPair s18) s22).trans (by decide +kernel)
private theorem s24 : Merkle.scribeWordCmr 3 0b10111011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1537985850)) (BitVec.ofNat (nat_lit 32) (nat_lit 3278173927))
  (BitVec.ofNat (nat_lit 32) (nat_lit 273866242)) (BitVec.ofNat (nat_lit 32) (nat_lit 1065814275))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1987565186)) (BitVec.ofNat (nat_lit 32) (nat_lit 948226789))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1301743430)) (BitVec.ofNat (nat_lit 32) (nat_lit 2392624293)) := (congr (congrArg Merkle.cmrPair s8) s8).trans (by decide +kernel)
private theorem s25 : Merkle.scribeWordCmr 2 0b1010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 85181008)) (BitVec.ofNat (nat_lit 32) (nat_lit 2964715736))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1038529004)) (BitVec.ofNat (nat_lit 32) (nat_lit 4275379020))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3849749161)) (BitVec.ofNat (nat_lit 32) (nat_lit 1517862973))
  (BitVec.ofNat (nat_lit 32) (nat_lit 115246550)) (BitVec.ofNat (nat_lit 32) (nat_lit 874594187)) := (congr (congrArg Merkle.cmrPair s5) s5).trans (by decide +kernel)
private theorem s26 : Merkle.scribeWordCmr 3 0b10101100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2371611684)) (BitVec.ofNat (nat_lit 32) (nat_lit 2496414188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095609302)) (BitVec.ofNat (nat_lit 32) (nat_lit 1160492352))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1692878341)) (BitVec.ofNat (nat_lit 32) (nat_lit 876389591))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2116870126)) (BitVec.ofNat (nat_lit 32) (nat_lit 3900707022)) := (congr (congrArg Merkle.cmrPair s25) s21).trans (by decide +kernel)
private theorem s27 : Merkle.scribeWordCmr 4 0b1011101110101100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2657543851)) (BitVec.ofNat (nat_lit 32) (nat_lit 2336086951))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3344892251)) (BitVec.ofNat (nat_lit 32) (nat_lit 4056185279))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3053909992)) (BitVec.ofNat (nat_lit 32) (nat_lit 2934328988))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3484516294)) (BitVec.ofNat (nat_lit 32) (nat_lit 3876646900)) := (congr (congrArg Merkle.cmrPair s24) s26).trans (by decide +kernel)
private theorem s28 : Merkle.scribeWordCmr 5 0b11111001110111001011101110101100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1790740759)) (BitVec.ofNat (nat_lit 32) (nat_lit 2789195997))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1741221190)) (BitVec.ofNat (nat_lit 32) (nat_lit 1813828337))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2422267564)) (BitVec.ofNat (nat_lit 32) (nat_lit 1756656905))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2474931800)) (BitVec.ofNat (nat_lit 32) (nat_lit 3657727401)) := (congr (congrArg Merkle.cmrPair s23) s27).trans (by decide +kernel)
private theorem ty6 : Merkle.typeRoot (.word 6) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4252351704)) (BitVec.ofNat (nat_lit 32) (nat_lit 3411387876))
  (BitVec.ofNat (nat_lit 32) (nat_lit 618697352)) (BitVec.ofNat (nat_lit 32) (nat_lit 2895033385))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1112755905)) (BitVec.ofNat (nat_lit 32) (nat_lit 161182398))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3457065669)) (BitVec.ofNat (nat_lit 32) (nat_lit 1201402855)) := (congr (congrArg Merkle.tmrProd ty5) ty5).trans (by decide +kernel)
private theorem s29 : Merkle.scribeWordCmr 6 0b0111100110111110011001100111111011111001110111001011101110101100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 101816871)) (BitVec.ofNat (nat_lit 32) (nat_lit 1166359325))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3078561047)) (BitVec.ofNat (nat_lit 32) (nat_lit 513909042))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2040209604)) (BitVec.ofNat (nat_lit 32) (nat_lit 1619007720))
  (BitVec.ofNat (nat_lit 32) (nat_lit 550140990)) (BitVec.ofNat (nat_lit 32) (nat_lit 3276208095)) := (congr (congrArg Merkle.cmrPair s16) s28).trans (by decide +kernel)
private theorem s30 : Merkle.scribeWordCmr 2 0b0101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1625328528)) (BitVec.ofNat (nat_lit 32) (nat_lit 2326556233))
  (BitVec.ofNat (nat_lit 32) (nat_lit 606792365)) (BitVec.ofNat (nat_lit 32) (nat_lit 361247088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1302817426)) (BitVec.ofNat (nat_lit 32) (nat_lit 3273224660))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3094887863)) (BitVec.ofNat (nat_lit 32) (nat_lit 2008915161)) := (congr (congrArg Merkle.cmrPair s2) s2).trans (by decide +kernel)
private theorem s31 : Merkle.scribeWordCmr 3 0b01010101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1572018099)) (BitVec.ofNat (nat_lit 32) (nat_lit 3953427399))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2829007655)) (BitVec.ofNat (nat_lit 32) (nat_lit 3921497456))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3732469966)) (BitVec.ofNat (nat_lit 32) (nat_lit 2058884599))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2340992092)) (BitVec.ofNat (nat_lit 32) (nat_lit 2050427457)) := (congr (congrArg Merkle.cmrPair s30) s30).trans (by decide +kernel)
private theorem s32 : Merkle.scribeWordCmr 2 0b0000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2481198529)) (BitVec.ofNat (nat_lit 32) (nat_lit 2171957509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1032193022)) (BitVec.ofNat (nat_lit 32) (nat_lit 2237159488))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3829164785)) (BitVec.ofNat (nat_lit 32) (nat_lit 1772076131))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1946257256)) (BitVec.ofNat (nat_lit 32) (nat_lit 2006151487)) := (congr (congrArg Merkle.cmrPair s20) s20).trans (by decide +kernel)
private theorem s33 : Merkle.scribeWordCmr 3 0b10100000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3594977386)) (BitVec.ofNat (nat_lit 32) (nat_lit 328147611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1422874769)) (BitVec.ofNat (nat_lit 32) (nat_lit 1280224494))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1255494174)) (BitVec.ofNat (nat_lit 32) (nat_lit 1679482692))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1525279158)) (BitVec.ofNat (nat_lit 32) (nat_lit 769878847)) := (congr (congrArg Merkle.cmrPair s25) s32).trans (by decide +kernel)
private theorem s34 : Merkle.scribeWordCmr 4 0b0101010110100000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 370162128)) (BitVec.ofNat (nat_lit 32) (nat_lit 2081838932))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4147353266)) (BitVec.ofNat (nat_lit 32) (nat_lit 1997780267))
  (BitVec.ofNat (nat_lit 32) (nat_lit 836817884)) (BitVec.ofNat (nat_lit 32) (nat_lit 1537676476))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1710180197)) (BitVec.ofNat (nat_lit 32) (nat_lit 3939163125)) := (congr (congrArg Merkle.cmrPair s31) s33).trans (by decide +kernel)
private theorem s35 : Merkle.scribeWordCmr 2 0b0010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2048009122)) (BitVec.ofNat (nat_lit 32) (nat_lit 2328130264))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3327066175)) (BitVec.ofNat (nat_lit 32) (nat_lit 2295898833))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2164547404)) (BitVec.ofNat (nat_lit 32) (nat_lit 851008468))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2669539871)) (BitVec.ofNat (nat_lit 32) (nat_lit 924670640)) := (congr (congrArg Merkle.cmrPair s20) s5).trans (by decide +kernel)
private theorem s36 : Merkle.scribeWordCmr 3 0b01100010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605458733)) (BitVec.ofNat (nat_lit 32) (nat_lit 3597990375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1267961930)) (BitVec.ofNat (nat_lit 32) (nat_lit 3822834012))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1757366672)) (BitVec.ofNat (nat_lit 32) (nat_lit 4149282406))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1689743646)) (BitVec.ofNat (nat_lit 32) (nat_lit 702611492)) := (congr (congrArg Merkle.cmrPair s12) s35).trans (by decide +kernel)
private theorem s37 : Merkle.scribeWordCmr 3 0b10010101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1665109159)) (BitVec.ofNat (nat_lit 32) (nat_lit 2995932496))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3070357338)) (BitVec.ofNat (nat_lit 32) (nat_lit 3631084717))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2364837726)) (BitVec.ofNat (nat_lit 32) (nat_lit 1183857219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1374456888)) (BitVec.ofNat (nat_lit 32) (nat_lit 679637460)) := (congr (congrArg Merkle.cmrPair s6) s30).trans (by decide +kernel)
private theorem s38 : Merkle.scribeWordCmr 4 0b0110001010010101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1377349818)) (BitVec.ofNat (nat_lit 32) (nat_lit 334894952))
  (BitVec.ofNat (nat_lit 32) (nat_lit 927400675)) (BitVec.ofNat (nat_lit 32) (nat_lit 4214150351))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1900421529)) (BitVec.ofNat (nat_lit 32) (nat_lit 1989772220))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3739863908)) (BitVec.ofNat (nat_lit 32) (nat_lit 3960324936)) := (congr (congrArg Merkle.cmrPair s36) s37).trans (by decide +kernel)
private theorem s39 : Merkle.scribeWordCmr 5 0b01010101101000000110001010010101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2229072236)) (BitVec.ofNat (nat_lit 32) (nat_lit 4006402286))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3791642777)) (BitVec.ofNat (nat_lit 32) (nat_lit 3114277449))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1842401089)) (BitVec.ofNat (nat_lit 32) (nat_lit 3234098148))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2883433427)) (BitVec.ofNat (nat_lit 32) (nat_lit 3880263988)) := (congr (congrArg Merkle.cmrPair s34) s38).trans (by decide +kernel)
private theorem s40 : Merkle.scribeWordCmr 3 0b11001110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1734198059)) (BitVec.ofNat (nat_lit 32) (nat_lit 3922023191))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3947734430)) (BitVec.ofNat (nat_lit 32) (nat_lit 3045276610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1540900494)) (BitVec.ofNat (nat_lit 32) (nat_lit 4165719706))
  (BitVec.ofNat (nat_lit 32) (nat_lit 825038351)) (BitVec.ofNat (nat_lit 32) (nat_lit 1817451273)) := (congr (congrArg Merkle.cmrPair s21) s9).trans (by decide +kernel)
private theorem s41 : Merkle.scribeWordCmr 2 0b1000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3974482466)) (BitVec.ofNat (nat_lit 32) (nat_lit 3803294027))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3507119278)) (BitVec.ofNat (nat_lit 32) (nat_lit 1931096611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4096678846)) (BitVec.ofNat (nat_lit 32) (nat_lit 1609258443))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1161516164)) (BitVec.ofNat (nat_lit 32) (nat_lit 3679991712)) := (congr (congrArg Merkle.cmrPair s5) s20).trans (by decide +kernel)
private theorem s42 : Merkle.scribeWordCmr 3 0b10000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2646056957)) (BitVec.ofNat (nat_lit 32) (nat_lit 1149682039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1508435433)) (BitVec.ofNat (nat_lit 32) (nat_lit 3665478393))
  (BitVec.ofNat (nat_lit 32) (nat_lit 196682465)) (BitVec.ofNat (nat_lit 32) (nat_lit 3386100965))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3377039467)) (BitVec.ofNat (nat_lit 32) (nat_lit 960182819)) := (congr (congrArg Merkle.cmrPair s41) s4).trans (by decide +kernel)
private theorem s43 : Merkle.scribeWordCmr 4 0b1100111010000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3118268957)) (BitVec.ofNat (nat_lit 32) (nat_lit 3146579128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2101372446)) (BitVec.ofNat (nat_lit 32) (nat_lit 1720533314))
  (BitVec.ofNat (nat_lit 32) (nat_lit 558091072)) (BitVec.ofNat (nat_lit 32) (nat_lit 3046963916))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2566140196)) (BitVec.ofNat (nat_lit 32) (nat_lit 3669928078)) := (congr (congrArg Merkle.cmrPair s40) s42).trans (by decide +kernel)
private theorem s44 : Merkle.scribeWordCmr 3 0b00001011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1939195244)) (BitVec.ofNat (nat_lit 32) (nat_lit 1728876340))
  (BitVec.ofNat (nat_lit 32) (nat_lit 57163197)) (BitVec.ofNat (nat_lit 32) (nat_lit 2251071744))
  (BitVec.ofNat (nat_lit 32) (nat_lit 374246301)) (BitVec.ofNat (nat_lit 32) (nat_lit 2986504857))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3782874693)) (BitVec.ofNat (nat_lit 32) (nat_lit 2692750008)) := (congr (congrArg Merkle.cmrPair s32) s8).trans (by decide +kernel)
private theorem s45 : Merkle.scribeWordCmr 3 0b00000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 760679664)) (BitVec.ofNat (nat_lit 32) (nat_lit 1994970338))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1967367261)) (BitVec.ofNat (nat_lit 32) (nat_lit 526118490))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2176730421)) (BitVec.ofNat (nat_lit 32) (nat_lit 4063834299))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2558159068)) (BitVec.ofNat (nat_lit 32) (nat_lit 3054444422)) := (congr (congrArg Merkle.cmrPair s32) s4).trans (by decide +kernel)
private theorem s46 : Merkle.scribeWordCmr 4 0b0000101100000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3112644183)) (BitVec.ofNat (nat_lit 32) (nat_lit 4111504017))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2500006485)) (BitVec.ofNat (nat_lit 32) (nat_lit 442020376))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1448723597)) (BitVec.ofNat (nat_lit 32) (nat_lit 300094841))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3008831331)) (BitVec.ofNat (nat_lit 32) (nat_lit 1733045350)) := (congr (congrArg Merkle.cmrPair s44) s45).trans (by decide +kernel)
private theorem s47 : Merkle.scribeWordCmr 5 0b11001110100001110000101100000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4151222604)) (BitVec.ofNat (nat_lit 32) (nat_lit 3587605178))
  (BitVec.ofNat (nat_lit 32) (nat_lit 297080554)) (BitVec.ofNat (nat_lit 32) (nat_lit 1878238288))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2519013965)) (BitVec.ofNat (nat_lit 32) (nat_lit 842837034))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1616682094)) (BitVec.ofNat (nat_lit 32) (nat_lit 3715580640)) := (congr (congrArg Merkle.cmrPair s43) s46).trans (by decide +kernel)
private theorem s48 : Merkle.scribeWordCmr 6 0b0101010110100000011000101001010111001110100001110000101100000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 835249499)) (BitVec.ofNat (nat_lit 32) (nat_lit 3869043751))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3042625819)) (BitVec.ofNat (nat_lit 32) (nat_lit 1564291007))
  (BitVec.ofNat (nat_lit 32) (nat_lit 749140436)) (BitVec.ofNat (nat_lit 32) (nat_lit 1233106263))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2648244244)) (BitVec.ofNat (nat_lit 32) (nat_lit 274752360)) := (congr (congrArg Merkle.cmrPair s39) s47).trans (by decide +kernel)
private theorem ty7 : Merkle.typeRoot (.word 7) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3818181280)) (BitVec.ofNat (nat_lit 32) (nat_lit 1366127501))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1845778873)) (BitVec.ofNat (nat_lit 32) (nat_lit 464575815))
  (BitVec.ofNat (nat_lit 32) (nat_lit 487434871)) (BitVec.ofNat (nat_lit 32) (nat_lit 2524030257))
  (BitVec.ofNat (nat_lit 32) (nat_lit 996283406)) (BitVec.ofNat (nat_lit 32) (nat_lit 3339330158)) := (congr (congrArg Merkle.tmrProd ty6) ty6).trans (by decide +kernel)
private theorem s49 : Merkle.scribeWordCmr 7 0b01111001101111100110011001111110111110011101110010111011101011000101010110100000011000101001010111001110100001110000101100000111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2497830159)) (BitVec.ofNat (nat_lit 32) (nat_lit 1595850208))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1603788609)) (BitVec.ofNat (nat_lit 32) (nat_lit 4254968067))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2239606312)) (BitVec.ofNat (nat_lit 32) (nat_lit 1355829270))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2463731998)) (BitVec.ofNat (nat_lit 32) (nat_lit 1227723026)) := (congr (congrArg Merkle.cmrPair s29) s48).trans (by decide +kernel)
private theorem s50 : Merkle.scribeWordCmr 3 0b00000010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2807002067)) (BitVec.ofNat (nat_lit 32) (nat_lit 1905412741))
  (BitVec.ofNat (nat_lit 32) (nat_lit 875366566)) (BitVec.ofNat (nat_lit 32) (nat_lit 142792004))
  (BitVec.ofNat (nat_lit 32) (nat_lit 984730307)) (BitVec.ofNat (nat_lit 32) (nat_lit 3737001861))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3448581002)) (BitVec.ofNat (nat_lit 32) (nat_lit 1895801524)) := (congr (congrArg Merkle.cmrPair s32) s35).trans (by decide +kernel)
private theorem s51 : Merkle.scribeWordCmr 3 0b10011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2671081459)) (BitVec.ofNat (nat_lit 32) (nat_lit 4144630220))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4165278108)) (BitVec.ofNat (nat_lit 32) (nat_lit 1965858561))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4286187360)) (BitVec.ofNat (nat_lit 32) (nat_lit 1254676139))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369561716)) (BitVec.ofNat (nat_lit 32) (nat_lit 4183701103)) := (congr (congrArg Merkle.cmrPair s6) s8).trans (by decide +kernel)
private theorem s52 : Merkle.scribeWordCmr 4 0b0000001010011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1472868680)) (BitVec.ofNat (nat_lit 32) (nat_lit 1625214622))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3254872308)) (BitVec.ofNat (nat_lit 32) (nat_lit 2020762838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3623862601)) (BitVec.ofNat (nat_lit 32) (nat_lit 55236638))
  (BitVec.ofNat (nat_lit 32) (nat_lit 66154103)) (BitVec.ofNat (nat_lit 32) (nat_lit 4246288107)) := (congr (congrArg Merkle.cmrPair s50) s51).trans (by decide +kernel)
private theorem s53 : Merkle.scribeWordCmr 3 0b11111100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1814841528)) (BitVec.ofNat (nat_lit 32) (nat_lit 1387044383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 321023078)) (BitVec.ofNat (nat_lit 32) (nat_lit 2148113814))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3621952410)) (BitVec.ofNat (nat_lit 32) (nat_lit 985552270))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3688257985)) (BitVec.ofNat (nat_lit 32) (nat_lit 3652660277)) := (congr (congrArg Merkle.cmrPair s17) s21).trans (by decide +kernel)
private theorem s54 : Merkle.scribeWordCmr 3 0b11011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 433473669)) (BitVec.ofNat (nat_lit 32) (nat_lit 480198826))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4037136361)) (BitVec.ofNat (nat_lit 32) (nat_lit 2635376180))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1498854723)) (BitVec.ofNat (nat_lit 32) (nat_lit 2552982547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2224674534)) (BitVec.ofNat (nat_lit 32) (nat_lit 2079139714)) := (congr (congrArg Merkle.cmrPair s19) s8).trans (by decide +kernel)
private theorem s55 : Merkle.scribeWordCmr 4 0b1111110011011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3980732574)) (BitVec.ofNat (nat_lit 32) (nat_lit 3288809939))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2670496958)) (BitVec.ofNat (nat_lit 32) (nat_lit 3040281193))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3808978809)) (BitVec.ofNat (nat_lit 32) (nat_lit 3417472747))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2730514430)) (BitVec.ofNat (nat_lit 32) (nat_lit 1818406625)) := (congr (congrArg Merkle.cmrPair s53) s54).trans (by decide +kernel)
private theorem s56 : Merkle.scribeWordCmr 5 0b00000010100110111111110011011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4092141570)) (BitVec.ofNat (nat_lit 32) (nat_lit 2936539817))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2582911210)) (BitVec.ofNat (nat_lit 32) (nat_lit 684887349))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4078821203)) (BitVec.ofNat (nat_lit 32) (nat_lit 2358735538))
  (BitVec.ofNat (nat_lit 32) (nat_lit 661680766)) (BitVec.ofNat (nat_lit 32) (nat_lit 1194735757)) := (congr (congrArg Merkle.cmrPair s52) s55).trans (by decide +kernel)
private theorem s57 : Merkle.scribeWordCmr 3 0b00101101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2068136060)) (BitVec.ofNat (nat_lit 32) (nat_lit 4151721387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3993435378)) (BitVec.ofNat (nat_lit 32) (nat_lit 3323294605))
  (BitVec.ofNat (nat_lit 32) (nat_lit 363989588)) (BitVec.ofNat (nat_lit 32) (nat_lit 777756584))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3581036948)) (BitVec.ofNat (nat_lit 32) (nat_lit 1809868162)) := (congr (congrArg Merkle.cmrPair s35) s19).trans (by decide +kernel)
private theorem s58 : Merkle.scribeWordCmr 4 0b0010110111001110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1988335848)) (BitVec.ofNat (nat_lit 32) (nat_lit 1105716263))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1335754851)) (BitVec.ofNat (nat_lit 32) (nat_lit 1111945745))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2643769781)) (BitVec.ofNat (nat_lit 32) (nat_lit 1743195003))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3350623577)) (BitVec.ofNat (nat_lit 32) (nat_lit 1163473742)) := (congr (congrArg Merkle.cmrPair s57) s40).trans (by decide +kernel)
private theorem s59 : Merkle.scribeWordCmr 3 0b00101000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3759662961)) (BitVec.ofNat (nat_lit 32) (nat_lit 3206194539))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2822953585)) (BitVec.ofNat (nat_lit 32) (nat_lit 925289728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 236235924)) (BitVec.ofNat (nat_lit 32) (nat_lit 2722648672))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3231759494)) (BitVec.ofNat (nat_lit 32) (nat_lit 3551522778)) := (congr (congrArg Merkle.cmrPair s35) s41).trans (by decide +kernel)
private theorem s60 : Merkle.scribeWordCmr 3 0b11011001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3502720695)) (BitVec.ofNat (nat_lit 32) (nat_lit 3034820468))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4212479948)) (BitVec.ofNat (nat_lit 32) (nat_lit 1084623672))
  (BitVec.ofNat (nat_lit 32) (nat_lit 287913154)) (BitVec.ofNat (nat_lit 32) (nat_lit 2831200416))
  (BitVec.ofNat (nat_lit 32) (nat_lit 788279700)) (BitVec.ofNat (nat_lit 32) (nat_lit 1171106039)) := (congr (congrArg Merkle.cmrPair s19) s6).trans (by decide +kernel)
private theorem s61 : Merkle.scribeWordCmr 4 0b0010100011011001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3361295914)) (BitVec.ofNat (nat_lit 32) (nat_lit 146905657))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3938860439)) (BitVec.ofNat (nat_lit 32) (nat_lit 510369704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 227754255)) (BitVec.ofNat (nat_lit 32) (nat_lit 1297757787))
  (BitVec.ofNat (nat_lit 32) (nat_lit 566396268)) (BitVec.ofNat (nat_lit 32) (nat_lit 876700944)) := (congr (congrArg Merkle.cmrPair s59) s60).trans (by decide +kernel)
private theorem s62 : Merkle.scribeWordCmr 5 0b00101101110011100010100011011001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 654915251)) (BitVec.ofNat (nat_lit 32) (nat_lit 3896367713))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2953124398)) (BitVec.ofNat (nat_lit 32) (nat_lit 1002231763))
  (BitVec.ofNat (nat_lit 32) (nat_lit 69563403)) (BitVec.ofNat (nat_lit 32) (nat_lit 2565010486))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3090216071)) (BitVec.ofNat (nat_lit 32) (nat_lit 4233266439)) := (congr (congrArg Merkle.cmrPair s58) s61).trans (by decide +kernel)
private theorem s63 : Merkle.scribeWordCmr 6 0b0000001010011011111111001101101100101101110011100010100011011001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2547804829)) (BitVec.ofNat (nat_lit 32) (nat_lit 2253867039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1083815586)) (BitVec.ofNat (nat_lit 32) (nat_lit 383909239))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1598349207)) (BitVec.ofNat (nat_lit 32) (nat_lit 4069025221))
  (BitVec.ofNat (nat_lit 32) (nat_lit 684624356)) (BitVec.ofNat (nat_lit 32) (nat_lit 1842038929)) := (congr (congrArg Merkle.cmrPair s56) s62).trans (by decide +kernel)
private theorem s64 : Merkle.scribeWordCmr 3 0b01011001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3639918701)) (BitVec.ofNat (nat_lit 32) (nat_lit 39383796))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1544490387)) (BitVec.ofNat (nat_lit 32) (nat_lit 1695996327))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2223496047)) (BitVec.ofNat (nat_lit 32) (nat_lit 432591420))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1771266224)) (BitVec.ofNat (nat_lit 32) (nat_lit 1815134051)) := (congr (congrArg Merkle.cmrPair s30) s6).trans (by decide +kernel)
private theorem s65 : Merkle.scribeWordCmr 3 0b11110010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2618919385)) (BitVec.ofNat (nat_lit 32) (nat_lit 2143726931))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3581967122)) (BitVec.ofNat (nat_lit 32) (nat_lit 1839145707))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2166409063)) (BitVec.ofNat (nat_lit 32) (nat_lit 202406744))
  (BitVec.ofNat (nat_lit 32) (nat_lit 8959536)) (BitVec.ofNat (nat_lit 32) (nat_lit 1528496000)) := (congr (congrArg Merkle.cmrPair s17) s35).trans (by decide +kernel)
private theorem s66 : Merkle.scribeWordCmr 4 0b0101100111110010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4269953883)) (BitVec.ofNat (nat_lit 32) (nat_lit 3379997105))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3708452476)) (BitVec.ofNat (nat_lit 32) (nat_lit 1241279343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088014641)) (BitVec.ofNat (nat_lit 32) (nat_lit 2675113095))
  (BitVec.ofNat (nat_lit 32) (nat_lit 588639336)) (BitVec.ofNat (nat_lit 32) (nat_lit 2173920061)) := (congr (congrArg Merkle.cmrPair s64) s65).trans (by decide +kernel)
private theorem s67 : Merkle.scribeWordCmr 2 0b0001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2769263315)) (BitVec.ofNat (nat_lit 32) (nat_lit 796629248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1276973908)) (BitVec.ofNat (nat_lit 32) (nat_lit 481501227))
  (BitVec.ofNat (nat_lit 32) (nat_lit 552455098)) (BitVec.ofNat (nat_lit 32) (nat_lit 3746615394))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4038370541)) (BitVec.ofNat (nat_lit 32) (nat_lit 192157001)) := (congr (congrArg Merkle.cmrPair s20) s2).trans (by decide +kernel)
private theorem s68 : Merkle.scribeWordCmr 3 0b10000001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1656770463)) (BitVec.ofNat (nat_lit 32) (nat_lit 2171358161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3932864588)) (BitVec.ofNat (nat_lit 32) (nat_lit 3695575224))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1065077667)) (BitVec.ofNat (nat_lit 32) (nat_lit 4294765774))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2808582802)) (BitVec.ofNat (nat_lit 32) (nat_lit 2772102947)) := (congr (congrArg Merkle.cmrPair s41) s67).trans (by decide +kernel)
private theorem s69 : Merkle.scribeWordCmr 3 0b01011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2080901289)) (BitVec.ofNat (nat_lit 32) (nat_lit 2754704601))
  (BitVec.ofNat (nat_lit 32) (nat_lit 853041768)) (BitVec.ofNat (nat_lit 32) (nat_lit 2981347357))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331389677)) (BitVec.ofNat (nat_lit 32) (nat_lit 620908815))
  (BitVec.ofNat (nat_lit 32) (nat_lit 37299015)) (BitVec.ofNat (nat_lit 32) (nat_lit 3577264171)) := (congr (congrArg Merkle.cmrPair s30) s8).trans (by decide +kernel)
private theorem s70 : Merkle.scribeWordCmr 4 0b1000000101011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2231649701)) (BitVec.ofNat (nat_lit 32) (nat_lit 2088750988))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1890784195)) (BitVec.ofNat (nat_lit 32) (nat_lit 2821960485))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2046758685)) (BitVec.ofNat (nat_lit 32) (nat_lit 1582417596))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2422509785)) (BitVec.ofNat (nat_lit 32) (nat_lit 1118840250)) := (congr (congrArg Merkle.cmrPair s68) s69).trans (by decide +kernel)
private theorem s71 : Merkle.scribeWordCmr 5 0b01011001111100101000000101011011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1088780866)) (BitVec.ofNat (nat_lit 32) (nat_lit 1897459252))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3418501266)) (BitVec.ofNat (nat_lit 32) (nat_lit 4266359512))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3608035013)) (BitVec.ofNat (nat_lit 32) (nat_lit 2629743305))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3615514400)) (BitVec.ofNat (nat_lit 32) (nat_lit 1000180031)) := (congr (congrArg Merkle.cmrPair s66) s70).trans (by decide +kernel)
private theorem s72 : Merkle.scribeWordCmr 3 0b00010110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3328005733)) (BitVec.ofNat (nat_lit 32) (nat_lit 1662223686))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3473853929)) (BitVec.ofNat (nat_lit 32) (nat_lit 2392617728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3607503427)) (BitVec.ofNat (nat_lit 32) (nat_lit 1434251857))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1628686150)) (BitVec.ofNat (nat_lit 32) (nat_lit 2276443837)) := (congr (congrArg Merkle.cmrPair s67) s12).trans (by decide +kernel)
private theorem s73 : Merkle.scribeWordCmr 3 0b11111000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3307535548)) (BitVec.ofNat (nat_lit 32) (nat_lit 533356968))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2022370752)) (BitVec.ofNat (nat_lit 32) (nat_lit 354187656))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3383687320)) (BitVec.ofNat (nat_lit 32) (nat_lit 2811444196))
  (BitVec.ofNat (nat_lit 32) (nat_lit 810848497)) (BitVec.ofNat (nat_lit 32) (nat_lit 4138953288)) := (congr (congrArg Merkle.cmrPair s17) s41).trans (by decide +kernel)
private theorem s74 : Merkle.scribeWordCmr 4 0b0001011011111000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4018312158)) (BitVec.ofNat (nat_lit 32) (nat_lit 4005039595))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1339806318)) (BitVec.ofNat (nat_lit 32) (nat_lit 2421981584))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2756984226)) (BitVec.ofNat (nat_lit 32) (nat_lit 557550039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3025390518)) (BitVec.ofNat (nat_lit 32) (nat_lit 1133133543)) := (congr (congrArg Merkle.cmrPair s72) s73).trans (by decide +kernel)
private theorem s75 : Merkle.scribeWordCmr 3 0b00010111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2001703452)) (BitVec.ofNat (nat_lit 32) (nat_lit 577064375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1717225444)) (BitVec.ofNat (nat_lit 32) (nat_lit 2205076666))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1627329219)) (BitVec.ofNat (nat_lit 32) (nat_lit 406004996))
  (BitVec.ofNat (nat_lit 32) (nat_lit 911945076)) (BitVec.ofNat (nat_lit 32) (nat_lit 3414346169)) := (congr (congrArg Merkle.cmrPair s67) s4).trans (by decide +kernel)
private theorem s76 : Merkle.scribeWordCmr 3 0b10011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2571451679)) (BitVec.ofNat (nat_lit 32) (nat_lit 1442460454))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1677380793)) (BitVec.ofNat (nat_lit 32) (nat_lit 96719271))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2897914895)) (BitVec.ofNat (nat_lit 32) (nat_lit 1779238825))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3864245762)) (BitVec.ofNat (nat_lit 32) (nat_lit 1728023694)) := (congr (congrArg Merkle.cmrPair s6) s41).trans (by decide +kernel)
private theorem s77 : Merkle.scribeWordCmr 4 0b0001011110011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2495434698)) (BitVec.ofNat (nat_lit 32) (nat_lit 1953998199))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3304353429)) (BitVec.ofNat (nat_lit 32) (nat_lit 1288727821))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2607734125)) (BitVec.ofNat (nat_lit 32) (nat_lit 2401541006))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2990658380)) (BitVec.ofNat (nat_lit 32) (nat_lit 3525286256)) := (congr (congrArg Merkle.cmrPair s75) s76).trans (by decide +kernel)
private theorem s78 : Merkle.scribeWordCmr 5 0b00010110111110000001011110011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1781129383)) (BitVec.ofNat (nat_lit 32) (nat_lit 1589727986))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1031656581)) (BitVec.ofNat (nat_lit 32) (nat_lit 2975354539))
  (BitVec.ofNat (nat_lit 32) (nat_lit 690880838)) (BitVec.ofNat (nat_lit 32) (nat_lit 3535348094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1187541340)) (BitVec.ofNat (nat_lit 32) (nat_lit 154849155)) := (congr (congrArg Merkle.cmrPair s74) s77).trans (by decide +kernel)
private theorem s79 : Merkle.scribeWordCmr 6 0b0101100111110010100000010101101100010110111110000001011110011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2414352323)) (BitVec.ofNat (nat_lit 32) (nat_lit 1395500587))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3413109453)) (BitVec.ofNat (nat_lit 32) (nat_lit 489754))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2475637394)) (BitVec.ofNat (nat_lit 32) (nat_lit 1097380251))
  (BitVec.ofNat (nat_lit 32) (nat_lit 527862297)) (BitVec.ofNat (nat_lit 32) (nat_lit 3473703980)) := (congr (congrArg Merkle.cmrPair s71) s78).trans (by decide +kernel)
private theorem s80 : Merkle.scribeWordCmr 7 0b00000010100110111111110011011011001011011100111000101000110110010101100111110010100000010101101100010110111110000001011110011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1338756955)) (BitVec.ofNat (nat_lit 32) (nat_lit 2636800308))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1306793342)) (BitVec.ofNat (nat_lit 32) (nat_lit 4046360925))
  (BitVec.ofNat (nat_lit 32) (nat_lit 188855787)) (BitVec.ofNat (nat_lit 32) (nat_lit 205597799))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2005894408)) (BitVec.ofNat (nat_lit 32) (nat_lit 1158138225)) := (congr (congrArg Merkle.cmrPair s63) s79).trans (by decide +kernel)
private theorem ty8 : Merkle.typeRoot (.word 8) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3838079629)) (BitVec.ofNat (nat_lit 32) (nat_lit 2271693246))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192742551)) (BitVec.ofNat (nat_lit 32) (nat_lit 3752711212))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3798484048)) (BitVec.ofNat (nat_lit 32) (nat_lit 227984873))
  (BitVec.ofNat (nat_lit 32) (nat_lit 341923664)) (BitVec.ofNat (nat_lit 32) (nat_lit 2394491279)) := (congr (congrArg Merkle.tmrProd ty7) ty7).trans (by decide +kernel)
private theorem s81 : Merkle.scribeWordCmr 8 0b0111100110111110011001100111111011111001110111001011101110101100010101011010000001100010100101011100111010000111000010110000011100000010100110111111110011011011001011011100111000101000110110010101100111110010100000010101101100010110111110000001011110011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4032359454)) (BitVec.ofNat (nat_lit 32) (nat_lit 1669835646))
  (BitVec.ofNat (nat_lit 32) (nat_lit 876941583)) (BitVec.ofNat (nat_lit 32) (nat_lit 3053812373))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1753724684)) (BitVec.ofNat (nat_lit 32) (nat_lit 878737647))
  (BitVec.ofNat (nat_lit 32) (nat_lit 793896476)) (BitVec.ofNat (nat_lit 32) (nat_lit 3089357041)) := (congr (congrArg Merkle.cmrPair s49) s80).trans (by decide +kernel)
private theorem mid81 : SHA256.compressHalf Merkle.identityIv (Merkle.scribeWordCmr 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 920201004)) (BitVec.ofNat (nat_lit 32) (nat_lit 1028509182))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1599954091)) (BitVec.ofNat (nat_lit 32) (nat_lit 3897222671))
  (BitVec.ofNat (nat_lit 32) (nat_lit 414380881)) (BitVec.ofNat (nat_lit 32) (nat_lit 1888435642))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2917802506)) (BitVec.ofNat (nat_lit 32) (nat_lit 338874295)) :=
  (congrArg (SHA256.compressHalf Merkle.identityIv) s81).trans (by decide +kernel)
private theorem ihr81 : Merkle.ihrFinalize (Merkle.scribeWordCmr 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798) (Merkle.typeRoot .unit) (Merkle.typeRoot (.word 8)) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1157052886)) (BitVec.ofNat (nat_lit 32) (nat_lit 741538547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3435280819)) (BitVec.ofNat (nat_lit 32) (nat_lit 3790117203))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3917553990)) (BitVec.ofNat (nat_lit 32) (nat_lit 3790486581))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1911055606)) (BitVec.ofNat (nat_lit 32) (nat_lit 3277604399)) :=
  (congr (congrArg (fun x => SHA256.compress2x32 x Merkle.tmrUnit) mid81) ty8).trans (by decide +kernel)

def n1 : Simplicity2Lean.Skel Simplicity.ElementsJet := .word 8 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798
theorem cmr_n1 : n1.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3849153080)) (BitVec.ofNat (nat_lit 32) (nat_lit 2615712011))
  (BitVec.ofNat (nat_lit 32) (nat_lit 121106246)) (BitVec.ofNat (nat_lit 32) (nat_lit 2977092093))
  (BitVec.ofNat (nat_lit 32) (nat_lit 819406637)) (BitVec.ofNat (nat_lit 32) (nat_lit 1347300005))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3663273550)) (BitVec.ofNat (nat_lit 32) (nat_lit 1583270213)) := (congrArg (Merkle.cmrJet 256) ihr81).trans (by decide +kernel)

def n2 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n0 n1
theorem cmr_n2 : n2.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3920019795)) (BitVec.ofNat (nat_lit 32) (nat_lit 1943100536))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2119989397)) (BitVec.ofNat (nat_lit 32) (nat_lit 1302466122))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2804127070)) (BitVec.ofNat (nat_lit 32) (nat_lit 2550190822))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4285544987)) (BitVec.ofNat (nat_lit 32) (nat_lit 586401588)) := (congr (congrArg Merkle.cmrComp cmr_n0) cmr_n1).trans (by decide +kernel)
private theorem s82 : Merkle.scribeWordCmr 3 0b11000110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1499602620)) (BitVec.ofNat (nat_lit 32) (nat_lit 1510022577))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1579858075)) (BitVec.ofNat (nat_lit 32) (nat_lit 4210472185))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2189781160)) (BitVec.ofNat (nat_lit 32) (nat_lit 2939334292))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4279574002)) (BitVec.ofNat (nat_lit 32) (nat_lit 3558324830)) := (congr (congrArg Merkle.cmrPair s21) s12).trans (by decide +kernel)
private theorem s83 : Merkle.scribeWordCmr 2 0b0100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3299123140)) (BitVec.ofNat (nat_lit 32) (nat_lit 3467496642))
  (BitVec.ofNat (nat_lit 32) (nat_lit 884593386)) (BitVec.ofNat (nat_lit 32) (nat_lit 2883297375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4001769397)) (BitVec.ofNat (nat_lit 32) (nat_lit 2839058682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 461069140)) (BitVec.ofNat (nat_lit 32) (nat_lit 920444709)) := (congr (congrArg Merkle.cmrPair s2) s20).trans (by decide +kernel)
private theorem s84 : Merkle.scribeWordCmr 3 0b00000100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 140149716)) (BitVec.ofNat (nat_lit 32) (nat_lit 1687994193))
  (BitVec.ofNat (nat_lit 32) (nat_lit 178927749)) (BitVec.ofNat (nat_lit 32) (nat_lit 587989328))
  (BitVec.ofNat (nat_lit 32) (nat_lit 755641969)) (BitVec.ofNat (nat_lit 32) (nat_lit 3803357523))
  (BitVec.ofNat (nat_lit 32) (nat_lit 88902549)) (BitVec.ofNat (nat_lit 32) (nat_lit 1737757730)) := (congr (congrArg Merkle.cmrPair s32) s83).trans (by decide +kernel)
private theorem s85 : Merkle.scribeWordCmr 4 0b1100011000000100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3852047412)) (BitVec.ofNat (nat_lit 32) (nat_lit 1668499110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3203285934)) (BitVec.ofNat (nat_lit 32) (nat_lit 1096877642))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2393907337)) (BitVec.ofNat (nat_lit 32) (nat_lit 4276243654))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2693884166)) (BitVec.ofNat (nat_lit 32) (nat_lit 3159982363)) := (congr (congrArg Merkle.cmrPair s82) s84).trans (by decide +kernel)
private theorem s86 : Merkle.scribeWordCmr 3 0b01111111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3016454327)) (BitVec.ofNat (nat_lit 32) (nat_lit 2493138834))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2631038271)) (BitVec.ofNat (nat_lit 32) (nat_lit 4139156615))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3396128947)) (BitVec.ofNat (nat_lit 32) (nat_lit 442879822))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3747005511)) (BitVec.ofNat (nat_lit 32) (nat_lit 1280197159)) := (congr (congrArg Merkle.cmrPair s4) s17).trans (by decide +kernel)
private theorem s87 : Merkle.scribeWordCmr 3 0b10010100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1941329993)) (BitVec.ofNat (nat_lit 32) (nat_lit 3884166339))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3345397054)) (BitVec.ofNat (nat_lit 32) (nat_lit 3300413874))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3087884049)) (BitVec.ofNat (nat_lit 32) (nat_lit 3978438899))
  (BitVec.ofNat (nat_lit 32) (nat_lit 189784944)) (BitVec.ofNat (nat_lit 32) (nat_lit 1808733754)) := (congr (congrArg Merkle.cmrPair s6) s83).trans (by decide +kernel)
private theorem s88 : Merkle.scribeWordCmr 4 0b0111111110010100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 278885499)) (BitVec.ofNat (nat_lit 32) (nat_lit 1800810408))
  (BitVec.ofNat (nat_lit 32) (nat_lit 180376924)) (BitVec.ofNat (nat_lit 32) (nat_lit 2913679491))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1204216273)) (BitVec.ofNat (nat_lit 32) (nat_lit 2177975152))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1319610816)) (BitVec.ofNat (nat_lit 32) (nat_lit 1969268821)) := (congr (congrArg Merkle.cmrPair s86) s87).trans (by decide +kernel)
private theorem s89 : Merkle.scribeWordCmr 5 0b11000110000001000111111110010100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3392111207)) (BitVec.ofNat (nat_lit 32) (nat_lit 4203980486))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1162186353)) (BitVec.ofNat (nat_lit 32) (nat_lit 4083965517))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3147904334)) (BitVec.ofNat (nat_lit 32) (nat_lit 1218428063))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3618678619)) (BitVec.ofNat (nat_lit 32) (nat_lit 1889432123)) := (congr (congrArg Merkle.cmrPair s85) s88).trans (by decide +kernel)
private theorem s90 : Merkle.scribeWordCmr 3 0b01000001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 749285934)) (BitVec.ofNat (nat_lit 32) (nat_lit 984767398))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2591853968)) (BitVec.ofNat (nat_lit 32) (nat_lit 844597674))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2111087122)) (BitVec.ofNat (nat_lit 32) (nat_lit 2481342042))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2627277802)) (BitVec.ofNat (nat_lit 32) (nat_lit 1438622808)) := (congr (congrArg Merkle.cmrPair s83) s67).trans (by decide +kernel)
private theorem s91 : Merkle.scribeWordCmr 3 0b11101101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3389873212)) (BitVec.ofNat (nat_lit 32) (nat_lit 1759677672))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2396858907)) (BitVec.ofNat (nat_lit 32) (nat_lit 2433990072))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3326927606)) (BitVec.ofNat (nat_lit 32) (nat_lit 606081660))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3322613675)) (BitVec.ofNat (nat_lit 32) (nat_lit 1499668851)) := (congr (congrArg Merkle.cmrPair s9) s19).trans (by decide +kernel)
private theorem s92 : Merkle.scribeWordCmr 4 0b0100000111101101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3304707076)) (BitVec.ofNat (nat_lit 32) (nat_lit 3991815796))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3317990831)) (BitVec.ofNat (nat_lit 32) (nat_lit 1625177485))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2142980041)) (BitVec.ofNat (nat_lit 32) (nat_lit 1280950871))
  (BitVec.ofNat (nat_lit 32) (nat_lit 714836472)) (BitVec.ofNat (nat_lit 32) (nat_lit 3975571202)) := (congr (congrArg Merkle.cmrPair s90) s91).trans (by decide +kernel)
private theorem s93 : Merkle.scribeWordCmr 3 0b01111101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3465436457)) (BitVec.ofNat (nat_lit 32) (nat_lit 2077959359))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2211939116)) (BitVec.ofNat (nat_lit 32) (nat_lit 1236564661))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2775929584)) (BitVec.ofNat (nat_lit 32) (nat_lit 3356999362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 560338178)) (BitVec.ofNat (nat_lit 32) (nat_lit 2145449528)) := (congr (congrArg Merkle.cmrPair s4) s19).trans (by decide +kernel)
private theorem s94 : Merkle.scribeWordCmr 3 0b01101101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1495190884)) (BitVec.ofNat (nat_lit 32) (nat_lit 2511881595))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1112219752)) (BitVec.ofNat (nat_lit 32) (nat_lit 2847558266))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3022218875)) (BitVec.ofNat (nat_lit 32) (nat_lit 2150831111))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3566584081)) (BitVec.ofNat (nat_lit 32) (nat_lit 2426018169)) := (congr (congrArg Merkle.cmrPair s12) s19).trans (by decide +kernel)
private theorem s95 : Merkle.scribeWordCmr 4 0b0111110101101101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2117740104)) (BitVec.ofNat (nat_lit 32) (nat_lit 2417457613))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4177759783)) (BitVec.ofNat (nat_lit 32) (nat_lit 2944378100))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1468767085)) (BitVec.ofNat (nat_lit 32) (nat_lit 2425031727))
  (BitVec.ofNat (nat_lit 32) (nat_lit 842302365)) (BitVec.ofNat (nat_lit 32) (nat_lit 3043293038)) := (congr (congrArg Merkle.cmrPair s93) s94).trans (by decide +kernel)
private theorem s96 : Merkle.scribeWordCmr 5 0b01000001111011010111110101101101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1258871398)) (BitVec.ofNat (nat_lit 32) (nat_lit 1492083945))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1135520399)) (BitVec.ofNat (nat_lit 32) (nat_lit 2812177188))
  (BitVec.ofNat (nat_lit 32) (nat_lit 570852906)) (BitVec.ofNat (nat_lit 32) (nat_lit 2568971205))
  (BitVec.ofNat (nat_lit 32) (nat_lit 387101184)) (BitVec.ofNat (nat_lit 32) (nat_lit 3054942113)) := (congr (congrArg Merkle.cmrPair s92) s95).trans (by decide +kernel)
private theorem s97 : Merkle.scribeWordCmr 6 0b1100011000000100011111111001010001000001111011010111110101101101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3127292564)) (BitVec.ofNat (nat_lit 32) (nat_lit 895870091))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3215694882)) (BitVec.ofNat (nat_lit 32) (nat_lit 2299635686))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3941447160)) (BitVec.ofNat (nat_lit 32) (nat_lit 1287993564))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1110587609)) (BitVec.ofNat (nat_lit 32) (nat_lit 2836746287)) := (congr (congrArg Merkle.cmrPair s89) s96).trans (by decide +kernel)
private theorem s98 : Merkle.scribeWordCmr 2 0b0011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 83317903)) (BitVec.ofNat (nat_lit 32) (nat_lit 3026558648))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3461232858)) (BitVec.ofNat (nat_lit 32) (nat_lit 1367127465))
  (BitVec.ofNat (nat_lit 32) (nat_lit 434748290)) (BitVec.ofNat (nat_lit 32) (nat_lit 2327523234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3948895499)) (BitVec.ofNat (nat_lit 32) (nat_lit 2047453707)) := (congr (congrArg Merkle.cmrPair s20) s3).trans (by decide +kernel)
private theorem s99 : Merkle.scribeWordCmr 3 0b00110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2015923009)) (BitVec.ofNat (nat_lit 32) (nat_lit 1448984506))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1244059324)) (BitVec.ofNat (nat_lit 32) (nat_lit 898258527))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2038561094)) (BitVec.ofNat (nat_lit 32) (nat_lit 3127959882))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1344450035)) (BitVec.ofNat (nat_lit 32) (nat_lit 765569208)) := (congr (congrArg Merkle.cmrPair s98) s32).trans (by decide +kernel)
private theorem s100 : Merkle.scribeWordCmr 3 0b01000101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2487675334)) (BitVec.ofNat (nat_lit 32) (nat_lit 3622466800))
  (BitVec.ofNat (nat_lit 32) (nat_lit 133527110)) (BitVec.ofNat (nat_lit 32) (nat_lit 1706531740))
  (BitVec.ofNat (nat_lit 32) (nat_lit 795829638)) (BitVec.ofNat (nat_lit 32) (nat_lit 345746548))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2153593637)) (BitVec.ofNat (nat_lit 32) (nat_lit 2866782602)) := (congr (congrArg Merkle.cmrPair s83) s30).trans (by decide +kernel)
private theorem s101 : Merkle.scribeWordCmr 4 0b0011000001000101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1251080563)) (BitVec.ofNat (nat_lit 32) (nat_lit 2526944695))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2269156859)) (BitVec.ofNat (nat_lit 32) (nat_lit 2297456514))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2349606737)) (BitVec.ofNat (nat_lit 32) (nat_lit 3091639625))
  (BitVec.ofNat (nat_lit 32) (nat_lit 782927362)) (BitVec.ofNat (nat_lit 32) (nat_lit 4042384563)) := (congr (congrArg Merkle.cmrPair s99) s100).trans (by decide +kernel)
private theorem s102 : Merkle.scribeWordCmr 3 0b01000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 933718769)) (BitVec.ofNat (nat_lit 32) (nat_lit 860702557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1605511757)) (BitVec.ofNat (nat_lit 32) (nat_lit 3384173793))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2754038794)) (BitVec.ofNat (nat_lit 32) (nat_lit 1615030771))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2395739332)) (BitVec.ofNat (nat_lit 32) (nat_lit 3287042625)) := (congr (congrArg Merkle.cmrPair s83) s32).trans (by decide +kernel)
private theorem s103 : Merkle.scribeWordCmr 3 0b01101110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 790597889)) (BitVec.ofNat (nat_lit 32) (nat_lit 817574971))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1399266092)) (BitVec.ofNat (nat_lit 32) (nat_lit 3592665438))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4029988755)) (BitVec.ofNat (nat_lit 32) (nat_lit 3125231278))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1891631613)) (BitVec.ofNat (nat_lit 32) (nat_lit 1207267912)) := (congr (congrArg Merkle.cmrPair s12) s9).trans (by decide +kernel)
private theorem s104 : Merkle.scribeWordCmr 4 0b0100000001101110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1838217882)) (BitVec.ofNat (nat_lit 32) (nat_lit 309191728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4137399636)) (BitVec.ofNat (nat_lit 32) (nat_lit 3466013229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1311046829)) (BitVec.ofNat (nat_lit 32) (nat_lit 2542153450))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3315871080)) (BitVec.ofNat (nat_lit 32) (nat_lit 3933599950)) := (congr (congrArg Merkle.cmrPair s102) s103).trans (by decide +kernel)
private theorem s105 : Merkle.scribeWordCmr 5 0b00110000010001010100000001101110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3746742128)) (BitVec.ofNat (nat_lit 32) (nat_lit 1439725))
  (BitVec.ofNat (nat_lit 32) (nat_lit 454851095)) (BitVec.ofNat (nat_lit 32) (nat_lit 3870618507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3680597579)) (BitVec.ofNat (nat_lit 32) (nat_lit 3455482862))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3826299365)) (BitVec.ofNat (nat_lit 32) (nat_lit 4162300980)) := (congr (congrArg Merkle.cmrPair s101) s104).trans (by decide +kernel)
private theorem s106 : Merkle.scribeWordCmr 3 0b11000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 221891173)) (BitVec.ofNat (nat_lit 32) (nat_lit 1159394983))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1304639744)) (BitVec.ofNat (nat_lit 32) (nat_lit 1175830352))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2462548960)) (BitVec.ofNat (nat_lit 32) (nat_lit 4156424987))
  (BitVec.ofNat (nat_lit 32) (nat_lit 329683239)) (BitVec.ofNat (nat_lit 32) (nat_lit 1469506144)) := (congr (congrArg Merkle.cmrPair s21) s32).trans (by decide +kernel)
private theorem s107 : Merkle.scribeWordCmr 4 0b1001010111000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1434923336)) (BitVec.ofNat (nat_lit 32) (nat_lit 3059106517))
  (BitVec.ofNat (nat_lit 32) (nat_lit 362880307)) (BitVec.ofNat (nat_lit 32) (nat_lit 2301796298))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1769082919)) (BitVec.ofNat (nat_lit 32) (nat_lit 7240932))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3777109198)) (BitVec.ofNat (nat_lit 32) (nat_lit 1304677969)) := (congr (congrArg Merkle.cmrPair s37) s106).trans (by decide +kernel)
private theorem s108 : Merkle.scribeWordCmr 3 0b01111100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3522153495)) (BitVec.ofNat (nat_lit 32) (nat_lit 2237187018))
  (BitVec.ofNat (nat_lit 32) (nat_lit 317113926)) (BitVec.ofNat (nat_lit 32) (nat_lit 4008973020))
  (BitVec.ofNat (nat_lit 32) (nat_lit 867076203)) (BitVec.ofNat (nat_lit 32) (nat_lit 2572032933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1786465572)) (BitVec.ofNat (nat_lit 32) (nat_lit 3257651971)) := (congr (congrArg Merkle.cmrPair s4) s21).trans (by decide +kernel)
private theorem s109 : Merkle.scribeWordCmr 3 0b11011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 853652277)) (BitVec.ofNat (nat_lit 32) (nat_lit 1790350085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 139592823)) (BitVec.ofNat (nat_lit 32) (nat_lit 4291428504))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1660759651)) (BitVec.ofNat (nat_lit 32) (nat_lit 3480251717))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2529551057)) (BitVec.ofNat (nat_lit 32) (nat_lit 3090235599)) := (congr (congrArg Merkle.cmrPair s19) s41).trans (by decide +kernel)
private theorem s110 : Merkle.scribeWordCmr 4 0b0111110011011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 920035398)) (BitVec.ofNat (nat_lit 32) (nat_lit 915203493))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1788449744)) (BitVec.ofNat (nat_lit 32) (nat_lit 1377818030))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1070826096)) (BitVec.ofNat (nat_lit 32) (nat_lit 1178579847))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2393080083)) (BitVec.ofNat (nat_lit 32) (nat_lit 3230520484)) := (congr (congrArg Merkle.cmrPair s108) s109).trans (by decide +kernel)
private theorem s111 : Merkle.scribeWordCmr 5 0b10010101110000000111110011011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2130707909)) (BitVec.ofNat (nat_lit 32) (nat_lit 243748732))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2206461827)) (BitVec.ofNat (nat_lit 32) (nat_lit 1150622319))
  (BitVec.ofNat (nat_lit 32) (nat_lit 780431042)) (BitVec.ofNat (nat_lit 32) (nat_lit 2703347686))
  (BitVec.ofNat (nat_lit 32) (nat_lit 333224379)) (BitVec.ofNat (nat_lit 32) (nat_lit 4276971055)) := (congr (congrArg Merkle.cmrPair s107) s110).trans (by decide +kernel)
private theorem s112 : Merkle.scribeWordCmr 6 0b0011000001000101010000000110111010010101110000000111110011011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2481188047)) (BitVec.ofNat (nat_lit 32) (nat_lit 1738484136))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1961539813)) (BitVec.ofNat (nat_lit 32) (nat_lit 2862965860))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2536023141)) (BitVec.ofNat (nat_lit 32) (nat_lit 2465813150))
  (BitVec.ofNat (nat_lit 32) (nat_lit 453461720)) (BitVec.ofNat (nat_lit 32) (nat_lit 4021654553)) := (congr (congrArg Merkle.cmrPair s105) s111).trans (by decide +kernel)
private theorem s113 : Merkle.scribeWordCmr 7 0b11000110000001000111111110010100010000011110110101111101011011010011000001000101010000000110111010010101110000000111110011011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1860599024)) (BitVec.ofNat (nat_lit 32) (nat_lit 1500622977))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1839193369)) (BitVec.ofNat (nat_lit 32) (nat_lit 3689907722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2770308031)) (BitVec.ofNat (nat_lit 32) (nat_lit 541360302))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3708121390)) (BitVec.ofNat (nat_lit 32) (nat_lit 1559829209)) := (congr (congrArg Merkle.cmrPair s97) s112).trans (by decide +kernel)
private theorem s114 : Merkle.scribeWordCmr 3 0b01011100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2598699048)) (BitVec.ofNat (nat_lit 32) (nat_lit 1936860315))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2522668903)) (BitVec.ofNat (nat_lit 32) (nat_lit 4087886766))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3462958287)) (BitVec.ofNat (nat_lit 32) (nat_lit 2868872765))
  (BitVec.ofNat (nat_lit 32) (nat_lit 167870389)) (BitVec.ofNat (nat_lit 32) (nat_lit 620754984)) := (congr (congrArg Merkle.cmrPair s30) s21).trans (by decide +kernel)
private theorem s115 : Merkle.scribeWordCmr 3 0b01110111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1663552250)) (BitVec.ofNat (nat_lit 32) (nat_lit 2001794656))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2965255658)) (BitVec.ofNat (nat_lit 32) (nat_lit 3446820881))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2590103883)) (BitVec.ofNat (nat_lit 32) (nat_lit 3770236452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3300494738)) (BitVec.ofNat (nat_lit 32) (nat_lit 371149709)) := (congr (congrArg Merkle.cmrPair s4) s4).trans (by decide +kernel)
private theorem s116 : Merkle.scribeWordCmr 4 0b0101110001110111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 492738219)) (BitVec.ofNat (nat_lit 32) (nat_lit 1203409922))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2757881778)) (BitVec.ofNat (nat_lit 32) (nat_lit 2870279881))
  (BitVec.ofNat (nat_lit 32) (nat_lit 830278279)) (BitVec.ofNat (nat_lit 32) (nat_lit 752993106))
  (BitVec.ofNat (nat_lit 32) (nat_lit 521764666)) (BitVec.ofNat (nat_lit 32) (nat_lit 2172356148)) := (congr (congrArg Merkle.cmrPair s114) s115).trans (by decide +kernel)
private theorem s117 : Merkle.scribeWordCmr 3 0b10001110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2096890673)) (BitVec.ofNat (nat_lit 32) (nat_lit 178513602))
  (BitVec.ofNat (nat_lit 32) (nat_lit 782995221)) (BitVec.ofNat (nat_lit 32) (nat_lit 190385743))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2494606385)) (BitVec.ofNat (nat_lit 32) (nat_lit 1066811493))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2374242885)) (BitVec.ofNat (nat_lit 32) (nat_lit 3724208643)) := (congr (congrArg Merkle.cmrPair s41) s9).trans (by decide +kernel)
private theorem s118 : Merkle.scribeWordCmr 3 0b01001011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 718814263)) (BitVec.ofNat (nat_lit 32) (nat_lit 3438033040))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3016078090)) (BitVec.ofNat (nat_lit 32) (nat_lit 1433775612))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3325107401)) (BitVec.ofNat (nat_lit 32) (nat_lit 1438714767))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2131005488)) (BitVec.ofNat (nat_lit 32) (nat_lit 1614481461)) := (congr (congrArg Merkle.cmrPair s83) s8).trans (by decide +kernel)
private theorem s119 : Merkle.scribeWordCmr 4 0b1000111001001011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3021675673)) (BitVec.ofNat (nat_lit 32) (nat_lit 4193096492))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2139482751)) (BitVec.ofNat (nat_lit 32) (nat_lit 1673001577))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3136177053)) (BitVec.ofNat (nat_lit 32) (nat_lit 3264862965))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3277190664)) (BitVec.ofNat (nat_lit 32) (nat_lit 3276734559)) := (congr (congrArg Merkle.cmrPair s117) s118).trans (by decide +kernel)
private theorem s120 : Merkle.scribeWordCmr 5 0b01011100011101111000111001001011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2600509812)) (BitVec.ofNat (nat_lit 32) (nat_lit 1268843412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 381349419)) (BitVec.ofNat (nat_lit 32) (nat_lit 878561349))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2746137913)) (BitVec.ofNat (nat_lit 32) (nat_lit 2321792265))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1639421855)) (BitVec.ofNat (nat_lit 32) (nat_lit 2978429763)) := (congr (congrArg Merkle.cmrPair s116) s119).trans (by decide +kernel)
private theorem s121 : Merkle.scribeWordCmr 3 0b10001100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 683661692)) (BitVec.ofNat (nat_lit 32) (nat_lit 2812886014))
  (BitVec.ofNat (nat_lit 32) (nat_lit 510052887)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623150466))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2445459146)) (BitVec.ofNat (nat_lit 32) (nat_lit 546406843))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3996878532)) (BitVec.ofNat (nat_lit 32) (nat_lit 3567641117)) := (congr (congrArg Merkle.cmrPair s41) s21).trans (by decide +kernel)
private theorem s122 : Merkle.scribeWordCmr 3 0b11101111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2941748383)) (BitVec.ofNat (nat_lit 32) (nat_lit 3559818808))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4187008064)) (BitVec.ofNat (nat_lit 32) (nat_lit 3205203246))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4142504945)) (BitVec.ofNat (nat_lit 32) (nat_lit 813561992))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4116049056)) (BitVec.ofNat (nat_lit 32) (nat_lit 1204052242)) := (congr (congrArg Merkle.cmrPair s9) s17).trans (by decide +kernel)
private theorem s123 : Merkle.scribeWordCmr 4 0b1000110011101111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1386955622)) (BitVec.ofNat (nat_lit 32) (nat_lit 3430101546))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1779545344)) (BitVec.ofNat (nat_lit 32) (nat_lit 518214662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 458230365)) (BitVec.ofNat (nat_lit 32) (nat_lit 700302113))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2830339837)) (BitVec.ofNat (nat_lit 32) (nat_lit 3531651267)) := (congr (congrArg Merkle.cmrPair s121) s122).trans (by decide +kernel)
private theorem s124 : Merkle.scribeWordCmr 3 0b00111100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2920339322)) (BitVec.ofNat (nat_lit 32) (nat_lit 473744315))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2288196809)) (BitVec.ofNat (nat_lit 32) (nat_lit 3343510677))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2464746136)) (BitVec.ofNat (nat_lit 32) (nat_lit 697105721))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3958594555)) (BitVec.ofNat (nat_lit 32) (nat_lit 3231554836)) := (congr (congrArg Merkle.cmrPair s98) s21).trans (by decide +kernel)
private theorem s125 : Merkle.scribeWordCmr 3 0b10100111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 708970844)) (BitVec.ofNat (nat_lit 32) (nat_lit 1488741157))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1615747517)) (BitVec.ofNat (nat_lit 32) (nat_lit 1124419586))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3212564250)) (BitVec.ofNat (nat_lit 32) (nat_lit 3627537343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1832376930)) (BitVec.ofNat (nat_lit 32) (nat_lit 1683552786)) := (congr (congrArg Merkle.cmrPair s25) s4).trans (by decide +kernel)
private theorem s126 : Merkle.scribeWordCmr 4 0b0011110010100111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3372164129)) (BitVec.ofNat (nat_lit 32) (nat_lit 2908879914))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1816172882)) (BitVec.ofNat (nat_lit 32) (nat_lit 2342996002))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2762355049)) (BitVec.ofNat (nat_lit 32) (nat_lit 731191958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3564389077)) (BitVec.ofNat (nat_lit 32) (nat_lit 1046221004)) := (congr (congrArg Merkle.cmrPair s124) s125).trans (by decide +kernel)
private theorem s127 : Merkle.scribeWordCmr 5 0b10001100111011110011110010100111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 364853246)) (BitVec.ofNat (nat_lit 32) (nat_lit 4152728336))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3205777116)) (BitVec.ofNat (nat_lit 32) (nat_lit 438265646))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2156868892)) (BitVec.ofNat (nat_lit 32) (nat_lit 833026762))
  (BitVec.ofNat (nat_lit 32) (nat_lit 779366965)) (BitVec.ofNat (nat_lit 32) (nat_lit 2140404877)) := (congr (congrArg Merkle.cmrPair s123) s126).trans (by decide +kernel)
private theorem s128 : Merkle.scribeWordCmr 6 0b0101110001110111100011100100101110001100111011110011110010100111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1067911446)) (BitVec.ofNat (nat_lit 32) (nat_lit 3981552383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2342717068)) (BitVec.ofNat (nat_lit 32) (nat_lit 1325840194))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1265734194)) (BitVec.ofNat (nat_lit 32) (nat_lit 2701055436))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2971576346)) (BitVec.ofNat (nat_lit 32) (nat_lit 1721606509)) := (congr (congrArg Merkle.cmrPair s120) s127).trans (by decide +kernel)
private theorem s129 : Merkle.scribeWordCmr 3 0b10101011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1132415999)) (BitVec.ofNat (nat_lit 32) (nat_lit 2267877577))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1870296928)) (BitVec.ofNat (nat_lit 32) (nat_lit 2455517012))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2682059551)) (BitVec.ofNat (nat_lit 32) (nat_lit 902189641))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2103531234)) (BitVec.ofNat (nat_lit 32) (nat_lit 2299889600)) := (congr (congrArg Merkle.cmrPair s25) s8).trans (by decide +kernel)
private theorem s130 : Merkle.scribeWordCmr 4 0b1010101110101100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1758246970)) (BitVec.ofNat (nat_lit 32) (nat_lit 2523759994))
  (BitVec.ofNat (nat_lit 32) (nat_lit 565236664)) (BitVec.ofNat (nat_lit 32) (nat_lit 3862010868))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2304749858)) (BitVec.ofNat (nat_lit 32) (nat_lit 454397893))
  (BitVec.ofNat (nat_lit 32) (nat_lit 48590279)) (BitVec.ofNat (nat_lit 32) (nat_lit 2418696549)) := (congr (congrArg Merkle.cmrPair s129) s26).trans (by decide +kernel)
private theorem s131 : Merkle.scribeWordCmr 3 0b00001001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3465322906)) (BitVec.ofNat (nat_lit 32) (nat_lit 2215096144))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1866390468)) (BitVec.ofNat (nat_lit 32) (nat_lit 3555627429))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3379093828)) (BitVec.ofNat (nat_lit 32) (nat_lit 3290310834))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2127497029)) (BitVec.ofNat (nat_lit 32) (nat_lit 3740927941)) := (congr (congrArg Merkle.cmrPair s32) s6).trans (by decide +kernel)
private theorem s132 : Merkle.scribeWordCmr 3 0b10111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2533833736)) (BitVec.ofNat (nat_lit 32) (nat_lit 3581839919))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1402409583)) (BitVec.ofNat (nat_lit 32) (nat_lit 386353705))
  (BitVec.ofNat (nat_lit 32) (nat_lit 892676277)) (BitVec.ofNat (nat_lit 32) (nat_lit 1705851799))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1680311465)) (BitVec.ofNat (nat_lit 32) (nat_lit 1819493414)) := (congr (congrArg Merkle.cmrPair s8) s6).trans (by decide +kernel)
private theorem s133 : Merkle.scribeWordCmr 4 0b0000100110111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 342306678)) (BitVec.ofNat (nat_lit 32) (nat_lit 72157426))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496001542)) (BitVec.ofNat (nat_lit 32) (nat_lit 376882170))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1814811135)) (BitVec.ofNat (nat_lit 32) (nat_lit 1840507359))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3910194625)) (BitVec.ofNat (nat_lit 32) (nat_lit 3736560358)) := (congr (congrArg Merkle.cmrPair s131) s132).trans (by decide +kernel)
private theorem s134 : Merkle.scribeWordCmr 5 0b10101011101011000000100110111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3422236442)) (BitVec.ofNat (nat_lit 32) (nat_lit 1402319764))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1825053290)) (BitVec.ofNat (nat_lit 32) (nat_lit 3221019788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2012656638)) (BitVec.ofNat (nat_lit 32) (nat_lit 1715188765))
  (BitVec.ofNat (nat_lit 32) (nat_lit 993463438)) (BitVec.ofNat (nat_lit 32) (nat_lit 3893750592)) := (congr (congrArg Merkle.cmrPair s130) s133).trans (by decide +kernel)
private theorem s135 : Merkle.scribeWordCmr 3 0b01110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3391743732)) (BitVec.ofNat (nat_lit 32) (nat_lit 3097462431))
  (BitVec.ofNat (nat_lit 32) (nat_lit 540615558)) (BitVec.ofNat (nat_lit 32) (nat_lit 3821677509))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2125481612)) (BitVec.ofNat (nat_lit 32) (nat_lit 401839169))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1782872444)) (BitVec.ofNat (nat_lit 32) (nat_lit 2702713419)) := (congr (congrArg Merkle.cmrPair s4) s32).trans (by decide +kernel)
private theorem s136 : Merkle.scribeWordCmr 4 0b0101110001110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1645633300)) (BitVec.ofNat (nat_lit 32) (nat_lit 4221475020))
  (BitVec.ofNat (nat_lit 32) (nat_lit 50473923)) (BitVec.ofNat (nat_lit 32) (nat_lit 2004471924))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1914530476)) (BitVec.ofNat (nat_lit 32) (nat_lit 20204010))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3623738918)) (BitVec.ofNat (nat_lit 32) (nat_lit 3653452140)) := (congr (congrArg Merkle.cmrPair s114) s135).trans (by decide +kernel)
private theorem s137 : Merkle.scribeWordCmr 3 0b10011110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4161660566)) (BitVec.ofNat (nat_lit 32) (nat_lit 2479478737))
  (BitVec.ofNat (nat_lit 32) (nat_lit 33938493)) (BitVec.ofNat (nat_lit 32) (nat_lit 3839172920))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1381717132)) (BitVec.ofNat (nat_lit 32) (nat_lit 3533049095))
  (BitVec.ofNat (nat_lit 32) (nat_lit 975029741)) (BitVec.ofNat (nat_lit 32) (nat_lit 333402102)) := (congr (congrArg Merkle.cmrPair s6) s9).trans (by decide +kernel)
private theorem s138 : Merkle.scribeWordCmr 3 0b11100101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3775836944)) (BitVec.ofNat (nat_lit 32) (nat_lit 262651497))
  (BitVec.ofNat (nat_lit 32) (nat_lit 147843980)) (BitVec.ofNat (nat_lit 32) (nat_lit 2038414938))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1259534801)) (BitVec.ofNat (nat_lit 32) (nat_lit 3984947839))
  (BitVec.ofNat (nat_lit 32) (nat_lit 397265256)) (BitVec.ofNat (nat_lit 32) (nat_lit 2230789090)) := (congr (congrArg Merkle.cmrPair s9) s30).trans (by decide +kernel)
private theorem s139 : Merkle.scribeWordCmr 4 0b1001111011100101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2148671107)) (BitVec.ofNat (nat_lit 32) (nat_lit 1772072136))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2406622420)) (BitVec.ofNat (nat_lit 32) (nat_lit 2181165523))
  (BitVec.ofNat (nat_lit 32) (nat_lit 290242861)) (BitVec.ofNat (nat_lit 32) (nat_lit 1941085903))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1365082145)) (BitVec.ofNat (nat_lit 32) (nat_lit 958891429)) := (congr (congrArg Merkle.cmrPair s137) s138).trans (by decide +kernel)
private theorem s140 : Merkle.scribeWordCmr 5 0b01011100011100001001111011100101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 243685414)) (BitVec.ofNat (nat_lit 32) (nat_lit 3890905051))
  (BitVec.ofNat (nat_lit 32) (nat_lit 825767401)) (BitVec.ofNat (nat_lit 32) (nat_lit 1797671499))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1967833413)) (BitVec.ofNat (nat_lit 32) (nat_lit 3158177525))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4112497974)) (BitVec.ofNat (nat_lit 32) (nat_lit 1554589533)) := (congr (congrArg Merkle.cmrPair s136) s139).trans (by decide +kernel)
private theorem s141 : Merkle.scribeWordCmr 6 0b1010101110101100000010011011100101011100011100001001111011100101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 855054333)) (BitVec.ofNat (nat_lit 32) (nat_lit 1962846694))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2320441203)) (BitVec.ofNat (nat_lit 32) (nat_lit 2305430387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 95495240)) (BitVec.ofNat (nat_lit 32) (nat_lit 254363742))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1411577788)) (BitVec.ofNat (nat_lit 32) (nat_lit 2882973128)) := (congr (congrArg Merkle.cmrPair s134) s140).trans (by decide +kernel)
private theorem s142 : Merkle.scribeWordCmr 7 0b01011100011101111000111001001011100011001110111100111100101001111010101110101100000010011011100101011100011100001001111011100101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4169259269)) (BitVec.ofNat (nat_lit 32) (nat_lit 1156859123))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2797278197)) (BitVec.ofNat (nat_lit 32) (nat_lit 2240605082))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1528672945)) (BitVec.ofNat (nat_lit 32) (nat_lit 540241487))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2934440357)) (BitVec.ofNat (nat_lit 32) (nat_lit 802989204)) := (congr (congrArg Merkle.cmrPair s128) s141).trans (by decide +kernel)
private theorem s143 : Merkle.scribeWordCmr 8 0b1100011000000100011111111001010001000001111011010111110101101101001100000100010101000000011011101001010111000000011111001101100001011100011101111000111001001011100011001110111100111100101001111010101110101100000010011011100101011100011100001001111011100101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1670873958)) (BitVec.ofNat (nat_lit 32) (nat_lit 71704251))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2721609826)) (BitVec.ofNat (nat_lit 32) (nat_lit 1870711394))
  (BitVec.ofNat (nat_lit 32) (nat_lit 583287509)) (BitVec.ofNat (nat_lit 32) (nat_lit 380360541))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1737426519)) (BitVec.ofNat (nat_lit 32) (nat_lit 2951925898)) := (congr (congrArg Merkle.cmrPair s113) s142).trans (by decide +kernel)
private theorem mid143 : SHA256.compressHalf Merkle.identityIv (Merkle.scribeWordCmr 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1715003487)) (BitVec.ofNat (nat_lit 32) (nat_lit 3191547946))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1641163555)) (BitVec.ofNat (nat_lit 32) (nat_lit 1653112686))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3600274778)) (BitVec.ofNat (nat_lit 32) (nat_lit 2136694499))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1675779217)) (BitVec.ofNat (nat_lit 32) (nat_lit 4110966684)) :=
  (congrArg (SHA256.compressHalf Merkle.identityIv) s143).trans (by decide +kernel)
private theorem ihr143 : Merkle.ihrFinalize (Merkle.scribeWordCmr 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5) (Merkle.typeRoot .unit) (Merkle.typeRoot (.word 8)) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1003167145)) (BitVec.ofNat (nat_lit 32) (nat_lit 2582554026))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3589207722)) (BitVec.ofNat (nat_lit 32) (nat_lit 1406741750))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2218620448)) (BitVec.ofNat (nat_lit 32) (nat_lit 614354554))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2076813368)) (BitVec.ofNat (nat_lit 32) (nat_lit 305582623)) :=
  (congr (congrArg (fun x => SHA256.compress2x32 x Merkle.tmrUnit) mid143) ty8).trans (by decide +kernel)

def n3 : Simplicity2Lean.Skel Simplicity.ElementsJet := .word 8 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5
theorem cmr_n3 : n3.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3417160140)) (BitVec.ofNat (nat_lit 32) (nat_lit 4202506159))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1798455675)) (BitVec.ofNat (nat_lit 32) (nat_lit 1107422352))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2499348262)) (BitVec.ofNat (nat_lit 32) (nat_lit 2030375655))
  (BitVec.ofNat (nat_lit 32) (nat_lit 509191147)) (BitVec.ofNat (nat_lit 32) (nat_lit 370050229)) := (congrArg (Merkle.cmrJet 256) ihr143).trans (by decide +kernel)

def n4 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n0 n3
theorem cmr_n4 : n4.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1337373477)) (BitVec.ofNat (nat_lit 32) (nat_lit 2985390591))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2416170767)) (BitVec.ofNat (nat_lit 32) (nat_lit 41391953))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1168676430)) (BitVec.ofNat (nat_lit 32) (nat_lit 1258011679))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1056487306)) (BitVec.ofNat (nat_lit 32) (nat_lit 1391678856)) := (congr (congrArg Merkle.cmrComp cmr_n0) cmr_n3).trans (by decide +kernel)
private theorem s144 : Merkle.scribeWordCmr 4 0b1111100100110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 162009871)) (BitVec.ofNat (nat_lit 32) (nat_lit 2221041108))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1110315137)) (BitVec.ofNat (nat_lit 32) (nat_lit 3220213172))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3064790157)) (BitVec.ofNat (nat_lit 32) (nat_lit 3627455801))
  (BitVec.ofNat (nat_lit 32) (nat_lit 629719200)) (BitVec.ofNat (nat_lit 32) (nat_lit 2524505651)) := (congr (congrArg Merkle.cmrPair s18) s99).trans (by decide +kernel)
private theorem s145 : Merkle.scribeWordCmr 3 0b10001010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3648473966)) (BitVec.ofNat (nat_lit 32) (nat_lit 1679248712))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1356795216)) (BitVec.ofNat (nat_lit 32) (nat_lit 3146677062))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879144988)) (BitVec.ofNat (nat_lit 32) (nat_lit 1036687832))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2730741314)) (BitVec.ofNat (nat_lit 32) (nat_lit 3414908211)) := (congr (congrArg Merkle.cmrPair s41) s25).trans (by decide +kernel)
private theorem s146 : Merkle.scribeWordCmr 3 0b00000001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3700127432)) (BitVec.ofNat (nat_lit 32) (nat_lit 1704303715))
  (BitVec.ofNat (nat_lit 32) (nat_lit 273280042)) (BitVec.ofNat (nat_lit 32) (nat_lit 1063281070))
  (BitVec.ofNat (nat_lit 32) (nat_lit 663333008)) (BitVec.ofNat (nat_lit 32) (nat_lit 1518753768))
  (BitVec.ofNat (nat_lit 32) (nat_lit 96496323)) (BitVec.ofNat (nat_lit 32) (nat_lit 4210291210)) := (congr (congrArg Merkle.cmrPair s32) s67).trans (by decide +kernel)
private theorem s147 : Merkle.scribeWordCmr 4 0b1000101000000001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3306745930)) (BitVec.ofNat (nat_lit 32) (nat_lit 2799585749))
  (BitVec.ofNat (nat_lit 32) (nat_lit 123262054)) (BitVec.ofNat (nat_lit 32) (nat_lit 1880429826))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3836466627)) (BitVec.ofNat (nat_lit 32) (nat_lit 673865146))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4233331215)) (BitVec.ofNat (nat_lit 32) (nat_lit 1198554017)) := (congr (congrArg Merkle.cmrPair s145) s146).trans (by decide +kernel)
private theorem s148 : Merkle.scribeWordCmr 5 0b11111001001100001000101000000001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 339578209)) (BitVec.ofNat (nat_lit 32) (nat_lit 2214772452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1156418095)) (BitVec.ofNat (nat_lit 32) (nat_lit 3418970281))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2745214445)) (BitVec.ofNat (nat_lit 32) (nat_lit 2204433501))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2953193510)) (BitVec.ofNat (nat_lit 32) (nat_lit 3072722548)) := (congr (congrArg Merkle.cmrPair s144) s147).trans (by decide +kernel)
private theorem s149 : Merkle.scribeWordCmr 3 0b10010010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3135722932)) (BitVec.ofNat (nat_lit 32) (nat_lit 1581612284))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3496890096)) (BitVec.ofNat (nat_lit 32) (nat_lit 2611614656))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2711279112)) (BitVec.ofNat (nat_lit 32) (nat_lit 3483535183))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3766909420)) (BitVec.ofNat (nat_lit 32) (nat_lit 3579278422)) := (congr (congrArg Merkle.cmrPair s6) s35).trans (by decide +kernel)
private theorem s150 : Merkle.scribeWordCmr 3 0b01011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 56576179)) (BitVec.ofNat (nat_lit 32) (nat_lit 2829180668))
  (BitVec.ofNat (nat_lit 32) (nat_lit 630454327)) (BitVec.ofNat (nat_lit 32) (nat_lit 3412393588))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3846761393)) (BitVec.ofNat (nat_lit 32) (nat_lit 1768334992))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2328760762)) (BitVec.ofNat (nat_lit 32) (nat_lit 1387282268)) := (congr (congrArg Merkle.cmrPair s30) s41).trans (by decide +kernel)
private theorem s151 : Merkle.scribeWordCmr 4 0b1001001001011000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4039108150)) (BitVec.ofNat (nat_lit 32) (nat_lit 1720955384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1580929790)) (BitVec.ofNat (nat_lit 32) (nat_lit 2377851134))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2538510248)) (BitVec.ofNat (nat_lit 32) (nat_lit 1635325397))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1123547412)) (BitVec.ofNat (nat_lit 32) (nat_lit 4064184048)) := (congr (congrArg Merkle.cmrPair s149) s150).trans (by decide +kernel)
private theorem s152 : Merkle.scribeWordCmr 3 0b11000011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2287315228)) (BitVec.ofNat (nat_lit 32) (nat_lit 2451541986))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1661686632)) (BitVec.ofNat (nat_lit 32) (nat_lit 328864978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3926640598)) (BitVec.ofNat (nat_lit 32) (nat_lit 3482576134))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2743362576)) (BitVec.ofNat (nat_lit 32) (nat_lit 3500623502)) := (congr (congrArg Merkle.cmrPair s21) s98).trans (by decide +kernel)
private theorem s153 : Merkle.scribeWordCmr 3 0b00010000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4282826347)) (BitVec.ofNat (nat_lit 32) (nat_lit 1570198758))
  (BitVec.ofNat (nat_lit 32) (nat_lit 151224981)) (BitVec.ofNat (nat_lit 32) (nat_lit 3205117954))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4083540038)) (BitVec.ofNat (nat_lit 32) (nat_lit 1425613345))
  (BitVec.ofNat (nat_lit 32) (nat_lit 710086538)) (BitVec.ofNat (nat_lit 32) (nat_lit 1042424129)) := (congr (congrArg Merkle.cmrPair s67) s32).trans (by decide +kernel)
private theorem s154 : Merkle.scribeWordCmr 4 0b1100001100010000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 786438476)) (BitVec.ofNat (nat_lit 32) (nat_lit 3166157532))
  (BitVec.ofNat (nat_lit 32) (nat_lit 948838256)) (BitVec.ofNat (nat_lit 32) (nat_lit 538479677))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1633083282)) (BitVec.ofNat (nat_lit 32) (nat_lit 2807004554))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3865955937)) (BitVec.ofNat (nat_lit 32) (nat_lit 4153052597)) := (congr (congrArg Merkle.cmrPair s152) s153).trans (by decide +kernel)
private theorem s155 : Merkle.scribeWordCmr 5 0b10010010010110001100001100010000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2828515205)) (BitVec.ofNat (nat_lit 32) (nat_lit 867120617))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1590037671)) (BitVec.ofNat (nat_lit 32) (nat_lit 2330653529))
  (BitVec.ofNat (nat_lit 32) (nat_lit 266537269)) (BitVec.ofNat (nat_lit 32) (nat_lit 1111957362))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1168651171)) (BitVec.ofNat (nat_lit 32) (nat_lit 1727870489)) := (congr (congrArg Merkle.cmrPair s151) s154).trans (by decide +kernel)
private theorem s156 : Merkle.scribeWordCmr 6 0b1111100100110000100010100000000110010010010110001100001100010000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 914742659)) (BitVec.ofNat (nat_lit 32) (nat_lit 1652408162))
  (BitVec.ofNat (nat_lit 32) (nat_lit 655587473)) (BitVec.ofNat (nat_lit 32) (nat_lit 978022279))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4059398348)) (BitVec.ofNat (nat_lit 32) (nat_lit 4217219767))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3943879303)) (BitVec.ofNat (nat_lit 32) (nat_lit 3531263818)) := (congr (congrArg Merkle.cmrPair s148) s155).trans (by decide +kernel)
private theorem s157 : Merkle.scribeWordCmr 3 0b01001001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 280779439)) (BitVec.ofNat (nat_lit 32) (nat_lit 2922012131))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1942487064)) (BitVec.ofNat (nat_lit 32) (nat_lit 963907808))
  (BitVec.ofNat (nat_lit 32) (nat_lit 678377524)) (BitVec.ofNat (nat_lit 32) (nat_lit 3212710403))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2758963280)) (BitVec.ofNat (nat_lit 32) (nat_lit 2125876805)) := (congr (congrArg Merkle.cmrPair s83) s6).trans (by decide +kernel)
private theorem s158 : Merkle.scribeWordCmr 3 0b00110100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1497597346)) (BitVec.ofNat (nat_lit 32) (nat_lit 2197481449))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4175550101)) (BitVec.ofNat (nat_lit 32) (nat_lit 163309924))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2650171826)) (BitVec.ofNat (nat_lit 32) (nat_lit 2620930276))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2668150905)) (BitVec.ofNat (nat_lit 32) (nat_lit 370735336)) := (congr (congrArg Merkle.cmrPair s98) s83).trans (by decide +kernel)
private theorem s159 : Merkle.scribeWordCmr 4 0b0100100100110100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2397933025)) (BitVec.ofNat (nat_lit 32) (nat_lit 99534669))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2278340924)) (BitVec.ofNat (nat_lit 32) (nat_lit 3849409611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 920812351)) (BitVec.ofNat (nat_lit 32) (nat_lit 2876430090))
  (BitVec.ofNat (nat_lit 32) (nat_lit 657689956)) (BitVec.ofNat (nat_lit 32) (nat_lit 3605425337)) := (congr (congrArg Merkle.cmrPair s157) s158).trans (by decide +kernel)
private theorem s160 : Merkle.scribeWordCmr 3 0b01001111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2906174660)) (BitVec.ofNat (nat_lit 32) (nat_lit 1973628225))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2347197633)) (BitVec.ofNat (nat_lit 32) (nat_lit 2090770602))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3360336088)) (BitVec.ofNat (nat_lit 32) (nat_lit 3214346833))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3927661928)) (BitVec.ofNat (nat_lit 32) (nat_lit 3037997277)) := (congr (congrArg Merkle.cmrPair s83) s17).trans (by decide +kernel)
private theorem s161 : Merkle.scribeWordCmr 3 0b10000101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 750303009)) (BitVec.ofNat (nat_lit 32) (nat_lit 1226451901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1320928766)) (BitVec.ofNat (nat_lit 32) (nat_lit 3182349126))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1368704384)) (BitVec.ofNat (nat_lit 32) (nat_lit 3912505666))
  (BitVec.ofNat (nat_lit 32) (nat_lit 479408253)) (BitVec.ofNat (nat_lit 32) (nat_lit 1839694609)) := (congr (congrArg Merkle.cmrPair s41) s30).trans (by decide +kernel)
private theorem s162 : Merkle.scribeWordCmr 4 0b0100111110000101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 370643926)) (BitVec.ofNat (nat_lit 32) (nat_lit 1988994790))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2372794974)) (BitVec.ofNat (nat_lit 32) (nat_lit 1213765419))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4085441734)) (BitVec.ofNat (nat_lit 32) (nat_lit 2537531252))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1600984346)) (BitVec.ofNat (nat_lit 32) (nat_lit 422360182)) := (congr (congrArg Merkle.cmrPair s160) s161).trans (by decide +kernel)
private theorem s163 : Merkle.scribeWordCmr 5 0b01001001001101000100111110000101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 342362927)) (BitVec.ofNat (nat_lit 32) (nat_lit 3093270952))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2154421869)) (BitVec.ofNat (nat_lit 32) (nat_lit 634624701))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3546654236)) (BitVec.ofNat (nat_lit 32) (nat_lit 2258650272))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2293260688)) (BitVec.ofNat (nat_lit 32) (nat_lit 2573214688)) := (congr (congrArg Merkle.cmrPair s159) s162).trans (by decide +kernel)
private theorem s164 : Merkle.scribeWordCmr 3 0b10011101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1139720016)) (BitVec.ofNat (nat_lit 32) (nat_lit 1599747098))
  (BitVec.ofNat (nat_lit 32) (nat_lit 757155290)) (BitVec.ofNat (nat_lit 32) (nat_lit 2503179649))
  (BitVec.ofNat (nat_lit 32) (nat_lit 300702278)) (BitVec.ofNat (nat_lit 32) (nat_lit 918030132))
  (BitVec.ofNat (nat_lit 32) (nat_lit 291031445)) (BitVec.ofNat (nat_lit 32) (nat_lit 3140033336)) := (congr (congrArg Merkle.cmrPair s6) s19).trans (by decide +kernel)
private theorem s165 : Merkle.scribeWordCmr 4 0b1111100010011101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3603246640)) (BitVec.ofNat (nat_lit 32) (nat_lit 3739012931))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3318704280)) (BitVec.ofNat (nat_lit 32) (nat_lit 370626761))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4128298977)) (BitVec.ofNat (nat_lit 32) (nat_lit 1291216630))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3771609211)) (BitVec.ofNat (nat_lit 32) (nat_lit 4079670488)) := (congr (congrArg Merkle.cmrPair s73) s164).trans (by decide +kernel)
private theorem s166 : Merkle.scribeWordCmr 3 0b01010010 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1827018950)) (BitVec.ofNat (nat_lit 32) (nat_lit 537433983))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2938771028)) (BitVec.ofNat (nat_lit 32) (nat_lit 163575245))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3411844363)) (BitVec.ofNat (nat_lit 32) (nat_lit 4171636374))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2290035822)) (BitVec.ofNat (nat_lit 32) (nat_lit 487332181)) := (congr (congrArg Merkle.cmrPair s30) s35).trans (by decide +kernel)
private theorem s167 : Merkle.scribeWordCmr 3 0b00101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3340516414)) (BitVec.ofNat (nat_lit 32) (nat_lit 2355368916))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3028249876)) (BitVec.ofNat (nat_lit 32) (nat_lit 3345876132))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2510654731)) (BitVec.ofNat (nat_lit 32) (nat_lit 4111726404))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1338138172)) (BitVec.ofNat (nat_lit 32) (nat_lit 930728271)) := (congr (congrArg Merkle.cmrPair s35) s6).trans (by decide +kernel)
private theorem s168 : Merkle.scribeWordCmr 4 0b0101001000101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 655808761)) (BitVec.ofNat (nat_lit 32) (nat_lit 287564384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2761370916)) (BitVec.ofNat (nat_lit 32) (nat_lit 2262646461))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3658582838)) (BitVec.ofNat (nat_lit 32) (nat_lit 3438038985))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2220441)) (BitVec.ofNat (nat_lit 32) (nat_lit 3611603013)) := (congr (congrArg Merkle.cmrPair s166) s167).trans (by decide +kernel)
private theorem s169 : Merkle.scribeWordCmr 5 0b11111000100111010101001000101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 668474698)) (BitVec.ofNat (nat_lit 32) (nat_lit 2798795872))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1623649596)) (BitVec.ofNat (nat_lit 32) (nat_lit 1491857582))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3965278581)) (BitVec.ofNat (nat_lit 32) (nat_lit 2785835408))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4189078442)) (BitVec.ofNat (nat_lit 32) (nat_lit 1341470520)) := (congr (congrArg Merkle.cmrPair s165) s168).trans (by decide +kernel)
private theorem s170 : Merkle.scribeWordCmr 6 0b0100100100110100010011111000010111111000100111010101001000101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1753113934)) (BitVec.ofNat (nat_lit 32) (nat_lit 1594795828))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1146462196)) (BitVec.ofNat (nat_lit 32) (nat_lit 1455653372))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1152270789)) (BitVec.ofNat (nat_lit 32) (nat_lit 399138343))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2374837067)) (BitVec.ofNat (nat_lit 32) (nat_lit 2943289905)) := (congr (congrArg Merkle.cmrPair s163) s169).trans (by decide +kernel)
private theorem s171 : Merkle.scribeWordCmr 7 0b11111001001100001000101000000001100100100101100011000011000100000100100100110100010011111000010111111000100111010101001000101001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2291106984)) (BitVec.ofNat (nat_lit 32) (nat_lit 3431419318))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2707331159)) (BitVec.ofNat (nat_lit 32) (nat_lit 857596551))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3110243062)) (BitVec.ofNat (nat_lit 32) (nat_lit 3812463505))
  (BitVec.ofNat (nat_lit 32) (nat_lit 453825458)) (BitVec.ofNat (nat_lit 32) (nat_lit 3050444479)) := (congr (congrArg Merkle.cmrPair s156) s170).trans (by decide +kernel)
private theorem s172 : Merkle.scribeWordCmr 3 0b10110101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2074302713)) (BitVec.ofNat (nat_lit 32) (nat_lit 61929087))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2381085774)) (BitVec.ofNat (nat_lit 32) (nat_lit 3198589559))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1544653124)) (BitVec.ofNat (nat_lit 32) (nat_lit 2457958634))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2865816288)) (BitVec.ofNat (nat_lit 32) (nat_lit 573090185)) := (congr (congrArg Merkle.cmrPair s8) s30).trans (by decide +kernel)
private theorem s173 : Merkle.scribeWordCmr 3 0b00110001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 853650090)) (BitVec.ofNat (nat_lit 32) (nat_lit 4070819182))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3485172416)) (BitVec.ofNat (nat_lit 32) (nat_lit 4027020433))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3987872567)) (BitVec.ofNat (nat_lit 32) (nat_lit 2990120073))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1787054936)) (BitVec.ofNat (nat_lit 32) (nat_lit 1120737805)) := (congr (congrArg Merkle.cmrPair s98) s67).trans (by decide +kernel)
private theorem s174 : Merkle.scribeWordCmr 4 0b1011010100110001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 441292626)) (BitVec.ofNat (nat_lit 32) (nat_lit 1888663070))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3321745700)) (BitVec.ofNat (nat_lit 32) (nat_lit 1924755860))
  (BitVec.ofNat (nat_lit 32) (nat_lit 840639217)) (BitVec.ofNat (nat_lit 32) (nat_lit 65051387))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1386791140)) (BitVec.ofNat (nat_lit 32) (nat_lit 3295539337)) := (congr (congrArg Merkle.cmrPair s172) s173).trans (by decide +kernel)
private theorem s175 : Merkle.scribeWordCmr 3 0b11001000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3021579651)) (BitVec.ofNat (nat_lit 32) (nat_lit 3604996523))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1924609178)) (BitVec.ofNat (nat_lit 32) (nat_lit 3680913567))
  (BitVec.ofNat (nat_lit 32) (nat_lit 172214951)) (BitVec.ofNat (nat_lit 32) (nat_lit 3467794916))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1128516293)) (BitVec.ofNat (nat_lit 32) (nat_lit 3092053609)) := (congr (congrArg Merkle.cmrPair s21) s41).trans (by decide +kernel)
private theorem s176 : Merkle.scribeWordCmr 4 0b1100100001000101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3281240817)) (BitVec.ofNat (nat_lit 32) (nat_lit 987819709))
  (BitVec.ofNat (nat_lit 32) (nat_lit 718353204)) (BitVec.ofNat (nat_lit 32) (nat_lit 1833111347))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2981085760)) (BitVec.ofNat (nat_lit 32) (nat_lit 1235675933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 628514552)) (BitVec.ofNat (nat_lit 32) (nat_lit 3943332375)) := (congr (congrArg Merkle.cmrPair s175) s100).trans (by decide +kernel)
private theorem s177 : Merkle.scribeWordCmr 5 0b10110101001100011100100001000101 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3096922152)) (BitVec.ofNat (nat_lit 32) (nat_lit 151868943))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1520595144)) (BitVec.ofNat (nat_lit 32) (nat_lit 1338214371))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2865480672)) (BitVec.ofNat (nat_lit 32) (nat_lit 1974088205))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1329948501)) (BitVec.ofNat (nat_lit 32) (nat_lit 1586924776)) := (congr (congrArg Merkle.cmrPair s174) s176).trans (by decide +kernel)
private theorem s178 : Merkle.scribeWordCmr 3 0b10000011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 40833117)) (BitVec.ofNat (nat_lit 32) (nat_lit 1647399380))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1434900901)) (BitVec.ofNat (nat_lit 32) (nat_lit 196995120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3213641853)) (BitVec.ofNat (nat_lit 32) (nat_lit 4080535611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4130973559)) (BitVec.ofNat (nat_lit 32) (nat_lit 4257409822)) := (congr (congrArg Merkle.cmrPair s41) s98).trans (by decide +kernel)
private theorem s179 : Merkle.scribeWordCmr 3 0b01101111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2229462685)) (BitVec.ofNat (nat_lit 32) (nat_lit 1595279810))
  (BitVec.ofNat (nat_lit 32) (nat_lit 896220337)) (BitVec.ofNat (nat_lit 32) (nat_lit 201663094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2596378717)) (BitVec.ofNat (nat_lit 32) (nat_lit 1721997631))
  (BitVec.ofNat (nat_lit 32) (nat_lit 599577972)) (BitVec.ofNat (nat_lit 32) (nat_lit 3218813891)) := (congr (congrArg Merkle.cmrPair s12) s17).trans (by decide +kernel)
private theorem s180 : Merkle.scribeWordCmr 4 0b1000001101101111 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3156129304)) (BitVec.ofNat (nat_lit 32) (nat_lit 867498949))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4203956954)) (BitVec.ofNat (nat_lit 32) (nat_lit 2388220210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3535500833)) (BitVec.ofNat (nat_lit 32) (nat_lit 45145978))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2040779780)) (BitVec.ofNat (nat_lit 32) (nat_lit 1944145768)) := (congr (congrArg Merkle.cmrPair s178) s179).trans (by decide +kernel)
private theorem s181 : Merkle.scribeWordCmr 3 0b10011001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1356528281)) (BitVec.ofNat (nat_lit 32) (nat_lit 2616132666))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2710010331)) (BitVec.ofNat (nat_lit 32) (nat_lit 191275450))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3586313710)) (BitVec.ofNat (nat_lit 32) (nat_lit 3321284885))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3701314002)) (BitVec.ofNat (nat_lit 32) (nat_lit 3170744242)) := (congr (congrArg Merkle.cmrPair s6) s6).trans (by decide +kernel)
private theorem s182 : Merkle.scribeWordCmr 3 0b10110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4287752024)) (BitVec.ofNat (nat_lit 32) (nat_lit 1218793479))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1616140537)) (BitVec.ofNat (nat_lit 32) (nat_lit 1751226419))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2951670499)) (BitVec.ofNat (nat_lit 32) (nat_lit 2186546877))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238163730)) (BitVec.ofNat (nat_lit 32) (nat_lit 1582540951)) := (congr (congrArg Merkle.cmrPair s8) s32).trans (by decide +kernel)
private theorem s183 : Merkle.scribeWordCmr 4 0b1001100110110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 942801187)) (BitVec.ofNat (nat_lit 32) (nat_lit 542452608))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2566250827)) (BitVec.ofNat (nat_lit 32) (nat_lit 4237497543))
  (BitVec.ofNat (nat_lit 32) (nat_lit 160560716)) (BitVec.ofNat (nat_lit 32) (nat_lit 3276556247))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2240933856)) (BitVec.ofNat (nat_lit 32) (nat_lit 1178275259)) := (congr (congrArg Merkle.cmrPair s181) s182).trans (by decide +kernel)
private theorem s184 : Merkle.scribeWordCmr 5 0b10000011011011111001100110110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2670310853)) (BitVec.ofNat (nat_lit 32) (nat_lit 2413769))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1048160759)) (BitVec.ofNat (nat_lit 32) (nat_lit 348221222))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3272207259)) (BitVec.ofNat (nat_lit 32) (nat_lit 17952979))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2733292812)) (BitVec.ofNat (nat_lit 32) (nat_lit 445410299)) := (congr (congrArg Merkle.cmrPair s180) s183).trans (by decide +kernel)
private theorem s185 : Merkle.scribeWordCmr 6 0b1011010100110001110010000100010110000011011011111001100110110000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3684119656)) (BitVec.ofNat (nat_lit 32) (nat_lit 608594697))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4232713909)) (BitVec.ofNat (nat_lit 32) (nat_lit 1875522196))
  (BitVec.ofNat (nat_lit 32) (nat_lit 505641166)) (BitVec.ofNat (nat_lit 32) (nat_lit 2021305161))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1596094493)) (BitVec.ofNat (nat_lit 32) (nat_lit 54595536)) := (congr (congrArg Merkle.cmrPair s177) s184).trans (by decide +kernel)
private theorem s186 : Merkle.scribeWordCmr 3 0b10000110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1954762477)) (BitVec.ofNat (nat_lit 32) (nat_lit 1240026777))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2860713019)) (BitVec.ofNat (nat_lit 32) (nat_lit 1641879381))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1534785814)) (BitVec.ofNat (nat_lit 32) (nat_lit 4250747981))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3278477595)) (BitVec.ofNat (nat_lit 32) (nat_lit 3888880720)) := (congr (congrArg Merkle.cmrPair s41) s12).trans (by decide +kernel)
private theorem s187 : Merkle.scribeWordCmr 4 0b1000011000000001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1472020055)) (BitVec.ofNat (nat_lit 32) (nat_lit 640741029))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3029498316)) (BitVec.ofNat (nat_lit 32) (nat_lit 1408821321))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4062596060)) (BitVec.ofNat (nat_lit 32) (nat_lit 280049036))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3582284533)) (BitVec.ofNat (nat_lit 32) (nat_lit 3826179504)) := (congr (congrArg Merkle.cmrPair s186) s146).trans (by decide +kernel)
private theorem s188 : Merkle.scribeWordCmr 3 0b11110001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1689317423)) (BitVec.ofNat (nat_lit 32) (nat_lit 2871527190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2151361348)) (BitVec.ofNat (nat_lit 32) (nat_lit 4024068107))
  (BitVec.ofNat (nat_lit 32) (nat_lit 314134291)) (BitVec.ofNat (nat_lit 32) (nat_lit 3903594275))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3077954280)) (BitVec.ofNat (nat_lit 32) (nat_lit 4041720747)) := (congr (congrArg Merkle.cmrPair s17) s67).trans (by decide +kernel)
private theorem s189 : Merkle.scribeWordCmr 3 0b00010011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3794313975)) (BitVec.ofNat (nat_lit 32) (nat_lit 851131117))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1865418544)) (BitVec.ofNat (nat_lit 32) (nat_lit 356946463))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2169995932)) (BitVec.ofNat (nat_lit 32) (nat_lit 1400140402))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2140946963)) (BitVec.ofNat (nat_lit 32) (nat_lit 1467341734)) := (congr (congrArg Merkle.cmrPair s67) s98).trans (by decide +kernel)
private theorem s190 : Merkle.scribeWordCmr 4 0b1111000100010011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1840748363)) (BitVec.ofNat (nat_lit 32) (nat_lit 3640961526))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4089512920)) (BitVec.ofNat (nat_lit 32) (nat_lit 2827521066))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1079643947)) (BitVec.ofNat (nat_lit 32) (nat_lit 2190446120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1886964168)) (BitVec.ofNat (nat_lit 32) (nat_lit 592209462)) := (congr (congrArg Merkle.cmrPair s188) s189).trans (by decide +kernel)
private theorem s191 : Merkle.scribeWordCmr 5 0b10000110000000011111000100010011 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 437602273)) (BitVec.ofNat (nat_lit 32) (nat_lit 2783261742))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1975935156)) (BitVec.ofNat (nat_lit 32) (nat_lit 2586867808))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3693638604)) (BitVec.ofNat (nat_lit 32) (nat_lit 397738452))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2471125720)) (BitVec.ofNat (nat_lit 32) (nat_lit 3826577630)) := (congr (congrArg Merkle.cmrPair s187) s190).trans (by decide +kernel)
private theorem s192 : Merkle.scribeWordCmr 3 0b10111100 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3148513957)) (BitVec.ofNat (nat_lit 32) (nat_lit 3328566398))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1448719257)) (BitVec.ofNat (nat_lit 32) (nat_lit 1948223933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3864160962)) (BitVec.ofNat (nat_lit 32) (nat_lit 188594430))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1386885322)) (BitVec.ofNat (nat_lit 32) (nat_lit 795446701)) := (congr (congrArg Merkle.cmrPair s8) s21).trans (by decide +kernel)
private theorem s193 : Merkle.scribeWordCmr 3 0b11100000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1889283762)) (BitVec.ofNat (nat_lit 32) (nat_lit 4218789168))
  (BitVec.ofNat (nat_lit 32) (nat_lit 315477718)) (BitVec.ofNat (nat_lit 32) (nat_lit 2368975462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2260859869)) (BitVec.ofNat (nat_lit 32) (nat_lit 3334725119))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2151846185)) (BitVec.ofNat (nat_lit 32) (nat_lit 1828801477)) := (congr (congrArg Merkle.cmrPair s9) s32).trans (by decide +kernel)
private theorem s194 : Merkle.scribeWordCmr 4 0b1011110011100000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 846640279)) (BitVec.ofNat (nat_lit 32) (nat_lit 3581435949))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2698461292)) (BitVec.ofNat (nat_lit 32) (nat_lit 2081837962))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2906000850)) (BitVec.ofNat (nat_lit 32) (nat_lit 1047075749))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2633283035)) (BitVec.ofNat (nat_lit 32) (nat_lit 1351543044)) := (congr (congrArg Merkle.cmrPair s192) s193).trans (by decide +kernel)
private theorem s195 : Merkle.scribeWordCmr 3 0b00110110 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 15525681)) (BitVec.ofNat (nat_lit 32) (nat_lit 195198934))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2995344691)) (BitVec.ofNat (nat_lit 32) (nat_lit 1185344964))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3954997617)) (BitVec.ofNat (nat_lit 32) (nat_lit 2969210016))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1549514011)) (BitVec.ofNat (nat_lit 32) (nat_lit 3465600705)) := (congr (congrArg Merkle.cmrPair s98) s12).trans (by decide +kernel)
private theorem s196 : Merkle.scribeWordCmr 4 0b0011011011111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3287981984)) (BitVec.ofNat (nat_lit 32) (nat_lit 418097352))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2492391323)) (BitVec.ofNat (nat_lit 32) (nat_lit 1119353611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4173594223)) (BitVec.ofNat (nat_lit 32) (nat_lit 1839293838))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3380315755)) (BitVec.ofNat (nat_lit 32) (nat_lit 4289644995)) := (congr (congrArg Merkle.cmrPair s195) s18).trans (by decide +kernel)
private theorem s197 : Merkle.scribeWordCmr 5 0b10111100111000000011011011111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3306781690)) (BitVec.ofNat (nat_lit 32) (nat_lit 617243516))
  (BitVec.ofNat (nat_lit 32) (nat_lit 914266989)) (BitVec.ofNat (nat_lit 32) (nat_lit 1098067144))
  (BitVec.ofNat (nat_lit 32) (nat_lit 683473127)) (BitVec.ofNat (nat_lit 32) (nat_lit 2221553507))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2597222904)) (BitVec.ofNat (nat_lit 32) (nat_lit 2583508952)) := (congr (congrArg Merkle.cmrPair s194) s196).trans (by decide +kernel)
private theorem s198 : Merkle.scribeWordCmr 6 0b1000011000000001111100010001001110111100111000000011011011111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3690214430)) (BitVec.ofNat (nat_lit 32) (nat_lit 2355485582))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1041231608)) (BitVec.ofNat (nat_lit 32) (nat_lit 1110741399))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2539410212)) (BitVec.ofNat (nat_lit 32) (nat_lit 2993282647))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2998224710)) (BitVec.ofNat (nat_lit 32) (nat_lit 4081962785)) := (congr (congrArg Merkle.cmrPair s191) s197).trans (by decide +kernel)
private theorem s199 : Merkle.scribeWordCmr 7 0b10110101001100011100100001000101100000110110111110011001101100001000011000000001111100010001001110111100111000000011011011111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4163877476)) (BitVec.ofNat (nat_lit 32) (nat_lit 264764669))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4269177789)) (BitVec.ofNat (nat_lit 32) (nat_lit 3648966506))
  (BitVec.ofNat (nat_lit 32) (nat_lit 477641085)) (BitVec.ofNat (nat_lit 32) (nat_lit 3632761688))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1445629944)) (BitVec.ofNat (nat_lit 32) (nat_lit 2081926343)) := (congr (congrArg Merkle.cmrPair s185) s198).trans (by decide +kernel)
private theorem s200 : Merkle.scribeWordCmr 8 0b1111100100110000100010100000000110010010010110001100001100010000010010010011010001001111100001011111100010011101010100100010100110110101001100011100100001000101100000110110111110011001101100001000011000000001111100010001001110111100111000000011011011111001 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 29700153)) (BitVec.ofNat (nat_lit 32) (nat_lit 3542095456))
  (BitVec.ofNat (nat_lit 32) (nat_lit 202157183)) (BitVec.ofNat (nat_lit 32) (nat_lit 3107220558))
  (BitVec.ofNat (nat_lit 32) (nat_lit 863412138)) (BitVec.ofNat (nat_lit 32) (nat_lit 3600934854))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3960681489)) (BitVec.ofNat (nat_lit 32) (nat_lit 3683299570)) := (congr (congrArg Merkle.cmrPair s171) s199).trans (by decide +kernel)
private theorem mid200 : SHA256.compressHalf Merkle.identityIv (Merkle.scribeWordCmr 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1547647509)) (BitVec.ofNat (nat_lit 32) (nat_lit 4117398482))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2250760714)) (BitVec.ofNat (nat_lit 32) (nat_lit 3990705589))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3115279015)) (BitVec.ofNat (nat_lit 32) (nat_lit 241531927))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3355709433)) (BitVec.ofNat (nat_lit 32) (nat_lit 288834365)) :=
  (congrArg (SHA256.compressHalf Merkle.identityIv) s200).trans (by decide +kernel)
private theorem ihr200 : Merkle.ihrFinalize (Merkle.scribeWordCmr 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9) (Merkle.typeRoot .unit) (Merkle.typeRoot (.word 8)) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3017976410)) (BitVec.ofNat (nat_lit 32) (nat_lit 186305149))
  (BitVec.ofNat (nat_lit 32) (nat_lit 641039505)) (BitVec.ofNat (nat_lit 32) (nat_lit 3522838370))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4210598760)) (BitVec.ofNat (nat_lit 32) (nat_lit 2695365400))
  (BitVec.ofNat (nat_lit 32) (nat_lit 341076565)) (BitVec.ofNat (nat_lit 32) (nat_lit 855413701)) :=
  (congr (congrArg (fun x => SHA256.compress2x32 x Merkle.tmrUnit) mid200) ty8).trans (by decide +kernel)

def n5 : Simplicity2Lean.Skel Simplicity.ElementsJet := .word 8 0xf9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9
theorem cmr_n5 : n5.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3395648276)) (BitVec.ofNat (nat_lit 32) (nat_lit 2016154408))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3861971193)) (BitVec.ofNat (nat_lit 32) (nat_lit 885386228))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3797265779)) (BitVec.ofNat (nat_lit 32) (nat_lit 636174228))
  (BitVec.ofNat (nat_lit 32) (nat_lit 298607295)) (BitVec.ofNat (nat_lit 32) (nat_lit 2553304755)) := (congrArg (Merkle.cmrJet 256) ihr200).trans (by decide +kernel)

def n6 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n0 n5
theorem cmr_n6 : n6.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3172464710)) (BitVec.ofNat (nat_lit 32) (nat_lit 572903682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2536812481)) (BitVec.ofNat (nat_lit 32) (nat_lit 1832656728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3370775778)) (BitVec.ofNat (nat_lit 32) (nat_lit 1788182937))
  (BitVec.ofNat (nat_lit 32) (nat_lit 217660935)) (BitVec.ofNat (nat_lit 32) (nat_lit 2224408681)) := (congr (congrArg Merkle.cmrComp cmr_n0) cmr_n5).trans (by decide +kernel)

def n7 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n4 n6
theorem cmr_n7 : n7.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3342322875)) (BitVec.ofNat (nat_lit 32) (nat_lit 935133521))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3704859138)) (BitVec.ofNat (nat_lit 32) (nat_lit 3058564444))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2676700416)) (BitVec.ofNat (nat_lit 32) (nat_lit 4269470622))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3802085058)) (BitVec.ofNat (nat_lit 32) (nat_lit 1187077096)) := (congr (congrArg Merkle.cmrPair cmr_n4) cmr_n6).trans (by decide +kernel)

def n8 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n2 n7
theorem cmr_n8 : n8.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4050170421)) (BitVec.ofNat (nat_lit 32) (nat_lit 2521184310))
  (BitVec.ofNat (nat_lit 32) (nat_lit 859137641)) (BitVec.ofNat (nat_lit 32) (nat_lit 559979607))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3655192014)) (BitVec.ofNat (nat_lit 32) (nat_lit 158099139))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1488910514)) (BitVec.ofNat (nat_lit 32) (nat_lit 1916151315)) := (congr (congrArg Merkle.cmrPair cmr_n2) cmr_n7).trans (by decide +kernel)

def n9 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n9 : n9.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n10 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n8 n9
theorem cmr_n10 : n10.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 899936863)) (BitVec.ofNat (nat_lit 32) (nat_lit 579404696))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2148243773)) (BitVec.ofNat (nat_lit 32) (nat_lit 1140404441))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1537039211)) (BitVec.ofNat (nat_lit 32) (nat_lit 2074410050))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2362330484)) (BitVec.ofNat (nat_lit 32) (nat_lit 2721872916)) := (congr (congrArg Merkle.cmrPair cmr_n8) cmr_n9).trans (by decide +kernel)

def n11 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n11 : n11.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n12 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n11
theorem cmr_n12 : n12.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n11).trans (by decide +kernel)

def n13 : Simplicity2Lean.Skel Simplicity.ElementsJet := .witness
theorem cmr_n13 : n13.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2700905963)) (BitVec.ofNat (nat_lit 32) (nat_lit 3598280983))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3362486189)) (BitVec.ofNat (nat_lit 32) (nat_lit 3984778950))
  (BitVec.ofNat (nat_lit 32) (nat_lit 373917850)) (BitVec.ofNat (nat_lit 32) (nat_lit 3908234597))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3044753834)) (BitVec.ofNat (nat_lit 32) (nat_lit 2643518325)) := by decide +kernel

def n14 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n12 n13
theorem cmr_n14 : n14.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4036662665)) (BitVec.ofNat (nat_lit 32) (nat_lit 4099766174))
  (BitVec.ofNat (nat_lit 32) (nat_lit 739050898)) (BitVec.ofNat (nat_lit 32) (nat_lit 2380171179))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2014050957)) (BitVec.ofNat (nat_lit 32) (nat_lit 2105846015))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1212742009)) (BitVec.ofNat (nat_lit 32) (nat_lit 306050502)) := (congr (congrArg Merkle.cmrPair cmr_n12) cmr_n13).trans (by decide +kernel)

def n15 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n11
theorem cmr_n15 : n15.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n11).trans (by decide +kernel)

def n16 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n16 : n16.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n17 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n15 n16
theorem cmr_n17 : n17.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1615734638)) (BitVec.ofNat (nat_lit 32) (nat_lit 3652368889))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4103857213)) (BitVec.ofNat (nat_lit 32) (nat_lit 367598755))
  (BitVec.ofNat (nat_lit 32) (nat_lit 158996555)) (BitVec.ofNat (nat_lit 32) (nat_lit 3342907228))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2055213302)) (BitVec.ofNat (nat_lit 32) (nat_lit 1238905310)) := (congr (congrArg Merkle.cmrPair cmr_n15) cmr_n16).trans (by decide +kernel)

def n18 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n18 : n18.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n19 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n18
theorem cmr_n19 : n19.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n18).trans (by decide +kernel)

def n20 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n19
theorem cmr_n20 : n20.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033)) (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362)) (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219)) (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323)) (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n19).trans (by decide +kernel)

def n21 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n21 : n21.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n22 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n20 n21
theorem cmr_n22 : n22.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3366128800)) (BitVec.ofNat (nat_lit 32) (nat_lit 4008021969))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3910122153)) (BitVec.ofNat (nat_lit 32) (nat_lit 2945881102))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1522823653)) (BitVec.ofNat (nat_lit 32) (nat_lit 3063412704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1201769336)) (BitVec.ofNat (nat_lit 32) (nat_lit 1640585189)) := (congr (congrArg Merkle.cmrPair cmr_n20) cmr_n21).trans (by decide +kernel)

def n23 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n23 : n23.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830)) (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319)) (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679)) (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756)) (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel
private theorem s201 : Merkle.scribeWordCmr 3 0b00000000 = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2062780090)) (BitVec.ofNat (nat_lit 32) (nat_lit 767171531))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1289597551)) (BitVec.ofNat (nat_lit 32) (nat_lit 4249432133))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2399322980)) (BitVec.ofNat (nat_lit 32) (nat_lit 3621747903))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2739995998)) (BitVec.ofNat (nat_lit 32) (nat_lit 73029156)) := (congr (congrArg Merkle.cmrPair s32) s32).trans (by decide +kernel)
private theorem mid201 : SHA256.compressHalf Merkle.identityIv (Merkle.scribeWordCmr 3 0x00) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1745288628)) (BitVec.ofNat (nat_lit 32) (nat_lit 3079375628))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1165143182)) (BitVec.ofNat (nat_lit 32) (nat_lit 3997684891))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1566239979)) (BitVec.ofNat (nat_lit 32) (nat_lit 3722842108))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2024416959)) (BitVec.ofNat (nat_lit 32) (nat_lit 3483337722)) :=
  (congrArg (SHA256.compressHalf Merkle.identityIv) s201).trans (by decide +kernel)
private theorem ihr201 : Merkle.ihrFinalize (Merkle.scribeWordCmr 3 0x00) (Merkle.typeRoot .unit) (Merkle.typeRoot (.word 3)) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 492222766)) (BitVec.ofNat (nat_lit 32) (nat_lit 903154234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3811289017)) (BitVec.ofNat (nat_lit 32) (nat_lit 3733911836))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1393704934)) (BitVec.ofNat (nat_lit 32) (nat_lit 1004906980))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2911957301)) (BitVec.ofNat (nat_lit 32) (nat_lit 3338534581)) :=
  (congr (congrArg (fun x => SHA256.compress2x32 x Merkle.tmrUnit) mid201) ty3).trans (by decide +kernel)

def n24 : Simplicity2Lean.Skel Simplicity.ElementsJet := .word 3 0x00
theorem cmr_n24 : n24.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3776957890)) (BitVec.ofNat (nat_lit 32) (nat_lit 2475350485))
  (BitVec.ofNat (nat_lit 32) (nat_lit 449364884)) (BitVec.ofNat (nat_lit 32) (nat_lit 2481677440))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1177568875)) (BitVec.ofNat (nat_lit 32) (nat_lit 546669298))
  (BitVec.ofNat (nat_lit 32) (nat_lit 839778999)) (BitVec.ofNat (nat_lit 32) (nat_lit 3670242256)) := (congrArg (Merkle.cmrJet 8) ihr201).trans (by decide +kernel)

def n25 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n23 n24
theorem cmr_n25 : n25.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 626183793)) (BitVec.ofNat (nat_lit 32) (nat_lit 3143885974))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3865417755)) (BitVec.ofNat (nat_lit 32) (nat_lit 1327459623))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1102718728)) (BitVec.ofNat (nat_lit 32) (nat_lit 2490768549))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2051560342)) (BitVec.ofNat (nat_lit 32) (nat_lit 2492992397)) := (congr (congrArg Merkle.cmrComp cmr_n23) cmr_n24).trans (by decide +kernel)

def n26 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n26 : n26.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n27 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n26
theorem cmr_n27 : n27.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n26).trans (by decide +kernel)

def n28 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n27
theorem cmr_n28 : n28.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167)) (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171)) (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n27).trans (by decide +kernel)

def n29 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n28
theorem cmr_n29 : n29.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 11275428)) (BitVec.ofNat (nat_lit 32) (nat_lit 450534477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977768933)) (BitVec.ofNat (nat_lit 32) (nat_lit 3017892557))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3260249229)) (BitVec.ofNat (nat_lit 32) (nat_lit 3339419088))
  (BitVec.ofNat (nat_lit 32) (nat_lit 646976662)) (BitVec.ofNat (nat_lit 32) (nat_lit 706073402)) := (congrArg Merkle.cmrDrop cmr_n28).trans (by decide +kernel)

def n30 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n30 : n30.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n31 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n30
theorem cmr_n31 : n31.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n30).trans (by decide +kernel)

def n32 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n31
theorem cmr_n32 : n32.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167)) (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171)) (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n31).trans (by decide +kernel)

def n33 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n29 n32
theorem cmr_n33 : n33.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2974254222)) (BitVec.ofNat (nat_lit 32) (nat_lit 765785453))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2927659795)) (BitVec.ofNat (nat_lit 32) (nat_lit 3689854457))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3438055132)) (BitVec.ofNat (nat_lit 32) (nat_lit 2047238912))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3460906815)) (BitVec.ofNat (nat_lit 32) (nat_lit 546892903)) := (congr (congrArg Merkle.cmrPair cmr_n29) cmr_n32).trans (by decide +kernel)

def n34 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n25 n33
theorem cmr_n34 : n34.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 390274743)) (BitVec.ofNat (nat_lit 32) (nat_lit 2353383968))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2404593625)) (BitVec.ofNat (nat_lit 32) (nat_lit 2904355636))
  (BitVec.ofNat (nat_lit 32) (nat_lit 524818931)) (BitVec.ofNat (nat_lit 32) (nat_lit 1652059300))
  (BitVec.ofNat (nat_lit 32) (nat_lit 409529344)) (BitVec.ofNat (nat_lit 32) (nat_lit 2632955884)) := (congr (congrArg Merkle.cmrPair cmr_n25) cmr_n33).trans (by decide +kernel)

def n35 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n30
theorem cmr_n35 : n35.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n30).trans (by decide +kernel)

def n36 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n35
theorem cmr_n36 : n36.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033)) (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362)) (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219)) (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323)) (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n35).trans (by decide +kernel)

def n37 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n37 : n37.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n38 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n36 n37
theorem cmr_n38 : n38.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3366128800)) (BitVec.ofNat (nat_lit 32) (nat_lit 4008021969))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3910122153)) (BitVec.ofNat (nat_lit 32) (nat_lit 2945881102))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1522823653)) (BitVec.ofNat (nat_lit 32) (nat_lit 3063412704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1201769336)) (BitVec.ofNat (nat_lit 32) (nat_lit 1640585189)) := (congr (congrArg Merkle.cmrPair cmr_n36) cmr_n37).trans (by decide +kernel)

def n39 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n39 : n39.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n40 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n39
theorem cmr_n40 : n40.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n39).trans (by decide +kernel)

def n41 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n40
theorem cmr_n41 : n41.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662)) (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771)) (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625)) (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n40).trans (by decide +kernel)

def n42 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n26
theorem cmr_n42 : n42.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n26).trans (by decide +kernel)

def n43 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n42
theorem cmr_n43 : n43.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662)) (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771)) (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625)) (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n42).trans (by decide +kernel)

def n44 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n43
theorem cmr_n44 : n44.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 932736600)) (BitVec.ofNat (nat_lit 32) (nat_lit 3214401732))
  (BitVec.ofNat (nat_lit 32) (nat_lit 989620152)) (BitVec.ofNat (nat_lit 32) (nat_lit 3920765725))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3780652618)) (BitVec.ofNat (nat_lit 32) (nat_lit 1077972688))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3048762735)) (BitVec.ofNat (nat_lit 32) (nat_lit 1179423802)) := (congrArg Merkle.cmrDrop cmr_n43).trans (by decide +kernel)

def n45 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n45 : n45.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n46 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n45
theorem cmr_n46 : n46.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n45).trans (by decide +kernel)

def n47 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n44 n46
theorem cmr_n47 : n47.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1607273565)) (BitVec.ofNat (nat_lit 32) (nat_lit 3000660235))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2755920778)) (BitVec.ofNat (nat_lit 32) (nat_lit 743497477))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1291311360)) (BitVec.ofNat (nat_lit 32) (nat_lit 2043957682))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1081262521)) (BitVec.ofNat (nat_lit 32) (nat_lit 2447855277)) := (congr (congrArg Merkle.cmrPair cmr_n44) cmr_n46).trans (by decide +kernel)

def n48 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n48 : n48.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830)) (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319)) (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679)) (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756)) (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n49 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.sigAllHash)
theorem cmr_n49 : n49.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1791311167)) (BitVec.ofNat (nat_lit 32) (nat_lit 2478361331))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3934598318)) (BitVec.ofNat (nat_lit 32) (nat_lit 1630190898))
  (BitVec.ofNat (nat_lit 32) (nat_lit 844966671)) (BitVec.ofNat (nat_lit 32) (nat_lit 3960987190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2937024938)) (BitVec.ofNat (nat_lit 32) (nat_lit 2542763230)) := by decide +kernel

def n50 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n48 n49
theorem cmr_n50 : n50.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060840238)) (BitVec.ofNat (nat_lit 32) (nat_lit 2730872726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2907053305)) (BitVec.ofNat (nat_lit 32) (nat_lit 1002590383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1297431138)) (BitVec.ofNat (nat_lit 32) (nat_lit 3262480365))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3861304867)) (BitVec.ofNat (nat_lit 32) (nat_lit 231254375)) := (congr (congrArg Merkle.cmrComp cmr_n48) cmr_n49).trans (by decide +kernel)

def n51 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n50 n11
theorem cmr_n51 : n51.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2204197971)) (BitVec.ofNat (nat_lit 32) (nat_lit 1113811132))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3957083825)) (BitVec.ofNat (nat_lit 32) (nat_lit 2625226137))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1191606005)) (BitVec.ofNat (nat_lit 32) (nat_lit 300065814))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3501483446)) (BitVec.ofNat (nat_lit 32) (nat_lit 169060046)) := (congr (congrArg Merkle.cmrPair cmr_n50) cmr_n11).trans (by decide +kernel)

def n52 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n27
theorem cmr_n52 : n52.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662)) (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771)) (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625)) (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n27).trans (by decide +kernel)

def n53 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n26
theorem cmr_n53 : n53.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n26).trans (by decide +kernel)

def n54 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n52 n53
theorem cmr_n54 : n54.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 283943132)) (BitVec.ofNat (nat_lit 32) (nat_lit 1270096977))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1376706038)) (BitVec.ofNat (nat_lit 32) (nat_lit 3239887727))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1147130208)) (BitVec.ofNat (nat_lit 32) (nat_lit 3705217572))
  (BitVec.ofNat (nat_lit 32) (nat_lit 958046572)) (BitVec.ofNat (nat_lit 32) (nat_lit 3358096943)) := (congr (congrArg Merkle.cmrPair cmr_n52) cmr_n53).trans (by decide +kernel)

def n55 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n45
theorem cmr_n55 : n55.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n45).trans (by decide +kernel)

def n56 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n55
theorem cmr_n56 : n56.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033)) (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362)) (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219)) (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323)) (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n55).trans (by decide +kernel)

def n57 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n54 n56
theorem cmr_n57 : n57.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4112811698)) (BitVec.ofNat (nat_lit 32) (nat_lit 2555475291))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2902625263)) (BitVec.ofNat (nat_lit 32) (nat_lit 2209099164))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4253971434)) (BitVec.ofNat (nat_lit 32) (nat_lit 2261096889))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1641034161)) (BitVec.ofNat (nat_lit 32) (nat_lit 2252062774)) := (congr (congrArg Merkle.cmrPair cmr_n54) cmr_n56).trans (by decide +kernel)

def n58 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.curve .bip0340Verify))
theorem cmr_n58 : n58.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3385088650)) (BitVec.ofNat (nat_lit 32) (nat_lit 3968227604))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1006512886)) (BitVec.ofNat (nat_lit 32) (nat_lit 3939798350))
  (BitVec.ofNat (nat_lit 32) (nat_lit 88229178)) (BitVec.ofNat (nat_lit 32) (nat_lit 3404221339))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3147261291)) (BitVec.ofNat (nat_lit 32) (nat_lit 1728831453)) := by decide +kernel

def n59 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n57 n58
theorem cmr_n59 : n59.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1298397302)) (BitVec.ofNat (nat_lit 32) (nat_lit 4050030301))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1656793748)) (BitVec.ofNat (nat_lit 32) (nat_lit 763329084))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1694208414)) (BitVec.ofNat (nat_lit 32) (nat_lit 986649769))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1184000817)) (BitVec.ofNat (nat_lit 32) (nat_lit 3850531884)) := (congr (congrArg Merkle.cmrComp cmr_n57) cmr_n58).trans (by decide +kernel)

def n60 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n60 : n60.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830)) (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319)) (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679)) (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756)) (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n61 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n59 n60
theorem cmr_n61 : n61.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1518915991)) (BitVec.ofNat (nat_lit 32) (nat_lit 844653478))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1016493776)) (BitVec.ofNat (nat_lit 32) (nat_lit 4138130124))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3488277915)) (BitVec.ofNat (nat_lit 32) (nat_lit 4242740767))
  (BitVec.ofNat (nat_lit 32) (nat_lit 223590310)) (BitVec.ofNat (nat_lit 32) (nat_lit 854300248)) := (congr (congrArg Merkle.cmrPair cmr_n59) cmr_n60).trans (by decide +kernel)

def n62 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n9
theorem cmr_n62 : n62.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n9).trans (by decide +kernel)

def n63 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n61 n62
theorem cmr_n63 : n63.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 327065443)) (BitVec.ofNat (nat_lit 32) (nat_lit 1280443128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1743664668)) (BitVec.ofNat (nat_lit 32) (nat_lit 3660576022))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2020552890)) (BitVec.ofNat (nat_lit 32) (nat_lit 986155308))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692784006)) (BitVec.ofNat (nat_lit 32) (nat_lit 1872310389)) := (congr (congrArg Merkle.cmrComp cmr_n61) cmr_n62).trans (by decide +kernel)

def n64 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n51 n63
theorem cmr_n64 : n64.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2562263729)) (BitVec.ofNat (nat_lit 32) (nat_lit 895989427))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1516568404)) (BitVec.ofNat (nat_lit 32) (nat_lit 3235589384))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1717683255)) (BitVec.ofNat (nat_lit 32) (nat_lit 3382806038))
  (BitVec.ofNat (nat_lit 32) (nat_lit 569215984)) (BitVec.ofNat (nat_lit 32) (nat_lit 3217021976)) := (congr (congrArg Merkle.cmrComp cmr_n51) cmr_n63).trans (by decide +kernel)

def n65 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n47 n64
theorem cmr_n65 : n65.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1199093358)) (BitVec.ofNat (nat_lit 32) (nat_lit 891871197))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1907380491)) (BitVec.ofNat (nat_lit 32) (nat_lit 1006536643))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2153639435)) (BitVec.ofNat (nat_lit 32) (nat_lit 3071221286))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2279688984)) (BitVec.ofNat (nat_lit 32) (nat_lit 1567362685)) := (congr (congrArg Merkle.cmrComp cmr_n47) cmr_n64).trans (by decide +kernel)

def n66 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n40
theorem cmr_n66 : n66.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662)) (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771)) (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625)) (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n40).trans (by decide +kernel)

def n67 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.scalar (.increment .w8)))
theorem cmr_n67 : n67.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 208764548)) (BitVec.ofNat (nat_lit 32) (nat_lit 3748102719))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1463923669)) (BitVec.ofNat (nat_lit 32) (nat_lit 1572779122))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2620118575)) (BitVec.ofNat (nat_lit 32) (nat_lit 1562242876))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2882329964)) (BitVec.ofNat (nat_lit 32) (nat_lit 3101472108)) := by decide +kernel

def n68 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n66 n67
theorem cmr_n68 : n68.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 629559949)) (BitVec.ofNat (nat_lit 32) (nat_lit 4011402157))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2948700876)) (BitVec.ofNat (nat_lit 32) (nat_lit 3316754975))
  (BitVec.ofNat (nat_lit 32) (nat_lit 771060428)) (BitVec.ofNat (nat_lit 32) (nat_lit 1110288273))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2796906175)) (BitVec.ofNat (nat_lit 32) (nat_lit 2378985107)) := (congr (congrArg Merkle.cmrComp cmr_n66) cmr_n67).trans (by decide +kernel)

def n69 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n69 : n69.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n70 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n68 n69
theorem cmr_n70 : n70.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 638216739)) (BitVec.ofNat (nat_lit 32) (nat_lit 1925357082))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3394061776)) (BitVec.ofNat (nat_lit 32) (nat_lit 2770852326))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1417879073)) (BitVec.ofNat (nat_lit 32) (nat_lit 2777037815))
  (BitVec.ofNat (nat_lit 32) (nat_lit 310724280)) (BitVec.ofNat (nat_lit 32) (nat_lit 4223886597)) := (congr (congrArg Merkle.cmrPair cmr_n68) cmr_n69).trans (by decide +kernel)

def n71 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n71 : n71.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n72 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n71
theorem cmr_n72 : n72.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n71).trans (by decide +kernel)

def n73 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n72
theorem cmr_n73 : n73.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2501643167)) (BitVec.ofNat (nat_lit 32) (nat_lit 3408937234))
  (BitVec.ofNat (nat_lit 32) (nat_lit 306943171)) (BitVec.ofNat (nat_lit 32) (nat_lit 3331001110))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060477161)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590851039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 926657367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3939188940)) := (congrArg Merkle.cmrTake cmr_n72).trans (by decide +kernel)

def n74 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.scalar (.complement .w1)))
theorem cmr_n74 : n74.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3983863480)) (BitVec.ofNat (nat_lit 32) (nat_lit 973129491))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3423925054)) (BitVec.ofNat (nat_lit 32) (nat_lit 4266996611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3439595980)) (BitVec.ofNat (nat_lit 32) (nat_lit 807468425))
  (BitVec.ofNat (nat_lit 32) (nat_lit 663950951)) (BitVec.ofNat (nat_lit 32) (nat_lit 1569787494)) := by decide +kernel

def n75 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n71 n74
theorem cmr_n75 : n75.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3970164317)) (BitVec.ofNat (nat_lit 32) (nat_lit 4135041230))
  (BitVec.ofNat (nat_lit 32) (nat_lit 363620513)) (BitVec.ofNat (nat_lit 32) (nat_lit 3677108036))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1898959755)) (BitVec.ofNat (nat_lit 32) (nat_lit 80042819))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3779875706)) (BitVec.ofNat (nat_lit 32) (nat_lit 278275651)) := (congr (congrArg Merkle.cmrComp cmr_n71) cmr_n74).trans (by decide +kernel)

def n76 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n73 n75
theorem cmr_n76 : n76.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 35577979)) (BitVec.ofNat (nat_lit 32) (nat_lit 2252081864))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3419499291)) (BitVec.ofNat (nat_lit 32) (nat_lit 732337662))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2077401962)) (BitVec.ofNat (nat_lit 32) (nat_lit 3270912096))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2238631930)) (BitVec.ofNat (nat_lit 32) (nat_lit 1792944823)) := (congr (congrArg Merkle.cmrComp cmr_n73) cmr_n75).trans (by decide +kernel)

def n77 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.verify))
theorem cmr_n77 : n77.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 876506561)) (BitVec.ofNat (nat_lit 32) (nat_lit 1799312104))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1044073676)) (BitVec.ofNat (nat_lit 32) (nat_lit 2579023609))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1778864099)) (BitVec.ofNat (nat_lit 32) (nat_lit 2570222323))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1690052702)) (BitVec.ofNat (nat_lit 32) (nat_lit 697779618)) := by decide +kernel

def n78 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n76 n77
theorem cmr_n78 : n78.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3349839695)) (BitVec.ofNat (nat_lit 32) (nat_lit 24189616))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2243196411)) (BitVec.ofNat (nat_lit 32) (nat_lit 3262100882))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2613190717)) (BitVec.ofNat (nat_lit 32) (nat_lit 3196369351))
  (BitVec.ofNat (nat_lit 32) (nat_lit 323968822)) (BitVec.ofNat (nat_lit 32) (nat_lit 2690145649)) := (congr (congrArg Merkle.cmrComp cmr_n76) cmr_n77).trans (by decide +kernel)

def n79 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n39
theorem cmr_n79 : n79.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n39).trans (by decide +kernel)

def n80 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n79
theorem cmr_n80 : n80.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3918414471)) (BitVec.ofNat (nat_lit 32) (nat_lit 2778409901))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1735270188)) (BitVec.ofNat (nat_lit 32) (nat_lit 634249128))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1585564551)) (BitVec.ofNat (nat_lit 32) (nat_lit 3491049547))
  (BitVec.ofNat (nat_lit 32) (nat_lit 930080177)) (BitVec.ofNat (nat_lit 32) (nat_lit 3887207186)) := (congrArg Merkle.cmrTake cmr_n79).trans (by decide +kernel)

def n81 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n78 n80
theorem cmr_n81 : n81.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 576469505)) (BitVec.ofNat (nat_lit 32) (nat_lit 4207926208))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2764656313)) (BitVec.ofNat (nat_lit 32) (nat_lit 849007072))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1259803864)) (BitVec.ofNat (nat_lit 32) (nat_lit 964442058))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1491322845)) (BitVec.ofNat (nat_lit 32) (nat_lit 854168116)) := (congr (congrArg Merkle.cmrPair cmr_n78) cmr_n80).trans (by decide +kernel)

def n82 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n39
theorem cmr_n82 : n82.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n39).trans (by decide +kernel)

def n83 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n81 n82
theorem cmr_n83 : n83.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3115527090)) (BitVec.ofNat (nat_lit 32) (nat_lit 1910428946))
  (BitVec.ofNat (nat_lit 32) (nat_lit 532595536)) (BitVec.ofNat (nat_lit 32) (nat_lit 2419192624))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700006328)) (BitVec.ofNat (nat_lit 32) (nat_lit 1988700902))
  (BitVec.ofNat (nat_lit 32) (nat_lit 768094664)) (BitVec.ofNat (nat_lit 32) (nat_lit 4214155690)) := (congr (congrArg Merkle.cmrComp cmr_n81) cmr_n82).trans (by decide +kernel)

def n84 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n70 n83
theorem cmr_n84 : n84.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1949950168)) (BitVec.ofNat (nat_lit 32) (nat_lit 2632240725))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1360109561)) (BitVec.ofNat (nat_lit 32) (nat_lit 594299657))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3039074869)) (BitVec.ofNat (nat_lit 32) (nat_lit 213442861))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1800571199)) (BitVec.ofNat (nat_lit 32) (nat_lit 3393167191)) := (congr (congrArg Merkle.cmrComp cmr_n70) cmr_n83).trans (by decide +kernel)

def n85 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n65 n84
theorem cmr_n85 : n85.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1570319947)) (BitVec.ofNat (nat_lit 32) (nat_lit 2655195963))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3327604125)) (BitVec.ofNat (nat_lit 32) (nat_lit 2888777661))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3735977411)) (BitVec.ofNat (nat_lit 32) (nat_lit 626229214))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1426988099)) (BitVec.ofNat (nat_lit 32) (nat_lit 830679466)) := (congr (congrArg Merkle.cmrPair cmr_n65) cmr_n84).trans (by decide +kernel)

def n86 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n85 n82
theorem cmr_n86 : n86.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4024659206)) (BitVec.ofNat (nat_lit 32) (nat_lit 1768281022))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2745828740)) (BitVec.ofNat (nat_lit 32) (nat_lit 2388609273))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1355273126)) (BitVec.ofNat (nat_lit 32) (nat_lit 3072494617))
  (BitVec.ofNat (nat_lit 32) (nat_lit 76612168)) (BitVec.ofNat (nat_lit 32) (nat_lit 2152045317)) := (congr (congrArg Merkle.cmrComp cmr_n85) cmr_n82).trans (by decide +kernel)

def n87 : Simplicity2Lean.Skel Simplicity.ElementsJet := .case n41 n86
theorem cmr_n87 : n87.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 414745452)) (BitVec.ofNat (nat_lit 32) (nat_lit 3603330229))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3050880397)) (BitVec.ofNat (nat_lit 32) (nat_lit 2656789263))
  (BitVec.ofNat (nat_lit 32) (nat_lit 212858459)) (BitVec.ofNat (nat_lit 32) (nat_lit 1756021040))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2923085138)) (BitVec.ofNat (nat_lit 32) (nat_lit 954310803)) := (congr (congrArg Merkle.cmrCase cmr_n41) cmr_n86).trans (by decide +kernel)

def n88 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n38 n87
theorem cmr_n88 : n88.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1911494441)) (BitVec.ofNat (nat_lit 32) (nat_lit 2567673980))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3661666512)) (BitVec.ofNat (nat_lit 32) (nat_lit 623213325))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1008420827)) (BitVec.ofNat (nat_lit 32) (nat_lit 1140672433))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1339961304)) (BitVec.ofNat (nat_lit 32) (nat_lit 1012894692)) := (congr (congrArg Merkle.cmrComp cmr_n38) cmr_n87).trans (by decide +kernel)

def n89 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n34 n88
theorem cmr_n89 : n89.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1710880259)) (BitVec.ofNat (nat_lit 32) (nat_lit 3646701465))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1457271295)) (BitVec.ofNat (nat_lit 32) (nat_lit 1039711989))
  (BitVec.ofNat (nat_lit 32) (nat_lit 878369788)) (BitVec.ofNat (nat_lit 32) (nat_lit 187772562))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1885392532)) (BitVec.ofNat (nat_lit 32) (nat_lit 1433181253)) := (congr (congrArg Merkle.cmrComp cmr_n34) cmr_n88).trans (by decide +kernel)

def n90 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n90 : n90.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n91 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n89 n90
theorem cmr_n91 : n91.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2081159411)) (BitVec.ofNat (nat_lit 32) (nat_lit 1948618728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2047161237)) (BitVec.ofNat (nat_lit 32) (nat_lit 1105182278))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2954222887)) (BitVec.ofNat (nat_lit 32) (nat_lit 503536961))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1129368941)) (BitVec.ofNat (nat_lit 32) (nat_lit 2229105966)) := (congr (congrArg Merkle.cmrPair cmr_n89) cmr_n90).trans (by decide +kernel)

def n92 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n39
theorem cmr_n92 : n92.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n39).trans (by decide +kernel)

def n93 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n26
theorem cmr_n93 : n93.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n26).trans (by decide +kernel)

def n94 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n93
theorem cmr_n94 : n94.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662)) (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771)) (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625)) (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n93).trans (by decide +kernel)

def n95 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n94
theorem cmr_n95 : n95.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4230017456)) (BitVec.ofNat (nat_lit 32) (nat_lit 511744728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 25705704)) (BitVec.ofNat (nat_lit 32) (nat_lit 3026492666))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3560530610)) (BitVec.ofNat (nat_lit 32) (nat_lit 3219928912))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2395095315)) (BitVec.ofNat (nat_lit 32) (nat_lit 1585960006)) := (congrArg Merkle.cmrTake cmr_n94).trans (by decide +kernel)

def n96 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n95
theorem cmr_n96 : n96.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 223939003)) (BitVec.ofNat (nat_lit 32) (nat_lit 1291721606))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4084210226)) (BitVec.ofNat (nat_lit 32) (nat_lit 3887287696))
  (BitVec.ofNat (nat_lit 32) (nat_lit 532341974)) (BitVec.ofNat (nat_lit 32) (nat_lit 278740880))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1503300461)) (BitVec.ofNat (nat_lit 32) (nat_lit 1120322628)) := (congrArg Merkle.cmrDrop cmr_n95).trans (by decide +kernel)

def n97 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n96
theorem cmr_n97 : n97.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3528616944)) (BitVec.ofNat (nat_lit 32) (nat_lit 3384264149))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3586632015)) (BitVec.ofNat (nat_lit 32) (nat_lit 1102507014))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2407670664)) (BitVec.ofNat (nat_lit 32) (nat_lit 3445571305))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2855875790)) (BitVec.ofNat (nat_lit 32) (nat_lit 1144245551)) := (congrArg Merkle.cmrDrop cmr_n96).trans (by decide +kernel)

def n98 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n30
theorem cmr_n98 : n98.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n30).trans (by decide +kernel)

def n99 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n98
theorem cmr_n99 : n99.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662)) (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771)) (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625)) (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n98).trans (by decide +kernel)

def n100 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n99
theorem cmr_n100 : n100.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4230017456)) (BitVec.ofNat (nat_lit 32) (nat_lit 511744728))
  (BitVec.ofNat (nat_lit 32) (nat_lit 25705704)) (BitVec.ofNat (nat_lit 32) (nat_lit 3026492666))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3560530610)) (BitVec.ofNat (nat_lit 32) (nat_lit 3219928912))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2395095315)) (BitVec.ofNat (nat_lit 32) (nat_lit 1585960006)) := (congrArg Merkle.cmrTake cmr_n99).trans (by decide +kernel)

def n101 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n100
theorem cmr_n101 : n101.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 223939003)) (BitVec.ofNat (nat_lit 32) (nat_lit 1291721606))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4084210226)) (BitVec.ofNat (nat_lit 32) (nat_lit 3887287696))
  (BitVec.ofNat (nat_lit 32) (nat_lit 532341974)) (BitVec.ofNat (nat_lit 32) (nat_lit 278740880))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1503300461)) (BitVec.ofNat (nat_lit 32) (nat_lit 1120322628)) := (congrArg Merkle.cmrDrop cmr_n100).trans (by decide +kernel)

def n102 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n97 n101
theorem cmr_n102 : n102.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 4506563)) (BitVec.ofNat (nat_lit 32) (nat_lit 3703595345))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2590203865)) (BitVec.ofNat (nat_lit 32) (nat_lit 1161711611))
  (BitVec.ofNat (nat_lit 32) (nat_lit 864099786)) (BitVec.ofNat (nat_lit 32) (nat_lit 1176230645))
  (BitVec.ofNat (nat_lit 32) (nat_lit 592065833)) (BitVec.ofNat (nat_lit 32) (nat_lit 3095149648)) := (congr (congrArg Merkle.cmrPair cmr_n97) cmr_n101).trans (by decide +kernel)

def n103 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n92 n102
theorem cmr_n103 : n103.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2196926574)) (BitVec.ofNat (nat_lit 32) (nat_lit 1539443162))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3949375987)) (BitVec.ofNat (nat_lit 32) (nat_lit 2855568246))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1845496803)) (BitVec.ofNat (nat_lit 32) (nat_lit 1429361039))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3980570073)) (BitVec.ofNat (nat_lit 32) (nat_lit 3631841389)) := (congr (congrArg Merkle.cmrPair cmr_n92) cmr_n102).trans (by decide +kernel)

def n104 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n103 n88
theorem cmr_n104 : n104.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2112547545)) (BitVec.ofNat (nat_lit 32) (nat_lit 3504921251))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3011707676)) (BitVec.ofNat (nat_lit 32) (nat_lit 1081531786))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3690920581)) (BitVec.ofNat (nat_lit 32) (nat_lit 376441431))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2555385700)) (BitVec.ofNat (nat_lit 32) (nat_lit 271678949)) := (congr (congrArg Merkle.cmrComp cmr_n103) cmr_n88).trans (by decide +kernel)

def n105 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n105 : n105.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n106 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n104 n105
theorem cmr_n106 : n106.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1549267779)) (BitVec.ofNat (nat_lit 32) (nat_lit 2119165189))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2506247558)) (BitVec.ofNat (nat_lit 32) (nat_lit 4077805958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1496379820)) (BitVec.ofNat (nat_lit 32) (nat_lit 807366018))
  (BitVec.ofNat (nat_lit 32) (nat_lit 66328666)) (BitVec.ofNat (nat_lit 32) (nat_lit 4054409796)) := (congr (congrArg Merkle.cmrPair cmr_n104) cmr_n105).trans (by decide +kernel)

def n107 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n39
theorem cmr_n107 : n107.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n39).trans (by decide +kernel)

def n108 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n26
theorem cmr_n108 : n108.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n26).trans (by decide +kernel)

def n109 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n108
theorem cmr_n109 : n109.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033)) (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362)) (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219)) (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323)) (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n108).trans (by decide +kernel)

def n110 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n109
theorem cmr_n110 : n110.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1431648300)) (BitVec.ofNat (nat_lit 32) (nat_lit 1368380027))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4237012971)) (BitVec.ofNat (nat_lit 32) (nat_lit 3033764372))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2255904499)) (BitVec.ofNat (nat_lit 32) (nat_lit 3772471839))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3274660076)) (BitVec.ofNat (nat_lit 32) (nat_lit 436316541)) := (congrArg Merkle.cmrTake cmr_n109).trans (by decide +kernel)

def n111 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n110
theorem cmr_n111 : n111.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 633064706)) (BitVec.ofNat (nat_lit 32) (nat_lit 4288923489))
  (BitVec.ofNat (nat_lit 32) (nat_lit 752759241)) (BitVec.ofNat (nat_lit 32) (nat_lit 3496825675))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1555499876)) (BitVec.ofNat (nat_lit 32) (nat_lit 3661693383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 721926729)) (BitVec.ofNat (nat_lit 32) (nat_lit 175159424)) := (congrArg Merkle.cmrDrop cmr_n110).trans (by decide +kernel)

def n112 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n111
theorem cmr_n112 : n112.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1175516668)) (BitVec.ofNat (nat_lit 32) (nat_lit 142284887))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3159891774)) (BitVec.ofNat (nat_lit 32) (nat_lit 2122942800))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3548373791)) (BitVec.ofNat (nat_lit 32) (nat_lit 1555338730))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2156588050)) (BitVec.ofNat (nat_lit 32) (nat_lit 3971125548)) := (congrArg Merkle.cmrDrop cmr_n111).trans (by decide +kernel)

def n113 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n112
theorem cmr_n113 : n113.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2297129410)) (BitVec.ofNat (nat_lit 32) (nat_lit 3519094235))
  (BitVec.ofNat (nat_lit 32) (nat_lit 866940476)) (BitVec.ofNat (nat_lit 32) (nat_lit 3592410406))
  (BitVec.ofNat (nat_lit 32) (nat_lit 637819977)) (BitVec.ofNat (nat_lit 32) (nat_lit 3857197763))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1742614333)) (BitVec.ofNat (nat_lit 32) (nat_lit 2109209626)) := (congrArg Merkle.cmrDrop cmr_n112).trans (by decide +kernel)

def n114 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n30
theorem cmr_n114 : n114.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2095934375)) (BitVec.ofNat (nat_lit 32) (nat_lit 1088848917))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1619752777)) (BitVec.ofNat (nat_lit 32) (nat_lit 2483365219))
  (BitVec.ofNat (nat_lit 32) (nat_lit 264961842)) (BitVec.ofNat (nat_lit 32) (nat_lit 2711998120))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2692166367)) (BitVec.ofNat (nat_lit 32) (nat_lit 3590454841)) := (congrArg Merkle.cmrDrop cmr_n30).trans (by decide +kernel)

def n115 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n114
theorem cmr_n115 : n115.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 829648033)) (BitVec.ofNat (nat_lit 32) (nat_lit 1764379094))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3003719362)) (BitVec.ofNat (nat_lit 32) (nat_lit 1058901515))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4238634219)) (BitVec.ofNat (nat_lit 32) (nat_lit 1941948690))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3225405323)) (BitVec.ofNat (nat_lit 32) (nat_lit 733792730)) := (congrArg Merkle.cmrDrop cmr_n114).trans (by decide +kernel)

def n116 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n115
theorem cmr_n116 : n116.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1431648300)) (BitVec.ofNat (nat_lit 32) (nat_lit 1368380027))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4237012971)) (BitVec.ofNat (nat_lit 32) (nat_lit 3033764372))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2255904499)) (BitVec.ofNat (nat_lit 32) (nat_lit 3772471839))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3274660076)) (BitVec.ofNat (nat_lit 32) (nat_lit 436316541)) := (congrArg Merkle.cmrTake cmr_n115).trans (by decide +kernel)

def n117 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n116
theorem cmr_n117 : n117.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 633064706)) (BitVec.ofNat (nat_lit 32) (nat_lit 4288923489))
  (BitVec.ofNat (nat_lit 32) (nat_lit 752759241)) (BitVec.ofNat (nat_lit 32) (nat_lit 3496825675))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1555499876)) (BitVec.ofNat (nat_lit 32) (nat_lit 3661693383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 721926729)) (BitVec.ofNat (nat_lit 32) (nat_lit 175159424)) := (congrArg Merkle.cmrDrop cmr_n116).trans (by decide +kernel)

def n118 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n117
theorem cmr_n118 : n118.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1175516668)) (BitVec.ofNat (nat_lit 32) (nat_lit 142284887))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3159891774)) (BitVec.ofNat (nat_lit 32) (nat_lit 2122942800))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3548373791)) (BitVec.ofNat (nat_lit 32) (nat_lit 1555338730))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2156588050)) (BitVec.ofNat (nat_lit 32) (nat_lit 3971125548)) := (congrArg Merkle.cmrDrop cmr_n117).trans (by decide +kernel)

def n119 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n113 n118
theorem cmr_n119 : n119.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 570114013)) (BitVec.ofNat (nat_lit 32) (nat_lit 1283764658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4210330634)) (BitVec.ofNat (nat_lit 32) (nat_lit 4110330145))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2944454607)) (BitVec.ofNat (nat_lit 32) (nat_lit 2372178566))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4187745734)) (BitVec.ofNat (nat_lit 32) (nat_lit 2514266489)) := (congr (congrArg Merkle.cmrPair cmr_n113) cmr_n118).trans (by decide +kernel)

def n120 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n107 n119
theorem cmr_n120 : n120.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3507257931)) (BitVec.ofNat (nat_lit 32) (nat_lit 2023290356))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3833121220)) (BitVec.ofNat (nat_lit 32) (nat_lit 2562267278))
  (BitVec.ofNat (nat_lit 32) (nat_lit 944939474)) (BitVec.ofNat (nat_lit 32) (nat_lit 2083763621))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4285005567)) (BitVec.ofNat (nat_lit 32) (nat_lit 2849035039)) := (congr (congrArg Merkle.cmrPair cmr_n107) cmr_n119).trans (by decide +kernel)

def n121 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n120 n88
theorem cmr_n121 : n121.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 908862578)) (BitVec.ofNat (nat_lit 32) (nat_lit 474014822))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1267548078)) (BitVec.ofNat (nat_lit 32) (nat_lit 2884705951))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1908713260)) (BitVec.ofNat (nat_lit 32) (nat_lit 2659628510))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3125747379)) (BitVec.ofNat (nat_lit 32) (nat_lit 1547927810)) := (congr (congrArg Merkle.cmrComp cmr_n120) cmr_n88).trans (by decide +kernel)

def n122 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n122 : n122.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n123 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n121 n122
theorem cmr_n123 : n123.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3931023175)) (BitVec.ofNat (nat_lit 32) (nat_lit 684140926))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3317656964)) (BitVec.ofNat (nat_lit 32) (nat_lit 3039436474))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3219343905)) (BitVec.ofNat (nat_lit 32) (nat_lit 3412498394))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1742197706)) (BitVec.ofNat (nat_lit 32) (nat_lit 1125765471)) := (congr (congrArg Merkle.cmrPair cmr_n121) cmr_n122).trans (by decide +kernel)

def n124 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n124 : n124.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830)) (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319)) (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679)) (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756)) (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel
private theorem mid50 : SHA256.compressHalf Merkle.identityIv (Merkle.scribeWordCmr 3 0x02) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3422317676)) (BitVec.ofNat (nat_lit 32) (nat_lit 319153589))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1039915995)) (BitVec.ofNat (nat_lit 32) (nat_lit 534733727))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2855462575)) (BitVec.ofNat (nat_lit 32) (nat_lit 1293579438))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1989884465)) (BitVec.ofNat (nat_lit 32) (nat_lit 786307590)) :=
  (congrArg (SHA256.compressHalf Merkle.identityIv) s50).trans (by decide +kernel)
private theorem ihr50 : Merkle.ihrFinalize (Merkle.scribeWordCmr 3 0x02) (Merkle.typeRoot .unit) (Merkle.typeRoot (.word 3)) = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3308383018)) (BitVec.ofNat (nat_lit 32) (nat_lit 1049070412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2615288282)) (BitVec.ofNat (nat_lit 32) (nat_lit 1393441704))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1365019127)) (BitVec.ofNat (nat_lit 32) (nat_lit 3109553790))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2154601099)) (BitVec.ofNat (nat_lit 32) (nat_lit 1125600219)) :=
  (congr (congrArg (fun x => SHA256.compress2x32 x Merkle.tmrUnit) mid50) ty3).trans (by decide +kernel)

def n125 : Simplicity2Lean.Skel Simplicity.ElementsJet := .word 3 0x02
theorem cmr_n125 : n125.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1818115203)) (BitVec.ofNat (nat_lit 32) (nat_lit 1250970023))
  (BitVec.ofNat (nat_lit 32) (nat_lit 773840657)) (BitVec.ofNat (nat_lit 32) (nat_lit 975728147))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3389244336)) (BitVec.ofNat (nat_lit 32) (nat_lit 3534988972))
  (BitVec.ofNat (nat_lit 32) (nat_lit 171644654)) (BitVec.ofNat (nat_lit 32) (nat_lit 2664075249)) := (congrArg (Merkle.cmrJet 8) ihr50).trans (by decide +kernel)

def n126 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n124 n125
theorem cmr_n126 : n126.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 39445482)) (BitVec.ofNat (nat_lit 32) (nat_lit 93098650))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4199925243)) (BitVec.ofNat (nat_lit 32) (nat_lit 138005358))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2376325293)) (BitVec.ofNat (nat_lit 32) (nat_lit 2655819991))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1259343709)) (BitVec.ofNat (nat_lit 32) (nat_lit 3282703105)) := (congr (congrArg Merkle.cmrComp cmr_n124) cmr_n125).trans (by decide +kernel)

def n127 : Simplicity2Lean.Skel Simplicity.ElementsJet := .iden
theorem cmr_n127 : n127.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1410996841)) (BitVec.ofNat (nat_lit 32) (nat_lit 3175861210))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2134126862)) (BitVec.ofNat (nat_lit 32) (nat_lit 813233958))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1144070907)) (BitVec.ofNat (nat_lit 32) (nat_lit 3424433462))
  (BitVec.ofNat (nat_lit 32) (nat_lit 209216748)) (BitVec.ofNat (nat_lit 32) (nat_lit 221395648)) := by decide +kernel

def n128 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n126 n127
theorem cmr_n128 : n128.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3450241333)) (BitVec.ofNat (nat_lit 32) (nat_lit 1710655684))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3270573736)) (BitVec.ofNat (nat_lit 32) (nat_lit 3573089544))
  (BitVec.ofNat (nat_lit 32) (nat_lit 346473434)) (BitVec.ofNat (nat_lit 32) (nat_lit 1304513395))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3951383484)) (BitVec.ofNat (nat_lit 32) (nat_lit 346379160)) := (congr (congrArg Merkle.cmrPair cmr_n126) cmr_n127).trans (by decide +kernel)

def n129 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n39
theorem cmr_n129 : n129.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n39).trans (by decide +kernel)

def n130 : Simplicity2Lean.Skel Simplicity.ElementsJet := .drop n129
theorem cmr_n130 : n130.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3975543662)) (BitVec.ofNat (nat_lit 32) (nat_lit 1454368776))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1700743097)) (BitVec.ofNat (nat_lit 32) (nat_lit 1623823610))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1576089771)) (BitVec.ofNat (nat_lit 32) (nat_lit 1745317329))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1879934625)) (BitVec.ofNat (nat_lit 32) (nat_lit 1914676660)) := (congrArg Merkle.cmrDrop cmr_n129).trans (by decide +kernel)

def n131 : Simplicity2Lean.Skel Simplicity.ElementsJet := .take n39
theorem cmr_n131 : n131.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1331154421)) (BitVec.ofNat (nat_lit 32) (nat_lit 3773549353))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3511396188)) (BitVec.ofNat (nat_lit 32) (nat_lit 2000952555))
  (BitVec.ofNat (nat_lit 32) (nat_lit 700569848)) (BitVec.ofNat (nat_lit 32) (nat_lit 2830642085))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2552746024)) (BitVec.ofNat (nat_lit 32) (nat_lit 362552770)) := (congrArg Merkle.cmrTake cmr_n39).trans (by decide +kernel)

def n132 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n130 n131
theorem cmr_n132 : n132.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 283943132)) (BitVec.ofNat (nat_lit 32) (nat_lit 1270096977))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1376706038)) (BitVec.ofNat (nat_lit 32) (nat_lit 3239887727))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1147130208)) (BitVec.ofNat (nat_lit 32) (nat_lit 3705217572))
  (BitVec.ofNat (nat_lit 32) (nat_lit 958046572)) (BitVec.ofNat (nat_lit 32) (nat_lit 3358096943)) := (congr (congrArg Merkle.cmrPair cmr_n130) cmr_n131).trans (by decide +kernel)

def n133 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.scalar (.eq .w8)))
theorem cmr_n133 : n133.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2574810018)) (BitVec.ofNat (nat_lit 32) (nat_lit 1731055851))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1300049577)) (BitVec.ofNat (nat_lit 32) (nat_lit 2487869071))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2039381169)) (BitVec.ofNat (nat_lit 32) (nat_lit 2175132006))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3785703320)) (BitVec.ofNat (nat_lit 32) (nat_lit 45490276)) := by decide +kernel

def n134 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n132 n133
theorem cmr_n134 : n134.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2510457794)) (BitVec.ofNat (nat_lit 32) (nat_lit 2613286983))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2148218895)) (BitVec.ofNat (nat_lit 32) (nat_lit 2898814083))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2373230351)) (BitVec.ofNat (nat_lit 32) (nat_lit 1612373933))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1473624039)) (BitVec.ofNat (nat_lit 32) (nat_lit 2798126129)) := (congr (congrArg Merkle.cmrComp cmr_n132) cmr_n133).trans (by decide +kernel)

def n135 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n134 n77
theorem cmr_n135 : n135.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 151414043)) (BitVec.ofNat (nat_lit 32) (nat_lit 2732263520))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3568918254)) (BitVec.ofNat (nat_lit 32) (nat_lit 1688440251))
  (BitVec.ofNat (nat_lit 32) (nat_lit 245281440)) (BitVec.ofNat (nat_lit 32) (nat_lit 827336057))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3535703846)) (BitVec.ofNat (nat_lit 32) (nat_lit 3207225381)) := (congr (congrArg Merkle.cmrComp cmr_n134) cmr_n77).trans (by decide +kernel)

def n136 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n136 : n136.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830)) (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319)) (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679)) (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756)) (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n137 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n135 n136
theorem cmr_n137 : n137.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2101685574)) (BitVec.ofNat (nat_lit 32) (nat_lit 3440478784))
  (BitVec.ofNat (nat_lit 32) (nat_lit 480945477)) (BitVec.ofNat (nat_lit 32) (nat_lit 3219303483))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3000133477)) (BitVec.ofNat (nat_lit 32) (nat_lit 3844204375))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2999726382)) (BitVec.ofNat (nat_lit 32) (nat_lit 3178558395)) := (congr (congrArg Merkle.cmrPair cmr_n135) cmr_n136).trans (by decide +kernel)

def n138 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n137 n62
theorem cmr_n138 : n138.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1984310547)) (BitVec.ofNat (nat_lit 32) (nat_lit 2055611787))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3491338312)) (BitVec.ofNat (nat_lit 32) (nat_lit 1544826453))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3498404357)) (BitVec.ofNat (nat_lit 32) (nat_lit 21530947))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2183579775)) (BitVec.ofNat (nat_lit 32) (nat_lit 2261710246)) := (congr (congrArg Merkle.cmrComp cmr_n137) cmr_n62).trans (by decide +kernel)

def n139 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n128 n138
theorem cmr_n139 : n139.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2870140297)) (BitVec.ofNat (nat_lit 32) (nat_lit 3350628158))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4204261276)) (BitVec.ofNat (nat_lit 32) (nat_lit 2436970137))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3943020733)) (BitVec.ofNat (nat_lit 32) (nat_lit 3507080783))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3311331675)) (BitVec.ofNat (nat_lit 32) (nat_lit 1957455563)) := (congr (congrArg Merkle.cmrComp cmr_n128) cmr_n138).trans (by decide +kernel)

def n140 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n123 n139
theorem cmr_n140 : n140.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1142730455)) (BitVec.ofNat (nat_lit 32) (nat_lit 3998017942))
  (BitVec.ofNat (nat_lit 32) (nat_lit 205275780)) (BitVec.ofNat (nat_lit 32) (nat_lit 627614093))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3134558655)) (BitVec.ofNat (nat_lit 32) (nat_lit 4083444499))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1894748158)) (BitVec.ofNat (nat_lit 32) (nat_lit 3906685669)) := (congr (congrArg Merkle.cmrComp cmr_n123) cmr_n139).trans (by decide +kernel)

def n141 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n106 n140
theorem cmr_n141 : n141.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2017749041)) (BitVec.ofNat (nat_lit 32) (nat_lit 2387130276))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1833652931)) (BitVec.ofNat (nat_lit 32) (nat_lit 3669318541))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2138093424)) (BitVec.ofNat (nat_lit 32) (nat_lit 639467418))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1328745318)) (BitVec.ofNat (nat_lit 32) (nat_lit 250965129)) := (congr (congrArg Merkle.cmrComp cmr_n106) cmr_n140).trans (by decide +kernel)

def n142 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n91 n141
theorem cmr_n142 : n142.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3576210940)) (BitVec.ofNat (nat_lit 32) (nat_lit 3736637796))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1111678637)) (BitVec.ofNat (nat_lit 32) (nat_lit 2354489149))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4111036892)) (BitVec.ofNat (nat_lit 32) (nat_lit 769179825))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2954354494)) (BitVec.ofNat (nat_lit 32) (nat_lit 1568991023)) := (congr (congrArg Merkle.cmrComp cmr_n91) cmr_n141).trans (by decide +kernel)

def n143 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n22 n142
theorem cmr_n143 : n143.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1499653663)) (BitVec.ofNat (nat_lit 32) (nat_lit 371468285))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2139303416)) (BitVec.ofNat (nat_lit 32) (nat_lit 4179864049))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1375945234)) (BitVec.ofNat (nat_lit 32) (nat_lit 1825075787))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1559341536)) (BitVec.ofNat (nat_lit 32) (nat_lit 3865215637)) := (congr (congrArg Merkle.cmrComp cmr_n22) cmr_n142).trans (by decide +kernel)

def n144 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n17 n143
theorem cmr_n144 : n144.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3419682351)) (BitVec.ofNat (nat_lit 32) (nat_lit 1432690347))
  (BitVec.ofNat (nat_lit 32) (nat_lit 414228767)) (BitVec.ofNat (nat_lit 32) (nat_lit 131095434))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2681242388)) (BitVec.ofNat (nat_lit 32) (nat_lit 2956659733))
  (BitVec.ofNat (nat_lit 32) (nat_lit 977861999)) (BitVec.ofNat (nat_lit 32) (nat_lit 3994301971)) := (congr (congrArg Merkle.cmrComp cmr_n17) cmr_n143).trans (by decide +kernel)

def n145 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n14 n144
theorem cmr_n145 : n145.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1036568044)) (BitVec.ofNat (nat_lit 32) (nat_lit 1116654740))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2110124689)) (BitVec.ofNat (nat_lit 32) (nat_lit 1096774750))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1319927664)) (BitVec.ofNat (nat_lit 32) (nat_lit 3185072381))
  (BitVec.ofNat (nat_lit 32) (nat_lit 844999865)) (BitVec.ofNat (nat_lit 32) (nat_lit 1144487936)) := (congr (congrArg Merkle.cmrComp cmr_n14) cmr_n144).trans (by decide +kernel)

def n146 : Simplicity2Lean.Skel Simplicity.ElementsJet := .unit
theorem cmr_n146 : n146.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3288993830)) (BitVec.ofNat (nat_lit 32) (nat_lit 1064580788))
  (BitVec.ofNat (nat_lit 32) (nat_lit 369806319)) (BitVec.ofNat (nat_lit 32) (nat_lit 473365412))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3192755679)) (BitVec.ofNat (nat_lit 32) (nat_lit 404395658))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4272643756)) (BitVec.ofNat (nat_lit 32) (nat_lit 612032503)) := by decide +kernel

def n147 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n145 n146
theorem cmr_n147 : n147.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2813322429)) (BitVec.ofNat (nat_lit 32) (nat_lit 2461845840))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3418876998)) (BitVec.ofNat (nat_lit 32) (nat_lit 2180362471))
  (BitVec.ofNat (nat_lit 32) (nat_lit 319813696)) (BitVec.ofNat (nat_lit 32) (nat_lit 2649047847))
  (BitVec.ofNat (nat_lit 32) (nat_lit 27799516)) (BitVec.ofNat (nat_lit 32) (nat_lit 630410347)) := (congr (congrArg Merkle.cmrPair cmr_n145) cmr_n146).trans (by decide +kernel)

def n148 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n147 n62
theorem cmr_n148 : n148.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 445825675)) (BitVec.ofNat (nat_lit 32) (nat_lit 1011696835))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3886549378)) (BitVec.ofNat (nat_lit 32) (nat_lit 3075223913))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2431827359)) (BitVec.ofNat (nat_lit 32) (nat_lit 3124817304))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2899729555)) (BitVec.ofNat (nat_lit 32) (nat_lit 2234871678)) := (congr (congrArg Merkle.cmrComp cmr_n147) cmr_n62).trans (by decide +kernel)

def n149 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n10 n148
theorem cmr_n149 : n149.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2942011774)) (BitVec.ofNat (nat_lit 32) (nat_lit 4290251270))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4195956259)) (BitVec.ofNat (nat_lit 32) (nat_lit 1203208317))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3236394218)) (BitVec.ofNat (nat_lit 32) (nat_lit 4096204133))
  (BitVec.ofNat (nat_lit 32) (nat_lit 643062117)) (BitVec.ofNat (nat_lit 32) (nat_lit 3025001534)) := (congr (congrArg Merkle.cmrComp cmr_n10) cmr_n148).trans (by decide +kernel)

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2942011774)) (BitVec.ofNat (nat_lit 32) (nat_lit 4290251270))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4195956259)) (BitVec.ofNat (nat_lit 32) (nat_lit 1203208317))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3236394218)) (BitVec.ofNat (nat_lit 32) (nat_lit 4096204133))
  (BitVec.ofNat (nat_lit 32) (nat_lit 643062117)) (BitVec.ofNat (nat_lit 32) (nat_lit 3025001534))
def skel : Simplicity2Lean.Skel Simplicity.ElementsJet := n149
theorem skel_cmr : skel.cmr Simplicity.ElementsJet.jetRoot = cmr := cmr_n149

end Examples.P2MS
