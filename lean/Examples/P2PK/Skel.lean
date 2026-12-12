import Simplicity2Lean.Elements
open Simplicity
namespace Examples.P2PK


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

def n3 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.sigAllHash)
theorem cmr_n3 : n3.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 1791311167)) (BitVec.ofNat (nat_lit 32) (nat_lit 2478361331))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3934598318)) (BitVec.ofNat (nat_lit 32) (nat_lit 1630190898))
  (BitVec.ofNat (nat_lit 32) (nat_lit 844966671)) (BitVec.ofNat (nat_lit 32) (nat_lit 3960987190))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2937024938)) (BitVec.ofNat (nat_lit 32) (nat_lit 2542763230)) := by decide +kernel

def n4 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n0 n3
theorem cmr_n4 : n4.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2060840238)) (BitVec.ofNat (nat_lit 32) (nat_lit 2730872726))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2907053305)) (BitVec.ofNat (nat_lit 32) (nat_lit 1002590383))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1297431138)) (BitVec.ofNat (nat_lit 32) (nat_lit 3262480365))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3861304867)) (BitVec.ofNat (nat_lit 32) (nat_lit 231254375)) := (congr (congrArg Merkle.cmrComp cmr_n0) cmr_n3).trans (by decide +kernel)

def n5 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n2 n4
theorem cmr_n5 : n5.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2071427845)) (BitVec.ofNat (nat_lit 32) (nat_lit 2524809722))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2212502004)) (BitVec.ofNat (nat_lit 32) (nat_lit 592403647))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2584647772)) (BitVec.ofNat (nat_lit 32) (nat_lit 522597134))
  (BitVec.ofNat (nat_lit 32) (nat_lit 609340909)) (BitVec.ofNat (nat_lit 32) (nat_lit 117291554)) := (congr (congrArg Merkle.cmrPair cmr_n2) cmr_n4).trans (by decide +kernel)

def n6 : Simplicity2Lean.Skel Simplicity.ElementsJet := .witness
theorem cmr_n6 : n6.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 2700905963)) (BitVec.ofNat (nat_lit 32) (nat_lit 3598280983))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3362486189)) (BitVec.ofNat (nat_lit 32) (nat_lit 3984778950))
  (BitVec.ofNat (nat_lit 32) (nat_lit 373917850)) (BitVec.ofNat (nat_lit 32) (nat_lit 3908234597))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3044753834)) (BitVec.ofNat (nat_lit 32) (nat_lit 2643518325)) := by decide +kernel

def n7 : Simplicity2Lean.Skel Simplicity.ElementsJet := .pair n5 n6
theorem cmr_n7 : n7.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 694216575)) (BitVec.ofNat (nat_lit 32) (nat_lit 2559323913))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3628519006)) (BitVec.ofNat (nat_lit 32) (nat_lit 1806740780))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1177861031)) (BitVec.ofNat (nat_lit 32) (nat_lit 898854248))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3739252001)) (BitVec.ofNat (nat_lit 32) (nat_lit 4261686234)) := (congr (congrArg Merkle.cmrPair cmr_n5) cmr_n6).trans (by decide +kernel)

def n8 : Simplicity2Lean.Skel Simplicity.ElementsJet := .jet (.core (.curve .bip0340Verify))
theorem cmr_n8 : n8.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 3385088650)) (BitVec.ofNat (nat_lit 32) (nat_lit 3968227604))
  (BitVec.ofNat (nat_lit 32) (nat_lit 1006512886)) (BitVec.ofNat (nat_lit 32) (nat_lit 3939798350))
  (BitVec.ofNat (nat_lit 32) (nat_lit 88229178)) (BitVec.ofNat (nat_lit 32) (nat_lit 3404221339))
  (BitVec.ofNat (nat_lit 32) (nat_lit 3147261291)) (BitVec.ofNat (nat_lit 32) (nat_lit 1728831453)) := by decide +kernel

def n9 : Simplicity2Lean.Skel Simplicity.ElementsJet := .comp n7 n8
theorem cmr_n9 : n9.cmr Simplicity.ElementsJet.jetRoot = Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 448545341)) (BitVec.ofNat (nat_lit 32) (nat_lit 1953423615))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4122708690)) (BitVec.ofNat (nat_lit 32) (nat_lit 1505674168))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2637274888)) (BitVec.ofNat (nat_lit 32) (nat_lit 2753943224))
  (BitVec.ofNat (nat_lit 32) (nat_lit 154049564)) (BitVec.ofNat (nat_lit 32) (nat_lit 1590154341)) := (congr (congrArg Merkle.cmrComp cmr_n7) cmr_n8).trans (by decide +kernel)

def cmr : Simplicity.Hash256 := Simplicity.Hash256.mk
  (BitVec.ofNat (nat_lit 32) (nat_lit 448545341)) (BitVec.ofNat (nat_lit 32) (nat_lit 1953423615))
  (BitVec.ofNat (nat_lit 32) (nat_lit 4122708690)) (BitVec.ofNat (nat_lit 32) (nat_lit 1505674168))
  (BitVec.ofNat (nat_lit 32) (nat_lit 2637274888)) (BitVec.ofNat (nat_lit 32) (nat_lit 2753943224))
  (BitVec.ofNat (nat_lit 32) (nat_lit 154049564)) (BitVec.ofNat (nat_lit 32) (nat_lit 1590154341))
def skel : Simplicity2Lean.Skel Simplicity.ElementsJet := n9
theorem skel_cmr : skel.cmr Simplicity.ElementsJet.jetRoot = cmr := cmr_n9

end Examples.P2PK
