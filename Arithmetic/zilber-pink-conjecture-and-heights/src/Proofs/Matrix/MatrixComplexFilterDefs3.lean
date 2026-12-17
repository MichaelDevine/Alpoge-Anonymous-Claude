import Proofs.Scheme.SchemeDerivationMvpoly
import Proofs.MvPolynomial.MvpolyMatrixComplexDefs
import Proofs.MvPolynomial.MvpolyPolyMatrix21

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure AuxStruct184 : Prop where
  f : aux_sym_9078.AuxNs6594
  base : aux_sym_9078.auxDef_369
  red : aux_sym_9078.auxDef_12687
  aux_sym_4574 : aux_sym_9078.auxDef_7294
  aux_sym_6428 : aux_sym_9078.auxDef_5313
  aux_sym_5002 : aux_sym_9078.auxDef_798
  aux_sym_1992 : aux_sym_9078.ringHomComplexDef_24
  aux_sym_6280 : aux_sym_9078.auxDef_2370
  conj : aux_sym_9078.finrankDef_51
  aux_sym_7758 : aux_sym_9078.aux_sym_6951
  c0 : aux_sym_9078.aux_sym_5475.AuxNs195
  aux_sym_3677 : aux_sym_9078.aux_sym_5475.complexAnalyticDerivDef_5
  aux_sym_4283 : aux_sym_9078.AuxNs20.mvpolyComplexAnalyticDef_3
  aux_sym_7565 : aux_sym_9078.AuxNs20.auxDef_11963
  aux_sym_5950 : aux_sym_9078.AuxNs20.complexNormDef_34
structure aux_sym_3875 : Prop where
  aux_sym_1008 : aux_sym_2832.auxDef_11792
  fld_164 : aux_sym_2832.auxDef_12460
  fld_558 : aux_sym_2832.auxDef_13014
  aux_sym_8447 : aux_sym_2832.auxDef_11251
  fld_1691 : aux_sym_2832.finrankComplexIInfDef
  fld_664 : aux_sym_2832.auxDef_8349
  fld_2166 : aux_sym_2832.finrankComplexDef_5
  fld_1393 : aux_sym_2832.auxDef_12317
  fld_256 : aux_sym_2832.auxDef_2417
  fld_2917 : aux_sym_2832.complexEventuallyNhdsDef_8
  fld_172 : aux_sym_2832.auxDef_5463
  fld_2226 : aux_sym_2832.auxDef_1957
  aux_sym_5778 : aux_sym_2832.submoduleSumDef_6
  aux_sym_3059 : aux_sym_2832.aux_sym_4898
  aux_sym_3307 : aux_sym_2832.aux_sym_6570
  aux_sym_4786 : aux_sym_2832.aux_sym_8380
  aux_sym_9614 : aux_sym_2832.SL
  fld_1646 : aux_sym_2832.auxDef_12682
  fld_315 : aux_sym_2832.auxDef_10196
  fld_820 : aux_sym_2832.complexDef_491
  fld_1740 : aux_sym_2832.traceSubmoduleComplexDef
  aux_sym_6489 : aux_sym_2832.auxDef_4493
structure aux_sym_6675 : Prop where
  fld_2914 : aux_sym_2832.auxDef_8819
  fld_1566 : aux_sym_2832.subfieldComplexIUnionDef
  hRK : aux_sym_2832.aux_sym_8642
  aux_sym_4465 : aux_sym_2832.AuxNs5132
  fld_2307 : aux_sym_2832.auxDef_1437
  fld_2642 : aux_sym_2832.mvpolyFinrankSubmoduleDef
  fld_952 : aux_sym_2832.schemeRingHomSubfieldDef
  fld_2122 : aux_sym_2832.auxDef_13267
structure aux_sym_10213 : Prop where
  aux_sym_5275 : aux_sym_2832.auxDef_11671
  hB1 : aux_sym_2832.aux_sym_10729
  fld_1492 : aux_sym_2832.auxDef_9967
  fld_134 : aux_sym_2832.auxDef_1748
  fld_2458 : aux_sym_2832.complexDef_571
  aux_sym_9596 : aux_sym_2832.aux_sym_7922
  fld_2175 : aux_sym_2832.auxDef_5661
  fld_2534 : aux_sym_2832.matrixRingHomComplexDef_8
  fld_742 : aux_sym_2832.auxDef_7251
  fld_2635 : aux_sym_2832.auxDef_2911
  aux_sym_1388 : aux_sym_2832.aux_sym_5553
  aux_sym_812 : aux_sym_2832.aux_sym_2685
  aux_sym_7630 : aux_sym_2832.auxDef_11148
  aux_sym_7773 : aux_sym_2832.aux_sym_5538
  aux_sym_4840 : aux_sym_2832.auxDef_229
  fld_2600 : aux_sym_2832.auxDef_8166
  fld_1274 : aux_sym_2832.auxDef_4329
  aux_sym_10487 : aux_sym_2832.auxDef_9635
  fld_2453 : aux_sym_2832.schemeFinrankDef
  fld_295 : aux_sym_2832.auxDef_3002
  fld_1422 : aux_sym_2832.mvpolyComplexDistDef_5
structure aux_sym_4146 : Prop where
  aux_sym_10447 : aux_sym_2832.complexDef_390
  aux_sym_3832 : aux_sym_2832.complexDistDef_20
  aux_sym_5454 : aux_sym_2832.complexSumDef_7
  aux_sym_1078 : aux_sym_2832.auxDef_2462
structure AuxNs5377 : Prop where
  fld_2880 : aux_sym_2832.subfieldComplexEventuallyDef
  fld_2658 : aux_sym_2832.matrixComplexDerivDef_24
  aux_sym_1113 : aux_sym_2832.auxDef_2668
  fld_1908 : aux_sym_2832.complexDistDef_21
  aux_sym_10182 : aux_sym_2832.aux_sym_8091
  fld_1674 : aux_sym_2832.complexDistDef_19
  aux_sym_3868 : aux_sym_2832.finsetCardDef_18
  fld_236 : aux_sym_2832.auxDef_13518
  aux_sym_2454 : aux_sym_2832.auxDef_3543
  fld_1113 : aux_sym_2832.auxDef_4593
  fld_2440 : aux_sym_2832.auxDef_2580
  fld_1865 : aux_sym_2832.auxDef_7059
  fld_1366 : aux_sym_2832.auxDef_10100
structure AuxNs5464 : Prop where
  fld_2253 : AuxStruct184 → aux_sym_2832.auxDef_11792
  fld_1183 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460
  fld_2435 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014
  fld_1764 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251
  aux_sym_10889 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef
  fld_281 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349
  fld_1414 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5
  fld_1996 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317
  fld_2511 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417
  fld_604 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8
  fld_1675 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463
  fld_304 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957
  fld_2630 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6
  fld_23 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898
  fld_365 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570
  fld_2270 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570 → aux_sym_2832.aux_sym_8380
  fld_2349 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570 → aux_sym_2832.aux_sym_8380 → aux_sym_2832.SL
  aux_sym_10352 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570 → aux_sym_2832.aux_sym_8380 → aux_sym_2832.SL → aux_sym_2832.auxDef_12682
  fld_226 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570 → aux_sym_2832.aux_sym_8380 → aux_sym_2832.SL → aux_sym_2832.auxDef_12682 → aux_sym_2832.auxDef_10196
  fld_758 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570 → aux_sym_2832.aux_sym_8380 → aux_sym_2832.SL → aux_sym_2832.auxDef_12682 → aux_sym_2832.auxDef_10196 → aux_sym_2832.complexDef_491
  fld_1786 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570 → aux_sym_2832.aux_sym_8380 → aux_sym_2832.SL → aux_sym_2832.auxDef_12682 → aux_sym_2832.auxDef_10196 → aux_sym_2832.complexDef_491 → aux_sym_2832.traceSubmoduleComplexDef
  fld_652 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef → aux_sym_2832.auxDef_8349 → aux_sym_2832.finrankComplexDef_5 → aux_sym_2832.auxDef_12317 → aux_sym_2832.auxDef_2417 → aux_sym_2832.complexEventuallyNhdsDef_8 → aux_sym_2832.auxDef_5463 → aux_sym_2832.auxDef_1957 → aux_sym_2832.submoduleSumDef_6 → aux_sym_2832.aux_sym_4898 → aux_sym_2832.aux_sym_6570 → aux_sym_2832.aux_sym_8380 → aux_sym_2832.SL → aux_sym_2832.auxDef_12682 → aux_sym_2832.auxDef_10196 → aux_sym_2832.complexDef_491 → aux_sym_2832.traceSubmoduleComplexDef → aux_sym_2832.auxDef_4493
  fld_1434 : AuxStruct184 → aux_sym_2832.auxDef_8819
  fld_527 : AuxStruct184 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef
  fld_2252 : AuxStruct184 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef → aux_sym_2832.aux_sym_8642
  fld_2921 : AuxStruct184 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef → aux_sym_2832.aux_sym_8642 → aux_sym_2832.AuxNs5132
  fld_2687 : AuxStruct184 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef → aux_sym_2832.aux_sym_8642 → aux_sym_2832.AuxNs5132 → aux_sym_2832.auxDef_1437
  fld_1038 : AuxStruct184 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef → aux_sym_2832.aux_sym_8642 → aux_sym_2832.AuxNs5132 → aux_sym_2832.auxDef_1437 → aux_sym_2832.mvpolyFinrankSubmoduleDef
  fld_1127 : AuxStruct184 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef → aux_sym_2832.aux_sym_8642 → aux_sym_2832.AuxNs5132 → aux_sym_2832.auxDef_1437 → aux_sym_2832.mvpolyFinrankSubmoduleDef → aux_sym_2832.schemeRingHomSubfieldDef
  fld_2284 : AuxStruct184 → aux_sym_2832.auxDef_8819 → aux_sym_2832.subfieldComplexIUnionDef → aux_sym_2832.aux_sym_8642 → aux_sym_2832.AuxNs5132 → aux_sym_2832.auxDef_1437 → aux_sym_2832.mvpolyFinrankSubmoduleDef → aux_sym_2832.schemeRingHomSubfieldDef → aux_sym_2832.auxDef_13267
  fld_2212 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671
  fld_794 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729
  fld_1043 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967
  fld_943 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748
  aux_sym_11023 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571
  fld_1486 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922
  aux_sym_10415 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661
  aux_sym_7355 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8
  aux_sym_1761 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251
  aux_sym_9556 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911
  aux_sym_4754 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553
  fld_6 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685
  fld_378 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148
  fld_389 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538
  fld_1834 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538 → aux_sym_2832.auxDef_229
  fld_2089 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538 → aux_sym_2832.auxDef_229 → aux_sym_2832.auxDef_8166
  fld_2225 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538 → aux_sym_2832.auxDef_229 → aux_sym_2832.auxDef_8166 → aux_sym_2832.auxDef_4329
  fld_1503 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538 → aux_sym_2832.auxDef_229 → aux_sym_2832.auxDef_8166 → aux_sym_2832.auxDef_4329 → aux_sym_2832.auxDef_9635
  fld_209 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538 → aux_sym_2832.auxDef_229 → aux_sym_2832.auxDef_8166 → aux_sym_2832.auxDef_4329 → aux_sym_2832.auxDef_9635 → aux_sym_2832.schemeFinrankDef
  fld_629 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538 → aux_sym_2832.auxDef_229 → aux_sym_2832.auxDef_8166 → aux_sym_2832.auxDef_4329 → aux_sym_2832.auxDef_9635 → aux_sym_2832.schemeFinrankDef → aux_sym_2832.auxDef_3002
  fld_1349 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_2832.auxDef_11671 → aux_sym_2832.aux_sym_10729 → aux_sym_2832.auxDef_9967 → aux_sym_2832.auxDef_1748 → aux_sym_2832.complexDef_571 → aux_sym_2832.aux_sym_7922 → aux_sym_2832.auxDef_5661 → aux_sym_2832.matrixRingHomComplexDef_8 → aux_sym_2832.auxDef_7251 → aux_sym_2832.auxDef_2911 → aux_sym_2832.aux_sym_5553 → aux_sym_2832.aux_sym_2685 → aux_sym_2832.auxDef_11148 → aux_sym_2832.aux_sym_5538 → aux_sym_2832.auxDef_229 → aux_sym_2832.auxDef_8166 → aux_sym_2832.auxDef_4329 → aux_sym_2832.auxDef_9635 → aux_sym_2832.schemeFinrankDef → aux_sym_2832.auxDef_3002 → aux_sym_2832.mvpolyComplexDistDef_5
  aux_sym_7002 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390
  aux_sym_9485 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390 → aux_sym_2832.complexDistDef_20
  aux_sym_2773 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390 → aux_sym_2832.complexDistDef_20 → aux_sym_2832.complexSumDef_7
  aux_sym_1640 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_2832.complexDef_390 → aux_sym_2832.complexDistDef_20 → aux_sym_2832.complexSumDef_7 → aux_sym_2832.auxDef_2462
  fld_2618 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef
  aux_sym_7364 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24
  aux_sym_2473 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668
  fld_1656 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21
  fld_1725 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091
  fld_2013 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19
  fld_2899 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19 → aux_sym_2832.finsetCardDef_18
  fld_2926 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19 → aux_sym_2832.finsetCardDef_18 → aux_sym_2832.auxDef_13518
  fld_2313 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19 → aux_sym_2832.finsetCardDef_18 → aux_sym_2832.auxDef_13518 → aux_sym_2832.auxDef_3543
  fld_1659 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19 → aux_sym_2832.finsetCardDef_18 → aux_sym_2832.auxDef_13518 → aux_sym_2832.auxDef_3543 → aux_sym_2832.auxDef_4593
  fld_1762 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19 → aux_sym_2832.finsetCardDef_18 → aux_sym_2832.auxDef_13518 → aux_sym_2832.auxDef_3543 → aux_sym_2832.auxDef_4593 → aux_sym_2832.auxDef_2580
  fld_1710 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19 → aux_sym_2832.finsetCardDef_18 → aux_sym_2832.auxDef_13518 → aux_sym_2832.auxDef_3543 → aux_sym_2832.auxDef_4593 → aux_sym_2832.auxDef_2580 → aux_sym_2832.auxDef_7059
  fld_1613 : AuxStruct184 → aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → aux_sym_2832.subfieldComplexEventuallyDef → aux_sym_2832.matrixComplexDerivDef_24 → aux_sym_2832.auxDef_2668 → aux_sym_2832.complexDistDef_21 → aux_sym_2832.aux_sym_8091 → aux_sym_2832.complexDistDef_19 → aux_sym_2832.finsetCardDef_18 → aux_sym_2832.auxDef_13518 → aux_sym_2832.auxDef_3543 → aux_sym_2832.auxDef_4593 → aux_sym_2832.auxDef_2580 → aux_sym_2832.auxDef_7059 → aux_sym_2832.auxDef_10100
theorem AuxNs5464.aux_decl_311 (o : AuxNs5464) (G : AuxStruct184) : aux_sym_3875 :=
  have h0 := o.fld_2253 G 
  have h1 := o.fld_1183 G h0
  have h2 := o.fld_2435 G h0 h1
  have h3 := o.fld_1764 G h0 h1 h2
  have h4 := o.aux_sym_10889 G h0 h1 h2 h3
  have h5 := o.fld_281 G h0 h1 h2 h3 h4
  have aux_sym_10106 := o.fld_1414 G h0 h1 h2 h3 h4 h5
  have h7 := o.fld_1996 G h0 h1 h2 h3 h4 h5 aux_sym_10106
  have h_step_21241 := o.fld_2511 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7
  have h_step_256 := o.fld_604 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241
  have h_step_42554 := o.fld_1675 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
  have h_step_11541 := o.fld_304 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554
  have h12 := o.fld_2630 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541
  have h13 := o.fld_23 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12
  have h_step_24143 := o.fld_365 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13
  have h_step_8262 := o.fld_2270 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143
  have h_step_17156 := o.fld_2349 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262
  have h_step_16774 := o.aux_sym_10352 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156
  have h_step_36220 := o.fld_226 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774
  have h_step_9170 := o.fld_758 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220
  have h_step_41701 := o.fld_1786 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170
  have h21 := o.fld_652 G h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170 h_step_41701
  ⟨h0, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262, h_step_17156, h_step_16774, h_step_36220, h_step_9170, h_step_41701, h21⟩
theorem AuxNs5464.aux_sym_3939 (o : AuxNs5464) (G : AuxStruct184) : aux_sym_6675 :=
  have h0 := o.fld_1434 G 
  have h1 := o.fld_527 G h0
  have h2 := o.fld_2252 G h0 h1
  have h3 := o.fld_2921 G h0 h1 h2
  have h4 := o.fld_2687 G h0 h1 h2 h3
  have h5 := o.fld_1038 G h0 h1 h2 h3 h4
  have aux_sym_10106 := o.fld_1127 G h0 h1 h2 h3 h4 h5
  have h7 := o.fld_2284 G h0 h1 h2 h3 h4 h5 aux_sym_10106
  ⟨h0, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩
theorem AuxNs5464.aux_sym_304 (o : AuxNs5464) (G : AuxStruct184) : aux_sym_10213 :=
  have h0 := o.fld_2212 G (o.aux_decl_311 G) (o.aux_sym_3939 G)
  have h1 := o.fld_794 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0
  have h2 := o.fld_1043 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1
  have h3 := o.fld_943 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2
  have h4 := o.aux_sym_11023 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3
  have h5 := o.fld_1486 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4
  have aux_sym_10106 := o.aux_sym_10415 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5
  have h7 := o.aux_sym_7355 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106
  have h_step_21241 := o.aux_sym_1761 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7
  have h_step_256 := o.aux_sym_9556 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241
  have h_step_42554 := o.aux_sym_4754 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
  have h_step_11541 := o.fld_6 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554
  have h12 := o.fld_378 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541
  have h13 := o.fld_389 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12
  have h_step_24143 := o.fld_1834 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13
  have h_step_8262 := o.fld_2089 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143
  have h_step_17156 := o.fld_2225 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262
  have h_step_16774 := o.fld_1503 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156
  have h_step_36220 := o.fld_209 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774
  have h_step_9170 := o.fld_629 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220
  have h_step_41701 := o.fld_1349 G (o.aux_decl_311 G) (o.aux_sym_3939 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541 h12 h13 h_step_24143 h_step_8262 h_step_17156 h_step_16774 h_step_36220 h_step_9170
  ⟨h0, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262, h_step_17156, h_step_16774, h_step_36220, h_step_9170, h_step_41701⟩
theorem AuxNs5464.aux_decl_347 (o : AuxNs5464) (G : AuxStruct184) : aux_sym_4146 :=
  have h0 := o.aux_sym_7002 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G)
  have h1 := o.aux_sym_9485 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) h0
  have h2 := o.aux_sym_2773 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) h0 h1
  have h3 := o.aux_sym_1640 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) h0 h1 h2
  ⟨h0, h1, h2, h3⟩
theorem AuxNs5464.aux_sym_7538 (o : AuxNs5464) (G : AuxStruct184) : AuxNs5377 :=
  have h0 := o.fld_2618 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G)
  have h1 := o.aux_sym_7364 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0
  have h2 := o.aux_sym_2473 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1
  have h3 := o.fld_1656 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2
  have h4 := o.fld_1725 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3
  have h5 := o.fld_2013 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4
  have aux_sym_10106 := o.fld_2899 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4 h5
  have h7 := o.fld_2926 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4 h5 aux_sym_10106
  have h_step_21241 := o.fld_2313 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7
  have h_step_256 := o.fld_1659 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241
  have h_step_42554 := o.fld_1762 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256
  have h_step_11541 := o.fld_1710 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554
  have h12 := o.fld_1613 G (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) h0 h1 h2 h3 h4 h5 aux_sym_10106 h7 h_step_21241 h_step_256 h_step_42554 h_step_11541
  ⟨h0, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12⟩
theorem aux_sym_288 (o : AuxNs5464) (G : AuxStruct184) (a : aux_sym_3875 → aux_sym_6675 → aux_sym_10213 → aux_sym_4146 → AuxNs5377 → finrankComplexDef_4 AuxNs366) : subgroupDef_41 ∧ subgroupDef_17 :=
  have w := o.aux_sym_7538 G
  have s := (o.aux_decl_311 G).aux_sym_6489
  have z := w.fld_2440 _ s (w.aux_sym_2454 _ s (a (o.aux_decl_311 G) (o.aux_sym_3939 G) (o.aux_sym_304 G) (o.aux_decl_347 G) w))
  ⟨w.fld_1865 z, w.fld_1366 (aux_lem_17182 z)⟩
theorem aux_lem_22856 (o : AuxNs5464) (G : AuxStruct184) (s : AuxNs99 submoduleDef_29) (a : finrankComplexDef_4 submoduleDef_29) : subgroupDef_17 :=
  (o.aux_sym_7538 G).fld_1366 ((o.aux_sym_7538 G).fld_2440 _ s ((o.aux_sym_7538 G).aux_sym_2454 _ s a))
end aux_sym_2832
