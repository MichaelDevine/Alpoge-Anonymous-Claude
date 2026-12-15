import Proofs.WittSubspace.WittSubspaceNs2FinPlaceDet

namespace Arithmetic2.Parshin.WittSubspaceNs2

theorem core_arithmetic_prop_lem_3694 (h1 : IsWittSubspaceEqPred356) (h2 : IsWittSubspaceEqPred1202) (h3 : IsWittSubspaceEqPred1020) (h4 : IsWittSubspaceEqPred964) (h5 : IsWittSubspaceEqPred1186) (core_arithmetic_eq_lem_23628 : IsArtinGaloisEqPred580)
    (c : CoreArithmeticNs3662.LinearRecurrenceNs64) (p : WittSubspaceNs188) (m : WittSubspaceStruct314) (k : MatrixLinearStruct278) : Core :=
  core_arithmetic_eq_lem_23628 p m k (h1 p) (h3 p k (h2 c k.eq)) (h4 p m k.artin_galois_eq_lem_5304) (h5 p)

end Arithmetic2.Parshin.WittSubspaceNs2
