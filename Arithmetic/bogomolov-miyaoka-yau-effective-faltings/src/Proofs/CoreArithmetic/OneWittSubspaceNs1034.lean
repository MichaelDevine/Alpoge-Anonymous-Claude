import Proofs.WittSubspace.OneWittSubspaceNs76
import Proofs.CoreArithmetic.FlatCoreArithmeticStruct50

namespace Arithmetic2.Flat.One
open Arithmetic2.AllDegreesForm Arithmetic2.WittSubspaceNs82 Arithmetic2.WittSubspaceNs82.CoreArithmeticNs156

structure WittSubspaceNs1034 : Prop where
  line : WittSubspaceNs158
  extend : WittSubspaceNs1072
  first : IsWittSubspaceEqPred388
  second : ArtinGaloisIdentityNs
  values : WittSubspaceNs1098
  formula : WittSubspaceNs664
  core_arithmetic_prop_lem_2326 : WittSubspaceNs228
  base : IsCoreArithmeticEqPred2348
  finite : WittSubspaceNs1198
  infinite : IsWittSubspaceEqPred1126
  sums : WittSubspaceNs128
  cover : WittSubspaceNs382
  slope : CoreArithmeticNs2094

theorem core_arithmetic_eq_lem_22690 (h : CoreArithmeticStruct50) (s : WittSubspaceNs1034) (finrank_lt_lem_48 : CoreArithmeticNs6.IsWittSubspaceEqPred338) (hc : InfPlaceIdealNormIdealStruct10)
    (hb : InfPlaceIdealNormIdealStruct18) (hr : InfPlaceStruct2) (cert : IsPrimeEqPred40 3 (wittSubspaceDef_768 3) (wittSubspaceDef_748 3) (mvpolyPolyDef_960 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → FinrankLogCardStruct2 (E n) n a (B n a)) :
    SlopeOneWith wittSubspaceDef_136 (fun t => wittSubspaceDef_1022 (B (order (t + 1)) (7 * count_2 (t + 1))) (degree_2 (t + 1)) + wittSubspaceDef_136 t)
      fun t => E (order (t + 1)) :=
  have element := h.element (h.sumDef_50 h.val_fld_412 h.conductor) hb
  have form := s.formula (h.val_fld_2136 element (h.arch hc) (h.place hb hr)) h.IsPolynomialRingsExistsPred102
    (s.values h.ring (h.values h.ring (h.derivAbsDef_16 hc)) (h.derivAbsDef_16 hc) (s.line hb hr)) (s.first s.extend)
    s.second
  s.slope (s.cover element (s.base hb) (s.finite (finrank_lt_lem_48 hc)) (s.infinite hb) s.sums s.core_arithmetic_prop_lem_2326 cert) _
    (fun t => wittSubspaceDef_1022 (B (order (t + 1)) (7 * count_2 (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ count_2 (t + 1) := le_max_of_le_left (by
        have : 0 < IsConvexMeasureLePred64 (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end Arithmetic2.Flat.One
