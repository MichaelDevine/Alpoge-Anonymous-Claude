import Proofs.CoreArithmetic.WittSubspaceNs66NatDegEq
import Proofs.AbelianHeights.WittSubspaceNs66IdealEqPrime
import Proofs.AbelianHeights.WittSubspaceNs66FinPlaceNe
import Proofs.CoreArithmetic.Closed2CoreArithmeticEq
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CombinatoricsGraph.EffectiveFormAbsLe322
import Proofs.CoreArithmetic.CorollariesCoreArithmetic520
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610CombinatoricsGraphEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610AbsLe2018
import Proofs.CombinatoricsGraph.CurvesInfPlaceFin
import Proofs.WittSubspace.FieldWittSubspaceEqPart2
import Proofs.AbelianHeights.FieldLogHeightDiscr
import Proofs.CoreArithmetic.LevelSevenCoreArithmeticDvd
import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.ArtinGalois.ExplicitInequalitiesAbsEqZero
import Proofs.WittSubspace.FieldIff
import Proofs.PolynomialRings.FieldMvpolyPoly508
import Proofs.PolynomialRings.FieldMvpolyPolyMvpoly
import Proofs.PolynomialRings.FieldPolynomialRingsEq
import Proofs.PolynomialRings.FieldMvpolyPolyExists
import Proofs.MatrixLinear.FieldPolyEq
import Proofs.PolynomialRings.FieldPolynomialRingsDvd
import Proofs.ArtinGalois.FieldArtinGalois852
import Proofs.ArtinGalois.FieldMvpolyPolySupp
import Proofs.ArtinGalois.FieldWittSubspaceEq
import Proofs.WittSubspace.FieldWittSubspaceLe
import Proofs.PolynomialRings.FieldPolynomialRingsLe
import Proofs.AbelianHeights.FieldPolynomialRingsEq

namespace Arithmetic2.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm Corollaries Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field VojtaEffective.Closed2 NumberField IsDedekindDomain Height Module

theorem sum_eq_zero_lem_156 {R : Type} [Field R] {u : Fin 4 → R} (h : ArtinGaloisNs780.IsPolynomialRingsEqPred1046 u) : ∑ i, u i = 0 := by
  obtain ⟨σ, α, A, B, C, E, a, h0, h1, h2, h3, e, e'⟩ := h
  have p : ∀ x y : R, x ^ 8 + y ^ 8 =
      (x ^ 2 + y ^ 2) ^ 4 - 4 * (x * y) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 + 2 * (x * y) ^ 4 := fun x y => by ring
  have p1 := p A B
  have p2 := p C E
  rw [e] at p1
  rw [e'] at p2
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four]
  linear_combination p1 - p2 - h0 - h1 + h2 + h3 + ((C * E) ^ 4 - (A * B) ^ 4) * a

def coreArithmeticDef_1506 : ℕ → ℕ := jump^[2] fun b => (b + 2) ^ (b + 2)

theorem abelian_heights_le_lem_326 (b : ℕ) : coreArithmeticDef_1506 b ≤ ack 12 b :=
  (abs_le_lem_224 ExplicitInequalities.core_arithmetic_le_lem_5500 2 b).trans ((ExplicitInequalities.abs_le_lem_244 6 5 b).trans (ExplicitInequalities.abs_le_lem_814 7 b 5))

theorem abelian_heights_eq_lem_2796 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) :
    ExplicitInequalities.CombinatoricsGraphNs908 (jump^[2] G) ∧ IsArtinGaloisIffPred50 fun m => jump^[2] G m * (2 * m + 3) :=
  have ideal_zmod_eventually_lem : CoreArithmeticNs78 1 G (jump^[1] G) := ⟨h, fun _ => le_rfl⟩
  have mvpolyPolyDef_950 : CoreArithmeticNs78 1 (jump^[1] G) (jump^[2] G) := ⟨h.abs_le_lem_2052 1, fun _ => le_rfl⟩
  ⟨CombinatoricsGraphNs610.combinatorics_graph_prop_lem_1260 _ _ mvpolyPolyDef_950 (Curves.combinatorics_graph_eq_lem_3114 _ _ ideal_zmod_eventually_lem.lift) (CombinatoricsGraphNs610.combinatorics_graph_eq_lem_238 _ _ ideal_zmod_eventually_lem.lift),
    witt_subspace_eq_of_mono_lem (h.abs_le_lem_2052 2).1 (Curves.combinatorics_graph_eq_lem_3114 _ _ mvpolyPolyDef_950.lift)⟩

theorem core_arithmetic_iff_lem_764 : WittSubspaceNs38 coreArithmeticDef_2796 (wittSubspaceDef_390 coreArithmeticDef_2796) coreArithmeticDef_1506 (fun m => coreArithmeticDef_1506 m * (2 * m + 3))
    (coreArithmeticDef_2808 linearRecurrenceDef_98 linearRecurrenceDef_146 E.PolynomialRingsNs498) :=
  have j := abelian_heights_eq_lem_2796 (G := fun b => (b + 2) ^ (b + 2)) ⟨fun a b h =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun _ => le_rfl⟩
  discr_log_abs_le_lem_46 _ _ _ _ _ (witt_subspace_eq_lem_3442 computable_eq_lem_1066.2.2.1) (witt_subspace_eq_lem_2828 (core_arithmetic_prop_lem_520 core_arithmetic_eq_lem_18324)) j.1 j.2 discr_finrank_log_exists_lem
    WittSubspaceNs932 CombinatoricsGraphNs856 ArtinGaloisNs1144 SchemesCurvesNs842 (PolynomialRingsNs1232 defect artin_galois_eq_lem_2352 core_arithmetic_eq_lem_4746) matrix_linear_eq_lem_1708
    PolynomialRingsNs704 MatrixLinearNs1170 ArtinGaloisNs676 ArtinGaloisNs2504 witt_subspace_ne_zero_lem_122 PolynomialRingsNs1124

theorem abelian_heights_eq_lem_434 : coreArithmeticDef_2796 3 = ack 12 8 := congrArg (ack 12) (rfl : 3 + 5 = 8)

theorem coreArithmeticDef_2854 : LogHeightDiscrFinrankStruct6 :=
  abelian_heights_prop_lem_6 abelian_heights_le_lem_326 (fun d n => (E.core_arithmetic_le_lem_2826 d n).trans (abs_le_lem_2360 9 _)) abelian_heights_eq_lem_434
    (fun d => congrArg (ack 12) (by omega : 3 + d + 5 = d + 8)) core_arithmetic_iff_lem_764

theorem log_height_discr_finrank_le_lem_2 : PrimeSpectrumValAbsStruct2 := WittSubspaceNs1092 _ (witt_subspace_eq_lem_2828 (core_arithmetic_prop_lem_520 core_arithmetic_eq_lem_18324))

theorem log_height_discr_finrank_le_lem (F : Type) [Field F] [NumberField F] (s : Fin 4 → F) (h : IsPolynomialRingsPropPred2 s) :
    (ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
      logHeight s ≤ ack 13 28 * IsPrimeSpectrumValExistsPred4 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  coreArithmeticDef_2854 F s h

theorem prime_spectrum_log_height_discr_exists_lem_2 : Field.IsArtinGaloisLePred26 := AbelianHeightsNs70 _ _ _ _ _ core_arithmetic_iff_lem_764 log_height_discr_finrank_le_lem_2

theorem prime_spectrum_log_height_discr_exists_lem (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (c x : Fin 4 → F)
    (h : IsPolynomialRingsPropPred2 fun i => c i * x i ^ N) :
    (ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap F (AlgebraicClosure F) (c i * x i ^ N)) ∨ logHeight (fun i => c i * x i ^ N) ≤
      ack 13 28 * (count_2 fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) :=
  (log_height_discr_finrank_le_lem F _ h).imp_right fun a => a.trans (add_le_add (mul_le_mul_of_nonneg_left (by
    simpa only [div_one] using prime_spectrum_val_exists_lem (t := 1) hN fun i => (div_one _).trans_ne (h.2.1 i))
      (Nat.cast_nonneg _)) le_rfl)

theorem abs_eq_lem_1066 (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 7 ≤ N) (h_dvd_hyp_98 : N ≠ 8) (c : Fin 4 → F) :
    {x : Fin 4 → F | x 0 = 1 ∧ IsPolynomialRingsPropPred2 fun i => c i * x i ^ N}.Finite :=
  abs_eq_of_log_height_lem (Nat.cast_nonneg _) log_height_discr_finrank_le_lem_2 hN h_dvd_hyp_98 (log_height_discr_finrank_le_lem F)

theorem core_arithmetic_prop_lem_3828 {A : ℕ} {B : ℕ → ℕ} {s : Fin 4 → ℚ} (p : IsPolynomialRingsPropPred2 s)
    (h : (ArtinGaloisNs780.IsPolynomialRingsEqPred1046 fun i => algebraMap ℚ (AlgebraicClosure ℚ) (s i)) ∨
      logHeight s ≤ A * IsPrimeSpectrumValExistsPred4 s + B (finrank ℚ ℚ + 28) * (1 + Real.log |(discr ℚ : ℝ)|)) :
    logHeight s ≤ A * IsPrimeSpectrumValExistsPred4 s + B 29 := by
  simpa [discr_rat] using h.resolve_left (by simpa only [eq_ratCast] using ExplicitInequalities.ArtinGaloisNs772 _ s p)

theorem core_arithmetic_le_lem_46 {A B R n : ℕ} (hA : A ≤ B) (hR : R ≠ 0) (h : n ≤ 3 ^ B * R ^ A) : n ≤ (3 * R) ^ B :=
  h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) hA)).trans_eq (mul_pow 3 R B).symm)

theorem abelian_heights_le_lem_710 (s : Fin 4 → ℤ) (h : IsPolynomialRingsPropPred2 s) (hg : Finset.univ.gcd s = 1) (i : Fin 4) :
    (s i).natAbs ≤ (3 * ExplicitInequalities.tendsto_norm_exists_lem s) ^ ack 13 29 :=
  core_arithmetic_le_lem_46 (ack_mono_right 13 (Nat.le_succ 28)) (Finset.prod_ne_zero_iff.2 fun l hl =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter l hl)).ne_zero)
    (artin_galois_le_lem_2712 (fun s p => core_arithmetic_prop_lem_3828 (B := ack 13) p (log_height_discr_finrank_le_lem ℚ s p)) s h hg i)

theorem prod_le_lem_218 (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ) (hk : ∀ i, 7 ≤ k i) (h : IsPolynomialRingsPropPred2 fun i => c i * x i ^ k i)
    (hg : Finset.univ.gcd x = 1) (i : Fin 4) : (c i * x i ^ k i).natAbs ≤ (3 * (∏ j, c j).natAbs) ^ ack 13 29 :=
  core_arithmetic_le_lem_46 (Nat.succ_le_of_lt (ack_strictMono_right 13 (Nat.lt_succ_self 28)))
    (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => left_ne_zero_of_mul (h.2.1 j)))
    (prod_le_lem_8 (fun s p => core_arithmetic_prop_lem_3828 (B := ack 13) p (log_height_discr_finrank_le_lem ℚ s p)) c x k hk h hg i)

end Arithmetic2.WittSubspaceNs66
