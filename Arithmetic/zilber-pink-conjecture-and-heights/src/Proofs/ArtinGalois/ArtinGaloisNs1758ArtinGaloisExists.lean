import Proofs.ArtinGalois.EAbsExists132
import Proofs.ArtinGalois.ArtinGaloisNs1758ArtinGaloisEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184 B Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 IsDiscrFinrankLogExistsPred14 IsMatrixLinearEqPred740)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open PolynomialRingsNs606.R (val_le_lem_136 inf_place_exp_le_lem_6 submodule_le_of_witt_mvpoly_lem submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open PureShimura.LT (matrixLinearDef_828 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open scoped IntermediateField
variable {S : WittSubspaceNs1120}
theorem artin_galois_exists_of_prime_lem_30 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (coreArithmeticDef_610 : IsArtinGaloisEqPred928) (polynomial_rings_eq_lem_3886 : IsPrimeNormEqZeroPred) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (ty : IsLinearRecurrenceLePred2) {D U₀}
    (gen : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2610 D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ submoduleAbsDef_18) (r2 : 2 < r₀) (matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y)
    (abs_exists_lem_148 : ∃ c, ∃ c' ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.IsAbsEqZeroPred6 S D r₀ c c') : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_486 S D U₀ c r₀ := by
  obtain ⟨c, c', _, -, abs_exists_lem_148⟩ := abs_exists_lem_148
  obtain ⟨b, _, mvpolyPolySuppDef_90⟩ := gen
  obtain ⟨w⟩ := (polynomialRingsDef_452 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.IsSumPrimeExistsPred2.1).1
  obtain ⟨g1, ⟨N, n1, polynomial_rings_not_lem_24⟩, -⟩ := mvpolyPolySuppDef_90 y U t B g m
  have n0 := polynomial_rings_not_lem_24.1
  obtain ⟨r, k₁, _, abelianHeightsDef_526, primeDef_224, matrix_linear_le_lem_842, IsHasSumEqPred, h⟩ := abs_exists_lem_148 y k η _ t ((B + 1) * N) (matrix_linear_mem_of_mvpoly_poly_lem_134 y i.1 hy) i o g1 (combinatorics_graph_exists_lem_358 (by positivity) (B + 1) (by simp) fun a =>
    (polynomial_rings_not_lem_24.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [submoduleDef_248], h⟩) fun j => (g.core_arithmetic_eq_lem_13896.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have val_fld_3528 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have core_arithmetic_le_lem_5742 : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    card_ne_zero_lem_44 (le_of_eq_of_le (by push_cast; ring) (abs_le_lem_986 (core_arithmetic_le_lem_5742 p q) (submoduleAbsDef_2 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (linear_recurrence_le_lem_46 (core_arithmetic_le_lem_5742 p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (card_ne_zero_lem_44 (submoduleAbsDef_2 (a := B + 2) (by simp only [X]; linarith)) b))
        (submoduleAbsDef_2 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := core_arithmetic_le_lem_5742 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, log_le_lem_130 x0 abelianHeightsDef_526 (by omega) (primeDef_224.trans h0) (log_le_lem_174 x0 _), inferInstance,
    matrix_linear_le_lem_842.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (h_step_hyp_24102 k₁).2 q O σ p fun e => n ((IsHasSumEqPred q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn core_arithmetic_eq_lem_18448 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (matrixLinearDef_800 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ linear_recurrence_iff_lem_16.1 σ.2 a (l j)) (e ▸ hγ)
    ((prime_iff_lem_24 (by omega) hγ).1 cn) (polynomial_rings_eq_lem_3886 D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (artin_galois_iff_lem_840 w.κ).1 (matrixDef_8 coreArithmeticDef_610 artin_galois_eq_lem_5126 g m ((core_arithmetic_eq_lem_18448.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.IsSumPrimeExistsPred2.1)
        ((artin_galois_iff_lem_840 _).2 (artin_galois_eq_zero_lem_606 hA p)) ((artin_galois_iff_lem_840 _).2 (artin_galois_eq_zero_lem_606 hA q)) (artin_galois_iff_lem_570 w.κ (submoduleDef_248 t) ▸ (artin_galois_iff_lem_840 _).2 p') (artin_galois_iff_lem_570 w.κ (submoduleDef_248 t) ▸ (artin_galois_iff_lem_840 _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨artin_galois_lt_lem_104 v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (core_arithmetic_le_lem_5742 p p.cast_nonneg)) (by omega))⟩
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
open Matrix NumberField Module L CoreArithmeticNs2568.CombinatoricsGraphNs184 B Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 IsDiscrFinrankLogExistsPred14 IsMatrixLinearEqPred740)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open PolynomialRingsNs606.R (val_le_lem_136 inf_place_exp_le_lem_6 submodule_le_of_witt_mvpoly_lem submodule_le_lem_38 artin_galois_iff_lem_156 matrix_linear_mem_lem_540 submodule_le_lem_132 submodule_matrix_mem_lem_24 matrix_linear_eq_lem_10968 matrix_eq_lem_1334)
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 polynomialRingsDef_1212)
open PureShimura.LT (matrixLinearDef_828 matrix_linear_eq_lem_13454 matrix_linear_eq_lem_12662)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open scoped IntermediateField
theorem matrix_linear_exists_lem_374 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (h_step_hyp_24102 : IsDiscrFinrankEqPred) {D : PolynomialRingsNs280} (supp_coeff_eq_lem_2 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D c) {ζ : ℂ} (az : PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ) : ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, ∀ {y k η}, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
    ∃ (k₀ : AlgClosureLoc10) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).ArtinGaloisNs846 k₀ y ∧ (S.C D).PolynomialRingsNs56 k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, _, h⟩ := supp_coeff_eq_lem_2
  obtain ⟨a, -, r, abelianHeightsDef_526, u, primeDef_224⟩ := PureShimuraBounds.ArtinGaloisNs2270.log_le_of_finrank_lem_2 az h_step_hyp_24102
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  refine ⟨c + 2 * (submoduleAbsDef_18 * (submoduleAbsDef_18 * (submoduleAbsDef_18 * (submoduleAbsDef_18 + 1)) + submoduleAbsDef_18)) + 1, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    val_le_lem_136 i' le_sup_left inferInstance, inf_place_exp_le_lem_6 o' le_sup_left le_rfl, mul_pos d0 abelianHeightsDef_526, artin_galois_eq_lem_8146 (h_step_hyp_24102 k₀).2 u,
    log_le_lem_130 (core_arithmetic_le_lem_5742 k o.1) d0 abelianHeightsDef_526 (by rwa [Nat.cast_natAbs, Int.cast_abs]) (primeDef_224.trans (linear_recurrence_le_lem_88 (core_arithmetic_le_lem_5742 k o.1) _))⟩
theorem artin_galois_prop_lem_50 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (h_step_hyp_24102 : IsDiscrFinrankEqPred) (mk : IsPrimeEqPred10) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) {D U₀ D' h_step_hyp_51246} (supp_coeff_eq_lem_2 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D c)
    (mf' : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D' c) (artin_galois_eq_lem_918 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1220 S D D' c) (linear_recurrence_prop_lem_128 : ∃ N ≤ submoduleAbsDef_18, ∃ ζ, PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ ∧ ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D U₀ c N ζ)
    (h_exists_hyp_156 : ∃ N ≤ submoduleAbsDef_18, ∃ ζ, PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ ∧ ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D' h_step_hyp_51246 c N ζ) {a : ℕ} (_ : a ≤ PureShimuraBounds.A 3 submoduleAbsDef_18) {n₀ : ℕ} (_ : n₀ ≤ submoduleAbsDef_18) (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c ≤ PureShimuraBounds.A 40 submoduleAbsDef_18, ∀ y ∈ matrixLinearDef_666 U₀, ∀ y' ∈ matrixLinearDef_666 h_step_hyp_51246, ∀ k η (k₁ : AlgClosureLoc10) (r₁ : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
    (S.C D').ArtinGaloisNs846 k y' → (S.C D').PolynomialRingsNs56 k y' η → FiniteDimensional ℚ k₁ → ArtinGaloisNs1938 r₁ (IsPolynomialRingsEqPred380 k₁) →
    ∃ (k' : AlgClosureLoc10) (R : ArtinGaloisNs2828 (S.C D) k' y) (R' : ArtinGaloisNs2828 (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).ArtinGaloisNs846 k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : ArtinGaloisNs2550 p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.ArtinGaloisNs2926 N σ τ ∧
        R.MatrixLinearNs2216 σ p d ∧ R'.MatrixLinearNs2216 σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨N₁, _, ζ, z₁, c₁, _, n1, az, h₁⟩ := linear_recurrence_prop_lem_128
  obtain ⟨N₂, _, ζ', z₂, c₂, _, polynomial_rings_not_lem_24, h_eq_hyp_718, h₂⟩ := h_exists_hyp_156
  obtain ⟨b₁, _, g₁⟩ := matrix_linear_exists_lem_374 abs_lt_lem_418 h_step_hyp_24102 supp_coeff_eq_lem_2 z₁
  obtain ⟨b₂, _, g₂⟩ := matrix_linear_exists_lem_374 abs_lt_lem_418 h_step_hyp_24102 mf' z₂
  obtain ⟨c, _, h⟩ := artin_galois_eq_lem_918
  obtain ⟨w⟩ := (polynomialRingsDef_452 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional h_eq_hyp_718.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  have := (IntermediateField.finrank_sup_le _ _).trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.log_le_of_finrank_lem_2 z₁ h_step_hyp_24102).2.1 (PureShimuraBounds.ArtinGaloisNs2270.log_le_of_finrank_lem_2 z₂ h_step_hyp_24102).2.1)
  constructor
  constructor
  swap
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, complexAnalyticDef_140, mvpolyPolyDef_504⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', h_eq_hyp_5686, h_step_hyp_61070, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := val_le_lem_136 j m inferInstance
  replace j' := val_le_lem_136 j' m' inferInstance
  replace q := inf_place_exp_le_lem_6 q m le_rfl
  replace q' := inf_place_exp_le_lem_6 q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, abelianHeightsDef_526, matrix_linear_le_of_matrix_lem_2, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', submodule_mem_lem_106, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g MatrixLinearNs996 r1 val_iff_lem_160 x matrix_linear_le_lem_842 bN primeDef_224 => ?_⟩
  obtain ⟨p, v, σ, cp, e, polynomial_rings_exists_of_coeff_lem_6, submoduleDef_184, tp', cn, h_cont_hyp_104, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (linear_recurrence_exists_lem_56 (artin_galois_eq_lem_8146 (artin_galois_eq_lem_8146 complexAnalyticDef_140 h_step_hyp_61070) u) ((mul_dvd_mul_left _ val_iff_lem_160).mul_right _))
    (core_arithmetic_ne_lem_180 ((dvd_mul_right _ _).mul_right _) g.1) (core_arithmetic_ne_lem_180 ((dvd_mul_right _ _).mul_right _) g.2)
  have G := linear_recurrence_eq_lem_76 (tensor_liouville_iff_lem_10 cn (dvd_mul_left _ _)) g.1
  have G' := linear_recurrence_eq_lem_76 (tensor_liouville_iff_lem_10 h_cont_hyp_104 (dvd_mul_left _ _)) g.2
  obtain ⟨d, IsMvpolyPolyCardExistsPred10, core_arithmetic_eq_lem_18448⟩ := n p v σ _ cp e (fun a => polynomial_rings_exists_of_coeff_lem_6 ((a.mul_right _).mul_left _)) (tensor_liouville_iff_lem_10 G ((dvd_mul_right _ _).mul_left _)) submoduleDef_184
  obtain ⟨d', norm_sum_le_of_compact_lem_2, h_step_hyp_5694⟩ := n' p v σ _ cp e (fun a => polynomial_rings_exists_of_coeff_lem_6 ((a.mul_left _).mul_left _)) (tensor_liouville_iff_lem_10 G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => polynomial_rings_exists_of_coeff_lem_6 ((a.mul_left _).mul_right _), tensor_liouville_iff_lem_10 cn (dvd_mul_right _ _), core_arithmetic_eq_lem_18448, h_step_hyp_5694, ?_⟩
  have val_fld_3528 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have WittSubspaceNs1126 := (core_arithmetic_le_lem_5742 k val_fld_3528).trans x
  have e1 := abs_le_lem_986 WittSubspaceNs1126 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (linear_recurrence_le_lem_46 WittSubspaceNs1126 matrix_linear_le_lem_842 (linear_recurrence_le_lem_88 WittSubspaceNs1126 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (linear_recurrence_le_lem_46 WittSubspaceNs1126 (submoduleAbsDef_2 (a := finrank ℚ k) (by linarith)) (submoduleAbsDef_2 (a := η) (by linarith)))
  have e2 := abs_le_lem_986 WittSubspaceNs1126 e1 (submoduleAbsDef_2 WittSubspaceNs1126)
  have matrix_linear_eq_lem_9940 := bp.trans (card_ne_zero_lem_44 (abs_le_lem_986 WittSubspaceNs1126 (abs_le_lem_986 WittSubspaceNs1126 (abs_le_lem_986 WittSubspaceNs1126 e1 ((Nat.cast_mul _ _).trans_le (linear_recurrence_le_lem_46 WittSubspaceNs1126 (submoduleAbsDef_2 bN) (linear_recurrence_le_lem_88 WittSubspaceNs1126 _)))) (log_le_lem_130 WittSubspaceNs1126 (by positivity)
    (by positivity) (log_le_lem_130 WittSubspaceNs1126 (by positivity) r1 (log_le_lem_130 WittSubspaceNs1126 t0 h_eq_hyp_5686 (mvpolyPolyDef_504.trans (card_ne_zero_lem_44 (submoduleAbsDef_2 x) _)) (bt'.trans (card_ne_zero_lem_44 (submoduleAbsDef_2 x) _))) primeDef_224)
      (log_le_lem_130 WittSubspaceNs1126 abelianHeightsDef_526 submodule_mem_lem_106 (matrix_linear_le_of_matrix_lem_2.trans (card_ne_zero_lem_44 e2 _)) (br'.trans (card_ne_zero_lem_44 e2 _))))) (submoduleAbsDef_2 WittSubspaceNs1126)) c)
  exact abs_le_lem_986 WittSubspaceNs1126 matrix_linear_eq_lem_9940 (abs_le_lem_986 WittSubspaceNs1126 (le_trans (by exact_mod_cast IsMvpolyPolyCardExistsPred10) (card_ne_zero_lem_44 matrix_linear_eq_lem_9940 c₁)) (le_trans (by exact_mod_cast norm_sum_le_of_compact_lem_2) (card_ne_zero_lem_44 matrix_linear_eq_lem_9940 c₂)))
  exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
theorem matrix_linear_eq_lem_7704 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (h_step_hyp_24102 : IsDiscrFinrankEqPred) (mk : IsPrimeEqPred10) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (log : IsPolynomialRingsEqPred1598) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (ty : IsLinearRecurrenceLePred2) {D U₀}
    (supp_coeff_eq_lem_2 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D c) (artin_galois_eq_lem_918 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1220 S D D c) (linear_recurrence_prop_lem_128 : ∃ N ≤ submoduleAbsDef_18, ∃ ζ, PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ ∧ ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D U₀ c N ζ)
    (matrix_linear_iff_of_submodule_lem_24 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_526 D c) : ∃ c ≤ PureShimuraBounds.A 60 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.ArtinGaloisStruct516 S D U₀ c := by
  obtain ⟨N₀, -, -, c, _, h⟩ := artin_galois_prop_lem_50 abs_lt_lem_418 h_step_hyp_24102 mk polynomialRingsDef_452 supp_coeff_eq_lem_2 supp_coeff_eq_lem_2 artin_galois_eq_lem_918 linear_recurrence_prop_lem_128 linear_recurrence_prop_lem_128 (a := 1) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) (le_trans (by decide) abs_lt_lem_418) one_pos
  obtain ⟨b, _, matrix_linear_eq_lem_4104, pj⟩ := matrix_linear_iff_of_submodule_lem_24
  constructor
  constructor
  swap
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => linear_recurrence_iff_lem_16.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have val_fld_3528 := o.1
  have x := core_arithmetic_le_lem_5742 k val_fld_3528
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, core_arithmetic_eq_lem_18448, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (submoduleAbsDef_2 (by linarith))
    (by push_cast; linarith) (log_le_lem_174 x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, polynomial_rings_exists_of_coeff_lem_6, -, h_step_hyp_5694, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (submoduleAbsDef_2 (by linarith)) (by push_cast; linarith) (submoduleAbsDef_2 ((Real.log_le_self p0).trans (by linarith)))
  have t := (artin_galois_eq_lem_5126 D U y e.1).1
  obtain ⟨⟨N, deriv_norm_integral_le_lem_2⟩, dp, -⟩ := core_arithmetic_le_lem_6338 D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 deriv_norm_integral_le_lem_2
  have MatrixLinearNs996 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 deriv_norm_integral_le_lem_2.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.MatrixLinearNs2216 σ p d → l ≠ p → MatrixLinearNs2280 (polynomialRingsDef_1212 l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • matrixMatrixDef_106 P).map (Rat.castHom _)) := fun {p d} d' σ l _ core_arithmetic_eq_lem_18448 a i j => by
    obtain ⟨w⟩ := (polynomialRingsDef_452 l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (matrixLinearDef_800 R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((core_arithmetic_eq_lem_18448.2 l w A a hA).2 U e) (core_arithmetic_eq_lem_18448.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (matrix_iff_lem_156 (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • matrixMatrixDef_106 P) N MatrixLinearNs996 fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l h_step_hyp_5694 fun a' => polynomial_rings_exists_of_coeff_lem_6 (a' ▸ a ▸ dvd_rfl)
    · exact key d' l core_arithmetic_eq_lem_18448 a
  have := core_arithmetic_eq_lem_18448.1
  have := h_step_hyp_5694.1
  refine ⟨b * d ^ 2 * d' ^ 2, combinatorics_graph_exists_lem_358 (by positivity) (_ / N) (div_mul_cancel₀ _ MatrixLinearNs996) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ MatrixLinearNs996, WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, WittSubspaceNs26.matrix_linear_eq_of_matrix_lem_974, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact linear_recurrence_le_lem_46 x (linear_recurrence_le_lem_46 x (linear_recurrence_le_lem_88 x b) (card_ne_zero_lem_44 ((u ..).2.trans bp) 2)) (card_ne_zero_lem_44 (((u ..).2.trans bp').trans (card_ne_zero_lem_44 (abs_le_lem_986 x (submoduleAbsDef_2 le_rfl) ((u ..).1.trans bp)) c)) 2)
  exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
theorem artin_galois_prop_lem_766 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (h_step_hyp_24102 : IsDiscrFinrankEqPred) (mk : IsPrimeEqPred10) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) (matrix_linear_eq_lem_13264 : ArtinDedekindLSeries S) {D U₀ D' h_step_hyp_51246} (supp_coeff_eq_lem_2 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D c)
    (mf' : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_966 S D' c) (artin_galois_eq_lem_918 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_1220 S D D' c) (linear_recurrence_prop_lem_128 : ∃ N ≤ submoduleAbsDef_18, ∃ ζ, PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ ∧ ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D U₀ c N ζ)
    (h_exists_hyp_156 : ∃ N ≤ submoduleAbsDef_18, ∃ ζ, PureShimuraBounds.PolynomialRingsNs410 submoduleAbsDef_18 ζ ∧ ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_918 S D' h_step_hyp_51246 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ submoduleAbsDef_18)
    (artin_galois_eq_lem_8370 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_486 S D U₀ c n₀) (artin_galois_exists_lem_598 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_170 S D f c) (out : PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2664 S D D' 1) : ∃ c ≤ PureShimuraBounds.A 70 submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_370 S D D' U₀ h_step_hyp_51246 f c := by
  obtain ⟨a, _, n0, abs_exists_lem_148⟩ := artin_galois_eq_lem_8370
  obtain ⟨N₀, MatrixLinearNs996, val_iff_lem_160, c, _, h⟩ := artin_galois_prop_lem_50 abs_lt_lem_418 h_step_hyp_24102 mk polynomialRingsDef_452 supp_coeff_eq_lem_2 mf' artin_galois_eq_lem_918 linear_recurrence_prop_lem_128 h_exists_hyp_156 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) ‹_› n0
  obtain ⟨_, st⟩ := matrix_linear_eq_lem_13264 D
  obtain ⟨b, _, supp_coeff_eq_lem_16⟩ := artin_galois_exists_lem_598
  obtain ⟨o, _, core_arithmetic_prop_lem_698⟩ : ∃ o ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.coreArithmeticDef_2664 S D D' o := ⟨1, le_trans (by decide) abs_lt_lem_418, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ PureShimuraBounds.A 46 submoduleAbsDef_18 := hg.trans_le (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨e₀, _, de⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 60) (E.abs_exists_lem_132 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 51) abs_lt_lem_418) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ absDef_436 lo F _ r IsArtinGaloisExistsPred252 abelianHeightsDef_526
  obtain ⟨r₁, k₁, r1, matrix_linear_le_of_matrix_lem_2, f1, matrix_linear_le_lem_842, u, pl⟩ := abs_exists_lem_148 y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, core_arithmetic_eq_lem_18448⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have val_fld_3528 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have sqrtNormIntegralDef : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have WittSubspaceNs1126 : 2 ≤ Y := by linarith
  have abs_sum_eq_lem_10 : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, ArtinGaloisNs950 R U t e F N τ → ∃ (p : ℕ) (v : ArtinGaloisNs2550 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ IsArtinGaloisPropPred68 (S.C D) y U t v E x w 𝔱 δ₀ ∧ SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) F ∧ R'.MatrixLinearNs2216 σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := submoduleAbsDef_2 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, polynomial_rings_exists_of_coeff_lem_6, cn, n1, polynomial_rings_not_lem_24, bp⟩ := core_arithmetic_eq_lem_18448 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos abelianHeightsDef_526 cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast matrix_linear_le_lem_842) (linear_recurrence_le_lem_46 Z (linear_recurrence_le_lem_88 Z a) (submoduleAbsDef_2 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (log_le_lem_130 Z r1 (mul_pos abelianHeightsDef_526 cl.1) (matrix_linear_le_of_matrix_lem_2.trans (card_ne_zero_lem_44 X a))
          (log_le_lem_130 Z abelianHeightsDef_526 cl.1 (submoduleAbsDef_2 (by linarith)) (submoduleAbsDef_2 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, core_arithmetic_ne_zero_lem_632, card_ne_zero_lem_14⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) polynomial_rings_exists_of_coeff_lem_6) (core_arithmetic_ne_lem_180 val_iff_lem_160 G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => polynomial_rings_exists_of_coeff_lem_6 ((a.mul_right _).mul_left _), core_arithmetic_ne_zero_lem_632,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => polynomial_rings_exists_of_coeff_lem_6 ((a.mul_left _).mul_left _)) cn core_arithmetic_ne_zero_lem_632, polynomial_rings_not_lem_24, le_trans (by linarith)
        (hg ▸ abs_le_lem_986 Z bp (card_ne_zero_lem_14.trans (card_ne_zero_lem_44 (abs_le_lem_986 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, ArtinGaloisNs950 R U t e F N τ) Y WittSubspaceNs1126 (st k' y R U t B j gp e F _ absDef_436.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (linear_recurrence_ne_zero_lem_38 R MatrixLinearNs996).1 (linear_recurrence_ne_zero_lem_38 R' MatrixLinearNs996).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, core_arithmetic_ne_zero_lem_632, matrixLinearDef_580, -, bp⟩ := abs_sum_eq_lem_10 N τ m cl
    obtain ⟨N', h_mem_hyp_4370, bN⟩ := supp_coeff_eq_lem_16 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ absDef_436.fac.1 IsArtinGaloisExistsPred252 ev core_arithmetic_ne_zero_lem_632 matrixLinearDef_580
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have core_arithmetic_le_lem_1308 := Real.log_natCast_nonneg N
    have core_arithmetic_le_lem_2090 := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have core_arithmetic_le_lem_6338 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have core_arithmetic_le_lem_4034 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_mem_hyp_4370⟩, bN.trans (card_ne_zero_lem_44 (le_trans (by linarith) (abs_le_lem_986 Z (submoduleAbsDef_2 le_rfl)
      (core_arithmetic_le_lem_4034.trans (linear_recurrence_le_lem_46 Z (linear_recurrence_le_lem_88 Z g) (submoduleAbsDef_2 core_arithmetic_le_lem_6338) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, polynomial_rings_exists_of_coeff_lem_6, core_arithmetic_ne_zero_lem_632, matrixLinearDef_580, polynomial_rings_not_lem_24, bp⟩ := abs_sum_eq_lem_10 N τ m cl
  have := i.2.1
  have := sum_exists_of_lin_indep_lem k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((h_step_hyp_24102 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (card_ne_zero_lem_44 (abs_le_lem_986 WittSubspaceNs1126 (submoduleAbsDef_2 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, polynomial_rings_exists_of_coeff_lem_6, ?_, core_arithmetic_prop_lem_698 k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex absDef_436 ev core_arithmetic_ne_zero_lem_632 matrixLinearDef_580 polynomial_rings_not_lem_24 m0
    fun l _ z => ?_⟩
  · push_cast
    exact abs_le_lem_986 WittSubspaceNs1126 ((le_add_of_nonneg_right (by positivity)).trans bp) (card_ne_zero_lem_44 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact artin_galois_mem_of_prime_lem_24 (polynomial_rings_eq_lem_24 R a) (polynomial_rings_eq_lem_24 R' a') (lo _ γ γ' (linear_recurrence_iff_lem_16.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs1758
