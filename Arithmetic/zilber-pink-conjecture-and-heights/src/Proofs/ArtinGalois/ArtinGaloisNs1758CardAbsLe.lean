import Proofs.LinearRecurrence.BLinearRecurrenceExists
import Proofs.ArtinGalois.RPolynomialRingsEq

set_option autoImplicit false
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
section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime]
theorem card_abs_le_lem_32 {R : Type} [CommRing R] {g : CoreArithmeticNs1920 n R} {b} (e : g *ᵥ b = b) (j : ℕ) : g ^ j *ᵥ b = b := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]
  | succ j h => rw [pow_succ, ← mulVec_mulVec, e, h]
theorem artin_galois_eq_zero_lem_606 {g : CoreArithmeticNs1920 n ℚ_[l]} {a b} (h : MatrixLinearNs1324 L g a) (e : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := h.elim fun _ t =>
  tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp t.2) (tendsto_const_nhds.congr fun j => by
    simp [smul_mulVec, sub_mulVec, card_abs_le_lem_32 e])
theorem artin_galois_iff_lem_570 (κ : ℚ_[l] →+* ℂ) (a : IsPolynomialRingsEqPred490 n ℚ) : κ ∘ matrix_linear_eq_lem_11738 a = matrixLinearDef_828 n a := funext fun _ => map_ratCast κ _
theorem artin_galois_iff_lem_840 (κ : ℚ_[l] →+* ℂ) {a b : IsPolynomialRingsEqPred490 n ℚ_[l]} : ad L ℂ (κ ∘ a) *ᵥ (κ ∘ b) = 0 ↔ ad L ℚ_[l] a *ᵥ b = 0 := by
  rw [← matrix_sum_eq_lem_132, ← CoreArithmeticNs2568.CombinatoricsGraphNs184.matrix_eq_lem_24]
  exact ⟨fun h => funext fun i => (map_eq_zero κ).1 (congrFun h i), fun h => h ▸ funext fun _ => map_zero κ⟩
theorem artin_galois_eq_zero_lem_14 {t : IsPolynomialRingsEqPred490 n ℚ} {b} (h : ad L ℂ (matrixLinearDef_828 n t) *ᵥ b = 0) : b ∈ core_arithmetic_le_lem (LinearMap.ker (ad L ℚ t).mulVecLin) :=
  convex_measure_iff_lem_52.2 fun φ => funext fun i => by
    simpa [matrix_linear_eq_lem_13454, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem artin_galois_eq_zero_lem_882 {V W : MatrixLinearNs1520 n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b = 0) : ∀ a ∈ core_arithmetic_le_lem V, ∀ b ∈ core_arithmetic_le_lem W, ad L ℂ a *ᵥ b = 0 := fun a u b v =>
  (submodule_le_lem_38 (S := ⊥)).2 (fun _ u => (congrArg _ u).trans (map_zero _)) (matrix_linear_mem_lem_540 (W' := ⊥) h a u b v)
end
theorem log_le_lem_130 {X : ℝ} {a b e f : ℕ} (x : 2 ≤ X) (a0 : 0 < a) (matrix_linear_eq_lem_4104 : 0 < b) (p : Real.log a ≤ X ^ e) (q : Real.log b ≤ X ^ f) :
    Real.log (a * b : ℕ) ≤ X ^ (e + f + 1) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact abs_le_lem_986 x p q
theorem log_le_lem_174 {X : ℝ} (x : 2 ≤ X) (c : ℕ) : Real.log c ≤ X ^ c := (Real.log_le_self c.cast_nonneg).trans (linear_recurrence_le_lem_88 x c)
theorem submoduleAbsDef_2 {a X : ℝ} (h : a ≤ X) : a ≤ X ^ 1 := h.trans_eq (pow_one X).symm
variable {D : PolynomialRingsNs280} {S : WittSubspaceNs1120}
theorem matrixDef_8 (coreArithmeticDef_610 : IsArtinGaloisEqPred928) (artin_galois_eq_lem_5126 : IsAbsMemPred40) {y U t B} (g : CoreArithmeticNs4008 D y U t B) (m : IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U)) {A a b : IsPolynomialRingsEqPred490 D.n ℂ} (r : PolynomialRingsNs1660 D (coreArithmeticDef_62 D U) A)
    (p : ad D.L ℂ A *ᵥ a = 0) (q : ad D.L ℂ A *ᵥ b = 0) (p' : ad D.L ℂ (matrixLinearDef_828 _ (submoduleDef_248 t)) *ᵥ a = 0)
    (q' : ad D.L ℂ (matrixLinearDef_828 _ (submoduleDef_248 t)) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  obtain ⟨s1, s2, -⟩ := artin_galois_eq_lem_5126 D U y g.IsSumPrimeExistsPred2.1.1
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := coreArithmeticDef_610 D U y A s1 m r
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (matrix_linear_ne_zero_lem_38 a (matrix_linear_mem_lem_1776 a p))
  rw [mulVec_add, matrix_eq_lem_1910, artin_galois_eq_zero_lem_882 (fun a u b v => matrix_linear_iff_lem_1120.1 v a u) s hs.1 _ (submodule_le_lem_132 (s2.ge g.core_arithmetic_eq_lem_13896.1.1)), neg_zero, zero_add] at p'
  rw [matrix_linear_eq_lem_7480, add_mulVec, matrix_linear_mem_lem_1776 b q s hs, zero_add]
  exact artin_galois_eq_zero_lem_882 g.core_arithmetic_eq_lem_13896.2.2 c (submodule_iff_lem_50.ge ⟨s2 ▸ hc, artin_galois_eq_zero_lem_14 p'⟩) b (artin_galois_eq_zero_lem_14 q')
theorem combinatorics_graph_exists_lem_358 {U : MatrixLinearNs1520 D.n} {N N' : ℕ} (o : 0 < N') (q : ℚ) (e : q * N = N') (h : ∀ a, ∃ b b', submoduleDef_248 b' = q • submoduleDef_248 b ∧ submoduleDef_248 b ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 b) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0) : D.SchemesCurvesNs30 U N' := ⟨o, fun a => by
  obtain ⟨b, b', f, u, k⟩ := h a
  exact ⟨b', f ▸ U.smul_mem q u, fun x v => by rw [f, ← e, mul_smul, ← smul_sub, smul_dotProduct, k x v, smul_zero]⟩⟩
theorem artin_galois_eq_lem_8370 (gen : PolynomialRingsNs1888) (coreArithmeticDef_610 : IsArtinGaloisEqPred928) (polynomial_rings_eq_lem_3886 : IsPrimeNormEqZeroPred) (log : IsPolynomialRingsEqPred1598) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (artin_galois_eq_lem_5126 : IsAbsMemPred40) (polynomialRingsDef_452 : CoreArithmeticNs2568.IsFinrankLogPrimeExistsPred) : IsPolynomialRingsEqPred156 S := fun x ty D U₀ s cr => by
  obtain ⟨r₀, _, r2, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := x.abs_exists_lem_148.1 D U₀ s
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', -, abs_exists_lem_148⟩ := x.abs_exists_lem_148.2.2.1 x.ar.1 D (artin_galois_lt_lem_848 s) ⟨by_contra fun e => d.cut.matrix_linear_eq_lem_14106.1.1 (funext fun i => absurd i.pos e),
    d.cut.matrix_linear_eq_lem_14106.1.2⟩ r₀ r2
  obtain ⟨b, mvpolyPolySuppDef_90⟩ := gen D
  obtain ⟨w⟩ := (polynomialRingsDef_452 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, r₀, by omega, fun y hy k η U t B i o g => ?_⟩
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
