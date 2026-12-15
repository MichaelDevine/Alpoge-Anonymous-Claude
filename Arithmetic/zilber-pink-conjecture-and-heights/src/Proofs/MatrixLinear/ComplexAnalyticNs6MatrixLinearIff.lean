import Proofs.MatrixLinear.ComplexAnalyticNs6AnalyticMatrixStruct
import Proofs.LinearRecurrence.PureShimuraSubmodule162
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6
open Matrix Complex MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428 PureShimura.L

namespace CoreArithmeticNs2580
variable {n : ℕ} {L : MatrixMatrixSumStruct n}

theorem matrix_linear_iff_lem_1258 {U : MatrixLinearNs1520 n} {x : IsPolynomialRingsEqPred490 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f (x i)) ∈ U) : x ∈ matrixLinearDef_666 U := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : x = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (x i)).support, b j • matrix_linear_prop_of_prime_lem_26 fun i => b.coord j (x i) :=
    funext fun i => by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

def injDef_100 (K : Type) [Field K] [CharZero K] : CoreArithmeticNs1920 n ℚ →+* CoreArithmeticNs1920 n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem matrix_eq_lem_2228 (A : CoreArithmeticNs1920 n ℤ) : injDef_100 K (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_eq_lem_370 (t : ℚ) (A : CoreArithmeticNs1920 n ℚ) : injDef_100 K (t • A) = (t : K) • injDef_100 K A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem matrix_linear_eq_lem_502 (x : IsPolynomialRingsEqPred490 n ℚ) : injDef_100 K (ad L ℚ x) = ad L K fun i => (x i : K) := by
  simp only [ad, map_sum, matrix_eq_lem_370, matrix_eq_lem_2228]
end
theorem combinatorics_graph_eq_lem_1122 (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ℚ) : f (a * t) = a * f t := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem matrix_eq_lem_1360 (f : ℝ →ₗ[ℚ] ℚ) (A : CoreArithmeticNs1920 n ℚ) (y : IsPolynomialRingsEqPred490 n ℝ) : (fun i => f ((injDef_100 ℝ A *ᵥ y) i)) = A *ᵥ fun i => f (y i) :=
  funext fun i => (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => combinatorics_graph_eq_lem_1122 f (y j) (A i j))
theorem matrix_exists_lem_284 (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (A : CoreArithmeticNs1920 n ℚ) : f.mapMatrix (t • injDef_100 ℝ A) = f t • A :=
  Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((combinatorics_graph_eq_lem_1122 f t _).trans (mul_comm _ _))

theorem matrix_linear_exists_of_sum_lem (val_fld_3346 : F.PolynomialRingsNs1912) (D : PolynomialRingsNs280) {B : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {Γ : Set (matrixLinearDef_768 D.n)} {ι : Type} (π : ι → matrixLinearDef_768 D.n)
    (h0 : B.Nonempty) (h1 : B ⊆ D.X) (h2 : ∀ γ ∈ Γ, IsMatrixLinearEqPred634 D.L D.y₀ γ ∧ (∀ δ ∈ Γ, γ * δ ∈ Γ) ∧ ∀ y ∈ B, arithmeticAction γ y ∈ B)
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, π i ∈ Γ) ∧ ∀ b,
      ad D.L ℝ (y - y') * b - b * ad D.L ℝ (y - y') = ∑ i ∈ s, c i • (card_iff_lem_18 (π i).1 * b * card_iff_lem_18 (π i)⁻¹.1 - b)) :
    ∃ U, CombinatoricsGraphNs4 D B Γ U := by
  let val_lt_lem_128 : matrixLinearDef_768 D.n → Module.End ℚ (CoreArithmeticNs1920 D.n ℚ) := fun γ => LinearMap.mulLeftRight ℚ (artinGaloisDef_1108 ℚ γ, artinGaloisDef_1108 ℚ γ⁻¹)
  let T : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] Module.End ℚ (CoreArithmeticNs1920 D.n ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ matrixDef_478 D.L ℚ
  have hT : ∀ x b, T x b = ad D.L ℚ x * b - b * ad D.L ℚ x := fun _ _ => rfl
  have hc : ∀ γ b, (val_lt_lem_128 γ - 1) b = artinGaloisDef_1108 ℚ γ * b * artinGaloisDef_1108 ℚ γ⁻¹ - b := fun _ _ => rfl
  have c1 : ∀ γ δ, val_lt_lem_128 (γ * δ) = val_lt_lem_128 γ * val_lt_lem_128 δ := fun γ δ => LinearMap.ext fun b => by
    show artinGaloisDef_1108 ℚ (γ * δ) * b * artinGaloisDef_1108 ℚ (γ * δ)⁻¹ = artinGaloisDef_1108 ℚ γ * (artinGaloisDef_1108 ℚ δ * b * artinGaloisDef_1108 ℚ δ⁻¹) * artinGaloisDef_1108 ℚ γ⁻¹
    simp only [_root_.mul_inv_rev, matrix_eq_lem_940, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => val_lt_lem_128 γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, val_lt_lem_128 γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ ((h2 γ hγ).2.1 δ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show val_lt_lem_128 γ * val_lt_lem_128 δ - 1 - (val_lt_lem_128 γ - 1) - (val_lt_lem_128 δ - 1) = (val_lt_lem_128 γ - 1) * (val_lt_lem_128 δ - 1) by noncomm_ring] at this
    exact this
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f ((y - y') i)) ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h3 y hy y' hy'
    have : T (fun i => f ((y - y') i)) = ∑ i ∈ s, f (c i) • (val_lt_lem_128 (π i) - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (polynomial_rings_eq_lem_4406 (injDef_100 ℝ b))
      simp only [ad, card_iff_lem_18, ← matrix_eq_lem_2228 (K := ℝ), Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
        smul_sub, map_sub f.mapMatrix, map_sum, matrix_exists_lem_284] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
      simp only [smul_sub]
      exact e
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (mvpoly_poly_eq_lem_1986 i hi))
  obtain ⟨y, hy⟩ := h0
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (val_fld_3346 D (𝒜.comap T) y).1 ⟨h1 hy, fun x hx x' hx' => by
    rw [Submodule.mem_comap, show T (ad D.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, matrix_linear_eq_lem_4996]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx)), fun x hx => by
    rw [matrix_eq_lem_1910]
    refine neg_mem (matrix_linear_iff_lem_1258 fun f => ?_)
    rw [show ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) = _ from (matrix_linear_eq_lem_502 x).symm, matrix_eq_lem_1360]
    obtain ⟨w, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨_, v1 _ ((h2 γ hγ).2.2 y hy) y hy f, ?_⟩
      have e := matrix_eq_lem_1360 f (artinGaloisDef_1108 ℚ γ) y
      rw [show injDef_100 ℝ (artinGaloisDef_1108 ℚ γ) *ᵥ y = arithmeticAction γ y from congrArg (· *ᵥ y) (matrix_eq_lem_2228 _)] at e
      show ad D.L ℚ _ = artinGaloisDef_1108 ℚ γ * _ * artinGaloisDef_1108 ℚ γ⁻¹ - ad D.L ℚ _
      rw [← matrix_linear_eq_lem_7176 (h2 γ hγ).1, ← matrix_linear_eq_lem_7996, ← e]
      exact congrArg _ (funext fun i => map_sub f _ _))) : 𝒜 ≤ ((𝒜.comap T).map (matrixDef_478 D.L ℚ)).comap
        (LinearMap.applyₗ (ad D.L ℚ fun i => f (y i)))) hx
    exact matrix_inj_exists_lem D.mem (polynomial_rings_eq_lem_4406.trans ((hT x _).trans (matrix_linear_eq_lem_4996 x _).symm)) ▸ mvpoly_poly_eq_lem_1986⟩
  have abelianHeightsDef_260 : B ⊆ D.submoduleAbsDef U y := fun x hx => wittMvpolyPolyDef_84.ge ⟨h1 hx, matrix_linear_iff_lem_1258 (v1 x hx y hy)⟩
  refine ⟨U, fun x hx => ⟨((val_fld_3346 D U y).2 core_arithmetic_eq_lem_20322).1 x (abelianHeightsDef_260 hx), fun x' hx' =>
    ⟨h1 hx', sub_sub_sub_cancel_right x' x y ▸ sub_mem (abelianHeightsDef_260 hx').2 (abelianHeightsDef_260 hx).2⟩⟩, fun x hx => ?_⟩
  obtain ⟨m, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le (u1 hx))
  choose γ g1 g2 using fun i => (t i).2
  refine ⟨m, c, γ, g1, fun b => ?_⟩
  rw [← hT, ← ht, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl

theorem deriv_sum_eq_of_coeff_lem {R : Type} [CommRing R] (y u w : IsPolynomialRingsEqPred490 n R) :
    ad L R y *ᵥ ad L R u *ᵥ w = ad L R (ad L R y *ᵥ u) *ᵥ w + ad L R u *ᵥ ad L R y *ᵥ w := by
  rw [matrix_linear_eq_lem_4996, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]

theorem core_arithmetic_iff_lem_210 (D : PolynomialRingsNs280) {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (u : IsPolynomialRingsEqPred490 D.n ℂ) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u = u ↔ D.artinGaloisDef_152 y *ᵥ u = I • u := by
  have h3 : D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := matrix_linear_eq_lem_2648 h
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem]
  generalize D.artinGaloisDef_152 y = A at h3
  constructor
  · intro e
    have : A * -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) = I • -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) := by
      rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
        smul_smul I, I_mul_I, neg_one_smul, add_comm]
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · intro e
    rw [neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul I, I_mul_I]
    module

theorem finrank_inj_card_eq_lem (D : PolynomialRingsNs280) {y z : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ} {T' : CoreArithmeticNs1920 D.n ℂ} (h1 : MatrixLinearNs2814 D.L (D.e2 ξ)) (h2 : D.SchemesCurvesNs116 ξ D.y₀ y)
    (h3 : T' * D.e2 ξ = 1) (hz : z ∈ D.pp y)
    (h : (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀) * T' * ad D.L ℂ (mvpoly_poly_eq_lem_10 z) * D.e2 ξ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = 0) : z = 0 := by
  have hy : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h2.1
  have abelianHeightsDef_260 := (core_arithmetic_iff_lem_210 D hy _).1 h2.2
  have matrix_linear_eq_lem_12938 : D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := matrix_linear_eq_lem_2648 hy
  generalize D.e2 ξ = T at *
  have h4 := mul_eq_one_comm.1 h3
  obtain ⟨w, hw⟩ : ∃ w, w = mvpoly_poly_eq_lem_10 y - T *ᵥ mvpoly_poly_eq_lem_10 D.y₀ := ⟨_, rfl⟩
  have t1 : T * D.artinGaloisDef_152 D.y₀ * T' = D.artinGaloisDef_152 y - ad D.L ℂ w := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_lem_7996, hw, sub_sub_cancel, h1.matrix_linear_eq_lem_11628 h4]
  rw [← hw] at abelianHeightsDef_260
  have matrix_linear_mem_lem_1776 : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ z = -z := by
    obtain ⟨x, rfl⟩ := hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', hy.1, neg_mulVec]
  have coreArithmeticDef_2748 : ∀ a b, ad D.L ℂ (mvpoly_poly_eq_lem_10 a) *ᵥ mvpoly_poly_eq_lem_10 b = mvpoly_poly_eq_lem_10 (ad D.L ℝ a *ᵥ b) := fun a b => by rw [matrix_eq_lem_400, matrix_linear_eq_of_matrix_lem_1158]
  obtain ⟨u, hu⟩ : ∃ u, u = mvpoly_poly_eq_lem_10 z - I • mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ z) := ⟨_, rfl⟩
  have u1 : D.artinGaloisDef_152 y *ᵥ u = I • u := by
    rw [hu, mulVec_sub, mulVec_smul, PolynomialRingsNs280.artinGaloisDef_152, coreArithmeticDef_2748, coreArithmeticDef_2748, matrix_linear_mem_lem_1776, show mvpoly_poly_eq_lem_10 (-z) = -mvpoly_poly_eq_lem_10 z from funext fun _ => ofReal_neg _,
      smul_sub, smul_smul, I_mul_I]
    module
  have core_arithmetic_eq_lem_20322 : ad D.L ℂ w *ᵥ u = 0 := by
    have e : D.artinGaloisDef_152 y *ᵥ ad D.L ℂ w *ᵥ u = (2 * I) • ad D.L ℂ w *ᵥ u := by
      refine (deriv_sum_eq_of_coeff_lem _ _ _).trans ?_
      rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) = D.artinGaloisDef_152 y from rfl, abelianHeightsDef_260, u1, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul]
      module
    generalize ad D.L ℂ w *ᵥ u = s at e
    have e2 := congrArg (· *ᵥ s) matrix_linear_eq_lem_12938
    simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul] at e2
    rw [← neg_smul, ← sub_eq_zero, ← sub_smul,
      show 2 * I * (2 * I) * (2 * I) - -(2 * I) = -6 * I by linear_combination 8 * I * I_mul_I] at e2
    exact (smul_eq_zero.1 e2).resolve_left (by simp)
  have wittMvpolyPolyDef_84 : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ T' *ᵥ u = T' *ᵥ u := (core_arithmetic_iff_lem_210 D D.mem _).2 (by
    rw [← mulVec_smul, ← u1, ← sub_zero (D.artinGaloisDef_152 y *ᵥ u), ← core_arithmetic_eq_lem_20322, ← sub_mulVec, ← t1, mulVec_mulVec, mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, h3, one_mul])
  have u4 := congrArg (· *ᵥ T' *ᵥ u) h
  simp only [← mulVec_mulVec, wittMvpolyPolyDef_84, zero_mulVec] at u4
  rw [mulVec_mulVec u T, h4, one_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at u4
  have h_lt_hyp_1872 := congrArg (T *ᵥ ·) ((core_arithmetic_iff_lem_210 D D.mem _).1 u4.symm)
  have linear_recurrence_eq_lem_486 : ad D.L ℂ (mvpoly_poly_eq_lem_10 z) *ᵥ u = -I • mvpoly_poly_eq_lem_10 (ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z) := by
    rw [hu, mulVec_sub, matrix_linear_eq_zero_lem_986, mulVec_smul, coreArithmeticDef_2748, zero_sub, neg_smul]
  have linear_recurrence_eq_lem_500 : D.artinGaloisDef_152 y *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 z) *ᵥ u = 0 := by
    rw [linear_recurrence_eq_lem_486, mulVec_smul, PolynomialRingsNs280.artinGaloisDef_152, coreArithmeticDef_2748, deriv_sum_eq_of_coeff_lem, matrix_linear_eq_zero_lem_986, matrix_linear_mem_lem_1776, mulVec_neg, matrix_linear_eq_zero_lem_986, neg_zero, add_zero]
    exact smul_eq_zero_of_right _ (funext fun _ => ofReal_zero)
  generalize ad D.L ℂ (mvpoly_poly_eq_lem_10 z) *ᵥ u = k at h_lt_hyp_1872 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  simp only [mulVec_smul, mulVec_mulVec, h4, ← mul_assoc, t1, one_mulVec, sub_mulVec, linear_recurrence_eq_lem_500, zero_sub] at h_lt_hyp_1872
  have linear_recurrence_eq_lem_320 := deriv_sum_eq_of_coeff_lem (L := D.L) (mvpoly_poly_eq_lem_10 y) w k
  rw [show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) = D.artinGaloisDef_152 y from rfl, abelianHeightsDef_260, linear_recurrence_eq_lem_500, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_zero, add_zero,
    neg_eq_iff_eq_neg.1 h_lt_hyp_1872, mulVec_neg, mulVec_smul, linear_recurrence_eq_lem_500, smul_zero, neg_zero, smul_neg, smul_smul, I_mul_I, neg_one_smul,
    neg_neg, linear_recurrence_eq_lem_486] at linear_recurrence_eq_lem_320
  have linear_recurrence_eq_lem_844 : ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z = 0 := funext fun i =>
    ofReal_eq_zero.1 (congrFun ((smul_eq_zero.1 linear_recurrence_eq_lem_320.symm).resolve_left (by simp)) i)
  have linear_recurrence_eq_lem_372 : ad D.L ℝ y *ᵥ z = 0 := by
    by_contra h0
    have := hy.2.dotProduct_mulVec_pos h0
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, matrix_linear_mem_lem_1776,
      mulVec_neg, show ∀ a : IsPolynomialRingsEqPred490 D.n ℝ, a + (2 : ℝ) • -a = -a from fun a => by module, mulVec_neg, neg_neg] at this
    nth_rewrite 1 [matrix_eq_lem_1910] at this
    rw [neg_dotProduct, matrix_eq_lem_1636, linear_recurrence_eq_lem_844] at this
    simp at this
  rw [linear_recurrence_eq_lem_372, mulVec_zero] at matrix_linear_mem_lem_1776
  exact neg_eq_zero.1 matrix_linear_mem_lem_1776.symm

theorem matrix_linear_mem_lem_1954 (val_fld_3346 : F.PolynomialRingsNs1912) (D : PolynomialRingsNs280) {B : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {Γ : Set (matrixLinearDef_768 D.n)} {U : MatrixLinearNs1520 D.n} (h : CombinatoricsGraphNs4 D B Γ U) {y : IsPolynomialRingsEqPred490 D.n ℝ}
    (hy : y ∈ B) {𝔥 : Submodule ℂ (CoreArithmeticNs1920 D.n ℂ)} (h1 : IsSubmoduleMatrixMemPred 𝔥)
    (h2 : ∀ γ ∈ Γ, IsAbelianHeightsExistsPred94 𝔥 fun b => γ.1.map Int.cast * b * γ⁻¹.1.map Int.cast) {z : IsPolynomialRingsEqPred490 D.n ℝ} (hz : z ∈ matrixLinearDef_666 U) :
    ad D.L ℂ (mvpoly_poly_eq_lem_10 z) ∈ 𝔥 := by
  have a1 : ∀ x ∈ U, ∀ b, (∀ a ∈ 𝔥, a * b - b * a ∈ 𝔥) → injDef_100 ℂ (ad D.L ℚ x) * b - b * injDef_100 ℂ (ad D.L ℚ x) ∈ 𝔥 := by
    intro x hx b hb
    obtain ⟨m, c, γ, g1, g2⟩ := h.span x hx
    have : injDef_100 ℂ (ad D.L ℚ x) * b - b * injDef_100 ℂ (ad D.L ℚ x) =
        ∑ i, (c i : ℂ) • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b) := by
      clear hb
      induction b using Matrix.induction_on' with
      | h_zero => simp
      | h_add a b ha hb =>
        simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib, ha, hb]
      | h_std_basis i j t =>
        have e := congrArg (fun M => t • injDef_100 ℂ M) (g2 (single i j 1))
        have e1 : t • injDef_100 ℂ (single i j 1) = single i j t := Matrix.ext fun k l => by
          simp [injDef_100, single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        simp only [map_sub, map_mul, map_sum, matrix_eq_lem_370, matrix_eq_lem_2228] at e
        simp only [← e1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ t, ← Finset.smul_sum]
        exact e
    rw [this]
    exact sum_mem fun i _ => 𝔥.smul_mem _ (h2 _ (g1 i) 𝔥 b h1 hb)
  have a2 : ∀ x ∈ D.deriv_sum_eq_of_coeff_lem U, injDef_100 ℂ (ad D.L ℚ x) ∈ 𝔥 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [matrix_linear_eq_lem_4996, map_sub, map_mul, map_mul]
      exact a1 a ha _ fun s hs => neg_sub (injDef_100 ℂ (ad D.L ℚ b) * s) _ ▸ neg_mem (a1 b hb s fun t ht => h1 t ht s hs)
    | zero => rw [sum_eq_zero_lem_176, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [matrix_linear_eq_lem_7480, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [matrix_linear_eq_zero_lem_1314, matrix_eq_lem_370]; exact 𝔥.smul_mem _ ha
  rw [((val_fld_3346 D U y).2 (h.matrix_linear_eq_zero_lem_1696 y hy).1).2.1] at a2
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) = fun i => (x i : ℂ) from funext fun _ => ofReal_ratCast _, ← matrix_linear_eq_lem_502]
    exact a2 x hx
  | zero => rw [show mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 D.n ℝ) = 0 from funext fun _ => ofReal_zero, sum_eq_zero_lem_176]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show mvpoly_poly_eq_lem_10 (a + b) = mvpoly_poly_eq_lem_10 a + mvpoly_poly_eq_lem_10 b from funext fun _ => ofReal_add _ _, matrix_linear_eq_lem_7480]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show mvpoly_poly_eq_lem_10 (t • a) = (t : ℂ) • mvpoly_poly_eq_lem_10 a from funext fun _ => ofReal_mul _ _, matrix_linear_eq_zero_lem_1314]; exact 𝔥.smul_mem _ ha

theorem finrank_submodule_le_lem_26 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) (P Q : CoreArithmeticNs1920 D.n ℂ) (E : Submodule ℂ (CoreArithmeticNs1920 D.n ℂ))
    (h1 : ∀ z ∈ matrixLinearDef_666 U, P * ad D.L ℂ (mvpoly_poly_eq_lem_10 z) * Q ∈ E) (h2 : ∀ z ∈ D.pp y, P * ad D.L ℂ (mvpoly_poly_eq_lem_10 z) * Q = 0 → z = 0) :
    D.finrankDef_12 U y ≤ Module.finrank ℂ E := by
  let φ : ↥(matrixLinearDef_666 U ⊓ D.pp y) →ₗ[ℝ] E := ⟨⟨fun z => ⟨_, h1 z z.2.1⟩, fun a b => Subtype.ext (by
    show P * ad D.L ℂ (mvpoly_poly_eq_lem_10 (a.1 + b.1)) * Q = _ + _
    rw [show mvpoly_poly_eq_lem_10 (a.1 + b.1) = mvpoly_poly_eq_lem_10 a.1 + mvpoly_poly_eq_lem_10 b.1 from funext fun _ => ofReal_add _ _, matrix_linear_eq_lem_7480, mul_add, add_mul])⟩,
    fun t a => Subtype.ext (by
      show P * ad D.L ℂ (mvpoly_poly_eq_lem_10 (t • a.1)) * Q = t • (P * ad D.L ℂ (mvpoly_poly_eq_lem_10 a.1) * Q)
      rw [show mvpoly_poly_eq_lem_10 (t • a.1) = (t : ℂ) • mvpoly_poly_eq_lem_10 a.1 from funext fun _ => ofReal_mul _ _, matrix_linear_eq_zero_lem_1314, mul_smul_comm,
        smul_mul_assoc, Complex.coe_smul])⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) ((injective_iff_map_eq_zero φ).2 fun z hz =>
    Subtype.ext (h2 z z.2.2 (congrArg Subtype.val hz)))
  rw [finrank_real_of_complex] at this
  exact Nat.div_le_of_le_mul this
end CoreArithmeticNs2580

open CoreArithmeticNs2580 in
theorem prod_eq_lem_2 (lv : F.CanonicalHeights) (val_fld_3346 : F.PolynomialRingsNs1912) (matrix_exists_lem_48 : IsMvpolyPolySumExistsPred16) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) : IsMatrixLinearNeZeroPred52 := by
  intro D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ hg d e _ _ h S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := matrix_linear_eq_lem_1488 D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ hg
  have hX : ∀ x ∈ S, c.pt x.2.1 ∈ D.X := fun x hx => (c.bij.1 _ ((hcov.mem x hx).2 1 (one_mem _))).1
  refine matrix_linear_exists_of_sum_lem val_fld_3346 D (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => γ.1) (hconn.1.image _) (Set.image_subset_iff.2 hX) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := (((lv D M).1 _).1 γ.2).1
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.schemes_curves_eq_lem_248 γ hγ x hx, (congrArg c.pt ((if_pos ((hcov.mem x hx).2 1 (one_mem _))).trans
        (hg.1 γ x.2.1).1)).trans (c.bij.2 _ (h1.2.le ⟨_, hX x hx, rfl⟩)).2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_exists_lem_48 _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, mvpoly_poly_eq_lem_1986 i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (polynomial_rings_eq_lem_4406 b)
    simp only [r1, r2, ← smul_sub, ← matrix_linear_eq_lem_7996, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (two_ne_zero' ℝ),
      Finset.smul_sum] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

open CoreArithmeticNs2580 in
theorem top (val_fld_3346 : F.PolynomialRingsNs1912) (hc : Lie.IsFinrankClosedConvexExistsPred) (coe : Lie.CoreArithmeticNs1244) : IsMatrixLinearEqPred862 := by
  intro D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ hg B Γ U 𝔥 E v core_arithmetic_eq_lem_15176 hB hm h1 h2 h3 _
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := c.bij.1 v core_arithmetic_eq_lem_15176
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hc _ D.L _ D.mem
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a1.surjOn core_arithmetic_le_lem_1694
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := (coe D _ (mem_connectedComponentIn D.mem)).2.2 b mvpoly_poly_eq_lem_1986
  have core_arithmetic_le_lem_4402 := (c.bij.2 _ core_arithmetic_le_lem_1694).2.2
  rw [polynomial_rings_eq_lem_4406] at polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
  rw [y2, polynomial_rings_eq_lem_3516] at core_arithmetic_le_lem_4402
  have e1 := (hg.2 v).1
  have e2 : WittSubspaceNs282.map (MvPolynomial.eval v) * MatrixLinearNs1262.map (MvPolynomial.eval v) = 1 :=
    Matrix.map_mul.symm.trans (by rw [h₂.1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [core_arithmetic_le_lem_4402] at e1
  refine finrank_submodule_le_lem_26 D U _ ((1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀) * WittSubspaceNs282.map (MvPolynomial.eval v)) (MatrixLinearNs1262.map (MvPolynomial.eval v) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) E
    (fun z hz => ?_) fun z hz h0 => ?_
  · rw [← mul_assoc]
    refine h3 _ (matrix_linear_mem_lem_1954 val_fld_3346 D hm hB h1 ?_ hz)
    rintro _ ⟨γ, hγ, rfl⟩
    have := h2 γ hγ
    have matrix_linear_eq_lem_9940 : ρ γ = γ.1.1 := (hg.1 γ v).2
    have matrix_linear_eq_lem_662 : ρ γ⁻¹ = γ.1⁻¹.1 := (hg.1 γ⁻¹ v).2
    show IsAbelianHeightsExistsPred94 𝔥 fun b => γ.1.1.map Int.cast * b * γ.1⁻¹.1.map Int.cast
    rw [← matrix_linear_eq_lem_9940, ← matrix_linear_eq_lem_662]
    exact this
  · rw [← mul_assoc, e1] at h0
    exact finrank_inj_card_eq_lem D (a2 b mvpoly_poly_eq_lem_1986).1.2 polynomial_rings_exists_lem_690 (e1 ▸ e2) hz h0

end PureShimura.ComplexAnalyticNs6
