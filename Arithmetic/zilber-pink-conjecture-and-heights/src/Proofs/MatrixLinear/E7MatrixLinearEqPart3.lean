import Mathlib
import Proofs.ArtinGalois.E7PrimeCoprimeLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.PolynomialRingsNs606
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106)
open E (AlgClosureLoc10 CoreArithmeticNs1252 core_arithmetic_eq_lem_218)
open PureShimura.Lie (MatrixLinearNs34 matrix_linear_le_of_matrix_lem_2)
open Polynomial

section h_step_hyp_45560
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]

theorem matrix_linear_eq_lem_7142 (x y : IsPolynomialRingsEqPred490 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_zero_lem_880 (c : K) (x : IsPolynomialRingsEqPred490 n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sum_eq_zero_lem_84 : ad L K (0 : IsPolynomialRingsEqPred490 n K) = 0 := by simp [ad]

theorem sum_eq_lem_2364 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem sum_eq_lem_2450 (x y : IsPolynomialRingsEqPred490 n K) (k : Fin n) :
    matrix_linear_le_of_matrix_lem_2 L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [matrix_linear_le_of_matrix_lem_2, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum_eq_lem_1958 (x y : IsPolynomialRingsEqPred490 n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem matrix_eq_lem_2802 (c : K) (M : CoreArithmeticNs1920 n K) (v : IsPolynomialRingsEqPred490 n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_linear_eq_lem_4714 (x y : IsPolynomialRingsEqPred490 n K) :
    ad L K (matrix_linear_le_of_matrix_lem_2 L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (matrix_linear_le_of_matrix_lem_2 L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, sum_eq_lem_2450, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := sum_eq_lem_1958 L x y
  have matrix_linear_eq_lem_9940 : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [sum_eq_lem_1958, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, matrix_linear_eq_lem_9940, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, sum_eq_lem_2364]

theorem matrix_linear_eq_lem_11824 (x y v : IsPolynomialRingsEqPred490 n K) :
    ad L K x *ᵥ matrix_linear_le_of_matrix_lem_2 L K y v = matrix_linear_le_of_matrix_lem_2 L K (ad L K x *ᵥ y) v + matrix_linear_le_of_matrix_lem_2 L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (matrix_linear_eq_lem_4714 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [matrix_linear_le_of_matrix_lem_2] at h ⊢
  rw [h]; abel

theorem matrix_linear_eq_lem_4252 (x y v : IsPolynomialRingsEqPred490 n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (core_arithmetic_eq_lem_15176 : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ matrix_linear_le_of_matrix_lem_2 L K y v = (a + b) • matrix_linear_le_of_matrix_lem_2 L K y v := by
  rw [matrix_linear_eq_lem_11824, hy, core_arithmetic_eq_lem_15176]
  simp only [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_880, matrix_eq_lem_2802, Matrix.mulVec_smul, add_smul]

theorem matrix_eq_lem_1372 (y y' v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K (y + y') v = matrix_linear_le_of_matrix_lem_2 L K y v + matrix_linear_le_of_matrix_lem_2 L K y' v := by
  simp [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_7142, Matrix.add_mulVec]

theorem matrix_eq_lem_462 (y v v' : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K y (v + v') = matrix_linear_le_of_matrix_lem_2 L K y v + matrix_linear_le_of_matrix_lem_2 L K y v' := by
  simp [matrix_linear_le_of_matrix_lem_2, Matrix.mulVec_add]

theorem matrix_linear_eq_lem_6494 (c : K) (y v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K (c • y) v = c • matrix_linear_le_of_matrix_lem_2 L K y v := by
  simp [matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_zero_lem_880, matrix_eq_lem_2802]

theorem matrix_eq_zero_lem_54 (c : K) (y v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K y (c • v) = c • matrix_linear_le_of_matrix_lem_2 L K y v := by
  simp [matrix_linear_le_of_matrix_lem_2, Matrix.mulVec_smul]

theorem matrix_linear_eq_zero_lem_1470 (v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K 0 v = 0 := by simp [matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_84]
theorem matrix_linear_eq_zero_lem_1602 (v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K v 0 = 0 := by simp [matrix_linear_le_of_matrix_lem_2]

theorem matrix_linear_eq_lem_642 (y y' v : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K (y - y') v = matrix_linear_le_of_matrix_lem_2 L K y v - matrix_linear_le_of_matrix_lem_2 L K y' v := by
  have := matrix_eq_lem_1372 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem matrix_eq_lem_1430 (y v v' : IsPolynomialRingsEqPred490 n K) : matrix_linear_le_of_matrix_lem_2 L K y (v - v') = matrix_linear_le_of_matrix_lem_2 L K y v - matrix_linear_le_of_matrix_lem_2 L K y v' := by
  simp [matrix_linear_le_of_matrix_lem_2, Matrix.mulVec_sub]

theorem matrix_linear_eq_lem_5524 (c c' b : IsPolynomialRingsEqPred490 n K) :
    matrix_linear_le_of_matrix_lem_2 L K (matrix_linear_le_of_matrix_lem_2 L K c c') b = matrix_linear_le_of_matrix_lem_2 L K c (matrix_linear_le_of_matrix_lem_2 L K c' b) - matrix_linear_le_of_matrix_lem_2 L K c' (matrix_linear_le_of_matrix_lem_2 L K c b) := by
  have h := matrix_linear_eq_lem_4714 L c c'
  simp only [matrix_linear_le_of_matrix_lem_2] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end h_step_hyp_45560

section h_step_hyp_41642
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem matrix_linear_eq_lem_1292 {f : Module.End K V} {μ : K} {v : V} (core_arithmetic_eq_lem_15176 : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨core_arithmetic_eq_lem_15176, h0⟩)

theorem matrix_linear_mem_lem_946 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (core_arithmetic_eq_lem_15176 : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨core_arithmetic_eq_lem_15176, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem matrix_linear_prop_lem_846 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (matrix_linear_le_lem_250 : ∀ a b, P a → P b → P (a + b)) (h_le_hyp_352 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) h_le_hyp_352 h0 matrix_linear_le_lem_250
end h_step_hyp_41642

theorem matrix_linear_eq_lem_10926 {n : ℕ} {K : Type} [Field K] (M : CoreArithmeticNs1920 n K) (p : K[X]) (v : IsPolynomialRingsEqPred490 n K) :
    aeval M p *ᵥ v = aeval M.mulVecLin p v := by
  have h : (Matrix.toLinAlgEquiv' M : Module.End K (IsPolynomialRingsEqPred490 n K)) = M.mulVecLin :=
    LinearMap.ext fun w => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← h, Polynomial.aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]


section h_step_hyp_27850
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def matrixLinearDef_1344 (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def matrixLinearDef_676 (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (matrixLinearDef_1344 f) id μ

theorem matrix_linear_eq_lem_10314 (f : Module.End K V) {μ : K} (hμ : μ ∈ matrixLinearDef_1344 f) : (matrixLinearDef_676 f μ).eval μ = 1 := by
  show (Lagrange.basis (matrixLinearDef_1344 f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := matrixLinearDef_1344 f) (Set.injOn_id _) hμ

theorem matrix_linear_eq_zero_lem_162 (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ matrixLinearDef_1344 f) :
    (matrixLinearDef_676 f μ).eval ν = 0 := by
  show (Lagrange.basis (matrixLinearDef_1344 f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := matrixLinearDef_1344 f) h hν

theorem sum_mem_lem_956 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ matrixLinearDef_1344 f, aeval f (matrixLinearDef_676 f μ) v := by
  refine matrix_linear_prop_lem_846 hD (P := fun v => v = ∑ μ ∈ matrixLinearDef_1344 f, aeval f (matrixLinearDef_676 f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [matrix_linear_eq_lem_1292 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ matrixLinearDef_1344 f := matrix_linear_mem_lem_946 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [matrix_linear_eq_zero_lem_162 f hμ hν, zero_smul])
      (fun h => absurd hν h), matrix_linear_eq_lem_10314 f hν, one_smul]

theorem matrix_linear_mem_lem_2502 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (matrixLinearDef_676 f μ) v ∈ f.eigenspace μ := by
  refine matrix_linear_prop_lem_846 hD (P := fun v => aeval f (matrixLinearDef_676 f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [matrix_linear_eq_lem_1292 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [matrix_linear_eq_zero_lem_162 f hμν (matrix_linear_mem_lem_946 hw h0), zero_smul]; exact zero_mem _

theorem matrix_linear_mem_of_submodule_lem_48 {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem matrix_linear_exists_lem_558 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ matrixLinearDef_1344 f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (matrixLinearDef_676 f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [sum_mem_lem_956 hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (matrix_linear_mem_lem_2502 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end h_step_hyp_27850

theorem matrix_linear_ne_lem_122 (i : ℤ) : (1 / 2 : ℚ) ≠ i := by
  intro h
  have h2 : ((1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem matrix_linear_ne_lem_142 {K : Type} [Field K] [CharZero K] (μ : K) (hμ : ∀ i : ℤ, μ ≠ i) :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ i : ℤ, φ μ ≠ i := by
  obtain ⟨schemesCurvesDef_408, matrix_linear_le_lem_662⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  by_cases hq : ∃ q : ℚ, (q : K) = μ
  · obtain ⟨q, rfl⟩ := hq
    refine ⟨schemesCurvesDef_408, matrix_linear_le_lem_662, fun i hi => ?_⟩
    have h_mem_hyp_576 : schemesCurvesDef_408 (q : K) = q := by
      rw [← Rat.smul_one_eq_cast, map_smul, matrix_linear_le_lem_662, smul_eq_mul, mul_one]
    rw [h_mem_hyp_576] at hi
    exact hμ i (by rw [hi]; push_cast; rfl)
  · have mvpoly_poly_submodule_exists_lem_6 : μ ∉ Submodule.span ℚ {(1 : K)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact hq ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨ψ, h_step_hyp_23502, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem mvpoly_poly_submodule_exists_lem_6 inferInstance
    have h_step_hyp_23498 : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : K)}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hψ] at this; exact (Submodule.mem_bot ℚ).mp this
    refine ⟨schemesCurvesDef_408 + ((1 / 2 - schemesCurvesDef_408 μ) / ψ μ) • ψ, ?_, fun i => ?_⟩
    · simp [matrix_linear_le_lem_662, h_step_hyp_23498]
    · have : (schemesCurvesDef_408 + ((1 / 2 - schemesCurvesDef_408 μ) / ψ μ) • ψ) μ = 1 / 2 := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]; exact matrix_linear_ne_lem_122 i

theorem matrix_linear_prop_lem_400 {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ} (hN : 0 < N) :
    ∃ ζ : K, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic N K) (degree_cyclotomic_pos N K hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem prod_lt_lem_58 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (S : Finset K) :
    0 < ∏ μ ∈ S, (φ μ).den ∧ ∀ μ ∈ S, ((⌊((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ⌋ : ℤ) : ℚ) =
      ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ := by
  refine ⟨Finset.prod_pos fun μ _ => (φ μ).den_pos, fun μ hμ => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun ν => (φ ν).den) hμ
  have : ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ = ((m * (φ μ).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((φ μ).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((φ μ).den : ℚ), Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

section h_step_hyp_14348
attribute [local instance] Classical.propDecidable

theorem matrix_linear_iff_lem_874 {n : ℕ} {K : Type} [Field K] (M : CoreArithmeticNs1920 n K) (μ : K) (v : IsPolynomialRingsEqPred490 n K) :
    v ∈ Module.End.eigenspace M.mulVecLin μ ↔ M *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem matrix_eq_lem_1146 {n : ℕ} {K : Type} [Field K] {A B : CoreArithmeticNs1920 n K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h _

theorem matrix_linear_eq_lem_13428 : IsSeparableExistsPred2 := by
  intro n L K _ _ _ I h_step_hyp_12658 hI A x hxI hsep hadj hnot
  set M := ad L K x with hM
  set f : Module.End K (IsPolynomialRingsEqPred490 n K) := M.mulVecLin with hf
  have hsA : Module.End.IsSemisimple (A.mulVecLin : Module.End K (IsPolynomialRingsEqPred490 n K)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      (LinearMap.ext fun v => by rw [← matrix_linear_eq_lem_10926, minpoly.aeval]; simp)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj
  obtain ⟨q, polynomial_rings_eq_lem_1442⟩ := hadj
  have hq : aeval A q = M := polynomial_rings_eq_lem_1442
  have hfq : f = aeval A.mulVecLin q :=
    LinearMap.ext fun v => by rw [← matrix_linear_eq_lem_10926, hq, hf, Matrix.mulVecLin_apply]
  have hD : ⨆ μ, f.eigenspace μ = ⊤ := by
    rw [hfq]; exact (hsA.aeval q).iSup_eigenspace_eq_top
  have hIf : ∀ w ∈ I, f w ∈ I := by
    intro w hw
    have hw' : w ∈ matrix_linear_prop_lem_2132 L I := by rw [hI.1.2]; exact Submodule.mem_top
    simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap] at hw'
    exact hw' x hxI
  obtain ⟨w, hwI, h_step_hyp_35486⟩ := SetLike.not_le_iff_exists.mp hnot
  have h_step_hyp_61832 : w ∉ ⨆ i : ℤ, f.eigenspace (i : K) := h_step_hyp_35486
  obtain ⟨convexMeasureDef_642, h_step_hyp_27216, h_log_le_hyp_972, hw0⟩ := matrix_linear_exists_lem_558 hD h_step_hyp_61832
  set polynomial_rings_lt_lem_158 := aeval f (matrixLinearDef_676 f convexMeasureDef_642) w with h_step_hyp_47670
  have h_mem_hyp_3078 : polynomial_rings_lt_lem_158 ∈ I := matrix_linear_mem_of_submodule_lem_48 I hIf _ w hwI
  have h_step_hyp_63356 : polynomial_rings_lt_lem_158 ∈ f.eigenspace convexMeasureDef_642 := matrix_linear_mem_lem_2502 hD convexMeasureDef_642 w
  obtain ⟨φ, hφ1, h_step_hyp_53322⟩ := matrix_linear_ne_lem_142 convexMeasureDef_642 h_log_le_hyp_972
  obtain ⟨h_le_hyp_1950, hNe⟩ := prod_lt_lem_58 φ (matrixLinearDef_1344 f)
  set N := ∏ μ ∈ matrixLinearDef_1344 f, (φ μ).den with hN
  obtain ⟨ζ, hζ⟩ := matrix_linear_prop_lem_400 (K := K) h_le_hyp_1950
  have prop_fld_972 : ζ ≠ 0 := hζ.ne_zero h_le_hyp_1950.ne'
  let e : K → ℤ := fun μ => ⌊(N : ℚ) * φ μ⌋
  let c : K → K := fun μ => ζ ^ (e μ)
  have he : ∀ μ ∈ matrixLinearDef_1344 f, ((e μ : ℤ) : ℚ) = N * φ μ := hNe
  have polynomial_rings_mem_lem_264 : ∀ μ ν, μ ∈ matrixLinearDef_1344 f → ν ∈ matrixLinearDef_1344 f → μ + ν ∈ matrixLinearDef_1344 f → c (μ + ν) = c μ * c ν := by
    intro μ ν hμ hν hμν
    have : e (μ + ν) = e μ + e ν := by
      have h1 := he _ hμν; have h2 := he _ hμ; have h3 := he _ hν
      rw [map_add, mul_add, ← h2, ← h3] at h1
      exact_mod_cast h1
    simp only [c, this, zpow_add₀ prop_fld_972]
  have h_mem_hyp_3836 : ∀ μ ∈ matrixLinearDef_1344 f, c μ ^ N = 1 := by
    intro μ _
    simp only [c]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have h_step_hyp_36532 : ∀ i : ℤ, ((i : K)) ∈ matrixLinearDef_1344 f → c i = 1 := by
    intro i hi
    have h_eq_hyp_890 : φ (i : K) = i := by
      have : (i : K) = (i : ℚ) • (1 : K) := by rw [Rat.smul_one_eq_cast, Rat.cast_intCast]
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    have : e i = N * i := by
      have h1 := he _ hi
      rw [h_eq_hyp_890] at h1
      exact_mod_cast h1
    simp only [c, this]
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have h_step_hyp_47578 : c convexMeasureDef_642 ≠ 1 := by
    intro h1
    rw [hζ.zpow_eq_one_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    apply h_step_hyp_53322 k
    have h2 := he _ h_step_hyp_27216
    rw [hk] at h2
    push_cast at h2
    have val_fld_4070 : (N : ℚ) ≠ 0 := by exact_mod_cast h_le_hyp_1950.ne'
    exact (mul_left_cancel₀ val_fld_4070 h2).symm
  let p : K[X] := ∑ μ ∈ matrixLinearDef_1344 f, Polynomial.C (c μ) * matrixLinearDef_676 f μ
  have hp : ∀ μ ∈ matrixLinearDef_1344 f, p.eval μ = c μ := by
    intro μ hμ
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [matrix_linear_eq_zero_lem_162 f hν hμ, mul_zero])
      (fun h => absurd hμ h), matrix_linear_eq_lem_10314 f hμ, mul_one]
  set T : CoreArithmeticNs1920 n K := aeval M p with hT
  have h_val_lt_hyp_40 : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = p.eval μ • v := by
    intro μ v core_arithmetic_eq_lem_15176
    rw [hT, matrix_linear_eq_lem_10926]; exact matrix_linear_eq_lem_1292 core_arithmetic_eq_lem_15176 p
  have h_le_hyp_10528 : T ^ N = 1 := by
    refine matrix_eq_lem_1146 fun v => ?_
    rw [Matrix.one_mulVec]
    refine matrix_linear_prop_lem_846 hD (P := fun v => T ^ N *ᵥ v = v) (by simp) (fun a b ha hb => by
      rw [Matrix.mulVec_add, ha, hb]) (fun μ v core_arithmetic_eq_lem_15176 => ?_) v
    rw [hT, ← map_pow, matrix_linear_eq_lem_10926, matrix_linear_eq_lem_1292 core_arithmetic_eq_lem_15176, Polynomial.eval_pow]
    by_cases h0 : v = 0
    · simp [h0]
    rw [hp μ (matrix_linear_mem_lem_946 core_arithmetic_eq_lem_15176 h0), h_mem_hyp_3836 μ (matrix_linear_mem_lem_946 core_arithmetic_eq_lem_15176 h0), one_smul]
  have h_step_hyp_27094 : ∀ y v, T *ᵥ matrix_linear_le_of_matrix_lem_2 L K y v = matrix_linear_le_of_matrix_lem_2 L K (T *ᵥ y) (T *ᵥ v) := by
    intro y
    refine matrix_linear_prop_lem_846 hD (P := fun y => ∀ v, T *ᵥ matrix_linear_le_of_matrix_lem_2 L K y v = matrix_linear_le_of_matrix_lem_2 L K (T *ᵥ y) (T *ᵥ v))
      (fun v => by simp [matrix_linear_eq_zero_lem_1470]) (fun a b ha hb v => by
        rw [matrix_eq_lem_1372, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, matrix_eq_lem_1372]) ?_ y
    intro μ y hy v
    refine matrix_linear_prop_lem_846 hD (P := fun v => T *ᵥ matrix_linear_le_of_matrix_lem_2 L K y v = matrix_linear_le_of_matrix_lem_2 L K (T *ᵥ y) (T *ᵥ v))
      (by simp [matrix_linear_eq_zero_lem_1602]) (fun a b ha hb => by
        rw [matrix_eq_lem_462, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, matrix_eq_lem_462]) ?_ v
    intro ν v core_arithmetic_eq_lem_15176
    have h_step_hyp_47926 : matrix_linear_le_of_matrix_lem_2 L K y v ∈ f.eigenspace (μ + ν) := by
      rw [matrix_linear_iff_lem_874] at hy core_arithmetic_eq_lem_15176 ⊢
      exact matrix_linear_eq_lem_4252 L x y v μ ν hy core_arithmetic_eq_lem_15176
    rw [h_val_lt_hyp_40 _ _ h_step_hyp_47926, h_val_lt_hyp_40 _ _ hy, h_val_lt_hyp_40 _ _ core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_6494, matrix_eq_zero_lem_54, smul_smul]
    by_cases polynomial_rings_eq_lem_496 : matrix_linear_le_of_matrix_lem_2 L K y v = 0
    · simp [polynomial_rings_eq_lem_496]
    have hy0 : y ≠ 0 := fun h => polynomial_rings_eq_lem_496 (by rw [h, matrix_linear_eq_zero_lem_1470])
    have abs_sum_le_lem_246 : v ≠ 0 := fun h => polynomial_rings_eq_lem_496 (by rw [h, matrix_linear_eq_zero_lem_1602])
    have hμ := matrix_linear_mem_lem_946 hy hy0
    have hν := matrix_linear_mem_lem_946 core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
    have hμν := matrix_linear_mem_lem_946 h_step_hyp_47926 polynomial_rings_eq_lem_496
    rw [hp _ hμ, hp _ hν, hp _ hμν, polynomial_rings_mem_lem_264 μ ν hμ hν hμν, mul_comm]
  have h_mem_hyp_4104 : IsUnit T := IsUnit.of_pow_eq_one h_le_hyp_10528 h_le_hyp_1950.ne'
  have h_card_eq_hyp_70 : MatrixLinearNs34 L T := by
    refine ⟨h_mem_hyp_4104, fun y => matrix_eq_lem_1146 fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact h_step_hyp_27094 y v
  have hsplit : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = v ∨ ∃ u, v = T *ᵥ u - u := by
    intro μ v core_arithmetic_eq_lem_15176
    by_cases h1 : p.eval μ = 1
    · left; rw [h_val_lt_hyp_40 _ _ core_arithmetic_eq_lem_15176, h1, one_smul]
    · right
      refine ⟨(p.eval μ - 1)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, h_val_lt_hyp_40 _ _ core_arithmetic_eq_lem_15176, smul_smul, ← sub_smul]
      have : p.eval μ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [show (p.eval μ - 1)⁻¹ * p.eval μ - (p.eval μ - 1)⁻¹ = (p.eval μ - 1)⁻¹ * (p.eval μ - 1) by ring,
        inv_mul_cancel₀ this, one_smul]
  refine ⟨T, Polynomial.aeval_mem_adjoin_singleton K M, h_card_eq_hyp_70, isOfFinOrder_iff_pow_eq_one.mpr ⟨N, h_le_hyp_1950, h_le_hyp_10528⟩, ?_, ?_⟩
  · intro v core_arithmetic_eq_lem_15176
    refine Submodule.iSup_induction _ (motive := fun v => T *ᵥ v = v) core_arithmetic_eq_lem_15176 (fun i v core_arithmetic_eq_lem_15176 => ?_) (by simp)
      (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb])
    have hv' : v ∈ f.eigenspace (i : K) := core_arithmetic_eq_lem_15176
    rw [h_val_lt_hyp_40 _ _ hv']
    by_cases h0 : v = 0
    · simp [h0]
    have hi := matrix_linear_mem_lem_946 hv' h0
    rw [hp _ hi, h_step_hyp_36532 i hi, one_smul]
  · intro 𝔫 hsub hm
    let J : CoreArithmeticNs2466 n K := sInf {V : CoreArithmeticNs2466 n K | Lie.Sub L V ∧ ∀ v, T *ᵥ v - v ∈ V}
    have h_exists_hyp_54 : J ≤ 𝔫 := sInf_le ⟨hsub, hm⟩
    have h_step_hyp_51740 : ∀ v, T *ᵥ v - v ∈ J := fun v => Submodule.mem_sInf.mpr fun V hV => hV.2 v
    have h_subset_hyp_4 : Lie.Sub L J := by
      intro a ha b hb
      exact Submodule.mem_sInf.mpr fun V hV => hV.1 a (Submodule.mem_sInf.mp ha V hV) b (Submodule.mem_sInf.mp hb V hV)
    have hfix : ∀ b, T *ᵥ b = b → ∀ c' ∈ J, matrix_linear_le_of_matrix_lem_2 L K c' b ∈ J := by
      intro b hb
      let h_step_hyp_58242 : IsPolynomialRingsEqPred490 n K →ₗ[K] IsPolynomialRingsEqPred490 n K :=
        { toFun := fun c' => matrix_linear_le_of_matrix_lem_2 L K c' b
          map_add' := fun _ _ => matrix_eq_lem_1372 L _ _ _
          map_smul' := fun _ _ => matrix_linear_eq_lem_6494 L _ _ _ }
      let CoreArithmeticNs1070 : CoreArithmeticNs2466 n K := J ⊓ J.comap h_step_hyp_58242
      have h_le_hyp_4398 : J ≤ CoreArithmeticNs1070 := by
        refine sInf_le ⟨?_, fun v => ⟨h_step_hyp_51740 v, ?_⟩⟩
        · rintro a ⟨haJ, h_step_hyp_15194⟩ a' ⟨h_eq_hyp_1504, h_step_hyp_33828⟩
          refine ⟨h_subset_hyp_4 a haJ a' h_eq_hyp_1504, ?_⟩
          show matrix_linear_le_of_matrix_lem_2 L K (matrix_linear_le_of_matrix_lem_2 L K a a') b ∈ J
          rw [matrix_linear_eq_lem_5524]
          exact sub_mem (h_subset_hyp_4 a haJ _ h_step_hyp_33828) (h_subset_hyp_4 a' h_eq_hyp_1504 _ h_step_hyp_15194)
        · show matrix_linear_le_of_matrix_lem_2 L K (T *ᵥ v - v) b ∈ J
          rw [matrix_linear_eq_lem_642, ← hb, ← h_step_hyp_27094, hb]
          exact h_step_hyp_51740 _
      exact fun c' hc' => (h_le_hyp_4398 hc').2
    have core_arithmetic_eq_lem_7230 : ∀ z c', c' ∈ J → matrix_linear_le_of_matrix_lem_2 L K c' z ∈ J := by
      intro z
      refine matrix_linear_prop_lem_846 hD (P := fun z => ∀ c', c' ∈ J → matrix_linear_le_of_matrix_lem_2 L K c' z ∈ J)
        (fun c' _ => by rw [matrix_linear_eq_zero_lem_1602]; exact zero_mem _)
        (fun a b ha hb c' hc' => by rw [matrix_eq_lem_462]; exact add_mem (ha c' hc') (hb c' hc')) ?_ z
      intro μ z hz c' hc'
      rcases hsplit μ z hz with h | ⟨u, rfl⟩
      · exact hfix z h c' hc'
      · exact h_subset_hyp_4 c' hc' _ (h_step_hyp_51740 u)
    have h_step_hyp_29106 : matrix_linear_prop_lem_2132 L (J ⊓ I) = ⊤ := by
      refine eq_top_iff.mpr fun z _ => ?_
      simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro c' hc'
      refine ⟨core_arithmetic_eq_lem_7230 z c' hc'.1, ?_⟩
      have hz : z ∈ matrix_linear_prop_lem_2132 L I := by rw [hI.1.2]; exact Submodule.mem_top
      simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hz
      exact hz c' hc'.2
    have coeff_ne_zero_of_val_lem : J ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨polynomial_rings_lt_lem_158, ⟨?_, h_mem_hyp_3078⟩, hw0⟩
      rcases hsplit convexMeasureDef_642 polynomial_rings_lt_lem_158 h_step_hyp_63356 with h | ⟨u, hu⟩
      · exfalso
        rw [h_val_lt_hyp_40 _ _ h_step_hyp_63356, hp _ h_step_hyp_27216] at h
        have : (c convexMeasureDef_642 - 1) • polynomial_rings_lt_lem_158 = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact hw0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h_step_hyp_47578))
      · rw [hu]; exact h_step_hyp_51740 u
    exact le_trans (hI.2 ⟨coeff_ne_zero_of_val_lem, h_step_hyp_29106⟩ inf_le_right) (le_trans inf_le_left h_exists_hyp_54)
end h_step_hyp_14348

end PureShimura.E7
