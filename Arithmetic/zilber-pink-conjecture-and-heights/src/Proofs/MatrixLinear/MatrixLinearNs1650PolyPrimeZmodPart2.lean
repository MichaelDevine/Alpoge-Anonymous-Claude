module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432Part2
import Proofs.MatrixLinear.MatrixLinearNs1650Zmod172Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

private def polyPrimeZmodDef (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
  (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem poly_prime_zmod_eq_lem (l : ℕ) : polyPrimeZmodDef p m (Polynomial.X ^ l) = convexMeasureDef_40 l := by
  simpa [polyPrimeZmodDef, X_pow_eq_monomial] using (basisMonomials (ZMod (p ^ (m + 1)))).repr_self l

omit [Fact p.Prime] in
private theorem poly_eq_of_zmod_lem (f : (ZMod (p ^ (m + 1)))[X]) :
    polyPrimeZmodDef p m (Polynomial.X * f) = core_arithmetic_eq_lem_22754 p m (· + 1) (polyPrimeZmodDef p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, poly_prime_zmod_eq_lem, poly_prime_zmod_eq_lem, map_smul, matrix_linear_eq_lem_3402]

private def polyIdealPrimeDef (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem poly_ideal_prime_mem_lem : Polynomial.X - 1 ∈ polyIdealPrimeDef p m :=
  Ideal.subset_span (Set.mem_insert _ _)

omit [Fact p.Prime] in
private theorem poly_ideal_prime_mem_lem_2 : (p : (ZMod (p ^ (m + 1)))[X]) ∈ polyIdealPrimeDef p m :=
  Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

omit [Fact p.Prime] in
private theorem poly_prime_zmod_eq_zero_lem : Polynomial.X ^ p ^ m - 1 ∈ polyIdealPrimeDef p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 ((SModEq.sub_mem.2 poly_ideal_prime_mem_lem).pow_pow_add_one poly_ideal_prime_mem_lem_2 m)

omit [Fact p.Prime] in
private theorem ideal_zmod_eq_zero_lem {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ polyIdealPrimeDef p m ^ (m + 1)) :
    f.eval 1 = 0 := by
  have key : (polyIdealPrimeDef p m).map (Polynomial.evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [polyIdealPrimeDef, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with rfl | rfl <;> simp [Ideal.mem_span_singleton_self]
  have h' := Ideal.pow_right_mono key (m + 1)
    (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self,
    Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h'

private theorem matrix_linear_mem_of_zmod_lem_10 (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ polyIdealPrimeDef p m ^ n) :
    ∃ G : CoreArithmeticNs3798 p m, X.ConvexMeasureNs1716 Nat.cast G ∧ polyPrimeZmodDef p m f ∈ G ∧
      ∀ v ∈ G, (polyPrimeZmodDef p m).symm v ∈ polyIdealPrimeDef p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨IsSuppIffPred8 p m (polyPrimeZmodDef p m f).support, MatrixLinearNs850.ConvexMeasureNs1716.abs_eq_lem_438 _, Finsupp.mem_supported_support _ _,
      fun _ _ => by simp⟩
  | succ n ih =>
    rw [pow_succ' (polyIdealPrimeDef p m) n] at hf
    nth_rw 1 [polyIdealPrimeDef] at hf
    rw [Ideal.span_insert, Ideal.sup_mul, Submodule.mem_sup] at hf
    obtain ⟨_, hy₀, _, hz₀, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy₀
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz₀
    obtain ⟨G, hG, h_mem_hyp_4320, h_step_hyp_25874⟩ := ih hy
    obtain ⟨G', hG', h_step_hyp_24340, h_step_hyp_34142⟩ := ih hz
    have h_step_hyp_40434 : ∀ u ∈ G ⊔ G', (polyPrimeZmodDef p m).symm u ∈ polyIdealPrimeDef p m ^ n := fun u hu => by
      obtain ⟨g, hg, g', hg', rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add]
      exact add_mem (h_step_hyp_25874 g hg) (h_step_hyp_34142 g' hg')
    have e₁ : ∀ s, polyPrimeZmodDef p m ((Polynomial.X - 1) * s) =
        (core_arithmetic_eq_lem_22754 p m (· + 1) - LinearMap.id : IsSubmoduleIffPred42 p m →ₗ[_] _) (polyPrimeZmodDef p m s) := by
      simp [sub_mul, poly_eq_of_zmod_lem]
    have e₂ : ∀ s, polyPrimeZmodDef p m ((p : (ZMod (p ^ (m + 1)))[X]) * s) =
        ((p : ZMod (p ^ (m + 1))) • LinearMap.id : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] _)
          (polyPrimeZmodDef p m s) := by
      simp [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
    refine ⟨_, (hG.abs_eq_lem_14 hG').matrix_linear_eq_lem_192, ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · rw [map_add, e₁, e₂]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (Submodule.mem_sup_left h_mem_hyp_4320))
        (Submodule.mem_map_of_mem (Submodule.mem_sup_right h_step_hyp_24340))
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
      rw [pow_succ' (polyIdealPrimeDef p m) n, map_add]
      refine add_mem ?_ ?_
      · rw [← (polyPrimeZmodDef p m).apply_symm_apply u, ← e₁, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul poly_ideal_prime_mem_lem (h_step_hyp_40434 u hu)
      · rw [← (polyPrimeZmodDef p m).apply_symm_apply u', ← e₂, LinearEquiv.symm_apply_apply]
        exact Ideal.mul_mem_mul poly_ideal_prime_mem_lem_2 (h_step_hyp_40434 u' hu')

private theorem matrix_linear_ne_zero_lem_674 : X.ConvexMeasureNs1716 Nat.cast (coreArithmeticDef_62 (convexMeasureDef_40 (p ^ m) - convexMeasureDef_40 0)) := by
  obtain ⟨G, hG, hf, core_arithmetic_eq_lem_15176⟩ := matrix_linear_mem_of_zmod_lem_10 X (m + 1) poly_prime_zmod_eq_zero_lem
  have IsMatrixSumEqPred2 : ∀ l, (polyPrimeZmodDef p m).symm (convexMeasureDef_40 l) = Polynomial.X ^ l := fun l =>
    (polyPrimeZmodDef p m).symm_apply_eq.2 (poly_prime_zmod_eq_lem l).symm
  convert hG.core_arithmetic_prop_lem_2 {p ^ m, 0} using 1
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨?_, ?_⟩)
    fun v ⟨h_step_hyp_7080, h_mem_hyp_2832⟩ => ?_
  · rwa [map_sub, poly_prime_zmod_eq_lem, ← pow_zero Polynomial.X, poly_prime_zmod_eq_lem] at hf
  · exact sub_mem (supp_le_lem_14 (by simp)) (supp_le_lem_14 (by simp))
  rw [SetLike.mem_coe, IsSuppIffPred8, Finsupp.supported_eq_span_single, Set.image_pair] at h_mem_hyp_2832
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h_mem_hyp_2832
  have h0 := ideal_zmod_eq_zero_lem (core_arithmetic_eq_lem_15176 _ h_step_hyp_7080)
  simp only [map_add, map_smul, IsMatrixSumEqPred2, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_pow, pow_zero, smul_eq_mul, mul_one] at h0
  obtain rfl : d = -c := by linear_combination h0
  exact Submodule.mem_span_singleton.2 ⟨c, by rw [smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem MatrixLinearNs850.matrix_linear_ne_zero_lem_622 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (h : v a = 1) : X.MatrixLinearNs1816 (Finsupp.single a 1) (coreArithmeticDef_62 v) := by
  refine MatrixLinearNs850.MatrixLinearNs1816.matrix_linear_prop_of_matrix_det_lem_2 m ?_
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp
  let f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
    (Finsupp.lapply (p ^ m)).smulRight (convexMeasureDef_40 a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have hf : MatrixLinearNs1280 f Nat.cast ((p ^ m : ℤ) • Finsupp.single a (1 : ℤ) : ℕ →₀ ℤ) := by
    refine fun l => supp_iff_lem_20.2 fun l' hl' => ?_
    by_cases ha : l' = a <;> by_cases h1 : l = p ^ m <;> by_cases h0 : l = 0 <;>
      simp_all [f, Finsupp.single_apply, eq_comm]
  have e : (coreArithmeticDef_62 (convexMeasureDef_40 (p ^ m) - convexMeasureDef_40 0)).map f = coreArithmeticDef_62 v := by
    rw [Submodule.map_span, Set.image_singleton]
    congr 2
    simpa [f, hq, Ne.symm hq, h] using Finsupp.single_add_erase a v
  exact e ▸ ((matrix_linear_ne_zero_lem_674 X).map hf).abs_le_lem_1374

end PlacedTensorLiouville.MatrixLinearNs1650
