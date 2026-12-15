module

public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432
import Proofs.MatrixLinear.MatrixLinearNs1650Zmod172

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

private def polyPrimeZmodDef (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem poly_prime_zmod_eq_lem (l : ℕ) : polyPrimeZmodDef p m (Polynomial.X ^ l) = convexMeasureDef_40 l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem poly_eq_of_zmod_lem (f : (ZMod (p ^ (m + 1)))[X]) :
    polyPrimeZmodDef p m (Polynomial.X * f) = core_arithmetic_eq_lem_22754 p m (· + 1) (polyPrimeZmodDef p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, poly_prime_zmod_eq_lem, matrix_linear_eq_lem_3402]

private def polyIdealPrimeDef (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem poly_ideal_prime_mem_lem : Polynomial.X - 1 ∈ polyIdealPrimeDef p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem poly_ideal_prime_mem_lem_2 : (p : (ZMod (p ^ (m + 1)))[X]) ∈ polyIdealPrimeDef p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem poly_prime_zmod_eq_zero_lem : Polynomial.X ^ p ^ m - 1 ∈ polyIdealPrimeDef p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one poly_ideal_prime_mem_lem_2 (SModEq.sub_mem.2 poly_ideal_prime_mem_lem) m)

omit [Fact p.Prime] in
private theorem ideal_zmod_eq_zero_lem {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ polyIdealPrimeDef p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (polyIdealPrimeDef p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [polyIdealPrimeDef, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem matrix_linear_mem_of_zmod_lem_10 (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ polyIdealPrimeDef p m ^ n) :
    ∃ G : CoreArithmeticNs3798 p m, X.ConvexMeasureNs1716 Nat.cast G ∧ polyPrimeZmodDef p m f ∈ G ∧ ∀ v ∈ G, (polyPrimeZmodDef p m).symm v ∈ polyIdealPrimeDef p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .abs_eq_lem_438 (polyPrimeZmodDef p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (core_arithmetic_eq_lem_22754 p m (· + 1) - LinearMap.id : IsSubmoduleIffPred42 p m →ₗ[_] _) (polyPrimeZmodDef p m g) =
        polyPrimeZmodDef p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, poly_eq_of_zmod_lem]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (polyPrimeZmodDef p m g) =
        polyPrimeZmodDef p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (polyIdealPrimeDef p m)] at hf
    conv at hf => enter [1, 1]; rw [polyIdealPrimeDef, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, h_step_hyp_41438, IsAbsExistsPred234⟩ := ih hy
    obtain ⟨G', hG', h_step_hyp_1026, h_step_hyp_25616⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (polyPrimeZmodDef p m).symm v ∈ polyIdealPrimeDef p m ^ n := fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
      exact map_add (polyPrimeZmodDef p m).symm u u' ▸ add_mem (IsAbsExistsPred234 u hu) (h_step_hyp_25616 u' hu')
    refine ⟨_, (hG.abs_eq_lem_14 hG').matrix_linear_eq_lem_192, ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left h_step_hyp_41438, rfl⟩ ⟨_, Submodule.mem_sup_right h_step_hyp_1026, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
      rw [← (polyPrimeZmodDef p m).apply_symm_apply u, ← (polyPrimeZmodDef p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (polyIdealPrimeDef p m)]
      exact add_mem (Ideal.mul_mem_mul poly_ideal_prime_mem_lem (sub u hu)) (Ideal.mul_mem_mul poly_ideal_prime_mem_lem_2 (sub u' hu'))

private theorem matrix_linear_ne_zero_lem_674 : X.ConvexMeasureNs1716 Nat.cast (coreArithmeticDef_62 (convexMeasureDef_40 (p ^ m) - convexMeasureDef_40 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (polyPrimeZmodDef p m).symm (convexMeasureDef_40 0) = 1 := by rw [← poly_prime_zmod_eq_lem, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (polyPrimeZmodDef p m).symm (convexMeasureDef_40 (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← poly_prime_zmod_eq_lem, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := matrix_linear_mem_of_zmod_lem_10 X (m + 1) poly_prime_zmod_eq_zero_lem
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.core_arithmetic_prop_lem_2 {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (supp_le_lem_14 (by simp)) (supp_le_lem_14 (by simp))⟩) fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨core_arithmetic_eq_lem_15176, hs⟩ := core_arithmetic_eq_lem_15176
  rw [IsSuppIffPred8, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := ideal_zmod_eq_zero_lem (sub _ core_arithmetic_eq_lem_15176)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem MatrixLinearNs850.matrix_linear_ne_zero_lem_622 {a : ℕ} {v : IsSubmoduleIffPred42 p m} (h : v a = 1) : X.MatrixLinearNs1816 (Finsupp.single a 1) (coreArithmeticDef_62 v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.MatrixLinearNs1816 (Finsupp.single (p ^ m) 1) (coreArithmeticDef_62 (convexMeasureDef_40 (p ^ m) - convexMeasureDef_40 0)) := by
    refine .matrix_linear_prop_of_matrix_det_lem_2 m ((matrix_linear_ne_zero_lem_674 X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact supp_le_lem_14 (by simp)
    · exact supp_le_lem_14 (by simp [hq.symm])
  let f : IsSubmoduleIffPred42 p m →ₗ[ZMod (p ^ (m + 1))] IsSubmoduleIffPred42 p m :=
    (Finsupp.lapply (p ^ m)).smulRight (convexMeasureDef_40 a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have h_step_hyp_29022 : ∀ u, f u = u (p ^ m) • convexMeasureDef_40 a - u 0 • v.erase a := fun _ => rfl
  have hf : MatrixLinearNs1280 f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [h_step_hyp_29022]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using supp_le_lem_14 (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine supp_iff_lem_20.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra coeff_ne_zero_of_val_lem
        exact hl' (by simp [hl, coeff_ne_zero_of_val_lem])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (convexMeasureDef_40 (p ^ m) - convexMeasureDef_40 0) = v := by
    rw [h_step_hyp_29022]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((ConvexMeasureNs1716.matrix_linear_eq_lem_11466 (Submodule.fg_span_singleton _) h₁).map hf).abs_le_lem_1374
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end PlacedTensorLiouville.MatrixLinearNs1650
