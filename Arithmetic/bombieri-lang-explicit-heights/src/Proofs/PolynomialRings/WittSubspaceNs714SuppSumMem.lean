module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770GeometryCoreArithmeticNs2718
public import Proofs.WittSubspace.WittSubspaceNs714MatrixLinearEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.WittSubspaceNs714
open ConvexMeasureNs826 CoreArithmeticNs170 MvPolynomial

section schemesCurvesDef_280
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} (G : MatrixLinearNs1280 M ι)

theorem supp_sum_mem_lem_30 (t : M.toCoreArithmeticNs170.matrixLinearDef_1282) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem polynomial_rings_exists_lem_398 {t : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [supp_sum_mem_lem_30 G t]
  simp only [h, Finset.sum_const_zero]

theorem polynomial_rings_exists_lem_464 {a b : M.toCoreArithmeticNs170.matrixLinearDef_1282} {h' h : ι} (coeff_ne_zero_of_val_lem : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at coeff_ne_zero_of_val_lem
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem polynomial_rings_eq_lem_2798 {t : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.card_abs_prod_le_lem S = G.card_abs_prod_le_lem S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.card_abs_prod_le_lem S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.card_abs_prod_le_lem S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end schemesCurvesDef_280

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ}
  (w : CoreArithmeticNs106 M j c)

abbrev core_arithmetic_prop_lem_2 (l r : M.toCoreArithmeticNs170.matrixLinearDef_1282) : M.toCoreArithmeticNs170.matrixLinearDef_1282 →ₗ[CoreArithmeticNs2718 p] M.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  LinearMap.mulRight (CoreArithmeticNs2718 p) r ∘ₗ LinearMap.mulLeft (CoreArithmeticNs2718 p) l

theorem polynomial_rings_ne_zero_lem_460 (l r a : M.toCoreArithmeticNs170.matrixLinearDef_1282) : core_arithmetic_prop_lem_2 l r a = l * a * r := rfl

theorem polynomial_rings_le_lem_1082 {ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)} {h h' : B → ℕ} (coeff_ne_zero_of_val_lem : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at coeff_ne_zero_of_val_lem
  refine coeff_ne_zero_of_val_lem (witt_subspace_mem_of_submodule_lem_12 (N := ⊥) (core_arithmetic_prop_lem_2 (w.G.π h') (w.G.π h)) (x := w.artin_galois_eq_zero_lem_818) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def suppSumDef (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  ∑ a ∈ w.artin_galois_eq_zero_lem_818.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : CoreArithmeticNs2718 p)) (w.artin_galois_eq_zero_lem_818 a * w.co b)

theorem polynomial_rings_eq_lem_5780 (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    polynomial_rings_eq_lem_1228 ξ (polynomial_rings_eq_lem_1228 ε (suppSumDef w I)) = matrix_linear_eq_lem_120 (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [suppSumDef, map_sum, witt_subspace_eq_lem_1656, coreArithmeticDef_584, WittSubspaceNs1048.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 p) (convexMeasureDef_112 j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem polynomial_rings_eq_lem_848 {I J I' : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)} {h h' : B → ℕ} (coeff_ne_zero_of_val_lem : w.G.π h' * suppSumDef w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittSubspaceNs1048.absDef_436 p I β = h β * p ^ j β + WittSubspaceNs1048.absDef_436 p I' β + WittSubspaceNs1048.absDef_436 p J β := by
  simp only [suppSumDef, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at coeff_ne_zero_of_val_lem
  obtain ⟨a, -, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  obtain ⟨b, -, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  have e := congrFun (witt_subspace_eq_lem_784 fun h0 => coeff_ne_zero_of_val_lem (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.artin_galois_eq_zero_lem_818 a * w.co b) * w.G.π h ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by
    rw [coeff_eq_lem_938, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := polynomial_rings_exists_lem_464 w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [witt_subspace_eq_lem_1726, Pi.add_apply] at e
  omega

theorem polynomial_rings_eq_zero_lem_378 {I I' : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)} {β : B} (hI : WittSubspaceNs1048.absDef_436 p I β + c * p ^ j β < WittSubspaceNs1048.absDef_436 p I' β)
    (J : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) : suppSumDef w I J I' = 0 := by
  refine witt_subspace_eq_zero_lem_10 (p := p) (Finsupp.lapply (R := CoreArithmeticNs2718 p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * polynomial_rings_eq_lem_1228 ε (suppSumDef w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine polynomial_rings_exists_lem_398 w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine witt_subspace_eq_zero_lem_10 (p := p) (core_arithmetic_prop_lem_2 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.IsAbsPropPred42 ξ ε h h' β hc
    rw [polynomial_rings_eq_lem_5780, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [polynomial_rings_ne_zero_lem_460, Units.val_mul, mul_assoc] using e
  ·
    refine witt_subspace_mem_of_submodule_lem_12 (N := ⊥) (core_arithmetic_prop_lem_2 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra coeff_ne_zero_of_val_lem
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * suppSumDef w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := polynomial_rings_exists_lem_464 w.G hne'
    have e := polynomial_rings_eq_lem_848 w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((polynomial_rings_le_lem_1082 w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.WittSubspaceNs714
