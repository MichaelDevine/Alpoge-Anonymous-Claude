module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770GeometryCoreArithmeticNs2718
public import Proofs.WittSubspace.WittSubspaceNs714MatrixLinearEqPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.WittSubspaceNs714
open ConvexMeasureNs826 CoreArithmeticNs170 MvPolynomial

section schemesCurvesDef_280
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} (G : MatrixLinearNs1280 M ι)

theorem supp_sum_mem_lem_30 (t : M.toCoreArithmeticNs170.matrixLinearDef_1282) :
    t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

theorem polynomial_rings_exists_lem_398 {t : M.toCoreArithmeticNs170.matrixLinearDef_1282} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [supp_sum_mem_lem_30 G t]
  simp [h]

theorem polynomial_rings_exists_lem_464 {a b : M.toCoreArithmeticNs170.matrixLinearDef_1282} {h' h : ι} (coeff_ne_zero_of_val_lem : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h =
      ∑ k ∈ G.π.support, G.π h' * a * G.π k * (G.π k * b * G.π h) := by
    conv_lhs => rw [← mul_one a, ← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← G.idem k]
    simp only [mul_assoc]
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ coeff_ne_zero_of_val_lem)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem polynomial_rings_eq_lem_2798 {t : M.toCoreArithmeticNs170.matrixLinearDef_1282} {S S' : Set ι}
    (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.card_abs_prod_le_lem S = G.card_abs_prod_le_lem S' * t := by
  classical
  have key : ∀ (s : Set ι) i, G.card_abs_prod_le_lem (s ∩ {i}) = if i ∈ s then G.π i else 0 := by
    intro s i
    split_ifs with hi
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi), G.supp_eq_lem_60]
    · rw [Set.inter_singleton_eq_empty.2 hi]
      simp [MatrixLinearNs1280.card_abs_prod_le_lem, Finsupp.sum]
  refine sub_eq_zero.1 (polynomial_rings_exists_lem_398 G fun i' i => ?_)
  have e1 : G.card_abs_prod_le_lem S * G.π i = if i ∈ S then G.π i else 0 := by
    rw [← G.supp_eq_lem_60 i, G.matrix_linear_lt_lem_34, key, G.supp_eq_lem_60]
  have e2 : G.π i' * G.card_abs_prod_le_lem S' = if i' ∈ S' then G.π i' else 0 := by
    rw [← G.supp_eq_lem_60 i', G.matrix_linear_lt_lem_34, Set.inter_comm, key, G.supp_eq_lem_60]
  have e : G.π i' * (t * G.card_abs_prod_le_lem S - G.card_abs_prod_le_lem S' * t) * G.π i =
      G.π i' * t * (G.card_abs_prod_le_lem S * G.π i) - G.π i' * G.card_abs_prod_le_lem S' * t * G.π i := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have := hS i' i
  rw [e, e1, e2]
  split_ifs <;> simp_all
end schemesCurvesDef_280

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : ConvexMeasureNs826.{0} (CoreArithmeticNs2718 p)} {c : ℕ}
  (w : CoreArithmeticNs106 M j c)

abbrev core_arithmetic_prop_lem_2 (l r : M.toCoreArithmeticNs170.matrixLinearDef_1282) : M.toCoreArithmeticNs170.matrixLinearDef_1282 →ₗ[CoreArithmeticNs2718 p] M.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  LinearMap.mulRight (CoreArithmeticNs2718 p) r ∘ₗ LinearMap.mulLeft (CoreArithmeticNs2718 p) l

theorem polynomial_rings_ne_zero_lem_460 (l r a : M.toCoreArithmeticNs170.matrixLinearDef_1282) : core_arithmetic_prop_lem_2 l r a = l * a * r := rfl

theorem polynomial_rings_le_lem_1082 {ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)} {h h' : B → ℕ}
    (coeff_ne_zero_of_val_lem : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  refine coeff_ne_zero_of_val_lem ?_
  rw [show (w.U ε)⁻¹.1 = polynomial_rings_eq_lem_1228 ε w.artin_galois_eq_zero_lem_818 from w.inv_eq ε, ← polynomial_rings_ne_zero_lem_460, ← Submodule.mem_bot (CoreArithmeticNs2718 p)]
  refine witt_subspace_mem_of_submodule_lem_12 _ (fun I => ?_) ε
  rw [Submodule.mem_bot, polynomial_rings_ne_zero_lem_460]
  by_contra hI
  have := w.hom I h h' (Or.inr hI) β
  have hp : 0 < p ^ j β := pow_pos (Fact.out : p.Prime).pos _
  nlinarith [not_le.1 hlt]

def suppSumDef (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) :
    WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j) →₀ M.toCoreArithmeticNs170.matrixLinearDef_1282 :=
  ∑ a ∈ w.artin_galois_eq_zero_lem_818.support, ∑ b ∈ w.co.support,
    shift p a (monomial (b + I) (1 : CoreArithmeticNs2718 p)) (w.artin_galois_eq_zero_lem_818 a * w.co b)

theorem polynomial_rings_eq_lem_5780 (I : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) (ξ ε : WittSubspaceNs1048.ArtinGaloisNs1088 p B (CoreArithmeticNs2718 p)) :
    polynomial_rings_eq_lem_1228 ξ (polynomial_rings_eq_lem_1228 ε (suppSumDef w I)) = matrix_linear_eq_lem_120 (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [suppSumDef, map_sum, witt_subspace_eq_lem_1656, matrix_linear_eq_lem_120, coreArithmeticDef_584, WittSubspaceNs1048.val, Finsupp.sum, Finset.sum_mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, smul_smul,
    show monomial (b + I) (1 : CoreArithmeticNs2718 p) = monomial b 1 * monomial I 1 by rw [monomial_mul, one_mul],
    map_mul]
  ring_nf

theorem polynomial_rings_eq_lem_848 {I J I' : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)} {h h' : B → ℕ}
    (coeff_ne_zero_of_val_lem : w.G.π h' * suppSumDef w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittSubspaceNs1048.absDef_436 p I β =
      h β * p ^ j β + WittSubspaceNs1048.absDef_436 p I' β + WittSubspaceNs1048.absDef_436 p J β := by
  simp only [suppSumDef, Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul] at coeff_ne_zero_of_val_lem
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hs : shift p a (monomial (b + I) (1 : CoreArithmeticNs2718 p)) (w.artin_galois_eq_zero_lem_818 a * w.co b) J I' ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hb
    exact hb rfl
  have e := congrFun (witt_subspace_eq_lem_784 hs) β
  rw [witt_subspace_eq_lem_1726] at e
  simp only [Pi.add_apply] at e
  rw [coeff_eq_lem_938, mul_smul_comm, smul_mul_assoc] at hb
  obtain ⟨k, h1, h2⟩ := polynomial_rings_exists_lem_464 w.G (right_ne_zero_of_smul hb)
  have := w.hom a k h' (Or.inr h1) β
  have := w.hom b h k (Or.inl h2) β
  linarith

theorem polynomial_rings_eq_zero_lem_378 {I I' : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)} {β : B}
    (hI : WittSubspaceNs1048.absDef_436 p I β + c * p ^ j β < WittSubspaceNs1048.absDef_436 p I' β)
    (J : WittSubspaceNs1048.CombinatoricsGraphNs4 (convexMeasureDef_112 j)) : suppSumDef w I J I' = 0 := by
  have key : ∀ ε, (polynomial_rings_eq_lem_1228 ε (suppSumDef w I)) I' = 0 := fun ε => by
    refine (Units.mul_right_eq_zero (w.U ε)⁻¹).1 (polynomial_rings_exists_lem_398 w.G fun h' h => ?_)
    by_cases hc : h β + c < h' β
    · refine witt_subspace_eq_zero_lem_10 (p := p)
        (core_arithmetic_prop_lem_2 (w.G.π h') (w.G.π h) ∘ₗ .mulLeft (CoreArithmeticNs2718 p) (w.U ε)⁻¹.1) (fun ξ => ?_) I'
      show w.G.π h' * (_ * polynomial_rings_eq_lem_1228 ξ _) * w.G.π h = 0
      rw [polynomial_rings_eq_lem_5780, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, ← mul_assoc,
        w.IsAbsPropPred42 ξ ε h h' β hc, smul_zero]
    · refine (Submodule.mem_bot _).1 (witt_subspace_mem_of_submodule_lem_12 (core_arithmetic_prop_lem_2 (w.G.π h') (w.G.π h) ∘ₗ
        .mulLeft (CoreArithmeticNs2718 p) (w.U ε)⁻¹.1 ∘ₗ Finsupp.lapply I') (fun J' => ?_) ε)
      refine (Submodule.mem_bot _).2 (by_contra fun coeff_ne_zero_of_val_lem => ?_)
      obtain ⟨k, h1, h2⟩ := polynomial_rings_exists_lem_464 w.G coeff_ne_zero_of_val_lem
      have e1 := Nat.mul_le_mul_right (p ^ j β) (polynomial_rings_le_lem_1082 w h1 β)
      have e2 := Nat.mul_le_mul_right (p ^ j β) (not_lt.1 hc)
      have := polynomial_rings_eq_lem_848 w h2 β
      rw [add_mul] at e2
      linarith
  exact witt_subspace_eq_zero_lem_10 (p := p) (Finsupp.lapply (R := CoreArithmeticNs2718 p) I') key J

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.WittSubspaceNs714
