import Proofs.CombinatoricsGraph.CoreArithmeticNs2084CardLeMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs3602CardEq462

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44.CoreArithmeticNs2084
open Set MatrixLinearNs2372.F CoreArithmeticNs192.PolynomialRingsNs1144 MatrixLinearNs2372.CoreArithmeticNs3602
open MvPolynomial (C eval isHomogeneous_X isHomogeneous_C_mul_X)

variable {A κ B : Type} {Y V : Set A} {θ : A → κ → ℂ} {c δ w : ℕ}
theorem abs_sum_le_of_matrix_det_lem (h : FewOptimal θ c V) (f : A → B) (k : ∀ p ∈ V, ∀ q ∈ V, MatrixLinearNs2372.ConvexMeasureNs1122 (θ p) (θ q) → f p = f q) : (f '' V).encard ≤ c := by
  obtain ⟨s, l, b⟩ := exists_subset_bijOn V f
  rw [← b.image_eq, b.injOn.encard_image]
  by_contra n
  obtain ⟨t, u, e⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 n))
  lift t to Finset A using finite_of_encard_eq_coe (k := c + 1) e
  have := h t (u.trans l) fun p a q d r => b.injOn (u a) (u d) (k p (l (u a)) q (l (u d)) r)
  rw [encard_coe_eq_coe_finsetCard] at e
  norm_cast at e; omega
theorem convex_measure_eq_lem_120 (ne : ∀ x ∈ Y, θ x ≠ 0) (h : CutOutInWeight Y θ δ V) (c₀ : κ) (j : Fin w → κ) (t : Fin w → ℂ) :
    CutOutInWeight Y θ (δ + 1) {x ∈ V | ∀ i, θ x (j i) = t i * θ x c₀} := by
  obtain ⟨T, h, rfl⟩ := h
  refine ⟨{Q | ∃ o, (∃ P ∈ T, Q = P * .X o) ∨ ∃ i, Q = .X o ^ δ * (.X (j i) - C (t i) * .X c₀)}, ?_, Subset.antisymm ?_ fun x ⟨m, u⟩ => ?_⟩
  · rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [(h P m).mul (isHomogeneous_X ℂ o), (MvPolynomial.isHomogeneous_X_pow o δ).mul ((isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _))]
  · rintro x ⟨⟨m, u⟩, v⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨o, ⟨P, m, rfl⟩ | ⟨i, rfl⟩⟩
    exacts [by simp [u P m], by simp [v i]]
  obtain ⟨o, (z : θ x o ≠ 0)⟩ := Function.ne_iff.1 (ne x m)
  exact ⟨⟨m, fun P k => by simpa [z] using u _ ⟨o, .inl ⟨P, k, rfl⟩⟩⟩, fun i => by simpa [z, sub_eq_zero] using u _ ⟨o, .inr ⟨i, rfl⟩⟩⟩

theorem diff_on_diff_eq_lem_22 : IsPolynomialRingsEqPred752 := fun aut matrix_linear_eq_zero_lem_306 n1 tensorKronecker linear_recurrence_eq_lem_320 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_eq_lem_10522 A κ _ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨Fintype.card (Σ w : Fin (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) X + 1), κ × (Fin w → κ)) * c, fun V v => ?_⟩
  obtain ⟨-, -, -, mvpolyPolyDef_182, N⟩ := n1 A X (polynomial_rings_iff_lem_218 θ) (tensorKronecker A κ X θ 𝒯 M).1
  have IsNormLePred22 : MatrixLinearNs2372.F.Closed2 X (polynomial_rings_iff_lem_218 θ) V := let ⟨T, a, e⟩ := v; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((linear_recurrence_eq_lem_320 A κ X θ).1 V IsNormLePred22).1
  obtain ⟨K, IsNormNormLePred, matrixLinearDef_800, h_step_hyp_15432, sumDef_80⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := card_eq_lem_462 (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, core_arithmetic_prop_lem_3812 _, core_arithmetic_prop_lem_2574 _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ IsMvpolyPolyCoeffExistsPred32 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => sumDef_80 (b m), d⟩
  obtain ⟨-, a3, polynomial_rings_eq_lem_3516⟩ := core_arithmetic_ne_zero_lem_70 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ M S
  have polynomial_rings_eq_lem_4406 := (p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K matrixLinearDef_800
  have artin_galois_le_lem_818 : ∀ p ∈ X, p ∈ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  choose t ht using (aut K IsNormNormLePred).2
  refine card_le_of_mvpoly_poly_lem_20 (S := fun i => MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K '' {p ∈ {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} |
    ¬ MatrixLinearNs2372.F.CoreArithmeticNs78 X θ sp {x ∈ V | ∀ l, θ x (i.2.2 l) = t i.1 l * θ x i.2.1} p}) (fun i => abs_sum_le_of_matrix_det_lem (h _ (convex_measure_eq_lem_120 M.ne v _ _ _)) _ fun p a q b r =>
      (((polynomial_rings_eq_lem_3516 (.refl ℂ) rfl).2 p q ⟨core_arithmetic_subset_lem_24 IsNormLePred22 a.1.1, core_arithmetic_subset_lem_24 IsNormLePred22 b.1.1, r⟩).2 K fun _ _ => rfl).1.symm) fun W w => ?_
  obtain ⟨p, m, l⟩ := (p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 IsNormNormLePred)
  have polynomialRingsDef_452 := core_arithmetic_subset_lem_24 w.1.1 m
  have lw : MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K p = W := by_contra fun n => by
    have lt : W ⊂ MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (polynomial_rings_eq_lem_4406 p polynomialRingsDef_452).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (polynomial_rings_eq_lem_4406 p polynomialRingsDef_452).1 lt
    rw [(a3 K matrixLinearDef_800 p polynomialRingsDef_452).2 W m l, (a3 K matrixLinearDef_800 p polynomialRingsDef_452).2 _ (artin_galois_le_lem_818 p polynomialRingsDef_452) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p polynomialRingsDef_452)
  obtain ⟨j, hj⟩ := (((polynomial_rings_eq_lem_4406 p polynomialRingsDef_452).2 c₀ c0).2 (MatrixLinearNs2372.F.dim X (polynomial_rings_iff_lem_218 θ) W)).1 (by rw [lw])
  obtain ⟨σ, h_step_hyp_17352, h_step_hyp_51486⟩ := (matrix_linear_eq_zero_lem_306 K IsNormNormLePred).1 _ _ _ hj (ht _)
  obtain ⟨q, val_lt_lem_128, -⟩ := S.galois_mem_lem_4 σ (h_step_hyp_17352 ζ h_step_hyp_15432) p polynomialRingsDef_452
  obtain ⟨a, a0, pr⟩ := val_lt_lem_128.2.2
  have hθ : ∀ c, θ q c = a * σ (θ p c) := fun c => by simpa using congrFun pr c
  have c1 : θ q c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero a0 ((map_ne_zero σ).2 c0)
  have convexMeasureDef_126 : ∀ i, MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ q (j i) = t _ i := fun i => Eq.trans (by
    simp only [Function.comp, MatrixLinearNs2372.F.linear_recurrence_le_lem, hθ, map_div₀]; exact mul_div_mul_left _ _ a0) (h_step_hyp_51486 i)
  obtain rfl : MatrixLinearNs2372.F.core_arithmetic_eq_lem_236 X θ K q = W := (((polynomial_rings_eq_lem_3516 σ (h_step_hyp_17352 ζ h_step_hyp_15432)).2 p q val_lt_lem_128).2 K h_step_hyp_17352).1.trans lw
  have IsAbsExistsPred342 := matrix_linear_eq_lem_10522 A κ X θ 𝒯 PolynomialRingsNs272 sp CoreArithmeticNs2664 ζ M S K IsNormNormLePred matrixLinearDef_800 V ⟨T, hT, e⟩ q val_lt_lem_128.2.1 w c₀ j c1 ((funext convexMeasureDef_126 : MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ q ∘ j = _) ▸ ht _)
  simp only [convexMeasureDef_126] at IsAbsExistsPred342
  exact ⟨⟨⟨_, Nat.lt_succ_of_le (mvpolyPolyDef_182 _ X (core_arithmetic_subset_lem_24 w.1.1))⟩, c₀, j⟩, q, ⟨⟨w.2.1 (artin_galois_le_lem_818 q val_lt_lem_128.2.1), fun i =>
    convexMeasureDef_126 i ▸ (div_mul_cancel₀ _ c1).symm⟩, IsAbsExistsPred342⟩, rfl⟩

end PureShimura.MatrixLinearNs44.CoreArithmeticNs2084
