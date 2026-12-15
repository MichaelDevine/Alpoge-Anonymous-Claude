import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_7526 : IsMatrixLinearEqPred1566 := by
  intro hO h_step_hyp_26658 h_step_hyp_27950 h_step_hyp_42452 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G A w w' M₁ M₂ N₁ N₂ h1 h2 h3 h4
  have := hx.closed
  obtain ⟨⟨o, h_step_hyp_30152⟩, ⟨o', h_le_hyp_14824⟩⟩ := hO 2
  obtain ⟨f1, h_step_hyp_56264, h_step_hyp_62286⟩ := Submodule.exists_le_ker_of_notMem h2.1
  obtain ⟨linear_recurrence_eq_lem_96, h_step_hyp_54898, h_step_hyp_38634⟩ := Submodule.exists_le_ker_of_notMem h1.1
  have h_mem_hyp_174 : ∀ a ∈ A, f1 a = 0 := fun a ha => h_step_hyp_62286 (Submodule.mem_sup_left ha)
  have h_step_hyp_58602 : f1 w = 0 := h_step_hyp_62286 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h_mem_hyp_1444 : ∀ a ∈ A, linear_recurrence_eq_lem_96 a = 0 := fun a ha => h_step_hyp_38634 ha
  let g1 : W →ₗ[K] K := (f1 w')⁻¹ • f1
  let matrixLinearDef_936 : W →ₗ[K] K := (linear_recurrence_eq_lem_96 w)⁻¹ • linear_recurrence_eq_lem_96 - ((linear_recurrence_eq_lem_96 w)⁻¹ * linear_recurrence_eq_lem_96 w') • g1
  have hg1 : ∀ v, g1 v = (f1 w')⁻¹ * f1 v := fun v => rfl
  have hg0 : ∀ v, matrixLinearDef_936 v = (linear_recurrence_eq_lem_96 w)⁻¹ * linear_recurrence_eq_lem_96 v - ((linear_recurrence_eq_lem_96 w)⁻¹ * linear_recurrence_eq_lem_96 w') * g1 v := fun v => rfl
  have h_mem_hyp_2610 : ∀ a ∈ A, g1 a = 0 := fun a ha => by rw [hg1, h_mem_hyp_174 a ha, mul_zero]
  have h_mem_hyp_2356 : ∀ a ∈ A, matrixLinearDef_936 a = 0 := fun a ha => by rw [hg0, h_mem_hyp_1444 a ha, h_mem_hyp_2610 a ha]; ring
  have h_step_hyp_12310 : g1 w = 0 := by rw [hg1, h_step_hyp_58602, mul_zero]
  have h_step_hyp_61198 : g1 w' = 1 := by rw [hg1, inv_mul_cancel₀ h_step_hyp_56264]
  have h_step_hyp_56694 : matrixLinearDef_936 w = 1 := by rw [hg0, h_step_hyp_12310, inv_mul_cancel₀ h_step_hyp_54898]; ring
  have h_step_hyp_54304 : matrixLinearDef_936 w' = 0 := by rw [hg0, h_step_hyp_61198]; ring
  let π : W →ₗ[K] (Fin 2 → K) := LinearMap.pi ![matrixLinearDef_936, g1]
  let e := Pi.basisFun K (Fin 2)
  have h_step_hyp_18484 : ∀ a ∈ A, π a = 0 := fun a ha => by
    funext i; fin_cases i <;> simp [π, h_mem_hyp_2356 a ha, h_mem_hyp_2610 a ha]
  have h_dvd_hyp_206 : π w = e 0 := by funext i; fin_cases i <;> simp [π, e, h_step_hyp_56694, h_step_hyp_12310]
  have h_step_hyp_37698 : π w' = e 1 := by funext i; fin_cases i <;> simp [π, e, h_step_hyp_54304, h_step_hyp_61198]
  have h_mem_hyp_3446 : A.map π = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨a, ha, h⟩ => h ▸ h_step_hyp_18484 a ha
  have h_eq_hyp_9688 : (A ⊔ K ∙ w).map π = K ∙ e 0 := by
    rw [Submodule.map_sup, h_mem_hyp_3446, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_dvd_hyp_206]
  have h_eq_hyp_3470 : (A ⊔ K ∙ w').map π = K ∙ e 1 := by
    rw [Submodule.map_sup, h_mem_hyp_3446, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_step_hyp_37698]
  set A' := A ⊔ K ∙ w ⊔ K ∙ w' with hA'
  have h_le_hyp_2876 : A ≤ A' := le_sup_left.trans le_sup_left
  have h_mem_hyp_2518 : w ∈ A' := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h_mem_hyp_1772 : w' ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
  have h_le_hyp_11954 : A ⊔ K ∙ w ≤ A' := le_sup_left
  have h_le_hyp_14090 : A ⊔ K ∙ w' ≤ A' := sup_le h_le_hyp_2876 le_sup_right
  have det_exists_lem_30 : A' ⊓ LinearMap.ker π ≤ A := by
    intro v core_arithmetic_eq_lem_15176
    have abs_sum_le_lem_246 := LinearMap.mem_ker.mp core_arithmetic_eq_lem_15176.2
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp core_arithmetic_eq_lem_15176.1
    obtain ⟨sumDef_200, hy0, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e0 := congrFun abs_sum_le_lem_246 0
    have e1 := congrFun abs_sum_le_lem_246 1
    simp [π, h_mem_hyp_2356 sumDef_200 hy0, h_mem_hyp_2610 sumDef_200 hy0, h_step_hyp_56694, h_step_hyp_54304, h_step_hyp_12310, h_step_hyp_61198] at e0 e1
    subst e0 e1
    simpa using hy0
  have hk : ∀ A₁, A ≤ A₁ → A' ⊓ LinearMap.ker π ≤ A₁ := fun A₁ h => det_exists_lem_30.trans h
  obtain ⟨G', E, -, core_arithmetic_exists_lem_630⟩ := h_step_hyp_26658 L Ω K t x ht hx W (Fin 2 → K) G A' π
  have s1 := (core_arithmetic_exists_lem_630 A w h_mem_hyp_2518 M₁ (hk A le_rfl) h_le_hyp_2876).mp h1
  have s2 := (core_arithmetic_exists_lem_630 _ w' h_mem_hyp_1772 M₂ (hk _ le_sup_left) h_le_hyp_11954).mp h2
  have witt_subspace_eq_lem_2272 := (core_arithmetic_exists_lem_630 A w' h_mem_hyp_1772 N₁ (hk A le_rfl) h_le_hyp_2876).mp h3
  have witt_subspace_eq_lem_3180 := (core_arithmetic_exists_lem_630 _ w h_mem_hyp_2518 N₂ (hk _ le_sup_left) h_le_hyp_14090).mp h4
  rw [h_mem_hyp_3446, h_dvd_hyp_206] at s1
  rw [h_eq_hyp_9688, h_step_hyp_37698] at s2
  rw [h_mem_hyp_3446, h_step_hyp_37698] at witt_subspace_eq_lem_2272
  rw [h_eq_hyp_3470, h_dvd_hyp_206] at witt_subspace_eq_lem_3180
  have h_abs_lt_hyp_14 : {j | ArtinGaloisNormNs2 o j (0 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [h_step_hyp_30152]
  have h_step_hyp_40050 : {j | ArtinGaloisNormNs2 o j (1 : Fin 2)} = {0} := by ext j; fin_cases j <;> simp [h_step_hyp_30152]
  have h_abs_lt_hyp_8 : {j | ArtinGaloisNormNs2 o' j (1 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [h_le_hyp_14824]
  have h_abs_lt_hyp_6 : {j | ArtinGaloisNormNs2 o' j (0 : Fin 2)} = {1} := by ext j; fin_cases j <;> simp [h_le_hyp_14824]
  have hc : Chain2 L Ω o G' e ![M₁ + E, M₂ + E] := by
    intro i; fin_cases i
    · show CoreArithmeticNs24 L Ω G' (Submodule.span K (e '' {j | ArtinGaloisNormNs2 o j 0})) (e 0) (M₁ + E)
      rw [h_abs_lt_hyp_14, Set.image_empty, Submodule.span_empty]; exact s1
    · show CoreArithmeticNs24 L Ω G' (Submodule.span K (e '' {j | ArtinGaloisNormNs2 o j 1})) (e 1) (M₂ + E)
      rw [h_step_hyp_40050, Set.image_singleton]; exact s2
  have hc' : Chain2 L Ω o' G' e ![N₂ + E, N₁ + E] := by
    intro i; fin_cases i
    · show CoreArithmeticNs24 L Ω G' (Submodule.span K (e '' {j | ArtinGaloisNormNs2 o' j 0})) (e 0) (N₂ + E)
      rw [h_abs_lt_hyp_6, Set.image_singleton]; exact witt_subspace_eq_lem_3180
    · show CoreArithmeticNs24 L Ω G' (Submodule.span K (e '' {j | ArtinGaloisNormNs2 o' j 1})) (e 1) (N₁ + E)
      rw [h_abs_lt_hyp_8, Set.image_empty, Submodule.span_empty]; exact witt_subspace_eq_lem_2272
  have hd := h_step_hyp_27950 L Ω K t x ht hx (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw1 := h_step_hyp_42452 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have core_arithmetic_exists_lem_718 := h_step_hyp_42452 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o' G' e _ hc' o _ hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hw1 core_arithmetic_exists_lem_718
  have hS : CombinatoricsGraphNs772 L Ω (M₁ + M₂) (N₁ + N₂) := fun V hV => by
    have h := hd V hV
    rw [show M₁ + E + (M₂ + E) = (M₁ + M₂) + (E + E) by abel,
      show N₂ + E + (N₁ + E) = (N₁ + N₂) + (E + E) by abel, core_arithmetic_le_lem_6606 (M₁ + M₂), core_arithmetic_le_lem_6606 (N₁ + N₂)] at h
    exact mul_right_cancel₀ (artin_galois_ne_zero_lem_692 _ V) h
  refine ⟨hS, ?_⟩
  have hX : B (M₁ + M₂) E = B (N₁ + N₂) E := PolynomialRingsChainNs4.both hB hS.matrix_linear_prop_of_mvpoly_poly_lem_16 PolynomialRingsChainNs4.rfl
  simp only [map_add, LinearMap.add_apply] at hw1 core_arithmetic_exists_lem_718 hX
  rw [hB.symm E M₁, hB.symm E M₂, hB.symm E N₁, hB.symm E N₂] at hw1 core_arithmetic_exists_lem_718
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
