import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank20
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_lem_23990 : auxDef_11157 := by
  intro hO h_step_23585 h_step_24698 h_step_37475 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G A w w' M₁ M₂ N₁ N₂ h1 h2 h3 h4
  have := hx.closed
  obtain ⟨⟨o, h_step_26621⟩, ⟨o', h_step_53778⟩⟩ := hO 2
  obtain ⟨f1, h_step_49809, h_step_55147⟩ := Submodule.exists_le_ker_of_notMem h2.1
  obtain ⟨aux_sym_1305, h_step_48610, h_step_34114⟩ := Submodule.exists_le_ker_of_notMem h1.1
  have h_step_2022 : ∀ a ∈ A, f1 a = 0 := fun a ha => h_step_55147 (Submodule.mem_sup_left ha)
  have h_step_51874 : f1 w = 0 := h_step_55147 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h_step_17869 : ∀ a ∈ A, aux_sym_1305 a = 0 := fun a ha => h_step_34114 ha
  let g1 : W →ₗ[K] K := (f1 w')⁻¹ • f1
  let aux_sym_6713 : W →ₗ[K] K := (aux_sym_1305 w)⁻¹ • aux_sym_1305 - ((aux_sym_1305 w)⁻¹ * aux_sym_1305 w') • g1
  have hg1 : ∀ v, g1 v = (f1 w')⁻¹ * f1 v := fun v => rfl
  have hg0 : ∀ v, aux_sym_6713 v = (aux_sym_1305 w)⁻¹ * aux_sym_1305 v - ((aux_sym_1305 w)⁻¹ * aux_sym_1305 w') * g1 v := fun v => rfl
  have h_step_33674 : ∀ a ∈ A, g1 a = 0 := fun a ha => by rw [hg1, h_step_2022 a ha, mul_zero]
  have h_step_30570 : ∀ a ∈ A, aux_sym_6713 a = 0 := fun a ha => by rw [hg0, h_step_17869 a ha, h_step_33674 a ha]; ring
  have h_step_10849 : g1 w = 0 := by rw [hg1, h_step_51874, mul_zero]
  have h_step_54152 : g1 w' = 1 := by rw [hg1, inv_mul_cancel₀ h_step_49809]
  have h_step_50192 : aux_sym_6713 w = 1 := by rw [hg0, h_step_10849, inv_mul_cancel₀ h_step_48610]; ring
  have h_step_48088 : aux_sym_6713 w' = 0 := by rw [hg0, h_step_54152]; ring
  let π : W →ₗ[K] (Fin 2 → K) := LinearMap.pi ![aux_sym_6713, g1]
  let e := Pi.basisFun K (Fin 2)
  have h_step_16337 : ∀ a ∈ A, π a = 0 := fun a ha => by
    funext i; fin_cases i <;> simp [π, h_step_30570 a ha, h_step_33674 a ha]
  have h_step_42874 : π w = e 0 := by funext i; fin_cases i <;> simp [π, e, h_step_50192, h_step_10849]
  have h_step_33293 : π w' = e 1 := by funext i; fin_cases i <;> simp [π, e, h_step_48088, h_step_54152]
  have h_step_44733 : A.map π = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨a, ha, h⟩ => h ▸ h_step_16337 a ha
  have h_step_55318 : (A ⊔ K ∙ w).map π = K ∙ e 0 := by
    rw [Submodule.map_sup, h_step_44733, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_step_42874]
  have h_step_19677 : (A ⊔ K ∙ w').map π = K ∙ e 1 := by
    rw [Submodule.map_sup, h_step_44733, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_step_33293]
  set A' := A ⊔ K ∙ w ⊔ K ∙ w' with hA'
  have h_step_10589 : A ≤ A' := le_sup_left.trans le_sup_left
  have h_step_32446 : w ∈ A' := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h_step_22070 : w' ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
  have h_step_42893 : A ⊔ K ∙ w ≤ A' := le_sup_left
  have h_step_50938 : A ⊔ K ∙ w' ≤ A' := sup_le h_step_10589 le_sup_right
  have aux_sym_5181 : A' ⊓ LinearMap.ker π ≤ A := by
    intro v aux_sym_6589
    have aux_sym_10642 := LinearMap.mem_ker.mp aux_sym_6589.2
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp aux_sym_6589.1
    obtain ⟨aux_sym_3129, hy0, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e0 := congrFun aux_sym_10642 0
    have e1 := congrFun aux_sym_10642 1
    simp [π, h_step_30570 aux_sym_3129 hy0, h_step_33674 aux_sym_3129 hy0, h_step_50192, h_step_48088, h_step_10849, h_step_54152] at e0 e1
    subst e0 e1
    simpa using hy0
  have hk : ∀ A₁, A ≤ A₁ → A' ⊓ LinearMap.ker π ≤ A₁ := fun A₁ h => aux_sym_5181.trans h
  obtain ⟨G', E, -, aux_sym_5024⟩ := h_step_23585 L Ω K t x ht hx W (Fin 2 → K) G A' π
  have s1 := (aux_sym_5024 A w h_step_32446 M₁ (hk A le_rfl) h_step_10589).mp h1
  have s2 := (aux_sym_5024 _ w' h_step_22070 M₂ (hk _ le_sup_left) h_step_42893).mp h2
  have aux_sym_7098 := (aux_sym_5024 A w' h_step_22070 N₁ (hk A le_rfl) h_step_10589).mp h3
  have aux_sym_9858 := (aux_sym_5024 _ w h_step_32446 N₂ (hk _ le_sup_left) h_step_50938).mp h4
  rw [h_step_44733, h_step_42874] at s1
  rw [h_step_55318, h_step_33293] at s2
  rw [h_step_44733, h_step_33293] at aux_sym_7098
  rw [h_step_19677, h_step_42874] at aux_sym_9858
  have h_step_18498 : {j | aux_sym_8865 o j (0 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [h_step_26621]
  have h_step_35336 : {j | aux_sym_8865 o j (1 : Fin 2)} = {0} := by ext j; fin_cases j <;> simp [h_step_26621]
  have h_step_12241 : {j | aux_sym_8865 o' j (1 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [h_step_53778]
  have h_step_8012 : {j | aux_sym_8865 o' j (0 : Fin 2)} = {1} := by ext j; fin_cases j <;> simp [h_step_53778]
  have hc : AuxNs423 L Ω o G' e ![M₁ + E, M₂ + E] := by
    intro i; fin_cases i
    · show AuxNs57 L Ω G' (Submodule.span K (e '' {j | aux_sym_8865 o j 0})) (e 0) (M₁ + E)
      rw [h_step_18498, Set.image_empty, Submodule.span_empty]; exact s1
    · show AuxNs57 L Ω G' (Submodule.span K (e '' {j | aux_sym_8865 o j 1})) (e 1) (M₂ + E)
      rw [h_step_35336, Set.image_singleton]; exact s2
  have hc' : AuxNs423 L Ω o' G' e ![N₂ + E, N₁ + E] := by
    intro i; fin_cases i
    · show AuxNs57 L Ω G' (Submodule.span K (e '' {j | aux_sym_8865 o' j 0})) (e 0) (N₂ + E)
      rw [h_step_8012, Set.image_singleton]; exact aux_sym_9858
    · show AuxNs57 L Ω G' (Submodule.span K (e '' {j | aux_sym_8865 o' j 1})) (e 1) (N₁ + E)
      rw [h_step_12241, Set.image_empty, Submodule.span_empty]; exact aux_sym_7098
  have hd := h_step_24698 L Ω K t x ht hx (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw1 := h_step_37475 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have aux_sym_5848 := h_step_37475 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o' G' e _ hc' o _ hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hw1 aux_sym_5848
  have hS : aux_sym_7859 L Ω (M₁ + M₂) (N₁ + N₂) := fun V hV => by
    have h := hd V hV
    rw [show M₁ + E + (M₂ + E) = (M₁ + M₂) + (E + E) by abel,
      show N₂ + E + (N₁ + E) = (N₁ + N₂) + (E + E) by abel, aux_lem_32305 (M₁ + M₂), aux_lem_32305 (N₁ + N₂)] at h
    exact mul_right_cancel₀ (aux_ne_zero_lem_924 _ V) h
  refine ⟨hS, ?_⟩
  have hX : B (M₁ + M₂) E = B (N₁ + N₂) E := aux_sym_9993.both hB hS.aux_sym_378 aux_sym_9993.rfl
  simp only [map_add, LinearMap.add_apply] at hw1 aux_sym_5848 hX
  rw [hB.symm E M₁, hB.symm E M₂, hB.symm E N₁, hB.symm E N₂] at hw1 aux_sym_5848
  linarith

end aux_sym_5167.AuxNs6225.AuxNs4727
