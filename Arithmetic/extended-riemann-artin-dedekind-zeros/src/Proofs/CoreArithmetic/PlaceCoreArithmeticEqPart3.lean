module
public import Proofs.CoreArithmetic.PlaceCoreArithmeticNs1536Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.Place
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma core_arithmetic_eq_lem_6834 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : CoreArithmeticNs1640 Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : artin_galois_eq_lem_6632 Ψ o = some p) : core_arithmetic_prop_lem_1306 Ψ c p = c o := by
  funext t
  exact core_arithmetic_eq_zero_lem_294 h.artin_galois_eq_lem_6632 e
lemma core_arithmetic_exists_lem_804 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : core_arithmetic_prop_lem_1306 Ψ c p t = 1) : ∃ o, artin_galois_eq_lem_6632 Ψ o = some p := by
  exact core_arithmetic_iff_lem_704 e

lemma CoreArithmeticNs1536.InjValStruct2 {R : Type} {e : J ≃ Fin n} {k : J → R} (h : CoreArithmeticNs1536 e k) (r : R) (m j : ℕ) :
    m * combinatoricsGraphDef_36 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ combinatoricsGraphDef_36 (k · = r) + m := by
  set f : J → ℕ := fun s => (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab => e.injective (Fin.ext hab)
  have key := Comp.InjValStruct2 (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [Finset.filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold combinatoricsGraphDef_36
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨polynomialRingsDef_692, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h polynomialRingsDef_692 (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → BitHypercube T) : J ⊕ J' → BitHypercube T := Sum.elim (fun s => ι (e s % m)) 0

lemma sum_le_lem_1248 (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → BitHypercube T) (c : BitHypercube T × J → Option (Fin b) → F)
    (k : BitHypercube T → J → Option (Fin b) → F) (φ : BitHypercube T → J → Option (J ⊕ J'))
    (hφ : ∀ g, ConvexMeasureNs1152 (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, CoreArithmeticNs1536 e (k g)) (γ : Fin b → F) (g : BitHypercube T) :
    m * combinatoricsGraphDef_36 (fun s => core_arithmetic_prop_lem_1306 (tac_step_26 (shift e m ι) φ) c (g, s) = arithmeticAction γ) ≤
      ∑ j ∈ range m, combinatoricsGraphDef_36 (k (g - ι j) · = arithmeticAction γ) + m * m := by
  have hΨ : CoreArithmeticNs1640 (tac_step_26 (shift e m ι) φ) := CoreArithmeticNs1640.tac_step_26 fun g => (hφ g).inj
  have sub : (univ.filter fun s => core_arithmetic_prop_lem_1306 (tac_step_26 (shift e m ι) φ) c (g, s) = arithmeticAction γ) ⊆
      (range m).biUnion fun j => univ.filter fun s => k (g - ι j) s = arithmeticAction γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : core_arithmetic_prop_lem_1306 (tac_step_26 (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := core_arithmetic_exists_lem_804 h1
    have hc := core_arithmetic_eq_lem_6834 hΨ c ho
    rw [abs_iff_lem_54, abelian_heights_eq_of_deriv_lem_2] at ho
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := ho
    have h_le_hyp_1830 : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq matrix_linear_eq_zero_lem_508
    have h_eq_hyp_322 := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← h_le_hyp_1830, ← h_eq_hyp_322, ← hs, hc]
  calc m * combinatoricsGraphDef_36 (fun s => core_arithmetic_prop_lem_1306 (tac_step_26 (shift e m ι) φ) c (g, s) = arithmeticAction γ)
      ≤ m * ∑ j ∈ range m, combinatoricsGraphDef_36 (fun s => k (g - ι j) s = arithmeticAction γ ∧ (e s : ℕ) % m = j) :=
        Nat.mul_le_mul_left _ (by unfold combinatoricsGraphDef_36; convert (card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ range m, m * combinatoricsGraphDef_36 (fun s => k (g - ι j) s = arithmeticAction γ ∧ (e s : ℕ) % m = j) := mul_sum _ _ _
    _ ≤ ∑ j ∈ range m, (combinatoricsGraphDef_36 (k (g - ι j) · = arithmeticAction γ) + m) := sum_le_sum fun j _ => (hk _).InjValStruct2 _ _ _
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

lemma core_arithmetic_le_of_sum_lem_16 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    rw [mul_sum]
    calc ∑ j ∈ range m₂, m₁ * a₁ (g - ι₂ j) ≤ ∑ j ∈ range m₂, (∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₁ * m₁) :=
          sum_le_sum fun j _ => e₁ _
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma core_arithmetic_lt_lem_354 {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → BitHypercube T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (normDef_18 T₁ i) 0, fun j => Fin.append 0 (normDef_18 T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : normDef_18 T₁ i = normDef_18 T₁ i' := funext fun x => by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : normDef_18 T₂ j = normDef_18 T₂ j' := funext fun x => by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← abs_le_lem_134 hi, e1, abs_le_lem_134 hi'], by rw [← abs_le_lem_134 hj, e2, abs_le_lem_134 hj']⟩

end
end PlacedTensorLiouville.PlaquetteModels.Place
