module

public import Proofs.CoreArithmetic.PlaceCoreArithmeticNs1536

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
    {p : G × J} (e : artin_galois_eq_lem_6632 Ψ o = some p) : core_arithmetic_prop_lem_1306 Ψ c p = c o := funext fun _ => core_arithmetic_eq_zero_lem_294 h.artin_galois_eq_lem_6632 e
lemma core_arithmetic_exists_lem_804 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : core_arithmetic_prop_lem_1306 Ψ c p t = 1) : ∃ o, artin_galois_eq_lem_6632 Ψ o = some p := core_arithmetic_iff_lem_704 e

lemma CoreArithmeticNs1536.InjValStruct2 {R : Type} {e : J ≃ Fin n} {k : J → R} (h : CoreArithmeticNs1536 e k) (r : R) (m j : ℕ) :
    m * combinatoricsGraphDef_36 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ combinatoricsGraphDef_36 (k · = r) + m := by
  have hi : Function.Injective fun s => (e s : ℕ) := Fin.val_injective.comp e.injective
  have := Comp.InjValStruct2 (q := m) (j := j) (({s | k s = r} : Finset J).image fun s => (e s : ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi : i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter, abs_ne_lem_62, abs_ne_lem_62,
    mul_comm] at this

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → BitHypercube T) : J ⊕ J' → BitHypercube T := Sum.elim (fun s => ι (e s % m)) 0

lemma sum_le_lem_1248 (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → BitHypercube T) (c : BitHypercube T × J → Option (Fin b) → F)
    (k : BitHypercube T → J → Option (Fin b) → F) (φ : BitHypercube T → J → Option (J ⊕ J'))
    (hφ : ∀ g, ConvexMeasureNs1152 (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, CoreArithmeticNs1536 e (k g)) (γ : Fin b → F) (g : BitHypercube T) :
    m * combinatoricsGraphDef_36 (fun s => core_arithmetic_prop_lem_1306 (tac_step_26 (shift e m ι) φ) c (g, s) = arithmeticAction γ) ≤
      ∑ j ∈ range m, combinatoricsGraphDef_36 (k (g - ι j) · = arithmeticAction γ) + m * m := by
  have h1 : combinatoricsGraphDef_36 (fun s => core_arithmetic_prop_lem_1306 (tac_step_26 (shift e m ι) φ) c (g, s) = arithmeticAction γ) ≤
      ∑ j ∈ range m, combinatoricsGraphDef_36 fun s => k (g - ι j) s = arithmeticAction γ ∧ (e s : ℕ) % m = j := by
    simp only [← abs_ne_lem_62]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := core_arithmetic_exists_lem_804 (core_arithmetic_iff_lem_634.1 hs).1
    rw [core_arithmetic_eq_lem_6834 (CoreArithmeticNs1640.tac_step_26 fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := abelian_heights_eq_of_deriv_lem_2.1 (abs_iff_lem_54.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g - ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g - ι j)).InjValStruct2 (arithmeticAction γ) m j).trans (by simp [sum_add_distrib])

lemma core_arithmetic_le_of_sum_lem_16 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have h3 : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_ : j ∈ range m₂) => e₁ (g - ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁ * m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]

lemma core_arithmetic_lt_lem_354 {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → BitHypercube T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (normDef_18 T₁ i) 0, fun j => Fin.append 0 (normDef_18 T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← abs_le_lem_134 hi, ← abs_le_lem_134 hi']
    exact congrArg matrixDef_726 (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← abs_le_lem_134 hj, ← abs_le_lem_134 hj']
    exact congrArg matrixDef_726 (funext fun t => by simpa using congrFun e (t.natAdd T₁))

end
end PlacedTensorLiouville.PlaquetteModels.Place
