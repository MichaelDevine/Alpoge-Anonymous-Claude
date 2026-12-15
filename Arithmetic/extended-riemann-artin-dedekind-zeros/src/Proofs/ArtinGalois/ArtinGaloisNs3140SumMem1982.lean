module

public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs492

theorem sum_mem_lem_1982 {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) (u w : α → ℕ)
    (h : ∀ x ∈ s, x ≠ a → u x = w x) : ∑ x ∈ s, u x + w a = ∑ x ∈ s, w x + u a := by
  rw [← Finset.add_sum_erase s u ha, ← Finset.add_sum_erase s w ha,
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
  ring

open Classical in
theorem artin_galois_eq_lem_5822 (E : SchemesCurvesNs564 L) (g : ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : j < E.CoreArithmeticNs2718) (v : ℕ) :
    E.matrix_linear_eq_lem_60 (Function.update g τ (Function.update (g τ) j v)) + g τ j = E.matrix_linear_eq_lem_60 g + v := by
  have hout := sum_mem_lem_1982 (Finset.mem_univ τ)
    (fun τ' => ∑ j' ∈ Finset.range E.CoreArithmeticNs2718, Function.update g τ (Function.update (g τ) j v) τ' j')
    (fun τ' => ∑ j' ∈ Finset.range E.CoreArithmeticNs2718, g τ' j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  have core_arithmetic_prop_lem_2620 := sum_mem_lem_1982 (Finset.mem_range.mpr hj) (fun j' => Function.update (g τ) j v j')
    (fun j' => g τ j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  simp only [Function.update_self] at hout core_arithmetic_prop_lem_2620
  unfold ArtinDedekindLSeries.SchemesCurvesNs564.matrix_linear_eq_lem_60
  omega

open Classical in
theorem artin_galois_lt_lem_66 (E : SchemesCurvesNs564 L) (m : ℕ) : ∀ (n : ℕ) (f : ArtinGaloisNs950 L), (∀ τ j, f τ j ≤ m) →
    E.matrix_linear_eq_lem_60 f = n → ∃ F : ℕ → ArtinGaloisNs950 L, E.CoreArithmeticNs114 m n F ∧ ∀ τ, ∀ j < E.CoreArithmeticNs2718, F n τ j = f τ j := by
  intro n
  induction n with
  | zero =>
    intro f _ h_le_hyp_7034
    refine ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => Nat.zero_le _⟩, ?_⟩
    intro τ j hj
    unfold ArtinDedekindLSeries.SchemesCurvesNs564.matrix_linear_eq_lem_60 at h_le_hyp_7034
    have h1 := (Finset.sum_eq_zero_iff.mp h_le_hyp_7034) τ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_range.mpr hj)
    rw [h2]
    rfl
  | succ n ih =>
    intro f hf h_le_hyp_7034
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.CoreArithmeticNs2718 ∧ 0 < f τ j := by
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      have h0 : E.matrix_linear_eq_lem_60 f = 0 := by
        unfold ArtinDedekindLSeries.SchemesCurvesNs564.matrix_linear_eq_lem_60
        exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j hj =>
          Nat.le_zero.mp (coeff_ne_zero_of_val_lem τ j (Finset.mem_range.mp hj))
      omega
    have h_eq_hyp_322 := artin_galois_eq_lem_5822 E f τ j hj (f τ j - 1)
    obtain ⟨f', hf'⟩ : ∃ f' : ArtinGaloisNs950 L, f' = Function.update f τ (Function.update (f τ) j (f τ j - 1)) := ⟨_, rfl⟩
    rw [← hf'] at h_eq_hyp_322
    have h_le_hyp_7490 : E.matrix_linear_eq_lem_60 f' = n := by omega
    have zmodDef_48 : ∀ τ' j', f' τ' j' = if τ' = τ ∧ j' = j then f τ j - 1 else f τ' j' := by
      intro τ' j'
      rw [hf']
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    have h_le_hyp_886 : ∀ τ' j', f' τ' j' ≤ m := by
      intro τ' j'
      rw [zmodDef_48]
      split_ifs with h
      · have := hf τ j; omega
      · exact hf τ' j'
    obtain ⟨F', hC, hA⟩ := ih f' h_le_hyp_886 h_le_hyp_7490
    have hnext : ∀ τ' j', Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)) τ' j' =
        if τ' = τ ∧ j' = j then F' n τ j + 1 else F' n τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    refine ⟨fun i => if i ≤ n then F' i else
      Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Nat.zero_le, if_true]
      exact hC.1
    · intro i hi
      by_cases core_arithmetic_prop_lem_2620 : i < n
      · obtain ⟨τ', j', hj', heq⟩ := hC.2.1 i core_arithmetic_prop_lem_2620
        refine ⟨τ', j', hj', ?_⟩
        simp only [show i + 1 ≤ n from core_arithmetic_prop_lem_2620, show i ≤ n from core_arithmetic_prop_lem_2620.le, if_true]
        exact heq
      · obtain rfl : i = n := by omega
        refine ⟨τ, j, hj, ?_⟩
        simp only [if_neg (Nat.not_succ_le_self i), if_pos (le_refl i)]
    · intro i hi τ' j'
      by_cases core_arithmetic_prop_lem_2620 : i ≤ n
      · simp only [core_arithmetic_prop_lem_2620, if_true]
        exact hC.2.2 i core_arithmetic_prop_lem_2620 τ' j'
      · simp only [core_arithmetic_prop_lem_2620, if_false]
        rw [hnext]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have h3 := hA τ' j' hj
          rw [zmodDef_48, if_pos ⟨rfl, rfl⟩] at h3
          have := hf τ' j'
          omega
        · exact hC.2.2 n le_rfl τ' j'
    · intro τ' j' hj'
      simp only [if_neg (Nat.not_succ_le_self n)]
      rw [hnext]
      have h3 := hA τ' j' hj'
      rw [zmodDef_48] at h3
      split_ifs at h3 ⊢ with h
      · obtain ⟨rfl, rfl⟩ := h
        omega
      · exact h3

end ArtinGaloisNs492

theorem matrix_exists_of_card_lem (E : SchemesCurvesNs564 L) (m : ℕ) (f : ArtinGaloisNs950 L) (hf : ∀ τ j, f τ j ≤ m) :
    ∃ F : ℕ → ArtinGaloisNs950 L, E.CoreArithmeticNs114 m (E.matrix_linear_eq_lem_60 f) F ∧ ∀ τ, ∀ j < E.CoreArithmeticNs2718, F (E.matrix_linear_eq_lem_60 f) τ j = f τ j :=
  ArtinGaloisNs492.artin_galois_lt_lem_66 E m _ f hf rfl

theorem core_arithmetic_eq_lem_25524 (E : SchemesCurvesNs564 L) {f g : ArtinGaloisNs950 L} (h : ∀ τ, ∀ j < E.CoreArithmeticNs2718, f τ j = g τ j) : E.IsSubmoduleIffPred f = E.IsSubmoduleIffPred g := by
  funext τ k μ
  unfold ArtinDedekindLSeries.SchemesCurvesNs564.IsSubmoduleIffPred
  exact Finset.sum_congr rfl fun j hj => by rw [h τ j (Finset.mem_range.mp hj)]

theorem artin_galois_prop_lem_1766 (E : SchemesCurvesNs564 L) {f g f' g' : ArtinGaloisNs950 L} (h : ∀ τ, ∀ j < E.CoreArithmeticNs2718, f τ j = g τ j)
    (h' : ∀ τ, ∀ j < E.CoreArithmeticNs2718, f' τ j = g' τ j) (hT : E.IsArtinGaloisNeZeroPred16 f f') : E.IsArtinGaloisNeZeroPred16 g g' := by
  intro x y hx hy h1 h2
  exact hT x y hx hy (by rwa [h x.1 x.2 hx]) (by rwa [h' y.1 y.2 hy])

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
