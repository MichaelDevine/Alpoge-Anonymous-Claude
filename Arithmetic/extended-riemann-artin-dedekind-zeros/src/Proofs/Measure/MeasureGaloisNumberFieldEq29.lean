module

public import Proofs.Measure.MeasureGaloisNumberField26

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6805
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs1263

theorem sum_eq_of_finset_lem_152 {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) (u w : α → ℕ)
    (h : ∀ x ∈ s, x ≠ a → u x = w x) : ∑ x ∈ s, u x + w a = ∑ x ∈ s, w x + u a := by
  rw [← Finset.add_sum_erase s u ha, ← Finset.add_sum_erase s w ha,
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
  ring

open Classical in
theorem eq_of_alg_hom_lem_172 (E : AuxNs3964 L) (g : AuxNs2220 L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : j < E.aux_sym_7328) (v : ℕ) :
    E.aux_sym_134 (Function.update g τ (Function.update (g τ) j v)) + g τ j = E.aux_sym_134 g + v := by
  have hout := sum_eq_of_finset_lem_152 (Finset.mem_univ τ)
    (fun τ' => ∑ j' ∈ Finset.range E.aux_sym_7328, Function.update g τ (Function.update (g τ) j v) τ' j')
    (fun τ' => ∑ j' ∈ Finset.range E.aux_sym_7328, g τ' j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  have aux_sym_7472 := sum_eq_of_finset_lem_152 (Finset.mem_range.mpr hj) (fun j' => Function.update (g τ) j v j')
    (fun j' => g τ j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  simp only [Function.update_self] at hout aux_sym_7472
  unfold aux_sym_10207.AuxNs3964.aux_sym_134
  omega

open Classical in
theorem aux_le_lem_759 (E : AuxNs3964 L) (m : ℕ) : ∀ (n : ℕ) (f : AuxNs2220 L), (∀ τ j, f τ j ≤ m) →
    E.aux_sym_134 f = n → ∃ F : ℕ → AuxNs2220 L, E.AuxNs232 m n F ∧ ∀ τ, ∀ j < E.aux_sym_7328, F n τ j = f τ j := by
  intro n
  induction n with
  | zero =>
    intro f _ h_step_25190
    refine ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => Nat.zero_le _⟩, ?_⟩
    intro τ j hj
    unfold aux_sym_10207.AuxNs3964.aux_sym_134 at h_step_25190
    have h1 := (Finset.sum_eq_zero_iff.mp h_step_25190) τ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_range.mpr hj)
    rw [h2]
    rfl
  | succ n ih =>
    intro f hf h_step_25190
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.aux_sym_7328 ∧ 0 < f τ j := by
      by_contra aux_sym_8036
      push_neg at aux_sym_8036
      have h0 : E.aux_sym_134 f = 0 := by
        unfold aux_sym_10207.AuxNs3964.aux_sym_134
        exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j hj =>
          Nat.le_zero.mp (aux_sym_8036 τ j (Finset.mem_range.mp hj))
      omega
    have h_step_2030 := eq_of_alg_hom_lem_172 E f τ j hj (f τ j - 1)
    obtain ⟨f', hf'⟩ : ∃ f' : AuxNs2220 L, f' = Function.update f τ (Function.update (f τ) j (f τ j - 1)) := ⟨_, rfl⟩
    rw [← hf'] at h_step_2030
    have h_step_26779 : E.aux_sym_134 f' = n := by omega
    have aux_sym_1515 : ∀ τ' j', f' τ' j' = if τ' = τ ∧ j' = j then f τ j - 1 else f τ' j' := by
      intro τ' j'
      rw [hf']
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    have h_step_3113 : ∀ τ' j', f' τ' j' ≤ m := by
      intro τ' j'
      rw [aux_sym_1515]
      split_ifs with h
      · have := hf τ j; omega
      · exact hf τ' j'
    obtain ⟨F', hC, hA⟩ := ih f' h_step_3113 h_step_26779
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
      by_cases aux_sym_7472 : i < n
      · obtain ⟨τ', j', hj', heq⟩ := hC.2.1 i aux_sym_7472
        refine ⟨τ', j', hj', ?_⟩
        simp only [show i + 1 ≤ n from aux_sym_7472, show i ≤ n from aux_sym_7472.le, if_true]
        exact heq
      · obtain rfl : i = n := by omega
        refine ⟨τ, j, hj, ?_⟩
        simp only [if_neg (Nat.not_succ_le_self i), if_pos (le_refl i)]
    · intro i hi τ' j'
      by_cases aux_sym_7472 : i ≤ n
      · simp only [aux_sym_7472, if_true]
        exact hC.2.2 i aux_sym_7472 τ' j'
      · simp only [aux_sym_7472, if_false]
        rw [hnext]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have h3 := hA τ' j' hj
          rw [aux_sym_1515, if_pos ⟨rfl, rfl⟩] at h3
          have := hf τ' j'
          omega
        · exact hC.2.2 n le_rfl τ' j'
    · intro τ' j' hj'
      simp only [if_neg (Nat.not_succ_le_self n)]
      rw [hnext]
      have h3 := hA τ' j' hj'
      rw [aux_sym_1515] at h3
      split_ifs at h3 ⊢ with h
      · obtain ⟨rfl, rfl⟩ := h
        omega
      · exact h3

end AuxNs1263

theorem aux_lem_292 (E : AuxNs3964 L) (m : ℕ) (f : AuxNs2220 L) (hf : ∀ τ j, f τ j ≤ m) :
    ∃ F : ℕ → AuxNs2220 L, E.AuxNs232 m (E.aux_sym_134 f) F ∧ ∀ τ, ∀ j < E.aux_sym_7328, F (E.aux_sym_134 f) τ j = f τ j :=
  AuxNs1263.aux_le_lem_759 E m _ f hf rfl

theorem aux_eq_lem_16480 (E : AuxNs3964 L) {f g : AuxNs2220 L} (h : ∀ τ, ∀ j < E.aux_sym_7328, f τ j = g τ j) : E.aux_sym_205 f = E.aux_sym_205 g := by
  funext τ k μ
  unfold aux_sym_10207.AuxNs3964.aux_sym_205
  exact Finset.sum_congr rfl fun j hj => by rw [h τ j (Finset.mem_range.mp hj)]

theorem aux_lem_18629 (E : AuxNs3964 L) {f g f' g' : AuxNs2220 L} (h : ∀ τ, ∀ j < E.aux_sym_7328, f τ j = g τ j)
    (h' : ∀ τ, ∀ j < E.aux_sym_7328, f' τ j = g' τ j) (hT : E.algHomDef_125 f f') : E.algHomDef_125 g g' := by
  intro x y hx hy h1 h2
  exact hT x y hx hy (by rwa [h x.1 x.2 hx]) (by rwa [h' y.1 y.2 hy])

end aux_sym_10207.AuxNs3964.AuxNs6805

end
