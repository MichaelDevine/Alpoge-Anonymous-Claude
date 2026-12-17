module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasurableMeasureGalois8
public import Proofs.Measure.MeasureGaloisNumberFieldIff3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3630
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.MeasurableMeasureNs12

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L)

open Classical in
def algHomFinsetDef_5 (f : AuxNs2220 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : AuxNs2220 L :=
  fun τ j => if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) ∈ A then f τ j else 0

def algHomDef_63 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : AuxNs2220 L := algHomFinsetDef_5 E f {V}

open Classical in
def algHomFinsetDef_9 (v : AuxNs4072 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : AuxNs4072 L :=
  fun τ j k => if E.auxDef_12773 (τ, j) ∈ A then v τ j k else 0

theorem eq_of_alg_hom_lem_198 (v : AuxNs4072 L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    algHomFinsetDef_9 E v {V} = E.algHomDef_92 v V := by
  funext τ j k
  simp only [algHomFinsetDef_9, AuxNs3964.algHomDef_92]
  by_cases hV : E.auxDef_12773 (τ, j) = V
  · rw [if_pos (Finset.mem_singleton.2 hV), if_pos hV]
  · rw [if_neg (fun h => hV (Finset.mem_singleton.1 h)), if_neg hV]

theorem aux_eq_lem_12629 (v : AuxNs4072 L) : E.aux_sym_8338 (algHomFinsetDef_9 E v E.auxDef_252) = E.aux_sym_8338 v := by
  funext τ k μ
  unfold AuxNs3964.aux_sym_8338
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [algHomFinsetDef_9]
  rw [if_pos (mem_of_alg_hom_lem_38 E τ (Finset.mem_range.1 hj))]

open Classical in
theorem eq_of_alg_hom_finset_lem_4 (v : AuxNs4072 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.aux_sym_8338 (algHomFinsetDef_9 E v (insert V A)) = E.aux_sym_8338 (algHomFinsetDef_9 E v A) + E.aux_sym_8338 (E.algHomDef_92 v V) := by
  funext τ k μ
  simp only [Pi.add_apply, AuxNs3964.aux_sym_8338]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [algHomFinsetDef_9, AuxNs3964.algHomDef_92, Finset.mem_insert]
  by_cases h1 : E.auxDef_12773 (τ, j) = V
  · have h2 : E.auxDef_12773 (τ, j) ∉ A := h1 ▸ hV
    rw [if_pos (Or.inl h1), if_neg h2, if_pos h1, zero_mul, zero_add]
  · by_cases h2 : E.auxDef_12773 (τ, j) ∈ A
    · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1, zero_mul, add_zero]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h2, if_neg h1, zero_mul, zero_add]

theorem sum_eq_lem_384 (v : AuxNs4072 L) : E.aux_sym_8338 v = ∑ V ∈ E.auxDef_252, E.aux_sym_8338 (E.algHomDef_92 v V) := by
  classical
  funext τ k μ
  simp only [Finset.sum_apply, AuxNs3964.aux_sym_8338, AuxNs3964.algHomDef_92]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (mem_of_alg_hom_lem_38 E τ (Finset.mem_range.1 hj))]

theorem le_of_alg_hom_finset_lem {v : AuxNs4072 L} {f : AuxNs2220 L} (h : ∀ τ k μ, E.aux_sym_8338 v τ k μ ≤ E.aux_sym_205 f τ k μ)
    (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.aux_sym_8338 (algHomFinsetDef_9 E v A) τ k μ ≤ E.aux_sym_205 (algHomFinsetDef_5 E f A) τ k μ := by
  by_cases hμ : ∃ aux_sym_3336 < E.aux_sym_7328, μ ∈ E.aux_sym_3794 aux_sym_3336
  · obtain ⟨aux_sym_3336, hj0, h0⟩ := hμ
    have aux_sym_6589 := h τ k μ
    rw [eq_of_alg_hom_lem_214 E _ hj0 h0, lt_of_alg_hom_lem_4 E _ hj0 h0] at aux_sym_6589
    rw [eq_of_alg_hom_lem_214 E _ hj0 h0, lt_of_alg_hom_lem_4 E _ hj0 h0]
    simp only [algHomFinsetDef_9]
    by_cases hA : E.auxDef_12773 (τ, aux_sym_3336) ∈ A
    · have hc : algHomFinsetDef_5 E f A τ aux_sym_3336 = f τ aux_sym_3336 := by
        simp only [algHomFinsetDef_5]
        exact if_pos ⟨hj0, hA⟩
      rw [if_pos hA, hc]
      exact aux_sym_6589
    · rw [if_neg hA]
      exact zero_le
  · push_neg at hμ
    rw [eq_zero_of_alg_hom_lem_20 E _ hμ]
    exact zero_le

theorem of_alg_hom_finset_lem_7 {m : ℕ} {v : AuxNs4072 L} (h : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 v)) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :
    aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_8338 (algHomFinsetDef_9 E v A)) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, ha, hz⟩, ⟨hc, ho⟩, h1⟩ := h τ
  classical
  set S : Set ℝ := ⋃ j ∈ (Finset.range E.aux_sym_7328).filter (fun j => E.auxDef_12773 (τ, j) ∈ A), E.aux_sym_3794 j with hS
  have h_step_50624 : MeasurableSet S := Finset.measurableSet_biUnion _ fun j _ => measurable_lem_33 E j
  have h_step_5151 : ∀ {aux_sym_3336 : ℕ} {μ : ℝ}, aux_sym_3336 < E.aux_sym_7328 → μ ∈ E.aux_sym_3794 aux_sym_3336 → (μ ∈ S ↔ E.auxDef_12773 (τ, aux_sym_3336) ∈ A) := by
    intro aux_sym_3336 μ hj0 h0
    rw [hS, Set.mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, h_step_14393⟩
      have h_step_14430 := (Finset.mem_filter.1 hj).2
      by_cases h_step_34372 : j = aux_sym_3336
      · exact h_step_34372 ▸ h_step_14430
      · exact (aux_lem_16826 E h_step_34372 h_step_14393 h0).elim
    · intro hA
      exact ⟨aux_sym_3336, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, hA⟩, h0⟩
  have key : ∀ k, E.aux_sym_8338 (algHomFinsetDef_9 E v A) τ k = S.indicator (E.aux_sym_8338 v τ k) := by
    intro k
    funext μ
    by_cases hμ : ∃ aux_sym_3336 < E.aux_sym_7328, μ ∈ E.aux_sym_3794 aux_sym_3336
    · obtain ⟨aux_sym_3336, hj0, h0⟩ := hμ
      rw [eq_of_alg_hom_lem_214 E _ hj0 h0]
      simp only [algHomFinsetDef_9]
      by_cases hA : E.auxDef_12773 (τ, aux_sym_3336) ∈ A
      · rw [if_pos hA, Set.indicator_of_mem ((h_step_5151 hj0 h0).2 hA), eq_of_alg_hom_lem_214 E _ hj0 h0]
      · rw [if_neg hA, Set.indicator_of_notMem (fun hm' => hA ((h_step_5151 hj0 h0).1 hm'))]
    · push_neg at hμ
      rw [eq_zero_of_alg_hom_lem_20 E _ hμ]
      by_cases hS' : μ ∈ S
      · rw [Set.indicator_of_mem hS', eq_zero_of_alg_hom_lem_20 E _ hμ]
      · rw [Set.indicator_of_notMem hS']
  have hle : ∀ k μ, E.aux_sym_8338 (algHomFinsetDef_9 E v A) τ k μ ≤ E.aux_sym_8338 v τ k μ := by
    intro k μ
    rw [key]
    exact Set.indicator_le_self S _ μ
  refine ⟨⟨fun k => ?_, ⟨B, fun k μ => (hle k μ).trans (hB k μ)⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · rw [key]
    exact (hm k).indicator h_step_50624
  · rw [key, key]
    exact Set.indicator_le_indicator (ha k μ)
  · rw [key, hz k hk, Set.indicator_zero']
  · intro k i hi μ hμ μ' hμ'
    rw [key]
    have hiff : μ ∈ S ↔ μ' ∈ S := by
      rw [hS, Set.mem_iUnion₂, Set.mem_iUnion₂]
      simp only [aux_iff_lem_828 E hμ, aux_iff_lem_828 E hμ']
    by_cases h_step_19773 : μ ∈ S
    · rw [Set.indicator_of_mem h_step_19773, Set.indicator_of_mem (hiff.1 h_step_19773)]
      exact hc k i hi μ hμ μ' hμ'
    · rw [Set.indicator_of_notMem h_step_19773, Set.indicator_of_notMem (fun h' => h_step_19773 (hiff.2 h'))]
  · intro k μ hμ
    have h0 := ho k μ hμ
    rw [key]
    by_cases h_step_19773 : μ ∈ S
    · rw [Set.indicator_of_mem h_step_19773, h0]
    · rw [Set.indicator_of_notMem h_step_19773]

theorem aux_sym_7704 {m : ℕ} {f : AuxNs2220 L} (h : ∀ τ j, f τ j ≤ m) : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_205 f) := by
  intro τ
  have hle : ∀ k μ, E.aux_sym_205 f τ k μ ≤ 1 := by
    intro k μ
    by_cases hμ : ∃ aux_sym_3336 < E.aux_sym_7328, μ ∈ E.aux_sym_3794 aux_sym_3336
    · obtain ⟨aux_sym_3336, hj0, h0⟩ := hμ
      rw [lt_of_alg_hom_lem_4 E _ hj0 h0]
      split_ifs
      · exact le_refl _
      · exact zero_le
    · push_neg at hμ
      rw [eq_zero_of_alg_hom_lem_9 E _ hμ]
      exact zero_le
  refine ⟨⟨fun k => ?_, ⟨1, hle⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩, hle⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.aux_sym_7328, if k < f τ j then (E.aux_sym_3794 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hk : k < f τ j
    · simp only [hk, if_true]
      exact measurable_const.indicator (measurable_lem_33 E j)
    · simp only [hk, if_false]
      exact measurable_const
  · simp only [AuxNs3964.aux_sym_205]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : k + 1 < f τ j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      exact zero_le
  · funext μ
    simp only [AuxNs3964.aux_sym_205, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := h τ j
    rw [if_neg (by omega)]
  · intro k i hi μ hμ μ' hμ'
    simp only [AuxNs3964.aux_sym_205]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ E.aux_decl_89 j
    · rw [Set.indicator_of_mem ((aux_iff_lem_828 E hμ).2 hij),
        Set.indicator_of_mem ((aux_iff_lem_828 E hμ').2 hij), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h' => hij ((aux_iff_lem_828 E hμ).1 h')),
        Set.indicator_of_notMem (fun h' => hij ((aux_iff_lem_828 E hμ').1 h'))]
  · intro k μ hμ
    refine eq_zero_of_alg_hom_lem_9 E _ fun j hj hmem => ?_
    simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, hμt⟩ := hmem
    exact hμ t (aux_lt_lem_1010 E ht hj) hμt

open Classical in
theorem aux_lem_3766 {m : ℕ} {f : AuxNs2220 L} (h : ∀ τ j, f τ j ≤ m) (h0 : ∀ τ j, E.aux_sym_7328 ≤ j → f τ j = 0) :
    E.AuxNs423 m (E.aux_sym_134 f) f := by
  suffices H : ∀ (n : ℕ) (f : AuxNs2220 L), (∀ τ j, f τ j ≤ m) → (∀ τ j, E.aux_sym_7328 ≤ j → f τ j = 0) →
      E.aux_sym_134 f = n → E.AuxNs423 m n f from H _ f h h0 rfl
  intro n
  induction n with
  | zero =>
    intro f hm hz ht
    have hf : f = 0 := by
      funext τ j
      by_cases hj : j < E.aux_sym_7328
      · have h1 := (Finset.sum_eq_zero_iff.1 ht) τ (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
      · exact hz τ j (not_lt.1 hj)
    exact ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ τ j => Nat.zero_le _⟩, hf.symm⟩
  | succ n ih =>
    intro f hm hz ht
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.aux_sym_7328 ∧ 0 < f τ j := by
      by_contra aux_sym_8036
      push_neg at aux_sym_8036
      have : E.aux_sym_134 f = 0 := Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (aux_sym_8036 τ j (Finset.mem_range.1 hj))
      omega
    have h_step_42594 := eq_of_alg_hom_lem_172 E f τ hj (f τ j - 1)
    set f' : AuxNs2220 L := Function.update f τ (Function.update (f τ) j (f τ j - 1)) with hf'
    have hle : ∀ τ' j', f' τ' j' ≤ f τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2
          simp [hf']
        · simp [hf', Function.update_of_ne h2]
      · simp [hf', Function.update_of_ne h1]
    have h_step_25190 : E.aux_sym_134 f' = n := by omega
    obtain ⟨F', hF', h_step_14441⟩ := ih f' (fun τ' j' => (hle τ' j').trans (hm τ' j'))
      (fun τ' j' hj' => Nat.eq_zero_of_le_zero ((hle τ' j').trans (hz τ' j' hj').le)) h_step_25190
    refine ⟨fun i => if i = n + 1 then f else F' i, ⟨?_, fun i hi => ?_, fun i hi τ' j' => ?_⟩, if_pos rfl⟩
    · show (if (0 : ℕ) = n + 1 then f else F' 0) = 0
      rw [if_neg (show ¬ (0 : ℕ) = n + 1 by omega)]
      exact hF'.1
    · by_cases aux_sym_7472 : i = n
      · refine ⟨τ, j, hj, ?_⟩
        dsimp only
        rw [if_pos (show i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega), aux_sym_7472, h_step_14441]
        simp [hf', Nat.sub_add_cancel hpos]
      · dsimp only
        rw [if_neg (show ¬ i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]
        exact hF'.2.1 i (by omega)
    · dsimp only
      by_cases aux_sym_7472 : i = n + 1
      · rw [if_pos aux_sym_7472]
        exact hm τ' j'
      · rw [if_neg aux_sym_7472]
        exact hF'.2.2 i (by omega) τ' j'

theorem eq_of_alg_hom_lem_16 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.aux_sym_134 (algHomDef_63 E f V) = E.algHomFinsetSumDef_4 f V := by
  unfold AuxNs3964.aux_sym_134 AuxNs3964.algHomFinsetSumDef_4 algHomDef_63 algHomFinsetDef_5
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
  by_cases hV : E.auxDef_12773 (τ, j) = V
  · rw [if_pos ⟨Finset.mem_range.1 hj, Finset.mem_singleton.2 hV⟩, if_pos hV]
  · rw [if_neg (fun hc => hV (Finset.mem_singleton.1 hc.2)), if_neg hV]

theorem of_alg_hom_finset_lem_5 (f f' : AuxNs2220 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.algHomDef_125 (algHomFinsetDef_5 E f A) (algHomDef_63 E f' V) := by
  intro x y _ _ hfx hfy hxy
  simp only [algHomDef_63, algHomFinsetDef_5] at hfx hfy
  have hA : E.auxDef_12773 (x.1, x.2) ∈ A := by
    by_contra hn
    exact hfx (by rw [if_neg (fun hc => hn hc.2)])
  have hV' : E.auxDef_12773 (y.1, y.2) = V := by
    by_contra hn
    exact hfy (by rw [if_neg (fun hc => hn (Finset.mem_singleton.1 hc.2))])
  simp only [Prod.mk.eta] at hA hV'
  rw [hxy, hV'] at hA
  exact hV hA

theorem aux_le_lem_8173 {m : ℕ} {f : AuxNs2220 L} (hm : (m : ℝ) ≤ E.Z) (h : ∀ τ j, f τ j ≤ m) :
    (E.aux_sym_134 f : ℝ) ≤ E.Z ^ 3 / 4 := by
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h1 : E.aux_sym_134 f ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.aux_sym_7328 * m) := by
    unfold AuxNs3964.aux_sym_134
    calc ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, f τ j ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.aux_sym_7328, m :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => h τ j
      _ = _ := by simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (E.aux_sym_134 f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.aux_sym_7328 : ℝ) * m) := by exact_mod_cast h1
  have hd := alg_hom_card_le_lem_4 E
  have hK := aux_le_lem_3717 E
  calc (E.aux_sym_134 f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.aux_sym_7328 : ℝ) * m) := h2
    _ ≤ (E.Z / 4) * ((E.Z / 2) * E.Z) := by gcongr
    _ ≤ E.Z ^ 3 / 4 := by
      rw [show E.Z / 4 * (E.Z / 2 * E.Z) = E.Z ^ 3 / 8 by ring]
      linarith [pow_nonneg h_step_1054 3]

theorem card_le_lem_215 : (E.auxDef_252.card : ℝ) ≤ E.Z ^ 2 := by
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h1 : E.auxDef_252.card ≤ Fintype.card (L ≃ₐ[ℚ] L) * E.aux_sym_7328 := by
    classical
    unfold AuxNs3964.auxDef_252
    exact Finset.card_image_le.trans (le_of_eq (by simp [Finset.card_product]))
  have h2 : (E.auxDef_252.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328 := by exact_mod_cast h1
  have hd := alg_hom_card_le_lem_4 E
  have hK := aux_le_lem_3717 E
  calc (E.auxDef_252.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.aux_sym_7328 := h2
    _ ≤ (E.Z / 4) * (E.Z / 2) := by gcongr
    _ ≤ E.Z ^ 2 := by nlinarith

theorem aux_lem_20539 {m r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top) :
    E.AuxNs421 m r E.top := by
  refine ⟨hY, ?_, Or.inr rfl⟩
  have h_step_11329 := aux_le_lem_3580 E
  have aux_sym_5944 := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) ≤ E.Z := by linarith
  have hc : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have a2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a3 : E.Z * 10000 ≤ E.Z ^ 3 := by nlinarith
    have aux_sym_6135 := mul_le_mul_of_nonneg_left a2 (pow_nonneg h_step_1054 3)
    have : ((r + 2 * E.υ : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  show E.P ^ r * E.Υ ^ 2 ≤ E.top
  unfold AuxNs3964.Υ AuxNs3964.top
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right E.p.1.P.prop.pos (by omega)

theorem aux_eq_lem_15798 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : aux_sym_1797 → aux_sym_8728 E.w.D E.top)
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) : E.aux_sym_81 r (E.aux_decl_914 r X H) = E.aux_sym_81 r X := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (aux_le_lem_6959 E hr)
  have e : ∀ n : ℕ, ((n % E.top : ℕ) : ZMod (E.P ^ r)) = (n : ZMod (E.P ^ r)) :=
    fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd)
  funext o j
  rw [zmod_eq_lem_172 E r (E.aux_decl_914 r X H)]
  simp only [AuxNs3964.aux_decl_914]
  rw [ZMod.val_natCast, e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem aux_lem_31301 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : aux_sym_1797 → aux_sym_8728 E.w.D E.top)
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 (fun o => (X o, H o))) : AuxNs2909 (E.aux_decl_914 r X H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := aux_sym_155 E hr
  have aux_sym_3777 := aux_lem_5862 E hr X H h
  obtain ⟨hu, -⟩ := aux_sym_10207.AuxNs205.aux_decl_914 (E.aux_sym_81 r X) H aux_sym_3777
  have key : ∀ (N : ℕ) [NeZero N], N = E.P ^ r * E.auxDef_6353 r →
      AuxNs2909 (fun o (j : E.w.D) => ((((E.aux_sym_81 r X o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    convert hu
  exact key E.top htop

end aux_sym_10207.AuxNs3964.AuxNs3630

end

