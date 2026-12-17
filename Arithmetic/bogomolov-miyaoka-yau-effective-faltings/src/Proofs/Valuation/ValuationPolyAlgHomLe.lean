import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.ValuationPolyNs3

open Polynomial
open scoped NNReal

theorem card_prod_le_of_finset_lem_5 {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (S : Finset ι) (δ : ι → Γ)
    (τ ρ : Γ) (m : ℕ) (hI : ∀ l ∈ S, δ l ≤ τ → δ l ≤ ρ) (aux_sym_5952 : ∀ l ∈ S, ¬δ l ≤ τ → ρ ≤ δ l) :
    ∏ l ∈ S, max ρ (δ l) ^ m =
      ρ ^ ((S.filter fun l => δ l ≤ τ).card * m) * ∏ l ∈ S.filter (fun l => ¬δ l ≤ τ), δ l ^ m := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun l => δ l ≤ τ)]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => ρ ^ m) fun l hl => by
      rw [Finset.mem_filter] at hl
      rw [max_eq_left (hI l hl.1 hl.2)], Finset.prod_const, ← pow_mul, mul_comm]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [Finset.mem_filter] at hl
    rw [max_eq_right (aux_sym_5952 l hl.1 hl.2)]

theorem aux_le_lem_5576 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  simpa [inv_mul_cancel_left₀ hc] using h'

theorem aux_le_lem_2183 {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (S : Finset ι) (δ : ι → Γ)
    (τ γ : Γ) (m j : ℕ) (hδ : ∀ l ∈ S, δ l ≠ 0) (hS : S.Nonempty)
    (aux_sym_8921 : γ ≠ 0 → j ≤ S.card * m)
    (H : ∀ j' ∈ S, γ * δ j' ^ j ≤ ∏ l ∈ S, max (δ j') (δ l) ^ m) :
    γ * τ ^ j ≤ ∏ l ∈ S, max τ (δ l) ^ m := by
  by_cases hγ : γ = 0
  · rw [hγ, zero_mul]; exact zero_le
  set I := S.filter fun l => δ l ≤ τ with h_step_23368
  set J := S.filter fun l => ¬δ l ≤ τ with h_step_5234
  set P := ∏ l ∈ J, δ l ^ m with h_step_45036
  have h_step_40753 : ∏ l ∈ S, max τ (δ l) ^ m = τ ^ (I.card * m) * P :=
    card_prod_le_of_finset_lem_5 S δ τ τ m (fun _ _ h => h) (fun _ _ h => (not_le.mp h).le)
  rw [h_step_40753]
  by_cases hA : J.Nonempty ∧ I.card * m ≤ j
  · obtain ⟨h_step_6023, hle⟩ := hA
    obtain ⟨j', h_step_11689, aux_sym_2099⟩ := J.exists_min_image δ h_step_6023
    have h_step_18835 : j' ∈ S := (Finset.mem_filter.mp h_step_11689).1
    have h_step_35352 : τ ≤ δ j' := (not_le.mp (Finset.mem_filter.mp h_step_11689).2).le
    have hsplit : ∏ l ∈ S, max (δ j') (δ l) ^ m = δ j' ^ (I.card * m) * P :=
      card_prod_le_of_finset_lem_5 S δ τ (δ j') m (fun _ _ h => h.trans h_step_35352)
        (fun l hl h => aux_sym_2099 l (Finset.mem_filter.mpr ⟨hl, h⟩))
    have H' := H j' h_step_18835
    rw [hsplit] at H'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    have aux_sym_8036 : δ j' ^ (I.card * m) ≠ 0 := pow_ne_zero _ (hδ j' h_step_18835)
    have h1 : γ * δ j' ^ e ≤ P := by
      rw [pow_add] at H'
      have : δ j' ^ (I.card * m) * (γ * δ j' ^ e) ≤ δ j' ^ (I.card * m) * P := by
        calc δ j' ^ (I.card * m) * (γ * δ j' ^ e) = γ * (δ j' ^ (I.card * m) * δ j' ^ e) := by
              rw [mul_left_comm]
          _ ≤ δ j' ^ (I.card * m) * P := H'
      exact aux_le_lem_5576 aux_sym_8036 this
    calc γ * τ ^ (I.card * m + e) = τ ^ (I.card * m) * (γ * τ ^ e) := by rw [pow_add]; ac_rfl
      _ ≤ τ ^ (I.card * m) * (γ * δ j' ^ e) := by gcongr
      _ ≤ τ ^ (I.card * m) * P := by gcongr
  · have hIn : I.Nonempty := by
      by_contra hI
      rw [Finset.not_nonempty_iff_eq_empty] at hI
      apply hA
      refine ⟨?_, by rw [hI]; simp⟩
      obtain ⟨l, hl⟩ := hS
      by_cases h : δ l ≤ τ
      · exact absurd (Finset.mem_filter.mpr ⟨hl, h⟩) (hI ▸ Finset.notMem_empty l)
      · exact ⟨l, Finset.mem_filter.mpr ⟨hl, h⟩⟩
    have hle : j ≤ I.card * m := by
      by_cases h_step_6023 : J.Nonempty
      · exact (not_le.mp fun h => hA ⟨h_step_6023, h⟩).le
      · rw [Finset.not_nonempty_iff_eq_empty] at h_step_6023
        have hIS : I = S := by
          rw [h_step_23368, Finset.filter_eq_self]
          intro l hl
          by_contra h
          have : l ∈ J := Finset.mem_filter.mpr ⟨hl, h⟩
          rw [h_step_6023] at this
          exact Finset.notMem_empty l this
        rw [hIS]; exact aux_sym_8921 hγ
    obtain ⟨j', h_step_44456, hmax⟩ := I.exists_max_image δ hIn
    have h_step_18835 : j' ∈ S := (Finset.mem_filter.mp h_step_44456).1
    have h_step_26179 : δ j' ≤ τ := (Finset.mem_filter.mp h_step_44456).2
    have hsplit : ∏ l ∈ S, max (δ j') (δ l) ^ m = δ j' ^ (I.card * m) * P :=
      card_prod_le_of_finset_lem_5 S δ τ (δ j') m (fun l hl h => hmax l (Finset.mem_filter.mpr ⟨hl, h⟩))
        (fun _ _ h => h_step_26179.trans (not_le.mp h).le)
    have H' := H j' h_step_18835
    rw [hsplit] at H'
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he] at H' ⊢
    have h1 : γ ≤ δ j' ^ e * P := by
      have : δ j' ^ j * γ ≤ δ j' ^ j * (δ j' ^ e * P) := by
        calc δ j' ^ j * γ = γ * δ j' ^ j := mul_comm _ _
          _ ≤ δ j' ^ (j + e) * P := H'
          _ = δ j' ^ j * (δ j' ^ e * P) := by rw [pow_add, mul_assoc]
      exact aux_le_lem_5576 (pow_ne_zero _ (hδ j' h_step_18835)) this
    calc γ * τ ^ j ≤ δ j' ^ e * P * τ ^ j := by gcongr
      _ ≤ τ ^ e * P * τ ^ j := by gcongr
      _ = τ ^ (j + e) * P := by rw [pow_add]; ac_rfl

theorem alg_hom_iff_of_valuation_nnreal_lem {k K : Type} [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0)
    (V : ValuationSubring K) (hV : ∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) (a a' : k) :
    β a ≤ β a' ↔ V.valuation (algebraMap k K a) ≤ V.valuation (algebraMap k K a') := by
  by_cases ha' : a' = 0
  · subst ha'
    simp
  have h1 : β a' ≠ 0 := (Valuation.ne_zero_iff β).mpr ha'
  have h2 : V.valuation (algebraMap k K a') ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap k K).injective).mpr ha')
  rw [← div_le_one₀ (pos_iff_ne_zero.mpr h1), ← Valuation.map_div, ← hV,
    ← V.valuation_le_one_iff, map_div₀, Valuation.map_div, div_le_one₀ (pos_iff_ne_zero.mpr h2)]

theorem aux_lem_21698 {k K : Type} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K) (x : K)
    (c c' : k) (h_step_42453 : V.valuation (x - algebraMap k K c) ≤ V.valuation (x - algebraMap k K c')) :
    V.valuation (x - algebraMap k K c') =
      max (V.valuation (x - algebraMap k K c)) (V.valuation (algebraMap k K (c - c'))) := by
  have he : x - algebraMap k K c' = (x - algebraMap k K c) + algebraMap k K (c - c') := by
    rw [map_sub]; ring
  rw [he]
  by_cases h : V.valuation (x - algebraMap k K c) = V.valuation (algebraMap k K (c - c'))
  · rw [← h, max_self]
    refine le_antisymm ?_ ?_
    · exact (Valuation.map_add _ _ _).trans (by rw [← h, max_self])
    · rw [← he]; exact h_step_42453
  · exact Valuation.map_add_of_distinct_val _ h

theorem poly_alg_hom_eq_lem_7 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) (c : k) (p : k[X]) :
    aeval x p = ∑ j ∈ Finset.range ((taylor c p).natDegree + 1),
      algebraMap k K ((taylor c p).coeff j) * (x - algebraMap k K c) ^ j := by
  have h : aeval x p = aeval (x - algebraMap k K c) (taylor c p) := by
    rw [taylor_apply, aeval_comp]; simp
  rw [h, aeval_eq_sum_range]
  simp only [Algebra.smul_def]

end aux_sym_5167.AuxNs6225.Val.ValuationPolyNs3

namespace aux_sym_5167.AuxNs6225.Val

open Polynomial ValuationPolyNs3
open scoped NNReal

theorem aux_lem_11161 : auxDef_9304 := by
  intro hPL k K _ _ _ β V x s m b i p hV hb hs hx aux_sym_8921 h_step_42453 h_step_38659
  set t := x - algebraMap k K (b i) with h_step_40009
  set S := Finset.univ.erase i with h_step_38171
  set q := taylor (b i) p with h_step_4024
  have ht : t ≠ 0 := sub_ne_zero.mpr (hx _)
  have h_step_8747 : ∀ l ∈ S, b i - b l ≠ 0 := fun l hl =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (hb h).symm
  have hSc : S.card = s - 1 := by
    rw [h_step_38171, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hSn : S.Nonempty := by
    rw [← Finset.card_pos, hSc]; omega
  have hD : ∀ l, x - algebraMap k K (b l) ≠ 0 := fun l => sub_ne_zero.mpr (hx _)
  have h_step_50115 : V.valuation ((∏ l ∈ S, (x - algebraMap k K (b l))) ^ m) =
      ∏ l ∈ S, max (V.valuation t) (V.valuation (algebraMap k K (b i - b l))) ^ m := by
    rw [map_pow, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [aux_lem_21698 V x (b i) (b l) (h_step_42453 l)]
  have h_step_31870 : (∏ l ∈ S, (x - algebraMap k K (b l))) ^ m ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => hD l)
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h_step_31870)),
    h_step_50115, poly_alg_hom_eq_lem_7 x (b i) p]
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [map_mul, map_pow]
  refine aux_le_lem_2183 S (fun l => V.valuation (algebraMap k K (b i - b l))) (V.valuation t) (V.valuation (algebraMap k K (q.coeff j))) m j
    (fun l hl => (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (h_step_8747 l hl)))
    hSn ?_ ?_
  · intro hγ
    have hc : q.coeff j ≠ 0 := fun h => hγ (by rw [h, map_zero, map_zero])
    have := le_natDegree_of_ne_zero hc
    rw [h_step_4024, natDegree_taylor] at this
    rw [hSc]; omega
  · intro j' hj'
    have h_step_11210 : j' ≠ i := (Finset.mem_erase.mp hj').1
    set d := b i - b j' with h_step_14440
    have hd : d ≠ 0 := h_step_8747 j' hj'
    have hρ : (0 : ℝ) < (β d : ℝ) := by
      rw [NNReal.coe_pos, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff β).mpr hd
    have hc := (hPL k β (b i) (β d) hρ).coeff p j
    have hg := h_step_38659 j' h_step_11210
    set e : k → k := fun a => if β d ≤ β a then a else d with h_step_43349
    have he : ∀ a, β (e a) = max (β d) (β a) := fun a => by
      by_cases h : β d ≤ β a
      · simp [h_step_43349, h]
      · simp [h_step_43349, h, max_eq_left (not_le.mp h).le]
    have h_step_45439 : ∀ a, V.valuation (algebraMap k K (e a)) = max (V.valuation (algebraMap k K d)) (V.valuation (algebraMap k K a)) := fun a => by
      by_cases h : β d ≤ β a
      · have h' := (alg_hom_iff_of_valuation_nnreal_lem β V hV d a).mp h
        simp [h_step_43349, h, h']
      · have h' : ¬ V.valuation (algebraMap k K d) ≤ V.valuation (algebraMap k K a) := fun h' => h ((alg_hom_iff_of_valuation_nnreal_lem β V hV d a).mpr h')
        simp [h_step_43349, h, max_eq_left (not_le.mp h').le]
    have hR : β (q.coeff j * d ^ j) ≤ β (∏ l ∈ S, e (b i - b l) ^ m) := by
      have h1 : ((β (q.coeff j) * β d ^ j : ℝ≥0) : ℝ) ≤ ((∏ l ∈ S, max (β d) (β (b i - b l))) ^ m : ℝ≥0) := by
        push_cast
        exact hc.trans (by exact_mod_cast hg)
      rw [map_mul, map_pow, map_prod]
      simp only [map_pow, he]
      rw [Finset.prod_pow]
      exact_mod_cast h1
    have hV' := (alg_hom_iff_of_valuation_nnreal_lem β V hV _ _).mp hR
    simp only [map_mul, map_pow, map_prod] at hV'
    simpa only [h_step_45439] using hV'

end aux_sym_5167.AuxNs6225.Val
