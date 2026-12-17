module
public import Proofs.Measure.MeasurableMeasureFilterEq14
public import Proofs.Measure.MeasurePrimeFilterLe6
public import Proofs.Measure.MeasureLogNnreal11
import Proofs.Measure.MeasureDistSqrt2
import Proofs.Measure.MeasureDistNnrealLe5
import Proofs.Measure.MeasurableMeasureIntegrable65

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter


private theorem card_lem_12 {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card ≤ v := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · exact fun c hc => by simpa using hc
    · exact fun b hb => by simpa using hb
    · exact fun c _ => by simp
    · exact fun b _ => by simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card
      ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ v := by
        rw [Nat.card_Ico]
        omega

private theorem finset_card_le_of_zmod_lem_7 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (aux_sym_6589 : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · exact fun x hx => by simpa using hx
    · exact fun x hx => by simpa using hx
    · exact fun x _ => by simp
    · exact fun x _ => by simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, aux_sym_6589]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_lem_12 (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem bijective_of_zmod_lem {κ m N N₁ : ℕ} {𝓔 : Finset (AuxStruct196 κ m → ℤ)} (D : AuxStruct196 κ m → ZMod N₁) :
    Function.Bijective fun x : aux_sym_8954 𝓔 N => zmodFinsetDef_5 (N₁ := N₁) x D :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight fun α => (((D α).val : ℕ) : ZMod N))).bijective

private theorem of_zmod_finset_lem_5 {κ m N Q N₁ : ℕ} [NeZero Q] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    (x : aux_sym_8954 𝓔 N) (d : AuxStruct196 κ m → ZMod Q) (d₁ : AuxStruct196 κ m → ZMod N₁)
    (h : ∀ α, (d α).val + (d₁ α).val < Q) :
    zmodFinsetDef_5 (N₁ := Q) (zmodFinsetDef_5 (N₁ := N₁) x d₁) d =
      zmodFinsetDef_5 (N₁ := Q) x (fun α => aux_sym_7357.zmodDef_178 Q N₁ (d α) (d₁ α)) := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := h α
  have aux_sym_6589 : (d α + (((d₁ α).val : ℕ) : ZMod Q)).val = (d α).val + (d₁ α).val := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hα),
      Nat.mod_eq_of_lt hα]
  simp only [zmodFinsetDef_5, zmodDef_292, aux_sym_7357.zmodDef_178]
  rw [aux_sym_6589]
  push_cast
  ring

open Classical in
private theorem finset_card_le_lem_15 {κ m N Q N₁ : ℕ} [NeZero N] [NeZero Q] [NeZero N₁] (𝓔 : Finset (AuxStruct196 κ m → ℤ))
    {τ : ℝ} (hτ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q) :
    ((Finset.univ.filter fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁) =>
        zmodFinsetDef_5 (N₁ := Q) (zmodFinsetDef_5 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          zmodFinsetDef_5 (N₁ := Q) p.1 (fun α => aux_sym_7357.zmodDef_178 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      τ * (Fintype.card (aux_sym_8954 𝓔 N) * Fintype.card (AuxStruct196 κ m → ZMod Q) *
        Fintype.card (AuxStruct196 κ m → ZMod N₁)) := by
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let S : AuxStruct196 κ m → Finset (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => Q ≤ (p.2.1 β).val + (p.2.2 β).val
  have hS : ∀ β, Q * (S β).card ≤
      N₁ * Fintype.card (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁)) :=
    fun β => finset_card_le_of_zmod_lem_7
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.addRight (Pi.single β c : AuxStruct196 κ m → ZMod Q)) (Equiv.refl _)))
      (fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁) => p.2.1 β)
      (fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁) => (p.2.2 β).val) N₁
      (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have h_step_53277 : Fintype.card (AuxStruct196 κ m) = κ * (m + 1) := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (aux_sym_8954 𝓔 N) : ℝ) * Fintype.card (AuxStruct196 κ m → ZMod Q) *
      Fintype.card (AuxStruct196 κ m → ZMod N₁) =
      (Fintype.card (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁)) : ℝ) := by
    push_cast [Fintype.card_prod]
    ring
  rw [hP]
  have hsum : Q * ∑ β, (S β).card ≤
      κ * (m + 1) * N₁ * Fintype.card (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, Q * (S β).card
        ≤ ∑ _β : AuxStruct196 κ m, N₁ * Fintype.card (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, h_step_53277, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁) =>
        zmodFinsetDef_5 (N₁ := Q) (zmodFinsetDef_5 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          zmodFinsetDef_5 (N₁ := Q) p.1 (fun α => aux_sym_7357.zmodDef_178 Q N₁ (p.2.1 α) (p.2.2 α))).card ≤
      ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra aux_sym_8036
    simp only [not_exists, not_le] at aux_sym_8036
    exact hp (of_zmod_finset_lem_5 p.1 p.2.1 p.2.2 aux_sym_8036)
  have h_step_7688 : (Q : ℝ) * ((Finset.univ.filter
        fun p : aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁) =>
          zmodFinsetDef_5 (N₁ := Q) (zmodFinsetDef_5 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
            zmodFinsetDef_5 (N₁ := Q) p.1 (fun α => aux_sym_7357.zmodDef_178 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) *
        Fintype.card (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcard).trans hsum
  have h_step_27790 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (aux_sym_8954 𝓔 N × (AuxStruct196 κ m → ZMod Q) × (AuxStruct196 κ m → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hQ
  calc _ ≤ _ := h_step_7688
    _ ≤ _ := h_step_27790
    _ = _ := by ring

private theorem indicator_sum_eq_of_nnreal_lem (g : aux_sym_6503) (s : Finset ℕ) (c : ℕ → ℝ≥0) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) :
    ∑ i' ∈ s, c i' * (g.aux_sym_2084 i').indicator 1 μ = if i ∈ s then c i else 0 := by
  have h_step_12338 : ∀ i', c i' * (g.aux_sym_2084 i').indicator 1 μ = if i = i' then c i' else 0 := by
    intro i'
    by_cases h : i = i'
    · subst h
      simp [hμ]
    · have hn : μ ∉ g.aux_sym_2084 i' := fun h' => Set.disjoint_left.mp (g.aux_lem_23971 h) hμ h'
      simp [h, hn]
  rw [Finset.sum_congr rfl (fun i' _ => h_step_12338 i'), Finset.sum_ite_eq]

private theorem indicator_sum_eq_zero_of_nnreal_lem (g : aux_sym_6503) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i ∈ s, μ ∉ g.aux_sym_2084 i) : ∑ i' ∈ s, c i' * (g.aux_sym_2084 i').indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i hi]

private theorem mem_of_nnreal_finset_lem (g : aux_sym_6503) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (h : ∑ i' ∈ s, c i' * (g.aux_sym_2084 i').indicator 1 μ ≠ 0) : ∃ i ∈ s, μ ∈ g.aux_sym_2084 i := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  exact h (indicator_sum_eq_zero_of_nnreal_lem g s c aux_sym_8036)

private theorem nnreal_finset_le_lem_11 (g : aux_sym_6503) {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ m) (j : ℕ) (μ : ℝ) :
    nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α j μ = ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565),
      (fun i => if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) i *
        (g.aux_sym_2084 i).indicator 1 μ := rfl

private theorem nnreal_le_lem_64 {κ m : ℕ} (i₀ i : ℕ) (α : AuxStruct196 κ m) (j : ℕ) :
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
  split_ifs
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have h5 : (0 : ℝ≥0) < 5 * m := by positivity
      rw [div_le_one h5]
      have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
      exact this.trans (le_mul_of_one_le_left zero_le (by norm_num))
  · exact le_rfl
  · exact zero_le

private theorem finset_ne_zero_lem_17 {g : aux_sym_6503} {i₀ kl aux_sym_2565 κ m : ℕ} (hK : i₀ + aux_sym_2565 ≤ g.K) (α : AuxStruct196 κ m) :
    aux_sym_9833.AuxNs5949 m (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α) ∧ g.AuxNs4445 (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α) ∧ (∀ j μ, nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α j μ ≤ 1) ∧
      (∀ j μ, nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i) := by
  have hle : ∀ j μ, nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α j μ ≤ 1 := by
    intro j μ
    rw [nnreal_finset_le_lem_11]
    by_cases h : ∃ i, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi⟩ := h
      rw [indicator_sum_eq_of_nnreal_lem g _ _ hi]
      by_cases hs : i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565)
      · simp only [hs, ↓reduceIte]
        exact nnreal_le_lem_64 i₀ i α j
      · simp only [hs, ↓reduceIte]
        exact zero_le
    · push Not at h
      rw [indicator_sum_eq_zero_of_nnreal_lem g _ _ fun i _ => h i]
      exact zero_le
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    hle, fun j μ h => ?_⟩
  · unfold nnrealFinsetIndicatorDef_8
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · rw [nnreal_finset_le_lem_11, nnreal_finset_le_lem_11]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
    dsimp only
    split_ifs <;> first | (gcongr; omega) | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [nnreal_finset_le_lem_11]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : m - (α.2 : ℕ) - j = 0 := by omega
    simp only [h0, Nat.cast_zero, zero_div]
    split_ifs <;> first | omega | simp
  · rw [nnreal_finset_le_lem_11, nnreal_finset_le_lem_11, indicator_sum_eq_of_nnreal_lem g _ _ hμ, indicator_sum_eq_of_nnreal_lem g _ _ hμ']
  · rw [nnreal_finset_le_lem_11]
    refine indicator_sum_eq_zero_of_nnreal_lem g _ _ fun i hi => hμ i ?_
    rw [Finset.mem_Ico] at hi
    omega
  · rw [nnreal_finset_le_lem_11] at h
    exact mem_of_nnreal_finset_lem g _ _ h

private theorem finset_ne_zero_lem_3 {g : aux_sym_6503} {i₀ kl aux_sym_2565 m : ℕ} (hK : i₀ + aux_sym_2565 ≤ g.K) (row : ℕ) :
    aux_sym_9833.AuxNs5949 m (nnrealDef_218 g i₀ kl aux_sym_2565 m m row) ∧ g.AuxNs4445 (nnrealDef_218 g i₀ kl aux_sym_2565 m m row) ∧
      (∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m m row j μ ≤ 1) ∧
      (∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m m row j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i) := by
  obtain ⟨h1, h2, h3⟩ := aux_le_lem_164 (kl := kl) (m := m) hK (n := m) le_rfl m row
  obtain ⟨-, -, aux_sym_3145⟩ := aux_eq_zero_lem_104 (kl := kl) hK (n := m) (k := m) (row := row) le_rfl
  refine ⟨h1, h2, fun j μ => (h3 j μ).trans ?_, fun j μ h => ?_⟩
  · rcases aux_sym_3145 j μ with h | h <;> rw [h]
    exact zero_le
  · have hs : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ ≠ 0 := by
      intro h0
      exact h (le_antisymm ((h3 j μ).trans h0.le) zero_le)
    unfold nnrealFinsetIndicatorDef_4 at hs
    obtain ⟨i, hi, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply aux_sym_8036
    split_ifs <;> simp [hμ]

private theorem log_le_lem_840 {T : ℝ} (hT : 100 ≤ T)
    (h_step_4520 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {Q : ℕ} (h_step_17208 : 0 < Q)
    (hQ : Real.log Q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q' Q₂ : ℕ, 0 < Q' ∧ 0 < Q₂ ∧ (Q : ℝ) * T ^ 10 ≤ Q' ∧ (Q' : ℝ) * T ^ 10 ≤ Q₂ ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q' ∧ Real.log Q' ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
  set E := Real.exp (T ^ (1 / 2000 : ℝ)) with h_step_41183
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_4735 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h_step_4308 : 0 < E := Real.exp_pos _
  have h_step_8625 : 0 ≤ Real.log T := Real.log_nonneg aux_sym_9572
  have h_step_852 : (Q : ℝ) ≤ E := by
    rw [← Real.exp_log (Nat.cast_pos.mpr h_step_17208)]
    exact Real.exp_le_exp.mpr hQ
  have h_step_53901 : (100 : ℝ) ≤ T ^ 10 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_44386 : T ^ 20 = T ^ 10 * T ^ 10 := by ring
  have h_step_54683 : T ^ 21 = T ^ 20 * T := by ring
  have hA : 0 ≤ E * T ^ 10 := by positivity
  have hB1 : 1 ≤ E * T ^ 21 := one_le_mul_of_one_le_of_one_le aux_sym_4735 (one_le_pow₀ aux_sym_9572)
  set Q' := ⌈E * T ^ 10⌉₊ with h_step_13088
  set Q₂ := ⌊E * T ^ 21⌋₊ with h_step_7258
  have h_step_10495 : E * T ^ 10 ≤ Q' := Nat.le_ceil _
  have h_step_6151 : (Q' : ℝ) < E * T ^ 10 + 1 := Nat.ceil_lt_add_one hA
  have h_step_50756 : E * T ^ 21 - 1 < Q₂ := Nat.sub_one_lt_floor _
  have h_step_52998 : (Q₂ : ℝ) ≤ E * T ^ 21 := Nat.floor_le (by linarith)
  have h_step_23059 : (0 : ℝ) < Q' := lt_of_lt_of_le (by positivity) h_step_10495
  have aux_sym_5024 : (Q' : ℝ) * T ^ 10 ≤ Q₂ := by
    have h1 : (Q' : ℝ) * T ^ 10 ≤ (E * T ^ 10 + 1) * T ^ 10 :=
      mul_le_mul_of_nonneg_right h_step_6151.le (by positivity)
    have h2 : T ^ 10 + 1 ≤ T ^ 20 := by nlinarith
    have h3 : T ^ 20 ≤ E * T ^ 20 * (T - 1) := by
      have : 1 ≤ E * (T - 1) := by nlinarith
      nlinarith [pow_pos aux_sym_4786 20]
    have h4 : (E * T ^ 10 + 1) * T ^ 10 ≤ E * T ^ 21 - 1 := by
      rw [h_step_54683]
      nlinarith
    linarith
  have h_step_9729 : (0 : ℝ) < Q₂ := by
    have : (0 : ℝ) < (Q' : ℝ) * T ^ 10 := by positivity
    linarith
  have h_step_46498 : (Q' : ℝ) ≤ Q₂ := by
    have : (Q' : ℝ) ≤ (Q' : ℝ) * T ^ 10 := le_mul_of_one_le_right h_step_23059.le (by linarith)
    linarith
  have h_step_7720 : Real.log E = T ^ (1 / 2000 : ℝ) := Real.log_exp _
  have hlo : T ^ (1 / 2000 : ℝ) ≤ Real.log Q' := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2000 : ℝ) + 10 * Real.log T := by linarith
      _ = Real.log (E * T ^ 10) := by
        rw [Real.log_mul h_step_4308.ne' (by positivity), h_step_7720, Real.log_pow]
        push_cast
        ring
      _ ≤ Real.log Q' := Real.log_le_log (by positivity) h_step_10495
  have hhi : Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
    calc Real.log Q₂ ≤ Real.log (E * T ^ 21) := Real.log_le_log h_step_9729 h_step_52998
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul h_step_4308.ne' (by positivity), h_step_7720, Real.log_pow]
        push_cast
        ring
      _ ≤ _ := h_step_4520
  have hmono : Real.log Q' ≤ Real.log Q₂ := Real.log_le_log h_step_23059 h_step_46498
  exact ⟨Q', Q₂, by exact_mod_cast h_step_23059, by exact_mod_cast h_step_9729,
    (mul_le_mul_of_nonneg_right h_step_852 (by positivity)).trans h_step_10495, aux_sym_5024, hlo, hmono.trans hhi, hlo.trans hmono, hhi⟩

theorem log_nnreal_le_lem_29 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {κ m N Q N₁ i₀ kl aux_sym_2565 : ℕ} [NeZero N]
    [NeZero Q] [NeZero N₁] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {ξ : AuxStruct302 w (aux_sym_8954 𝓔 N)} {δ S Λ e τ : ℝ},
    aux_sym_7357.auxDef_12108 sc → m ≤ sc.n → i₀ + aux_sym_2565 ≤ g.K →
    sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    AuxNs2680 w sc g i₀ kl aux_sym_2565 m Q →
    (N₁ : ℝ) * sc.T ^ c ≤ Q → Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (ζ₁ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc Q (nnrealDef_218 g i₀ kl aux_sym_2565 m m α.2))
      (ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc N₁ (nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α)),
    (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ₁ α)) → (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
    Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := Q)) ξ (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302)) δ →
    AuxNs207.AuxNs462 ξ S Λ e → 0 ≤ τ → τ ≤ 1 → ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q →
    Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) ξ (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
      (2 * δ + 2 * (5 * m * (aux_sym_7357.aux_decl_302 sc 2 * √((κ * (m + 1) : ℕ) : ℝ))) + e + Λ * aux_sym_406 τ S) := by
  obtain ⟨c₀, hc₀⟩ := aux_sym_7357.aux_le_lem_5506
  refine ⟨c₀, ?_⟩
  intro w sc g κ m N Q N₁ i₀ kl aux_sym_2565 _ _ _ 𝓔 ξ δ S Λ e τ h_step_50137 _ hK h_step_4520 hsup h_step_3798 h_step_6634 ζ₁ ζ hζ₁ hζ h₁ hM
    h_step_13602 hτ₁ hτ
  obtain ⟨Q', Q₂, h_step_54612, h_step_11263, hQQ', h_step_46498, h_step_50089, h_step_9441, h_step_43926, h_step_7687⟩ :=
    log_le_lem_840 sc.aux_sym_5686 h_step_4520 (NeZero.pos Q) h_step_6634
  have : NeZero Q' := ⟨h_step_54612.ne'⟩
  have : NeZero Q₂ := ⟨h_step_11263.ne'⟩
  have hper : ∀ α : AuxStruct196 κ m, Le (aux_sym_7357.zmodDef_178 Q N₁) (ζ₁ α).toAuxStruct302 (ζ α).toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 2) := by
    intro α
    obtain ⟨aux_sym_4153, aux_sym_2090, aux_sym_8664, ha4⟩ := finset_ne_zero_lem_3 (kl := kl) (m := m) hK α.2
    obtain ⟨hb1, hb2, h_step_52102, h_step_34045⟩ := finset_ne_zero_lem_17 (kl := kl) hK α
    have h_step_49188 := hsup _ aux_sym_4153 aux_sym_2090 aux_sym_8664 ha4
    have h_step_43592 := hsup _ hb1 hb2 h_step_52102 h_step_34045
    exact hc₀ (aux_le_lem_2750 α) (h_step_49188.1 Q' h_step_50089 h_step_9441).some (h_step_43592.1 Q' h_step_50089 h_step_9441).some
      (h_step_49188.1 Q₂ h_step_43926 h_step_7687).some (hζ₁ α) (hζ α) h_step_3798 hQQ' h_step_46498 h_step_7687 h_step_9441 h_step_50137
  have hpi : Le (fun (a : AuxStruct196 κ m → ZMod Q) (d : AuxStruct196 κ m → ZMod N₁) α => aux_sym_7357.zmodDef_178 Q N₁ (a α) (d α))
      (AuxStruct302.aux_decl_151 fun α => (ζ₁ α).toAuxStruct302) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
      (Real.sqrt (∑ _α : AuxStruct196 κ m, aux_sym_7357.aux_decl_302 sc 2 ^ 2)) :=
    AuxNs207.sqrt_sum_lem_2 (act := fun _ => aux_sym_7357.zmodDef_178 Q N₁) hper
  have hch : Le (zmodFinsetDef_5 (𝓔 := 𝓔) (N₁ := N₁)) ξ
      (AuxStruct302.smul (5 * m : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302))
      (2 * δ + 2 * (((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : AuxStruct196 κ m, aux_sym_7357.aux_decl_302 sc 2 ^ 2)) + e +
        Λ * aux_sym_406 τ S) :=
    AuxNs207.aux_lem_18612 (act := fun x d => zmodFinsetDef_5 (N₁ := Q) x d)
      (aux_sym_9388 := fun (a : AuxStruct196 κ m → ZMod Q) (d : AuxStruct196 κ m → ZMod N₁) α => aux_sym_7357.zmodDef_178 Q N₁ (a α) (d α))
      (h_step_36454 := fun x d => zmodFinsetDef_5 (N₁ := N₁) x d) h₁ (AuxNs207.aux_lem_6993 hpi (5 * m : ℝ≥0)) (fun D => bijective_of_zmod_lem (N := N) (𝓔 := 𝓔) D)
      h_step_13602 hτ₁ (by convert finset_card_le_lem_15 (N := N) 𝓔 hτ) hM
  have h_step_53277 : Fintype.card (AuxStruct196 κ m) = κ * (m + 1) := by
    simp [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
  have h_step_1806 : ((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : AuxStruct196 κ m, aux_sym_7357.aux_decl_302 sc 2 ^ 2) =
      5 * m * (aux_sym_7357.aux_decl_302 sc 2 * √((κ * (m + 1) : ℕ) : ℝ)) := by
    have h0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := Real.rpow_nonneg (by linarith [sc.aux_sym_5686]) _
    rw [Finset.sum_const, Finset.card_univ, h_step_53277, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h0]
    push_cast
    ring
  rw [h_step_1806] at hch
  exact hch

end aux_sym_10207.AuxNs77.AuxNs909
