module
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureLe
import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableExpEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter


private theorem card_abs_zmod_ne_lem {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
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

private theorem card_le_of_zmod_lem_26 {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (core_arithmetic_eq_lem_15176 : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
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
        simp only [Finset.card_filter, hφ, core_arithmetic_eq_lem_15176]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_abs_zmod_ne_lem (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem convex_measure_eq_of_bij_zmod_lem {κ m N N₁ : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} (D : MatrixLinearNs1586 κ m → ZMod N₁) :
    Function.Bijective fun x : MatrixLinearNs2330 𝓔 N => zmodDef_64 (N₁ := N₁) x D :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight fun α => (((D α).val : ℕ) : ZMod N))).bijective

private theorem convex_measure_prop_of_zmod_lem_38 {κ m N Q N₁ : ℕ} [NeZero Q] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    (x : MatrixLinearNs2330 𝓔 N) (d : MatrixLinearNs1586 κ m → ZMod Q) (d₁ : MatrixLinearNs1586 κ m → ZMod N₁)
    (h : ∀ α, (d α).val + (d₁ α).val < Q) :
    zmodDef_64 (N₁ := Q) (zmodDef_64 (N₁ := N₁) x d₁) d =
      zmodDef_64 (N₁ := Q) x (fun α => ConvexMeasureNs1482.zmodZmodDef_162 Q N₁ (d α) (d₁ α)) := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := h α
  have core_arithmetic_eq_lem_15176 : (d α + (((d₁ α).val : ℕ) : ZMod Q)).val = (d α).val + (d₁ α).val := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hα),
      Nat.mod_eq_of_lt hα]
  simp only [zmodDef_64, IsZmodZmodEqPred20, ConvexMeasureNs1482.zmodZmodDef_162]
  rw [core_arithmetic_eq_lem_15176]
  push_cast
  ring

open Classical in
private theorem card_zmod_ne_lem_2 {κ m N Q N₁ : ℕ} [NeZero N] [NeZero Q] [NeZero N₁] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ))
    {τ : ℝ} (hτ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q) :
    ((Finset.univ.filter fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
        zmodDef_64 (N₁ := Q) (zmodDef_64 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          zmodDef_64 (N₁ := Q) p.1 (fun α => ConvexMeasureNs1482.zmodZmodDef_162 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      τ * (Fintype.card (MatrixLinearNs2330 𝓔 N) * Fintype.card (MatrixLinearNs1586 κ m → ZMod Q) *
        Fintype.card (MatrixLinearNs1586 κ m → ZMod N₁)) := by
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let S : MatrixLinearNs1586 κ m → Finset (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => Q ≤ (p.2.1 β).val + (p.2.2 β).val
  have hS : ∀ β, Q * (S β).card ≤
      N₁ * Fintype.card (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁)) :=
    fun β => card_le_of_zmod_lem_26
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.addRight (Pi.single β c : MatrixLinearNs1586 κ m → ZMod Q)) (Equiv.refl _)))
      (fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁) => p.2.1 β)
      (fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁) => (p.2.2 β).val) N₁
      (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have h_card_hyp_178 : Fintype.card (MatrixLinearNs1586 κ m) = κ * (m + 1) := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) * Fintype.card (MatrixLinearNs1586 κ m → ZMod Q) *
      Fintype.card (MatrixLinearNs1586 κ m → ZMod N₁) =
      (Fintype.card (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁)) : ℝ) := by
    push_cast [Fintype.card_prod]
    ring
  rw [hP]
  have hsum : Q * ∑ β, (S β).card ≤
      κ * (m + 1) * N₁ * Fintype.card (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, Q * (S β).card
        ≤ ∑ _β : MatrixLinearNs1586 κ m, N₁ * Fintype.card (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, h_card_hyp_178, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
        zmodDef_64 (N₁ := Q) (zmodDef_64 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          zmodDef_64 (N₁ := Q) p.1 (fun α => ConvexMeasureNs1482.zmodZmodDef_162 Q N₁ (p.2.1 α) (p.2.2 α))).card ≤
      ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_le] at coeff_ne_zero_of_val_lem
    exact hp (convex_measure_prop_of_zmod_lem_38 p.1 p.2.1 p.2.2 coeff_ne_zero_of_val_lem)
  have h_eq_hyp_1326 : (Q : ℝ) * ((Finset.univ.filter
        fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁) =>
          zmodDef_64 (N₁ := Q) (zmodDef_64 (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
            zmodDef_64 (N₁ := Q) p.1 (fun α => ConvexMeasureNs1482.zmodZmodDef_162 Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) *
        Fintype.card (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcard).trans hsum
  have h_step_hyp_31498 := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod Q) × (MatrixLinearNs1586 κ m → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hQ
  calc _ ≤ _ := h_eq_hyp_1326
    _ ≤ _ := h_step_hyp_31498
    _ = _ := by ring

private theorem sum_mem_lem_90 (g : CoreArithmeticNs2422) (s : Finset ℕ) (c : ℕ → ℝ≥0) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) :
    ∑ i' ∈ s, c i' * (g.absDef_114 i').indicator 1 μ = if i ∈ s then c i else 0 := by
  have h_abs_hyp_36 : ∀ i', c i' * (g.absDef_114 i').indicator 1 μ = if i = i' then c i' else 0 := by
    intro i'
    by_cases h : i = i'
    · subst h
      simp [hμ]
    · have hn : μ ∉ g.absDef_114 i' := fun h' => Set.disjoint_left.mp (g.disjoint_le_lem_14 h) hμ h'
      simp [h, hn]
  rw [Finset.sum_congr rfl (fun i' _ => h_abs_hyp_36 i'), Finset.sum_ite_eq]

private theorem sum_eq_zero_lem_226 (g : CoreArithmeticNs2422) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i ∈ s, μ ∉ g.absDef_114 i) : ∑ i' ∈ s, c i' * (g.absDef_114 i').indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i hi]

private theorem convex_measure_exists_of_sum_lem (g : CoreArithmeticNs2422) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (h : ∑ i' ∈ s, c i' * (g.absDef_114 i').indicator 1 μ ≠ 0) : ∃ i ∈ s, μ ∈ g.absDef_114 i := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  exact h (sum_eq_zero_lem_226 g s c coeff_ne_zero_of_val_lem)

private theorem sum_le_lem_1556 (g : CoreArithmeticNs2422) {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) (j : ℕ) (μ : ℝ) :
    IsSumLePred86 g i₀ kl val_fld_1420 α j μ = ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420),
      (fun i => if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) i *
        (g.absDef_114 i).indicator 1 μ := rfl

private theorem convex_measure_le_lem_3078 {κ m : ℕ} (i₀ i : ℕ) (α : MatrixLinearNs1586 κ m) (j : ℕ) :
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

private theorem convex_measure_exists_lem_384 {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 κ m : ℕ} (hK : i₀ + val_fld_1420 ≤ g.K) (α : MatrixLinearNs1586 κ m) :
    AnalyticZeroFree.ConvexMeasureNs1910 m (IsSumLePred86 g i₀ kl val_fld_1420 α) ∧ g.CoreArithmeticNs2604 (IsSumLePred86 g i₀ kl val_fld_1420 α) ∧ (∀ j μ, IsSumLePred86 g i₀ kl val_fld_1420 α j μ ≤ 1) ∧
      (∀ j μ, IsSumLePred86 g i₀ kl val_fld_1420 α j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i) := by
  have hle : ∀ j μ, IsSumLePred86 g i₀ kl val_fld_1420 α j μ ≤ 1 := by
    intro j μ
    rw [sum_le_lem_1556]
    by_cases h : ∃ i, μ ∈ g.absDef_114 i
    · obtain ⟨i, hi⟩ := h
      rw [sum_mem_lem_90 g _ _ hi]
      by_cases hs : i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)
      · simp only [hs, ↓reduceIte]
        exact convex_measure_le_lem_3078 i₀ i α j
      · simp only [hs, ↓reduceIte]
        exact zero_le
    · push Not at h
      rw [sum_eq_zero_lem_226 g _ _ fun i _ => h i]
      exact zero_le
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    hle, fun j μ h => ?_⟩
  · unfold IsSumLePred86
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · rw [sum_le_lem_1556, sum_le_lem_1556]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
    dsimp only
    split_ifs <;> first | (gcongr; omega) | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [sum_le_lem_1556]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : m - (α.2 : ℕ) - j = 0 := by omega
    simp only [h0, Nat.cast_zero, zero_div]
    split_ifs <;> first | omega | simp
  · rw [sum_le_lem_1556, sum_le_lem_1556, sum_mem_lem_90 g _ _ hμ, sum_mem_lem_90 g _ _ hμ']
  · rw [sum_le_lem_1556]
    refine sum_eq_zero_lem_226 g _ _ fun i hi => hμ i ?_
    rw [Finset.mem_Ico] at hi
    omega
  · rw [sum_le_lem_1556] at h
    exact convex_measure_exists_of_sum_lem g _ _ h

private theorem convex_measure_exists_lem_66 {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m : ℕ} (hK : i₀ + val_fld_1420 ≤ g.K) (row : ℕ) :
    AnalyticZeroFree.ConvexMeasureNs1910 m (absDef_558 g i₀ kl val_fld_1420 m m row) ∧ g.CoreArithmeticNs2604 (absDef_558 g i₀ kl val_fld_1420 m m row) ∧
      (∀ j μ, absDef_558 g i₀ kl val_fld_1420 m m row j μ ≤ 1) ∧
      (∀ j μ, absDef_558 g i₀ kl val_fld_1420 m m row j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), μ ∈ g.absDef_114 i) := by
  obtain ⟨h1, h2, h3⟩ := convex_measure_le_lem_74 (kl := kl) (m := m) hK (n := m) le_rfl m row
  obtain ⟨-, -, matrix_linear_le_lem_662⟩ := convex_measure_eq_zero_lem_56 (kl := kl) hK (n := m) (k := m) (row := row) le_rfl
  refine ⟨h1, h2, fun j μ => (h3 j μ).trans ?_, fun j μ h => ?_⟩
  · rcases matrix_linear_le_lem_662 j μ with h | h <;> rw [h]
    exact zero_le
  · have hs : IsSumLePred24 g i₀ kl val_fld_1420 m row j μ ≠ 0 := by
      intro h0
      exact h (le_antisymm ((h3 j μ).trans h0.le) zero_le)
    unfold IsSumLePred24 at hs
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply coeff_ne_zero_of_val_lem
    split_ifs <;> simp [hμ]

private theorem log_le_lem_1570 {T : ℝ} (hT : 100 ≤ T)
    (h_card_lt_hyp : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {Q : ℕ} (h_ne_zero_hyp_604 : 0 < Q)
    (hQ : Real.log Q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q' Q₂ : ℕ, 0 < Q' ∧ 0 < Q₂ ∧ (Q : ℝ) * T ^ 10 ≤ Q' ∧ (Q' : ℝ) * T ^ 10 ≤ Q₂ ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q' ∧ Real.log Q' ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
  set E := Real.exp (T ^ (1 / 2000 : ℝ)) with h_step_hyp_46612
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have val_fld_2826 : 1 ≤ E := Real.one_le_exp (by positivity)
  have h_step_hyp_4904 : 0 < E := Real.exp_pos _
  have h_log_height_hyp_12 : 0 ≤ Real.log T := Real.log_nonneg val_fld_5822
  have h_eq_hyp_134 : (Q : ℝ) ≤ E := by
    rw [← Real.exp_log (Nat.cast_pos.mpr h_ne_zero_hyp_604)]
    exact Real.exp_le_exp.mpr hQ
  have h_ne_zero_hyp_2010 : (100 : ℝ) ≤ T ^ 10 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_12366 : T ^ 20 = T ^ 10 * T ^ 10 := by ring
  have h_step_hyp_61796 : T ^ 21 = T ^ 20 * T := by ring
  have hA : 0 ≤ E * T ^ 10 := by positivity
  have hB1 : 1 ≤ E * T ^ 21 := one_le_mul_of_one_le_of_one_le val_fld_2826 (one_le_pow₀ val_fld_5822)
  set Q' := ⌈E * T ^ 10⌉₊ with h_step_hyp_14838
  set Q₂ := ⌊E * T ^ 21⌋₊ with h_step_hyp_8268
  have h_le_hyp_2854 : E * T ^ 10 ≤ Q' := Nat.le_ceil _
  have h_lt_hyp_242 : (Q' : ℝ) < E * T ^ 10 + 1 := Nat.ceil_lt_add_one hA
  have h_lt_hyp_2098 : E * T ^ 21 - 1 < Q₂ := Nat.sub_one_lt_floor _
  have h_le_hyp_14644 : (Q₂ : ℝ) ≤ E * T ^ 21 := Nat.floor_le (by linarith)
  have h_lt_hyp_912 : (0 : ℝ) < Q' := lt_of_lt_of_le (by positivity) h_le_hyp_2854
  have core_arithmetic_exists_lem_630 : (Q' : ℝ) * T ^ 10 ≤ Q₂ := by
    have h1 : (Q' : ℝ) * T ^ 10 ≤ (E * T ^ 10 + 1) * T ^ 10 :=
      mul_le_mul_of_nonneg_right h_lt_hyp_242.le (by positivity)
    have h2 : T ^ 10 + 1 ≤ T ^ 20 := by nlinarith
    have h3 : T ^ 20 ≤ E * T ^ 20 * (T - 1) := by
      have : 1 ≤ E * (T - 1) := by nlinarith
      nlinarith [pow_pos val_fld_2864 20]
    have h4 : (E * T ^ 10 + 1) * T ^ 10 ≤ E * T ^ 21 - 1 := by
      rw [h_step_hyp_61796]
      nlinarith
    linarith
  have h_step_hyp_11076 : (0 : ℝ) < Q₂ := by
    have : (0 : ℝ) < (Q' : ℝ) * T ^ 10 := by positivity
    linarith
  have h_le_hyp_12922 : (Q' : ℝ) ≤ Q₂ := by
    have : (Q' : ℝ) ≤ (Q' : ℝ) * T ^ 10 := le_mul_of_one_le_right h_lt_hyp_912.le (by linarith)
    linarith
  have h_finrank_log_le_hyp_2 : Real.log E = T ^ (1 / 2000 : ℝ) := Real.log_exp _
  have hlo : T ^ (1 / 2000 : ℝ) ≤ Real.log Q' := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2000 : ℝ) + 10 * Real.log T := by linarith
      _ = Real.log (E * T ^ 10) := by
        rw [Real.log_mul h_step_hyp_4904.ne' (by positivity), h_finrank_log_le_hyp_2, Real.log_pow]
        push_cast
        ring
      _ ≤ Real.log Q' := Real.log_le_log (by positivity) h_le_hyp_2854
  have hhi : Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
    calc Real.log Q₂ ≤ Real.log (E * T ^ 21) := Real.log_le_log h_step_hyp_11076 h_le_hyp_14644
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul h_step_hyp_4904.ne' (by positivity), h_finrank_log_le_hyp_2, Real.log_pow]
        push_cast
        ring
      _ ≤ _ := h_card_lt_hyp
  have hmono : Real.log Q' ≤ Real.log Q₂ := Real.log_le_log h_lt_hyp_912 h_le_hyp_12922
  exact ⟨Q', Q₂, by exact_mod_cast h_lt_hyp_912, by exact_mod_cast h_step_hyp_11076,
    (mul_le_mul_of_nonneg_right h_eq_hyp_134 (by positivity)).trans h_le_hyp_2854, core_arithmetic_exists_lem_630, hlo, hmono.trans hhi, hlo.trans hmono, hhi⟩

theorem log_le_lem_1240 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {κ m N Q N₁ i₀ kl val_fld_1420 : ℕ} [NeZero N]
    [NeZero Q] [NeZero N₁] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {ξ : ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N)} {δ S Λ e τ : ℝ},
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → m ≤ sc.n → i₀ + val_fld_1420 ≤ g.K →
    sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m Q →
    (N₁ : ℝ) * sc.T ^ c ≤ Q → Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (ζ₁ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc Q (absDef_558 g i₀ kl val_fld_1420 m m α.2))
      (ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 g i₀ kl val_fld_1420 α)),
    (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α)) → (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
    Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := Q)) ξ (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988)) δ →
    PolynomialRingsNs52.TensorLiouvilleNs16 ξ S Λ e → 0 ≤ τ → τ ≤ 1 → ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q →
    Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) ξ (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
      (2 * δ + 2 * (5 * m * (ConvexMeasureNs1482.tendstoDef sc 2 * √((κ * (m + 1) : ℕ) : ℝ))) + e + Λ * artinGaloisDef_72 τ S) := by
  obtain ⟨c₀, hc₀⟩ := ConvexMeasureNs1482.matrix_linear_le_of_matrix_det_lem_30
  refine ⟨c₀, ?_⟩
  intro w sc g κ m N Q N₁ i₀ kl val_fld_1420 _ _ _ 𝓔 ξ δ S Λ e τ h_step_hyp_56632 _ hK h_card_lt_hyp hsup h_ne_zero_hyp_118 h_log_hyp_64 ζ₁ ζ hζ₁ hζ h₁ hM
    h_step_hyp_15398 hτ₁ hτ
  obtain ⟨Q', Q₂, h_lt_hyp_2238, h_lt_hyp_440, hQQ', h_le_hyp_12922, h_step_hyp_56588, h_eq_hyp_1618, h_lt_hyp_1814, h_le_hyp_2090⟩ :=
    log_le_lem_1570 sc.artin_galois_le_lem_1846 h_card_lt_hyp (NeZero.pos Q) h_log_hyp_64
  have : NeZero Q' := ⟨h_lt_hyp_2238.ne'⟩
  have : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
  have hper : ∀ α : MatrixLinearNs1586 κ m, Le (ConvexMeasureNs1482.zmodZmodDef_162 Q N₁) (ζ₁ α).toConvexMeasureNs1988 (ζ α).toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 2) := by
    intro α
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864, ha4⟩ := convex_measure_exists_lem_66 (kl := kl) (m := m) hK α.2
    obtain ⟨hb1, hb2, h_mem_hyp_4052, h_step_hyp_38566⟩ := convex_measure_exists_lem_384 (kl := kl) hK α
    have h_sum_hyp_320 := hsup _ polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 polynomial_rings_eq_lem_5864 ha4
    have h_nat_deg_hyp_62 := hsup _ hb1 hb2 h_mem_hyp_4052 h_step_hyp_38566
    exact hc₀ (convex_measure_le_lem_1136 α) (h_sum_hyp_320.1 Q' h_step_hyp_56588 h_eq_hyp_1618).some (h_nat_deg_hyp_62.1 Q' h_step_hyp_56588 h_eq_hyp_1618).some
      (h_sum_hyp_320.1 Q₂ h_lt_hyp_1814 h_le_hyp_2090).some (hζ₁ α) (hζ α) h_ne_zero_hyp_118 hQQ' h_le_hyp_12922 h_le_hyp_2090 h_eq_hyp_1618 h_step_hyp_56632
  have hpi : Le (fun (a : MatrixLinearNs1586 κ m → ZMod Q) (d : MatrixLinearNs1586 κ m → ZMod N₁) α => ConvexMeasureNs1482.zmodZmodDef_162 Q N₁ (a α) (d α))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ₁ α).toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
      (Real.sqrt (∑ _α : MatrixLinearNs1586 κ m, ConvexMeasureNs1482.tendstoDef sc 2 ^ 2)) :=
    PolynomialRingsNs52.sqrt_sum_eq_lem (act := fun _ => ConvexMeasureNs1482.zmodZmodDef_162 Q N₁) hper
  have hch : Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) ξ
      (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
      (2 * δ + 2 * (((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : MatrixLinearNs1586 κ m, ConvexMeasureNs1482.tendstoDef sc 2 ^ 2)) + e +
        Λ * artinGaloisDef_72 τ S) :=
    PolynomialRingsNs52.convex_measure_prop_of_bij_card_lem_2 (act := fun x d => zmodDef_64 (N₁ := Q) x d)
      (combinatoricsGraphDef_586 := fun (a : MatrixLinearNs1586 κ m → ZMod Q) (d : MatrixLinearNs1586 κ m → ZMod N₁) α => ConvexMeasureNs1482.zmodZmodDef_162 Q N₁ (a α) (d α))
      (h_step_hyp_41292 := fun x d => zmodDef_64 (N₁ := N₁) x d) h₁ (PolynomialRingsNs52.convex_measure_eq_lem_1682 hpi (5 * m : ℝ≥0)) (fun D => convex_measure_eq_of_bij_zmod_lem (N := N) (𝓔 := 𝓔) D)
      h_step_hyp_15398 hτ₁ (by convert card_zmod_ne_lem_2 (N := N) 𝓔 hτ) hM
  have h_card_hyp_178 : Fintype.card (MatrixLinearNs1586 κ m) = κ * (m + 1) := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have h_sum_hyp_8 : ((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : MatrixLinearNs1586 κ m, ConvexMeasureNs1482.tendstoDef sc 2 ^ 2) =
      5 * m * (ConvexMeasureNs1482.tendstoDef sc 2 * √((κ * (m + 1) : ℕ) : ℝ)) := by
    have h0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
    rw [Finset.sum_const, Finset.card_univ, h_card_hyp_178, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h0]
    push_cast
    ring
  rw [h_sum_hyp_8] at hch
  exact hch

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
