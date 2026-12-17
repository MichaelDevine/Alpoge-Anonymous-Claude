module

public import Proofs.Prime.PrimeLogFinset6
public import Proofs.Measure.MeasureIntegralLogLe

@[expose] public section

namespace aux_sym_10207.AuxNs404

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

structure FinsetSumStruct3 (Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ) : Prop where
  sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → G → ℝ → ℝ) (g : G → ℝ → ℝ),
    (∀ i ∈ s, AuxNs5212 (f i)) → AuxNs5212 g → Φ (∑ i ∈ s, f i) g = ∑ i ∈ s, Φ (f i) g
  sum_right : ∀ {ι : Type} (s : Finset ι) (f : G → ℝ → ℝ) (g : ι → G → ℝ → ℝ),
    AuxNs5212 f → (∀ i ∈ s, AuxNs5212 (g i)) → Φ f (∑ i ∈ s, g i) = ∑ i ∈ s, Φ f (g i)
  smul_left : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ (c • f) g = c * Φ f g
  smul_right : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ f (c • g) = c * Φ f g

theorem aux_lem_2117 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) : FinsetSumStruct3 (integralPrimeLogDef sh K0 T) :=
  ⟨fun s f _ hf hg => sum_eq_of_finset_lem_73 sh K0 T s f hf hg,
    fun s _ g hf hg => sum_eq_of_finset_lem_47 sh K0 T s hf g hg,
    aux_eq_lem_14595 sh K0 T, aux_eq_lem_7522 sh K0 T⟩

theorem aux_lem_29509 (T : ℝ) :
    FinsetSumStruct3 (fun f g : G → ℝ → ℝ => integralSumDef_3 T f * aux_sym_127 T g) := by
  refine ⟨fun s f g hf _ => ?_, fun s f g _ hg => ?_, fun c f g => ?_, fun c f g => ?_⟩
  · simp only [sum_eq_of_finset_lem_129 T s f hf, Finset.sum_mul]
  · simp only [sum_lem_234 T s g hg, Finset.mul_sum]
  · simp only [aux_eq_lem_7331, mul_assoc]
  · simp only [aux_eq_lem_939]
    ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cardSumDef_3 (X : F → G → ℝ → ℝ) : G → ℝ → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u, X u

noncomputable def sumDef_107 (e : ι → F) (X : ι → F → G → ℝ → ℝ) (aux_sym_1303 : F × F) : G → ℝ → ℝ :=
  ∑ i, X i (aux_sym_1303.1 * e i + aux_sym_1303.2)

noncomputable def cardSumDef_10 (Φ : F × F → ℝ) : ℝ :=
  ((Fintype.card F : ℝ)⁻¹) ^ 2 * ∑ aux_sym_1303, Φ aux_sym_1303

theorem card_sum_lem {Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ} (hΦ : FinsetSumStruct3 Φ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, AuxNs5212 (X i u)) :
    cardSumDef_10 (fun aux_sym_1303 => Φ (sumDef_107 e X aux_sym_1303) (sumDef_107 e X aux_sym_1303)) =
      Φ (∑ i, cardSumDef_3 (X i)) (∑ i, cardSumDef_3 (X i)) - ∑ i, Φ (cardSumDef_3 (X i)) (cardSumDef_3 (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, Φ (X i u) (X i u) := by
  classical
  set c : ℝ := (Fintype.card F : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hY : ∀ aux_sym_1303 : F × F, ∀ i, AuxNs5212 (X i (aux_sym_1303.1 * e i + aux_sym_1303.2)) := fun aux_sym_1303 i => hX _ _
  have hm : ∀ i, AuxNs5212 (cardSumDef_3 (X i)) := fun i =>
    (sum_mem_of_finset_lem_39 Finset.univ (X i) fun u _ => hX i u).smul _
  have aux_sym_4200 : ∀ aux_sym_1303 : F × F, Φ (sumDef_107 e X aux_sym_1303) (sumDef_107 e X aux_sym_1303) =
      ∑ i, ∑ j, Φ (X i (aux_sym_1303.1 * e i + aux_sym_1303.2)) (X j (aux_sym_1303.1 * e j + aux_sym_1303.2)) := by
    intro aux_sym_1303
    unfold sumDef_107
    rw [hΦ.sum_left _ _ _ (fun i _ => hY aux_sym_1303 i) (sum_mem_of_finset_lem_39 _ _ fun j _ => hY aux_sym_1303 j)]
    exact Finset.sum_congr rfl fun i _ =>
      hΦ.sum_right _ _ _ (hY aux_sym_1303 i) (fun j _ => hY aux_sym_1303 j)
  have hmm : ∀ i j, Φ (cardSumDef_3 (X i)) (cardSumDef_3 (X j)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) := by
    intro i j
    unfold cardSumDef_3
    rw [hΦ.smul_left, hΦ.smul_right,
      hΦ.sum_left _ _ _ (fun u _ => hX i u) (sum_mem_of_finset_lem_39 _ _ fun v _ => hX j v),
      Finset.sum_congr rfl fun u _ =>
        hΦ.sum_right Finset.univ (X i u) (X j) (hX i u) fun v _ => hX j v]
    ring
  have hsum : Φ (∑ i, cardSumDef_3 (X i)) (∑ i, cardSumDef_3 (X i)) =
      ∑ i, ∑ j, Φ (cardSumDef_3 (X i)) (cardSumDef_3 (X j)) := by
    rw [hΦ.sum_left _ _ _ (fun i _ => hm i) (sum_mem_of_finset_lem_39 _ _ fun j _ => hm j)]
    exact Finset.sum_congr rfl fun i _ => hΦ.sum_right _ _ _ (hm i) (fun j _ => hm j)
  unfold cardSumDef_10
  simp only [aux_sym_4200]
  rw [card_sum_eq_lem_11 e he (fun i j u v => Φ (X i u) (X j v)), hsum]
  simp only [hmm]
  conv_lhs => rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.mul_sum]
  have key : ∀ j, c⁻¹ ^ 2 * (if i = j then c * ∑ u, Φ (X i u) (X i u)
      else ∑ u, ∑ v, Φ (X i u) (X j v)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) +
        (if i = j then c⁻¹ * ∑ u, Φ (X i u) (X i u) -
          c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) else 0) := by
    intro j
    split_ifs
    · field_simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem aux_le_lem_4512 {X : F → G → ℝ → ℝ} {A w : ℝ}
    (hA : ∀ u τ v, X u τ v ≠ 0 → A ≤ v ∧ v < A + w) (τ : G) (v : ℝ)
    (h : cardSumDef_3 X τ v ≠ 0) : A ≤ v ∧ v < A + w := by
  have h' : ∑ u, X u τ v ≠ 0 := by
    intro h0
    apply h
    simp [cardSumDef_3, Finset.sum_apply, h0]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact hA u τ v hu

theorem sum_of_log_lem_3 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, AuxNs5212 (X i u)) {w : ℝ}
    (hw : w ≤ Real.log 2)
    (hA : ∀ i, ∃ A : ℝ, ∀ u τ v, X i u τ v ≠ 0 → A ≤ v ∧ v < A + w) :
    cardSumDef_10 (fun aux_sym_1303 => aux_sym_10207.integralPrimeLogDef_2 sh K0 T (sumDef_107 e X aux_sym_1303)) =
      aux_sym_10207.integralPrimeLogDef_2 sh K0 T (∑ i, cardSumDef_3 (X i)) := by
  simp only [aux_eq_lem_12458]
  rw [card_sum_lem (aux_lem_2117 sh K0 T) e he X hX]
  have h1 : ∀ i, integralPrimeLogDef sh K0 T (cardSumDef_3 (X i)) (cardSumDef_3 (X i)) = 0 := fun i => by
    obtain ⟨A, hA⟩ := hA i
    exact eq_zero_of_log_lem sh T hw (aux_le_lem_4512 hA) (aux_le_lem_4512 hA)
  have h2 : ∀ i u, integralPrimeLogDef sh K0 T (X i u) (X i u) = 0 := fun i u => by
    obtain ⟨A, hA⟩ := hA i
    exact eq_zero_of_log_lem sh T hw (hA u) (hA u)
  simp [h1, h2]

theorem card_sum_le_lem_65 (T : ℝ) (hT : 0 ≤ T) (e : ι → F) (he : Function.Injective e)
    (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, AuxNs5212 (X i u)) (hpos : ∀ i u τ v, 0 ≤ X i u τ v) :
    cardSumDef_10 (fun aux_sym_1303 => integralSumDef_3 T (sumDef_107 e X aux_sym_1303) * aux_sym_127 T (sumDef_107 e X aux_sym_1303)) ≤
      integralSumDef_3 T (∑ i, cardSumDef_3 (X i)) * aux_sym_127 T (∑ i, cardSumDef_3 (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, integralSumDef_3 T (X i u) * aux_sym_127 T (X i u) := by
  rw [card_sum_lem (aux_lem_29509 T) e he X hX]
  have hm : ∀ i τ v, 0 ≤ cardSumDef_3 (X i) τ v := fun i τ v => by
    simp only [cardSumDef_3, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hpos i u τ v)
  have hd : 0 ≤ ∑ i, integralSumDef_3 T (cardSumDef_3 (X i)) * aux_sym_127 T (cardSumDef_3 (X i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => mul_nonneg (hm i τ v) (Real.exp_pos _).le
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => hm i τ v
  linarith

end aux_sym_10207.AuxNs404
