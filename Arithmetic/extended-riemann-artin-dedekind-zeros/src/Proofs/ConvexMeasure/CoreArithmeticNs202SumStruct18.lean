module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs202AffineBij30
public import Proofs.ConvexMeasure.CoreArithmeticNs202ConvexMeasureLe

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

structure SumStruct18 (Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ) : Prop where
  sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → G → ℝ → ℝ) (g : G → ℝ → ℝ),
    (∀ i ∈ s, ArtinGaloisNs2378 (f i)) → ArtinGaloisNs2378 g → Φ (∑ i ∈ s, f i) g = ∑ i ∈ s, Φ (f i) g
  sum_right : ∀ {ι : Type} (s : Finset ι) (f : G → ℝ → ℝ) (g : ι → G → ℝ → ℝ),
    ArtinGaloisNs2378 f → (∀ i ∈ s, ArtinGaloisNs2378 (g i)) → Φ f (∑ i ∈ s, g i) = ∑ i ∈ s, Φ f (g i)
  smul_left : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ (c • f) g = c * Φ f g
  smul_right : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ f (c • g) = c * Φ f g

theorem convex_measure_eq_lem_518 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) : SumStruct18 (IsLogPrimeSumLtPred sh K0 T) :=
  ⟨fun s f _ hf hg => sum_mem_lem_902 sh K0 T s f hf hg,
    fun s _ g hf hg => sum_mem_lem_608 sh K0 T s hf g hg,
    convex_measure_eq_lem_6744 sh K0 T, convex_measure_eq_lem_3414 sh K0 T⟩

theorem convex_measure_eq_lem_6804 (T : ℝ) :
    SumStruct18 (fun f g : G → ℝ → ℝ => sumIntegralDef_10 T f * mass_2 T g) := by
  refine ⟨fun s f g hf _ => ?_, fun s f g _ hg => ?_, fun c f g => ?_, fun c f g => ?_⟩
  · simp only [sum_mem_of_measurable_abs_lem T s f hf, Finset.sum_mul]
  · simp only [sum_eq_of_cont_measurable_lem T s g hg, Finset.mul_sum]
  · simp only [convex_measure_eq_lem_3338, mul_assoc]
  · simp only [convex_measure_eq_lem_444]
    ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cardSumDef (X : F → G → ℝ → ℝ) : G → ℝ → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u, X u

noncomputable def sumDef_280 (e : ι → F) (X : ι → F → G → ℝ → ℝ) (matrixLinearDef_184 : F × F) : G → ℝ → ℝ :=
  ∑ i, X i (matrixLinearDef_184.1 * e i + matrixLinearDef_184.2)

noncomputable def IsInjCardSumEqPred (Φ : F × F → ℝ) : ℝ :=
  ((Fintype.card F : ℝ)⁻¹) ^ 2 * ∑ matrixLinearDef_184, Φ matrixLinearDef_184

theorem card_sum_eq_of_inj_lem {Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ} (hΦ : SumStruct18 Φ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, ArtinGaloisNs2378 (X i u)) :
    IsInjCardSumEqPred (fun matrixLinearDef_184 => Φ (sumDef_280 e X matrixLinearDef_184) (sumDef_280 e X matrixLinearDef_184)) =
      Φ (∑ i, cardSumDef (X i)) (∑ i, cardSumDef (X i)) - ∑ i, Φ (cardSumDef (X i)) (cardSumDef (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, Φ (X i u) (X i u) := by
  classical
  set c : ℝ := (Fintype.card F : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hY : ∀ matrixLinearDef_184 : F × F, ∀ i, ArtinGaloisNs2378 (X i (matrixLinearDef_184.1 * e i + matrixLinearDef_184.2)) := fun matrixLinearDef_184 i => hX _ _
  have hm : ∀ i, ArtinGaloisNs2378 (cardSumDef (X i)) := fun i =>
    (sum_mem_lem_1078 Finset.univ (X i) fun u _ => hX i u).smul _
  have matrix_linear_eq_lem_5150 : ∀ matrixLinearDef_184 : F × F, Φ (sumDef_280 e X matrixLinearDef_184) (sumDef_280 e X matrixLinearDef_184) =
      ∑ i, ∑ j, Φ (X i (matrixLinearDef_184.1 * e i + matrixLinearDef_184.2)) (X j (matrixLinearDef_184.1 * e j + matrixLinearDef_184.2)) := by
    intro matrixLinearDef_184
    unfold sumDef_280
    rw [hΦ.sum_left _ _ _ (fun i _ => hY matrixLinearDef_184 i) (sum_mem_lem_1078 _ _ fun j _ => hY matrixLinearDef_184 j)]
    exact Finset.sum_congr rfl fun i _ =>
      hΦ.sum_right _ _ _ (hY matrixLinearDef_184 i) (fun j _ => hY matrixLinearDef_184 j)
  have hmm : ∀ i j, Φ (cardSumDef (X i)) (cardSumDef (X j)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) := by
    intro i j
    unfold cardSumDef
    rw [hΦ.smul_left, hΦ.smul_right,
      hΦ.sum_left _ _ _ (fun u _ => hX i u) (sum_mem_lem_1078 _ _ fun v _ => hX j v),
      Finset.sum_congr rfl fun u _ =>
        hΦ.sum_right Finset.univ (X i u) (X j) (hX i u) fun v _ => hX j v]
    ring
  have hsum : Φ (∑ i, cardSumDef (X i)) (∑ i, cardSumDef (X i)) =
      ∑ i, ∑ j, Φ (cardSumDef (X i)) (cardSumDef (X j)) := by
    rw [hΦ.sum_left _ _ _ (fun i _ => hm i) (sum_mem_lem_1078 _ _ fun j _ => hm j)]
    exact Finset.sum_congr rfl fun i _ => hΦ.sum_right _ _ _ (hm i) (fun j _ => hm j)
  unfold IsInjCardSumEqPred
  simp only [matrix_linear_eq_lem_5150]
  rw [card_sum_eq_of_inj_lem_4 e he (fun i j u v => Φ (X i u) (X j v)), hsum]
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

theorem convex_measure_le_lem_1810 {X : F → G → ℝ → ℝ} {A w : ℝ}
    (hA : ∀ u τ v, X u τ v ≠ 0 → A ≤ v ∧ v < A + w) (τ : G) (v : ℝ)
    (h : cardSumDef X τ v ≠ 0) : A ≤ v ∧ v < A + w := by
  have h' : ∑ u, X u τ v ≠ 0 := by
    intro h0
    apply h
    simp [cardSumDef, Finset.sum_apply, h0]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact hA u τ v hu

theorem sum_eq_of_log_inj_lem (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, ArtinGaloisNs2378 (X i u)) {w : ℝ}
    (hw : w ≤ Real.log 2)
    (hA : ∀ i, ∃ A : ℝ, ∀ u τ v, X i u τ v ≠ 0 → A ≤ v ∧ v < A + w) :
    IsInjCardSumEqPred (fun matrixLinearDef_184 => ArtinDedekindLSeries.IsLogPrimeSumLtPred2 sh K0 T (sumDef_280 e X matrixLinearDef_184)) =
      ArtinDedekindLSeries.IsLogPrimeSumLtPred2 sh K0 T (∑ i, cardSumDef (X i)) := by
  simp only [convex_measure_eq_lem_5676]
  rw [card_sum_eq_of_inj_lem (convex_measure_eq_lem_518 sh K0 T) e he X hX]
  have h1 : ∀ i, IsLogPrimeSumLtPred sh K0 T (cardSumDef (X i)) (cardSumDef (X i)) = 0 := fun i => by
    obtain ⟨A, hA⟩ := hA i
    exact convex_measure_eq_zero_of_log_lem sh T hw (convex_measure_le_lem_1810 hA) (convex_measure_le_lem_1810 hA)
  have h2 : ∀ i u, IsLogPrimeSumLtPred sh K0 T (X i u) (X i u) = 0 := fun i u => by
    obtain ⟨A, hA⟩ := hA i
    exact convex_measure_eq_zero_of_log_lem sh T hw (hA u) (hA u)
  simp [h1, h2]

theorem card_sum_le_of_inj_lem (T : ℝ) (hT : 0 ≤ T) (e : ι → F) (he : Function.Injective e)
    (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, ArtinGaloisNs2378 (X i u)) (hpos : ∀ i u τ v, 0 ≤ X i u τ v) :
    IsInjCardSumEqPred (fun matrixLinearDef_184 => sumIntegralDef_10 T (sumDef_280 e X matrixLinearDef_184) * mass_2 T (sumDef_280 e X matrixLinearDef_184)) ≤
      sumIntegralDef_10 T (∑ i, cardSumDef (X i)) * mass_2 T (∑ i, cardSumDef (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, sumIntegralDef_10 T (X i u) * mass_2 T (X i u) := by
  rw [card_sum_eq_of_inj_lem (convex_measure_eq_lem_6804 T) e he X hX]
  have hm : ∀ i τ v, 0 ≤ cardSumDef (X i) τ v := fun i τ v => by
    simp only [cardSumDef, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hpos i u τ v)
  have hd : 0 ≤ ∑ i, sumIntegralDef_10 T (cardSumDef (X i)) * mass_2 T (cardSumDef (X i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => mul_nonneg (hm i τ v) (Real.exp_pos _).le
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => hm i τ v
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs202
