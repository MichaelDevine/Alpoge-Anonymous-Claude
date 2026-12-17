module

public import Proofs.Measure.MeasurableMeasureIntegral99
public import Proofs.Measure.MeasureIntegralDerivLe
public import Proofs.Prime.PrimeExpLogLe6
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open scoped BigOperators

namespace aux_sym_10207.AuxNs6807

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

namespace MeasurableMeasureNs35

theorem measurable_lem_62 {η' : ℝ} {f : ℝ → ℝ} (hst : auxDef_6286 η' f) : Measurable f := by
  have h : f = fun u => (fun k : ℤ => f (η' * k)) ⌊u / η'⌋ := funext hst
  have hm : Measurable fun u : ℝ => ⌊u / η'⌋ := Int.measurable_floor.comp (measurable_id.div_const η')
  have h2 := (measurable_of_countable (fun k : ℤ => f (η' * k))).comp hm
  rw [h]
  exact h2

theorem measure_sum_mem_of_finset_lem_2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) MeasureTheory.volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  funext u
  simp [Finset.sum_apply]

theorem measure_of_measurable_continuous_lem {g h : ℝ → ℝ} (hg : Measurable g) (hh : Continuous h) (hb : ∀ u, |g u| ≤ h u) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  IntervalIntegrable.mono_fun' (hh.intervalIntegrable a b) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hb u)

theorem sum_eq_of_finset_lem_170 {α δ ε : Type*} (X : Finset α) (T : Finset δ) (K : δ → Finset ε) (f : α → δ → ε → ℝ) :
    ∑ x ∈ X, ∑ τ ∈ T, ∑ t ∈ K τ, f x τ t = ∑ τ ∈ T, ∑ t ∈ K τ, ∑ x ∈ X, f x τ t := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

theorem sum_mem_of_finset_lem_33 {α β γ δ ε : Type*} (A : Finset α) (B : α → Finset β) (C : Finset γ) (T : Finset δ)
    (K : δ → Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, ∑ τ ∈ T, ∑ t ∈ K τ, f a b c τ t =
      ∑ τ ∈ T, ∑ t ∈ K τ, ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B a, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => sum_eq_of_finset_lem_170 C T K _
    _ = ∑ a ∈ A, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => sum_eq_of_finset_lem_170 (B a) T K _
    _ = _ := sum_eq_of_finset_lem_170 A T K _

end MeasurableMeasureNs35

theorem integral_exp_le_lem_14 (sh : G → ℕ → ℝ) (h_step_45126 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |primeLogFinsetDef_2 sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (h_step_40477 : l < L) (aux_sym_5944 : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_step_41998 : ∀ τ, auxDef_6286 η' (F τ))
    (aux_sym_5952 : ∀ τ, aux_sym_9103 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (h_step_43576 : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (h_step_39623 : ∀ τ, auxDef_6286 η' (P τ)) :
    integralSumDef_3 l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      integralPrimeExpDef_2 sh K₀ Z (2 * L) F P := by
  classical
  choose K Δ hKc hK h_step_31253 using fun τ =>
    MeasureIntegralNs21.finset_card_le_lem_46 hη hl (hF0 τ) (hFn τ) (hFs τ) (h_step_41998 τ) (aux_sym_5952 τ)
  have aux_sym_6653 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_step_14704 : 0 < L := by linarith
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have aux_sym_9176 : 0 ≤ |C| := abs_nonneg C
  have h_step_1239 : ∀ τ, ∑ t ∈ K τ, Δ τ t = 0 := by
    intro τ
    have h := (h_step_31253 τ l).symm
    rw [hFs τ l (Or.inr le_rfl)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t ht => (if_pos (hK τ t ht).2.1).symm
  have h_step_42243 : integralSumDef_3 l F = ∑ τ, ∑ t ∈ K τ, Δ τ t * Real.exp (-t) := by
    unfold integralSumDef_3
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← MeasureIntegralNs21.integral_exp_le_of_finset_lem hl (fun t ht => ⟨(hK τ t ht).1, (hK τ t ht).2.1⟩) (h_step_1239 τ)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [h_step_31253 τ x]
  have h_step_2923 : 0 ≤ integralSumDef_3 l F := by
    unfold integralSumDef_3
    exact Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hl fun u _ => mul_nonneg (hF0 τ u) (Real.exp_pos _).le
  have h_step_6425 : ∀ τ, Measurable (F τ) := fun τ => MeasurableMeasureNs35.measurable_lem_62 (h_step_41998 τ)
  have h_step_1237 : ∀ τ, Measurable (P τ) := fun τ => MeasurableMeasureNs35.measurable_lem_62 (h_step_39623 τ)
  have h_step_5281 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have h_step_8793 : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], h_step_43576 τ u⟩
  have hg : ∀ (s : ℝ) (τ σ : G),
      IntervalIntegrable (fun u => F τ (u - s) * P σ u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) := by
    intro s τ σ
    have h1 := h_step_6425 τ
    have h2 := h_step_1237 σ
    refine MeasurableMeasureNs35.measure_of_measurable_continuous_lem (h := fun u => (n : ℝ) * n * Real.exp (-u)) (by fun_prop) (by fun_prop) ?_ _ _
    intro u
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (h_step_5281 τ _) (h_step_8793 σ u) (abs_nonneg _) aux_sym_1930) (Real.exp_pos _).le
  have hPi : ∀ τ, IntervalIntegrable (P τ) MeasureTheory.volume 0 (2 * L) := fun τ =>
    MeasurableMeasureNs35.measure_of_measurable_continuous_lem (h := fun _ => (n : ℝ)) (h_step_1237 τ) continuous_const (h_step_8793 τ) _ _
  have h_step_40212 : ∀ τ (a b : ℝ), IntervalIntegrable (P τ) MeasureTheory.volume a b := fun τ a b =>
    MeasurableMeasureNs35.measure_of_measurable_continuous_lem (h := fun _ => (n : ℝ)) (h_step_1237 τ) continuous_const (h_step_8793 τ) _ _
  have hA : integralPrimeExpDef_2 sh K₀ Z (2 * L) F P = ∫ u in (0 : ℝ)..2 * L,
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u) := by
    unfold integralPrimeExpDef_2
    rw [intervalIntegral.integral_finsetSum fun p _ => MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun j _ =>
      (MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun c _ => (MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun c _ => (MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun c _ =>
      (MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun τ _ => hg _ τ _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun τ _ => hg _ τ _]
  have hB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) =
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have key : ∀ (x : ℝ) (σ : G), ∑ τ, F τ x * P (σ * τ) u * Real.exp (-u) =
        ∑ τ, ∑ t ∈ K τ, if t ≤ x then Δ τ t * (P (σ * τ) u * Real.exp (-u)) else 0 := by
      intro x σ
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [h_step_31253 τ x, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have h_step_23817 : ∀ τ, ∀ t ∈ K τ,
        (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
          Real.log p * ∑ c : G, sh c p *
            (if t ≤ u - j * Real.log p then Δ τ t * (P (c ^ j * τ) u * Real.exp (-u)) else 0)) =
          ∑ σ : G, Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) := by
      intro τ t ht
      have h_step_15310 : Real.exp (u - t) ≤ Z :=
        (Real.exp_le_exp.2 (by linarith [hu.2, (hK τ t ht).1])).trans aux_sym_5944
      exact PrimeExpNs.prime_exp_le_lem_2 sh K₀ h_step_15310 fun σ => Δ τ t * (P (σ * τ) u * Real.exp (-u))
    simp_rw [key]
    rw [← Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (h_step_23817 τ)]
    simp only [Finset.mul_sum]
    exact MeasurableMeasureNs35.sum_mem_of_finset_lem_33 _ _ _ _ _ _
  set aux_sym_5432 : ℝ := |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * J * Real.exp (-(L - l) / 10) with h_step_4308
  have h_step_31328 : 0 ≤ aux_sym_5432 := by positivity
  have hCB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      integralSumDef_3 l F * (∑ τ, P τ u) / Fintype.card G - aux_sym_5432 ≤
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have h_step_7688 : integralSumDef_3 l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
        Δ τ t * (P (σ * τ) u * Real.exp (-u)) * (Real.exp (u - t) / Fintype.card G) := by
      have hP : ∀ τ, ∑ σ : G, P (σ * τ) u = ∑ σ, P σ u := fun τ =>
        Equiv.sum_comp (Equiv.mulRight τ) (fun σ => P σ u)
      rw [h_step_42243, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : Real.exp (-u) * Real.exp (u - t) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hP τ, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← he]
      ring
    have h_step_12338 : ∀ τ, ∀ t ∈ K τ, ∀ σ : G,
        |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤
          n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
      intro τ t ht σ
      obtain ⟨aux_sym_9449, aux_sym_3877, hΔ⟩ := hK τ t ht
      have hR : 0 ≤ (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) := by positivity
      rcases lt_or_ge u L with hul | hul
      · rw [hPs (σ * τ) u (Or.inl hul)]
        simpa using hR
      have hξ : 1 ≤ Real.exp (u - t) := Real.one_le_exp (by linarith)
      have hch := hC σ _ hξ
      have aux_sym_5406 : Real.exp (u - t) ^ (9 / 10 : ℝ) = Real.exp ((u - t) * (9 / 10)) := by
        rw [← Real.exp_mul]
      rw [aux_sym_5406] at hch
      have aux_sym_4200 : Real.exp (-u) * Real.exp ((u - t) * (9 / 10)) ≤ Real.exp (-(L - l) / 10) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hX : Real.exp (-u) * |primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G| ≤
          |C| * Real.exp (-(L - l) / 10) := by
        calc _ ≤ Real.exp (-u) * (C * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
          _ ≤ Real.exp (-u) * (|C| * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = |C| * (Real.exp (-u) * Real.exp ((u - t) * (9 / 10))) := by ring
          _ ≤ |C| * Real.exp (-(L - l) / 10) := mul_le_mul_of_nonneg_left aux_sym_4200 aux_sym_9176
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_of_nonneg (hP0 _ _)]
      have h_step_29634 := h_step_43576 (σ * τ) u
      have h_step_23601 := hP0 (σ * τ) u
      calc |Δ τ t| * (P (σ * τ) u * Real.exp (-u)) *
            |primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|
          = |Δ τ t| * (P (σ * τ) u * (Real.exp (-u) *
            |primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|)) := by ring
        _ ≤ n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
          gcongr
    have hdiff : (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t))) -
        integralSumDef_3 l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G) := by
      rw [h_step_7688]
      simp only [mul_sub, Finset.sum_sub_distrib]
    have habs : |∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤ aux_sym_5432 := by
      calc _ ≤ ∑ τ, ∑ t ∈ K τ, ∑ σ : G, |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
                Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ τ : G, ∑ t ∈ K τ, ∑ _σ : G, (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) :=
            Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun t ht =>
              Finset.sum_le_sum fun σ _ => h_step_12338 τ t ht σ
        _ ≤ ∑ h_step_19962 : G, (J : ℝ) * ((Fintype.card G : ℝ) * (n * (n * (|C| * Real.exp (-(L - l) / 10))))) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : ((K τ).card : ℝ) ≤ J := by exact_mod_cast hKc τ
            gcongr
        _ = aux_sym_5432 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_4308]
            ring
    have := neg_abs_le (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primeLogFinsetDef_2 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G))
    linarith
  have h_step_21633 : IntervalIntegrable (fun u =>
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) :=
    MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun p _ => MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun j _ =>
      (MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun c _ => (MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun τ _ => hg _ τ _).const_mul _).const_mul _
  have h_step_27188 : IntervalIntegrable (fun u => integralSumDef_3 l F * (∑ τ, P τ u) / Fintype.card G - aux_sym_5432)
      MeasureTheory.volume 0 (2 * L) :=
    ((((MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun τ _ => hPi τ).const_mul (integralSumDef_3 l F)).div_const _).sub
      intervalIntegrable_const)
  have aux_sym_8976 : ∫ u in (0 : ℝ)..2 * L, (integralSumDef_3 l F * (∑ τ, P τ u) / Fintype.card G - aux_sym_5432) ≤
      integralPrimeExpDef_2 sh K₀ Z (2 * L) F P := by
    rw [hA]
    refine intervalIntegral.integral_mono_on (by linarith) h_step_27188 h_step_21633 fun u hu => ?_
    rw [hB u hu]
    exact hCB u hu
  have aux_sym_1515 : ∫ u in (0 : ℝ)..2 * L, (integralSumDef_3 l F * (∑ τ, P τ u) / Fintype.card G - aux_sym_5432) =
      integralSumDef_3 l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G - 2 * L * aux_sym_5432 := by
    rw [intervalIntegral.integral_sub (((MeasurableMeasureNs35.measure_sum_mem_of_finset_lem_2 _ fun τ _ => hPi τ).const_mul _).div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun τ _ => hPi τ, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hsplit : ∑ τ, ∫ u in L..2 * L, P τ u ≤ ∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u := by
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (h_step_40212 τ 0 L) (h_step_40212 τ L (2 * L))]
    have : 0 ≤ ∫ u in (0 : ℝ)..L, P τ u := intervalIntegral.integral_nonneg h_step_14704.le fun u _ => hP0 τ u
    linarith
  have hJ1 : (J : ℝ) ≤ J + 1 := by linarith
  have h_step_1806 : 2 * L * aux_sym_5432 ≤ 2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L *
      Real.exp (-(L - l) / 10) := by
    rw [h_step_4308]
    have h0 : 0 ≤ 2 * L * (|C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.exp (-(L - l) / 10)) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ1 h0]
  have hmono : integralSumDef_3 l F * (∑ τ, ∫ u in L..2 * L, P τ u) / Fintype.card G ≤
      integralSumDef_3 l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G := by
    gcongr
  linarith

end aux_sym_10207.AuxNs6807
