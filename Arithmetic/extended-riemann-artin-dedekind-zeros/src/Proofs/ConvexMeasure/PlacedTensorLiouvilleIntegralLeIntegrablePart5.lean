module

public import Proofs.MatrixLinear.PlacedTensorLiouvillePPMatrixLe164Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs786
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem integral_le_of_integrable_lem {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (matrixLinearDef_936 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
    have hgs : IntervalIntegrable (fun a => g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab => sub_le_sub_right hab δ).intervalIntegrable
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hh.intervalIntegrable
      (hgs.sub hg.intervalIntegrable) fun a ha => h₂ a ha.1).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right g δ,
      intervalIntegral.integral_interval_sub_interval_comm hg.intervalIntegrable
        hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hδ)
      hg.intervalIntegrable intervalIntegrable_const fun a (ha : a ∈ Set.Icc (c - δ) c) => hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => matrixLinearDef_936 a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, supp_coeff_le_of_mvpoly_poly_lem_80⟩)]
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def primePrimeDef_28 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  submodule_abs_le_of_matrix_lem (matrixMatrixDef_262 K v) fun i => (y i).step (a - β i)

theorem convex_measure_lt_lem_248 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    IsMatrixCardMatrixLtPred v y β a = ConvexMeasureNs826.matrixLinearDef_900 (primePrimeDef_28 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold IsMatrixCardMatrixLtPred primePrimeDef_28
  rw [convex_measure_eq_of_matrix_lem_132]
theorem convex_measure_lt_lem_342 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (primePrimeDef_28 v y β) := by
  exact fun a a' prop_fld_1970 => matrix_linear_le_lem_10 _ fun i => (y i).anti (by linarith)
theorem convex_measure_le_of_matrix_lem_2 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).suppSumDef (fun j => (v j i : K)) ≤ primePrimeDef_28 v y β a := by
  exact matrix_le_lem_164 (M := M.toCoreArithmeticNs170) (matrixMatrixDef_262 K v) (fun i => (y i).step (a - β i)) i
theorem convex_measure_prop_of_matrix_sum_lem [DecidableEq ρ] (hm : M.mass_2 = 1) {v : Matrix ρ κ ℤ} (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (h_coeff_eq_hyp_48 : ∀ β', diff_matrix_det_eq_lem v y β + ∑ i, sh i * (β' i - β i) ≤ diff_matrix_det_eq_lem v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (matrixLinearDef_936 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).suppSumDef (fun j => (v j k : K)) ≤ primePrimeDef_28 v y β a)
    (h₂ : ∀ a, c < a → ConvexMeasureNs826.matrixLinearDef_900 (M := M)
      (primePrimeDef_28 v y β a ⊔ ((y k).step (a - δ - β k)).suppSumDef fun j => (v j k : K)) -
      ConvexMeasureNs826.matrixLinearDef_900 (primePrimeDef_28 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, ConvexMeasureNs826.matrixLinearDef_900 (primePrimeDef_28 v y β' a) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (primePrimeDef_28 v y β a ⊔ ((y k).step (a - δ - β k)).suppSumDef fun j => (v j k : K)) := fun a =>
    ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone <| matrix_linear_le_lem fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (convex_measure_le_of_matrix_lem_2 v y β a i).trans le_sup_left
  have hi := integral_le_of_integrable_lem
    ((integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β').sub (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β)) hg matrixLinearDef_936 hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, convex_measure_lt_lem_248]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, convex_measure_lt_lem_248]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β') (integrable_eq_lem_80 hm core_arithmetic_eq_lem_15176 y β)] at hi
  have := h_coeff_eq_hyp_48 β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold diff_matrix_det_eq_lem at this
  exact le_of_mul_le_mul_right (by linarith) hδ
structure ConvexMeasureNs1236 [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = submodule_abs_le_of_matrix_lem 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ suppSumDef (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def convexMeasureDef_766 (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def matrixDef_584 (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem matrix_card_eq_zero_lem [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    IsMatrixMatrixExistsPred18 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem matrix_eq_lem_494 [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace ConvexMeasureNs1236
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : ConvexMeasureNs1236 y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (val_fld_2606 : 0 < ϑ)
include h

theorem core_arithmetic_eq_zero_lem_2 (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.core_arithmetic_eq_zero_lem_2 ⟨m, by omega⟩)
theorem card_sum_le_lem_84 (i : Fin n) : suppSumDef (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem sum_eq_lem_1118 (hm : M.mass_2 = 1) :
    ∑ k, Sum.elim (fun j => ConvexMeasureNs826.matrixLinearDef_900 ((y j).step (b j)))
      (fun i : Fin n => ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => ConvexMeasureNs826.matrixLinearDef_900 (S i)) n
  rw [h.last, ConvexMeasureNs826.card_eq_lem_38, hm, mul_one, h.zero, matrix_linear_prop_lem_628, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ val_fld_2606

theorem matrix_le_lem_66 {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ primePrimeDef_28 (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (matrix_linear_le_lem fun j => ?_)
    have hj := convex_measure_le_of_matrix_lem_2 (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) a (.inl j)
    rw [matrix_eq_lem_494] at hj
    simp only [convexMeasureDef_766, matrixDef_584, Sum.elim_inl, FilteredRingGrading.convex_measure_eq_lem_7182 hξ] at hj
    refine (abs_le_lem_1920 _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := convex_measure_le_of_matrix_lem_2 (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - matrixDef_584 n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [matrixDef_584, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show convexMeasureDef_766 n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, FilteredRingGrading.convex_measure_ne_zero_lem_168, if_pos hz] at hc
variable (hm : M.mass_2 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_coeff_eq_hyp_48 : ∀ β', diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) +
      ∑ i, sh i * (β' i - matrixDef_584 n b ξ ϑ i) ≤
    diff_matrix_det_eq_lem (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) β')
include hm h_coeff_eq_hyp_48

theorem convex_measure_le_lem_3946 (i : Fin n) : sh (.inr i) ≤ ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i) := by
  have hD0 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i) :=
    sub_nonneg.2 (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (h.core_arithmetic_eq_zero_lem_2 i))
  refine (convex_measure_prop_of_matrix_sum_lem
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then ConvexMeasureNs826.matrixLinearDef_900 (S (i + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (matrix_card_eq_zero_lem v) h_coeff_eq_hyp_48 (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    val_fld_2606 (fun a ha => (abs_le_lem_1920 _ le_top).trans ((h.card_sum_le_lem_84 i).trans
      (h.matrix_le_lem_66 hξ val_fld_2606 (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (sup_le_sup_left (abs_le_lem_1920 _ le_top) _)) _).trans
      ((matrix_linear_le_lem_1252 (h.matrix_le_lem_66 hξ val_fld_2606 i.isLt.le ha') (suppSumDef (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - matrixDef_584 n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [matrixDef_584, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show convexMeasureDef_766 n y ξ (.inr i) = 0 from rfl, FilteredRingGrading.convex_measure_ne_zero_lem_168, if_neg hz,
      sup_eq_left.2 ((abs_le_lem_1920 _ bot_le).trans
        (convex_measure_le_of_matrix_lem_2 (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) a (.inr i)))]
    simp
theorem convex_measure_ne_zero_lem_74 (j : ρ) : sh (.inl j) ≤ ConvexMeasureNs826.matrixLinearDef_900 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (convex_measure_prop_of_matrix_sum_lem (g := fun a => ConvexMeasureNs826.matrixLinearDef_900 ((y j).step ((a - matrixDef_584 n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (matrix_card_eq_zero_lem v) h_coeff_eq_hyp_48 (.inl j)
    (fun a a' prop_fld_1970 => ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone ((y j).anti (by gcongr)))
    (fun a => ConvexMeasureNs826.matrix_le_lem_220 _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.matrix_le_lem_66 hξ val_fld_2606 le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := convex_measure_le_of_matrix_lem_2 (Matrix.fromCols 1 v) (convexMeasureDef_766 n y ξ) (matrixDef_584 n b ξ ϑ) a (.inl j)
    simp only [convexMeasureDef_766, Sum.elim_inl, FilteredRingGrading.convex_measure_eq_lem_7182 hξ] at hb ⊢
    exact matrix_linear_le_lem_1156 _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [matrixDef_584, Sum.elim_inl]
    field_simp
    ring
end ConvexMeasureNs1236

theorem tendsto_exp_eq_lem_12 (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => ConvexMeasureNs826.matrixLinearDef_900 (y.step (b - c / Real.exp t))) atTop
      (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := CoreArithmeticExtendNs4.tendsto_eq_lem_404 hanti
  rwa [e] at this
end ConvexMeasureNs786
end PlacedTensorLiouville
