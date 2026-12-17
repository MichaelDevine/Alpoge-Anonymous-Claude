module

public import Proofs.Measure.MeasureMatrixSubmoduleLe4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
open AuxStruct26 AuxStruct26.Sub

theorem integral_le_of_integrable_lem_2 {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (aux_sym_6713 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have aux_sym_7917 : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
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
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => aux_sym_6713 a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, aux_sym_7917⟩)]
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def aux_sym_8456 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  aux_decl_369 (aux_sym_9362 K v) fun i => (y i).step (a - β i)

theorem aux_lt_lem_835 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    matrixCardDef_6 v y β a = aux_sym_3844.aux_sym_6360 (aux_sym_8456 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold matrixCardDef_6 aux_sym_8456
  rw [eq_of_matrix_lem_784]
theorem aux_lem_28133 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (aux_sym_8456 v y β) := by
  exact fun a a' aux_sym_9233 => aux_le_lem_24 _ fun i => (y i).anti (by linarith)
theorem le_of_matrix_lem_31 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).aux_sym_139 (fun j => (v j i : K)) ≤ aux_sym_8456 v y β a := by
  exact le_of_matrix_lem_119 (M := M.toAuxStruct26) (aux_sym_9362 K v) (fun i => (y i).step (a - β i)) i
theorem aux_le_lem_8075 [DecidableEq ρ] (hm : M.aux_sym_127 = 1) {v : Matrix ρ κ ℤ} (aux_sym_6589 : matrixDef_298 v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (h_step_45126 : ∀ β', aux_sym_1282 v y β + ∑ i, sh i * (β' i - β i) ≤ aux_sym_1282 v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (aux_sym_6713 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).aux_sym_139 (fun j => (v j k : K)) ≤ aux_sym_8456 v y β a)
    (h₂ : ∀ a, c < a → aux_sym_3844.aux_sym_6360 (M := M)
      (aux_sym_8456 v y β a ⊔ ((y k).step (a - δ - β k)).aux_sym_139 fun j => (v j k : K)) -
      aux_sym_3844.aux_sym_6360 (aux_sym_8456 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, aux_sym_3844.aux_sym_6360 (aux_sym_8456 v y β' a) ≤
      aux_sym_3844.aux_sym_6360 (aux_sym_8456 v y β a ⊔ ((y k).step (a - δ - β k)).aux_sym_139 fun j => (v j k : K)) := fun a =>
    aux_sym_3844.aux_sym_4351.monotone <| aux_le_lem fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (le_of_matrix_lem_31 v y β a i).trans le_sup_left
  have hi := integral_le_of_integrable_lem_2
    ((integrable_lem_32 hm aux_sym_6589 y β').sub (integrable_lem_32 hm aux_sym_6589 y β)) hg aux_sym_6713 hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, aux_lt_lem_835]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, aux_lt_lem_835]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (integrable_lem_32 hm aux_sym_6589 y β') (integrable_lem_32 hm aux_sym_6589 y β)] at hi
  have := h_step_45126 β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold aux_sym_1282 at this
  exact le_of_mul_le_mul_right (by linarith) hδ
structure AuxNs3880 [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = aux_decl_369 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ aux_sym_139 (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def nnrealDef_195 (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def aux_sym_6661 (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem matrix_lem_11 [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    matrixDef_298 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem matrix_lem_23 [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace AuxNs3880
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : AuxNs3880 y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (aux_sym_4395 : 0 < ϑ)
include h

theorem aux_le_lem_44 (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.aux_le_lem_44 ⟨m, by omega⟩)
theorem aux_le_lem_4524 (i : Fin n) : aux_sym_139 (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem sum_lem_109 (hm : M.aux_sym_127 = 1) :
    ∑ k, Sum.elim (fun j => aux_sym_3844.aux_sym_6360 ((y j).step (b j)))
      (fun i : Fin n => aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => aux_sym_3844.aux_sym_6360 (S i)) n
  rw [h.last, aux_sym_3844.aux_eq_lem_930, hm, mul_one, h.zero, matrix_sum_eq_lem_7, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ aux_sym_4395

theorem matrix_le_lem_14 {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ aux_sym_8456 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (aux_le_lem fun j => ?_)
    have hj := le_of_matrix_lem_31 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) a (.inl j)
    rw [matrix_lem_23] at hj
    simp only [nnrealDef_195, aux_sym_6661, Sum.elim_inl, aux_sym_6440.aux_sym_10291 hξ] at hj
    refine (aux_lem_25864 _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := le_of_matrix_lem_31 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - aux_sym_6661 n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [aux_sym_6661, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show nnrealDef_195 n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, aux_sym_6440.aux_sym_8603, if_pos hz] at hc
variable (hm : M.aux_sym_127 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_step_45126 : ∀ β', aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) +
      ∑ i, sh i * (β' i - aux_sym_6661 n b ξ ϑ i) ≤
    aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) β')
include hm h_step_45126

theorem aux_le_lem_9688 (i : Fin n) : sh (.inr i) ≤ aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i) := by
  have hD0 : 0 ≤ aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i) :=
    sub_nonneg.2 (aux_sym_3844.aux_sym_4351.monotone (h.aux_le_lem_44 i))
  refine (aux_le_lem_8075
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (matrix_lem_11 v) h_step_45126 (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    aux_sym_4395 (fun a ha => (aux_lem_25864 _ le_top).trans ((h.aux_le_lem_4524 i).trans
      (h.matrix_le_lem_14 hξ aux_sym_4395 (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (aux_sym_3844.aux_sym_4351.monotone (sup_le_sup_left (aux_lem_25864 _ le_top) _)) _).trans
      ((aux_le_lem_5442 (h.matrix_le_lem_14 hξ aux_sym_4395 i.isLt.le ha') (aux_sym_139 (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - aux_sym_6661 n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [aux_sym_6661, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show nnrealDef_195 n y ξ (.inr i) = 0 from rfl, aux_sym_6440.aux_sym_8603, if_neg hz,
      sup_eq_left.2 ((aux_lem_25864 _ bot_le).trans
        (le_of_matrix_lem_31 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) a (.inr i)))]
    simp
theorem aux_le_lem_4324 (j : ρ) : sh (.inl j) ≤ aux_sym_3844.aux_sym_6360 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (aux_le_lem_8075 (g := fun a => aux_sym_3844.aux_sym_6360 ((y j).step ((a - aux_sym_6661 n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (matrix_lem_11 v) h_step_45126 (.inl j)
    (fun a a' aux_sym_9233 => aux_sym_3844.aux_sym_4351.monotone ((y j).anti (by gcongr)))
    (fun a => aux_sym_3844.aux_le_lem_9167 _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.matrix_le_lem_14 hξ aux_sym_4395 le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := le_of_matrix_lem_31 (Matrix.fromCols 1 v) (nnrealDef_195 n y ξ) (aux_sym_6661 n b ξ ϑ) a (.inl j)
    simp only [nnrealDef_195, Sum.elim_inl, aux_sym_6440.aux_sym_10291 hξ] at hb ⊢
    exact aux_le_lem_5003 _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [aux_sym_6661, Sum.elim_inl]
    field_simp
    ring
end AuxNs3880

theorem tendsto_nhds_lem_296 (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => aux_sym_3844.aux_sym_6360 (y.step (b - c / Real.exp t))) atTop
      (𝓝 (aux_sym_3844.aux_sym_6360 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := aux_sym_7861.tendsto_nhds_lem_204 hanti
  rwa [e] at this
end AuxNs2512
end aux_sym_4249
