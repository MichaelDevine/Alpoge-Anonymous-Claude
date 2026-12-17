module

public import Proofs.Measure.MeasureIntegralLinIndep2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1266
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ}

theorem lt_of_nnreal_lem_18 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ aux_sym_3054 η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    aux_sym_7499 η l j ϱ γ i μ = if i < j then ϱ * aux_sym_6937 η l μ else if i = j then γ μ else 0 := by
  have off : γ * (1 - aux_sym_6937 η l) = 0 := funext fun μ => by
    by_cases h : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, h, hγ]
  have on : γ * aux_sym_6937 η l = γ := funext fun μ => by
    by_cases h : μ ∈ aux_sym_3054 η l <;> simp [aux_sym_6937, h, hγ]
  rw [aux_sym_7499, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem eq_of_nnreal_lem_269 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ aux_sym_3054 η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ aux_sym_7499 η l j ϱ γ = aux_sym_7499 η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, lt_of_nnreal_lem_18 hγ, lt_of_nnreal_lem_18 fun μ hμ => by simp [hγ μ hμ]]
  by_cases h : μ ∈ aux_sym_3054 η l <;> split_ifs <;> simp [aux_sym_6937, h, le]
omit [Fact p.Prime] in
theorem integrable_lem_95 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ : ℝ → ℝ≥0}
    (hγ : aux_sym_5666 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem integral_le_of_nnreal_lem_2 (h : aux_sym_5591 p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • aux_sym_18 η l) μ : ℝ) - (l.toNNReal • aux_sym_6937 η l) μ) ^ 2 ∂measureEnnrealDef p ≤ l ^ 2 / ρ := by
  refine le_trans (le_of_eq ?_) (h.integral_le_lem_24 (ρ := ρ) hρ)
  rw [← integral_indicator (s := aux_sym_3054 η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l (by linarith [h.aux_sym_1247])
  by_cases hμ : μ ∈ aux_sym_3054 η l
  · simp only [aux_sym_6937, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ * aux_sym_18 η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have : aux_sym_18 η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.aux_lem_369 μ).2.1 e))
    simp [aux_sym_6937, hμ, this]

variable [W.IsDense] {D : AuxNs413 W} {G : aux_sym_6687 W j} {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l)
  (hG : aux_sym_8606 D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : aux_sym_6687 W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem integral_dist_eq_lem (hx' : O.Lift ϱ β' x') {L} (hL : AuxNs2909 L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂measureEnnrealDef p := by
  have int : ∀ {γ γ' : ℝ → ℝ≥0}, aux_sym_5666 p γ → aux_sym_5666 p γ' → Integrable (fun μ => (γ μ * γ' μ : ℝ)) (measureEnnrealDef p) :=
    fun hγ hγ' => O.aux_decl_3 h hG ▸ integrable_lem_95 O.Z.aux_eq_zero_lem_292 (hγ.mul hγ')
  have sq : ∀ μ, ((β μ : ℝ) - β' μ) ^ 2 = (β μ * β μ + β' μ * β' μ) - 2 * (β μ * β' μ) := fun μ => by ring
  simp only [sq]
  rw [dist_lem, ← aux_sym_2604, ← aux_sym_2604, hx.aux_sym_4277 h hG hx hL, hx'.aux_sym_4277 h hG hx' hL, hx.aux_sym_4277 h hG hx' hL,
    integral_sub ((int hx.aux_sym_8338 hx.aux_sym_8338).fun_add (int hx'.aux_sym_8338 hx'.aux_sym_8338)) ((int hx.aux_sym_8338 hx'.aux_sym_8338).const_mul 2),
    integral_add (int hx.aux_sym_8338 hx.aux_sym_8338) (int hx'.aux_sym_8338 hx'.aux_sym_8338), integral_const_mul]
  ring

theorem aux_lem_9318 (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ aux_sym_3054 η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (aux_decl_243 W c x) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.aux_sym_9678
  have hδ : aux_sym_5666 p ((fun _ => c) ⊓ β) := (aux_sym_5666.const c).min hx.aux_sym_8338.1
  have hL : AuxNs2909 (aux_sym_9634 (aux_sym_253 0 : aux_sym_7019 p j)) := aux_lem_17204 (aux_ne_zero_lem_203 0)
  have eqv := of_nnreal_lem_163 hx.aux_sym_2841.eqv c
  set Q := aux_decl_243 W c x (aux_sym_9634 (aux_sym_253 0)) with hQ
  set aux_sym_444 := c • O.G' (aux_sym_253 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with h_step_26704
  have aux_sym_8686 : aux_sym_6129 (O.G' (aux_sym_253 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.aux_lem_7941 h hG (aux_ne_zero_lem_203 0)).aux_sym_8338 hδ).1 _ (by simp)
  have h_step_45427 : aux_sym_2804 aux_sym_444 ^ 2 =
      c * c * (j * aux_sym_197 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [aux_eq_lem_15214, aux_sym_1725, aux_sym_8686, aux_eq_lem_14871, mul_pow, aux_eq_lem_11370 h hG, ← aux_sym_2604, O.Z.aux_eq_lem_7142 hδ hδ (by simp)]
    ring
  have up := aux_decl_293 D c (aux_sym_10382 hx.aux_sym_8338) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [lt_of_nnreal_lem_18 supp]
      by_cases hμ : μ ∈ aux_sym_3054 η l <;> split_ifs <;> simp [aux_sym_6937, hμ, hβ]) hx.aux_sym_2841.eqv hx.aux_sym_3679 aux_lem_14417
  rw [eq_of_nnreal_lem_269 supp le, ← hQ, ← aux_sym_92, ← aux_sym_2604 (aux_sym_92 ..), integral_of_zmod_nnreal_lem_2 h hδ hδ hL, ← O.aux_decl_3 h hG, ← h_step_45427] at up
  have lim := (aux_lem_14417 (p := p) (j := j)).tendsto_nhds_of_nnreal_lem_2 hx.aux_sym_2841.eqv c
  have mem : ∀ i, auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 (i + 1))) ∈ auxDef_14229 G 1 := fun i =>
    subset_closure ⟨_, finsupp_lem_58 h hG hx i.succ_ne_zero hc le⟩
  have cone := aux_lem_18337 h hG (1 : aux_sym_2902 p j)
  have h_step_9128 := fun N => (dist_finset_le_lem_4 _ N).2.2.2 _ (cone.1.aux_sym_571 cone.2) fun i _ => mem i
  have h_step_4302 : Q ∈ auxDef_14229 G 1 := cone.2.mem_of_tendsto lim (.of_forall h_step_9128)
  have low : aux_sym_2804 aux_sym_444 ^ 2 ≤ aux_sym_6129 (O.aux_sym_8744 Q) aux_sym_444 := by
    have lim' : Tendsto (fun N => O.aux_sym_8744 (aux_sym_2528 (fun i => auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 (i + 1)))) N)) atTop
        (𝓝 (O.aux_sym_8744 Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (dist_eq_lem_82 h hG O.T (h_step_9128 N) h_step_4302).1.symm)
    refine ge_of_tendsto' ((continuous_lem_125.tendsto (O.aux_sym_8744 Q, aux_sym_444)).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, AuxNs5555.aux_sym_8744, aux_eq_lem_7815 h hG O.T mem]
    refine le_trans ?_ ((dist_finset_le_lem_4 _ N).1 aux_sym_444)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      h_step_45427.trans_le (aux_decl_171 h hG hx i.succ_ne_zero le)
  have h_step_46163 : aux_sym_2804 (O.aux_sym_8744 Q) = aux_sym_2804 Q := (aux_sym_6440.aux_le_lem_396 _ _ _ Q 0).2
  have aux_sym_8744 : O.aux_sym_8744 Q = aux_sym_444 := aux_eq_lem_10541
    ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 (by rw [h_step_46163]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have aux_sym_8290 : aux_sym_7087 (aux_sym_6141 W (j + 1) (aux_sym_9634 (aux_sym_253 0))) Q (aux_sym_92 D η l j c ((fun _ => c) ⊓ β) (aux_sym_9634 (aux_sym_253 0))) := by
    rw [← h_step_46163, aux_sym_8744, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have aux_sym_3679 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (aux_decl_243 W c x L) (aux_sym_92 D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := aux_lem_28708 hL hL'
    rw [← aux_lem_3171 _ g _ hL, ← eqv g _ hL, aux_sym_92, ← (of_nnreal_lem_153 (aux_sym_10382 hδ)).eqv g _ hL, aux_sym_7087, aux_eq_lem_10457]
    exact aux_sym_8290
  have aux_sym_6553 := O.aux_lem_27726 h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, aux_lem_2224 hx.aux_sym_2841.eqv c, fun L hL' => ?_, aux_sym_8744, aux_sym_3679⟩
  · simpa using ((aux_sym_3679 L hL').aux_sym_1611 hL' hp (aux_sym_10382 hδ)).1 0
  · obtain ⟨g, rfl⟩ := aux_lem_28708 hL hL'
    rw [← eqv g _ hL, ← aux_sym_6553.aux_sym_2841.eqv g _ hL, aux_sym_5245]
    refine (dist_eq_lem_82 h hG O.T h_step_4302 (subset_closure ⟨_, aux_sym_6553.aux_sym_4902 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← AuxNs5555.aux_sym_8744, aux_sym_8744, aux_sym_876]
    exact (eq_of_nnreal_lem_460 (O.G' (aux_sym_253 0)) _ c).trans (by rw [aux_sym_8686, aux_eq_lem_11370 h hG, add_zero])

end aux_sym_4249.aux_sym_1256.AuxNs1266
