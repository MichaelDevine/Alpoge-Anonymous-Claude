module

public import Proofs.Measure.MeasureIntegralPolyNeZero
public import Proofs.Measure.MeasureIntegrableIntegralEq14

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct315
namespace aux_sym_10033
namespace AuxNs3080
variable {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : aux_sym_8690 Λ M} {ε δ : ℝ}

def sumDef_114 (x : aux_sym_8690 Λ M) : ℝ := ∑ v ∈ N, aux_sym_8690.aux_sym_281 v (z v) x - x.aux_sym_92.toReal

theorem aux_eq_zero_lem_596 (s : OnePoint K) (y : M.F) : aux_sym_8690.aux_sym_281 s y (⊥ : aux_sym_8690 Λ M) = 0 := by
  rw [← aux_sym_8690.aux_eq_lem_16445, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076]
theorem aux_eq_lem_6729 (s : OnePoint K) (y : M.F) : aux_sym_8690.aux_sym_281 s y (⊤ : aux_sym_8690 Λ M) = y.aux_sym_181 := by
  rw [← aux_sym_8690.aux_eq_lem_1504, aux_sym_8690.aux_eq_lem_1582, aux_sym_6440.aux_eq_lem_4633]
theorem aux_lem_16155 : aux_sym_8690.aux_sym_92 (⊥ : aux_sym_8690 Λ M) = 0 := by rw [← aux_sym_8690.aux_eq_lem_16445, aux_sym_8690.aux_sym_6204]
theorem aux_eq_zero_lem_49 : aux_sym_8690.aux_sym_92 (⊤ : aux_sym_8690 Λ M) = 0 := by rw [← aux_sym_8690.aux_eq_lem_1504, aux_sym_8690.aux_sym_6204]
theorem aux_eq_zero_lem_1633 : sumDef_114 N z (⊥ : aux_sym_8690 Λ M) = 0 := by simp [sumDef_114, aux_eq_zero_lem_596, aux_lem_16155]
theorem sum_eq_lem_17 : sumDef_114 N z (⊤ : aux_sym_8690 Λ M) = ∑ v ∈ N, (z v).aux_sym_181 := by simp [sumDef_114, aux_eq_lem_6729, aux_eq_zero_lem_49]

theorem aux_ne_lem_252 (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : (aux_sym_8690.gen Λ f 𝔟 h).aux_sym_92 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (aux_sym_8690.ennreal_le_lem_5 f 𝔟 h)

theorem aux_ne_lem_173 (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) : (x ⊔ y).aux_sym_92 ≠ ∞ ∧ (x ⊓ y).aux_sym_92 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (aux_sym_8690.aux_le_lem_3440 x y))

theorem aux_le_lem_4752 (f : ℕ) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) : auxDef_6549 Λ N z f 𝔟 ≤ sumDef_114 N z (aux_sym_8690.gen Λ f 𝔟 h) := by
  simp only [auxDef_6549, sumDef_114, aux_sym_8690.aux_eq_lem_3269]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.aux_le_lem_6648 (Λ.Q f).coe_nonneg)
    (aux_sym_8690.ennreal_le_lem_5 f 𝔟 h)) _

theorem sum_le_lem_230 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : aux_sym_8690 Λ M, aux_decl_247 x y ≤ δ → ∑ v ∈ N, aux_sym_8690.aux_sym_281 v (z v) x ≤ ∑ v ∈ N, aux_sym_8690.aux_sym_281 v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, aux_sym_2804 (z v) := Finset.sum_nonneg fun v _ => aux_sym_6881 _
  refine ⟨(ε / (∑ v ∈ N, aux_sym_2804 (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (aux_sym_8690.aux_sym_281 v (z v) x - aux_sym_8690.aux_sym_281 v (z v) y) ≤ ∑ v ∈ N, aux_sym_2804 (z v) * √(aux_decl_247 x y) :=
    Finset.sum_le_sum fun v _ => aux_sym_8690.aux_le_lem_2807 v (z v) x y
  have h₂ : √(aux_decl_247 x y) ≤ ε / (∑ v ∈ N, aux_sym_2804 (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (aux_decl_247 x y)]

theorem aux_le_lem_7839 (y : aux_sym_8690 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : aux_sym_8690 Λ M, x.aux_sym_92 ≠ ∞ → aux_decl_247 x y ≤ δ → y.aux_sym_92.toReal ≤ x.aux_sym_92.toReal + ε := by
  by_contra! aux_sym_8494
  choose x fin aux_sym_3679 lt using fun n : ℕ => aux_sym_8494 (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.aux_sym_92 ≤ ENNReal.ofReal (y.aux_sym_92.toReal - ε) :=
    aux_sym_8690.aux_sym_10317 x y _ (squeeze_zero (fun _ => aux_le_lem_7355 _ _) aux_sym_3679 tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).aux_sym_92)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).aux_sym_92)]) le
  linarith

theorem aux_le_lem_6145 (y : aux_sym_8690 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : aux_sym_8690 Λ M, x.aux_sym_92 ≠ ∞ → aux_decl_247 x y ≤ δ → sumDef_114 N z x ≤ sumDef_114 N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_le_lem_230 (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := aux_le_lem_7839 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [sumDef_114]
  linarith

theorem eventually_filter_le_lem_26 (hx : x.aux_sym_92 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586),
    aux_decl_247 (aux_sym_8690.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.aux_sym_92 / Λ.Q f ≤ x.aux_sym_92.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, aux_sym_3679, aux_sym_4448⟩ := x.aux_lem_14106 hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, aux_sym_3679.1, aux_eq_lem_10867 x _ ▸ (aux_sym_8690.aux_iff_lem_1894 _ _ ε).2 aux_sym_3679.2, aux_sym_4448⟩ ?_⟩
  rintro f - ⟨𝔠, h, aux_sym_3679, aux_sym_4448⟩
  refine ⟨𝔠.pull Λ, (𝔠.aux_lem_3952 Λ).2.1.2 h, by rwa [aux_sym_8690.aux_lem_31100], aux_sym_4448.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.aux_lem_3952 Λ).2.2, aux_eq_lem_15392, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem eventually_filter_le_lem_42 (hx : x.aux_sym_92 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586),
    aux_decl_247 (aux_sym_8690.gen Λ f 𝔟 h) x ≤ δ ∧ sumDef_114 N z x ≤ auxDef_6549 Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := sum_le_lem_230 (Λ := Λ) N z (half_pos hε)
  filter_upwards [eventually_filter_le_lem_26 hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, aux_sym_3679, aux_sym_4448⟩
  refine ⟨𝔟, h, aux_sym_3679.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (aux_eq_lem_10867 x _ ▸ aux_sym_3679.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [aux_sym_8690.aux_eq_lem_3269] at this
  simp only [sumDef_114, auxDef_6549]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).AuxNs381 R)
include hz

theorem aux_le_lem_9251 (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x + sumDef_114 N z y ≤ sumDef_114 N z (x ⊔ y) + sumDef_114 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := aux_le_lem_6145 N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := aux_le_lem_6145 N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, aux_sym_3679, low⟩, h_step_20252, h', aux_sym_827, aux_sym_10273⟩ :=
    ((eventually_filter_le_lem_42 N z hx hε' hδ).and (eventually_filter_le_lem_42 N z hy hε' hδ)).exists
  have aux_sym_10973 := aux_le_lem_4938 (aux_sym_8690.gen Λ f 𝔟 h) x (aux_sym_8690.gen Λ f h_step_20252 h') y
  rw [← aux_sym_8690.aux_eq_lem_9138, ← aux_sym_8690.aux_eq_lem_1029] at aux_sym_10973
  have := sup _ (aux_ne_lem_252 f _ (h.aux_decl_351 h'))
    (by linarith [min_le_left δ₁ δ₂, aux_le_lem_7355 (aux_sym_8690.gen Λ f _ (h.aux_decl_208 h')) (x ⊓ y)])
  have := inf _ (aux_ne_lem_252 f _ (h.aux_decl_208 h'))
    (by linarith [min_le_right δ₁ δ₂, aux_le_lem_7355 (aux_sym_8690.gen Λ f _ (h.aux_decl_351 h')) (x ⊔ y)])
  linarith [aux_le_lem_508 Λ (N := N) hz f h h', aux_le_lem_4752 (Λ := Λ) N z f (h.aux_decl_351 h'),
    aux_le_lem_4752 (Λ := Λ) N z f (h.aux_decl_208 h')]

theorem aux_le_lem_378 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (hx : x.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x ≤ sumDef_114 N (fun v => d.aux_sym_4638 (z v)) (aux_sym_8690.aux_sym_10573 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, aux_sym_9726⟩ := aux_le_lem_6145 N (fun v => d.aux_sym_4638 (z v)) (aux_sym_8690.aux_sym_10573 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, aux_sym_3679, low⟩ := (eventually_filter_le_lem_42 N z hx (half_pos hε) hδ).exists
  have aux_sym_10973 := aux_le_lem_4863 (aux_sym_8690.aux_sym_10573 (Λ := Λ) d).monotone (aux_sym_8690.aux_eq_lem_7730 d) (aux_sym_8690.gen Λ f 𝔟 h) x
  rw [aux_sym_8690.aux_eq_lem_15110] at aux_sym_10973
  linarith [aux_sym_9726 _ (aux_ne_lem_252 f _ _) (aux_sym_10973.trans aux_sym_3679), aux_le_lem_8499 Λ (N := N) d hz f h,
    aux_le_lem_4752 (Λ := Λ) N (fun v => d.aux_sym_4638 (z v)) f (𝔟.tendsto_nhds_le_lem_25 d h).1]
end Bounded

theorem aux_eq_lem_4703 (s : OnePoint K) (y : M.F) (x : aux_sym_8690 Λ M) : AuxNs4528.aux_sym_281 s y (aux_sym_6440.aux_sym_294 x) = aux_sym_8690.aux_sym_281 s y x :=
  aux_sym_6440.aux_eq_lem_6874 (aux_eq_zero_lem_596 s y) x

theorem continuous_lem_132 (s : OnePoint K) (x : aux_sym_8690 Λ M) : Continuous fun y : M.F => aux_sym_8690.aux_sym_281 s y x := by
  refine (LipschitzWith.of_le_add_mul' (aux_sym_2804 (aux_sym_6440.aux_sym_294 x)) fun y y' => ?_).continuous
  have := AuxNs4528.dist_le_lem_345 (aux_sym_6440.aux_sym_294 x) s y y'
  rw [aux_eq_lem_4703, aux_eq_lem_4703] at this
  linarith

theorem tendsto_nhds_lem_104 (x : aux_sym_8690 Λ M) :
    Tendsto (fun A : ℝ≥0 => sumDef_114 N (fun v => (z v).aux_decl_133 A) x) atTop (𝓝 (sumDef_114 N z x)) :=
  (tendsto_finsetSum N fun v _ => ((continuous_lem_132 v x).tendsto _).comp (z v).tendsto_nhds_lem_256).sub_const _

theorem aux_le_lem_8913 (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x + sumDef_114 N z y ≤ sumDef_114 N z (x ⊔ y) + sumDef_114 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_104 N z x).add (tendsto_nhds_lem_104 N z y))
    ((tendsto_nhds_lem_104 N z _).add (tendsto_nhds_lem_104 N z _))
    fun A => aux_le_lem_9251 N (fun v => (z v).of_nnreal_lem_371 A) hx hy

theorem aux_le_lem_5519 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (hx : x.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x ≤ sumDef_114 N (fun v => d.aux_sym_4638 (z v)) (aux_sym_8690.aux_sym_10573 d x) := by
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_104 N z x) (tendsto_nhds_lem_104 N _ _) fun A => ?_
  simpa only [aux_sym_3844.AuxStruct334.aux_sym_4638, aux_sym_6440.eq_of_nnreal_lem_240] using
    aux_le_lem_378 N (fun v => (z v).of_nnreal_lem_371 A) d hx

end AuxNs3080
end aux_sym_10033
end aux_sym_4249
