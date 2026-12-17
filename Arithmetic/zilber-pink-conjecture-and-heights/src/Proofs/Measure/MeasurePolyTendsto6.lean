module
public import Proofs.Measure.MeasureIntegralPolyNeZero2
public import Proofs.Measure.MeasurableMeasureIntegrableEq42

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
theorem aux_lem_16155 : aux_sym_8690.aux_sym_92 (⊥ : aux_sym_8690 Λ M) = 0 := by rw [← aux_sym_8690.aux_eq_lem_16445]; exact aux_sym_8690.aux_sym_6204 _
theorem aux_eq_zero_lem_49 : aux_sym_8690.aux_sym_92 (⊤ : aux_sym_8690 Λ M) = 0 := by rw [← aux_sym_8690.aux_eq_lem_1504]; exact aux_sym_8690.aux_sym_6204 _
theorem aux_eq_zero_lem_1633 : sumDef_114 N z (⊥ : aux_sym_8690 Λ M) = 0 := by simp [sumDef_114, aux_eq_zero_lem_596, aux_lem_16155]
theorem sum_eq_lem_17 : sumDef_114 N z (⊤ : aux_sym_8690 Λ M) = ∑ v ∈ N, (z v).aux_sym_181 := by simp [sumDef_114, aux_eq_lem_6729, aux_eq_zero_lem_49]

theorem aux_ne_lem_252 (f : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : (aux_sym_8690.gen Λ f 𝔟 h).aux_sym_92 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (aux_sym_8690.ennreal_le_lem_5 f 𝔟 h)

theorem aux_ne_lem_173 (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) : (x ⊔ y).aux_sym_92 ≠ ∞ ∧ (x ⊓ y).aux_sym_92 ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (aux_sym_8690.aux_le_lem_3440 x y))

theorem aux_le_lem_4752 (f : ℕ) {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) : auxDef_6549 Λ N z f 𝔟 ≤ sumDef_114 N z (aux_sym_8690.gen Λ f 𝔟 h) := by
  simp only [auxDef_6549, sumDef_114, aux_sym_8690.aux_eq_lem_3269]
  linarith [ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.aux_le_lem_6648 (Λ.Q f).coe_nonneg)
    (aux_sym_8690.ennreal_le_lem_5 (Λ := Λ) f 𝔟 h)]

theorem sum_le_lem_230 (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : aux_sym_8690 Λ M, aux_decl_247 x y ≤ δ → ∑ v ∈ N, aux_sym_8690.aux_sym_281 v (z v) x ≤ ∑ v ∈ N, aux_sym_8690.aux_sym_281 v (z v) y + ε := by
  set S := ∑ v ∈ N, aux_sym_2804 (z v)
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => aux_sym_6881 _
  refine ⟨(ε / (S + 1)) ^ 2, by positivity, fun x y hxy => ?_⟩
  have hr : √(aux_decl_247 x y) ≤ ε / (S + 1) := (Real.sqrt_le_sqrt hxy).trans_eq
      (Real.sqrt_sq (by positivity))
  have key := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    (aux_sym_8690.aux_le_lem_2807 v (z v) x y).trans (mul_le_mul_of_nonneg_left hr (aux_sym_6881 _))
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_div_assoc', le_div_iff₀ (by positivity)] at key
  nlinarith

theorem aux_le_lem_7839 (y : aux_sym_8690 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : aux_sym_8690 Λ M, x.aux_sym_92 ≠ ∞ → aux_decl_247 x y ≤ δ → y.aux_sym_92.toReal ≤ x.aux_sym_92.toReal + ε := by
  by_contra hno
  push Not at hno
  choose u hu using fun n : ℕ => hno (1 / (n + 1)) Nat.one_div_pos_of_nat
  have pos : 0 ≤ y.aux_sym_92.toReal - ε := by linarith [(hu 0).2.2, ENNReal.toReal_nonneg (a := (u 0).aux_sym_92)]
  have hle := aux_sym_8690.aux_sym_10317 u y (ENNReal.ofReal (y.aux_sym_92.toReal - ε))
    (squeeze_zero (fun n => aux_le_lem_7355 _ _) (fun n => (hu n).2.1)
      tendsto_one_div_add_atTop_nhds_zero_nat) fun n => by
    rw [← ENNReal.ofReal_toReal (hu n).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hu n).2.2])
  linarith [ENNReal.toReal_le_of_le_ofReal pos hle]

theorem aux_le_lem_6145 (y : aux_sym_8690 Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : aux_sym_8690 Λ M, x.aux_sym_92 ≠ ∞ → aux_decl_247 x y ≤ δ → sumDef_114 N z x ≤ sumDef_114 N z y + ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := sum_le_lem_230 N z (half_pos hε)
  obtain ⟨δ₂, h₂, H₂⟩ := aux_le_lem_7839 y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx hxy => ?_⟩
  simp only [sumDef_114]
  linarith [H₁ x y (hxy.trans (min_le_left _ _)), H₂ x hx (hxy.trans (min_le_right _ _))]

private theorem aux_lem_477 (f n : ℕ) (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) : ∃ (𝔠 : AuxNs4727 M) (hc : 𝔠.AuxNs586),
    aux_sym_8690.gen Λ (f + n) 𝔠 hc = aux_sym_8690.gen Λ f 𝔟 h ∧ 𝔠.aux_sym_92 / Λ.Q (f + n) = 𝔟.aux_sym_92 / Λ.Q f := by
  induction n with
  | zero => exact ⟨𝔟, h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨𝔠, hc, e, d⟩ := ih
    refine ⟨𝔠.pull Λ, (𝔠.aux_lem_3952 Λ).2.1.2 hc, (aux_sym_8690.aux_lem_31100 (f + n) hc).trans e, ?_⟩
    rw [← d, (𝔠.aux_lem_3952 Λ).2.2, ← add_assoc, aux_eq_lem_15392, NNReal.coe_mul, NNReal.coe_natCast,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Λ.q_pos.ne')]

theorem eventually_filter_le_lem_26 (hx : x.aux_sym_92 ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586),
    aux_decl_247 (aux_sym_8690.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.aux_sym_92 / Λ.Q f ≤ x.aux_sym_92.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, ⟨h, aux_sym_3679⟩, hd⟩ := aux_sym_8690.aux_lem_14106 x hx hε 0
  refine eventually_atTop.2 ⟨f₀, fun f hf => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨𝔠, hc, e, d⟩ := aux_lem_477 f₀ n 𝔟 h
  refine ⟨𝔠, hc, ?_, d.le.trans hd⟩
  rw [e, aux_eq_lem_10867]
  exact (aux_sym_8690.aux_iff_lem_1894 _ _ _).2 aux_sym_3679

theorem eventually_filter_le_lem_42 (hx : x.aux_sym_92 ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586),
    aux_decl_247 (aux_sym_8690.gen Λ f 𝔟 h) x ≤ δ ∧ sumDef_114 N z x ≤ auxDef_6549 Λ N z f 𝔟 + ε := by
  obtain ⟨η, hη, H⟩ := sum_le_lem_230 N z (half_pos hε)
  have m := min_le_right δ (min η (ε / 2))
  filter_upwards [eventually_filter_le_lem_26 hx (lt_min hδ (lt_min hη (half_pos hε)))] with f ⟨𝔟, h, aux_sym_3679, hd⟩
  refine ⟨𝔟, h, aux_sym_3679.trans (min_le_left _ _), ?_⟩
  have c := H x _ ((aux_eq_lem_10867 _ _).le.trans (aux_sym_3679.trans (m.trans (min_le_left _ _))))
  simp only [sumDef_114, auxDef_6549, aux_sym_8690.aux_eq_lem_3269] at c ⊢
  linarith [m.trans (min_le_right η (ε / 2))]

private theorem aux_le_lem_4062 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (a b : aux_sym_8690 Λ M) :
    aux_decl_247 (aux_sym_8690.aux_sym_10573 d a) (aux_sym_8690.aux_sym_10573 d b) ≤ aux_decl_247 a b := by
  have h₁ := AuxStruct315.aux_sym_5520 ((aux_sym_8690.aux_sym_10573 d).mono.le_map_sup a b)
  have h₂ := AuxStruct315.aux_sym_5520 ((aux_sym_8690.aux_sym_10573 d).mono.map_inf_le a b)
  rw [aux_sym_8690.aux_eq_lem_7730] at h₁ h₂
  simp only [AuxStruct315.aux_decl_247]
  linarith

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).AuxNs381 R)
include hz

theorem aux_le_lem_9251 (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x + sumDef_114 N z y ≤ sumDef_114 N z (x ⊔ y) + sumDef_114 N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h_step_51878 : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, H₁⟩ := aux_le_lem_6145 N z (x ⊔ y) h_step_51878
  obtain ⟨δ₂, h₂, H₂⟩ := aux_le_lem_6145 N z (x ⊓ y) h_step_51878
  have hδ : 0 < min δ₁ δ₂ / 2 := by positivity
  obtain ⟨f, ⟨𝔞, ha, aux_sym_2268, aux_sym_572⟩, ⟨𝔟, hb, nb, aux_sym_3338⟩⟩ :=
    ((eventually_filter_le_lem_42 N z hx h_step_51878 hδ).and (eventually_filter_le_lem_42 N z hy h_step_51878 hδ)).exists
  have j := aux_sym_8690.aux_eq_lem_9138 f ha hb ▸ aux_le_lem_4752 (Λ := Λ) N z f (ha.aux_decl_351 hb)
  have i := aux_sym_8690.aux_eq_lem_1029 f ha hb ▸ aux_le_lem_4752 (Λ := Λ) N z f (ha.aux_decl_208 hb)
  set a := aux_sym_8690.gen Λ f 𝔞 ha
  set b := aux_sym_8690.gen Λ f 𝔟 hb
  have aux_sym_3679 := aux_le_lem_4938 a x b y
  have := aux_le_lem_7355 (a ⊔ b) (x ⊔ y)
  have := aux_le_lem_7355 (a ⊓ b) (x ⊓ y)
  have := min_le_left δ₁ δ₂
  have := min_le_right δ₁ δ₂
  have fab := aux_ne_lem_173 (aux_ne_lem_252 (Λ := Λ) f 𝔞 ha) (aux_ne_lem_252 (Λ := Λ) f 𝔟 hb)
  linarith [aux_le_lem_508 Λ (N := N) hz f ha hb, H₁ _ fab.1 (by linarith),
    H₂ _ fab.2 (by linarith)]

theorem aux_le_lem_378 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (hx : x.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x ≤ sumDef_114 N (fun v => d.aux_sym_4638 (z v)) (aux_sym_8690.aux_sym_10573 d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := aux_le_lem_6145 N (fun v => d.aux_sym_4638 (z v)) (aux_sym_8690.aux_sym_10573 d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, aux_sym_3679, hd⟩ := (eventually_filter_le_lem_42 N z hx (half_pos hε) hδ).exists
  have aux_sym_4684 := aux_le_lem_8499 Λ (N := N) d hz f h
  have le := aux_sym_8690.aux_eq_lem_15110 d f h ▸
    aux_le_lem_4752 (Λ := Λ) N (fun v => d.aux_sym_4638 (z v)) f (𝔟.tendsto_nhds_le_lem_25 d h).1
  linarith [H _ (ne_top_of_le_ne_top (aux_ne_lem_252 f 𝔟 h) (aux_sym_8690.aux_le_lem_10487 d _))
    ((aux_le_lem_4062 d _ _).trans aux_sym_3679)]
end Bounded

theorem aux_eq_lem_4703 (s : OnePoint K) (y : M.F) (x : aux_sym_8690 Λ M) : AuxNs4528.aux_sym_281 s y (aux_sym_6440.aux_sym_294 x) = aux_sym_8690.aux_sym_281 s y x :=
  aux_sym_6440.aux_eq_lem_6874 (aux_eq_zero_lem_596 s y) x

theorem continuous_lem_132 (s : OnePoint K) (x : aux_sym_8690 Λ M) : Continuous fun y : M.F => aux_sym_8690.aux_sym_281 s y x := by
  refine (LipschitzWith.of_le_add_mul' (aux_sym_2804 (aux_sym_6440.aux_sym_294 x : AuxNs4528 Λ M)) fun y y' => ?_).continuous
  rw [← aux_eq_lem_4703, ← aux_eq_lem_4703]
  linarith [AuxNs4528.dist_le_lem_345 (aux_sym_6440.aux_sym_294 x) s y y']

theorem tendsto_nhds_lem_104 (x : aux_sym_8690 Λ M) :
    Tendsto (fun A : ℝ≥0 => sumDef_114 N (fun v => (z v).aux_decl_133 A) x) atTop (𝓝 (sumDef_114 N z x)) := by
  simp only [sumDef_114]
  exact (tendsto_finsetSum _ fun v _ => ((continuous_lem_132 v x).tendsto (z v)).comp
      (aux_sym_6440.tendsto_nhds_lem_256 (z v))).sub_const _

theorem aux_le_lem_8913 (hx : x.aux_sym_92 ≠ ∞) (hy : y.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x + sumDef_114 N z y ≤ sumDef_114 N z (x ⊔ y) + sumDef_114 N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_104 N z x).add (tendsto_nhds_lem_104 N z y))
    ((tendsto_nhds_lem_104 N z _).add (tendsto_nhds_lem_104 N z _))
    fun A => aux_le_lem_9251 N (fun v => aux_sym_6440.of_nnreal_lem_371 (z v) A) hx hy

theorem aux_le_lem_5519 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (hx : x.aux_sym_92 ≠ ∞) :
    sumDef_114 N z x ≤ sumDef_114 N (fun v => d.aux_sym_4638 (z v)) (aux_sym_8690.aux_sym_10573 d x) := by
  have clip (A : ℝ≥0) (y : M.F) : d.aux_sym_4638 (y.aux_decl_133 A) = (d.aux_sym_4638 y).aux_decl_133 A := aux_sym_6440.eq_of_nnreal_lem_240 _ _ _ A y
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_104 N z x) ?_
    fun A => aux_le_lem_378 N (fun v => aux_sym_6440.of_nnreal_lem_371 (z v) A) d hx
  simpa only [clip] using tendsto_nhds_lem_104 N (fun v => d.aux_sym_4638 (z v)) (aux_sym_8690.aux_sym_10573 d x)

end AuxNs3080
end aux_sym_10033
end aux_sym_4249
