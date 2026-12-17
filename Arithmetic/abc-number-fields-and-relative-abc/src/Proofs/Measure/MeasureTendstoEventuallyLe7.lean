module

public import Proofs.Measure.MeasureSubgroupPrime

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2206
open AuxNs2171
variable {R : AuxNs6363} {σ : Type} [Fintype σ]

theorem dist_le_lem_264 (W : AuxStruct239 R) {Z : σ → auxDef_6683} (h : AuxStruct239.AuxStruct302 R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.dist_sum_eq_lem_4 h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.fld_2002.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem nnreal_le_lem_77 (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(nnrealDef_68 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • nnrealDef_68 o t) p| ≤ 1 := by
  simp only [nnrealDef_68, aux_sym_10420, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem aux_le_lem_5118 (W : AuxStruct239 R) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      AuxNs99 W Z z k (nnrealDef_68 o fun α => k α) (e * r) ∧
      dist (W.K Z (nnrealDef_68 o fun α => k α)) ((r : ℝ≥0) • W.K Z (nnrealDef_68 o t)) ≤ e * r := by
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 h
  obtain ⟨C, hC⟩ := dist_le_lem_264 W aux_sym_425
  have aux_sym_7269 : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, aux_sym_3399, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    aux_sym_7269 (NNReal.coe_pos.2 (ht α)) 1).and ((aux_sym_7269 he C).and (W.eventually_filter_le_lem_9 (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (aux_lem_4165 z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.eq_of_nnreal_lem_186 aux_sym_425, mul_comm e]
    exact (hC _ _ (nnreal_le_lem_77 o t r)).trans aux_sym_3399

theorem aux_lem_25526 {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.aux_decl_53 (z α)) {e v : ℝ} (he : 0 < e) (aux_sym_6589 : 0 < v) :
    ∃ τ : W.toAuxStruct239.AuxNs3, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (aux_sym_2804 (W.K Z (nnrealDef_68 o t)) + 2 * e) ∧
      ∀ x, aux_sym_6129 x (W.K Z (nnrealDef_68 o t)) - (v * aux_sym_2804 (W.K Z (nnrealDef_68 o t)) + 2 * e) * aux_sym_2804 x ≤ τ.aux_sym_5421 x := by
  set ω := W.K Z (nnrealDef_68 o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := aux_le_lem_5118 W.toAuxStruct239 h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := aux_le_lem_2665 one_pos aux_sym_6589
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have aux_sym_10202 : ∀ α, m * (k α * (v / r)) < R.aux_decl_53 (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.aux_decl_53 (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, aux_sym_1175, aux_sym_5767, fixed, aux_sym_3679⟩ := aux_lem_15662 W h st (fun α => (hk α).1) m (div_pos aux_sym_6589 hr') aux_sym_10202
  have aux_sym_827 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (aux_sym_3679 β) ((W.dist_fld_9 _ _ _ (ok β).1).trans close))
    linarith
  have aux_sym_2510 : ∀ β, (aux_sym_360.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (aux_sym_2804 ω + 2 * e) := fun β => by
    have h₁ := dist_le_of_nnreal_lem_41 W.toAuxStruct239 (ok β).1 _ _ (aux_sym_827 β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) aux_sym_6589.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => aux_sym_1175 i h, aux_sym_5767, fixed, _, aux_sym_2510⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (aux_sym_6129 x ω - 2 * e * aux_sym_2804 x) ≤ (aux_sym_360.fin (u β)).depth R * W.aux_sym_5047 _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (le_of_dist_nnreal_lem_12 W.toAuxStruct239 (ok β).1 x _ _ (aux_sym_827 β)) (div_pos aux_sym_6589 hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * aux_sym_6129 x ω ≤ v * (aux_sym_2804 x * aux_sym_2804 ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (AuxNs4291.aux_le_lem_2748 x ω) (abs_nonneg _) aux_sym_6589.le
  have tail : m * v * (2 * e * aux_sym_2804 x) ≤ 2 * e * aux_sym_2804 x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem aux_le_lem_5259 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem aux_le_lem_4344 {m v : ℝ} (hm : 0 ≤ m) (aux_sym_6589 : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add aux_sym_6589]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm aux_sym_6589.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end aux_sym_4249.AuxNs1028.AuxNs2206
