module
public import Proofs.PolynomialRings.MatrixLinearNs1650PointsArtinGalois744
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs564Part2
import Proofs.PolynomialRings.PolynomialRingsNs2108LogAbsLe
import Proofs.CoreArithmetic.PolynomialRingsNs2108TendstoEq390
import Proofs.PolynomialRings.PolynomialRingsNs1436SubmoduleIffPart2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights Heights.ConvexMeasureNs2052 Heights.PolynomialRingsNs2108 PolynomialRingsNs1436 UniqueFactorizationMonoid

private theorem core_arithmetic_eq_lem_13988 {ε : ℝ} (hε : 0 < ε) (h : ∀ K : ℝ, ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧
    a + b = c ∧ Nat.Coprime a b ∧ K * (radical (a * b * c) : ℕ) ^ (1 + ε) < (c : ℝ)) {k : ℕ}
    (hk : 2 ≤ k) :
    ∃ a b c : ℕ, (0 < a ∧ a < b) ∧ a + b = c ∧ Nat.Coprime a b ∧ k < c ∧
      (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
  obtain ⟨a, b, c, ha, hb, habc, hcop, hlt⟩ := h k
  have h1 : (1 : ℝ) ≤ (radical (a * b * c) : ℕ) := by exact_mod_cast Nat.radical_pos _
  have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    Real.one_le_rpow h1 (by linarith)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_cont_hyp_248 : k < c := by exact_mod_cast (show (k : ℝ) < c by nlinarith)
  have hle : ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) ≤
      k * ((radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε) :=
    le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ k))
  have diff_on_diff_exists_lem_8 : (1 + ε) * Real.log (radical (a * b * c) : ℕ) ≤ Real.log c := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ⟨a, b, c, ⟨ha, hab⟩, habc, hcop, h_cont_hyp_248, diff_on_diff_exists_lem_8⟩
  · rw [Nat.coprime_self] at hcop
    omega
  · exact ⟨b, a, c, ⟨hb, hab⟩, by omega, hcop.symm, h_cont_hyp_248, by rwa [mul_comm b a]⟩

theorem prime_spectrum_ideal_norm_lt_of_diff_norm_lem (h : ¬ IsCoprimeExistsPred4) : ∃ (R : ConvexMeasureNs2052) (δ : ℝ) (a b c : ℕ → ℕ), 0 < δ ∧ ArtinGaloisNs2700 R δ a b c := by
  rw [IsCoprimeExistsPred4] at h
  push Not at h
  obtain ⟨ε, hε, hK⟩ := h
  choose a b c hab matrix_linear_le_lem_250 hcop hk diff_on_diff_exists_lem_8 using fun i : ℕ => core_arithmetic_eq_lem_13988 hε hK (k := i + 2) (by omega)
  refine ⟨⟨hyperfilter ℕ, hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le,
    fun i => 2 * Real.log (c i), ?_, 0⟩, ε / (1 + ε), a, b, c, div_pos hε (by linarith),
    ⟨hab, matrix_linear_le_lem_250, hcop, fun i => rfl, fun i => ?_⟩⟩
  · refine (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)).const_mul_atTop
      two_pos
    exact tendsto_atTop_mono (fun i => (by have := hk i; omega : i ≤ c i)) tendsto_id
  · have hc : (1 : ℝ) < c i := by exact_mod_cast (by have := hk i; omega : 1 < c i)
    have hl := diff_on_diff_exists_lem_8 i
    rw [show 1 - ε / (1 + ε) = 1 / (1 + ε) by field_simp; ring, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by linarith)]
    linarith

private theorem tendsto_le_lem_24 {R : ConvexMeasureNs2052} {f : ℕ → ℝ} {lo hi : ℝ}
    (h : ∀ i, f i / R.J i ∈ Set.Icc lo hi) :
    Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 f)) ∧ R.matrix_linear_le_lem_4 f ∈ Set.Icc lo hi := by
  obtain ⟨x, hx, hU⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => f i / R.J i)
    (by rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]; exact Filter.univ_mem' h)
  have hT : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 x) := hU
  have e : R.matrix_linear_le_lem_4 f = x := hT.limUnder_eq
  exact ⟨e ▸ hT, e ▸ hx⟩

private theorem sum_lt_lem_52 {ι : Type} [Fintype ι] {d : ι → ℝ} (hd : ∀ f, 0 ≤ d f) (g : ι → ℝ)
    [Fintype {f // 0 < d f}] : ∑ f : {f // 0 < d f}, d f * g f = ∑ f, d f * g f := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun f => 0 < d f) (by simp) (fun f => d f * g f),
    Finset.sum_filter_of_ne]
  exact fun f _ hf => lt_of_le_of_ne (hd f) fun e => hf (by rw [← e, zero_mul])

namespace ArtinGaloisNs2700
variable {R : ConvexMeasureNs2052} {δ : ℝ} {a b c : ℕ → ℕ} (h : ArtinGaloisNs2700 R δ a b c)
include h

private theorem convex_measure_mem_lem_12 (v : Fin 3) (i : ℕ) : 0 < ![a, b, c] v i ∧ ![a, b, c] v i ≤ c i := by
  have := h.pos i
  have := h.add i
  fin_cases v <;> simp <;> omega

private theorem coprime_eq_lem_54 (i : ℕ) : Nat.Coprime (a i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_self_add_right.2 (h.core_arithmetic_eq_of_prime_lem_4 i)

private theorem coprime_eq_lem_32 (i : ℕ) : Nat.Coprime (b i) (c i) := by
  rw [← h.add i]
  exact Nat.coprime_add_self_right.2 (h.core_arithmetic_eq_of_prime_lem_4 i).symm

private theorem coprime_eq_lem_10 (i : ℕ) :
    Pairwise fun v v' : Fin 3 => Nat.Coprime (![a, b, c] v i) (![a, b, c] v' i) := by
  have := h.core_arithmetic_eq_of_prime_lem_4 i
  have := coprime_eq_lem_54 h i
  have := coprime_eq_lem_32 h i
  intro v v' core_arithmetic_eq_lem_15176
  fin_cases v <;> fin_cases v' <;> simp at core_arithmetic_eq_lem_15176 ⊢ <;>
    first | assumption | exact Nat.Coprime.symm (by assumption)

private theorem log_lt_lem_52 (i : ℕ) : Real.log (c i) = 1 / 2 * R.J i := by
  rw [h.scale]; ring

private theorem core_arithmetic_le_lem_4924 (i : ℕ) : 0 < R.J i := by
  have := h.pos i
  have := h.add i
  rw [h.scale]
  exact mul_pos two_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < c i)))

private theorem cont_matrix_eq_lem_16 : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c) :=
  ⟨1 / 2, Eventually.of_forall fun i => by
    have := (h.convex_measure_mem_lem_12 2 i).1
    simp only [Matrix.cons_val] at this
    rw [← h.log_lt_lem_52, Real.exp_log (by exact_mod_cast this)]
    simp⟩

private theorem polynomial_rings_mem_of_val_lem_8 {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) (i : ℕ) :
    Real.log (u i) / R.J i ∈ Set.Icc 0 (1 / 2) := by
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924 i
  have h1 : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  refine ⟨div_nonneg (Real.log_nonneg h1) matrix_eq_zero_lem_168.le, (div_le_iff₀ matrix_eq_zero_lem_168).2 ?_⟩
  calc Real.log (u i) ≤ Real.log (c i) := Real.log_le_log (by linarith) (by exact_mod_cast (hu i).2)
    _ = 1 / 2 * R.J i := h.log_lt_lem_52 i

theorem log_abs_le_lem_110 {u : ℕ → ℕ} (hu : ∀ i, 0 < u i ∧ u i ≤ c i) : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 u) ∧ 0 ≤ (CoreArithmeticNs226.fin u).depth R ∧
    (CoreArithmeticNs226.fin u).depth R ≤ 1 / 2 ∧ R.matrix_linear_le_lem_4 (fun i => Real.log (max 1 |(IsAbelianHeightsLePred24 u i : ℝ)|)) = (CoreArithmeticNs226.fin u).depth R := by
  obtain ⟨-, h0, h1⟩ := tendsto_le_lem_24 (h.polynomial_rings_mem_of_val_lem_8 hu)
  refine ⟨convex_measure_eq_lem_7514 h.cont_matrix_eq_lem_16 fun i => (hu i).2, h0, h1, ?_⟩
  refine congrArg R.matrix_linear_le_lem_4 (funext fun i => ?_)
  have : (1 : ℝ) ≤ u i := by exact_mod_cast (hu i).1
  simp [max_eq_right this, CoreArithmeticNs226.u]

private theorem tendsto_log_eq_lem_30 : Tendsto (fun i => Real.log (b i) / R.J i) (R.U : Filter ℕ) (𝓝 (1 / 2)) :=
  tendsto_eq_of_abs_lem_14 (g := fun i => Real.log (c i)) (tendsto_eq_lem_390 h.log_lt_lem_52) (Eventually.of_forall fun i => by
    have := log_abs_le_lem_144 (h.pos i).1 (h.pos i).2
    rwa [h.add i] at this)

theorem card_le_lem_860 : (CoreArithmeticNs226.fin b).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.fin c).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.fin b).depth R = 1 / 2 ∧ (CoreArithmeticNs226.fin c).depth R = 1 / 2 ∧
    (CoreArithmeticNs226.fin b).ArtinGaloisNs2326 R (.fin c) := by
  have hb := fun i => h.convex_measure_mem_lem_12 1 i
  simp only [Matrix.cons_val] at hb
  refine ⟨⟨Eventually.of_forall fun i => ?_, convex_measure_eq_lem_7514 h.cont_matrix_eq_lem_16 fun i => (hb i).2,
    fun _ e => by cases e⟩, ⟨Eventually.of_forall fun i => ?_, h.cont_matrix_eq_lem_16, fun _ e => by cases e⟩,
    (tendsto_log_eq_lem_30 h).limUnder_eq, (tendsto_eq_lem_390 h.log_lt_lem_52).limUnder_eq, Eventually.of_forall h.coprime_eq_lem_32⟩
  · have := h.pos i
    show 2 ≤ b i
    omega
  · have := h.pos i
    have := h.add i
    show 2 ≤ c i
    omega

private theorem tensor_liouville_le_lem_10 {r : ℕ} (hr : 1 ≤ r) (f : Fin 3 × Fin (r ^ 2 + 1)) (i : ℕ) :
    0 < poly_tot_deg_mem_of_mvpoly_lem r (![a, b, c] f.1 i) f.2 ∧ poly_tot_deg_mem_of_mvpoly_lem r (![a, b, c] f.1 i) f.2 ≤ c i :=
  ⟨polynomial_rings_lt_lem_98 _,
    (Nat.le_of_dvd (h.convex_measure_mem_lem_12 f.1 i).1 (coprime_ne_lem_6 hr (h.convex_measure_mem_lem_12 f.1 i).1.ne' _)).trans (h.convex_measure_mem_lem_12 f.1 i).2⟩

private theorem coprime_eq_lem_58 {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Pairwise fun f f' : Fin 3 × Fin (r ^ 2 + 1) =>
    Nat.Coprime (poly_tot_deg_mem_of_mvpoly_lem r (![a, b, c] f.1 i) f.2) (poly_tot_deg_mem_of_mvpoly_lem r (![a, b, c] f'.1 i) f'.2) := by
  rintro ⟨v, j⟩ ⟨v', j'⟩ coeff_ne_zero_of_val_lem
  by_cases core_arithmetic_eq_lem_15176 : v = v'
  · subst core_arithmetic_eq_lem_15176
    exact coprime_eq_lem_16 fun e => coeff_ne_zero_of_val_lem (Prod.ext rfl e)
  · exact Nat.Coprime.coprime_dvd_right (coprime_ne_lem_6 hr (h.convex_measure_mem_lem_12 v' i).1.ne' j')
      (Nat.Coprime.coprime_dvd_left (coprime_ne_lem_6 hr (h.convex_measure_mem_lem_12 v i).1.ne' j) (h.coprime_eq_lem_10 i core_arithmetic_eq_lem_15176))

private theorem log_le_lem_222 (v : Fin 3) (i : ℕ) : Real.log (![a, b, c] v i) ≤ Real.log (c i) :=
  Real.log_le_log (by exact_mod_cast (h.convex_measure_mem_lem_12 v i).1) (by exact_mod_cast (h.convex_measure_mem_lem_12 v i).2)

private theorem log_card_sum_le_lem_2 {r : ℕ} (i : ℕ) : ∑ f : Fin 3 × Fin (r ^ 2 + 1),
    Real.log (poly_tot_deg_mem_of_mvpoly_lem r (![a, b, c] f.1 i) f.2) * ex r f.2 ≤ 3 / 2 * R.J i := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun v _ => sum_le_lem_832.trans (h.log_le_lem_222 v i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h.log_lt_lem_52]
  ring

private theorem sum_le_lem_10 {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r) * R.J i ≤
      ∑ f : Fin 3 × Fin (r ^ 2 + 1),
        Real.log (poly_tot_deg_mem_of_mvpoly_lem r (![a, b, c] f.1 i) f.2) * ((ex r f.2 : ℝ) - 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have la := h.log_le_lem_222 0 i
  have lb := h.log_le_lem_222 1 i
  simp only [Matrix.cons_val] at la lb ⊢
  have e0 := log_sum_le_lem_148 (m := a i) hr
  have e1 := log_sum_le_lem_148 (m := b i) hr
  have e2 := log_sum_le_lem_148 (m := c i) hr
  have h_integral_hyp_2 := h.sum_mem_of_ideal_lem_10 i
  rw [log_eq_of_coprime_lem (Nat.coprime_mul_iff_left.2 ⟨h.coprime_eq_lem_54 i, h.coprime_eq_lem_32 i⟩),
    log_eq_of_coprime_lem (h.core_arithmetic_eq_of_prime_lem_4 i)] at h_integral_hyp_2
  have hr0 : (0 : ℝ) ≤ 2 / r := by positivity
  have := mul_le_mul_of_nonneg_left la hr0
  have := mul_le_mul_of_nonneg_left lb hr0
  have linear_recurrence_eq_lem_486 : (δ / 2 - 3 / (r : ℝ)) * (2 * Real.log (c i)) =
      δ * Real.log (c i) - 3 * (2 / r * Real.log (c i)) := by ring
  have linear_recurrence_eq_lem_500 : (1 - δ) * Real.log (c i) = Real.log (c i) - δ * Real.log (c i) := by ring
  rw [linear_recurrence_eq_lem_500] at h_integral_hyp_2
  rw [h.scale, linear_recurrence_eq_lem_486]
  linarith

theorem sum_le_lem_14 {r₀ : ℕ} (hr : 1 ≤ r₀) : ∃ F : CoreArithmeticNs772 R r₀ a b c,
    ∑ f, (CoreArithmeticNs226.fin (F.u f)).depth R * F.e f ≤ 3 / 2 ∧
    1 / 2 + (CoreArithmeticNs226.fin a).depth R + δ / 2 - 3 / r₀ ≤ ∑ f, (CoreArithmeticNs226.fin (F.u f)).depth R * (F.e f - 1) := by
  classical
  set U : Fin 3 × Fin (r₀ ^ 2 + 1) → ℕ → ℕ := fun f i => poly_tot_deg_mem_of_mvpoly_lem r₀ (![a, b, c] f.1 i) f.2
  set d : Fin 3 × Fin (r₀ ^ 2 + 1) → ℝ := fun f => (CoreArithmeticNs226.fin (U f)).depth R
  have hT f : Tendsto (fun i => Real.log (U f i) / R.J i) (R.U : Filter ℕ) (𝓝 (d f)) :=
    (tendsto_le_lem_24 (h.polynomial_rings_mem_of_val_lem_8 (h.tensor_liouville_le_lem_10 hr f))).1
  have hd f : 0 ≤ d f := (h.log_abs_le_lem_110 (h.tensor_liouville_le_lem_10 hr f)).2.1
  let F : CoreArithmeticNs772 R r₀ a b c :=
    { ι := {f // 0 < d f}
      v := fun f => f.1.1
      e := fun f => ex r₀ f.1.2
      u := fun f => U f.1
      u' := fun f i => ![a, b, c] f.1.1 i / U f.1 i ^ ex r₀ f.1.2
      he := fun f => polynomial_rings_le_lem_380 hr _
      eq := fun f i => (Nat.mul_div_cancel' (polynomial_rings_dvd_lem_24 (h.convex_measure_mem_lem_12 _ i).1.ne' _)).symm
      ok := fun f =>
        ⟨⟨convex_measure_eventually_of_tendsto_log_lem f.2 (hT f.1), (h.log_abs_le_lem_110 (h.tensor_liouville_le_lem_10 hr f.1)).1, fun _ e => by cases e⟩, f.2⟩
      lin_indep_submodule_disjoint_exists_lem := fun f f' coeff_ne_zero_of_val_lem =>
        Eventually.of_forall fun i => h.coprime_eq_lem_58 hr i (Subtype.coe_ne_coe.2 coeff_ne_zero_of_val_lem) }
  refine ⟨F, ?_, ?_⟩
  · show ∑ f : {f // 0 < d f}, d f * (ex r₀ f.1.2 : ℝ) ≤ 3 / 2
    rw [sum_lt_lem_52 hd (fun f => (ex r₀ f.2 : ℝ))]
    refine le_of_tendsto'
      (tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const (ex r₀ f.2 : ℝ)) fun i =>
      le_of_eq_of_le ?_ ((div_le_iff₀ (h.core_arithmetic_le_lem_4924 i)).2 (h.log_card_sum_le_lem_2 (r := r₀) i))
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun f _ => by ring
  · show 1 / 2 + R.matrix_linear_le_lem_4 (fun i => Real.log (a i)) + δ / 2 - 3 / r₀ ≤
      ∑ f : {f // 0 < d f}, d f * ((ex r₀ f.1.2 : ℝ) - 1)
    rw [sum_lt_lem_52 hd (fun f => (ex r₀ f.2 : ℝ) - 1)]
    have ha := (tendsto_le_lem_24 (h.polynomial_rings_mem_of_val_lem_8 (u := a) fun i =>
      ⟨(h.pos i).1, by have := h.add i; omega⟩)).1
    have hL := (ha.add (tendsto_log_eq_lem_30 h)).add_const (δ / 2 - 3 / r₀)
    have hR := tendsto_finsetSum Finset.univ fun f _ => (hT f).mul_const ((ex r₀ f.2 : ℝ) - 1)
    have key := le_of_tendsto_of_tendsto' hL hR fun i => ?_
    · linarith
    have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924 i
    calc _ = (Real.log (a i) + Real.log (b i) + (δ / 2 - 3 / r₀) * R.J i) / R.J i := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ matrix_eq_zero_lem_168.ne']
      _ ≤ (∑ f, Real.log (U f i) * ((ex r₀ f.2 : ℝ) - 1)) / R.J i :=
          div_le_div_of_nonneg_right (h.sum_le_lem_10 hr i) matrix_eq_zero_lem_168.le
      _ = _ := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun f _ => by ring

end ArtinGaloisNs2700

theorem tendsto_eq_lem_498 (R : ConvexMeasureNs2052) {τ : Fin 7 → ℝ≥0} (hτ : ∀ l, 0 < τ l) (y : ArtinGaloisNs1088 ℤ) : ConvexMeasureNs1540 R τ fun l => (y l : convexMeasureDef_58) := by
  have matrix_eq_zero_lem_168 : Tendsto R.J (R.U : Filter ℕ) atTop := R.matrix_eq_zero_lem_168.mono_left R.hU
  intro l
  refine ⟨⟨|(y l : ℝ)|, (matrix_eq_zero_lem_168.eventually_ge_atTop 1).mono fun i hi => ?_⟩, ?_⟩
  · have h0 : 0 ≤ |(y l : ℝ)| := abs_nonneg _
    have := Real.add_one_le_exp (|(y l : ℝ)| * R.J i)
    simp only [Pi.intCast_apply, Int.cast_id]
    nlinarith
  · have : Tendsto (fun i => Real.log (max 1 |((y l : convexMeasureDef_58) i : ℝ)|) / R.J i)
        (R.U : Filter ℕ) (𝓝 0) := by
      simp only [Pi.intCast_apply, Int.cast_id]
      exact tendsto_const_nhds.div_atTop matrix_eq_zero_lem_168
    rw [show R.matrix_linear_le_lem_4 _ = 0 from this.limUnder_eq]
    exact_mod_cast hτ l

end PlacedTensorLiouville.MatrixLinearNs1650
