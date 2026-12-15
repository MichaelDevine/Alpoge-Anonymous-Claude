module
public import Proofs.ConvexMeasure.HeightsCoreArithmeticLePart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs564Part2
import Proofs.ConvexMeasure.ConvexMeasureNs662ArtinGalois26Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

private theorem convex_measure_le_lem_2056 (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ convexMeasureDef_468 n r ≤ 1 ∧ c * convexMeasureDef_468 n r ≤ ε := by
  have hc : Tendsto (fun r => c * convexMeasureDef_468 n r) atTop (𝓝 0) := by
    simpa using (tendsto_eq_lem_334 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_eq_lem_334 n).eventually (ge_mem_nhds one_pos)).and
    (hc.eventually (ge_mem_nhds hε)))).exists

private theorem convex_measure_le_lem_2122 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have c₁ : Continuous fun v : ℝ => v * M := continuous_id.mul continuous_const
  have c₂ : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := c₁.tendsto' 0 0 (zero_mul M)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    c₂.tendsto' 0 0 (by rw [Real.zero_rpow (by norm_num), mul_zero])
  obtain ⟨v, core_arithmetic_eq_lem_15176, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((h₁.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)).and
      ((h₂.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)))).exists
  exact ⟨v, core_arithmetic_eq_lem_15176, h₁, h₂⟩

private theorem convex_measure_le_lem_1762 {m v T : ℝ} (hm : 0 ≤ m) (core_arithmetic_eq_lem_15176 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hm core_arithmetic_eq_lem_15176.le, mul_assoc, ← Real.rpow_add core_arithmetic_eq_lem_15176]
    norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hm core_arithmetic_eq_lem_15176.le) h (by norm_num))
    (Real.rpow_nonneg core_arithmetic_eq_lem_15176.le _)

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)
set_option linter.unusedVariables false in
theorem coprime_eventually_lem_2 (hn : 0 < R.n) (d : SchemesCurvesNs262 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.MatrixLinearNs596 d x - ε * norm_integral_eq_of_measurable_lem x ≤ τ.wittSubspaceDef_534 x := by
  set S := ∑ k, norm_integral_eq_of_measurable_lem (ConvexMeasureNs662.artinGaloisDef_26 W d k)
  set T := ∑ k, d.t k
  set q := √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => (d.convex_measure_le_lem_750 k).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨T * (S + q), fun N hN val_fld_4070 ε hε => ?_⟩
  obtain ⟨r, hr, hr1, hrε⟩ := convex_measure_le_lem_2056 R.n (T * q) (half_pos hε)
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_mem_hyp_2832, h_det_lt_hyp_2⟩ := convex_measure_le_lem_2122 S (5 * (S + q) * T ^ (3 / 4 : ℝ)) (half_pos hε)
  obtain ⟨τ, hcop, hm, prop_fld_466, h_eq_hyp_1620⟩ := ConvexMeasureNs662.polynomial_rings_exists_of_coprime_lem_6 W d hN val_fld_4070 hr core_arithmetic_eq_lem_15176
  have he : 0 ≤ convexMeasureDef_468 R.n r := by unfold convexMeasureDef_468; positivity
  have h_cont_hyp_126 : 0 ≤ (τ.m : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) core_arithmetic_eq_lem_15176.le
  have h_ideal_hyp_96 : S + convexMeasureDef_468 R.n r * q ≤ S + q := by nlinarith
  refine ⟨τ, fun k => Eventually.of_forall (hcop k), ?_, ?_, fun x => ?_⟩
  · calc τ.bound = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (S + convexMeasureDef_468 R.n r * q) := by
          rw [ConvexMeasureNs1562.ConvexMeasureNs.bound, prop_fld_466]; ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (S + q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (convex_measure_le_lem_1762 (Nat.cast_nonneg _) core_arithmetic_eq_lem_15176 hm) (by norm_num))
            h_ideal_hyp_96 (add_nonneg hS (mul_nonneg he hq)) ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg core_arithmetic_eq_lem_15176.le _))
      _ = 5 * (S + q) * T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by ring
      _ ≤ ε := by linarith
  · calc (τ.m : ℝ) * τ.𝔞 = ((τ.m : ℝ) * v) * (S + convexMeasureDef_468 R.n r * q) := by rw [prop_fld_466]; ring
      _ ≤ T * (S + q) := mul_le_mul hm h_ideal_hyp_96 (add_nonneg hS (mul_nonneg he hq)) hT
  · have small : v * S + T * (convexMeasureDef_468 R.n r * q) ≤ ε := by
      have : T * (convexMeasureDef_468 R.n r * q) = T * q * convexMeasureDef_468 R.n r := by ring
      linarith
    have := mul_le_mul_of_nonneg_right small (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem x)
    linarith [h_eq_hyp_1620 x]

theorem convex_measure_le_lem_336 (hn : 0 < R.n) (d : SchemesCurvesNs262 R) (x : W.X) : W.MatrixLinearNs596 d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.coprime_eventually_lem_2 hn d
  have one : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 fun _ => 1) := by
    have e : IsAbelianHeightsLePred24 (fun _ => 1) = fun _ => (1 : ℤ) := funext fun _ => Nat.cast_one
    rw [e]
    exact ConvexMeasureNs2052.abs_eq_lem_138 1
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have sum_ne_zero_of_abs_lem : ∀ ε > 0, W.MatrixLinearNs596 d x ≤ W.D x + 2 * ε * norm_integral_eq_of_measurable_lem x := fun ε hε => by
    obtain ⟨τ, -, hb, -, hg⟩ := hC _ one (fun _ => one_pos) ε hε
    have := mul_le_mul_of_nonneg_right hb hx
    linarith [W.prop_fld_814 τ x, hg x]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 * norm_integral_eq_of_measurable_lem x + 1 := by linarith
  have h := sum_ne_zero_of_abs_lem (δ / (2 * norm_integral_eq_of_measurable_lem x + 1)) (div_pos hδ hpos)
  have : 2 * (δ / (2 * norm_integral_eq_of_measurable_lem x + 1)) * norm_integral_eq_of_measurable_lem x ≤ δ := by
    rw [show 2 * (δ / (2 * norm_integral_eq_of_measurable_lem x + 1)) * norm_integral_eq_of_measurable_lem x = δ * (2 * norm_integral_eq_of_measurable_lem x) / (2 * norm_integral_eq_of_measurable_lem x + 1) by ring,
      div_le_iff₀ hpos]
    nlinarith
  linarith

theorem sum_le_lem_382 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.ConvexMeasureNs40 (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α)) (hu : R.CoreArithmeticNs1252 Z t) (x : W.X) :
    ∑ α, t α * tensorLiouvilleDef_126 x (W.toConvexMeasureNs1562.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let d : SchemesCurvesNs262 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, core_arithmetic_eq_lem_17920 := id, Z := fun α => Z α.1, z := fun α => z α.1,
      t := fun α => t α.1, convex_measure_le_lem_750 := fun α => α.2,
      card := fun k => (Finset.card_le_one.2 fun a ha b hb => by simp_all).trans (by norm_num)
      val_fld_160 := fun k => by
        have IsConvexMeasureExistsPred82 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
        have hz : (fun α : {a : {α // 0 < t α} // id a = k} => z α.1.1) = fun _ => z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => z a.1) α.2
        show R.ConvexMeasureNs52 (fun α : {a // id a = k} => Z α.1.1) fun α => z α.1.1
        rw [IsConvexMeasureExistsPred82, hz]
        exact (h k.1).comp ⟨fun _ => (), fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩
      artin_galois_lt_lem_786 := fun α => α.2.trans_le (ht α.1).2
      deriv_norm_eventually_lem := fun Q hQ h_step_hyp_45786 =>
        hu.comp (fun α i => (h α).1 () i) (Function.Embedding.subtype _) Q hQ (fun k => (h_step_hyp_45786 k).1)
          fun k => Or.inr (h_step_hyp_45786 k).2 }
  have block : ∀ k : {α // 0 < t α},
      W.K (fun α : {a // id a = k} => Z α.1.1) (fun p => top R.n 1 p.2) = W.toConvexMeasureNs1562.ζ 1 (Z k.1) := by
    intro k
    have IsConvexMeasureExistsPred82 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
      funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
    let e : {a : {α // 0 < t α} // id a = k} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨k, rfl⟩, left_inv := fun a => Subtype.ext a.2.symm,
        right_inv := fun _ => rfl }
    rw [IsConvexMeasureExistsPred82]
    exact W.toConvexMeasureNs1562.convex_measure_exists_lem_250 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 (h k.1)) e fun p => top R.n 1 p.2
  have lam : W.MatrixLinearNs596 d x = ∑ α, t α * tensorLiouvilleDef_126 x (W.toConvexMeasureNs1562.ζ 1 (Z α)) := by
    rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ coeff_ne_zero_of_val_lem =>
      lt_of_le_of_ne (ht α).1 fun h0 => coeff_ne_zero_of_val_lem (by rw [← h0, zero_mul]),
      Finset.sum_subtype (p := fun α => 0 < t α) _ (fun α => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← block k]
  exact lam ▸ W.convex_measure_le_lem_336 hn d x

theorem sum_eq_lem_1504 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, mass_2 R.n W.κ (fun j => w (α, j)) * R.matrix_linear_le_lem_4 (z α) := by
  refine le_antisymm (W.toConvexMeasureNs1562.sum_le_lem_208 h.core_arithmetic_prop_lem_3572 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h).2 w) ?_
  have low := W.sum_le_lem_382 hn h.core_arithmetic_prop_lem_3572 (fun α => ⟨(h.2.1 α).tendsto_eventually_lem_36.1, le_rfl⟩) h.subsetEqualIndicator (W.K Z w)
  calc ∑ α, mass_2 R.n W.κ (fun j => w (α, j)) * R.matrix_linear_le_lem_4 (z α)
      = ∑ α, R.matrix_linear_le_lem_4 (z α) * tensorLiouvilleDef_126 (W.K Z w) (W.toConvexMeasureNs1562.ζ 1 (Z α)) := Finset.sum_congr rfl fun α _ => by
        rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_5674 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h), mul_comm]
    _ ≤ _ := low

theorem convex_measure_eq_lem_6154 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) : W.toConvexMeasureNs1562.ConvexMeasureStruct78 𝔭 Set.univ := by
  intro σ _ Z z hc _
  have hF := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 hc
  refine W.toConvexMeasureNs1562.convex_measure_prop_lem_1166 h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s
  rw [← W.toConvexMeasureNs1562.convex_measure_eq_lem_2714 hF, ← W.toConvexMeasureNs1562.convex_measure_eq_lem_4970 hF, W.sum_eq_lem_1504 hn hc, W.sum_eq_lem_1504 hn hc,
    W.sum_eq_lem_1504 hn hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mass_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib]
end ConvexMeasureNs908

end PlacedTensorLiouville.Heights
