module

public import Proofs.ConvexMeasure.HeightsCoreArithmeticLe
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs564
import Proofs.ConvexMeasure.ConvexMeasureNs662ArtinGalois26

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

private theorem convex_measure_le_lem_2056 (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ convexMeasureDef_468 n r ≤ 1 ∧ c * convexMeasureDef_468 n r ≤ ε := by
  have h : Tendsto (fun r => c * convexMeasureDef_468 n r) atTop (𝓝 0) := by simpa using (tendsto_eq_lem_334 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_eq_lem_334 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem convex_measure_le_lem_2122 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem convex_measure_le_lem_1762 {m v T : ℝ} (hm : 0 ≤ m) (core_arithmetic_eq_lem_15176 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add core_arithmetic_eq_lem_15176]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm core_arithmetic_eq_lem_15176.le]
  gcongr

namespace ConvexMeasureNs908
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)
set_option linter.unusedVariables false in
theorem coprime_eventually_lem_2 (hn : 0 < R.n) (d : SchemesCurvesNs262 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.MatrixLinearNs596 d x - ε * norm_integral_eq_of_measurable_lem x ≤ τ.wittSubspaceDef_534 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, norm_integral_eq_of_measurable_lem (ConvexMeasureNs662.artinGaloisDef_26 W d k)
  set s := √W.toConvexMeasureNs1562.matrix_linear_ne_zero_lem_38
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN val_fld_4070 ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := convex_measure_le_lem_2056 R.n (T * s) (half_pos hε)
  obtain ⟨v, core_arithmetic_eq_lem_15176, hv₁, hv₂⟩ := convex_measure_le_lem_2122 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, prop_fld_466, wittSubspaceDef_534⟩ := ConvexMeasureNs662.polynomial_rings_exists_of_coprime_lem_6 W d hN val_fld_4070 hr core_arithmetic_eq_lem_15176
  have h_le_hyp_4518 : τ.𝔞 ≤ v * (M + s) := by
    rw [prop_fld_466]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (wittSubspaceDef_534 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [ConvexMeasureNs1562.ConvexMeasureNs.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact convex_measure_le_lem_1762 τ.m.cast_nonneg core_arithmetic_eq_lem_15176 count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem convex_measure_le_lem_336 (hn : 0 < R.n) (d : SchemesCurvesNs262 R) (x : W.X) : W.MatrixLinearNs596 d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.coprime_eventually_lem_2 hn d
  have hx : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, wittSubspaceDef_534⟩ := hC 1 (ConvexMeasureNs2052.abs_eq_lem_138 1) (fun _ => one_pos) (δ / (2 * norm_integral_eq_of_measurable_lem x + 1)) (by positivity)
  have small : δ / (2 * norm_integral_eq_of_measurable_lem x + 1) * (2 * norm_integral_eq_of_measurable_lem x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.prop_fld_814 τ x, wittSubspaceDef_534 x, mul_le_mul_of_nonneg_right bound hx]

theorem sum_le_lem_382 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.ConvexMeasureNs40 (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α)) (hu : R.CoreArithmeticNs1252 Z t) (x : W.X) :
    ∑ α, t α * tensorLiouvilleDef_126 x (W.toConvexMeasureNs1562.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have val_fld_160 : ∀ k : {α // 0 < t α}, R.ConvexMeasureNs52 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert ConvexMeasureNs2052.ConvexMeasureNs52.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : SchemesCurvesNs262 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, core_arithmetic_eq_lem_17920 := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, convex_measure_le_lem_750 := fun k => k.2, val_fld_160 := val_fld_160
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      artin_galois_lt_lem_786 := fun α => α.2.trans_le (ht α).2
      deriv_norm_eventually_lem := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.convex_measure_le_lem_336 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toConvexMeasureNs1562.convex_measure_exists_lem_250 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 (val_fld_160 k)) (e k)]
  rfl

theorem sum_eq_lem_1504 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, mass_2 R.n W.κ (fun j => w (α, j)) * R.matrix_linear_le_lem_4 (z α) := by
  refine le_antisymm (W.toConvexMeasureNs1562.sum_le_lem_208 h.core_arithmetic_prop_lem_3572 h.convex_measure_eq_lem_3992 w) (le_trans (le_of_eq ?_)
    (W.sum_le_lem_382 hn h.core_arithmetic_prop_lem_3572 (fun α => ⟨(h.2.1 α).tendsto_eventually_lem_36.1, le_rfl⟩) h.subsetEqualIndicator _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toConvexMeasureNs1562.convex_measure_eq_lem_5674 (ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h), mul_comm]

theorem convex_measure_eq_lem_6154 (hn : 0 < R.n) {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) : W.toConvexMeasureNs1562.ConvexMeasureStruct78 𝔭 Set.univ := by
  intro σ _ Z z IsConvexMeasureExistsPred82 _
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 IsConvexMeasureExistsPred82
  refine W.toConvexMeasureNs1562.convex_measure_prop_lem_1166 h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toConvexMeasureNs1562.convex_measure_eq_lem_2714 lin_indep_exists_lem, ← W.toConvexMeasureNs1562.convex_measure_eq_lem_4970 lin_indep_exists_lem, W.sum_eq_lem_1504 hn IsConvexMeasureExistsPred82, W.sum_eq_lem_1504 hn IsConvexMeasureExistsPred82, W.sum_eq_lem_1504 hn IsConvexMeasureExistsPred82,
    ← Finset.sum_add_distrib]
  simp only [mass_2, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end ConvexMeasureNs908

end PlacedTensorLiouville.Heights
