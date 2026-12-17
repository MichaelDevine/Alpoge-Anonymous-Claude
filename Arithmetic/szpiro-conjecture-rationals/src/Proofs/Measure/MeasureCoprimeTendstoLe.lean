module

public import Proofs.Measure.MeasurableMeasureTendstoLe2
public import Proofs.Measure.MeasureCoprimeTendstoDefs
import Proofs.Measure.MeasurePrimeCoprime

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

private theorem aux_le_lem_5118 (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ auxDef_7463 n r ≤ 1 ∧ c * auxDef_7463 n r ≤ ε := by
  have h : Tendsto (fun r => c * auxDef_7463 n r) atTop (𝓝 0) := by simpa using (tendsto_nhds_lem_172 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_nhds_lem_172 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem aux_le_lem_5259 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem aux_le_lem_4344 {m v T : ℝ} (hm : 0 ≤ m) (aux_sym_6589 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add aux_sym_6589]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm aux_sym_6589.le]
  gcongr

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)
set_option linter.unusedVariables false in
theorem coprime_eventually_le_lem (hn : 0 < R.n) (d : aux_sym_2482 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.AuxNs408 (aux_sym_2745 N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toAuxStruct239.AuxNs3, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.aux_sym_2064 d x - ε * aux_sym_2804 x ≤ τ.aux_sym_5421 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, aux_sym_2804 (AuxNs2171.aux_sym_165 W d k)
  set s := √W.toAuxStruct239.aux_sym_619
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN aux_sym_6804 ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := aux_le_lem_5118 R.n (T * s) (half_pos hε)
  obtain ⟨v, aux_sym_6589, hv₁, hv₂⟩ := aux_le_lem_5259 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, aux_sym_2510, aux_sym_5421⟩ := AuxNs2171.aux_lem_25526 W d hN aux_sym_6804 hr aux_sym_6589
  have h_step_16425 : τ.𝔞 ≤ v * (M + s) := by
    rw [aux_sym_2510]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (aux_sym_5421 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [AuxStruct239.AuxNs3.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact aux_le_lem_4344 τ.m.cast_nonneg aux_sym_6589 count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem aux_le_lem_779 (hn : 0 < R.n) (d : aux_sym_2482 R) (x : W.X) : W.aux_sym_2064 d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.coprime_eventually_le_lem hn d
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, aux_sym_5421⟩ := hC 1 (AuxNs6363.aux_lem_2524 1) (fun _ => one_pos) (δ / (2 * aux_sym_2804 x + 1)) (by positivity)
  have small : δ / (2 * aux_sym_2804 x + 1) * (2 * aux_sym_2804 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.fld_1070 τ x, aux_sym_5421 x, mul_le_mul_of_nonneg_right bound hx]

theorem sum_le_lem_107 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.AuxNs131 (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.aux_decl_53 (z α)) (hu : R.aux_sym_3254 Z t) (x : W.X) :
    ∑ α, t α * aux_sym_6129 x (W.toAuxStruct239.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have aux_sym_662 : ∀ k : {α // 0 < t α}, R.AuxNs212 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert AuxNs6363.AuxNs212.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : aux_sym_2482 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, aux_sym_7739 := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, aux_sym_2130 := fun k => k.2, aux_sym_662 := aux_sym_662
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      aux_sym_9487 := fun α => α.2.trans_le (ht α).2
      aux_sym_4795 := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.aux_le_lem_779 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toAuxStruct239.aux_eq_lem_7845 (AuxStruct239.AuxStruct302.aux_lem_28384 (aux_sym_662 k)) (e k)]
  rfl

theorem sum_eq_of_nnreal_lem_15 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, aux_sym_127 R.n W.κ (fun j => w (α, j)) * R.aux_decl_53 (z α) := by
  refine le_antisymm (W.toAuxStruct239.sum_le_lem_60 h.aux_sym_10048 h.aux_lem_17768 w) (le_trans (le_of_eq ?_)
    (W.sum_le_lem_107 hn h.aux_sym_10048 (fun α => ⟨(h.2.1 α).aux_le_lem_8118.1, le_rfl⟩) h.aux_decl_215 _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toAuxStruct239.aux_eq_lem_12457 (AuxStruct239.AuxStruct302.aux_lem_28384 h), mul_comm]

theorem aux_lem_26940 (hn : 0 < R.n) {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) : W.toAuxStruct239.auxDef_6635 𝔭 Set.univ := by
  intro σ _ Z z aux_sym_5944 _
  have aux_sym_425 := AuxStruct239.AuxStruct302.aux_lem_28384 aux_sym_5944
  refine W.toAuxStruct239.of_nnreal_lem_327 h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toAuxStruct239.eq_of_nnreal_lem_186 aux_sym_425, ← W.toAuxStruct239.aux_eq_lem_10984 aux_sym_425, W.sum_eq_of_nnreal_lem_15 hn aux_sym_5944, W.sum_eq_of_nnreal_lem_15 hn aux_sym_5944, W.sum_eq_of_nnreal_lem_15 hn aux_sym_5944,
    ← Finset.sum_add_distrib]
  simp only [aux_sym_127, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end AuxNs2914

end aux_sym_4249.AuxNs1028
