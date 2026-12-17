module

public import Proofs.Measure.MeasureTendstoNhds10
public import Proofs.Measure.MeasureFilterDistNe2
public import Proofs.Measure.MeasureMatrixTendstoLe6
public import Proofs.Measure.MeasureMatrixEventuallyLe3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace AuxNs4239
variable {σ : AuxNs4239} {m m' : ℕ → ℕ}
def AuxNs322 (σ : AuxNs4239) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem eventually_filter_le_lem_112 (σ : AuxNs4239) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := by
  exact σ.aux_sym_6638.eventually_ge_atTop 1
theorem AuxNs322.mono (h : σ.AuxNs322 m) (le : ∀ J, m' J ≤ m J) : σ.AuxNs322 m' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun J aux_sym_5952 => le_trans (by gcongr; exact le J) aux_sym_5952⟩
theorem AuxNs322.add (h : σ.AuxNs322 m) (h' : σ.AuxNs322 m') : σ.AuxNs322 fun J => m J + m' J := by
  exact AuxNs1252.AuxNs3690.add h h'
theorem AuxNs322.aux_lem_188 (h : σ.AuxNs322 m) (k : ℕ) : σ.AuxNs322 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J aux_sym_5952 => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left aux_sym_5952 (by positivity)
theorem aux_lem_29520 (σ : AuxNs4239) : σ.AuxNs322 fun _ => 1 := by
  exact AuxNs1252.aux_lem_12576 σ 1
theorem AuxNs322.tendsto_nhds_lem_10 (h : σ.AuxNs322 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * aux_sym_9945 (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have hC := (AuxNs2098.tendsto_nhds_lem_117 h).const_mul |C|
  rw [mul_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hf, AuxNs1252.eventually_lem_13 σ] with J aux_sym_5952 pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_div_assoc']
  gcongr
  exact aux_sym_5952.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_949 _)))
theorem AuxNs322.tendsto_nhds_lem_117 (h : σ.AuxNs322 m) : Tendsto (fun J => aux_sym_9945 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [AuxNs1252.AuxNs3690.aux_le_lem_5963 h (half_pos hε), AuxNs1252.eventually_lem_13 σ] with J aux_sym_5952 pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (aux_le_lem_949 _) pos.le), div_lt_iff₀ pos]
  linarith [mul_pos hε pos]
end AuxNs4239

namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239} {l : AuxNs2098 A σ} {S : ℕ → A.M.Sub Unit}

theorem aux_iff_lem_2019 {hS : ∀ J, A.AuxNs457 (S J)} {ϑ : ℝ} :
    aux_sym_76 ϑ (aux_sym_60 S hS) ≤ l ↔ AuxNs1162 σ S (fun J => expDef_84 (σ.u J) ϑ • 1) l.S l.t := by
  exact aux_iff_lem_997.trans (aux_iff_lem_1303 (S' := S) (t' := fun J => expDef_84 (σ.u J) ϑ • 1)
    fun _ => Fintype.equivFin Unit)
variable {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)
theorem matrix_tendsto_lem_4 (h : l.AuxNs6333) (hS : ∀ J, A.AuxNs457 (S J)) (φ : ℝ) :
    Tendsto (fun J => d.matrixLogDef_4 (aux_decl_764 (l.S J) (S J))
      (Matrix.fromCols (l.t J) (expDef_84 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.U l ⊔ R.C.aux_sym_9569 (-φ) (R.U (aux_sym_60 S hS))))) := by
  have lim := ((h.mono (aux_le_lem_6672 l (aux_sym_76 φ (aux_sym_60 S hS)))).U R).2.2
  have e : R.U (aux_sym_76 φ (aux_sym_60 S hS)) = R.C.aux_sym_9569 (-φ) (R.U (aux_sym_60 S hS)) := R.aux_sym_6494 φ _
  rw [aux_eq_lem_4849 R, e] at lim
  refine lim.congr fun J => congrArg (· / σ.u J) ((aux_lem_8229 d J).trans ?_)
  refine eq_of_matrix_lem_34 d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit))
    (aux_lem_33532 (l.word J) (hS J)) (fun x => ?_) ?_
  · change _ ∧ _ ↔ _ ∧ _
    exact and_congr Iff.rfl aux_iff_lem_1709
  · rintro k (a | u) <;> rfl
end AuxNs2098
end aux_sym_4249
