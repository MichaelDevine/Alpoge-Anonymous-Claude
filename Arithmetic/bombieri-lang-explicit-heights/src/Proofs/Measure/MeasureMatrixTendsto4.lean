module

public import Proofs.Measure.MeasureTendstoNhds3
public import Proofs.Measure.MeasureFilterDistNe
public import Proofs.Measure.MeasureMatrixTendstoLe
public import Proofs.Measure.MeasureMatrixEventuallyLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

namespace AuxNs4239
variable {σ : AuxNs4239} {m m' : ℕ → ℕ}
def AuxNs322 (σ : AuxNs4239) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem eventually_filter_le_lem_112 (σ : AuxNs4239) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.aux_sym_6638.eventually_ge_atTop 1

theorem AuxNs322.mono (h : σ.AuxNs322 m) (le : ∀ J, m' J ≤ m J) : σ.AuxNs322 m' :=
  h.imp fun _ hc => hc.mono fun J aux_sym_5952 => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans aux_sym_5952

theorem AuxNs322.add (h : σ.AuxNs322 m) (h' : σ.AuxNs322 m') : σ.AuxNs322 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem AuxNs322.aux_lem_188 (h : σ.AuxNs322 m) (k : ℕ) : σ.AuxNs322 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J aux_sym_5952 => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left aux_sym_5952 (by positivity)

theorem aux_lem_29520 (σ : AuxNs4239) : σ.AuxNs322 fun _ => 1 := ⟨1, σ.eventually_filter_le_lem_112.mono fun J aux_sym_5952 => by simpa using aux_sym_5952⟩

theorem AuxNs322.tendsto_nhds_lem_10 (h : σ.AuxNs322 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * aux_sym_9945 (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (AuxNs2098.tendsto_nhds_lem_117 h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.eventually_filter_le_lem_112] with J aux_sym_5952 hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem AuxNs322.tendsto_nhds_lem_117 (h : σ.AuxNs322 m) : Tendsto (fun J => aux_sym_9945 (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendsto_nhds_lem_10 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (aux_le_lem_949 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, aux_sym_9945]
  · exact le_mul_of_one_le_left (aux_le_lem_949 _) (Nat.one_le_cast.2 e)

end AuxNs4239

namespace AuxNs2098
open aux_sym_279
variable {A : aux_sym_279} {σ : AuxNs4239} {l : AuxNs2098 A σ} {S : ℕ → A.M.Sub Unit}

theorem aux_iff_lem_2019 {hS : ∀ J, A.AuxNs457 (S J)} {ϑ : ℝ} :
    aux_sym_76 ϑ (aux_sym_60 S hS) ≤ l ↔ AuxNs1162 σ S (fun J => expDef_84 (σ.u J) ϑ • 1) l.S l.t :=
  aux_iff_lem_997.trans (aux_iff_lem_1303 (S' := S) (t' := fun J => expDef_84 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)

variable {d : AuxNs273 A} (R : (aux_sym_376 d σ).Real)
theorem matrix_tendsto_lem_4 (h : l.AuxNs6333) (hS : ∀ J, A.AuxNs457 (S J)) (φ : ℝ) :
    Tendsto (fun J => d.matrixLogDef_4 (aux_decl_764 (l.S J) (S J)) (Matrix.fromCols (l.t J) (expDef_84 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toAuxStruct262.aux_sym_10069 (R.U l ⊔ R.C.aux_sym_9569 (-φ) (R.U (aux_sym_60 S hS))))) := by
  have lim := ((h.mono (aux_le_lem_6672 l (aux_sym_76 φ (aux_sym_60 S hS)))).U R).2.2
  rw [aux_eq_lem_4849, show R.U (aux_sym_76 φ (aux_sym_60 S hS)) = _ from R.aux_sym_6494 φ _] at lim
  refine lim.congr fun J => ?_
  rw [aux_decl_306, aux_lem_8229]
  congr 1
  refine eq_of_matrix_lem_34 d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (aux_lem_33532 (l.word J) (hS J))
    (fun x => and_congr Iff.rfl aux_iff_lem_1709) ?_
  rintro k (i | i) <;> rfl

end AuxNs2098
end aux_sym_4249
