module
public import Proofs.Measure.MeasureZmodNnreal35
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasurableMeasureZmod62
public import Proofs.Measure.MeasureNnreal17

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.AuxNs346.of_nnreal_lem_177 {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.AuxNs346 ω S n a q B e) :
    w.AuxNs346 ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem AuxNs1686.AuxNs346.mono' {w : AuxNs1686} {ω : AuxNs26} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.AuxNs346 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.AuxNs346 ω S n a q B' e' := fun X hX => (h X hX).mono hB he

theorem eq_of_nnreal_lem_340 (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => aux_sym_8013 g i μ - θ) = aux_sym_8013 fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [aux_sym_8013, h]

theorem eq_of_nnreal_lem_523 (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • aux_sym_8013 g = aux_sym_8013 (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [aux_sym_8013, h]

theorem aux_eq_lem_296 {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * auxDef_12793 η x).toNNReal = (auxDef_12793 η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp

private theorem of_measurable_log_lem_3 {ω : AuxNs26} {S : ℝ} (hS : 1 ≤ S) (aux_sym_5417 : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (g P)) := by
  refine ⟨fun P hP => ⟨fun _ => of_measurable_nnreal_lem_8 (hgm P hP) ⟨S.toNNReal, fun μ => ?_⟩, fun _ m μ => ?_⟩,
    ?_, fun P hP => ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((aux_sym_8013 (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [aux_sym_8013, h, if_true]
      exact hgb P hP μ
    · simp only [aux_sym_8013, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using aux_sym_5417 P hP

theorem AuxNs1686.of_measurable_log_lem_4 {w : AuxNs1686} {ω : AuxNs26} {S G η l : ℝ} (hreg : AuxNs6363 ω S G) (hη : 0 < η)
    (h_step_45508 : η ≤ 1 / 5) (h_step_55228 : 1 / η ≤ S) (aux_sym_5417 : ∀ P ∈ ω.S, Real.log P ≤ S) {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hq : AuxNs2627 ω S 1 (fun _ : Unit => q))
    (hq₁ : AuxNs2627 ω S 1 (fun _ : Unit => q₁)) (h_step_55426 : (q : ℝ) * S ^ 20 ≤ q₁) {f : Nat.Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * auxDef_12793 η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (aux_sym_7719 : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.AuxNs346 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) (fun _ => q₁) B e) :
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => (auxDef_12793 η (μ / l)).toNNReal)
      (fun _ => q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have h_step_33878 : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst : AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) :=
    of_measurable_log_lem_3 (by linarith) aux_sym_5417 (fun P _ => hfm P) (fun P _ μ => (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.aux_sym_23 hreg hst hσ hq₁ hq (fun _ => h_step_55426) h_step_33878 hB he
  have aux_sym_9871 : (fun (P : Nat.Primes) (α : Unit) (i : ℕ) (μ : ℝ) => aux_sym_8013 (f P) i μ - θ) =
      fun P (_ : Unit) => aux_sym_8013 fun μ => f P μ - θ := by
    funext P α
    exact eq_of_nnreal_lem_340 (f P) θ
  rw [aux_sym_9871] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (aux_le_lem_8856 hη _))]
    have := aux_le_lem_5314 hη (μ / l)
    nlinarith
  have hst' : AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 fun μ => f P μ - θ) :=
    of_measurable_log_lem_3 (by linarith) aux_sym_5417 (fun P _ => (hfm P).sub measurable_const)
      (fun P hP μ => (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have h_step_32919 : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have h_step_13127 : (c : ℝ) ≤ S := by rw [h_step_32919]; exact h_step_55228
  have aux_sym_4595 : (c • fun (P : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => f P μ - θ) =
      fun P (_ : Unit) => aux_sym_8013 (c • fun μ => f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact eq_of_nnreal_lem_523 c _
  have h_step_373 : AuxNs2219 ω S 1 (c • fun (P : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => f P μ - θ) := by
    rw [aux_sym_4595]
    refine of_measurable_log_lem_3 (by linarith) aux_sym_5417 (fun P _ => ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [h_step_32919]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' h_step_13127 h_step_373 hq hB' aux_sym_7719 (by rw [h_step_32919]; exact hce)
  rw [h_step_32919] at h2
  refine AuxNs1686.AuxNs346.of_nnreal_lem_177 (fun P hP => ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [eq_of_nnreal_lem_523]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact aux_eq_lem_296 hη _

end aux_sym_9833
