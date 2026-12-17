module
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureZmod62
public import Proofs.Measure.MeasureZmodPrime177

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

variable {Γ : Type} [Fintype Γ]

theorem aux_lem_29076 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : AuxNs2909 fun o (_ : Unit) => E o :=
  aux_lem_17925 h (Equiv.funUnique Unit Γ).symm

theorem aux_lem_21705 {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := aux_lem_17925 h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl

theorem of_zmod_lem_143 {m : ℕ} [NeZero m] {τ : ℝ} {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V) :
    AuxNs1163 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨aux_lem_29076 h.1, fun _ => h.2⟩

theorem of_zmod_lem_251 {m : ℕ} [NeZero m] {τ : ℝ} {E E' : aux_sym_1797 → ZMod m} {V V' : aux_sym_1797 → ℤ} (h : AuxNs2068 τ E V)
    (h' : AuxNs2068 τ E' V') (hp : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs1163 τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨aux_lem_21705 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem AuxNs1686.log_sqrt_le_of_measurable_lem (w : AuxNs1686) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_step_23577 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : aux_sym_1797 → ZMod (P : ℕ)} (he : AuxNs2909 e) :
    aux_sym_2804 (w.aux_sym_2265 P γ e) ≤ Real.sqrt (Real.log P) := by
  have hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B := ⟨1, hγ⟩
  have h_step_3006 : aux_sym_5666 (P : ℕ) (aux_sym_23 P γ) := by
    have := Cone.AuxNs1555.aux_lem_31717 (p := (P : ℕ)) (of_measurable_nnreal_lem_8 h_step_23577 hb) 0
    simpa [aux_sym_8013] using this
  have h_step_26491 : ∀ μ, (aux_sym_23 P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold aux_sym_23
    by_cases hμ : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold AuxNs1686.aux_sym_2265
  rw [((w.core P).aux_eq_lem_14581 ((w.digits P).aux_sym_2265 (aux_sym_23 P γ) e) ((w.digits P).aux_sym_2265 (aux_sym_23 P γ) e)).2]
  have hip := (w.digits P).aux_sym_4277 h_step_3006 h_step_3006 he
  have hsq : aux_sym_2804 ((w.digits P).aux_sym_2265 (aux_sym_23 P γ) e) ^ 2 = aux_sym_6129 ((w.digits P).aux_sym_2265 (aux_sym_23 P γ) e) ((w.digits P).aux_sym_2265 (aux_sym_23 P γ) e) := by
    unfold aux_sym_6129
    rw [dist_self]
    ring
  obtain ⟨hfin, -, h_step_42243⟩ := (w.digits P).log_eq_zero_lem_7
  have hle : ∫ μ, ((aux_sym_23 P γ μ : ℝ) * (aux_sym_23 P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← h_step_42243]
    have : ∫ μ, ((aux_sym_23 P γ μ : ℝ) * (aux_sym_23 P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := h_step_26491 μ
          have h0 : (0 : ℝ) ≤ aux_sym_23 P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (aux_sym_6881 _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end aux_sym_9833
