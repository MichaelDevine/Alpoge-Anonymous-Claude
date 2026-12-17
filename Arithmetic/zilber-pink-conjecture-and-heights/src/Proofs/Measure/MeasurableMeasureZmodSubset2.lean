module
public import Proofs.Measure.MeasurableMeasureZmodLe27
public import Proofs.Measure.MeasureNnreal17
public import Proofs.Measure.MeasureZmodPrime153
public import Proofs.Measure.MeasureZmodPrimeLe82

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_subset_lem_87 {η l p : ℝ} (h_step_25833 : 0 < η) (hη : η ≤ 1 / 5) (hl : 2 ≤ l) (hp : 2 * l ≤ p) :
    aux_sym_1256.aux_sym_3054 η l ⊆ Set.Ioo 1 p := by
  intro μ hμ
  simp only [aux_sym_1256.aux_sym_3054, aux_sym_1256.lo, aux_sym_1256.aux_sym_231, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem aux_injective_lem_222 (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 7 ≤ p) :
    Function.Injective fun i : Fin 3 => (((aux_sym_1186 i : ℕ) : ℤ) : K) := by
  intro i j h
  simp only [Int.cast_natCast] at h
  rw [CharP.natCast_eq_natCast K p] at h
  have hi : aux_sym_1186 i < p := by fin_cases i <;> simp [aux_sym_1186] <;> omega
  have hj : aux_sym_1186 j < p := by fin_cases j <;> simp [aux_sym_1186] <;> omega
  have := Nat.ModEq.eq_of_lt_of_lt h hi hj
  fin_cases i <;> fin_cases j <;> simp_all [aux_sym_1186]

theorem AuxNs1686.measurable_zmod_le_lem_3 (w : AuxNs1686) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (h_step_41930 : aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (h_step_25833 : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (h_step_26212 : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (h_step_14736 : Measurable U) (aux_sym_8118 : ∀ μ, U μ ≤ 1)
    (h_step_46199 : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ h_step_14459 γ₂ : ℝ → ℝ≥0, Measurable h_step_14459 ∧ Measurable γ₂ ∧ (∀ μ, (h_step_14459 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), h_step_14459 μ - aux_sym_1256.aux_sym_153 η l = aux_sym_1256.aux_sym_18 η l μ) ∧
      ∀ e₁ e₂ : aux_sym_1797 → ZMod (P : ℕ), AuxNs2909 (aux_sym_352 e₁ e₂) →
        aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.aux_sym_2265 P U fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.zmodNnrealDef_18 P h_step_14459 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.zmodNnrealDef_18 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_step_3053 := aux_subset_lem_87 h_step_25833 hη hl h_step_26212
  have h_step_17229 : (0 : ℝ) < l := by linarith
  set U' : ℝ → ℝ≥0 := aux_sym_23 (P : ℕ) U with hU'
  have h_step_51020 : Measurable U' := by
    rw [hU']
    unfold aux_sym_23
    rw [h_step_41930]
    exact h_step_14736.indicator measurableSet_Ioo
  have h_step_23065 : ∀ μ, U' μ ≤ 1 := by
    intro μ
    rw [hU']
    unfold aux_sym_23
    by_cases h : μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 (P : ℕ)
    · rw [Set.indicator_of_mem h]; exact aux_sym_8118 μ
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have h_step_31537 : aux_sym_5666 (P : ℕ) U' := ⟨h_step_51020, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact h_step_23065 μ⟩⟩
  have h_step_39128 : ∀ μ ∈ aux_sym_1256.aux_sym_3054 η l, U' μ = 1 := by
    intro μ hμ
    rw [hU']
    unfold aux_sym_23
    rw [h_step_41930, Set.indicator_of_mem (h_step_3053 hμ)]
    exact h_step_46199 μ (aux_subset_lem_146 h_step_25833 hη h_step_17229 hμ)
  obtain ⟨h_step_14459, γ₂, h_step_1205, h_step_15217, h_step_33173, h2b, aux_sym_10106, h_step_25907⟩ :=
    measurable_zmod_le_of_prime_lem (w.digits P) hP h_step_25833 hη h_step_17229 (fun μ hμ => ⟨(h_step_3053 hμ).1.le, (h_step_3053 hμ).2⟩) h_step_31537 h_step_23065 h_step_39128
  refine ⟨h_step_14459, γ₂, h_step_1205, h_step_15217, h_step_33173, h2b, aux_sym_10106, fun e₁ e₂ he => ?_⟩
  have aux_sym_9320 : ∀ v : Fin 3, l.toNNReal • w.aux_sym_2265 P U (fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
      (w.core P).aux_decl_62 ((w.digits P).aux_sym_2265 (l.toNNReal • U')
        (fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) := by
    intro v
    have hu : AuxNs2909 (fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
      have h2 : (fun ω => e₁ ω + ((aux_sym_1186 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
          aux_sym_4249.aux_sym_1256.aux_decl_292 e₁ e₂ ((aux_sym_1186 v : ℕ) : ℤ) := by
        funext ω
        simp [aux_sym_4249.aux_sym_1256.aux_decl_292]
      rw [h2]
      exact AuxNs284.aux_lem_31063 he _
    unfold AuxNs1686.aux_sym_2265
    rw [(w.digits P).smul h_step_31537 hu, (w.core P).eq_of_nnreal_lem_250]
  simp_rw [aux_sym_9320]
  unfold Core.aux_decl_62
  rw [aux_eq_lem_5917, h_step_25907 e₁ e₂ he]
  · unfold AuxNs1686.zmodNnrealDef_18
    exact (w.core P).aux_eq_lem_1073 _ _
  · exact aux_injective_lem_222 _ (P : ℕ) hP

end aux_sym_9833
