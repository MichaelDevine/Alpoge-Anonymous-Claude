module

public import Proofs.Measure.MeasurableMeasureMvpolyNonempty

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3110
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sum_eq_lem_698 (p : ℕ) (a : aux_sym_9450.aux_sym_87 dep) : aux_sym_9450.aux_sym_10383 p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [aux_sym_9450.aux_sym_10383, Finsupp.weight_eq_sum]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul, Pi.one_apply, mul_one_div]

omit [DecidableEq ι] in
theorem aux_lem_8533 {p : ℕ} {N : ℝ} {a : aux_sym_9450.aux_sym_87 dep} :
    a ∈ aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ aux_sym_9450.aux_sym_10383 p 1 a < N := by
  rw [sum_eq_lem_698]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp

theorem aux_lem_32595 {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : aux_sym_8954 (0 : B → ℝ) c N = auxDef_11378 B N := by
  ext x
  simp [auxDef_11378, aux_sym_8954, hc]

variable (S : AuxNs2746 dep)

theorem aux_le_lem_73 (β : aux_sym_9450.aux_sym_384 dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)

theorem aux_le_lem_3439 : S.P.ε ≤ 1 := by
  have h := S.ok.aux_sym_4997
  have hb : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]

theorem card_le_lem_126 : Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos]

theorem measure_le_lem_14 : S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ 2 * S.X.aux_sym_7933 S.P := by
  have h := (abs_le.1 S.measure_card_le_lem_3).1
  have h₀ : 0 ≤ S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (card_le_lem_126 S) h₀
  nlinarith

theorem measure_le_lem_2 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AuxNs2746 dep,
    S.prodDef_64 * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤
        (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.prodDef_64 * ((1 + C * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)) := by
  obtain ⟨C, hC, aux_sym_10973⟩ := measure_le_lem_6 (aux_sym_9450.aux_sym_384 dep)
  set b : ℝ := ((Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℕ) : ℝ)
  have aux_sym_989 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC aux_sym_989, fun S => ⟨measure_prod_le_lem (aux_le_lem_73 S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.aux_sym_2120
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.aux_sym_4008 ▸ S.aux_le_lem_3918
  have h_step_20824 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_step_1445 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_step_20824.trans (card_le_lem_126 S))
    linarith
  refine (measure_card_le_lem_2 (aux_le_lem_73 S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [aux_lem_32595 (by positivity)]
  refine mul_le_mul_of_nonneg_left ((aux_sym_10973 _ _ hN aux_sym_989 h_step_1445).1.trans ?_) S.aux_lt_lem_1261.le
  rw [mul_assoc]
  gcongr

theorem measure_card_le_lem_6 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AuxNs2746 dep, ∃ V' : ℝ,
    S.prodDef_64 * V' ≤ (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, aux_sym_10973⟩ := measure_le_lem_6 (aux_sym_9450.aux_sym_384 dep)
  set b : ℝ := ((Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℕ) : ℝ)
  have aux_sym_989 : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.aux_sym_2120
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.aux_sym_4008]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [card_le_lem_126 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s)) ≤ volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) :=
    measure_le_lem_7 le_rfl (by linarith)
  refine ⟨volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s)), measure_prod_le_lem (aux_le_lem_73 S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (aux_sym_10973 _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) := by gcongr
  linarith

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3110
