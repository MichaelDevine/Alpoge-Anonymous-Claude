module

public import Proofs.Measure.MeasurableMeasureMvpolyNonempty2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3110
open aux_sym_3844 AuxStruct26

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem sum_eq_lem_698 (p : ℕ) (a : aux_sym_9450.aux_sym_87 dep) :
    aux_sym_9450.aux_sym_10383 p 1 a = ∑ β, (a β : ℝ) / (p : ℝ) ^ β.1.2 := by
  rw [aux_sym_9450.aux_sym_10383, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [div_eq_mul_inv]

omit [DecidableEq ι] in
theorem aux_lem_8533 {p : ℕ} {N : ℝ} {a : aux_sym_9450.aux_sym_87 dep} :
    a ∈ aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (p : ℝ) ^ β.1.2) 0 0 N ↔
      aux_sym_9450.aux_sym_10383 p 1 a < N := by
  simp only [aux_sym_8060, aux_sym_8954, Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl,
    and_true, sum_eq_lem_698]
  exact and_iff_right fun β => by positivity

theorem aux_lem_32595 {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) :
    aux_sym_8954 (0 : B → ℝ) c N = auxDef_11378 B N := by
  ext x
  simp [aux_sym_8954, auxDef_11378, hc]

variable (S : AuxNs2746 dep)

theorem aux_le_lem_73 (β : aux_sym_9450.aux_sym_384 dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.mpr S.hp.out.one_le)

theorem aux_le_lem_3439 : S.P.ε ≤ 1 := by
  nlinarith [S.ok.aux_sym_4997, S.ok.ε_pos,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (aux_sym_9450.aux_sym_384 dep))]

theorem card_le_lem_126 : Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε ≤ 1 / 100 := by
  linarith [S.ok.aux_sym_4997, S.ok.ε_pos]

theorem measure_le_lem_14 : S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ 2 * S.X.aux_sym_7933 S.P := by
  have h0 : 0 ≤ S.P.r * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) :=
    mul_nonneg S.ok.r_pos.le measureReal_nonneg
  nlinarith [(abs_le.mp S.measure_card_le_lem_3).1, mul_le_mul_of_nonneg_right (card_le_lem_126 S) h0]

theorem measure_le_lem_2 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AuxNs2746 dep,
    S.prodDef_64 * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤
        (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.prodDef_64 * ((1 + C * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N)) := by
  obtain ⟨C, hC, hl⟩ := measure_le_lem_6 (aux_sym_9450.aux_sym_384 dep)
  refine ⟨C * Fintype.card (aux_sym_9450.aux_sym_384 dep), by positivity, fun S =>
    ⟨measure_prod_le_lem (aux_le_lem_73 S) (fun _ => le_rfl) 0 S.P.N, ?_⟩⟩
  have h1 := measure_card_le_lem_2 (τ := 0) (aux_le_lem_73 S) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 S.P.N
  rw [aux_lem_32595 (c := 0 + (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ)) (by positivity)] at h1
  have hx : (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) / S.P.N ≤
      Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε := by
    rw [div_le_iff₀ S.aux_sym_2120, mul_assoc, ← S.ok.aux_sym_4008]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [S.aux_le_lem_3918])
  obtain ⟨hlip, -⟩ := hl S.P.N _ S.aux_sym_2120 (Nat.cast_nonneg _)
    ((div_le_one S.aux_sym_2120).mp (hx.trans ((card_le_lem_126 S).trans (by norm_num))))
  refine h1.trans (mul_le_mul_of_nonneg_left (hlip.trans
    (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)) S.aux_lt_lem_1261.le)
  nlinarith [mul_le_mul_of_nonneg_left hx hC]

theorem measure_card_le_lem_6 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : AuxNs2746 dep, ∃ V' : ℝ,
    S.prodDef_64 * V' ≤ (aux_sym_8060 (fun β : aux_sym_9450.aux_sym_384 dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ∧
        (1 - C * S.P.ε) * volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, hl⟩ := measure_le_lem_6 (aux_sym_9450.aux_sym_384 dep)
  refine ⟨8 * Fintype.card (aux_sym_9450.aux_sym_384 dep) * C, by positivity, fun S => ?_⟩
  have hs' : 4 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.Δ =
      4 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) * S.P.N := by rw [S.ok.aux_sym_4008]; ring
  generalize 4 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.Δ = s at hs' ⊢
  have hN := S.aux_sym_2120
  have hu : 0 ≤ (Fintype.card (aux_sym_9450.aux_sym_384 dep) : ℝ) * S.P.ε :=
    mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  have hb := card_le_lem_126 S
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by nlinarith [mul_le_mul_of_nonneg_right hb hN.le]
  obtain ⟨hlip, -⟩ := hl (S.P.N - s) s (by linarith) hs0 (by linarith)
  rw [sub_add_cancel] at hlip
  refine ⟨volume.real (auxDef_11378 _ (S.P.N - s)), measure_prod_le_lem (aux_le_lem_73 S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, measure_le_lem_7 le_rfl (by linarith), ?_⟩
  have hx : s / (S.P.N - s) ≤ 8 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hu hN.le)]
  have hW : volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s)) ≤
      volume.real (auxDef_11378 (aux_sym_9450.aux_sym_384 dep) S.P.N) :=
    measure_le_lem_7 le_rfl (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hx hC
  have h2 : 0 ≤ C * (8 * (Fintype.card (aux_sym_9450.aux_sym_384 dep) * S.P.ε)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (measureReal_nonneg (μ := volume)
      (s := auxDef_11378 (aux_sym_9450.aux_sym_384 dep) (S.P.N - s))), mul_le_mul_of_nonneg_left hW h2]

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs3110
