module
public import Proofs.Measure.MeasureZmodFilter11
public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Measure.MeasureIntegralZmodLe
public import Proofs.Measure.MeasurableMeasureIntegrable102
public import Proofs.Measure.MeasureMatrixZmod23

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1915

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

section AuxNs5479

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

theorem aux_lem_17232 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aux_sym_8814 (0 : R) Z = Z := by
  have h1 : matrixDef_314 r (0 : R) = 1 := by
    ext i l
    simp only [matrixDef_314, Matrix.one_apply]
    by_cases h : i = l
    · subst h
      simp
    · rw [if_neg h]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hl | hl
      · simp [zero_pow (Nat.sub_ne_zero_of_lt hl)]
      · simp [Nat.choose_eq_zero_of_lt hl]
  simp [aux_sym_8814, h1]

theorem finset_of_zmod_lem_4 (S : aux_sym_10109 D) {n : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (b : Φ → aux_decl_584 r)
    (hb : ∀ φ i, AuxNs5949 n (b φ i)) {E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    (aux_sym_4518 Finset.univ fun φ => Cone.aux_decl_413 S n (b φ) fun o l => E o (φ, l)) =
      Cone.aux_decl_413 S n (fun q => b q.1 q.2) E := by
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun q o => E o q) hE
  have hu : ∀ q : Φ × Fin (r + 1), zmodPrimeNnrealDef_6 S n (b q.1 q.2) (fun o => E o q) ∈ ℒ :=
    fun q => hmem q _ (aux_sym_9833.Cone.aux_sym_6999 S (hb q.1 q.2))
  rw [Cone.aux_decl_413, h_step_50765.finset_eq_lem_2 hu]
  rfl

end AuxNs5479

theorem dist_log_le_of_zmod_lem_8 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m n : ℕ} (P : Nat.Primes)
    (a b : Φ → aux_decl_584 m) (ha : ∀ φ, auxDef_3059 n (a φ)) (hb : ∀ φ, auxDef_3059 n (b φ)) (c : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hab : ∀ φ i j μ, |(c : ℝ) * (a φ i j μ : ℝ) - (b φ i j μ : ℝ)| ≤ δ)
    {E : aux_sym_1797 → Φ × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    dist (c • aux_sym_86.aux_sym_8110 (w := w) P n a E (some 0)) (aux_sym_86.aux_sym_8110 (w := w) P n b E (some 0)) ≤
      δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) := by
  have hX : 0 ≤ (Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)))
  rw [show δ * Real.sqrt ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ))) =
      Real.sqrt (δ ^ 2 * ((Fintype.card (Φ × Fin (m + 1)) : ℝ) * (n * Real.log (P : ℕ)))) by
    rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]]
  by_cases h7 : 7 ≤ (P : ℕ)
  swap
  · simp only [aux_sym_86.aux_sym_8110, dif_neg h7, aux_sym_10020.eq_zero_of_nnreal_lem, dist_self]
    exact Real.sqrt_nonneg _
  simp only [aux_sym_86.aux_sym_8110, dif_pos h7, zmodDef_159, zmodDef_34, Int.cast_zero, aux_lem_17232]
  rw [finset_of_zmod_lem_4 _ a (fun φ => ha φ) hE, finset_of_zmod_lem_4 _ b (fun φ => hb φ) hE,
    ← Cone.eq_of_nnreal_lem_142 _ (fun q => ha q.1 q.2) c hE]
  have hA : ∀ q : Φ × Fin (m + 1), AuxNs5949 n ((c • fun q : Φ × Fin (m + 1) => a q.1 q.2) q) :=
    fun q => AuxNs3554.of_nnreal_lem_271 (ha q.1 q.2) c
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [Cone.dist_sum_eq_lem_10 _ hA (fun q => hb q.1 q.2) hE]
  refine (Finset.sum_le_sum (g := fun _ => (n : ℝ) * (δ ^ 2 * Real.log (P : ℕ))) fun q _ => ?_).trans
    (le_of_eq ?_)
  · have h1 := Cone.AuxStruct209.le_of_nnreal_lem_207 (p := (P : ℕ)) (hA q) (hb q.1 q.2) (δ := δ) fun j μ _ => by
      simpa [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using hab q.1 q.2 j μ
    rw [AuxNs5703.log_eq_lem_102] at h1
    exact h1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end aux_sym_10207.AuxNs200.AuxNs1915
