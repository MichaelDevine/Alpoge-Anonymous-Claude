module

public import Proofs.Polynomial.PolyMatrixFinset15
public import Proofs.Polynomial.PolyMatrixZmodEq5
public import Proofs.Polynomial.PolyMatrixEnnrealNeZero
public import Proofs.Prime.PrimeCoprimeLogEq5

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_ne_zero_lem_217 (v : Fin k) : F.aux_sym_8326 v ≠ 0 := by
  unfold aux_sym_8326 polyFinsetProdDef_3
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem log_sum_eq_lem_15 (v : Fin k) :
    F.aux_sym_2064 v = ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
      Real.log ℓ * (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) := by
  have hu : (F.aux_sym_8326 v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.aux_ne_zero_lem_217 v)
  have h := AuxNs2728.log_sum_eq_lem_43 hu
  have e1 : ∀ ℓ : Nat.Primes, padicValInt ℓ (((F.aux_sym_8326 v).natAbs : ℕ) : ℤ) = padicValInt ℓ (F.aux_sym_8326 v) :=
    fun ℓ => by rw [padicValInt.of_nat]; rfl
  simp only [e1] at h
  rw [aux_sym_2064, h, Nat.cast_natAbs, Int.cast_abs]

theorem aux_eq_zero_lem_1139 {v : Fin k} {ℓ : Nat.Primes}
    (h : ℓ ∉ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs) : padicValInt ℓ (F.aux_sym_8326 v) = 0 := by
  have hu : (F.aux_sym_8326 v).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (F.aux_ne_zero_lem_217 v)
  rw [AuxNs2728.aux_iff_lem_533 hu] at h
  exact padicValNat.eq_zero_of_not_dvd h

theorem aux_le_lem_3121 (b : ℕ) (B : ℕ → AuxNs4727 A.M) (v : Fin k) : 0 ≤ F.delta b B v := by
  unfold delta matrixDef_188
  exact sub_nonneg.mpr (aux_sym_3844.aux_le_lem_1915 inf_le_left)

theorem aux_lem_7880 : A.AuxNs457 F.S :=
  aux_sym_279.aux_lem_31152 fun v => by
    unfold aux_sym_10033.aux_sym_640
    exact aux_sym_279.aux_lem_25029 fun i => (F.E.fin v).2 _

theorem zmod_sum_le_lem_4 (d : AuxNs273 A) (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579)
    {B : ℕ → AuxNs4727 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).AuxNs586) :
    1 / 2 * sumDef_67 F.aux_sym_7579 b B * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) ≤
      A.aux_sym_9836 ℓ F.AuxNs51 F.S + ∑ v, F.auxDef_12490 ℓ v * F.delta b B v +
        ∑ v, F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b := by
  have h1 := F.zmod_ennreal_le_lem_2 ℓ hb h_step_25814 hB hfin
  have h2 := F.ennreal_sum_le_lem_4 ℓ hb h_step_25814 hB hfin
  have aux_sym_8036 : A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 F.S ≠ ⊤ := aux_sym_279.aux_ne_lem_227 (ℓ := ℓ) (d.summable F.AuxNs51 F.S F.aux_lem_7880)
  have he : ∀ v, 0 ≤ F.auxDef_12490 ℓ v := fun v => by unfold auxDef_12490; positivity
  have aux_sym_989 : 0 ≤ ∑ v, F.auxDef_12490 ℓ v * F.delta b B v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (he v) (F.aux_le_lem_3121 b B v)
  have hc0 : 0 ≤ ∑ v, F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b :=
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (he v) (Finset.sum_nonneg fun i _ => aux_sym_9833.aux_lem_29087 ℓ (hfin i) _ _)
  have h3 := h1.trans (add_le_add h2 le_rfl)
  rw [← ENNReal.ofReal_toReal aux_sym_8036, ← ENNReal.ofReal_add ENNReal.toReal_nonneg aux_sym_989,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg aux_sym_989) hc0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg ENNReal.toReal_nonneg aux_sym_989) hc0)] at h3
  rw [aux_sym_279.eq_of_matrix_lem_838 (ℓ := ℓ)]
  exact h3

theorem zmod_sum_le_lem_7 (d : AuxNs273 A) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579) {B : ℕ → AuxNs4727 A.M}
    (hB : Antitone B) (hfin : ∀ i, (B i).AuxNs586) :
    1 / 2 * sumDef_67 F.aux_sym_7579 b B * ∑ v, F.aux_sym_2064 v - 2 * (2 * F.aux_sym_7579 : ℕ) * ∑ v, F.aux_sym_2064 v * F.delta b B v -
        2 * (2 * F.aux_sym_7579 : ℕ) * ∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
          F.logDef_60 v ℓ * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b ≤
      A.aux_sym_358 F.AuxNs51 F.S := by
  classical
  set T : Finset Nat.Primes := Finset.univ.biUnion fun v => AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs
  have hsub : ∀ v, AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs ⊆ T := fun v =>
    Finset.subset_biUnion_of_mem (fun v => AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs) (Finset.mem_univ v)
  have aux_sym_5417 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log (ℓ : ℝ) := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  let G : Fin k → Nat.Primes → ℝ := fun v ℓ => Real.log ℓ * (1 / 2 * sumDef_67 F.aux_sym_7579 b B -
      2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * F.delta b B v -
      2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b)
  have aux_sym_2202 : ∀ ℓ : Nat.Primes, Real.log ℓ * (1 / 2 * sumDef_67 F.aux_sym_7579 b B * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) -
      ∑ v, F.auxDef_12490 ℓ v * F.delta b B v -
      ∑ v, F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b) =
      ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) * G v ℓ := by
    intro ℓ
    have e : ∀ v ∈ (Finset.univ : Finset (Fin k)), (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) * G v ℓ =
        Real.log ℓ * (1 / 2 * sumDef_67 F.aux_sym_7579 b B) * (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) -
        Real.log ℓ * (F.auxDef_12490 ℓ v * F.delta b B v) -
        Real.log ℓ * (F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro v _
      simp only [G, auxDef_12490]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hcomm : ∑ ℓ ∈ T, ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) * G v ℓ =
      ∑ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) * G v ℓ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => (Finset.sum_subset (hsub v) fun ℓ _ hℓ => ?_).symm
    rw [F.aux_eq_zero_lem_1139 hℓ]
    simp
  have aux_sym_10268 : ∀ v, ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) * G v ℓ =
      1 / 2 * sumDef_67 F.aux_sym_7579 b B * F.aux_sym_2064 v - 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * (F.aux_sym_2064 v * F.delta b B v) -
        2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
          F.logDef_60 v ℓ * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b := by
    intro v
    have e : ∀ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) * G v ℓ =
        (1 / 2 * sumDef_67 F.aux_sym_7579 b B - 2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * F.delta b B v) *
          (Real.log ℓ * (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) -
        2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) *
          (F.logDef_60 v ℓ * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b) := by
      intro ℓ _
      simp only [G, logDef_60]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← F.log_sum_eq_lem_15 v]
    ring
  have hsum := aux_sym_279.log_of_matrix_lem (d.summable F.AuxNs51 F.S F.aux_lem_7880)
  calc _ = ∑ v, (1 / 2 * sumDef_67 F.aux_sym_7579 b B * F.aux_sym_2064 v -
          2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * (F.aux_sym_2064 v * F.delta b B v) -
          2 * ((2 * F.aux_sym_7579 : ℕ) : ℝ) * ∑ ℓ ∈ AuxNs2728.aux_sym_5528 (F.aux_sym_8326 v).natAbs,
            F.logDef_60 v ℓ * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ = ∑ ℓ ∈ T, Real.log ℓ * (1 / 2 * sumDef_67 F.aux_sym_7579 b B * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) -
          ∑ v, F.auxDef_12490 ℓ v * F.delta b B v -
          ∑ v, F.auxDef_12490 ℓ v * ∑ i ∈ finsetDef_414 F.aux_sym_7579 b, aux_sym_9833.aux_sym_61 ℓ (B i) (F.node v : ZMod ℓ) b) := by
        rw [Finset.sum_congr rfl fun ℓ _ => aux_sym_2202 ℓ, hcomm]
        exact Finset.sum_congr rfl fun v _ => (aux_sym_10268 v).symm
    _ ≤ ∑ ℓ ∈ T, Real.log ℓ * A.aux_sym_9836 ℓ F.AuxNs51 F.S :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
          (by linarith [F.zmod_sum_le_lem_4 d ℓ hb h_step_25814 hB hfin]) (aux_sym_5417 ℓ)
    _ ≤ A.aux_sym_358 F.AuxNs51 F.S := hsum.sum_le_tsum T fun ℓ _ => mul_nonneg (aux_sym_5417 ℓ) ENNReal.toReal_nonneg

end AuxNs5834

end aux_sym_10207.aux_sym_4778
