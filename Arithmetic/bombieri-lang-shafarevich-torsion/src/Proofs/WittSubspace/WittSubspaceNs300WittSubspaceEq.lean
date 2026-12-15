module
public import Proofs.WittSubspace.WittSubspaceWeightsNs4WittSubspaceNs338

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.WittSubspaceNs300
open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

variable {L : Type} [Field L] [NumberField L]

private theorem witt_subspace_eq_lem_1188 (w : CoreArithmeticInjNs2 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    nat_deg_exists_lem w (y * y') = nat_deg_exists_lem w y + nat_deg_exists_lem w y' := by
  unfold nat_deg_exists_lem
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hy')]
  ring

private theorem witt_subspace_eq_lem_1392 (w : CoreArithmeticInjNs2 L) {y y' : L} (hy : y ≠ 0) (hy' : y' ≠ 0) :
    nat_deg_exists_lem w (y / y') = nat_deg_exists_lem w y - nat_deg_exists_lem w y' := by
  have h := witt_subspace_eq_lem_1188 w (div_ne_zero hy hy') hy'
  rw [div_mul_cancel₀ y hy'] at h
  omega

private theorem witt_subspace_eq_lem_3564 (w : CoreArithmeticInjNs2 L) (y : L) (n : ℕ) : nat_deg_exists_lem w (y ^ n) = n * nat_deg_exists_lem w y := by
  unfold nat_deg_exists_lem
  rw [map_pow, WithZero.log_pow]
  ring

private theorem val_iff_lem_118 (w : CoreArithmeticInjNs2 L) (y : L) : nat_deg_exists_lem w (-y) = nat_deg_exists_lem w y := by
  unfold nat_deg_exists_lem
  rw [Valuation.map_neg]

private theorem val_iff_lem_292 (w : CoreArithmeticInjNs2 L) {y : L} (hy : y ≠ 0) :
    (w.valuation L y ≤ 1 ↔ 0 ≤ nat_deg_exists_lem w y) ∧ (w.valuation L y = 1 ↔ nat_deg_exists_lem w y = 0) := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold nat_deg_exists_lem
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← he, ← WithZero.exp_zero, WithZero.exp_le_exp]
    constructor <;> intro h <;> omega
  · constructor
    · intro h1
      simp [h1]
    · intro h0
      rw [← he, show WithZero.log (w.valuation L y) = 0 by omega, WithZero.exp_zero]

private theorem witt_subspace_ne_zero_lem_256 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) : 0 < nat_deg_exists_lem w (q : L) := by
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) < 1 := (w.valuation_lt_one_iff_mem _).2 hw.2
    simpa using h
  have h := val_iff_lem_292 w polynomial_rings_eq_lem_1442
  have h1 := h.1.1 hlt.le
  have h2 : nat_deg_exists_lem w (q : L) ≠ 0 := fun h0 => hlt.ne (h.2.2 h0)
  omega

private theorem witt_subspace_eq_zero_lem_222 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {m : ℕ} (hm : ¬ q ∣ m) :
    nat_deg_exists_lem w (m : L) = 0 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero q)
  have hmem : (m : 𝓞 L) ∉ w.asIdeal := by
    intro hmem
    obtain ⟨a, b, hab⟩ :=
      (Nat.isCoprime_iff_coprime.2 (hw.1.coprime_iff_not_dvd.2 hm)).map (Int.castRingHom (𝓞 L))
    simp only [eq_intCast, Int.cast_natCast] at hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hw.2) (Ideal.mul_mem_left _ b hmem)
  have h1 : w.valuation L (m : L) = 1 := by
    have hle : w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    have hnlt : ¬ w.valuation L (algebraMap (𝓞 L) L (m : 𝓞 L)) < 1 :=
      fun h => hmem ((w.valuation_lt_one_iff_mem _).1 h)
    simp only [map_natCast] at hle hnlt
    exact le_antisymm hle (not_lt.1 hnlt)
  exact (val_iff_lem_292 w (Nat.cast_ne_zero.2 hm0)).2.1 h1

private theorem padic_val_eq_lem_18 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {n : ℕ} (hn : n ≠ 0) :
    nat_deg_exists_lem w (n : L) = padicValNat q n * nat_deg_exists_lem w (q : L) := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n q
  have h_dvd_hyp_104 : ¬ q ∣ n / q ^ n.factorization q :=
    hw.1.coprime_iff_not_dvd.1 (Nat.coprime_ordCompl hw.1 hn)
  have hm0 : ((n / q ^ n.factorization q : ℕ) : L) ≠ 0 := by
    refine Nat.cast_ne_zero.2 fun h => ?_
    rw [h] at h_dvd_hyp_104
    exact h_dvd_hyp_104 (dvd_zero q)
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  conv_lhs => rw [← hsplit]
  rw [Nat.cast_mul, Nat.cast_pow, witt_subspace_eq_lem_1188 w (pow_ne_zero _ polynomial_rings_eq_lem_1442) hm0, witt_subspace_eq_lem_3564,
    witt_subspace_eq_zero_lem_222 hw h_dvd_hyp_104, Nat.factorization_def n hw.1, add_zero]

private theorem padic_val_eq_lem_4 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {m : ℤ} (hm : m ≠ 0) :
    nat_deg_exists_lem w (m : L) = padicValInt q m * nat_deg_exists_lem w (q : L) := by
  have key : nat_deg_exists_lem w (m : L) = nat_deg_exists_lem w (m.natAbs : L) := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast, val_iff_lem_118]
  rw [key, padic_val_eq_lem_18 hw (Int.natAbs_ne_zero.2 hm)]
  rfl

private theorem padic_val_eq_lem_6 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hw : Over w q) {a : ℚ} (ha : a ≠ 0) :
    nat_deg_exists_lem w (a : L) = padicValRat q a * nat_deg_exists_lem w (q : L) := by
  have hnum : a.num ≠ 0 := Rat.num_ne_zero.2 ha
  rw [Rat.cast_def, witt_subspace_eq_lem_1392 w (Int.cast_ne_zero.2 hnum) (Nat.cast_ne_zero.2 a.den_nz),
    padic_val_eq_lem_4 hw hnum, padic_val_eq_lem_18 hw a.den_nz, padicValRat]
  ring

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.WittSubspaceNs300

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core WittSubspaceNs300

theorem witt_subspace_lt_lem_166 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4.PadicValValStruct2 := by
  intro L _ _ w q hw
  have hq : (0 : ℝ) < nat_deg_exists_lem w (q : L) := Int.cast_pos.2 (witt_subspace_ne_zero_lem_256 hw)
  refine ⟨fun a ha => ?_, fun y y' hy hy' => ?_, fun y hy => ?_⟩
  · unfold matrix_linear_eventually_lem_124
    rw [padic_val_eq_lem_6 hw ha, Int.cast_mul, mul_div_assoc, div_self hq.ne', mul_one]
  · unfold matrix_linear_eventually_lem_124
    rw [witt_subspace_eq_lem_1188 w hy hy', Int.cast_add, add_div]
  · obtain ⟨h1, h2⟩ := val_iff_lem_292 w hy
    unfold matrix_linear_eventually_lem_124
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · rw [le_div_iff₀ hq, zero_mul]
      constructor <;> intro h <;> exact_mod_cast h
    · rw [div_eq_zero_iff, or_iff_left hq.ne']
      constructor <;> intro h <;> exact_mod_cast h

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
