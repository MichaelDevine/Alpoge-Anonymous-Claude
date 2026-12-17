module
public import Proofs.Valuation.ValuationPolyPrimeLe

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open aux_sym_6463.V AuxNs4718 Polynomial AuxNs2295
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (AuxNs2295 p k) A] [CharP K p]

namespace AuxNs5611
variable (M : AuxNs5611 p k K A) (E : α → A) (P : aux_sym_360 k K)

omit [CharP K p] in
def AuxNs4408 (u : A) : Prop :=
  M.red u ≠ 0 ∧ ∀ φ : M.Lift, M.AuxNs19 E P φ → P.1 (φ.aux_decl_293 u / M.red u ^ p) ≤ WithZero.exp (p : ℤ)

variable {M E P} {u v : A}

private theorem aux_eq_zero_lem_1194 (φ : M.Lift) : φ.aux_decl_293 1 = 0 := by
  have h := φ.aux_eq_lem_5049 1 1
  rw [mul_one, map_one, one_pow, one_mul] at h
  linear_combination -h

private theorem aux_eq_lem_3575 (φ : M.Lift) (hu : M.red u ≠ 0) (aux_sym_6589 : M.red v ≠ 0) :
    φ.aux_decl_293 (u * v) / M.red (u * v) ^ p = φ.aux_decl_293 u / M.red u ^ p + φ.aux_decl_293 v / M.red v ^ p := by
  rw [φ.aux_eq_lem_5049, map_mul, mul_pow]
  field_simp
  ring

theorem aux_lem_14477 : M.AuxNs4408 E P 1 := by
  refine ⟨by simp, fun φ _ => ?_⟩
  simp [aux_eq_zero_lem_1194]

theorem AuxNs4408.mul (hu : M.AuxNs4408 E P u) (aux_sym_6589 : M.AuxNs4408 E P v) : M.AuxNs4408 E P (u * v) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hu.1 aux_sym_6589.1, fun φ hφ => ?_⟩
  rw [aux_eq_lem_3575 φ hu.1 aux_sym_6589.1]
  exact (Valuation.map_add _ _ _).trans (max_le (hu.2 φ hφ) (aux_sym_6589.2 φ hφ))

theorem AuxNs4408.pow (hu : M.AuxNs4408 E P u) (n : ℕ) : M.AuxNs4408 E P (u ^ n) := by
  induction n with
  | zero => simpa using aux_lem_14477
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem prod_mem_of_finset_lem_24 {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, M.AuxNs4408 E P (f i)) :
    M.AuxNs4408 E P (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => ha.mul hb) aux_lem_14477 h

theorem AuxNs4408.aux_lem_43 (aux_sym_6589 : M.AuxNs4408 E P v) (h : M.AuxNs4408 E P (u * v)) : M.AuxNs4408 E P u := by
  have hu : M.red u ≠ 0 := fun h0 => h.1 (by rw [map_mul, h0, zero_mul])
  refine ⟨hu, fun φ hφ => ?_⟩
  have he := aux_eq_lem_3575 φ hu aux_sym_6589.1
  rw [← sub_eq_iff_eq_add.2 he]
  exact (Valuation.map_sub _ _ _).trans (max_le (h.2 φ hφ) (aux_sym_6589.2 φ hφ))

omit [CharP K p] in
theorem aux_lem_14738 (hu : u ∈ M.valuationSubalgebraDef E P) (h0 : M.red u ≠ 0) (h1 : P.aux_sym_61 (M.red u) ≤ 1) :
    M.AuxNs4408 E P u := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have hle := ((aux_iff_lem_1147.1 hu) φ hφ).2
  rw [map_div₀, map_pow, aux_sym_360.aux_eq_lem_12141 P h0, div_le_iff₀ (pow_pos (zero_lt_iff.2 WithZero.exp_ne_zero) _),
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  refine hle.trans ?_
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith

theorem aux_lem_17231 {D N Z : A} {e : ℕ} (h : u * D = N * Z ^ e) (hD : D ∈ M.valuationSubalgebraDef E P)
    (hD1 : P.1 (M.red D) = 1) (hN : N ∈ M.valuationSubalgebraDef E P) (hN1 : P.1 (M.red N) = 1)
    (aux_sym_5944 : Z ∈ M.valuationSubalgebraDef E P) (h_step_1054 : M.red Z ≠ 0) (aux_sym_1266 : P.aux_sym_61 (M.red Z) ≤ 1) : M.AuxNs4408 E P u := by
  have unit {w : A} (hw : w ∈ M.valuationSubalgebraDef E P) (hw1 : P.1 (M.red w) = 1) : M.AuxNs4408 E P w :=
    aux_lem_14738 hw (fun h => by simp [h] at hw1) (by simp [aux_sym_360.aux_sym_61, hw1])
  refine (unit hD hD1).aux_lem_43 ?_
  rw [h]
  exact (unit hN hN1).mul ((aux_lem_14738 aux_sym_5944 h_step_1054 aux_sym_1266).pow e)

omit [Fact p.Prime] [CharP K p] in
private theorem aeval_le_lem {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    have ha : P.1 (algebraMap k K a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [P.2.2 a ha]
    exact mul_le_one' ha (pow_le_one' ht n)

theorem aeval_of_poly_lem_3 {w : A} (huw : u * w = 1) (hw : w ∈ M.valuationSubalgebraDef E P) (hw1 : P.1 (M.red w) < 1)
    (aux_sym_5417 : M.AuxNs4408 E P w) {π : (AuxNs2295 p k)[X]} (hπ : π.Monic) : M.AuxNs4408 E P (aeval u π) := by
  let : Invertible u := ⟨w, by rw [mul_comm, huw], huw⟩
  have h_step_28251 : aeval u π * w ^ π.natDegree = aeval w π.reverse := by
    have h := eval₂_reverse_mul_pow (algebraMap (AuxNs2295 p k) A) u π
    rw [← aeval_def, ← aeval_def, show (⅟u : A) = w from rfl] at h
    rw [← h, mul_assoc, ← mul_pow, huw, one_pow, mul_one]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := π.reverse)
  rw [coeff_zero_reverse, hπ.leadingCoeff, sub_eq_iff_eq_add] at hq
  have hR : aeval w π.reverse = 1 + w * aeval w q := by
    rw [hq, map_add, map_mul, aeval_X, map_one, map_one, add_comm]
  have hmem : aeval w π.reverse ∈ M.valuationSubalgebraDef E P :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hw) (aeval_mem_adjoin_singleton _ _)
  have hv1 : P.1 (M.red (aeval w π.reverse)) = 1 := by
    rw [hR, map_add, map_one, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, aeval_eq_lem_59]
    calc P.1 (M.red w) * P.1 (aeval (M.red w) (q.map wittRingHomCoeffDef)) ≤ P.1 (M.red w) * 1 :=
          mul_le_mul_right (aeval_le_lem hw1.le _) _
      _ < 1 := by rwa [mul_one]
  have h_step_33487 : M.AuxNs4408 E P (aeval w π.reverse) :=
    aux_lem_14738 hmem (fun h => by simp [h] at hv1) (by simp [aux_sym_360.aux_sym_61, hv1])
  exact (aux_sym_5417.pow _).aux_lem_43 (h_step_28251 ▸ h_step_33487)

theorem AuxNs4408.aux_lem_561 [IsAlgClosed k] [aux_sym_6047 k K] (hx : auxDef_12956 k M.aux_sym_363) (hu : M.AuxNs4408 E P u)
    (h_step_26621 : ((P.aux_sym_61 (M.red u) : ℤ) : k) ≠ 0) (hex : ∃ φ : M.Lift, M.AuxNs19 E P φ) {ψ : M.Lift}
    (hψ : ψ.aux_decl_293 u = 0) : M.AuxNs19 E P ψ := by
  obtain ⟨φ, hφ⟩ := hex
  have hd := exp_eq_lem_5 hx P h_step_26621
  have aux_sym_10642 : P.1 (M.red u) ≠ 0 := by simpa using hu.1
  refine hφ.of_exp_lem_22 hx (u := u) (fun h => ?_) ?_ hψ
  · rw [h, map_zero, eq_comm, mul_eq_zero] at hd
    exact hd.elim aux_sym_10642 WithZero.exp_ne_zero
  · have hl := hu.2 φ hφ
    rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 aux_sym_10642) _)] at hl
    refine hl.trans (le_of_eq ?_)
    rw [hd, mul_pow, mul_comm (WithZero.exp (p : ℤ)), mul_assoc, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 2
    simp only [nsmul_eq_mul]
    ring

end AuxNs5611
end aux_sym_5167.aux_sym_3096
