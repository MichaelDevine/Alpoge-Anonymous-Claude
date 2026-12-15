module
public import Proofs.ArtinGalois.ArtinGaloisNs2170DerivCoeffExists
public import Proofs.ArtinGalois.CurveReductionDegEq80

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
def artinGaloisDef_962 (t : L) : Subalgebra k L where
  carrier := {f | ∀ P : CoreArithmeticNs226 k L, P.1 t ≤ 1 → P.1 f ≤ 1}
  add_mem' hf hg P hP := Valuation.map_add_le _ (hf P hP) (hg P hP)
  mul_mem' hf hg P hP := by rw [map_mul]; exact mul_le_one' (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact (P.2.2 a h).le

theorem artin_galois_le_lem_1960 {t f : L} : f ∈ artinGaloisDef_962 k t ↔ ∀ P : CoreArithmeticNs226 k L, P.1 t ≤ 1 → P.1 f ≤ 1 := Iff.rfl

variable [IsAlgClosed k] [CoreArithmeticNs2252 k L]

theorem artin_galois_eq_lem_10426 (t : L) (P : CoreArithmeticNs226 k L) : (val_iff_lem_160 k t)⁻ P = max (-P.nat_deg_exists_lem t) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, supp_eq_lem_4]
  rfl

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
private theorem artin_galois_eq_lem_9850 {t : L} (P : CoreArithmeticNs226 k L) : P.nat_deg_exists_lem t⁻¹ = -P.nat_deg_exists_lem t := by
  rw [← zpow_neg_one, P.artin_galois_eq_zero_lem_668]
  ring

private theorem artin_galois_iff_lem_748 (m : ℕ) (a b : ℤ) :
    -(m * max (-a) 0) ≤ b ↔ (0 ≤ a → 0 ≤ b) ∧ (0 ≤ -a → 0 ≤ b - m * a) := by
  have hm : (0 : ℤ) ≤ m := Nat.cast_nonneg m
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_right (by omega)]
    constructor
    · intro H
      refine ⟨fun _ => by linarith, fun h' => ?_⟩
      obtain rfl : a = 0 := by omega
      linarith
    · intro H
      have := H.1 h
      linarith
  · rw [max_eq_left (by omega)]
    constructor
    · intro H
      exact ⟨fun h' => absurd h' (by omega), fun _ => by linarith⟩
    · intro H
      have := H.2 (by omega)
      linarith

theorem artin_galois_exists_of_deg_lem_2 {D : CoreArithmeticNs1746 k L} (hD : 2 * (genus k L : ℤ) ≤ D.degree) (S : Finset (CoreArithmeticNs226 k L)) :
    ∃ f ∈ matrixDef_200 D, f ≠ 0 ∧ ∀ P ∈ S, P.nat_deg_exists_lem f = -D P := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (CoreArithmeticNs226 k L))
  have h_step_hyp_35236 (P : CoreArithmeticNs226 k L) : ¬matrixDef_200 D ≤ matrixDef_200 (D - IsConvexMeasureExistsPred2 P) := fun hle => by
    have e := deg_eq_lem_80 (D := D) (by omega)
    have e' := deg_eq_lem_80 (D := D - IsConvexMeasureExistsPred2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
    have hm : tensorLiouvilleDef_12 D ≤ tensorLiouvilleDef_12 (D - IsConvexMeasureExistsPred2 P) := Submodule.finrank_mono hle
    rw [map_sub, Finsupp.degree_single] at e'
    omega
  obtain ⟨f, hf, hS⟩ := matrix_linear_exists_of_submodule_lem_20 le_rfl (insert P₀ S) fun P _ => h_step_hyp_35236 P
  refine ⟨f, hf, fun h => ?_, fun P hP => matrix_linear_eq_lem_5016 (hS P (Finset.mem_insert_of_mem hP))⟩
  have := hS P₀ (Finset.mem_insert_self _ _)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem deg_lt_lem_38 {t : L} (ht : Transcendental k t) : 0 < (val_iff_lem_160 k t)⁻.degree := by
  have := separable_exists_lem_6 ht
  rw [finrank_deg_eq_lem_2 ht]
  exact_mod_cast Module.finrank_pos

theorem artin_galois_iff_lem_302 {t : L} {P : CoreArithmeticNs226 k L} : (val_iff_lem_160 k t)⁻ P = 0 ↔ P.1 t ≤ 1 := by
  rw [artin_galois_eq_lem_10426, max_eq_right_iff, neg_nonpos, P.val_eq_zero_lem_16]

theorem abs_iff_lem_98 (t : L) : t ∈ matrixDef_200 (val_iff_lem_160 k t)⁻ := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact zero_mem _
  refine (artin_galois_iff_lem_658 t0).2 ?_
  rw [← eq_add_of_sub_eq (posPart_sub_negPart (val_iff_lem_160 k t))]
  exact posPart_nonneg _

theorem artin_galois_mem_lem_38 {t f : L} :
    f ∈ artinGaloisDef_962 k t ↔ ∃ m₀ : ℕ, ∀ m ≥ m₀, f ∈ matrixDef_200 (m • (val_iff_lem_160 k t)⁻) := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
    · exact ⟨0, fun _ _ => zero_mem _⟩
    refine ⟨∑ P ∈ (val_iff_lem_160 k t)⁻.support, (-P.nat_deg_exists_lem f).toNat, fun m hm => (artin_galois_iff_lem_798 linear_recurrence_eq_lem_96).2 fun P => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, artin_galois_eq_lem_10426]
    by_cases hP : P.1 t ≤ 1
    · have h1 := (P.val_eq_zero_lem_16 f).2 (hf P hP)
      have h2 := (P.val_eq_zero_lem_16 t).2 hP
      rw [max_eq_right (by omega), mul_zero, neg_zero]
      exact h1
    · have hs : P ∈ (val_iff_lem_160 k t)⁻.support := by
        rw [Finsupp.mem_support_iff, Ne, artin_galois_iff_lem_302]
        exact hP
      have h1 := Finset.single_le_sum (f := fun P : CoreArithmeticNs226 k L => (-P.nat_deg_exists_lem f).toNat)
        (fun _ _ => Nat.zero_le _) hs
      have h2 : P.nat_deg_exists_lem t < 0 := not_le.1 fun h => hP ((P.val_eq_zero_lem_16 t).1 h)
      have h3 : ((-P.nat_deg_exists_lem f).toNat : ℤ) ≤ m := by exact_mod_cast h1.trans hm
      have h4 := Int.self_le_toNat (-P.nat_deg_exists_lem f)
      rw [max_eq_left (by omega)]
      nlinarith
  · rintro ⟨m₀, h⟩ P hP
    have := artin_galois_iff_lem_392.1 (h m₀ le_rfl) P
    rwa [Finsupp.smul_apply, artin_galois_iff_lem_302.2 hP, smul_zero, WithZero.exp_zero] at this

theorem artin_galois_iff_lem_774 {t f : L} (ht : t ≠ 0) (m : ℕ) :
    f ∈ matrixDef_200 (m • (val_iff_lem_160 k t)⁻) ↔ f ∈ artinGaloisDef_962 k t ∧ f * t⁻¹ ^ m ∈ artinGaloisDef_962 k t⁻¹ := by
  rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
  · simp only [zero_mem, zero_mul, and_self]
  have hu : t⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  have h_step_hyp_30152 (P : CoreArithmeticNs226 k L) : P.nat_deg_exists_lem (f * t⁻¹ ^ m) = P.nat_deg_exists_lem f - m * P.nat_deg_exists_lem t := by
    rw [P.artin_galois_ne_zero_lem_4 linear_recurrence_eq_lem_96 hu, inv_pow, ← zpow_natCast, ← zpow_neg, P.artin_galois_eq_zero_lem_668]
    ring
  simp only [artin_galois_iff_lem_798 linear_recurrence_eq_lem_96, artin_galois_le_lem_1960, ← CoreArithmeticNs226.val_eq_zero_lem_16, artin_galois_eq_lem_9850, h_step_hyp_30152, Finsupp.smul_apply,
    nsmul_eq_mul, artin_galois_eq_lem_10426, ← forall_and]
  exact forall_congr' fun P => artin_galois_iff_lem_748 m _ _

theorem artin_galois_exists_lem_156 {t : L} (ht : Transcendental k t) {Q : CoreArithmeticNs226 k L} (hQ : Q.1 t ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (CoreArithmeticNs226 k L), ∃ b ∈ matrixDef_200 (m • (val_iff_lem_160 k t)⁻), b ≠ 0 ∧ Q.nat_deg_exists_lem b = 1 ∧
      ∀ Q' ∈ S, Q' ≠ Q → Q'.nat_deg_exists_lem b = -(m • (val_iff_lem_160 k t)⁻) Q' := by
  classical
  refine ⟨2 * genus k L + 1, fun m hm S => ?_⟩
  have hH : 0 < (val_iff_lem_160 k t)⁻.degree := deg_lt_lem_38 ht
  have h_ne_zero_hyp_604 : (val_iff_lem_160 k t)⁻ Q = 0 := artin_galois_iff_lem_302.2 hQ
  have hm' : 2 * (genus k L : ℤ) + 1 ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf, linear_recurrence_eq_lem_96, hS⟩ := artin_galois_exists_of_deg_lem_2 (D := m • (val_iff_lem_160 k t)⁻ - IsConvexMeasureExistsPred2 Q)
    (by rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; nlinarith) (insert Q S)
  refine ⟨f, artin_galois_le_lem_3462 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hf, linear_recurrence_eq_lem_96, ?_,
    fun Q' hQ' coeff_ne_zero_of_val_lem => ?_⟩
  · rw [hS Q (Finset.mem_insert_self _ _), Finsupp.sub_apply, Finsupp.smul_apply, h_ne_zero_hyp_604, smul_zero,
      Finsupp.single_eq_same]
    norm_num
  · rw [hS Q' (Finset.mem_insert_of_mem hQ'), Finsupp.sub_apply, Finsupp.single_eq_of_ne coeff_ne_zero_of_val_lem,
      sub_zero]

end Arithmetic2.CurveReduction
