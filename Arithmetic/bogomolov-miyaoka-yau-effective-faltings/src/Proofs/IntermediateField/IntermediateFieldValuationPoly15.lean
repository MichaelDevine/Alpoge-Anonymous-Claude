module
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule9
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq5

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
def valuationSubalgebraDef (t : L) : Subalgebra k L where
  carrier := {f | ∀ P : aux_sym_360 k L, P.1 t ≤ 1 → P.1 f ≤ 1}
  add_mem' hf hg P hP := Valuation.map_add_le _ (hf P hP) (hg P hP)
  mul_mem' hf hg P hP := by rw [map_mul]; exact mul_le_one' (hf P hP) (hg P hP)
  algebraMap_mem' a P _ := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact (P.2.2 a h).le

theorem aux_iff_lem_1147 {t f : L} : f ∈ valuationSubalgebraDef k t ↔ ∀ P : aux_sym_360 k L, P.1 t ≤ 1 → P.1 f ≤ 1 := Iff.rfl

variable [IsAlgClosed k] [aux_sym_6047 k L]

theorem aux_eq_lem_16421 (t : L) (P : aux_sym_360 k L) : (aux_sym_3308 k t)⁻ P = max (-P.aux_sym_61 t) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, aux_eq_lem_1001]
  rfl

omit [IsAlgClosed k] [aux_sym_6047 k L] in
private theorem aux_eq_lem_15486 {t : L} (P : aux_sym_360 k L) : P.aux_sym_61 t⁻¹ = -P.aux_sym_61 t := by
  rw [← zpow_neg_one, P.aux_eq_lem_11419]
  ring

private theorem aux_iff_lem_1791 (m : ℕ) (a b : ℤ) :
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

theorem ne_zero_of_finset_lem_8 {D : aux_sym_4569 k L} (hD : 2 * (aux_sym_2928 k L : ℤ) ≤ D.degree) (S : Finset (aux_sym_360 k L)) :
    ∃ f ∈ aux_sym_2217 D, f ≠ 0 ∧ ∀ P ∈ S, P.aux_sym_61 f = -D P := by
  classical
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (aux_sym_360 k L))
  have h_step_31071 (P : aux_sym_360 k L) : ¬aux_sym_2217 D ≤ aux_sym_2217 (D - aux_sym_283 P) := fun hle => by
    have e := aux_eq_lem_11697 (D := D) (by omega)
    have e' := aux_eq_lem_11697 (D := D - aux_sym_283 P) (by rw [map_sub, Finsupp.degree_single]; omega)
    have hm : aux_sym_284 D ≤ aux_sym_284 (D - aux_sym_283 P) := Submodule.finrank_mono hle
    rw [map_sub, Finsupp.degree_single] at e'
    omega
  obtain ⟨f, hf, hS⟩ := exp_eq_of_submodule_finset_lem le_rfl (insert P₀ S) fun P _ => h_step_31071 P
  refine ⟨f, hf, fun h => ?_, fun P hP => eq_of_exp_lem_5 (hS P (Finset.mem_insert_of_mem hP))⟩
  have := hS P₀ (Finset.mem_insert_self _ _)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem aux_lt_lem_1131 {t : L} (ht : Transcendental k t) : 0 < (aux_sym_3308 k t)⁻.degree := by
  have := aux_lem_9664 ht
  rw [finrank_eq_lem_58 ht]
  exact_mod_cast Module.finrank_pos

theorem aux_iff_lem_815 {t : L} {P : aux_sym_360 k L} : (aux_sym_3308 k t)⁻ P = 0 ↔ P.1 t ≤ 1 := by
  rw [aux_eq_lem_16421, max_eq_right_iff, neg_nonpos, P.aux_lem_29087]

theorem aux_mem_lem_1182 (t : L) : t ∈ aux_sym_2217 (aux_sym_3308 k t)⁻ := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact zero_mem _
  refine (aux_iff_lem_1617 t0).2 ?_
  rw [← eq_add_of_sub_eq (posPart_sub_negPart (aux_sym_3308 k t))]
  exact posPart_nonneg _

theorem aux_iff_lem_84 {t f : L} :
    f ∈ valuationSubalgebraDef k t ↔ ∃ m₀ : ℕ, ∀ m ≥ m₀, f ∈ aux_sym_2217 (m • (aux_sym_3308 k t)⁻) := by
  constructor
  · intro hf
    rcases eq_or_ne f 0 with rfl | aux_sym_1305
    · exact ⟨0, fun _ _ => zero_mem _⟩
    refine ⟨∑ P ∈ (aux_sym_3308 k t)⁻.support, (-P.aux_sym_61 f).toNat, fun m hm => (aux_iff_lem_1910 aux_sym_1305).2 fun P => ?_⟩
    rw [Finsupp.smul_apply, nsmul_eq_mul, aux_eq_lem_16421]
    by_cases hP : P.1 t ≤ 1
    · have h1 := (P.aux_lem_29087 f).2 (hf P hP)
      have h2 := (P.aux_lem_29087 t).2 hP
      rw [max_eq_right (by omega), mul_zero, neg_zero]
      exact h1
    · have hs : P ∈ (aux_sym_3308 k t)⁻.support := by
        rw [Finsupp.mem_support_iff, Ne, aux_iff_lem_815]
        exact hP
      have h1 := Finset.single_le_sum (f := fun P : aux_sym_360 k L => (-P.aux_sym_61 f).toNat)
        (fun _ _ => Nat.zero_le _) hs
      have h2 : P.aux_sym_61 t < 0 := not_le.1 fun h => hP ((P.aux_lem_29087 t).1 h)
      have h3 : ((-P.aux_sym_61 f).toNat : ℤ) ≤ m := by exact_mod_cast h1.trans hm
      have h4 := Int.self_le_toNat (-P.aux_sym_61 f)
      rw [max_eq_left (by omega)]
      nlinarith
  · rintro ⟨m₀, h⟩ P hP
    have := exp_iff_lem_10.1 (h m₀ le_rfl) P
    rwa [Finsupp.smul_apply, aux_iff_lem_815.2 hP, smul_zero, WithZero.exp_zero] at this

theorem aux_iff_lem_1857 {t f : L} (ht : t ≠ 0) (m : ℕ) :
    f ∈ aux_sym_2217 (m • (aux_sym_3308 k t)⁻) ↔ f ∈ valuationSubalgebraDef k t ∧ f * t⁻¹ ^ m ∈ valuationSubalgebraDef k t⁻¹ := by
  rcases eq_or_ne f 0 with rfl | aux_sym_1305
  · simp only [zero_mem, zero_mul, and_self]
  have hu : t⁻¹ ^ m ≠ 0 := pow_ne_zero _ (inv_ne_zero ht)
  have h_step_26621 (P : aux_sym_360 k L) : P.aux_sym_61 (f * t⁻¹ ^ m) = P.aux_sym_61 f - m * P.aux_sym_61 t := by
    rw [P.aux_lem_136 aux_sym_1305 hu, inv_pow, ← zpow_natCast, ← zpow_neg, P.aux_eq_lem_11419]
    ring
  simp only [aux_iff_lem_1910 aux_sym_1305, aux_iff_lem_1147, ← aux_sym_360.aux_lem_29087, aux_eq_lem_15486, h_step_26621, Finsupp.smul_apply,
    nsmul_eq_mul, aux_eq_lem_16421, ← forall_and]
  exact forall_congr' fun P => aux_iff_lem_1791 m _ _

theorem finset_ne_zero_lem_5 {t : L} (ht : Transcendental k t) {Q : aux_sym_360 k L} (hQ : Q.1 t ≤ 1) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Finset (aux_sym_360 k L), ∃ b ∈ aux_sym_2217 (m • (aux_sym_3308 k t)⁻), b ≠ 0 ∧ Q.aux_sym_61 b = 1 ∧
      ∀ Q' ∈ S, Q' ≠ Q → Q'.aux_sym_61 b = -(m • (aux_sym_3308 k t)⁻) Q' := by
  classical
  refine ⟨2 * aux_sym_2928 k L + 1, fun m hm S => ?_⟩
  have hH : 0 < (aux_sym_3308 k t)⁻.degree := aux_lt_lem_1131 ht
  have h_step_17208 : (aux_sym_3308 k t)⁻ Q = 0 := aux_iff_lem_815.2 hQ
  have hm' : 2 * (aux_sym_2928 k L : ℤ) + 1 ≤ m := by exact_mod_cast hm
  obtain ⟨f, hf, aux_sym_1305, hS⟩ := ne_zero_of_finset_lem_8 (D := m • (aux_sym_3308 k t)⁻ - aux_sym_283 Q)
    (by rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul]; nlinarith) (insert Q S)
  refine ⟨f, aux_le_lem_9854 (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hf, aux_sym_1305, ?_,
    fun Q' hQ' aux_sym_8036 => ?_⟩
  · rw [hS Q (Finset.mem_insert_self _ _), Finsupp.sub_apply, Finsupp.smul_apply, h_step_17208, smul_zero,
      Finsupp.single_eq_same]
    norm_num
  · rw [hS Q' (Finset.mem_insert_of_mem hQ'), Finsupp.sub_apply, Finsupp.single_eq_of_ne aux_sym_8036,
      sub_zero]

end aux_sym_5167.aux_sym_3096
