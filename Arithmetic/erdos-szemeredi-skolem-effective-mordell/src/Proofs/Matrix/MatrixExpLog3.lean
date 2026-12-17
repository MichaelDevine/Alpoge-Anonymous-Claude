module

public import Proofs.Matrix.MatrixEuclideanTendstoLe
public import Proofs.Matrix.MatrixTendstoEventuallyLe6
public import Proofs.Finset.FinsetSumNeZero

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2819
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P] (F : Flat) (s G : ℝ)

private theorem sum_lem_136 (t : aux_sym_340 B) (u : aux_sym_340 A) (t' : aux_sym_340 B') (u' : aux_sym_340 A') (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (aux_sym_307 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) * u'.T α fun l => z (.inr (.inr l)) := by
  refine Eq.symm ((sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun β _ => ?_)))
  refine (sum_mul_sum ..).trans ((Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun α _ => ?_))
  exact (mul_mul_mul_comm ..).trans (congrArg (· * _) (mul_mul_mul_comm ..))

private theorem aux_lem_22318 (t : aux_sym_340 B) (u : aux_sym_340 A) (t' : aux_sym_340 B') (u' : aux_sym_340 A') (K) (z) :
    (aux_sym_307 s (t.mul t') (u.mul u') K).aux_decl_350 z =
      (t.aux_decl_350 (fun l => z (.inl (.inl l))) + u.aux_decl_350 fun l => z (.inr (.inl l))) +
        (t'.aux_decl_350 (fun l => z (.inl (.inr l))) + u'.aux_decl_350 fun l => z (.inr (.inr l))) :=
  (aux_eq_lem_432 ..).trans ((congrArg₂ (· + ·) (aux_sym_340.aux_eq_lem_16271 ..) (aux_sym_340.aux_eq_lem_16271 ..)).trans (add_add_add_comm ..))

private theorem aux_lem_13753 (t : aux_sym_340 B) (u : aux_sym_340 A) (t' : aux_sym_340 B') (u' : aux_sym_340 A') (k k') (z) :
    ((aux_sym_307 s t u k).mul (aux_sym_307 s t' u' k')).aux_decl_350 z =
      (t.aux_decl_350 (fun l => z (.inl (.inl l))) + u.aux_decl_350 fun l => z (.inl (.inr l))) +
        (t'.aux_decl_350 (fun l => z (.inr (.inl l))) + u'.aux_decl_350 fun l => z (.inr (.inr l))) :=
  (AuxNs1794.aux_eq_lem_16271 ..).trans (congrArg₂ (· + ·) (aux_eq_lem_432 ..) (aux_eq_lem_432 ..))

theorem aux_lem_11253 (t : aux_sym_340 B) (u : aux_sym_340 A) (t' : aux_sym_340 B') (u' : aux_sym_340 A') (k : B → A → ℚ) (k' : B' → A' → ℚ) :
    (aux_sym_307 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (aux_sym_307 s t u k).ex F G * (aux_sym_307 s t' u' k').ex F G := by
  rw [← aux_sym_10314.aux_eq_lem_6110]
  refine aux_sym_10314.aux_eq_lem_6537 F G ?_ ?_
  · refine aux_sym_10314.aux_sym_7606.of_prod_lem (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact sum_lem_136 s t u t' u' k k' z
    · rw [aux_lem_22318, aux_lem_13753]
      rfl
  · refine aux_sym_10314.aux_sym_7606.of_prod_lem (Sum.elim (Sum.map .inl .inl) (Sum.map .inr .inr)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr (.inl _) => id | .inr (.inr _) => id)
      (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | (l | l)) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((sum_lem_136 ..).trans rfl)
    · rw [aux_lem_22318, aux_lem_13753]
      rfl

theorem exp_log_lem_2 [Nonempty A] [Nonempty B] : Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_add, neg_add, add_div, Real.exp_add]

theorem aux_eq_zero_lem_1487 [IsEmpty A] (t u : aux_sym_340 A) : (aux_sym_352 s t u).ex F G = 0 :=
  aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun _ => Fintype.sum_empty _)

theorem aux_lem_28390 (t u : aux_sym_340 A) :
    aux_sym_352 s t u = (aux_sym_307 s t u fun β α => aux_sym_4076 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem log_card_eq_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A) (m : Matrix κ ι ℚ) :
    aux_sym_5631 s b a m = (aux_sym_307 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) fun β α => aux_sym_4076 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (aux_sym_307 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) k).up _) (funext₂ fun _ _ => aux_eq_lem_3408 _)

theorem aux_eq_lem_7883 (t u : aux_sym_340 A) (t' u' : aux_sym_340 B) :
    (aux_sym_352 s (t.mul t') (u.mul u')).ex F G = (aux_sym_352 s t u).ex F G * (aux_sym_352 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [aux_eq_zero_lem_1487, aux_eq_zero_lem_1487, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [aux_eq_zero_lem_1487, aux_eq_zero_lem_1487 F s G t', mul_zero]
  simp only [aux_lem_28390, aux_sym_10314.aux_eq_lem_1656, exp_log_lem_2, Prod.ext_iff, aux_eq_lem_3210]
  rw [aux_lem_11253 F s G t u t' u' (fun β α => aux_sym_4076 (β = α)) fun β α => aux_sym_4076 (β = α), mul_mul_mul_comm]

theorem aux_eq_lem_11092 (Y : P → aux_sym_10314) : (AuxNs1794.aux_decl_151 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · simp only [aux_sym_10314.exp_eq_lem_79 F G (AuxNs1794.aux_ne_zero_lem_19 h), aux_sym_10314.exp_eq_lem_79 F G (h _), AuxNs1794.sum_eq_lem_536 F Y h, sum_div,
      Real.exp_sum]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ p) (aux_sym_10314.aux_eq_zero_lem_130 F G (not_not.1 hp))]
    exact aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun (not_not.1 hp) _))

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, aux_sym_340 (ℬ p)) (u : ∀ p, aux_sym_340 (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem sum_prod_lem_4 (z) : (aux_sym_307 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) * (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  refine Eq.symm ((Fintype.prod_sum _).trans (sum_congr rfl fun β _ => (Fintype.prod_sum _).trans
    (sum_congr rfl fun α _ => ?_)))
  exact prod_mul_distrib.trans (congrArg (· * _) prod_mul_distrib)

private theorem sum_lem_176 (K) (z) : (aux_sym_307 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u) K).aux_decl_350 z =
    ∑ p, ((t p).aux_decl_350 (fun l => z (.inl ⟨p, l⟩)) + (u p).aux_decl_350 fun l => z (.inr ⟨p, l⟩)) :=
  (aux_eq_lem_432 ..).trans ((congrArg₂ (· + ·) (aux_sym_340.sum_eq_lem_795 ..) (aux_sym_340.sum_eq_lem_795 ..)).trans sum_add_distrib.symm)

omit [DecidableEq P] in
private theorem sum_lem_100 (z) : (AuxNs1794.aux_decl_151 fun p => aux_sym_307 s (t p) (u p) (k p)).aux_decl_350 z =
    ∑ p, ((t p).aux_decl_350 (fun l => z ⟨p, .inl l⟩) + (u p).aux_decl_350 fun l => z ⟨p, .inr l⟩) :=
  (AuxNs1794.sum_eq_lem_795 ..).trans (sum_congr rfl fun _ _ => aux_eq_lem_432 ..)

theorem prod_lem_9 : (aux_sym_307 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (aux_sym_307 s (t p) (u p) (k p)).ex F G := by
  rw [← aux_eq_lem_11092]
  refine aux_sym_10314.aux_eq_lem_6537 F G ?_ ?_
  · refine aux_sym_10314.aux_sym_7606.of_prod_lem (fun | ⟨p, .inl l⟩ => .inl ⟨p, l⟩ | ⟨p, .inr l⟩ => .inr ⟨p, l⟩) ?_ (fun _ _ => 1)
      (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro ⟨p, l | l⟩ <;> rfl
    · rw [prod_const_one, one_mul]
      exact sum_prod_lem_4 s t u k z
    · rw [sum_lem_176, sum_lem_100]
      rfl
  · refine aux_sym_10314.aux_sym_7606.of_prod_lem (fun | .inl ⟨p, l⟩ => ⟨p, .inl l⟩ | .inr ⟨p, l⟩ => ⟨p, .inr l⟩) ?_ (fun _ _ => 1)
      (fun | .inl ⟨_, _⟩ => id | .inr ⟨_, _⟩ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l) <;> rfl
    · rw [prod_const_one, one_mul]
      exact Eq.symm ((sum_prod_lem_4 ..).trans rfl)
    · rw [sum_lem_176, sum_lem_100]
      rfl

theorem exp_log_lem_8 (h : ∀ p, Nonempty (𝒜 p)) : Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun _ _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero, mul_sum,
    ← sum_neg_distrib, sum_div, Real.exp_sum]

theorem prod_eq_lem_54 (t u : ∀ p, aux_sym_340 (𝒜 p)) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u)).ex F G = ∏ p, (aux_sym_352 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · simp only [aux_lem_28390, aux_sym_10314.aux_eq_lem_1656, exp_log_lem_8 s G h, funext_iff, prod_eq_lem_11, prod_mul_distrib]
    rw [prod_lem_9 F s G t u fun _ β α => aux_sym_4076 (β = α)]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := ⟨fun ω => this.elim (ω p)⟩
    rw [aux_eq_zero_lem_1487, prod_eq_zero (mem_univ p) (aux_eq_zero_lem_1487 ..)]

end aux_sym_4249.AuxNs65.AuxNs2819
