module

public import Proofs.Matrix.MatrixEuclideanTendstoLe3
public import Proofs.Matrix.MatrixTendstoEventuallyLe14
public import Proofs.Finset.FinsetOptionSumNeZero

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2819
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem sum_lem_136 (t : aux_sym_340 B) (u : aux_sym_340 A) (t' : aux_sym_340 B') (u' : aux_sym_340 A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (aux_sym_307 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [aux_sym_307, aux_sym_340.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem aux_lem_11253 (t : aux_sym_340 B) (u : aux_sym_340 A) (t' : aux_sym_340 B') (u' : aux_sym_340 A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (aux_sym_307 s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (aux_sym_307 s t u k).ex F G * (aux_sym_307 s t' u' k').ex F G := by
  rw [← aux_sym_10314.aux_eq_lem_6110 F]
  refine aux_sym_10314.aux_eq_lem_6537 F G ?_ ?_ <;>
    refine aux_sym_10314.aux_sym_7606.of_prod_lem (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact sum_lem_136 ..
    | exact Eq.symm (sum_lem_136 s t u t' u' k k' _)
    | (erw [AuxNs1794.aux_eq_lem_16271, aux_eq_lem_432, aux_eq_lem_432, aux_eq_lem_432, aux_sym_340.aux_eq_lem_16271, aux_sym_340.aux_eq_lem_16271]
       exact add_add_add_comm ..)

theorem exp_log_lem_2 [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem aux_eq_zero_lem_1487 [IsEmpty A] (t u : aux_sym_340 A) : (aux_sym_352 s t u).ex F G = 0 :=
  aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun _ => Fintype.sum_empty _)

theorem aux_lem_28390 (t u : aux_sym_340 A) :
    aux_sym_352 s t u = (aux_sym_307 s t u fun β α => aux_sym_4076 (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem log_card_eq_of_matrix_lem {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → aux_sym_340 A) (a : ι → aux_sym_340 A)
    (m : Matrix κ ι ℚ) :
    aux_sym_5631 s b a m = (aux_sym_307 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) fun β α => aux_sym_4076 (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (aux_sym_307 s (aux_sym_340.aux_sym_7739 b) (aux_sym_340.aux_sym_7739 a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => aux_eq_lem_3408 _)

theorem aux_eq_lem_7883 (t u : aux_sym_340 A) (t' u' : aux_sym_340 B) :
    (aux_sym_352 s (t.mul t') (u.mul u')).ex F G = (aux_sym_352 s t u).ex F G * (aux_sym_352 s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [aux_eq_zero_lem_1487 F s G, aux_eq_zero_lem_1487 F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [aux_eq_zero_lem_1487 F s G, aux_eq_zero_lem_1487 F s G t' u', mul_zero]
  have hk : (fun β α : A × B => aux_sym_4076 (β = α)) = fun β α => aux_sym_4076 (β.1 = α.1) * aux_sym_4076 (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg aux_sym_4076 (propext Prod.ext_iff)).trans (aux_eq_lem_3210 _ _)
  rw [aux_lem_28390, aux_lem_28390, aux_lem_28390, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, aux_sym_10314.aux_eq_lem_1656, hk,
    aux_lem_11253 F s G t u t' u' (fun β α => aux_sym_4076 (β = α)) fun β α => aux_sym_4076 (β = α), exp_log_lem_2]
  ring

theorem aux_eq_lem_11092 (Y : P → aux_sym_10314) : (AuxNs1794.aux_decl_151 Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [aux_sym_10314.exp_eq_lem_79 F G (AuxNs1794.aux_ne_zero_lem_19 h), AuxNs1794.sum_eq_lem_536 F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (aux_sym_10314.exp_eq_lem_79 F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [aux_sym_10314.aux_eq_zero_lem_130 F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (aux_sym_10314.aux_eq_zero_lem_130 F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, aux_sym_340 (ℬ p)) (u : ∀ p, aux_sym_340 (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem sum_prod_lem_4 (z) :
    (aux_sym_307 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [aux_sym_307, aux_sym_340.aux_decl_151]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem sum_lem_176 (K) (z) : (aux_sym_307 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u) K).aux_decl_350 z =
    ∑ p, ((t p).aux_decl_350 (fun l => z (.inl ⟨p, l⟩)) + (u p).aux_decl_350 fun l => z (.inr ⟨p, l⟩)) :=
  (aux_eq_lem_432 ..).trans <|
    (congrArg₂ (· + ·) (aux_sym_340.sum_eq_lem_795 ..) (aux_sym_340.sum_eq_lem_795 ..)).trans sum_add_distrib.symm

private theorem sum_lem_100 (z) : (AuxNs1794.aux_decl_151 fun p => aux_sym_307 s (t p) (u p) (k p)).aux_decl_350 z =
    ∑ p, ((t p).aux_decl_350 (fun l => z ⟨p, .inl l⟩) + (u p).aux_decl_350 fun l => z ⟨p, .inr l⟩) :=
  (AuxNs1794.sum_eq_lem_795 ..).trans (sum_congr rfl fun _ _ => aux_eq_lem_432 ..)

theorem prod_lem_9 : (aux_sym_307 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (aux_sym_307 s (t p) (u p) (k p)).ex F G := by
  rw [← aux_eq_lem_11092]
  refine aux_sym_10314.aux_eq_lem_6537 F G
    (aux_sym_10314.aux_sym_7606.of_prod_lem (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (aux_sym_10314.aux_sym_7606.of_prod_lem (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact sum_prod_lem_4 ..
    | exact Eq.symm (sum_prod_lem_4 s t u k _)
    | (simp only [sum_lem_176, sum_lem_100] <;> rfl)

theorem exp_log_lem_8 (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem prod_eq_lem_54 (t u : ∀ p, aux_sym_340 (𝒜 p)) :
    (aux_sym_352 s (aux_sym_340.aux_decl_151 t) (aux_sym_340.aux_decl_151 u)).ex F G = ∏ p, (aux_sym_352 s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => aux_sym_4076 (β = α)) = fun β α => ∏ p, aux_sym_4076 (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg aux_sym_4076 (propext funext_iff)).trans (prod_eq_lem_11 _)
    rw [aux_lem_28390, aux_sym_10314.aux_eq_lem_1656, hk, prod_lem_9 F s G t u fun p β α => aux_sym_4076 (β = α),
      exp_log_lem_8 s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [aux_lem_28390, aux_sym_10314.aux_eq_lem_1656]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [aux_eq_zero_lem_1487 F s G,
      prod_eq_zero (mem_univ p) (aux_eq_zero_lem_1487 F s G (t p) (u p))]

end aux_sym_4249.AuxNs65.AuxNs2819
