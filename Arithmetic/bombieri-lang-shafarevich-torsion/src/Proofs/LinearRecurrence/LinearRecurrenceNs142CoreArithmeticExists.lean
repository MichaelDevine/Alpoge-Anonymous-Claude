import Proofs.LinearRecurrence.LinearRecurrenceNs142LinearRecurrence88

namespace LinearRecurrenceNs142

open Complex ComplexConjugate

variable [Primcodable AlgebraicNumbers] [LinearRecurrenceNatNs8.ComputableTypeclass] {A : Type} [Primcodable A] {e : AlgebraicNumbers →+* ℂ}

theorem core_arithmetic_exists_lem_738 : ∃ e : AlgebraicNumbers →+* ℂ, CoreArithmeticNs2664 e :=
  linear_recurrence_eq_lem_894

theorem CoreArithmeticNs2664.mvpoly_poly_exists_of_ideal_prime_lem (he : CoreArithmeticNs2664 e) {f : A → ℂ} (h : CoreArithmeticNs2664 f) {b : A → ℕ} (hb : Computable b)
    (k : ∀ a, ∃ z ∈ CoreArithmeticNs1004 (b a), e z = f a) : ∃ x : A → AlgebraicNumbers, Computable x ∧ ∀ a, e (x a) = f a := by
  obtain ⟨R, r1, r2⟩ := LinearRecurrenceNs24.computable_iff_lem_14
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := ArtinGaloisNs1542.computable_prop_lem_112 (r := fun y : A × AlgebraicNumbers =>
      ∀ z ∈ R (b y.1), z = y.2 ∨ e z ≠ f y.1)
    (ArtinGaloisNs1542.linear_recurrence_mem_of_computable_lem_8 (p := fun y : (A × AlgebraicNumbers) × AlgebraicNumbers => y.2 = y.1.2 ∨ e y.2 ≠ f y.1.1)
      (ArtinGaloisNs1542.linear_recurrence_eq_lem_550 (LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)).to_re
        ((he.comp Computable.snd).matrix_linear_ne_zero_of_matrix_lem_2 (h.comp (by fun_prop)))) (by fun_prop)) fun a => by
      obtain ⟨z, -, hz⟩ := k a
      exact ⟨z, fun y _ => or_iff_not_imp_left.2 fun hy h0 => hy (e.injective (h0.trans hz.symm))⟩
  refine ⟨x, x1, fun a => ?_⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := k a
  rw [← matrix_linear_ne_zero_lem_38, (core_arithmetic_le_lem_5742 a z ((r2 _ _).2 matrix_linear_mem_lem_1776)).resolve_right (not_not.2 matrix_linear_ne_zero_lem_38)]

theorem convex_measure_eq_lem_6604 (he : CoreArithmeticNs2664 e) : ∃ c : AlgebraicNumbers → AlgebraicNumbers, Computable c ∧ ∀ z, e (c z) = conj (e z) := by
  obtain ⟨S, s1, s2⟩ := LinearRecurrenceNs24.computable_iff_lem_20
  refine he.mvpoly_poly_exists_of_ideal_prime_lem he.conj (b := fun z => (S [z]).2) (by fun_prop) fun z => ?_
  obtain ⟨σ, hσ⟩ := combinatorics_graph_eq_lem_2664 e ((starRingEnd ℂ).comp e)
  exact ⟨σ z, LinearRecurrenceNatNs8.artin_galois_mem_lem_904 σ (((s2 [z]).2 z).1 ((s2 [z]).1 z (by simp))), (hσ z).symm⟩

variable {x y : A → AlgebraicNumbers}

theorem computable_eq_zero_lem_12 (he : CoreArithmeticNs2664 e) (hx : Computable x) : ComputablePred fun a => (e (x a)).im = 0 := by
  obtain ⟨c, c1, c2⟩ := convex_measure_eq_lem_6604 he
  exact (LinearRecurrenceNatNs8.computable_eq_lem_590 (c1.comp hx) hx).of_eq fun a => by
    rw [← e.injective.eq_iff, c2, conj_eq_iff_im]

theorem computable_lt_lem (he : CoreArithmeticNs2664 e) (hx : Computable x) : ComputablePred fun a => 0 < (e (x a)).re := by
  obtain ⟨c, c1, c2⟩ := convex_measure_eq_lem_6604 he
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨linear_recurrence_lt_lem_4 (he.comp hx), (ArtinGaloisNs1542.linear_recurrence_eq_lem_550
    (LinearRecurrenceNatNs8.computable_eq_lem_590 (LinearRecurrenceNatNs8.card_prod_mem_lem_50 hx (c1.comp hx)) (.const 0)).to_re (linear_recurrence_lt_lem_4 (he.comp hx).mvpoly_poly_eq_lem_14)).of_eq fun a => ?_⟩
  rw [← e.injective.eq_iff, map_add, c2, add_conj, map_zero, ofReal_eq_zero, neg_re, not_lt]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => h.eq_or_lt.imp (fun h => by linarith) fun h => by linarith

theorem computable_lt_lem_2 (he : CoreArithmeticNs2664 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re < (e (y a)).re :=
  (computable_lt_lem he (LinearRecurrenceNatNs8.computable_eq_lem_650 hy hx)).of_eq fun a => by rw [map_sub, sub_re, sub_pos]

theorem computable_le_lem_30 (he : CoreArithmeticNs2664 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re ≤ (e (y a)).re :=
  (computable_lt_lem_2 he hy hx).not.of_eq fun _ => not_lt

theorem computable_norm_lt_lem (he : CoreArithmeticNs2664 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ < ‖e (y a)‖ := by
  obtain ⟨c, c1, c2⟩ := convex_measure_eq_lem_6604 he
  refine (computable_lt_lem_2 he (LinearRecurrenceNatNs8.witt_subspace_eq_lem_1118 hx (c1.comp hx)) (LinearRecurrenceNatNs8.witt_subspace_eq_lem_1118 hy (c1.comp hy))).of_eq fun a => ?_
  rw [map_mul, map_mul, c2, c2, mul_conj, mul_conj, ofReal_re, ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem computable_norm_le_lem (he : CoreArithmeticNs2664 e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ ≤ ‖e (y a)‖ :=
  (computable_norm_lt_lem he hy hx).not.of_eq fun _ => not_lt

theorem linear_recurrence_prop_of_computable_lem_6 (e : AlgebraicNumbers →+* ℂ) : ∃ I : List AlgebraicNumbers → List (List AlgebraicNumbers), Computable I ∧
    ∀ xs (P : List ℂ → Prop), (∀ artinGaloisDef_1116 ∈ I xs, P (artinGaloisDef_1116.map e)) ↔ ∀ e' : AlgebraicNumbers →+* ℂ, P (xs.map e') := by
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := LinearRecurrenceNs24.linear_recurrence_mem_of_computable_lem artin_galois_eq_lem_8308
  refine ⟨fun xs => J ([], xs), by fun_prop, fun xs P => ⟨fun h e' => ?_, fun h artinGaloisDef_1116 hy => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := combinatorics_graph_eq_lem_2664 e e'
    have := h _ ((core_arithmetic_eq_lem_9840 _ _ _).2 ⟨σ, by simp, rfl⟩)
    rwa [List.map_map, show (e ∘ σ : AlgebraicNumbers → ℂ) = e' from funext fun z => (hσ z).symm] at this
  · obtain ⟨σ, -, rfl⟩ := (core_arithmetic_eq_lem_9840 _ _ _).1 hy
    rw [List.map_map]
    exact h (e.comp (σ : AlgebraicNumbers →+* AlgebraicNumbers))

end LinearRecurrenceNs142
