import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.MatrixLinear.PolynomialRingsNs884Hom
import Proofs.PolynomialRings.BMvpolyPolyEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs1214MvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsNs568MvpolyPolyEq
set_option autoImplicit false

namespace MatrixLinearNs2554.PolynomialRingsNs884
open MvPolynomial PolynomialRingsNs1172 PolynomialRingsNs1172.B PolynomialRingsNs1172.B.Z Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs86 NumberField
open Fintype (card)
open Module (finrank)
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
variable {L τ κ Λ E : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] {g : ℕ}
theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 {w : κ → L} {S : τ → κ} (F : ConvexMeasureNs1988 g (w ∘ S) w) (c : card Λ ≤ g) {P} (b : Bounded2 g P) :
    ∃ W : MvPolynomial (Option (τ ⊕ Λ)) ℤ, Bounded2 (T 16 g) W ∧
      (∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (u : Λ → Ω), aeval (Sum.elim (φ ∘ w) u) (artin_galois_le_lem_2234 S P W) = 0) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (a : Ω) (t : τ → Ω) (lam : Λ → ℚ), AlgebraicIndependent ℤ t →
        aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) W = 0 → (a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0) := by
  obtain ⟨K, _, _, -, φ, i⟩ := tac_step_34 (MvPolynomial Λ L)
  have I := PolynomialRingsNs884.gen (ideal_iff_of_mvpoly_poly_lem_4.1 F.1) i
  have n := F.2.1
  have a : ∀ l, AlgOfSize g (φ.comp C ∘ w ∘ S) (φ (C (w l))) := fun l => (F.2.2 l).imp fun H h => ⟨h.1, h.2.1, by
    have := mvpoly_poly_supp_le_lem_98 (φ.comp C) (fun o : Option τ => o.elim (w l) (w ∘ S)) H
    rw [h.2.2, map_zero, polynomial_rings_eq_lem_2456] at this
    exact this.symm⟩
  obtain ⟨H, o, s, e⟩ := B.mvpoly_poly_exists_of_ideal_prime_lem K _ _ (3 * g + 2) _ (Sum.elim (φ ∘ C ∘ w) (φ ∘ X)) _ ⟨ideal_iff_of_mvpoly_poly_lem_4.2 I, by simp only [Fintype.card_sum]; omega, by
    rintro (l | l)
    · refine IsSumPrimeExistsPred2 (f := Option.map .inl) (g := g) (Option.map_injective Sum.inl_injective) ?_ (by omega)
      exact (a l).imp fun H h => ⟨h.1, h.2.1, (congrArg (aeval · H) (_root_.funext (by rintro (_ | _) <;> rfl))).trans h.2.2⟩
    · exact ⟨X none - X (some (.inr l)), sub_ne_zero.2 (X_injective.ne (by simp)), mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (mvpoly_poly_eq_lem_126 _) (mvpoly_poly_eq_lem_126 _)), by simp⟩⟩
    ⟨P, 1, mvpoly_poly_eq_lem_672 b, mvpoly_poly_eq_lem_1986, by simp, by rw [map_one, one_mul]⟩
  obtain ⟨W, p, d, z⟩ := mvpoly_poly_ideal_eq_zero_lem_18 o e
  have x : ∀ {j}, Le j (T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  have l : 3 * g + 2 ≤ T 2 g := tensorLiouvilleDef_134 2 0 (.add (.mul .abelian_heights_le_lem_14 x) .abelian_heights_le_lem_14)
  replace s : Bounded2 (T 11 g) H := mvpoly_poly_eq_lem_672 s (core_arithmetic_le_lem_6424 l)
  refine ⟨W, mvpoly_poly_eq_lem_672 (g := 3 * (T 11 g + 1) ^ Nat.card (Option (τ ⊕ Λ)) + T 11 g) ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans
    (Nat.le_add_left _ _), (IsMatrixMatrixLePred2 o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩ (tensorLiouvilleDef_134 5 11 (.add (.mul .abelian_heights_le_lem_14 (.pow
      (.add (.coreArithmeticDef_56 le_rfl) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 (le_trans ?_ l))))) (.coreArithmeticDef_56 le_rfl))), fun Ω _ ψ u => ?_, fun Ω _ _ b t lam j h => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum]; omega
  · have : aeval (Sum.elim (C ∘ w) (X : Λ → MvPolynomial Λ L)) (artin_galois_le_lem_2234 S P W) = 0 :=
      i ((hom φ _ (fun _ => rfl) fun _ => rfl).trans (((matrix_linear_eq_lem_9956 (φ ∘ C ∘ w) (φ ∘ X) S P W).trans z).trans (map_zero φ).symm))
    exact (hom (eval₂Hom ψ u) _ (by simp) (by simp)).symm.trans ((congrArg _ this).trans (map_zero _))
  refine (matrix_linear_exists_of_poly_lem (y := φ.comp C ∘ w ∘ S) (w := φ ∘ C ∘ w) (lm := φ ∘ X) (fun l => let ⟨_, o, _, e⟩ := a l; polynomial_rings_prop_of_mvpoly_poly_lem_120 e (lead (mvpoly_poly_abs_eq_lem_42 _ F.1) o))
    P lam j fun Q q => ?_).trans ?_
  · obtain ⟨R, rfl⟩ := val_iff_lem_160 I p z q
    rw [map_mul, h, zero_mul]
  · rw [← hom (φ.comp C) (c := w) (d := fun l => lam l) (c' := φ ∘ C ∘ w) P (fun _ => rfl) fun _ => map_ratCast _ _, map_eq_zero]
omit [Fintype τ] in
theorem linearRecurrenceDef {k : ℕ} (h : 4 ≤ k) : matrixLinearDef_702 (g + 1) (T k g) ≤ T (k + 4) g := by
  have x : ∀ {j}, Le j (T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  have a : 4 * (g + 3) ^ 3 ≤ T 4 g := tensorLiouvilleDef_134 4 0 (.mul .abelian_heights_le_lem_14 (.pow (.add x .abelian_heights_le_lem_14) .abelian_heights_le_lem_14))
  have b : g + 1 ≤ T 1 g := tensorLiouvilleDef_134 1 0 (.add x .abelian_heights_le_lem_14)
  exact tensorLiouvilleDef_134 4 k (.pow (.add (.add (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 b))) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 a)))
theorem PolynomialRingsStruct202 (lam : Λ → ℚ) (c : card Λ ≤ g) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E), CoreArithmeticNs930 (T 31 g) mu ∧
    ∀ Q, Bounded2 g Q → (aeval lam Q = 0 ↔ aeval mu Q = 0) := by
  classical
  have n := PolynomialRingsNs1214.mvpolyPolySuppDef_10 Λ g
  have f := Set.finite_of_encard_le_coe n
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  have x : ∀ {j k}, Le j (T k g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 _ g)
  replace n := n.trans (core_arithmetic_le_lem_6424 (tensorLiouvilleDef_134 1 0 (n := 1) (.add x (x.core_arithmetic_le_lem_78 c))))
  have m := fun Q => f.mem_toFinset (a := Q)
  generalize f.toFinset = U at n m
  obtain ⟨μ, b, o, c'⟩ : ∃ μ, Bounded2 (T 11 g) μ ∧ aeval lam μ ≠ 0 ∧ ∀ Q ∈ U.filter (aeval lam · ≠ 0), Q ∣ μ :=
    ⟨_, mvpoly_poly_eq_lem_672 ((matrixLinearDef_486 Λ _ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (U.filter (aeval lam · ≠ 0)) id fun Q h => (m Q).1 (Finset.mem_filter.1 h).1).2
      (tensorLiouvilleDef_134 1 10 (.mul (.coreArithmeticDef_56 ((U.card_filter_le _).trans n)) x)),
      by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun Q h => (Finset.mem_filter.1 h).2, fun Q => Finset.dvd_prod_of_mem id⟩
  obtain ⟨E, _, _, A, y, d, h, v⟩ := small Empty (Option Λ) (Option (U.filter (aeval lam · = 0))) ℚ (g + 1) (T 13 g) (fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) μ - 1) fun Q => rename (.inr ∘ some) Q.1) Empty.elim
    (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
      rintro (_ | Q)
      · exact mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (deriv_eq_lem_116 (mvpoly_poly_eq_lem_126 _) (witt_subspace_le_lem_1258 b _)) mvpoly_poly_eq_lem_1986) (tensorLiouvilleDef_134 2 11 (.add (.add .abelian_heights_le_lem_14 (.coreArithmeticDef_56 le_rfl)) .abelian_heights_le_lem_14))
      · exact mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 ((m _).1 (Finset.mem_filter.1 Q.2).1) _) (core_arithmetic_le_lem_3080 _ _))
    ⟨algebraMap ℚ _ ∘ fun o => o.elim (aeval lam μ)⁻¹ lam, fun i => by
      rw [← Sum.comp_elim, ← mvpoly_poly_supp_le_lem_98, map_eq_zero]
      obtain _ | Q := i
      · simp only [Option.elim_none, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
        exact (inv_mul_cancel₀ o :)
      · exact (aeval_rename _ _ _).trans (Finset.mem_filter.1 Q.2).2⟩
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have e : _ ≤ T 17 g := linearRecurrenceDef (k := 13) (by omega)
  generalize matrixLinearDef_702 (g + 1) (T 13 g) = r at d h e
  replace d : finrank ℚ E ≤ T 19 g := d.trans (tensorLiouvilleDef_134 2 17 (.pow (.coreArithmeticDef_56 e) (.coreArithmeticDef_56 (tensorLiouvilleDef_134 1 0 (.add x .abelian_heights_le_lem_14)))))
  obtain ⟨K, _, _, mu, j, hj, k, D, s⟩ := ExpStruct28 (y ∘ some) (B := T 22 g) fun l => (log_height_discr_finrank_exists_lem (r := (r ^ 3 : ℕ)) ((h (some l)).trans_eq (by simp))).trans
    (core_arithmetic_le_lem_968 3 19 (.exp (.mul (.matrix_det_eq_lem_2 (.coreArithmeticDef_56 (tensorLiouvilleDef_134 2 17 (.pow (.coreArithmeticDef_56 e) .abelian_heights_le_lem_14)))) (.matrix_det_eq_lem_2 (.coreArithmeticDef_56 d)))))
  have N : (T 22 g).factorial ≤ T 24 g := tensorLiouvilleDef_134 2 22 (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 le_rfl))
  replace k : ∀ j, Le j (T 24 g) (finrank ℚ K) := fun _ => .coreArithmeticDef_56 (core_arithmetic_le_lem_1264 (k.trans d))
  have t : ∀ Q : MvPolynomial Λ ℤ, aeval (y ∘ some) Q = 0 ↔ aeval mu Q = 0 := fun Q => by rw [← hj, ← mvpoly_poly_supp_le_lem_98 j mu, map_eq_zero]
  refine ⟨K, inferInstance, inferInstance, mu, ⟨tensorLiouvilleDef_134 0 24 (k 0), (Real.log_le_self (abs_nonneg _)).trans (D.trans (Nat.cast_le.2 ?_)), _,
    Nat.factorial_pos _, core_arithmetic_le_lem_1264 N, fun l => ⟨(s l).1, fun v => (v.norm_embedding_eq _).ge.trans ((s l).2 _)⟩⟩, fun Q q => Iff.trans
      ⟨fun z => ?_, fun z => by_contra fun o => ?_⟩ (t Q)⟩
  · have := (k 3).core_arithmetic_eq_lem_178.mul (((Le.mul (j := 0) (.coreArithmeticDef_56 N) (.coreArithmeticDef_56 N)).pow (k 1)).pow (k 3))
    rw [sq]
    exact tensorLiouvilleDef_134 7 24 (this.mul this)
  · exact ((aeval_rename _ _ _).symm.trans (v (some ⟨Q, Finset.mem_filter.2 ⟨(m Q).2 q, z⟩⟩)) :)
  · obtain ⟨R, rfl⟩ := c' Q (Finset.mem_filter.2 ⟨(m Q).2 q, o⟩)
    have := v none
    simp only [Option.elim_none, map_sub, map_mul, aeval_rename, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one this) z
theorem fin [Field E] [NumberField E] {mu : Λ → E} (s : CoreArithmeticNs930 g mu) (c : card Λ ≤ g) {ρ} (b : Bounded2 g ρ) {a}
    (o : aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a) ≠ 0) (j : E →+* L) {t : τ → L} (z : aeval (Sum.elim t (j ∘ mu)) ρ = 0) : Exceptional (T 9 g) t := by
  obtain ⟨d, -, N, MatrixLinearNs996, n, s⟩ := s
  choose m m0 polynomial_rings_mem_lem_312 finrankDef_12 polynomial_rings_eq_of_matrix_lem_166 using fun l => matrix_linear_eq_of_mvpoly_poly_lem_274 (B := N * N) (s l).1 fun φ => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((s l).2 (.mk φ)) N.cast_nonneg
  have x : ∀ {a j}, a ≤ g → Le j (T 0 g) a := fun h => .coreArithmeticDef_56 (h.trans (core_arithmetic_le_lem_3080 0 g))
  let Y : Option (Option Λ) → MvPolynomial (τ ⊕ Option Λ) ℤ := fun o => o.elim (rename (Sum.map id some) ρ) fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) - 1) fun l => Polynomial.aeval (C (N : ℤ) * X (.inr (some l))) (m l)
  have k : ∀ (Ω : Type) [Field Ω] (t : τ → Ω) (u : Option Λ → Ω), (∀ i, aeval (Sum.elim t u) (Y i) = 0) ↔ aeval (Sum.elim t (u ∘ some)) ρ = 0 ∧
      u none * aeval (u ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) = 1 ∧ ∀ l, Polynomial.aeval (N * u (some l)) (m l) = 0 := fun Ω _ t u => by
    simp only [Option.forall, Y, Option.elim, aeval_rename, Sum.elim_comp_map, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
      ← Polynomial.aeval_algHom_apply, map_natCast]
    rfl
  obtain ⟨μ, p, q, r⟩ := B.rel τ _ _ (g + 1) (T 5 g) Y (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
    rintro (_ | _ | l)
    · exact mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 b _) (core_arithmetic_le_lem_3080 _ _)
    · exact mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (deriv_eq_lem_116 (mvpoly_poly_eq_lem_126 _) (witt_subspace_le_lem_1258 (C.PolynomialRingsNs568.coeff_eq_of_mvpoly_poly_lem_94 b a) _)) mvpoly_poly_eq_lem_1986) (tensorLiouvilleDef_134 2 0 (.add (.add .abelian_heights_le_lem_14 (x le_rfl)) .abelian_heights_le_lem_14))
    show Bounded2 _ (Polynomial.aeval _ _)
    rw [Polynomial.aeval_eq_sum_range]
    refine mvpoly_poly_eq_lem_672 ((matrixLinearDef_486 _ _ ((N * N + 1) * finrank ℚ E + g * (N + 1)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i h => ?_).1 (tensorLiouvilleDef_134 5 0 (.add (.add (.mul (.add
      (.mul (x n) (x n)) .abelian_heights_le_lem_14) (x d)) (.mul (x le_rfl) (.add (x n) .abelian_heights_le_lem_14))) (Finset.card_range _ ▸ .add (x ((finrankDef_12 l).trans d)) .abelian_heights_le_lem_14)))
    rw [smul_eq_C_mul]
    exact deriv_eq_lem_116 (coreArithmeticDef_2754 (polynomial_rings_eq_of_matrix_lem_166 l i)) (mvpoly_poly_eq_lem_672 (C.PolynomialRingsNs568.polynomial_rings_eq_lem_4458 (deriv_eq_lem_116 (coreArithmeticDef_2754 (g := N) Nat.lt_two_pow_self.le) (mvpoly_poly_eq_lem_126 _)) i)
      (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 h).trans ((finrankDef_12 l).trans d))))) fun Ω _ _ t ⟨u, h⟩ i => by
    obtain ⟨h, h', e⟩ := (k Ω t u).1 h
    exact right_ne_zero_of_mul_eq_one h' (mvpoly_poly_tot_deg_exists_lem (propIndicator (ideal_iff_of_mvpoly_poly_lem_4.1 i) fun l => PolynomialRingsNs884.mvpoly_poly_exists_of_ideal_prime_lem MatrixLinearNs996 ⟨_, m0 l, e l⟩) h a)
  refine ⟨μ, p, mvpoly_poly_eq_lem_672 q (linearRecurrenceDef (by omega)), r L t
    ⟨fun o => o.elim (j (aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a)))⁻¹ (j ∘ mu), (k L _ _).2 ⟨z, ?_, fun l => ?_⟩⟩⟩
  · exact (congrArg _ (mvpoly_poly_supp_le_lem_98 j mu _).symm).trans (inv_mul_cancel₀ ((map_ne_zero j).2 o))
  · have := Polynomial.aeval_algHom_apply j.toIntAlgHom (N * mu l) (m l)
    rwa [polynomial_rings_mem_lem_312, map_zero, map_mul, map_natCast] at this

theorem polynomial_rings_eq_lem_4332 : IsPolynomialRingsExistsPred454 := by
  intro L τ κ Λ ι _ _ _ _ _ _ g w S lam F f c b h
  choose W combinatoricsGraphDef_180 z r using fun a => polynomial_rings_prop_of_mvpoly_poly_lem_412 f c (b a)
  obtain ⟨E, _, _, mu, s, p⟩ := PolynomialRingsStruct202 lam (c.trans (core_arithmetic_le_lem_3080 16 g))
  obtain ⟨K, _, _, _, ψ, -⟩ := tac_step_34 L
  have I := ideal_iff_of_mvpoly_poly_lem_4.1 (mvpoly_poly_abs_eq_lem_42 ψ f.1)
  have l : T 31 (T 16 g) ≤ T 48 g := core_arithmetic_le_lem_6424 le_rfl
  replace p : ∀ a i m, aeval (fun l => (lam l : K)) ((sumAlgEquiv ℤ τ Λ ((optionEquivLeft ℤ _ (W a)).coeff i)).coeff m) = 0 ↔ aeval mu _ = 0 :=
    fun a i m => (mvpoly_poly_supp_le_lem_98 (Rat.castHom K) lam _ ▸ map_eq_zero _ :).trans (p _ (C.PolynomialRingsNs568.coeff_eq_of_mvpoly_poly_lem_94 (inj_coeff_le_of_mvpoly_poly_lem (combinatoricsGraphDef_180 a) i) m))
  refine ⟨E, inferInstance, inferInstance, mu, ⟨core_arithmetic_le_lem_1264 (s.1.trans l), s.2.1.trans (Nat.cast_le.2 (core_arithmetic_le_lem_1264 l)), s.2.2.imp fun N n =>
    ⟨n.1, core_arithmetic_le_lem_1264 (n.2.1.trans l), n.2.2⟩⟩, fun Ω _ j x e => ⟨fun a => witt_subspace_exists_lem_2 (fun Ω _ φ j => ?_) j e, fun o => ?_⟩⟩
  all_goals have := charZero_of_injective_ringHom j.injective
  · obtain ⟨k, q⟩ := prod_eq_lem_2 fun c e => (r (some a) K c _ lam I ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 _ _ _).symm.trans ((Polynomial.eval_map _ _).symm.trans e))).2
      ((h _).2 (Option.some_ne_none a))
    refine mvpoly_poly_eq_zero_of_coeff_lem_2 (fun i => Iff.trans ?_ (q i)) ((Polynomial.eval_map _ _).trans ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 _ _ _).trans ((matrix_linear_eq_lem_9956 _ _ _ _ _).symm.trans (z _ Ω φ _))))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨N, MatrixLinearNs996, -, n⟩ := s.2.2
    exact ⟨fun u => co fun m => (p _ i m).2 ((map_eq_zero j).1 ((mvpoly_poly_supp_le_lem_98 j _ _).trans (mvpoly_poly_tot_deg_exists_lem (propIndicator (ideal_iff_of_mvpoly_poly_lem_4.1 (mvpoly_poly_abs_eq_lem_42 φ f.1)) fun l =>
      (PolynomialRingsNs884.mvpoly_poly_exists_of_ideal_prime_lem MatrixLinearNs996 (n l).1.isAlgebraic).algHom j.toIntAlgHom) u m))), fun u => co fun m => (mvpoly_poly_supp_le_lem_98 j _ _).symm.trans ((map_eq_zero j).2 ((p _ i m).1
        (mvpoly_poly_tot_deg_exists_lem (propIndicator I fun l => mvpoly_poly_inj_eq_lem_2 _) u m)))⟩
  · obtain ⟨m, q⟩ := not_forall.1 fun u => (h none).1 ((r none K 0 _ lam I ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 _ _ _).symm.trans ((Polynomial.eval₂_at_zero _).trans
      (co fun m => (p none 0 m).2 (u m))))).1 rfl) rfl
    have v := witt_subspace_exists_lem_2 (fun Ω _ φ j => z none Ω φ (j ∘ mu)) j e
    rw [matrix_linear_eq_lem_9956, o, ← polynomial_rings_eq_of_mvpoly_poly_lem_1084, Polynomial.eval₂_at_zero] at v
    exact polynomial_rings_le_lem_1924 (fin s (c.trans ((core_arithmetic_le_lem_3080 16 g).trans (core_arithmetic_le_lem_3080 _ _))) (mvpoly_poly_eq_lem_672 (inj_coeff_le_of_mvpoly_poly_lem (combinatoricsGraphDef_180 none) 0) (core_arithmetic_le_lem_3080 _ _)) q j v) (core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 l))
end MatrixLinearNs2554.PolynomialRingsNs884
