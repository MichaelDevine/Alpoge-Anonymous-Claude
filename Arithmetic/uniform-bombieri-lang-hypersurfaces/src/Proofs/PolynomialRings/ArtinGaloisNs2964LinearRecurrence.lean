import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.ArtinGaloisNs2964ArtinGaloisLe
import Proofs.PolynomialRings.BMvpolyPolyEqPart3
set_option autoImplicit false

namespace ArtinGaloisNs2964
open MvPolynomial MatrixLinearNs360.EffectiveForm MatrixLinearNs360.PolynomialRingsNs86 PolynomialRingsNs1172 PolynomialRingsNs1172.B.Z
open Fintype (card)
namespace WittSubspaceNs1056
theorem linearRecurrenceDef {j R M k : ℕ} (hM : Le j R M) (hk : Le j R k) : Le (j + 4 + 2) R (matrixLinearDef_702 M k) := by
  unfold matrixLinearDef_702
  exact .pow (Le.mono (.add (.add hk hM) .abelian_heights_le_lem_14) (by omega)) (.mul .abelian_heights_le_lem_14 (.pow (.add hM .abelian_heights_le_lem_14) .abelian_heights_le_lem_14))
theorem mvpoly_poly_card_le_lem_66 {σ : Type} (a b : σ) : Bounded2 1 (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩
  · simp only [coeff_sub, X, coeff_monomial]
    split_ifs <;> simp
  · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
theorem polynomial_rings_eq_lem_3498 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {t : σ → A} (h : Exceptional g t) : Exceptional g (φ ∘ t) :=
  let ⟨H, a, b, c⟩ := h; ⟨H, a, b, (mvpoly_poly_supp_le_lem_98 φ t H).symm.trans (by rw [c, map_zero])⟩

variable {L τ κ : Type} [Field L] [CharZero L]
noncomputable def IsMatrixSumEqPred2 (H : κ → MvPolynomial (Option τ) ℤ) (R : MvPolynomial (Option κ) ℤ) (j : ℕ) :
    Option κ ⊕ Option κ → MvPolynomial (Option τ ⊕ κ ⊕ Option κ) ℤ
  | .inl (some l) => rename (fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) (H l)
  | .inl none => rename (fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) R
  | .inr (some l) => rename (.inl ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (some l))) - 1
  | .inr none => rename (.inr ∘ .inl) ((optionEquivLeft ℤ κ R).coeff j) * X (.inr (.inr none)) - 1
variable {H : κ → MvPolynomial (Option τ) ℤ} {R : MvPolynomial (Option κ) ℤ} {j : ℕ}
omit [CharZero L] in
theorem polynomial_rings_iff_lem_344 {c : Option τ → L} : (∃ z, ∀ i, aeval (Sum.elim c z) (IsMatrixSumEqPred2 H R j i) = 0) ↔ ∃ w : κ → L,
    (∀ l, aeval (fun o : Option τ => o.elim (w l) (c ∘ some)) (H l) = 0 ∧ aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      aeval (fun o : Option κ => o.elim (c none) w) R = 0 ∧ aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 := by
  have E : ∀ (z : κ ⊕ Option κ → L) l, (Sum.elim c z ∘ fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) =
    fun o => o.elim (z (.inl l)) (c ∘ some) := fun z l => funext (by rintro (_ | _) <;> rfl)
  have E' : ∀ z : κ ⊕ Option κ → L, (Sum.elim c z ∘ fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) =
    fun o => o.elim (c none) (z ∘ .inl) := fun z => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, Option.forall, IsMatrixSumEqPred2, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E, E']
  exact ⟨fun ⟨z, s⟩ => ⟨z ∘ .inl, fun l => ⟨s.1.2 l, left_ne_zero_of_mul_eq_one (s.2.2 l)⟩, s.1.1, left_ne_zero_of_mul_eq_one s.2.1⟩,
    fun ⟨w, p, q⟩ => ⟨Sum.elim w fun o => o.elim (aeval w ((optionEquivLeft ℤ κ R).coeff j))⁻¹
      fun l => (aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹, ⟨q.1, fun l => (p l).1⟩, mul_inv_cancel₀ q.2,
        fun l => mul_inv_cancel₀ (p l).2⟩⟩
theorem matrix_linear_exists_of_poly_lem [Fintype τ] [Fintype κ] {y : τ → L} {w : κ → L} {a : L} {k M : ℕ} (i : AlgebraicIndependent ℚ y) (h : ∀ l, AlgOfSize k y (w l))
    (b : Bounded2 k R) (e : aeval (fun o : Option κ => o.elim a w) R = 0) (n : aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0)
    (hM : card κ + (card κ + 1) ≤ M) : AlgOfSize (matrixLinearDef_702 M (k + 2)) y a := by
  choose H H0 CoreArithmeticNs2000 MatrixLinearNs2648 using h
  obtain ⟨μ, o, m, h⟩ := B.rel (Option τ) _ _ M (k + 2) (IsMatrixSumEqPred2 H R j) (by simpa only [Fintype.card_sum, Fintype.card_option] using hM) (by
    rintro ((_ | l) | (_ | l))
    · exact mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 b _)
    · exact mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 (CoreArithmeticNs2000 l) _)
    · exact polynomial_rings_eq_lem_468 (deriv_eq_lem_116 (witt_subspace_le_lem_1258 (inj_coeff_le_of_mvpoly_poly_lem b _) _) (mvpoly_poly_eq_lem_126 _)) mvpoly_poly_eq_lem_1986
    · exact polynomial_rings_eq_lem_468 (deriv_eq_lem_116 (witt_subspace_le_lem_1258 (inj_coeff_le_of_mvpoly_poly_lem (CoreArithmeticNs2000 l) _) _) (mvpoly_poly_eq_lem_126 _)) mvpoly_poly_eq_lem_1986)
    fun Ω _ _ c s i => by
      obtain ⟨w, p, q, r⟩ := polynomial_rings_iff_lem_344.1 s
      have := card_le_of_mvpoly_poly_lem_20 (u := c ∘ some) (ideal_iff_of_mvpoly_poly_lem_4.1 i) (by
        rintro (_ | t)
        exacts [mvpoly_poly_eq_lem_722 (by rintro _ ⟨l, rfl⟩; exact polynomial_rings_prop_of_mvpoly_poly_lem_120 (p l).1 (p l).2) (polynomial_rings_prop_of_mvpoly_poly_lem_120 q r), mvpoly_poly_eq_lem_806 ⟨t, rfl⟩])
      simp at this
  exact ⟨μ, o, m, h L _ (polynomial_rings_iff_lem_344.2 ⟨w, fun l => ⟨MatrixLinearNs2648 l, lead i (H0 l)⟩, e, n⟩)⟩
end WittSubspaceNs1056

theorem mvpoly_poly_exists_of_ideal_prime_lem : ArtinGaloisStruct436 := fun L τ κ _ _ _ _ g y w i val_exists_lem_152 h_eq_hyp_3782 h => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ArtinGaloisNs2408.AlgebraicNumbers L).injective
  have : Algebra.IsAlgebraic ℤ ArtinGaloisNs2408.AlgebraicNumbers := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 (AlgebraicClosure.isAlgebraic ℚ)
  have deriv_norm_integral_le_lem_2 : ∀ {σ : Type} {u : σ → L}, AlgebraicIndependent ArtinGaloisNs2408.AlgebraicNumbers u → AlgebraicIndependent ℚ u := fun i =>
    ideal_iff_of_mvpoly_poly_lem_4.2 (i.restrictScalars (algebraMap ℤ ArtinGaloisNs2408.AlgebraicNumbers).injective_int)
  have x : ∀ {j}, Le j (T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  have core_arithmetic_le_lem_5916 : Le 3 (T 0 g) (2 * g + 1 + 2) := .add (.add (.mul .abelian_heights_le_lem_14 x) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14
  have F : B.ConvexMeasureNs1988 (2 * g) y w := ⟨deriv_norm_integral_le_lem_2 i, by omega, fun l => polynomial_rings_le_lem_1924 (h l).2 (by omega)⟩
  have IsMvpolyPolyCoeffNeZeroPred : ∀ (R : MvPolynomial (Option κ) ℤ) (a : L) (j : ℕ), Bounded2 (2 * g + 1) R → aeval (fun o : Option κ => o.elim a w) R = 0 →
      aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 → MatrixLinearNs466 y (T 20 g) a := fun R a j b e n =>
    ⟨val_exists_lem_152.trans (core_arithmetic_le_lem_3080 _ _), polynomial_rings_le_lem_1924 (WittSubspaceNs1056.matrix_linear_exists_of_poly_lem (M := 2 * g + 1) (deriv_norm_integral_le_lem_2 i) (fun l => polynomial_rings_le_lem_1924 (h l).2 (by omega)) b e n (by omega))
      (tensorLiouvilleDef_134 (3 + 4 + 2) 0 (WittSubspaceNs1056.linearRecurrenceDef (core_arithmetic_le_lem_5916.core_arithmetic_le_lem_78 (by omega)) core_arithmetic_le_lem_5916))⟩
  refine ⟨fun P a b n e => ?_, fun a q => ⟨val_exists_lem_152.trans (core_arithmetic_le_lem_3080 _ _), polynomial_rings_le_lem_1924 (B.mvpoly_poly_exists_of_ideal_prime_lem L τ κ _ y w a F (polynomial_rings_eq_lem_1380 (t := w) id q (by omega)))
      (tensorLiouvilleDef_134 (8 + (3 + 1)) 0 (Le.T 8 (core_arithmetic_le_lem_5916.core_arithmetic_le_lem_78 (by omega))))⟩,
    fun a IsSumEqZeroPred24 ⟨_, H, H0, b, e⟩ => IsMvpolyPolyCoeffNeZeroPred H a (optionEquivLeft ℤ κ H).natDegree (mvpoly_poly_eq_lem_672 b) e (lead (deriv_norm_integral_le_lem_2 IsSumEqZeroPred24) H0),
    fun n => polynomial_rings_le_lem_1924 (F.matrix_linear_eq_of_finrank_lem (u := w) (k := 2 * g + 1) (fun l => polynomial_rings_le_lem_126 l (by omega)) (by omega) (by omega) fun i => n (i.extendScalars ArtinGaloisNs2408.AlgebraicNumbers))
      (tensorLiouvilleDef_134 (3 + 4 + 2) 0 (WittSubspaceNs1056.linearRecurrenceDef (.mul .abelian_heights_le_lem_14 (.mul .abelian_heights_le_lem_14 x)) core_arithmetic_le_lem_5916)),
    fun g1 t => ⟨val_exists_lem_152, X none - X (some t), sub_ne_zero.2 (X_injective.ne nofun), mvpoly_poly_eq_lem_672 (WittSubspaceNs1056.mvpoly_poly_card_le_lem_66 _ _), by simp⟩,
    fun c e => ⟨val_exists_lem_152, IsSumPrimeExistsPred2 (f := fun _ : Unit => none) (fun _ _ _ => rfl) (WittSubspaceNs1056.polynomial_rings_eq_lem_3498 (algebraMap ArtinGaloisNs2408.AlgebraicNumbers L) e) le_rfl⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, aeval w (P.coeff j) ≠ 0 := not_forall.1 fun z => n (Polynomial.ext fun j => by rw [Polynomial.coeff_map]; exact z j)
  obtain ⟨R, rfl⟩ := (optionEquivLeft ℤ κ).surjective P
  exact IsMvpolyPolyCoeffNeZeroPred R a j ((matrixLinearDef_486 κ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R b) ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 a w R).symm.trans e) hj
end ArtinGaloisNs2964
