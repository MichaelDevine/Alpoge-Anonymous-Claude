import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.BMvpolyPolyStruct108Part2
import Proofs.PolynomialRings.ZPolynomialRingsNs410
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PolynomialRingsNs1172.B
open MvPolynomial MatrixLinearNs360.EffectiveForm MatrixLinearNs360.PolynomialRingsNs86 Z Set
open Fintype (card)
namespace Z
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem mvpoly_poly_eq_lem_672 (h : Bounded2 g P) (l : g ≤ g' := by omega) : Bounded2 g' P := (matrixLinearDef_486 σ σ g g' P P).1 l h
theorem mvpoly_poly_eq_lem_126 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ 0 0 0 0).2.2.1 i
theorem coreArithmeticDef_2754 {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ g 0 0 0).2.2.2.1 m h
theorem matrix_linear_eq_lem_4104 : Bounded2 g (0 : MvPolynomial σ ℤ) := (matrixLinearDef_486 σ σ g 0 0 0).2.1
theorem mvpoly_poly_eq_lem_1986 : Bounded2 g (1 : MvPolynomial σ ℤ) := coreArithmeticDef_2754 Nat.one_le_two_pow
theorem polynomial_rings_eq_lem_468 (h : Bounded2 g P) (h' : Bounded2 g Q) : Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]; exact (matrixLinearDef_486 σ σ g 0 P _).2.2.2.2.2.1 h ((matrixLinearDef_486 σ σ g 0 Q 0).2.2.2.2.1 h')
theorem deriv_eq_lem_116 (h : Bounded2 g P) (h' : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := (matrixLinearDef_486 σ σ g g' P Q).2.2.2.2.2.2.1 h h'
theorem witt_subspace_le_lem_1258 (h : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) := (matrixLinearDef_486 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 h f
theorem inj_coeff_le_of_mvpoly_poly_lem {R : MvPolynomial (Option σ) ℤ} (h : Bounded2 g R) (j) : Bounded2 g ((optionEquivLeft ℤ σ R).coeff j) :=
  ((matrixLinearDef_486 σ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 j
variable {A : Type} [CommRing A] {t : τ → A}
theorem IsSumPrimeExistsPred2 {f : σ → τ} (i : f.Injective) (h : Exceptional g (t ∘ f)) (l : g ≤ g') : Exceptional g' t :=
  let ⟨H, a, b, c⟩ := h; ⟨_, (map_ne_zero_iff _ (rename_injective f i)).2 a, mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 b f), (aeval_rename _ _ _).trans c⟩
theorem polynomial_rings_le_lem_1924 (h : Exceptional g t) (l : g ≤ g') : Exceptional g' t := let ⟨H, a, b, c⟩ := h; ⟨H, a, mvpoly_poly_eq_lem_672 b, c⟩
theorem polynomial_rings_le_lem_126 (i : τ) [Nontrivial A] (l : 1 ≤ g) : QuotOfSize g t (t i) := ⟨X i, 1, mvpoly_poly_eq_lem_672 (mvpoly_poly_eq_lem_126 i), mvpoly_poly_eq_lem_1986, by simp, by simp⟩
theorem polynomial_rings_eq_lem_1380 (f : σ → τ) {a} (h : QuotOfSize g (t ∘ f) a) (l : g ≤ g') : QuotOfSize g' t a :=
  let ⟨p, q, a, b, c, d⟩ := h
  ⟨_, _, mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 a f), mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 b f), by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩
end Z

theorem rel : MvpolyPolyStruct108 := by
  intro γ ι κ _ _ M g Y hM hY h
  obtain ⟨Ω₀, _, _, _, c₀, i⟩ := gen γ
  obtain ⟨μ, R, b, n, r, k⟩ := inj_exists_of_matrix_lem γ ι κ Ω₀ M g Y c₀ hM hY
  refine ⟨μ, fun e => n (by rw [e, map_zero]), mvpoly_poly_eq_lem_672 b, ?_⟩
  rintro Ω _ _ c ⟨y, s⟩
  by_contra o
  obtain ⟨Ω', _, _, _, φ, -⟩ := tac_step_34 Ω
  refine h Ω₀ c₀ ((k Ω' (φ ∘ c) ?_ fun q m => ?_).1 ⟨φ ∘ y, fun l => ?_⟩) (ideal_iff_of_mvpoly_poly_lem_4.2 i)
  · rwa [← mvpoly_poly_supp_le_lem_98, map_ne_zero]
  · rw [algebraicIndependent_iff.1 i q (r q m).2, map_zero]
  · rw [← Sum.comp_elim, ← mvpoly_poly_supp_le_lem_98, s, map_zero]

variable {L τ κ σ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype σ] {g k M : ℕ} {y : τ → L} {w : κ → L} {u : σ → L}
theorem ConvexMeasureNs1988.ideal_mem_of_mvpoly_poly_lem (F : ConvexMeasureNs1988 g y w) (q : ∀ i, QuotOfSize k (Sum.elim y w) (u i)) (mvpoly_poly_eq_zero_of_prime_val_lem : g ≤ k) (c : card τ < card σ)
    (hM : card τ + card κ + (card κ + card σ) ≤ M) : Exceptional (matrixLinearDef_702 M (k + 2)) u := by
  choose H H0 CoreArithmeticNs2000 MatrixLinearNs2648 using F.2.2
  choose a b ha hb n using q
  obtain ⟨μ, o, m, h⟩ := rel σ _ _ M (k + 2) (matrix_linear_ne_zero_lem_22 H a b) (by simpa only [Fintype.card_sum] using hM) (by
    rintro ((l | l) | i | i)
    · exact mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 (CoreArithmeticNs2000 l) _)
    · exact mvpoly_poly_eq_lem_672 (polynomial_rings_eq_lem_468 (deriv_eq_lem_116 (witt_subspace_le_lem_1258 (inj_coeff_le_of_mvpoly_poly_lem (CoreArithmeticNs2000 l) _) _) (mvpoly_poly_eq_lem_126 _)) mvpoly_poly_eq_lem_1986)
    · exact polynomial_rings_eq_lem_468 (deriv_eq_lem_116 (witt_subspace_le_lem_1258 (hb i) _) (mvpoly_poly_eq_lem_126 _)) (mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 (ha i) _))
    · exact polynomial_rings_eq_lem_468 (deriv_eq_lem_116 (witt_subspace_le_lem_1258 (hb i) _) (mvpoly_poly_eq_lem_126 _)) mvpoly_poly_eq_lem_1986)
    fun Ω _ _ c' s i => c.not_ge (by simpa only [Nat.card_eq_fintype_card] using card_le_lem_486 s i)
  exact ⟨μ, o, m, h L u (polynomial_rings_iff_lem_526.2 ⟨y, w, fun l => ⟨MatrixLinearNs2648 l, lead F.1 (H0 l)⟩, n⟩)⟩
theorem ConvexMeasureNs1988.matrix_linear_eq_of_finrank_lem (F : ConvexMeasureNs1988 g y w) (q : ∀ i, QuotOfSize k w (u i)) (mvpoly_poly_eq_zero_of_prime_val_lem : g < k) (c : card σ ≤ g) (h : ¬ AlgebraicIndependent ℤ u) :
    Exceptional (matrixLinearDef_702 (3 * g) (k + 2)) u := by
  classical
  obtain ⟨T, i, n⟩ := card_lt_lem_36 (ideal_iff_of_mvpoly_poly_lem_4.1 F.1) h
  have := F.2.1
  have : card T ≤ card τ := Fintype.card_le_of_injective _ Subtype.val_injective
  obtain ⟨μ, o, b, e⟩ := F.ideal_mem_of_mvpoly_poly_lem (u := Sum.elim (fun t : T => y t) u) (M := 3 * g) (by
    rintro (t | l)
    exacts [polynomial_rings_le_lem_126 (t := Sum.elim y w) (.inl t) (by omega), polynomial_rings_eq_lem_1380 (t := Sum.elim y w) .inr (q l) le_rfl]) mvpoly_poly_eq_zero_of_prime_val_lem.le
    (by simpa only [Nat.card_eq_fintype_card] using n) (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, m⟩ := ne_zero_iff.1 ((map_ne_zero_iff _ (sumAlgEquiv ℤ T σ).injective).2 o)
  exact ⟨_, m, (matrixLinearDef_486 T σ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ b a, mvpoly_poly_tot_deg_exists_lem i e a⟩

theorem mvpoly_poly_exists_of_ideal_prime_lem : ArtinGaloisStruct436 := by
  intro L τ κ _ _ _ _ g y w a F q
  have := F.2.1
  refine polynomial_rings_le_lem_1924 (F.ideal_mem_of_mvpoly_poly_lem (u := fun o : Option τ => o.elim a y) (k := g + 1) (M := 2 * g + 1) ?_ (by omega) (by simp) (by rw [Fintype.card_option]; omega)) ?_
  · rintro (_ | t)
    exacts [polynomial_rings_eq_lem_1380 (t := Sum.elim y w) .inr q (by omega), polynomial_rings_le_lem_126 (t := Sum.elim y w) (.inl t) (by omega)]
  · have x : ∀ {j}, Le j (T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
    unfold matrixLinearDef_702
    exact tensorLiouvilleDef_134 8 0 (.pow (.add (.add (.add (.add x .abelian_heights_le_lem_14) .abelian_heights_le_lem_14) (.add (.mul .abelian_heights_le_lem_14 x) .abelian_heights_le_lem_14)) .abelian_heights_le_lem_14)
      (.mul .abelian_heights_le_lem_14 (.pow (.add (.add (.mul .abelian_heights_le_lem_14 x) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14)))

end PolynomialRingsNs1172.B
