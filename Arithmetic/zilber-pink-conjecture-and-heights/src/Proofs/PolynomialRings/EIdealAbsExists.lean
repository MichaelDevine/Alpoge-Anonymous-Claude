import Proofs.PolynomialRings.HComplexAnalytic104
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.PolynomialRings.ComplexAnalyticNs108CoreArithmeticNs226

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : CoreArithmeticNs30 C m} {x : IsPolynomialRingsEqPred490 D.n ℝ} {c₀ : Fin (C.r 3)} {g : CoreArithmeticNs1034}
  {Λ : CoreArithmeticNs428 C ζ m₀ l Y'} {R : CoreArithmeticInjNs2 D g}

theorem IsIdealAbsExistsPred (C : D.LinearRecurrenceNs6) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1
theorem polynomial_rings_ne_zero_lem_158 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (h : x ∈ D.X) : arithmeticAction γ.1 x ∈ D.X := WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((L.card_abs_eq_lem_4 D 3).1 _).1 γ.2).1 h
theorem core_arithmetic_eq_lem_21138 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) :
    C.θ 3 (arithmeticAction γ.1 x) c₀ ≠ 0 ∧ linear_recurrence_le_lem (C.θ 3) c₀ (arithmeticAction γ.1 x) = linear_recurrence_le_lem (C.θ 3) c₀ x := by
  obtain ⟨s, s0, e⟩ := ((IsIdealAbsExistsPred C).sep x h _ (polynomial_rings_ne_zero_lem_158 γ h)).2 ⟨γ, γ.2, rfl⟩
  exact ⟨e ▸ mul_ne_zero s0 h0, funext fun c => by rw [linear_recurrence_le_lem, e]; exact mul_div_mul_left _ _ s0⟩
theorem matrix_linear_eq_lem_7162 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : x ∈ D.X) (h' : y ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) (h1 : C.θ 3 y c₀ ≠ 0)
    (e : linear_recurrence_le_lem (C.θ 3) c₀ x = linear_recurrence_le_lem (C.θ 3) c₀ y) : ∃ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, y = arithmeticAction γ.1 x :=
  let ⟨γ, a, b⟩ := ((IsIdealAbsExistsPred C).sep x h y h').1 ⟨_, div_ne_zero h1 h0, funext fun c =>
    ((div_eq_iff h1).1 (congrFun e c).symm).trans (by rw [linear_recurrence_le_lem, Pi.smul_apply, smul_eq_mul]; ring)⟩
  ⟨⟨γ, a⟩, b⟩
theorem val_iff_lem_426 (γ : D.core_arithmetic_eq_of_matrix_lem_476 3) (h : x ∈ D.X) (h0 : C.θ 3 x c₀ ≠ 0) : Λ.U c₀ (arithmeticAction γ.1 x) = Λ.absDef_436 (Λ.ι γ)⁻¹ (Λ.U c₀ x) :=
  funext fun a => (div_eq_div_iff (pow_ne_zero _ (core_arithmetic_eq_lem_21138 γ h h0).1) (pow_ne_zero _ h0)).2 (by
    simpa using Λ.polynomial_rings_eq_lem_5700 γ x h a.1 ((Λ.ι γ)⁻¹.1 a.2) c₀)

theorem norm_lt_of_prime_lem {E F : Type} [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) :
    (∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧ ∀ U : Bool → Λ.A → E,
      (∀ g, MatrixLinearNs100 Λ U (O.comap ι) g ↔ MatrixLinearNs100 Λ (fun j => ι ∘ U j) O g) ∧
      ∀ v v' (ξ : Fin m → E) t, CoreArithmeticNs170 Λ v v' ξ U (O.comap ι) t ↔ CoreArithmeticNs170 Λ v v' (ι ∘ ξ) (fun j => ι ∘ U j) O t := by
  have linear_recurrence_eq_lem_486 : ∀ z, (O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1 := fun z => (Valuation.isEquiv_of_val_le_one
    (v' := O.valuation.comap ι) fun x => ((O.comap ι).valuation_le_one_iff x).trans
      (O.valuation_le_one_iff (ι x)).symm).lt_one_iff_lt_one
  have linear_recurrence_eq_lem_500 : ∀ (U : Bool → Λ.A → E) g, MatrixLinearNs100 Λ U (O.comap ι) g ↔ MatrixLinearNs100 Λ (fun j => ι ∘ U j) O g := fun U g =>
    forall_congr' fun a => (linear_recurrence_eq_lem_486 _).trans (by rw [map_sub]; rfl)
  refine ⟨linear_recurrence_eq_lem_486, fun U => ⟨linear_recurrence_eq_lem_500 U, fun v v' ξ t => ?_⟩⟩
  have linear_recurrence_eq_lem_320 : ∀ (W : Λ.A → E) (P : MvPolynomial _ ℤ), aeval (Sum.elim (ι ∘ ξ) (ι ∘ W)) P = ι (aeval (Sum.elim ξ W) P) :=
    fun W P => by rw [← Sum.comp_elim]; exact (comp_aeval_apply _ ι.toIntAlgHom P).symm
  cases t
  · refine forall_congr' fun g => imp_congr_left (forall₂_congr fun P Q => ?_)
    rw [show Λ.absDef_436 g (ι ∘ U false) = ι ∘ Λ.absDef_436 g (U false) from rfl]
    simp only [linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_486, ← map_div₀, ← map_sub, map_eq_zero, ValuationSubring.mem_comap]
  exact exists_congr fun g => and_congr_left' (linear_recurrence_eq_lem_500 U g)

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (MatrixLinearNs1090 g n m)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (h : CoreArithmeticNs1474 I ζ T ξ Y J R S Γ) {p : MatrixLinearNs1090 g n m}
include h
theorem polynomial_rings_le_lem_140 {Z : ℕ} (l : Y ≤ Z) : CoreArithmeticNs1474 I ζ T ξ Z J R S Γ :=
  have e : (Y : ℝ) ≤ Z := Nat.cast_le.2 l
  { h with
    nd := ⟨h.nd.1, ⟨h.nd.2.1.1.trans e, h.nd.2.1.2.trans (Real.exp_le_exp.2 e)⟩, h.nd.2.2.trans l⟩
    polynomial_rings_iff_lem_290 := ⟨h.polynomial_rings_iff_lem_290.1, h.polynomial_rings_iff_lem_290.2.1, fun w => (h.polynomial_rings_iff_lem_290.2.2.1 w).imp fun _ => And.imp_left (·.trans e), h.polynomial_rings_iff_lem_290.2.2.2⟩ }
theorem polynomial_rings_mem_lem_94 (a : p ∈ S) : p.2.1 ∈ g.X := (h.polynomial_rings_iff_lem_290.1.mem p a).2 1 Γ.one_mem
theorem polynomial_rings_eq_lem_7112 (a : p ∈ S) (γ : IsMultiplicativeSpectrumPoint g) (j : Bool) :
    Λ.U I.c₀ (R.pt j (complexAnalyticDef_36 γ p.2.1)) = Λ.absDef_436 (Λ.ι (R.ρ j γ))⁻¹ (Λ.U I.c₀ (R.pt j p.2.1)) := by
  rw [(R.mem j _ (polynomial_rings_mem_lem_94 h a)).2]
  exact val_iff_lem_426 _ ((h.matrix_linear_nonempty_lem_12 p a).1.2 j).1 ((h.matrix_linear_nonempty_lem_12 p a).1.2 j).2.1

end PureShimura.H.E
