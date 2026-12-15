import Proofs.MatrixLinear.MatrixLinearNs2412PolynomialRingsNs1660
import Proofs.ArtinGalois.MatrixLinearNs718Move
import Proofs.PolynomialRings.NPolynomialRingsEq
import Proofs.MatrixLinear.NMatrixLinearMem
import Proofs.ArtinGalois.MatrixLinearNs718SumProdMem
import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyNe
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718.N.K
open MvPolynomial IntermediateField Set Function Submodule ArtinGaloisNs3042 Filter
noncomputable section
variable {Ω R σ : Type} [Field Ω] [Field R] [Algebra Ω R]
section
variable [Fintype σ] {x : σ → R} {O : ValuationSubring R}
theorem val_iff_lem_244 (O : ValuationSubring R) {a b : R} (h : b ≠ 0) : O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))]
theorem val_le_lem_44 (i : σ) : O.valuation (x i) ≤ valDef_34 O x := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem val_le_lem_144 {c} (h : ∀ i, O.valuation (x i) ≤ c) : valDef_34 O x ≤ c := Finset.sup_le fun i _ => h i
theorem val_le_lem_2 (o : Over Ω O) {n : ℕ} {g : R} (h : g ∈ span Ω (range x) ^ n) : O.valuation g ≤ valDef_34 O x ^ n := by
  have c := fun r => (O.valuation_le_one_iff _).2 (o r)
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (c r).trans_eq (pow_zero _).symm
  | add _ _ _ _ _ u v => exact O.valuation.map_add_le u v
  | mem_mul a m _ _ _ u =>
    rw [map_mul, pow_succ']
    refine mul_le_mul' ?_ u
    induction m using span_induction with
    | mem a m => obtain ⟨i, rfl⟩ := m; exact val_le_lem_44 i
    | zero => exact (map_zero _).trans_le zero_le'
    | add _ _ _ _ u v => exact O.valuation.map_add_le u v
    | smul r _ _ u => rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_one_of_le (c r) u
theorem _root_.MatrixLinearNs2160.MatrixLinearNs718.N.PolynomialRingsNs1072.polynomial_rings_le_of_mvpoly_poly_lem_146 {I : Ideal (MvPolynomial σ Ω)} {κ : ℕ} {ℓ : Fin (κ + 1) → MvPolynomial σ Ω} (h : PolynomialRingsNs1072 I ℓ) (n : MatrixLinearNs1202 I ℓ x) (o : Over Ω O) :
    valDef_34 O x ≤ valDef_34 O fun a => aeval x (ℓ a) := by
  obtain ⟨a, -, m⟩ := Finset.exists_max_image Finset.univ (fun a => O.valuation (aeval x (ℓ a))) Finset.univ_nonempty
  have z : aeval x (ℓ a) ≠ 0 := fun z => by simpa [z, n.2] using m 0 (Finset.mem_univ _)
  let := ((algebraMap Ω R).codRestrict O o).toAlgebra
  have : IsScalarTower Ω O R := .of_algebraMap_eq fun _ => rfl
  refine val_le_lem_144 fun j => le_trans ((val_iff_lem_244 O z).2 ?_) (val_le_lem_44 (x := fun a => aeval x (ℓ a)) a)
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.int O (h.smul n.1 (aeval x (ℓ a))⁻¹) (fun b =>
    ⟨⟨_, (val_iff_lem_244 O z).1 (m b (Finset.mem_univ b))⟩, by rw [h.matrix_linear_prop_of_mvpoly_poly_lem_16]; exact div_eq_inv_mul _ _⟩) j)
  rw [div_eq_inv_mul]
  exact (congrArg (· ∈ O) e).mp c.2
end
theorem polynomial_rings_eq_lem_1814 (w : σ → R) (i : σ) : IsAlgebraic (Algebra.adjoin Ω (range w)) (w i) :=
  isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin Ω (range w))
theorem polynomial_rings_eq_lem_2546 {α β : Type} (w : α → β) : range (uncurry fun _ : Fin 1 => w) = range w :=
  Set.ext fun _ => ⟨fun ⟨p, e⟩ => ⟨p.2, e⟩, fun ⟨p, e⟩ => ⟨(0, p), e⟩⟩
class PolynomialRingsNs1660 (K : Type) [Field K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
def PolynomialRingsStruct36 : Prop := ∀ (E L σ : Type) [Field E] [PolynomialRingsNs1660 E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), MatrixLinearNs718 (k := ℚ) Z D₀ → SchemesCurvesNs954 ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, ArtinGaloisNs1114 ℚ O u → IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∃ u' i D', MatrixLinearNs718 (k := ℚ) u' D' ∧ MatrixLinearNs718.CoreArithmeticNs1746 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (matrix_linear_eq_lem_128 D' Z * u' i) * IsInfPlaceFinPlaceExistsPred4 D u)
theorem polynomial_rings_eq_lem_5700 : PolynomialRingsStruct36 := by
  intro E L σ _ polynomial_rings_eq_lem_3886 _ _ _ _ _ ψ Z D₀ n D y IsConvexMeasureExistsPred82 cr hy
  let _ := ψ.toAlgebra
  have := IsConvexMeasureExistsPred82.fin
  have matrix_linear_mem_lem_432 : IsTranscendenceBasis ℚ Z := IsConvexMeasureExistsPred82.ind.isTranscendenceBasis_iff_isAlgebraic.2
    (IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance)
  obtain ⟨al, e, j, ideal_zmod_eventually_lem, hj⟩ := MatrixLinearNs428.prime_val_lt_lem_2 matrix_linear_mem_lem_432 IsConvexMeasureExistsPred82.dual cr.tb cr.dual hy
  refine ⟨j, ideal_zmod_eventually_lem, fun O u ⟨hk, u0, ht, hw⟩ => ?_⟩
  have core_arithmetic_eq_lem_19620 := MatrixLinearNs428.matrix_linear_prop_of_mvpoly_poly_lem_76 cr.tb u0 ht hw
  obtain ⟨u', h_step_hyp_42406, h1, h2, pr⟩ := MatrixLinearNs428.IsCoreArithmeticExistsPred22 matrix_linear_mem_lem_432 e hk u0 ht hw
  obtain ⟨D', hD'⟩ := (polynomial_rings_eq_lem_3638 E σ u' polynomial_rings_eq_lem_3886.fg h_step_hyp_42406).1
  refine ⟨MatrixLinearNs428.matrix_det_exists_lem_18 core_arithmetic_eq_lem_19620 cr.dual, u', e 0, D', hD', ⟨fun c => ?_, h1, h2⟩, (congrArg O.valuation hj).trans_le
    (MatrixLinearNs428.matrix_linear_prop_of_mvpoly_poly_lem_14 core_arithmetic_eq_lem_19620 hk u0 ht hw (fun N K h c hc => ?_) e h_step_hyp_42406 hD'.dual pr)⟩
  · have := hk c
    rw [ValuationSubring.mem_comap]
    simpa using this
  · exact Val.core_arithmetic_prop_of_prime_lem_8 (D := D) (fun m => by simpa using hk (m : ℚ)⁻¹) (K := K) (fun a => h a a.2) hc

theorem polynomial_rings_eq_lem_3886 [PolynomialRingsNs1660 Ω] [Finite σ] {w : σ → R} (t : adjoin Ω (range w) = ⊤) : PolynomialRingsNs1660 R :=
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Ω R).injective
  { fg := by
      have := fg_top_iff.1 (PolynomialRingsNs1660.fg (K := Ω))
      have := fg_top_iff.1 (t ▸ IntermediateField.fg_adjoin_of_finite (F := Ω) (finite_range w))
      exact fg_top_iff.2 (.comp ℚ Ω R) }
variable [PolynomialRingsNs1660 Ω] (Φ : S.ConvexMeasureNs1988 ℚ Ω)
structure CoreArithmeticNs3620 (ℓ : Fin (Φ.κ + 1) → ArtinGaloisNs1316 Φ.M Ω) (x : Fin (Φ.M + 1) → R) : Prop where
  mvpoly_poly_eq_lem_1152 : PolynomialRingsNs1072 Φ.I ℓ
  rat : ∀ a, ∃ c : Fin (Φ.M + 1) → ℚ, ℓ a = ∑ i, C (c i : Ω) * X i
  polynomial_rings_exists_of_coeff_lem_6 : MatrixLinearNs1202 Φ.I ℓ x
  ind : AlgebraicIndependent Ω (polynomialRingsDef_766 ℓ x)
  top : adjoin Ω (range x) = ⊤
  ker : ∀ (P : ArtinGaloisNs1316 Φ.M Ω) d, P.IsHomogeneous d → aeval x P = 0 → P ∈ Φ.I
theorem PrimeStruct68 : ∃ (R : Type) (_ : Field R) (_ : Algebra Ω R) (ℓ : _) (x : _ → R), CoreArithmeticNs3620 Φ ℓ x := by
  have : Φ.I.IsPrime := by
    have := Φ.polynomial_rings_eq_lem_2166 Ω
    rwa [show MvPolynomial.map (algebraMap Ω Ω) = RingHom.id _ from RingHom.ext fun P => MvPolynomial.map_id P, Ideal.map_id] at this
  obtain ⟨K, _, _, ξ, k, t, d⟩ := cone_2 Φ.I
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Ω K).injective
  rw [Φ.dim] at d
  obtain ⟨c, -, i⟩ := mvpoly_poly_exists_lem_94 (k := ℚ) (K := Ω) ξ (Φ.κ + 1) (by rw [mvpoly_poly_eq_lem_4, t, topEquiv.trdeg_eq, d]) 1 one_ne_zero
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (Φ.κ + 1) → ArtinGaloisNs1316 Φ.M Ω, ∀ a, ℓ a = ∑ i, C (c (a, i) : Ω) * X i := ⟨_, fun _ => rfl⟩
  rw [show (fun a => ∑ i, c (a, i) • ξ i) = fun a => aeval ξ (ℓ a) from _root_.funext fun a => by simp [hℓ, Rat.smul_def]] at i
  have h : PolynomialRingsNs1072 Φ.I ℓ := ⟨Φ.hom, Φ.polynomial_rings_eq_lem_2166, fun a => hℓ a ▸ IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun j =>
    (mvpoly_poly_eq_zero_lem_122 (i j)).imp fun p q => ⟨q.1, (k _).1 ((Polynomial.hom_eval₂ p _ (aeval (R := Ω) ξ).toRingHom _).trans (by
      rw [← q.2, show (aeval (R := Ω) ξ).toRingHom.comp (aeval ℓ).toRingHom = (aeval fun a => aeval ξ (ℓ a)).toRingHom from
        ringHom_ext (fun c => by simp) fun i => by simp]
      exact congrArg (p.eval₂ _) (aeval_X ξ j)))⟩⟩
  have := matrix_linear_eq_lem_10552 _ t fun j => (i j).isAlgebraic
  have z : aeval ξ (ℓ 0) ≠ 0 := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω (fun a => aeval ξ (ℓ a))
    (by simp [d])).1.linearIndependent.ne_zero 0
  have n : MatrixLinearNs1202 Φ.I ℓ ((aeval ξ (ℓ 0))⁻¹ • ξ) := ⟨h.smul (fun P p => (k P).2 p) _, by rw [h.matrix_linear_prop_of_mvpoly_poly_lem_16, inv_mul_cancel₀ z]⟩
  have e := smul_inv_smul₀ z ξ
  generalize (aeval ξ (ℓ 0))⁻¹ • ξ = ζ at n e
  generalize aeval ξ (ℓ 0) = u at e
  subst e
  obtain ⟨v, v0, v1⟩ : ∃ v : Fin (Φ.κ + 1) → K, v 0 = u ∧ v ∘ Fin.succ = polynomialRingsDef_766 ℓ ζ :=
    ⟨Fin.cons u (polynomialRingsDef_766 ℓ ζ), Fin.cons_zero _ _, _root_.funext (Fin.cons_succ _ _)⟩
  have := matrix_linear_eq_lem_10552 (Algebra.adjoin Ω (range v)) t fun j => by
    rw [Pi.smul_apply, smul_eq_mul, ← v0]
    exact (polynomial_rings_eq_lem_1814 v 0).mul (h.convex_measure_eq_lem_2568 (Algebra.adjoin Ω (range v)) n
      (fun k => ⟨⟨_, Algebra.subset_adjoin (mem_range_self k.succ)⟩, congrFun v1 k⟩) j).isAlgebraic
  have a := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Ω v (by simp [d])).1.comp _ (Fin.succ_injective _)
  rw [v1] at a
  obtain ⟨x, hx, s⟩ := polynomial_rings_eq_lem_2556 Ω ζ
  generalize adjoin Ω (range ζ) = E at x hx s
  subst hx
  exact ⟨E, _, _, ℓ, x, h, fun a => ⟨_, hℓ a⟩, (polynomial_rings_iff_of_inj_lem_2 E.val.injective).1 n, .of_comp E.val (by rwa [← polynomial_rings_eq_lem_2592]), s,
    fun P d p q => (k P).1 (by rw [polynomial_rings_eq_of_mvpoly_poly_lem_560 p, mvpoly_poly_supp_le_lem_98, q, map_zero, mul_zero])⟩
variable {Φ} {ℓ : Fin (Φ.κ + 1) → ArtinGaloisNs1316 Φ.M Ω} {x : Fin (Φ.M + 1) → R}
theorem polynomial_rings_mem_lem_166 (z : CoreArithmeticNs1934 Φ.I x) : CoreArithmeticNs1934 Φ.I (matrix_linear_exists_lem_20 Φ.F x) := fun P p => (aeval_bind₁ x Φ.F P).symm.trans (z _ (Φ.maps P p))
theorem polynomial_rings_le_lem_474 (x : Fin (Φ.M + 1) → R) (j) : matrix_linear_exists_lem_20 Φ.F x j ∈ span Ω (range x) ^ Φ.δ := matrix_linear_mem_lem_1930.2 ⟨_, Φ.artin_galois_eq_lem_1890 j, rfl⟩
variable (g : CoreArithmeticNs3620 Φ ℓ x)
include g
theorem CoreArithmeticNs3620.mvpoly_poly_eq_lem : 1 ≤ span Ω (range x) := one_le.2 (g.polynomial_rings_exists_of_coeff_lem_6.2 ▸ pow_one (span Ω (range x)) ▸ matrix_linear_mem_lem_1930.2 ⟨_, g.mvpoly_poly_eq_lem_1152.one 0, rfl⟩)
theorem CoreArithmeticNs3620.ArtinGaloisStruct2 : IsTranscendenceBasis Ω (polynomialRingsDef_766 ℓ x) := g.ind.isTranscendenceBasis_iff_isAlgebraic.2 (matrix_linear_eq_lem_10552 _ g.top fun j =>
  (g.mvpoly_poly_eq_lem_1152.convex_measure_eq_lem_2568 _ g.polynomial_rings_exists_of_coeff_lem_6 (fun k => ⟨⟨_, Algebra.subset_adjoin ⟨k, rfl⟩⟩, rfl⟩) j).isAlgebraic)
theorem CoreArithmeticNs3620.hom {L : Type} [Field L] [Algebra Ω L] {w : _ → L} (n : MatrixLinearNs1202 Φ.I ℓ w) (i : AlgebraicIndependent Ω (polynomialRingsDef_766 ℓ w)) :
    ∃ ψ : R →ₐ[Ω] L, ψ ∘ x = w :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_664 g.top fun _ => ⟨g.mvpoly_poly_eq_lem_1152.matrix_linear_mem_of_mvpoly_poly_lem_142 g.polynomial_rings_exists_of_coeff_lem_6 g.ind n, g.mvpoly_poly_eq_lem_1152.matrix_linear_mem_of_mvpoly_poly_lem_142 n i g.polynomial_rings_exists_of_coeff_lem_6⟩).imp fun _ => _root_.funext
theorem CoreArithmeticNs3620.matrixDef_8 (c : R) : IsAlgebraic Ω c → c ∈ (⊥ : IntermediateField Ω R) := g.mvpoly_poly_eq_lem_1152.matrixDef_8 (z := fun _ : Fin 1 => x)
  ⟨fun _ => g.polynomial_rings_exists_of_coeff_lem_6, g.ind.comp Prod.snd Prod.snd_injective⟩ (by rw [polynomial_rings_eq_lem_2546, g.top])
theorem CoreArithmeticNs3620.val_exists_lem : ∃ (φ : R →ₐ[Ω] R) (c : R), c ≠ 0 ∧ (fun i => c * φ (x i)) = matrix_linear_exists_lem_20 Φ.F x := by
  have v : ∀ O, Over Ω O → ∀ u ∈ span Ω (range x), O.valuation u ≤ valDef_34 O (matrix_linear_exists_lem_20 Φ.F x) := fun O o u m =>
    (val_le_lem_2 o (le_self_pow g.mvpoly_poly_eq_lem (by have := Φ.two; omega) m)).trans_eq (Φ.matrix_linear_eq_of_mvpoly_poly_lem_274 R O x (fun _ => o _) (fun _ => o _) g.polynomial_rings_exists_of_coeff_lem_6.1).symm
  obtain ⟨j, z⟩ : ∃ j, matrix_linear_exists_lem_20 Φ.F x j ≠ 0 := by_contra fun c => by
    simpa using (v ⊤ (fun _ => trivial) 1 (one_le.1 g.mvpoly_poly_eq_lem)).trans (val_le_lem_144 (c := 0) fun i => by rw [not_not.1 (not_exists.1 c i), map_zero])
  have a : ∀ u ∈ span Ω (range x), IsAlgebraic (adjoin Ω (range ((matrix_linear_exists_lem_20 Φ.F x j)⁻¹ • matrix_linear_exists_lem_20 Φ.F x))) (u / matrix_linear_exists_lem_20 Φ.F x j) := fun u m =>
    (matrix_linear_eq_lem_9172 (Ω := adjoin Ω (range ((matrix_linear_exists_lem_20 Φ.F x j)⁻¹ • matrix_linear_exists_lem_20 Φ.F x))) fun O o =>
      (val_iff_lem_244 O z).1 ((v O (fun c => o (algebraMap Ω _ c)) u m).trans (val_le_lem_144 fun i => (val_iff_lem_244 O z).2 (by
      rw [div_eq_inv_mul]; exact o ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩)))).isAlgebraic
  have := matrix_linear_eq_lem_10552 _ g.top fun i => (div_div_div_cancel_right₀ z (x i) 1).trans (div_one _) ▸ (div_eq_mul_inv (x i / _) _).symm ▸
    (a _ (subset_span ⟨i, rfl⟩)).mul (a 1 (one_le.1 g.mvpoly_poly_eq_lem)).inv
  have d := trdeg_add_eq Ω (adjoin Ω (range ((matrix_linear_exists_lem_20 Φ.F x j)⁻¹ • matrix_linear_exists_lem_20 Φ.F x))) (A := R)
  rw [trdeg_eq_zero (A := R), add_zero, ← g.ArtinGaloisStruct2.cardinalMk_eq_trdeg, Cardinal.mk_fin] at d
  obtain ⟨c, w, e, p, -⟩ := g.mvpoly_poly_eq_lem_1152.propIndicator Φ.pos (x := fun _ : Fin 1 => (matrix_linear_exists_lem_20 Φ.F x j)⁻¹ • matrix_linear_exists_lem_20 Φ.F x)
    (fun _ => ⟨⟨g.mvpoly_poly_eq_lem_1152.smul (polynomial_rings_mem_lem_166 g.polynomial_rings_exists_of_coeff_lem_6.1) _, j, inv_mul_cancel₀ z⟩, d⟩) (by rw [polynomial_rings_eq_lem_2546, d, one_mul])
  obtain ⟨ψ, q⟩ := g.hom (p.1 0) (p.mvpoly_poly_eq_lem 0)
  refine ⟨(IntermediateField.val _).comp ψ, matrix_linear_exists_lem_20 Φ.F x j * c 0, mul_ne_zero z fun t => (e 0).1 (Subtype.ext t), _root_.funext fun i => ?_⟩
  rw [mul_assoc, ← eq_inv_mul_iff_mul_eq₀ z, AlgHom.comp_apply, show ψ (x i) = _ from congrFun q i]
  exact (congrFun (e 0).2 i).symm
theorem CoreArithmeticNs3620.sd (fx : ArtinGaloisStruct624) (nu : IsAbsNeZeroPred40) (mvpolyPolyIdealDef_142 : ValStruct46) {q : ℕ} {t : Fin q → Ω} (ht : IsTranscendenceBasis ℚ t) [PolynomialRingsNs1660 R] {Y : Type} [Field Y] [PolynomialRingsNs1660 Y]
    [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R] {y : Fin Φ.κ → Y} (hy : algebraMap Y R ∘ y = polynomialRingsDef_766 ℓ x) (ty : adjoin Ω (range y) = ⊤) :
    ∃ c d D, ∃ S : ArtinGaloisNs818 ⟨q, Φ.κ, Φ.M, Φ.δ, c, d, D⟩ Ω Y R, S.ConvexMeasureSitesNs2 ℚ ∧ S.t = t ∧ S.y = y ∧ S.x = x := by
  obtain ⟨φ, u, u0, e⟩ := g.val_exists_lem
  obtain ⟨_, D, d, m, m1⟩ := matrix_linear_eq_of_mvpoly_poly_lem Y g.top (g.mvpoly_poly_eq_lem_1152.convex_measure_eq_lem_2568 Y g.polynomial_rings_exists_of_coeff_lem_6 fun k => ⟨y k, congrFun hy k⟩) g.mvpoly_poly_eq_lem
  have h_step_hyp_48574 : AlgebraicIndependent Ω y := .of_comp (IsScalarTower.toAlgHom Ω Y R) (by rw [IsScalarTower.coe_toAlgHom', hy]; exact g.ind)
  have mvpoly_poly_eq_lem_1986 := N.ArtinGaloisStruct2 ht (h_step_hyp_48574.isTranscendenceBasis_iff_isAlgebraic.2 (matrix_linear_eq_lem_10552 _ ty (polynomial_rings_eq_lem_1814 y)))
  have polynomial_rings_eq_lem_4406 : IsTranscendenceBasis ℚ (algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y) := by
    convert N.ArtinGaloisStruct2 ht g.ArtinGaloisStruct2 using 1
    exact _root_.funext (Sum.rec (fun i => (IsScalarTower.algebraMap_apply Ω Y R _).symm) (congrFun hy))
  generalize hz : algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ t) y = z at polynomial_rings_eq_lem_4406
  have polynomial_rings_eq_lem_3516 : IsTranscendenceBasis ℚ (φ ∘ z) := (polynomial_rings_eq_lem_4406.1.map' (f := φ.restrictScalars ℚ) φ.injective).isTranscendenceBasis_of_trdeg_le_of_finite
    polynomial_rings_eq_lem_4406.cardinalMk_eq_trdeg.ge
  obtain ⟨E, f⟩ := (fx R _ z PolynomialRingsNs1660.fg polynomial_rings_eq_lem_4406).1
  obtain ⟨⟨E', f'⟩, ideal_zmod_eventually_lem⟩ := fx R _ _ PolynomialRingsNs1660.fg polynomial_rings_eq_lem_3516
  replace ideal_zmod_eventually_lem := ideal_zmod_eventually_lem z E f
  have r : range (fun a => aeval x (ℓ a)) = insert 1 (range (algebraMap Y R ∘ y)) := by rw [Fin.range_fin_succ, g.polynomial_rings_exists_of_coeff_lem_6.2, hy]; rfl
  obtain ⟨c, c1, c2⟩ := ((nu Ω R _ _ x (fun a => aeval x (ℓ a)) 1 one_pos (fun O o => (pow_one _).trans_le (g.mvpoly_poly_eq_lem_1152.polynomial_rings_le_of_mvpoly_poly_lem_146 g.polynomial_rings_exists_of_coeff_lem_6 o))
    fun a => matrix_linear_mem_lem_1930.2 ⟨_, g.mvpoly_poly_eq_lem_1152.one a, rfl⟩).and (nu Ω R _ _ x (matrix_linear_exists_lem_20 Φ.F x) Φ.δ (by have := Φ.two; omega)
      (fun O o => (Φ.matrix_linear_eq_of_mvpoly_poly_lem_274 R O x (fun _ => o _) (fun _ => o _) g.polynomial_rings_exists_of_coeff_lem_6.1).ge) (polynomial_rings_le_lem_474 x))).exists
  rw [r, add_comm 1 c] at c1
  rw [← e, add_comm _ c] at c2
  let τ : R →ₗ[Ω] R := ⟨⟨fun a => matrixLinearDef_180 (φ : R →+* R) (a / matrix_linear_eq_lem_128 E (φ ∘ z)), fun a b => by rw [add_div]; exact map_add _ _ _⟩, fun s a => by
    change matrixLinearDef_180 _ (s • a / _) = s • matrixLinearDef_180 _ (a / _)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc, ← artin_galois_eq_lem_9718]
    exact congrArg (fun w => matrixLinearDef_180 (φ : R →+* R) (w * _)) (φ.commutes s).symm⟩
  subst hz
  refine ⟨c, d, D, ⟨t, y, x, m, φ, u, τ⟩, ⟨⟨inferInstance, inferInstance, inferInstance⟩, Φ.two,
    ⟨(fx Ω _ t PolynomialRingsNs1660.fg ht).1, (fx Y _ _ PolynomialRingsNs1660.fg mvpoly_poly_eq_lem_1986).1, E, f, ideal_zmod_eventually_lem, fun _ => rfl⟩, r.ge.trans (range_subset_iff.2 fun a => ?_), ty, m1,
    ⟨c1, fun j _ a s => ?_⟩, u0, fun s => ?_, span_le.2 (range_subset_iff.2 fun i => congrFun e i ▸ polynomial_rings_le_lem_474 x i), c2⟩, rfl, rfl, rfl⟩
  · obtain ⟨k, s⟩ := g.rat a
    exact (mem_span_range_iff_exists_fun ℚ).2 ⟨k, by simp [s, Rat.smul_def]⟩
  · have := mem_map_of_mem (f := (IsScalarTower.toAlgHom Ω Y R).toLinearMap) (mvpolyPolyIdealDef_142 Ω Y R _ y a j h_step_hyp_48574 ty fun O o => (val_le_lem_2 o s).trans
      (pow_le_pow_left' ((g.mvpoly_poly_eq_lem_1152.polynomial_rings_le_of_mvpoly_poly_lem_146 g.polynomial_rings_exists_of_coeff_lem_6 o).trans (val_le_lem_144 (Fin.cases (by rw [g.polynomial_rings_exists_of_coeff_lem_6.2, map_one]; exact le_max_left _ _)
        fun k => le_max_of_le_right (by rw [hy]; exact val_le_lem_44 k)))) j))
    rwa [Submodule.map_pow, map_span, image_insert_eq, ← range_comp, AlgHom.toLinearMap_apply _ 1, map_one] at this
  · have := f'.fin
    refine @matrix_linear_ne_zero_lem_240 R R _ _ (φ : R →+* R).toAlgebra _ ℚ _ _ _ this (fun a s => (adjoin_le_iff (T := (φ.restrictScalars ℚ).fieldRange)).2
      (range_subset_iff.2 fun i => ⟨_, rfl⟩) s) ?_
    rw [← div_self ideal_zmod_eventually_lem]
    exact LinearMap.congr_fun s _
end
end MatrixLinearNs2160.MatrixLinearNs718.N.K
