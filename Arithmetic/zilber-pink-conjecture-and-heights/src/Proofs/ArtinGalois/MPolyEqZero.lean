import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.ArtinGalois.MTacStep4

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.M
open MvPowerSeries PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.MatrixLinearNs1352 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.L Matrix Ideal.Quotient Topology
open Filter hiding mk map_map

theorem poly_eq_zero_lem_26 {R B : Type} [CommRing R] [CommRing B] {f f' : R →+* B} (u : Rˣ) (h : f u = f' u) : f u⁻¹.1 = f' u⁻¹.1 :=
  (u.isUnit.map f).mul_left_cancel (by rw [← map_mul, h, ← map_mul, u.mul_inv, map_one, map_one])
open Polynomial in
theorem artin_galois_eq_zero_lem_40 {O R : Type} [CommRing O] [IsDomain O] [CharZero O] [CommRing R] [IsDomain R] {o : O →+* R} (i : ∀ a, o a = 0 → a = 0)
    {a : O} (h : IsIntegral ℤ a) (d : Derivation ℤ R R) : d (o a) = 0 := by
  have e : ∀ P : ℤ[X], aeval (o a) P = o (aeval a P) := aeval_algHom_apply o.toIntAlgHom a
  have := d.map_aeval (minpoly ℤ a) (o a)
  rw [e, e, minpoly.aeval, map_zero, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => (degree_derivative_lt (minpoly.ne_zero h)).not_ge
    (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (mt derivative_eq_zero.1 (minpoly.natDegree_pos h).ne') (i _ z))

variable {D : PolynomialRingsNs280} {ArtinGaloisNs2926 : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {K : IntermediateField ℚ ℂ} {N : ℕ} {g : CoreArithmeticNs3762.MatrixDetStruct4 ArtinGaloisNs2926 s.s K N} {σ τ : Type} [Fintype σ]
  [Fintype τ] {ψ : g.R →+* MatrixLinearNs1250 σ} {Y G : CoreArithmeticNs1920 s.s.N (MatrixLinearNs1250 σ)} {W : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 σ)} {x : g.R →+* ℂ} {η : MatrixLinearNs1250 σ →+* MatrixLinearNs1250 τ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l}
section
variable {B B' : Type} [CommRing B] [CommRing B'] (j : ℂ →+* B) {q q' Y : CoreArithmeticNs1920 s.s.N B} {Z W : IsPolynomialRingsEqPred490 s.s.N B}
theorem polynomialRingsDef_936 (a : AbelianHeightsNs112 s.H s.μ Λ Z) (f : B →+* B') : AbelianHeightsNs112 s.H s.μ Λ (f ∘ Z) := fun i e => a i fun z => e ((congrArg f z).trans (map_zero f))
theorem core_arithmetic_eq_lem_9904 (a : AbelianHeightsNs112 s.H s.μ Λ Z) : AbelianHeightsNs112 s.H s.μ ⊤ (-Z) := fun i e => ⟨(a i (neg_ne_zero.1 e)).1, trivial⟩
theorem witt_subspace_eq_lem_3268 : CoreArithmeticNs3732 s.H s.μ (1 : CoreArithmeticNs1920 s.s.N B) := fun _ _ l => one_apply_ne fun e => l.ne (e ▸ rfl)
theorem core_arithmetic_eq_lem_24082 (a : MatrixLinearNs2814 s.H.L q) (e : q * q' = 1) (Z : IsPolynomialRingsEqPred490 s.s.N B) : ex s.H (q *ᵥ Z) = q * ex s.H Z * q' := by
  simp only [ex, a.matrix_linear_eq_lem_11628 e, mul_add, add_mul, mul_one, e, sq, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [← mul_assoc q' q, mul_eq_one_comm.1 e, one_mul]
include j
theorem artin_galois_eq_zero_lem_218 (a : IsArtinGaloisNeZeroPred6 s.H ⊤ q) (f : CoreArithmeticNs3732 s.H s.μ q) (l : AbelianHeightsNs112 s.H s.μ ⊤ Z) (h : CoreArithmeticNs3732 s.H s.μ (q * ex s.H Z)) : Z = 0 :=
  ((tac_step_4 j).matrix_linear_mem_of_mvpoly_poly_lem_134 a ((tac_step_4 j).ideal_det_abs_le_lem a f)).unique ⟨l, h⟩ ⟨fun _ e => (e rfl).elim, by simpa [ex, sum_eq_zero_lem_176] using f⟩
theorem absDef_436 (a : IsArtinGaloisNeZeroPred6 s.H ⊤ q) (f : CoreArithmeticNs3732 s.H s.μ q) (l : AbelianHeightsNs112 s.H s.μ Λ Z) (l' : AbelianHeightsNs112 s.H s.μ ⊤ W) (h : CoreArithmeticNs3732 s.H s.μ (Y * ex s.H W))
    (h' : CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * q * ex s.H W)) : CoreArithmeticNs3732 s.H s.μ (Y * ex s.H (q⁻¹ *ᵥ Z)) := by
  have e := nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a)
  rw [core_arithmetic_eq_lem_24082 (linear_recurrence_eq_lem_872 a).1.2 e, ← mul_assoc]
  refine matrix_linear_le_lem_816 (linear_recurrence_eq_of_det_lem_2 h' (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (linear_recurrence_eq_lem_954 ((tac_step_4 j).linear_recurrence_eq_lem_116 (core_arithmetic_eq_lem_9904 l)) a) ((tac_step_4 j).linear_recurrence_eq_lem_116 l'))).isRegular ?_) f
  simp only [mul_assoc]
  rwa [← mul_assoc (ex s.H Z), mul_eq_one_comm.1 ((tac_step_4 j).core_arithmetic_eq_lem_22888 l), one_mul, ← mul_assoc _ q, e, one_mul]
theorem linear_recurrence_eq_lem_228 {c : CoreArithmeticNs1920 s.s.N ℂ} (h : CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * c.map j * ex s.H W)) (f : B →+* B') {j' : ℂ →+* B'}
    (e : ∀ c, f (j c) = j' c) : CoreArithmeticNs3732 s.H s.μ (ex s.H (-(f ∘ Z)) * c.map j' * ex s.H (f ∘ W)) := by
  have := IsCoreArithmeticEqPred1214 h f
  rwa [Matrix.map_mul, Matrix.map_mul, (tac_step_4 (s := s) j).linear_recurrence_eq_lem_504, (tac_step_4 (s := s) j).linear_recurrence_eq_lem_504, map_map, show f ∘ j = j' from funext e,
    show f ∘ (-Z) = -(f ∘ Z) from funext fun _ => map_neg f _] at this
end
omit [Fintype σ] in
theorem det_exists_lem_48 (h : IsUnit (G.map constantCoeff)) : IsUnit G := (isUnit_iff_isUnit_det _).2
  (isUnit_iff_constantCoeff.2 (RingHom.map_det constantCoeff G ▸ (isUnit_iff_isUnit_det _).1 h))
omit [Fintype σ] in
theorem abelianHeightsDef_4 (a : IsArtinGaloisNeZeroPred6 s.H ⊤ G) (f : CoreArithmeticNs3732 s.H s.μ (G.map constantCoeff)) :
    ∃ W, (AbelianHeightsNs112 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧ CoreArithmeticNs3732 s.H s.μ (G * ex s.H W) := by
  obtain ⟨W, ⟨l, h⟩, -⟩ := (tac_step_4 C).matrix_linear_mem_of_mvpoly_poly_lem_134 a (det_exists_lem_48 (by rw [sum_eq_of_matrix_lem_222]; exact (tac_step_4 (.id ℂ)).ideal_det_abs_le_lem (polynomial_rings_prop_lem_392 a _) f))
  refine ⟨W, ⟨l, congrFun (artin_galois_eq_zero_lem_218 (Z := constantCoeff ∘ W) (.id ℂ) (polynomial_rings_prop_lem_392 a _) f (polynomialRingsDef_936 l _) ?_)⟩, h⟩
  rw [← (tac_step_4 (s := s) C).linear_recurrence_eq_lem_504, ← Matrix.map_mul]; exact IsCoreArithmeticEqPred1214 h _
omit [Fintype σ] in
theorem matrix_eq_lem_456 (δ : Derivation ℂ (MatrixLinearNs1250 σ) (MatrixLinearNs1250 σ)) (v : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 σ)) : (ad s.H.L _ v).map δ = ad s.H.L _ (δ ∘ v) :=
  Matrix.ext fun i j => by simp [matrix_sum_eq_lem_22, mul_comm]
theorem artin_galois_eq_lem_3904 (y : Y.map constantCoeff = 1) (e : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) ψ Y) : IsArtinGaloisNeZeroPred6 s.H ⊤ Y := by
  refine ⟨⟨det_exists_lem_48 (y ▸ isUnit_one), LinearMap.congr_fun ((Pi.basisFun (MatrixLinearNs1250 σ) _).ext (f₁ := .mulLeft _ Y ∘ₗ matrixDef_478 s.H.L _)
    (f₂ := .mulRight _ Y ∘ₗ matrixDef_478 s.H.L _ ∘ₗ Y.mulVecLin) fun i => ?_)⟩, fun _ _ _ => trivial⟩
  unfold CoreArithmeticNs1678 at e
  generalize hω : (∑ j, coeff_eq_lem_692 σ (ψ (g.t j)) • fun c => ψ (g.A j c)) = ω at e
  rw [Pi.basisFun_apply]
  refine sub_eq_zero.1 (core_arithmetic_eq_lem_1180 (Y := Y * ad s.H.L _ (Pi.single i 1) - ad s.H.L _ (Y *ᵥ Pi.single i 1) * Y) (c := 0)
    (matrix_linear_prop_of_prod_lem_10 (v := ω) fun c => ?_) (fun _ => ?_) ?_)
  · rw [← hω, Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (ideal_mem_lem_162 _)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ← matrix_sum_eq_lem_132, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50, y]; simp
  · rw [Matrix.map_sub _ (map_sub _), matrix_eq_zero_lem_228, matrix_eq_zero_lem_228, matrix_eq_lem_456, matrix_eq_lem_456, show coeff_eq_lem_692 σ ∘ (Y *ᵥ Pi.single i 1) = Y.map (coeff_eq_lem_692 σ) *ᵥ Pi.single i 1 by
      rw [mulVec_single_one, mulVec_single_one]; rfl, show coeff_eq_lem_692 σ ∘ Pi.single i 1 = 0 from funext fun k => by
      simp [Pi.single_apply, apply_ite (coeff_eq_lem_692 σ)], e, ← mulVec_mulVec, matrix_linear_eq_lem_4996, sum_eq_zero_lem_176, zero_smul]
    noncomm_ring
variable (x ψ W) in
def PolynomialRingsNs1076 : Prop := ((∀ r, constantCoeff (ψ r) = x r) ∧ ∀ a, ψ (g.o a) = C (x (g.o a))) ∧ (AbelianHeightsNs112 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) ∧
  ∃ Y : CoreArithmeticNs1920 s.s.N (MatrixLinearNs1250 σ), Y.map constantCoeff = 1 ∧ CoreArithmeticNs3732 s.H s.μ (Y * ex s.H W) ∧ ∀ δ, CoreArithmeticNs1678 g δ ψ Y
theorem PolynomialRingsNs1076.map (h : PolynomialRingsNs1076 ψ W x) (l : SchemesCurvesNs64 η) : PolynomialRingsNs1076 (η.comp ψ) (η ∘ W) x := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  refine ⟨⟨fun r => (l.2 _).trans (a.1 r), fun c => (congrArg η (a.2 c)).trans (l.1 _)⟩, ⟨polynomialRingsDef_936 b.1 η, fun i => (l.2 _).trans (b.2 i)⟩,
    Y.map η, (Matrix.ext fun _ _ => l.2 _).trans y, ?_, artin_galois_prop_of_deriv_lem (fun _ => e _) l⟩
  rw [← (tac_step_4 (s := s) C).linear_recurrence_eq_lem_504, ← Matrix.map_mul]; exact IsCoreArithmeticEqPred1214 f η
theorem PolynomialRingsNs1076.IsCoreArithmeticEqPred2 (h : PolynomialRingsNs1076 ψ W x) : (∀ r, ψ r - C (x r) ∈ IsIdealCoeffSumIffPred σ ℂ ^ 2) ↔ ∀ i, W i ∈ IsIdealCoeffSumIffPred σ ℂ ^ 2 := by
  obtain ⟨a, b, Y, y, f, e⟩ := h
  have h1 : ∀ r, ψ r - (C.comp x) r ∈ IsIdealCoeffSumIffPred σ ℂ ^ 1 := fun r => (pow_one (IsIdealCoeffSumIffPred σ ℂ)).ge (val_ne_zero_lem_46.2 (by simp [a.1]))
  have core_arithmetic_le_lem_1694 : Y - 1 ∈ (IsIdealCoeffSumIffPred σ ℂ ^ 1).matrix _ := (pow_one (IsIdealCoeffSumIffPred σ ℂ)).symm ▸ artin_galois_mem_lem_1092 (y.trans matrix_eq_lem_648.symm)
  have e1 : CoreArithmeticNs1678 g (coeff_eq_lem_692 σ) (C.comp x) 1 := Matrix.ext fun i j => by
    simp [show ∀ c, coeff_eq_lem_692 σ (C c) = 0 from (coeff_eq_lem_692 σ).map_algebraMap, sum_eq_zero_lem_176, one_apply, apply_ite (coeff_eq_lem_692 σ)]
  replace f := IsCoreArithmeticEqPred1214 f (mk (IsIdealCoeffSumIffPred σ ℂ ^ 2))
  rw [Matrix.map_mul, (tac_step_4 (s := s) C).linear_recurrence_eq_lem_504] at f
  refine ⟨fun h i => eq_zero_iff_mem.1 (congrFun (artin_galois_eq_zero_lem_218 ((mk _).comp C) linear_recurrence_eq_lem_854 witt_subspace_eq_lem_3268 (polynomialRingsDef_936 b.1 _) ?_) i), fun h =>
    (matrix_linear_eq_lem_192 one_ne_zero a.2 h1 y core_arithmetic_le_lem_1694 (e _) e1 fun i j l => ?_).1⟩
  · rwa [← (mk (IsIdealCoeffSumIffPred σ ℂ ^ 2)).mapMatrix.map_one, show (mk _).mapMatrix 1 = Y.map (mk (IsIdealCoeffSumIffPred σ ℂ ^ 2)) from Matrix.ext fun i j =>
      (Ideal.Quotient.eq.2 ((sub_add_cancel (Y - 1) _ ▸ add_mem (matrix_linear_prop_of_surj_lem_4 one_ne_zero h1 y core_arithmetic_le_lem_1694 (e _) e1) (matrix_linear_prop_of_prod_lem_10 fun c => by
        rw [Finset.sum_apply]; exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (h _)) :) i j)).symm]
  · rw [show mk _ ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (h i)] at f
    simpa [ex, sum_eq_zero_lem_176, witt_subspace_eq_lem_3268 i j l] using f i j l
theorem convex_measure_eq_lem (h : ∀ a, x (g.o a) = (a : K)) (w : AbelianHeightsNs112 s.H s.μ ⊤ W ∧ ∀ i, constantCoeff (W i) = 0) : ∃ ψ, PolynomialRingsNs1076 ψ W x := by
  obtain ⟨ψ, a, b⟩ := schemes_curves_mem_lem_398 g.measurableDef_2 (g := C.comp x) tendsto_eq_lem_400 (MvPolynomial.eval₂Hom (C.comp (x.comp g.o)) fun i => C (x (g.t i)) + X i)
    (MvPolynomial.ringHom_ext (by simp) fun i => by simp [eq_zero_iff_mem.2 (mvpoly_poly_mem_lem_184 (A := ℂ) i)])
  have o : ∀ c, ψ (g.o c) = C (x (g.o c)) := fun c => by simpa using a (.C c)
  have t : ∀ i, ψ (g.t i) = C (x (g.t i)) + X i := fun i => by simpa using a (.X i)
  have := g.dom
  have d : ∀ i r, pderiv i (ψ r) = ψ (g.d i r) := fun i r => sub_eq_zero.1 (schemes_curves_exists_lem_60 g.measurableDef_2 (g := ψ) (δ := .mk'
    (fun r => pderiv i (ψ r) - ψ (g.d i r)) fun a b => by simp only [map_add]; ring) (fun a b => by simp; ring) (fun P => by
      refine sub_eq_zero.2 ?_
      induction P using MvPolynomial.induction_on with
      | C c => simp [o, artin_galois_eq_zero_lem_40 (o := g.o) (fun a z => by simpa [z] using (h a).symm) (NumberField.RingOfIntegers.isIntegral c)]
      | add p q u v => simp only [map_add, u, v]
      | mul_X p j u =>
        simp only [map_mul, Derivation.leibniz, u, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X', g.dt]
        simp [t, pderiv_X, Pi.single_apply, apply_ite ψ, eq_comm]) r)
  obtain ⟨Y, y, e⟩ := flat (A := fun i => ad s.H.L _ (ψ ∘ g.A i)) fun i j => by
    rw [matrix_eq_lem_456, matrix_eq_lem_456, ← matrix_linear_eq_lem_7996, ← matrix_linear_eq_lem_4996, matrix_sum_eq_lem_132, linear_recurrence_eq_lem_50, s.hH.2.1]
    exact congrArg _ (funext fun c => by simp only [Pi.sub_apply, Function.comp_apply, d, ← map_sub, g.polynomial_rings_eq_of_inj_lem_26])
  have e' := artin_galois_eq_of_deriv_lem (g := g) (ψ := ψ) fun i => (e i).trans (by simp [d, g.dt, apply_ite ψ]; rfl)
  obtain ⟨U, u, f⟩ := abelianHeightsDef_4 (artin_galois_eq_lem_3904 y (e' _)) (y ▸ witt_subspace_eq_lem_3268)
  have F : PolynomialRingsNs1076 ψ U x := ⟨⟨fun r => by simpa [sub_eq_zero] using val_ne_zero_lem_46.1 (b r), o⟩, u, Y, y, f, e'⟩
  have lo : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → ∃ k, (s.s.low k).1 = i := fun i l => ⟨s.s.low.symm ⟨i, Fin.ext (by
    have := s.hH.2.2 i; change (s.s.w i : ℕ) = 0; omega)⟩, by rw [Equiv.apply_symm_apply]⟩
  obtain ⟨φ, p, -, q⟩ := core_arithmetic_eq_lem_90 (G := fun k => U (s.s.low k).1) (fun _ => u.2 _) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v z => by
    obtain ⟨η, l⟩ := schemes_curves_exists_lem_284 v
    have := (F.map l.1).IsCoreArithmeticEqPred2.2 fun i => by_contra fun n => by
      obtain ⟨k, rfl⟩ := lo i (polynomialRingsDef_936 u.1 η i fun e => n (e ▸ zero_mem _)).1
      exact n (by simpa [u.2] using l.IsCoreArithmeticEqPred2 z k)
    exact funext fun k => coeff_eq_zero_lem_24 (k := 1) (by simpa [t, l.1.1, l.2] using this (g.t k)))
  obtain ⟨η, l, r⟩ := schemes_curves_exists_lem_14 (b := fun k => W (s.s.low k).1) fun _ => w.2 _
  refine ⟨_, (congrArg (PolynomialRingsNs1076 _ · x) (funext fun i => by_contra fun n => ?_)).mp (F.map (l.comp p))⟩
  obtain ⟨k, rfl⟩ := lo i ((ne_or_eq (W i) 0).elim (fun e => (w.1 i e).1) fun e => (polynomialRingsDef_936 u.1 _ i (e ▸ n)).1)
  exact n ((congrArg η (q k)).trans (r k))

variable {y : IsPolynomialRingsEqPred490 D.n ℝ} {E : MatrixLinearNs718 s D} {w : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} {Z : IsPolynomialRingsEqPred490 s.s.N ℂ} {q : CoreArithmeticNs1920 s.s.N ℂ}
theorem abs_ne_zero_of_mvpoly_poly_lem_22 (complex_analytic_eq_lem_406 : IsPolynomialRingsExistsPred156) (h : g.ArtinGaloisNs2186 x y E) (a : IsArtinGaloisNeZeroPred6 s.H ⊤ q) (f : CoreArithmeticNs3732 s.H s.μ q) {ψ : g.R →+* MatrixLinearNs1250 Unit} {W} (F : PolynomialRingsNs1076 ψ W x)
    (l : AbelianHeightsNs112 s.H s.μ Λ Z) (k : CoreArithmeticNs3732 s.H s.μ (ex s.H (-fun i => X () * C (Z i)) * q.map C * ex s.H W)) (n : CoreArithmeticNs1946 s (q * E) Z w) (j) :
    CoeffStruct6 (fun z => MatrixLinearNs2372.F.linear_recurrence_le_lem (ArtinGaloisNs2926.θ 3) g.i (w z) j) (ψ (g.f j)) := by
  have e := nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a)
  obtain ⟨ψ', a1, a2, a3, polynomial_rings_le_lem_1128⟩ := artin_galois_eq_lem_7156 complex_analytic_eq_lem_406 D ArtinGaloisNs2926 s K N g x y E (q⁻¹ *ᵥ Z) w h ⟨by
    have := congrArg (q⁻¹ * · * q) n.1
    simpa only [MatrixLinearNs2814.matrix_linear_eq_lem_11628 (linear_recurrence_eq_lem_872 a).1.2 e, pow_three, mul_assoc, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 a), zero_mul, mul_zero]
      using this, n.2.mono fun z m => by
    have := mvpoly_poly_eq_lem_294.1 ((complex_analytic_eq_lem_406 D s _ _ (mvpoly_poly_eq_lem_294.2 m)).2.1 _ (linear_recurrence_eq_lem_872 a).1 (det_eq_lem f (det_eq_of_matrix_lem_126 a)))
    rw [PolynomialRingsNs8, ← mulVec_smul, ← mulVec_neg, core_arithmetic_eq_lem_24082 (linear_recurrence_eq_lem_872 a).1.2 e, Matrix.mul_assoc, Matrix.mul_assoc]
    exact this⟩
  obtain ⟨b, c, Y, y, u, v⟩ := F
  have := absDef_436 C (polynomial_rings_prop_lem_392 a C) (IsCoreArithmeticEqPred1214 f C) (fun i e => l i fun z => e (by rw [z, map_zero, mul_zero])) c.1 u k
  rw [← sum_iff_lem_76 (det_eq_of_matrix_lem_126 a), show (fun i => X () * C (Z i)) = (X () : MatrixLinearNs1250 Unit) • C ∘ Z from rfl, mulVec_smul, linear_recurrence_eq_lem_50] at this
  rw [artin_galois_eq_lem_838 D ArtinGaloisNs2926 s K N g ψ ψ' _ (fun r => (b.1 r).trans (a1 r).symm) (fun r => (b.2 r).trans (a2 r).symm) ⟨Y, y, this, v (pderiv ())⟩ a3]
  exact polynomial_rings_le_lem_1128 j
theorem artin_galois_eq_lem_9758 (complex_analytic_eq_lem_406 : IsPolynomialRingsExistsPred156) : IsInjCoeffExistsPred := fun D ArtinGaloisNs2926 s K N g x y E Λ q c n δ h a f hk matrix_exists_lem_224 e => by
  classical
  replace a : IsArtinGaloisNeZeroPred6 s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  obtain ⟨-, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, -⟩ := complex_analytic_eq_lem_406 D s E y (artin_galois_ne_zero_lem_16 h)
  obtain ⟨c', a', f', e'⟩ : ∃ c', IsArtinGaloisNeZeroPred6 s.H ⊤ c' ∧ CoreArithmeticNs3732 s.H s.μ c' ∧ c' * c = 1 := by
    obtain ⟨β, -, b, -⟩ := hk.2.2
    have k : E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem β * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ = E := by
      rw [Matrix.mul_assoc, show CoreArithmeticNs3762.coeff_deg_sum_mem_lem β * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ = 1 from (map_mul (Rat.castHom ℂ).mapMatrix β δ).symm.trans (b ▸ map_one _),
        Matrix.mul_one]
    obtain ⟨c', a', f', e'⟩ := core_arithmetic_le_lem_1308 _ (matrix_exists_lem_224 ▸ core_arithmetic_le_lem_2090 n δ _ hk k :)
    obtain ⟨S, r⟩ := artin_galois_eq_zero_lem_558 (artin_galois_ne_zero_lem_16 h)
    exact ⟨c', ⟨a', fun _ _ _ => trivial⟩, f', by
      rw [← mul_one (c' * c), ← r, ← Matrix.mul_assoc, Matrix.mul_assoc c', ← e, ← Matrix.mul_assoc c']
      exact congrArg (· * S) ((congrArg (fun F : MatrixLinearNs718 s D => (F * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ : MatrixLinearNs718 s D)) e'.symm).trans k)⟩
  let ε : _ ≃ Fin (matrixDef_2 s Λ) := Finite.equivFin {i // s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
  obtain ⟨Z, z, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ Z : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 (Fin (matrixDef_2 s Λ))), AbelianHeightsNs112 s.H s.μ Λ Z ∧ (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ k, Z (ε.symm k).1 = X k) ∧ ∀ v η, MatrixLinearNs1928 v η → ∃ V, AbelianHeightsNs112 s.H s.μ Λ V ∧ η ∘ Z = fun i => X () * C (V i) :=
    ⟨fun i => if m : _ then X (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), fun i => by
      dsimp only; split_ifs <;> simp, fun k => (dite_eq_left (ε.symm k).2).trans (congrArg X (ε.apply_symm_apply k)), fun v η l =>
      ⟨fun i => if m : _ then v (ε ⟨i, m⟩) else 0, fun i n => by_contra fun m => n (dite_eq_right m), funext fun i => by
        dsimp only [Function.comp_apply]; split_ifs <;> simp [l.2]⟩⟩
  have cl := fun {Z : IsPolynomialRingsEqPred490 s.s.N (MatrixLinearNs1250 (Fin (matrixDef_2 s Λ)))} {q : CoreArithmeticNs1920 s.s.N ℂ} (l : AbelianHeightsNs112 s.H s.μ ⊤ (-Z)) (z : ∀ i, constantCoeff (Z i) = 0)
    (a : IsArtinGaloisNeZeroPred6 s.H ⊤ q) (f : CoreArithmeticNs3732 s.H s.μ q) => abelianHeightsDef_4 (linear_recurrence_eq_lem_954 ((tac_step_4 C).linear_recurrence_eq_lem_116 l) (polynomial_rings_prop_lem_392 a C)) (by
      rwa [Matrix.map_mul, artin_galois_eq_lem_7304 fun i => by simp [z], one_mul])
  obtain ⟨W, w, k⟩ := cl (core_arithmetic_eq_lem_9904 z) z0 a f
  obtain ⟨W', w', k'⟩ := cl (core_arithmetic_eq_lem_9904 w.1) w.2 a' f'
  have n := (tac_step_4 C).core_arithmetic_eq_lem_22888 w.1
  obtain ⟨ψ, F⟩ := convex_measure_eq_lem ((g.all x).1 ⟨_, _, h⟩) w
  obtain ⟨ψ', F'⟩ := convex_measure_eq_lem ((g.all x).1 ⟨_, _, h⟩) w'
  obtain ⟨I, i⟩ := polynomial_rings_eq_lem_4394 (M := matrix_linear_prop_of_mvpoly_poly_lem_16 (ψ ∘ g.f)) ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => by
    obtain ⟨η, l⟩ := schemes_curves_exists_lem_284 v
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := g.eta
    have G := F.map l.1
    have t : Subring.closure (Set.range g.o ∪ Set.range g.f) ≤ ((mk (IsIdealCoeffSumIffPred Unit ℂ ^ 2)).comp (η.comp ψ)).eqLocus ((mk _).comp (C.comp x)) :=
      Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 fun c => congrArg (mk _) (G.1.2 c))
        (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.2 (F.1.1 (g.f j) ▸ l.IsCoreArithmeticEqPred2 o j :)))
    have r := linear_recurrence_eq_lem_228 C (linear_recurrence_eq_lem_228 C k η l.1.1) (mk (IsIdealCoeffSumIffPred Unit ℂ ^ 2)) (j' := (mk _).comp C) fun _ => rfl
    rw [show mk _ ∘ η ∘ W = 0 from funext fun i => eq_zero_iff_mem.2 (G.IsCoreArithmeticEqPred2.1 (core_arithmetic_eq_of_ideal_lem_8 core_arithmetic_eq_lem_20322 (g' := C.comp x) (RingHom.ext fun r =>
      (Subring.closure_le (t := RingHom.eqLocus _ _)).2 (Set.insert_subset (poly_eq_zero_lem_26 u (t u1))
        (Subring.subset_closure.trans t)) r.2) fun r => val_ne_zero_lem_46.2 (by rw [map_sub, G.1.1]; exact sub_self _)) i),
      show ex s.H 0 = 1 by simp [ex, sum_eq_zero_lem_176], mul_one] at r
    have := artin_galois_eq_zero_lem_218 ((mk (IsIdealCoeffSumIffPred Unit ℂ ^ 2)).comp C) linear_recurrence_eq_lem_854 witt_subspace_eq_lem_3268 (core_arithmetic_eq_lem_9904 (polynomialRingsDef_936 (polynomialRingsDef_936 z η) (mk _)))
      (by rw [one_mul]; exact linear_recurrence_eq_of_det_lem_2 (IsCoreArithmeticEqPred1214 f _) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a _)).isRegular r)
    refine funext fun k => coeff_eq_zero_lem_24 (k := 1) ?_
    rw [pow_one, ← l.2, ← matrix_linear_mem_lem_1776]
    exact eq_zero_iff_mem.1 (neg_eq_zero.1 (congrFun this (ε.symm k).1)))
  obtain ⟨φ, p, -, r⟩ := core_arithmetic_eq_lem_90 (G := fun i => ψ (g.f (I i)) - C (x (g.f (I i)))) (by simp [F.1.1]) (by
    convert i; ext; simp [← deriv_coeff_eq_lem_86])
  refine ⟨I, φ.comp ψ, φ.comp ψ', φ ∘ W, φ ∘ W', φ ∘ Z, ⟨(F.map p).1, (F.map p).2.1, (F.map p).2.2⟩,
    ⟨(F'.map p).1, (F'.map p).2.1, (F'.map p).2.2⟩, fun i => eq_add_of_sub_eq' (by rw [← r, map_sub, p.1]; rfl), polynomialRingsDef_936 z φ,
    fun v v' o => ?_, linear_recurrence_eq_lem_228 C k φ p.1, linear_recurrence_eq_lem_228 C ?_ φ p.1, fun R m => ?_⟩
  · refine mulVec_injective_of_isUnit (.of_mul_eq_one_right _ ((p.matrix_linear_prop_of_mvpoly_poly_lem_16 _).symm.trans ((congrArg matrix_linear_prop_of_mvpoly_poly_lem_16 (funext r)).trans sum_eq_lem_2014)))
      (funext fun k => ?_)
    simpa [mulVec, dotProduct, ← matrix_linear_mem_lem_1776 k] using congrFun o (ε.symm k).1
  · have u : ex s.H (-W') * c.map C * ex s.H W * (ex s.H (-W) * c'.map C * ex s.H W') = 1 := by
      simp only [mul_assoc]
      rw [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (c.map C), ← Matrix.map_mul, mul_eq_one_comm.1 e',
        Matrix.map_one _ (map_zero _) (map_one _), one_mul, (tac_step_4 C).core_arithmetic_eq_lem_22888 w'.1]
    exact inv_eq_left_inv u ▸ det_eq_lem k' (isUnit_det_of_left_inverse u)
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (MvPolynomial.aeval _).toRingHom)
    (g := φ.comp (MvPolynomial.eval₂Hom C (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)))) (fun c => by simp [p.1]; rfl)
    (by rintro (j | j) <;> simp)) R).trans ((congrArg φ (polynomial_rings_exists_of_prime_lem fun v η l => ?_)).trans (map_zero φ))
  obtain ⟨V, v1, v2⟩ := matrix_linear_ne_zero_lem_38 v η l
  obtain ⟨w, b⟩ := ((complex_analytic_eq_lem_406 D s _ y (sqrtNormIntegralDef q a.1 f)).2.2.2.2 V (by rw [pow_three]; exact (tac_step_4 (.id ℂ)).det_eq_lem_342 v1 v1 v1)).1
  have t := abs_ne_zero_of_mvpoly_poly_lem_22 complex_analytic_eq_lem_406 h a f (F.map l.1) v1 (v2 ▸ linear_recurrence_eq_lem_228 C k η l.1.1) b
  have t' := abs_ne_zero_of_mvpoly_poly_lem_22 complex_analytic_eq_lem_406 h (linear_recurrence_eq_lem_954 a a') (matrix_linear_le_lem_816 f f') (F'.map l.1) v1 (w := fun z => CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ (w z)) (v2 ▸ linear_recurrence_eq_lem_228 C (by
    have := matrix_linear_le_lem_816 k k'
    simp only [mul_assoc] at this
    rwa [← mul_assoc (ex s.H W), mul_eq_one_comm.1 n, one_mul, ← mul_assoc (q.map C), ← Matrix.map_mul, ← mul_assoc] at this) η l.1.1)
    ⟨b.1, b.2.mono fun z m => mvpoly_poly_eq_lem_294.1 ((complex_analytic_eq_lem_406 D s _ _ (mvpoly_poly_eq_lem_294.2 m)).2.2.2.1 _ δ _ hk (by
      simp only [Matrix.mul_assoc]; rw [e, ← Matrix.mul_assoc c', e', Matrix.one_mul]; rfl))⟩
  refine (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := η.comp _) (g := T.comp (MvPolynomial.eval₂Hom core_arithmetic_le_lem
    (Sum.elim (fun j => ⟨_, (t j).1⟩) fun j => ⟨_, (t' j).1⟩))) (fun c => by simp [artin_galois_eq_lem_2646, l.1.1]; rfl) ?_) R).trans
    ((abs_eq_lem_6.2 ((m V w v1 b).mono fun z m => (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (ev z).comp _)
      (g := MvPolynomial.eval _) (fun c => by simp; rfl) (by rintro (j | j) <;> simp <;> rfl)) R).trans
        (Set.mem_ofPred_eq.mp m))).trans (map_zero T))
  rintro (j | j)
  exacts [by simpa using (artin_galois_eventually_lem_112 (t j)).symm, by simpa using (artin_galois_eventually_lem_112 (t' j)).symm]

end PureShimura.CoreArithmeticNs1968.M
