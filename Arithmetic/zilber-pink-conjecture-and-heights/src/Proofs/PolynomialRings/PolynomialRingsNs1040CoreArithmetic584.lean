import Proofs.PolynomialRings.PolynomialRingsNs1040MvpolyPolyAbs
import Proofs.MatrixLinear.MCardStruct150
import Proofs.MatrixLinear.MatrixLinearNs408MatrixLinearMem
import Proofs.CoreArithmetic.PCoreArithmeticEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs1040
open Polynomial PureShimuraBounds.K PolynomialRingsNs274 PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.MatrixLinearNs832
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open PureShimura.MatrixLinearNs14.B (matrix_linear_eq_lem_2862)
section
variable {κ A B : Type} [Fintype κ] [CommRing A] [CommRing B] (e : κ → ℕ) (v : κ → A)
def coreArithmeticDef_584 : A[X] := ∑ i, monomial (e i) (v i)
theorem poly_inj_coeff_eq_lem (φ : A →+* B) {s : B} {u : κ → B} (h : ∀ i, φ (v i) = s * u i) : (coreArithmeticDef_584 e v).map φ = C s * coreArithmeticDef_584 e u := by
  simp only [coreArithmeticDef_584, Polynomial.map_sum, map_monomial, h, Finset.mul_sum, C_mul_monomial]
variable {e} (k : Function.Injective e)
include k
theorem coeff_exists_lem_38 (i : κ) : (coreArithmeticDef_584 e v).coeff (e i) = v i := by classical simp [coreArithmeticDef_584, coeff_monomial, k.eq_iff]
theorem artin_galois_ne_zero_lem_208 {v : κ → A} (h : ∃ i, v i ≠ 0) : coreArithmeticDef_584 e v ≠ 0 := fun z => h.elim fun i n => n (by rw [← coeff_exists_lem_38 v k i, z, coeff_zero])
end
variable {T T' : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (m' : T'.MatrixLinearNs1644) (L : MatrixLinearNs2280 T T') (e : m.κ → ℕ) {ξ : T'.X} {R n : ℕ}
theorem polynomial_rings_eq_lem_1958 (g : GeneralPosition ξ) {f j} (h : ∀ s : ℂˣ, T'.ev (s • ξ) f = s.1 ^ j * T'.ev ξ f) : T'.PolynomialRingsNs64 j f := by
  have : T'.artinGaloisDef_1432 f = monomial j f := map_injective (T'.ev ξ : T'.R →+* ℂ) g (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton 0).infinite_compl.mono fun s q => (eval_map _ _).trans ((artin_galois_eq_lem_920 f ξ (.mk0 s q)).trans ((h _).trans (by simp [mul_comm])))))
  have k := coeff_eq_lem_306 f j
  rwa [this, coeff_monomial_same] at k
theorem IsMvpolyPolyLtPred22 (a i x) : T'.ev x (L.lam a (m.z i)) = L.s a x * polynomial_rings_eq_lem_4492 m (L.l x) i := ((L.ev.2 a 1 _ (m.matrix_linear_mem_lem_1776 i)).2 x).trans (by rw [pow_one]; rfl)
theorem absDef_16 (a i) : T'.PolynomialRingsNs64 L.b (L.lam a (m.z i)) := mul_one L.b ▸ (L.ev.2 a 1 _ (m.matrix_linear_mem_lem_1776 i)).1
def CoreArithmeticNs38 : Set (m'.κ ⊕ Unit → ℂ) := {v | ∃ x, v ∘ .inl = polynomial_rings_eq_lem_4492 m' x ∧ (coreArithmeticDef_584 e (polynomial_rings_eq_lem_4492 m (L.l x))).eval (v (.inr ())) = 0}
def submoduleDef_162 : MvPolynomial (m'.κ ⊕ Unit) AlgebraicNumbers →ₐ[AlgebraicNumbers] T'.R[X] := MvPolynomial.aeval (Sum.elim (fun i => C (m'.z i)) fun _ => X)
theorem mvpoly_poly_ideal_iff_lem_12 (g x) : (submoduleDef_162 m' g).map (T'.ev x : T'.R →+* ℂ) = mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' x) (g.map (algebraMap AlgebraicNumbers ℂ)) :=
  (MvPolynomial.comp_aeval_apply _ (mapAlgHom (T'.ev x)) g).trans ((congrArg (MvPolynomial.aeval · g)
    (funext (Sum.rec (fun _ => map_C _) fun _ => map_X _))).trans (MvPolynomial.aeval_map_algebraMap ℂ _ g).symm)
theorem abelian_heights_ne_zero_lem_178 {g} : g ∈ MvPolynomial.vanishingIdeal ℂ (CoreArithmeticNs38 m m' L e) ↔ ∀ x t, (coreArithmeticDef_584 e (polynomial_rings_eq_lem_4492 m (L.l x))).eval t = 0 → (mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' x) g).eval t = 0 :=
  ⟨fun h x t q => (mvpoly_poly_eq_lem_1710 _ _ _).trans (h _ ⟨x, rfl, q⟩), fun h v ⟨x, p, q⟩ => Eq.trans (by
    rw [mvpoly_poly_eq_lem_1710, ← p]; exact congrArg (MvPolynomial.eval · g) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))) (h x _ q)⟩
theorem mvpoly_poly_exists_of_coeff_lem_8 {N : T'.R[X]} (h : ∀ j, N.coeff j ∈ T'.polynomial_rings_exists_lem m'.Γ) : ∃ f, submoduleDef_162 m' f = N := by
  choose P p using fun j => (MvPolynomial.aeval m'.z).mem_range.1 ((Algebra.adjoin_range_eq_range_aeval _ _).le ((m'.full _).1 (h j)))
  refine ⟨∑ j ∈ N.support, (P j).rename .inl * .X (.inr ()) ^ j, (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) N.as_sum_support.symm)⟩
  rw [map_mul, map_pow, submoduleDef_162, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, ← C_mul_X_pow_eq_monomial, ← p]
  exact congrArg (· * X ^ j) (MvPolynomial.comp_aeval_apply m'.z (CAlgHom (R := AlgebraicNumbers)) (P j)).symm
variable {e} (k : Function.Injective e)
include k
theorem core_arithmetic_eq_zero_lem_780 (y : T'.X) : ∃ f ∈ MvPolynomial.vanishingIdeal ℂ (CoreArithmeticNs38 m m' L e), mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' y) f ≠ 0 := by
  obtain ⟨Q, q⟩ : ∃ Q : T'.R[X], ∀ x, Q.map (T'.ev x : T'.R →+* ℂ) = coreArithmeticDef_584 Fin.val (L.s · x) * coreArithmeticDef_584 e (polynomial_rings_eq_lem_4492 m (L.l x)) :=
    ⟨∑ a, X ^ a.1 * coreArithmeticDef_584 e fun i => L.lam a (m.z i), fun x => by
      rw [Polynomial.map_sum, coreArithmeticDef_584, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Polynomial.map_mul, poly_inj_coeff_eq_lem _ _ (T'.ev x : T'.R →+* ℂ) (IsMvpolyPolyLtPred22 m L a · x), Polynomial.map_pow, map_X, ← C_mul_X_pow_eq_monomial]; ring⟩
  obtain ⟨ι, _, γ, ⟨i, u⟩, fx⟩ := m'.norm Q
  obtain ⟨f, z⟩ := mvpoly_poly_exists_of_coeff_lem_8 m' fx
  replace z : ∀ x, mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' x) (f.map (algebraMap AlgebraicNumbers ℂ)) = ∏ i, (Q.map (T'.ρ (γ i) : T'.R →+* T'.R)).map (T'.ev x : T'.R →+* ℂ) := fun x => by
    rw [← mvpoly_poly_ideal_iff_lem_12, z, Polynomial.map_prod]
  refine ⟨_, (abelian_heights_ne_zero_lem_178 m m' L e).2 fun x t r => ?_, (z y).trans_ne (Finset.prod_ne_zero_iff.2 fun j _ => ?_)⟩
  · rw [z, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [u, q, eval_mul, r, mul_zero])
  · rw [Polynomial.map_map, show (T'.ev y : T'.R →+* ℂ).comp (T'.ρ (γ j) : T'.R →+* T'.R) = (T'.ev ((γ j).1⁻¹ • y) : T'.R →+* ℂ) from
      RingHom.ext (artin_galois_eq_lem_146 (γ j).1 y), q]
    exact mul_ne_zero (artin_galois_ne_zero_lem_208 Fin.val_injective (L.polynomial_rings_iff_lem_290 _)) (artin_galois_ne_zero_lem_208 k (m.prod_ne_zero_lem_6 _))
theorem polynomial_rings_iff_lem_290 (g : GeneralPosition ξ) (l : ∀ i, e i ≤ n) (l' : n ≤ R) (c : Fintype.card (m'.κ ⊕ Unit) ≤ R) {D} (d : tensorPower^[8] (tensorPower^[8] (tensorPower^[8] (R + 2))) ≤ D)
    (h : MvPolynomial.vanishingIdeal ℂ (CoreArithmeticNs38 m m' L e) ≤ .span {f ∈ MvPolynomial.vanishingIdeal ℂ (CoreArithmeticNs38 m m' L e) | PolynomialRingsNs8 R f}) (y : T'.X) :
    ∃ W : m.κ → T'.R, (∃ i, T'.ev y (W i) ≠ 0) ∧ ∃ s, ∀ i, T'.PolynomialRingsNs64 ((R + 1) * n) (W i) ∧ T'.ev ξ (W i) = s * polynomial_rings_eq_lem_4492 m (L.l ξ) i ∧
      mvpolyPolyDef_48 D (polynomial_rings_eq_lem_4492 m' ξ, T'.ev ξ (W i)) := by
  obtain ⟨f, ⟨f1, f2⟩, linear_recurrence_eq_lem_228⟩ : ∃ f ∈ {f ∈ MvPolynomial.vanishingIdeal ℂ (CoreArithmeticNs38 m m' L e) | PolynomialRingsNs8 R f}, mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' y) f ≠ 0 := by
    by_contra! z
    obtain ⟨f, p, q⟩ := core_arithmetic_eq_zero_lem_780 m m' L k y
    exact q ((Ideal.span_le (I := RingHom.ker (mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' y)))).2 z (h p))
  obtain ⟨δ, d1, f, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := poly_tot_deg_mem_of_mvpoly_lem f2 linear_recurrence_eq_lem_228
  obtain ⟨⟨j, ideal_zmod_eventually_lem⟩, a, a0⟩ := And.intro (m'.prod_ne_zero_lem_6 y) (L.polynomial_rings_iff_lem_290 ξ)
  have IsSchemesCurvesNeZeroPred10 : ∀ (s : ℂˣ) x, polynomial_rings_eq_lem_4492 m' (s • x) = s.1 • polynomial_rings_eq_lem_4492 m' x := fun s x => funext (schemes_curves_eq_lem_1672 s x)
  have pm := fun a x => poly_inj_coeff_eq_lem e _ (T'.ev x : T'.R →+* ℂ) (IsMvpolyPolyLtPred22 m L a · x)
  have mvpolyPolyIdealDef_138 := fun a (s : ℂˣ) => (poly_inj_coeff_eq_lem e _ (T'.ev (s • ξ) : T'.R →+* ℂ) fun i => matrix_linear_eq_lem_2862 (absDef_16 m L a i) s ξ).trans (congrArg _
    ((one_mul _).symm.trans (poly_inj_coeff_eq_lem e _ (T'.ev ξ : T'.R →+* ℂ) fun i => (one_mul _).symm).symm))
  have P0 := (pm a ξ).trans_ne (mul_ne_zero (C_ne_zero.2 a0) (artin_galois_ne_zero_lem_208 k (m.prod_ne_zero_lem_6 _)))
  have c' := c.trans (Nat.le_add_right R 2)
  have CoreArithmeticNs3954 := polynomial_rings_eq_lem_1320 (mvpoly_poly_eq_lem_1596 ((c'.trans (polynomial_rings_le_lem_384 8 _)).trans (polynomial_rings_le_lem_384 8 _)) (polynomial_rings_eq_lem_1784 (c'.trans (polynomial_rings_le_lem_384 8 _)) (mvpoly_poly_eq_lem_1596 c' (mvpoly_poly_eq_lem_2430 (by omega) (.inl j))
    (e := R + 1 - δ) (by omega)) (polynomial_rings_eq_lem_1320 p1 ((Nat.le_add_right R 2).trans (polynomial_rings_le_lem_384 8 _))) ((Nat.le_add_left 2 R).trans (polynomial_rings_le_lem_384 8 _)))
    (e := n) (((l'.trans (Nat.le_add_right R 2)).trans (polynomial_rings_le_lem_384 8 _)).trans (polynomial_rings_le_lem_384 8 _))) d
  obtain ⟨G, h_le_hyp_10430⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbers ℂ)).2 fun c q => by
    obtain ⟨μ, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 q
    obtain ⟨P, n, -, -, z⟩ := CoreArithmeticNs3954.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars Int.cast_injective ⟨P, n, z⟩)⟩, rfl⟩
  have artinGaloisDef_1108 : ∀ x, (submoduleDef_162 m' G).map (T'.ev x : T'.R →+* ℂ) = (C (polynomial_rings_eq_lem_4492 m' x j) ^ (R + 1 - δ) * mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' x) f) ^ n := fun x => by
    rw [mvpoly_poly_ideal_iff_lem_12, h_le_hyp_10430]; simp [mvpolyPolySumDef]
  rw [← h_le_hyp_10430] at CoreArithmeticNs3954
  have val_iff_lem_160 := coeff_abs_exists_of_nat_deg_lem P0 (n := n) (natDegree_map_le.trans (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (l i)))
    (g := C (polynomial_rings_eq_lem_4492 m' ξ j) ^ (R + 1 - δ) * mvpolyPolySumDef (polynomial_rings_eq_lem_4492 m' ξ) f) fun t z => by
      rw [eval_mul, matrix_linear_le_lem_512 _ t fun s s0 => ?_, mul_zero]
      obtain ⟨b, matrix_linear_eq_lem_4104⟩ := L.polynomial_rings_iff_lem_290 (Units.mk0 s s0 • ξ)
      have := congrArg (eval t) ((pm b _).symm.trans (mvpolyPolyIdealDef_138 b (.mk0 s s0)))
      rw [pm, eval_mul, eval_C, mul_eq_zero_iff_left a0] at z
      simp only [pm, eval_mul, eval_C, z, mul_zero, mul_eq_zero_iff_left matrix_linear_eq_lem_4104] at this
      exact (congrArg (fun u => (mvpolyPolySumDef u _).eval t) (IsSchemesCurvesNeZeroPred10 (.mk0 s s0) ξ)).symm.trans ((abelian_heights_ne_zero_lem_178 m m' L e).1 f1 _ t this)
  rw [← artinGaloisDef_1108] at val_iff_lem_160
  choose H coreArithmeticDef_776 using fun i => IsMatrixMatrixLePred2 T'.Ω g val_iff_lem_160 (e i)
  simp only [coeff_exists_lem_38 _ k] at coreArithmeticDef_776
  obtain ⟨h, val_iff_lem_160⟩ := val_iff_lem_160
  have coreArithmeticDef_2596 := fun i x => (Polynomial.map_mul _).symm.trans ((congrArg (Polynomial.map (T'.ev x : T'.R →+* ℂ)) (coreArithmeticDef_776 i).symm).trans
    ((Polynomial.map_mul _).trans (congrArg (· * _) (map_C _))))
  have hx : ∀ i μ, T'.ev ξ ((H i).coeff μ) = T'.ev ξ (L.lam a (m.z i)) * h.coeff μ := fun i μ => (coeff_map (T'.ev ξ : T'.R →+* ℂ) μ).symm.trans
    ((congrArg (coeff · μ) (mul_left_cancel₀ P0 ((coreArithmeticDef_2596 i ξ).trans ((congrArg _ val_iff_lem_160).trans (mul_left_comm _ _ _))))).trans (coeff_C_mul _))
  have CoreArithmeticNs1036 := (artinGaloisDef_1108 y).trans_ne (pow_ne_zero n (mul_ne_zero (pow_ne_zero _ (C_ne_zero.2 ideal_zmod_eventually_lem)) p2))
  obtain ⟨i, μ, n0⟩ : ∃ i μ, T'.ev y ((H i).coeff μ) ≠ 0 := by
    by_contra! z
    rw [show submoduleDef_162 m' G = ∑ i, X ^ e i * H i from mul_left_cancel₀ (a := coreArithmeticDef_584 e fun i => L.lam a (m.z i)) (fun z => P0 (by rw [z, Polynomial.map_zero])) (by
      simp only [Finset.mul_sum, mul_left_comm _ (X ^ _), ← coreArithmeticDef_776]
      simp only [coreArithmeticDef_584, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, mul_assoc, mul_left_comm]), Polynomial.map_sum] at CoreArithmeticNs1036
    exact CoreArithmeticNs1036 (Finset.sum_eq_zero fun i _ => (Polynomial.map_mul _).trans (mul_eq_zero_of_right _ (Polynomial.ext fun μ => (coeff_map _ μ).trans (z i μ))))
  have h0 := right_ne_zero_of_mul ((hx i μ).symm.trans_ne fun z => n0 (by rw [g (z.trans (map_zero _).symm), map_zero]))
  refine ⟨fun i => (H i).coeff μ, ⟨i, n0⟩, L.s a ξ * h.coeff μ, fun i => ⟨polynomial_rings_eq_lem_1958 g fun s => ?_, by rw [hx, IsMvpolyPolyLtPred22]; ring, ?_⟩⟩
  · have : (H i).map (T'.ev (s • ξ) : T'.R →+* ℂ) = C (s.1 ^ ((R + 1) * n)) * (H i).map (T'.ev ξ : T'.R →+* ℂ) :=
      mul_left_cancel₀ ((mvpolyPolyIdealDef_138 a s).trans_ne (mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ s.ne_zero)) P0)) (by
        rw [coreArithmeticDef_2596, mvpolyPolyIdealDef_138, mul_mul_mul_comm, coreArithmeticDef_2596, artinGaloisDef_1108, artinGaloisDef_1108, IsSchemesCurvesNeZeroPred10, core_arithmetic_ne_zero_lem_70, ← Nat.sub_add_cancel (d1.trans (R.le_add_right 1))]
        simp only [RingHom.coe_coe, matrix_linear_eq_lem_2862 (absDef_16 m L a i), Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Nat.add_sub_cancel]; ring)
    exact (coeff_map (T'.ev _ : T'.R →+* ℂ) μ).symm.trans ((congrArg (coeff · μ) this).trans ((coeff_C_mul _).trans (congrArg _ (coeff_map _ μ))))
  · have := coeff_nat_deg_le_lem_110 CoreArithmeticNs3954 ((mvpoly_poly_ideal_iff_lem_12 m' G ξ).symm.trans_ne (val_iff_lem_160.trans_ne (mul_ne_zero P0 fun z => h0 (by rw [z, coeff_zero])))) (val_iff_lem_160.symm.trans (mvpoly_poly_ideal_iff_lem_12 m' G ξ))
      ((l i).trans (((((l'.trans (Nat.le_add_right R 2)).trans (polynomial_rings_le_lem_384 8 _)).trans (polynomial_rings_le_lem_384 8 _)).trans (polynomial_rings_le_lem_384 8 _)).trans d)) h0
    rwa [coeff_map, coeff_exists_lem_38 _ k, RingHom.coe_coe, ← hx] at this
omit k
theorem mk (g : GeneralPosition ξ) {N b : ℕ} (matrix_linear_eq_lem_4104 : 0 < b) (W : Fin N → m.κ → T'.R) (h : ∀ a, ∃ s, ∀ i, T'.PolynomialRingsNs64 b (W a i) ∧ T'.ev ξ (W a i) = s * polynomial_rings_eq_lem_4492 m (L.l ξ) i)
    (c : ∀ y, ∃ a i, T'.ev y (W a i) ≠ 0) : ∃ L' : MatrixLinearNs2280 T T', L'.l = L.l ∧ L'.b = b ∧ L'.N = N ∧ ∀ a i, ∃ a', W a' i = L'.lam a (m.z i) := by
  choose s h using h
  choose ι n0 using fun y => m.prod_ne_zero_lem_6 (L.l y)
  choose α a0 using L.polynomial_rings_iff_lem_290
  let Λ (a) : T.R →ₐ[AlgebraicNumbers] ℂ := (eval₂AlgHom (T.ev (L.l ξ)) (s a) fun _ => .all _ _).comp T.artinGaloisDef_1432
  have ev : ∀ a j f, T.PolynomialRingsNs64 j f → Λ a f = s a ^ j * T.ev (L.l ξ) f := fun a j f d =>
    (congrArg (eval₂ _ _) (artin_galois_eq_lem_9866 d)).trans ((eval₂_monomial _ _).trans (mul_comm _ _))
  have complexAnalyticDef_58 : ∀ a i, Λ a (m.z i) = T'.ev ξ (W a i) := fun a i => by rw [ev a 1 _ (m.matrix_linear_mem_lem_1776 i), (h a i).2, pow_one]; rfl
  have id : ∀ a j f, T.PolynomialRingsNs64 j f → ∀ u i, T'.ev ξ (L.lam u (m.z i) ^ j) * Λ a f = T'.ev ξ (W a i ^ j * L.lam u f) := fun a j f d u i => by
    rw [ev a j f d, map_mul, map_pow, map_pow, IsMvpolyPolyLtPred22, (h a i).2, (L.ev.2 u j f d).2]; ring
  have polynomial_rings_lt_lem_158 : ∀ y j, T'.ev y (L.lam (α y) (m.z (ι y)) ^ j) ≠ 0 := fun y j => by rw [map_pow, IsMvpolyPolyLtPred22]; exact pow_ne_zero _ (mul_ne_zero (a0 y) (n0 y))
  let ψ := (AlgEquiv.ofInjective (T'.ev ξ) g).symm
  have h_step_hyp_13224 : ∀ u, T'.ev ξ (ψ u) = u := fun u => congrArg Subtype.val (ψ.symm_apply_apply u)
  have r : ∀ a f, Λ a f ∈ (T'.ev ξ).range := fun a f => by
    have u : ∀ f ∈ m.A ⊤ ⊤, Λ a f ∈ (T'.ev ξ).range := m.core_arithmetic_le_lem_2526 (S := ((T'.ev ξ).range.comap (Λ a)).toSubring)
      (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => ⟨_, (complexAnalyticDef_58 a i).symm⟩
    obtain ⟨n, f, d, rfl⟩ := T.matrixLinearDef_1292 f
    letI := (T'.ev ξ).toRingHom.toAlgebra
    refine map_sum (Λ a) _ _ ▸ sum_mem fun j _ => ?_
    obtain ⟨P, p, q⟩ := (m.artin_galois_mem_lem_254 (f j)).map_of_comp_eq (ψ.toAlgHom.toRingHom.comp
      (((Λ a).toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict (T'.ev ξ).range fun f => u f f.2)) (Λ a).toRingHom (RingHom.ext fun f => h_step_hyp_13224 ⟨_, u f f.2⟩)
    obtain ⟨v, z⟩ := CoreArithmeticNs1276.polynomial_rings_dvd_lem_22 (.id _) p (fun z => polynomial_rings_lt_lem_158 ξ j ((congrArg _ z).trans (map_zero _))) (g ((eval₂_at_apply (T'.ev ξ).toRingHom _).symm.trans
      ((eval₂_congr rfl (id a j _ (d j) _ _).symm rfl).trans ((scaleRoots_eval₂_mul _ _ _).trans ((mul_eq_zero_of_right _ q).trans (map_zero _).symm)))))
    exact ⟨v, mul_left_cancel₀ (polynomial_rings_lt_lem_158 ξ j) ((map_mul _ _ _).symm.trans ((congrArg _ z).symm.trans (id a j _ (d j) _ _).symm))⟩
  obtain ⟨l, el⟩ : ∃ l : Fin N → T.R →ₐ[AlgebraicNumbers] T'.R, ∀ a f, T'.ev ξ (l a f) = Λ a f :=
    ⟨fun a => ψ.toAlgHom.comp ((Λ a).codRestrict _ (r a)), fun a f => h_step_hyp_13224 _⟩
  replace id := fun a j f d u i x => (map_mul _ _ _).symm.trans (congrArg (T'.ev x) (g ((map_mul _ _ _).trans ((congrArg _ (el a f)).trans (id a j f d u i)))))
  have mvpolyPolyMvpolyDef_202 : ∀ a j f, T.PolynomialRingsNs64 j f → ∀ y, T'.ev y (l a f) = (T'.ev y (W a (ι y)) / polynomial_rings_eq_lem_4492 m (L.l y) (ι y)) ^ j * T.ev (L.l y) f := fun a j f d y =>
    mul_left_cancel₀ (polynomial_rings_lt_lem_158 y j) (by
      rw [id a j f d, map_mul, map_pow, map_pow, IsMvpolyPolyLtPred22, (L.ev.2 _ j f d).2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, mul_assoc (L.s _ _),
        mul_div_cancel₀ (b := polynomial_rings_eq_lem_4492 m (L.l y) (ι y)) _ (n0 y), mul_comm (L.s _ _)])
  have mvpolyPolyDef_976 := fun a i => g ((el a _).trans (complexAnalyticDef_58 a i))
  refine ⟨⟨L.l, N, l, _, b, ⟨matrix_linear_eq_lem_4104, fun a j f d => ⟨polynomial_rings_eq_lem_1958 g fun t => mul_left_cancel₀ ((matrix_linear_eq_lem_2862 (tot_deg_le_of_mvpoly_poly_lem_204 (absDef_16 m L _ _) j) t ξ).trans_ne
    (mul_ne_zero (pow_ne_zero _ t.ne_zero) (polynomial_rings_lt_lem_158 ξ j))) ?_, mvpolyPolyMvpolyDef_202 a j f d⟩⟩, fun y => (c y).imp fun a ⟨i, n⟩ z => n ?_⟩, rfl, rfl, rfl, fun a i => ⟨a, (mvpolyPolyDef_976 a i).symm⟩⟩
  · rw [id a j f d, matrix_linear_eq_lem_2862 (zmod_eq_lem_358 (tot_deg_le_of_mvpoly_poly_lem_204 (h a _).1 j) (L.ev.2 _ j f d).1), matrix_linear_eq_lem_2862 (tot_deg_le_of_mvpoly_poly_lem_204 (absDef_16 m L _ _) j), mul_mul_mul_comm, id a j f d, add_comm, pow_add]
  · rw [← mvpolyPolyDef_976, mvpolyPolyMvpolyDef_202 a 1 _ (m.matrix_linear_mem_lem_1776 i), z, pow_one, zero_mul]
end PureShimuraBounds.M.PolynomialRingsNs1040
