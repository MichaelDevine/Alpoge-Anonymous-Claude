import Proofs.MatrixLinear.WMatrixLinearEq

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs14.W.CoreArithmeticNs2740
open Polynomial Set Function PureShimura.PolynomialRingsNs2190 PureShimura.ArtinGaloisNs1350
variable {a : ComplexAnalyticNs58} {k j : ℕ} {h : a.H} {γ : a.G} {S : CoreArithmeticNs2740 a k} {x : S.F} {P : S.R} {κ : Type} {Z : κ → a.H} {V : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {e : ℕ} {χ : Finset (κ →₀ ℕ)}

theorem coeff_mem_lem_142 (u : S.MatrixLinearNs910 (k * j) x h) (f : a.j γ ^ (k * j) * a.π γ h = h) (e : P.1 = monomial j x) : S.matrixLinearDef_204 γ P = P :=
  Subtype.ext ((S.matrix_linear_eq_lem_5440 γ e).trans (by rw [((u.idealIdealDef γ).eq u).1 f, e]))
theorem coeff_eq_lem_44 {A : Subgroup a.G} (f : ∀ γ ∈ A, S.matrixLinearDef_204 γ P = P) (i : ℕ) : a.ArtinGaloisNs1316 A (k * i) ((S.r P).coeff i) := fun γ m =>
  (((coeff_eq_lem_472 P i).idealIdealDef γ).eq (coeff_eq_lem_472 P i)).2 (by
    rw [pow_mul, ← coeff_eq_lem_174]; exact congrArg (fun Q : S.R => Q.1.coeff i) (f γ m))
theorem matrix_linear_ne_zero_lem_152 {u : S.F} (h : ∀ i, π (V i) * u = V i) (i l : κ) : π (V i / V l) = V i / V l := by
  by_cases z : u = 0
  · simp [show V l = 0 by rw [← h l, z, mul_zero]]
  rw [map_div₀, ← mul_div_mul_right _ _ z, h, h]
theorem MatrixLinearNs910.core_arithmetic_eq_lem_300 {w : ℕ} {y : S.F} {g : a.H} (u : S.MatrixLinearNs910 w x h) (v : S.MatrixLinearNs910 w y g) (n : g ≠ 0) : S.ψ (x / y) * S.ι g = S.ι h := by
  rw [u, v, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (mt v.z.2 n)]
variable (S) in
def IsSumExistsPred (y : a.Y) : Subring S.M where
  carrier := {m | ∃ j b g f, S.MatrixLinearNs910 (k * j) b g ∧ a.ev y g ≠ 0 ∧ m * S.ι g = S.ι f}
  mul_mem' := by
    rintro _ _ ⟨_, _, _, f, u, n, p⟩ ⟨_, _, _, f', v, n', q⟩
    exact ⟨_, _, _, f * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by rw [map_mul, map_mul, ← p, ← q]; ring⟩
  add_mem' := by
    rintro _ _ ⟨_, _, g, f, u, n, p⟩ ⟨_, _, g', f', v, n', q⟩
    exact ⟨_, _, _, f * g' + g * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by simp only [map_mul, map_add, ← p, ← q]; ring⟩
  one_mem' := ⟨0, 1, 1, 1, by simp [MatrixLinearNs910], by simp, one_mul _⟩
  zero_mem' := ⟨0, 1, 1, 0, by simp [MatrixLinearNs910], by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨_, _, _, f, u, n, p⟩
    exact ⟨_, _, _, -f, u, n, by rw [neg_mul, p, map_neg]⟩
theorem matrix_det_mem_lem_24 {y : a.Y} {t : Fin a.n → S.M} (h : ∀ b, t b ∈ S.IsSumExistsPred y) : S.artinGaloisDef_26 t ∈ S.IsSumExistsPred y := by
  rw [AbelianHeightsNs16.artinGaloisDef_26, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
  obtain ⟨_, _, g, f, u, n, p⟩ := h b
  refine ⟨_, _, _, a.d (σ b) f * g - f * a.d (σ b) g, mul_add k _ _ ▸ u.mul u, by simp [n], ?_⟩
  simp only [map_mul, map_sub, ← (S.deriv_sum_eq_of_coeff_lem _).2, ← p, (S.deriv_sum_eq_of_coeff_lem _).1.2, Matrix.of_apply, RingHom.id_apply]
  ring
variable (S) in
def CoreArithmeticNs16 (y : a.Y) : Subalgebra AlgebraicNumbers S.F :=
  { (S.IsSumExistsPred y).comap S.ψ with algebraMap_mem' := fun c => ⟨0, 1, 1, _, by simp [MatrixLinearNs910], by simp, by simpa [MatrixLinearNs910] using (S.matrix_linear_eq_lem_6336 c).symm⟩ }
theorem core_arithmetic_eq_lem_236 {N : Type} [CommRing N] [Algebra AlgebraicNumbers N] (y : S.X) (τ : S.R →ₐ[AlgebraicNumbers] N) (u : ∀ g, ev y g ≠ 0 → IsUnit (τ g)) :
    (∀ c : S.CoreArithmeticNs16 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1) ∧
      ∃ θ : S.CoreArithmeticNs16 y.2 →ₐ[AlgebraicNumbers] N, ∀ c (f g : S.R), C c.1 * g.1 = f.1 → θ c * τ g = τ f := by
  have q : ∀ c : S.CoreArithmeticNs16 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1 := fun ⟨c, j, b, g, f, v, n, p⟩ =>
    ⟨MatrixLinearNs910.prod_eq_lem_2 (j := j) (x := c * b) (h := f) (by rw [MatrixLinearNs910, ← p, v, map_mul, mul_assoc]), v.prod_eq_lem_2, (matrix_linear_iff_lem_1062 v rfl y).trans_ne
      (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero)), C_mul_monomial⟩
  obtain ⟨θ, t⟩ := matrix_linear_eq_of_inj_lem_16 (i := S.R.val.toRingHom) Subtype.val_injective (C.comp (S.CoreArithmeticNs16 y.2).val.toRingHom) τ.toRingHom
    fun c => (q c).imp fun f => .imp fun g w => ⟨u g w.1, w.2⟩
  exact ⟨q, ⟨θ, fun c => by simpa using t (algebraMap AlgebraicNumbers _ c) (algebraMap AlgebraicNumbers _ c) 1 (mul_one _)⟩, t⟩
theorem matrix_linear_eq_lem_5932 (r : ∀ i, S.MatrixLinearNs910 (k * 1) (V i) (Z i)) {I : Fin (a.n + 1) → κ} (n : Z (I 0) ≠ 0) : S.MatrixLinearNs910 (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.matrix_det_sum_eq_lem (fun b => V (I b.succ) / V (I 0)) ^ k) (a.deriv_dvd_lem (Z ∘ I) ^ k) := by
  rw [MatrixLinearNs910, map_pow, S.artin_galois_eq_lem_1574 (f := Z ∘ I) n fun i => (r (I i)).core_arithmetic_eq_lem_300 (r _) n, S.det_eq_lem_146, comp_apply, r, map_mul, map_pow, map_pow]
  ring
theorem sumDef_528 (r : ∀ i, S.MatrixLinearNs910 (k * 1) (V i) (Z i)) (y : S.X) {I : Fin (a.n + 1) → κ} (n : a.ev y.2 (Z (I 0)) ≠ 0)
    (n' : a.ev y.2 (a.deriv_dvd_lem (Z ∘ I)) ≠ 0) : ∃! τ : S.R →ₐ[AlgebraicNumbers] MvPowerSeries (Fin a.n) ℂ,
      (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧ τ (r (I 0)).prod_eq_lem_2 = .C (ev y (r (I 0)).prod_eq_lem_2) ∧
        ∀ b, τ (r (I b.succ)).prod_eq_lem_2 = .C (ev y (r (I b.succ)).prod_eq_lem_2) + .X b := by
  have z0 : Z (I 0) ≠ 0 := fun z => n (by rw [z, map_zero])
  have v0 := mt (r _).z.2 z0
  have w := S.artin_galois_eq_lem_1574 (f := Z ∘ I) z0 fun i => (r (I i)).core_arithmetic_eq_lem_300 (r _) z0
  have o := right_ne_zero_of_mul (w.symm.trans_ne (S.matrix_linear_ne_zero_of_matrix_lem_2 fun z => n' (by rw [z, map_zero])))
  obtain ⟨D, co⟩ := S.artinGaloisDef_50 S.cof o
  have m : ∀ {j x h}, S.MatrixLinearNs910 (k * j) x h → x / V (I 0) ^ j ∈ S.CoreArithmeticNs16 y.2 := fun {j} _ _ u =>
    have := (mul_one k ▸ r (I 0) :).pow j
    ⟨j, _, _, _, this, by simp [n], u.core_arithmetic_eq_lem_300 this (pow_ne_zero _ z0)⟩
  have h1 := fun b : Fin a.n => (pow_one (V (I 0)) ▸ m (r (I b.succ)) :)
  have s0 := (matrix_linear_iff_lem_1062 (P := (r (I 0)).prod_eq_lem_2) (r _) rfl y).trans_ne (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero))
  have e1 : ∀ b : Fin a.n, C (V (I b.succ) / V (I 0)) * (r (I 0)).prod_eq_lem_2.1 = (r (I b.succ)).prod_eq_lem_2.1 := fun b =>
    C_mul_monomial.trans (congrArg _ (div_mul_cancel₀ _ v0))
  have e2 : ∀ {j x h} (u : S.MatrixLinearNs910 (k * j) x h), C (x / V (I 0) ^ j) * ((r (I 0)).prod_eq_lem_2 ^ j).1 = u.prod_eq_lem_2.1 := fun u => by
    simp [MatrixLinearNs910.prod_eq_lem_2, monomial_pow, C_mul_monomial, v0]
  obtain ⟨q, ε, hε⟩ := core_arithmetic_eq_lem_236 y (ev y) fun _ => Ne.isUnit
  obtain ⟨θ, ⟨t0, t1, t2⟩, un⟩ := co.matrix_linear_eq_lem_5264 (S.CoreArithmeticNs16 y.2) h1 (fun b c u => by
    have := co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.deriv_sum_eq_of_coeff_lem p).1.1], by simp [(S.deriv_sum_eq_of_coeff_lem p).1.2]⟩) S.ψ.injective
      (update (fun b => V (I b.succ) / V (I 0)) b c)
    rw [show (Matrix.of fun p l => D p (update (fun b => V (I b.succ) / V (I 0)) b c l)) =
      (1 : Matrix _ _ _).updateCol b fun p => D p c from Matrix.ext fun p l => by
        simp only [Matrix.of_apply, update_apply, Matrix.updateCol_apply, apply_ite (D p), co.dt, Matrix.one_apply, eq_comm],
      ← Matrix.cramer_apply, Matrix.cramer_one] at this
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 S.nu_2.1
    refine (congrArg (· ∈ S.IsSumExistsPred y.2) ((inv_mul_eq_iff_eq_mul₀ o).2 this)).mp (mul_mem ⟨_, _, _, Z (I 0) ^ (a.n + 1) *
      a.deriv_dvd_lem (Z ∘ I) ^ l, matrix_linear_eq_lem_5932 r z0, by simp [n'], ?_⟩ (matrix_det_mem_lem_24 fun i => ?_))
    · rw [inv_mul_eq_iff_eq_mul₀ o, congrArg (a.deriv_dvd_lem (Z ∘ I) ^ ·) hl, pow_succ', map_mul, w, map_mul, map_pow _ (Z _), comp_apply]
      ring
    · rw [update_apply]
      split_ifs
      exacts [u, h1 i]) ε (inv_ne_zero s0)
  have key : ∀ τ : S.R →ₐ[AlgebraicNumbers] MvPowerSeries (Fin a.n) ℂ, (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧
      τ (r (I 0)).prod_eq_lem_2 = .C (ev y (r (I 0)).prod_eq_lem_2) ∧ (∀ b, τ (r (I b.succ)).prod_eq_lem_2 = .C (ev y (r (I b.succ)).prod_eq_lem_2) + .X b) →
      ∀ {j x h} (u : S.MatrixLinearNs910 (k * j) x h), τ u.prod_eq_lem_2 = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).prod_eq_lem_2) ^ j := fun τ ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ _ _ _ u => by
    obtain ⟨-, θ', t⟩ := core_arithmetic_eq_lem_236 y τ fun g n => MvPowerSeries.isUnit_iff_constantCoeff.2 ((p1 g).trans_ne n).isUnit
    rw [← t ⟨_, m u⟩ _ _ (e2 u), map_pow, p2, ← un θ'.toRingHom ⟨fun c => (θ'.commutes c).trans
      (show algebraMap ℂ _ c.1 = _ from MvPowerSeries.algebraMap_apply), fun c => (q c).elim fun f ⟨g, n, e⟩ => mul_right_cancel₀ n (by
      rw [hε c f g e, ← p1, ← p1, ← map_mul, ← t c f g e]; rfl), fun b => (s0.isUnit.map MvPowerSeries.C).mul_right_cancel (by
      rw [add_mul, mul_right_comm, ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul, ← core_arithmetic_ne_zero_lem_70,
        ← p2, ← t ⟨_, h1 b⟩ _ _ (e1 b)]; rfl)⟩]
    rfl
  refine existsUnique_of_exists_of_unique ?_ fun τ τ' u v => AlgHom.ext fun f => by
    rw [mvpoly_poly_eq_lem_348 f, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (key τ u _).trans (key τ' v _).symm
  have core_arithmetic_eq_lem_18448 := map_injective (S.CoreArithmeticNs16 y.2).val.toRingHom Subtype.val_injective
  obtain ⟨μ, hμ⟩ := computable_abs_exists_lem (α := mapRingHom (S.CoreArithmeticNs16 y.2).val.toRingHom) core_arithmetic_eq_lem_18448 ((matrix_linear_eq_of_mvpoly_poly_lem_4 (.id _) (V (I 0))⁻¹).comp S.R.val.toRingHom) fun P =>
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, m (coeff_eq_lem_472 P i)⟩, ((coeff_eq_lem_174 _ _ _ _).trans (by rw [inv_pow, ← div_eq_mul_inv]; rfl)).symm⟩
  obtain ⟨τ, p⟩ : ∃ τ : S.R →+* MvPowerSeries (Fin a.n) ℂ, ∀ {j x h} (u : S.MatrixLinearNs910 (k * j) x h),
      τ u.prod_eq_lem_2 = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).prod_eq_lem_2) ^ j :=
    ⟨(eval₂RingHom θ (.C (ev y (r (I 0)).prod_eq_lem_2))).comp μ, fun {j} _ _ u => (congrArg (eval₂ _ _) (show μ u.prod_eq_lem_2 =
      monomial j ⟨_, m u⟩ from core_arithmetic_eq_lem_18448 ((hμ _).trans ((matrix_linear_eq_lem_3928 _ _ _ _).trans (by simp [div_eq_mul_inv]))))).trans
        (eval₂_monomial _ _)⟩
  refine ⟨⟨τ, fun c => (p (S.matrix_linear_eq_lem_6336 c)).trans ?_⟩, fun f => ?_, (p _).trans ?_, fun b => (p _).trans ?_⟩
  · rw [pow_zero (MvPowerSeries.C _), mul_one]
    exact (congrArg θ (Subtype.ext (by simp))).trans ((t0 c).trans (MvPowerSeries.algebraMap_apply (R := ℂ)).symm)
  · rw [mvpoly_poly_eq_lem_348 f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (p _)).trans (by simp [t1, ← hε ⟨_, m (coeff_eq_lem_472 f i)⟩ _ _ (e2 _)])
  · rw [show (⟨_, m (r (I 0))⟩ : S.CoreArithmeticNs16 y.2) = 1 from Subtype.ext (by simp [v0]), map_one, one_mul, pow_one]
  · rw [show (⟨_, m (r (I b.succ))⟩ : S.CoreArithmeticNs16 y.2) = ⟨_, h1 b⟩ from Subtype.ext (by simp), t2, pow_one, add_mul, mul_right_comm,
      ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul]

variable [Fintype κ]
theorem mvpoly_poly_eq_lem_550 (r : ∀ i, S.MatrixLinearNs910 (k * 1) (V i) (Z i)) {Q : MvPolynomial κ AlgebraicNumbers} (q : Q.IsHomogeneous j) :
    (MvPolynomial.aeval (fun i => (r i).prod_eq_lem_2) Q).1 = monomial j (MvPolynomial.aeval V Q) := by
  rw [← C_mul_X_pow_eq_monomial, show C (MvPolynomial.aeval V Q) = _ from MvPolynomial.comp_aeval_apply V CAlgHom Q, ← matrix_linear_eq_of_mvpoly_poly_lem_112 q]
  exact (MvPolynomial.comp_aeval_apply _ S.R.val Q).trans (congrArg (MvPolynomial.aeval · Q)
    (funext fun i => C_mul_X_eq_monomial.symm))
theorem mvpoly_poly_eq_lem_1492 (r : ∀ i, S.MatrixLinearNs910 (k * 1) (V i) (Z i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j)
    (u : S.MatrixLinearNs910 (k * j) x (MvPolynomial.aeval Z Q)) (Λ : ℂ →ₗ[AlgebraicNumbers] AlgebraicNumbers) : MvPolynomial.aeval V (coeff_eq_lem_6 Λ Q) = Λ 1 • x := by
  obtain ⟨L, l⟩ := S.idealSumDef Λ
  rw [MatrixLinearNs910, artin_galois_eq_of_mvpoly_poly_lem_278 r q, mul_one, mul_left_inj' (pow_ne_zero _ S.prop_fld_754.1)] at u
  rw [← l.polynomial_rings_exists_lem_12, u, ← l, map_one, one_mul]
variable (Γ Z V e χ) in
structure MatrixLinearNs328 : Prop where
  re : ∀ i, S.MatrixLinearNs910 (k * 1) (V i) (Z i)
  op : Γ ∈ a.Op ∧ ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  polynomial_rings_iff_lem_218 : ∀ i, a.ArtinGaloisNs1316 Γ (k * 1) (Z i)
  full : ∀ j f, a.ArtinGaloisNs1316 Γ (k * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ f = MvPolynomial.aeval Z P
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  mvpolyPolyIdealDef_138 : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.ArtinGaloisNs1316 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  wz : ∀ y, ∃ I, a.ev y (Z (I 0)) ≠ 0 ∧ a.ev y (a.deriv_dvd_lem (Z ∘ I)) ≠ 0
  deg_lt_fld_2 : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  p1 : ∀ y, ∃ c ∈ χ, ∀ i ∈ c.support, a.ev y (Z i) ≠ 0
  p2 : ∀ w : κ → ℂ, (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) → (∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j →
    MvPolynomial.aeval Z P = 0 → MvPolynomial.aeval w P = 0) → ∃ y : S.X, ∀ i, w i = a.ev y.2 (Z i) * y.1.1 ^ 1
namespace MatrixLinearNs328
variable (m : MatrixLinearNs328 Z V Γ e χ)
include m
theorem polynomial_rings_exists_lem (g : γ ∈ Γ) (i : κ) : S.matrixLinearDef_204 γ (m.re i).prod_eq_lem_2 = (m.re i).prod_eq_lem_2 := coeff_mem_lem_142 (m.re i) (m.polynomial_rings_iff_lem_218 i γ g) rfl
theorem matrix_linear_iff_lem_466 (f : S.R) : (∀ γ ∈ Γ, S.matrixLinearDef_204 γ f = f) ↔ f ∈ Algebra.adjoin AlgebraicNumbers (range fun i => (m.re i).prod_eq_lem_2) := by
  refine ⟨fun u => ?_, fun u γ g => Algebra.adjoin_le (S := AlgHom.equalizer (S.matrixLinearDef_204 γ).toAlgHom (.id _ _))
    (range_subset_iff.2 (m.polynomial_rings_exists_lem g)) u⟩
  obtain ⟨Λ, l⟩ := (Algebra.linearMap AlgebraicNumbers ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap AlgebraicNumbers ℂ).injective)
  rw [mvpoly_poly_eq_lem_348 f]
  refine sum_mem fun i _ => (m.full i _ (coeff_eq_lem_44 u i)).elim fun Q q => artin_galois_le_lem_1782.2 ⟨coeff_eq_lem_6 Λ Q, Subtype.ext ?_⟩
  rw [mvpoly_poly_eq_lem_550 m.re (artin_galois_mem_lem_624 Λ q.1), mvpoly_poly_eq_lem_1492 m.re q.1 (q.2 ▸ coeff_eq_lem_472 f i), show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul]
  rfl
theorem sum_exists_lem_6 {A : Subgroup a.G} (o : A ∈ a.Op) (l : A ≤ Γ) (y y' : S.X) (u : ∀ f, (∀ γ ∈ A, S.matrixLinearDef_204 γ f = f) → ev y' f = ev y f) :
    ∃ g ∈ A, y' = g • y := by
  obtain ⟨g, b, p⟩ : ∃ g ∈ A, y'.2 = g • y.2 := by_contra fun n => by
    obtain ⟨i, f, f1, f2, linear_recurrence_eq_lem_228⟩ := m.mvpolyPolyIdealDef_138 A l _ _ fun g b p => n ⟨g, b, p⟩
    obtain ⟨_, c, x, h, q, w⟩ := S.log_height_log_le_lem_8 o (mul_comm i k ▸ mvpoly_poly_weighted_homog_eq_lem_16 f1 k)
    have : ∀ y : S.X, a.ev y.2 f ^ k * y.1.1 ^ i = ∑ l, c l * ev y (q l).1.prod_eq_lem_2 := fun y => by
      simp only [← map_pow, w, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc, fun l => matrix_linear_iff_lem_1062 (q l).1
        (P := (q l).1.prod_eq_lem_2) rfl y]
    refine mul_ne_zero (pow_ne_zero k f2) (pow_ne_zero i y'.1.ne_zero) ?_
    rw [this, Finset.sum_congr rfl fun l _ => congrArg _ (u _ fun γ g => Subtype.ext ((S.matrix_linear_eq_lem_5440 γ rfl).trans
      (congrArg _ ((q l).2 γ g)))), ← this, linear_recurrence_eq_lem_228, zero_pow S.nu_2.1.ne', zero_mul]
  obtain ⟨I, n, -⟩ := m.wz y'.2
  have := (u _ fun γ g => m.polynomial_rings_exists_lem (l g) (I 0)).trans (S.matrix_linear_eq_lem_3452 g _ y).symm
  rw [m.polynomial_rings_exists_lem (l b), matrix_linear_iff_lem_1062 (m.re _) rfl, matrix_linear_iff_lem_1062 (m.re _) rfl, pow_one, pow_one] at this
  exact ⟨g, b, Prod.ext (Units.ext (mul_left_cancel₀ n (this.trans (congrArg (a.ev · _ * _) p.symm)))) p⟩
theorem matrix_linear_nonempty_lem_12 (w : κ → ℂ) : (∃ y, w = fun i => ev y (m.re i).prod_eq_lem_2) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ AlgebraicNumbers, MvPolynomial.aeval (fun i => (m.re i).prod_eq_lem_2) P = 0 → MvPolynomial.aeval w P = 0 := by
  refine ⟨?_, fun ⟨c, u⟩ => (m.p2 w c fun j P p z => by_contra fun n => (matrix_linear_ne_zero_of_mvpoly_poly_lem_12 n).elim fun Λ t => t (u _ (Subtype.ext ?_))).imp
    fun y t => funext fun i => (t i).trans (matrix_linear_iff_lem_1062 (m.re i) rfl y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(m.p1 y.2).imp fun c u => ⟨u.1, fun i v => (matrix_linear_iff_lem_1062 (m.re i) rfl y).trans_ne (mul_ne_zero (u.2 i v)
      (pow_ne_zero _ y.1.ne_zero))⟩, fun P p => (MvPolynomial.comp_aeval_apply _ (ev y) P).symm.trans (by rw [p, map_zero])⟩
  · rw [mvpoly_poly_eq_lem_550 m.re (artin_galois_mem_lem_624 Λ p), mvpoly_poly_eq_lem_1492 m.re p (x := 0) (by simp [MatrixLinearNs910, z]), smul_zero, map_zero]
    rfl
theorem matrix_linear_exists_lem_488 (I : Fin (a.n + 1) → κ) : ∃ h, S.MatrixLinearNs910 (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.matrix_det_sum_eq_lem (fun b => V (I b.succ) / V (I 0)) ^ k) h := by
  by_cases z : Z (I 0) = 0
  exacts [⟨0, by simp [MatrixLinearNs910, (m.re _).z.1 z, S.nu_2.1.ne']⟩, ⟨_, matrix_linear_eq_lem_5932 m.re z⟩]
theorem matrix_linear_eq_lem_4652 (I : Fin (a.n + 1) → κ) (g : γ ∈ Γ) : S.matrixLinearDef_204 γ (m.matrix_linear_exists_lem_488 I).choose_spec.prod_eq_lem_2 = (m.matrix_linear_exists_lem_488 I).choose_spec.prod_eq_lem_2 := by
  have u := fun i => (((m.re i).idealIdealDef γ).eq (m.re i)).1 (m.polynomial_rings_iff_lem_218 i γ g)
  have := S.matrix_linear_eq_lem_6396 (S.π γ) fun b => V (I b.succ) / V (I 0)
  simp only [matrix_linear_ne_zero_lem_152 u] at this
  refine Subtype.ext ((S.matrix_linear_eq_lem_5440 γ rfl).trans (congrArg _ (Eq.trans ?_ (congrArg₂ (· ^ _ * · ^ k) (u (I 0)) this.symm))))
  simp only [map_mul, map_pow]
  ring
def finrankDef_12 : S.T.MatrixLinearNs1644 where
  κ := κ
  z i := (m.re i).prod_eq_lem_2
  matrix_linear_mem_lem_1776 i := matrix_linear_le_lem_12.2 ⟨_, _, m.re i, rfl⟩
  Γ := Γ
  op := m.op
  full := m.matrix_linear_iff_lem_466
  free g b x _ h := m.free g b x.2 (congrArg Prod.snd h)
  sep _ := m.sum_exists_lem_6
  e := e
  χ := χ
  deg_lt_fld_2 := m.deg_lt_fld_2
  matrix_linear_nonempty_lem_12 := m.matrix_linear_nonempty_lem_12
  J I := (m.matrix_linear_exists_lem_488 I).choose_spec.prod_eq_lem_2
  jac I t h := by
    obtain rfl : t = fun b => V (I b.succ) / V (I 0) := funext fun b => (S.e.comp C).injective ((h b).trans (S.matrix_linear_iff_lem_1064 1 _ _))
    refine Eq.trans ?_ (congrArg (S.e (monomial 1 (V (I 0))) ^ (k * (a.n + 1)) * ·) (S.convex_measure_eq_lem_7024 _).symm)
    simp only [← map_pow, ← map_mul, monomial_pow, monomial_mul_monomial, one_mul]
    rfl
  matrixLinearDef_602 I _ := m.matrix_linear_eq_lem_4652 I
  core_arithmetic_eq_lem_19028 y := (m.wz y.2).imp fun I n => ⟨(map_mul (ev y) _ _).trans_ne (mul_ne_zero ((matrix_linear_iff_lem_1062 (m.re _) rfl y).trans_ne
    (mul_ne_zero n.1 (pow_ne_zero _ y.1.ne_zero))) ((matrix_linear_iff_lem_1062 (matrix_linear_eq_lem_5932 m.re fun z => n.1 (by rw [z, map_zero])) rfl y).trans_ne
    (mul_ne_zero (by simp [n.2]) (pow_ne_zero _ y.1.ne_zero)))), sumDef_528 m.re y n.1 n.2⟩
theorem matrix_linear_eq_lem_10884 : m.finrankDef_12.e = e := rfl
end MatrixLinearNs328

end PureShimura.MatrixLinearNs14.W.CoreArithmeticNs2740
