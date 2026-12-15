import Proofs.ArtinGalois.WWittWittMvpoly

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs14.W
open Polynomial Set Function PureShimura.PolynomialRingsNs2190 PureShimura.ArtinGaloisNs1350
variable {a : ComplexAnalyticNs58} {k j : ℕ} {h : a.H} {γ : a.G}

def matrix_linear_eq_of_mvpoly_poly_lem_4 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) : F[X] →+* M[X] :=
  (compRingHom (C u * X)).comp (mapRingHom π)
theorem coeff_eq_lem_174 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (P : F[X]) (i : ℕ) :
    (matrix_linear_eq_of_mvpoly_poly_lem_4 π u P).coeff i = π (P.coeff i) * u ^ i := by simp [matrix_linear_eq_of_mvpoly_poly_lem_4]
theorem matrix_linear_eq_lem_3928 {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (x : F) (i : ℕ) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 π u (monomial i x) = monomial i (π x * u ^ i) := Polynomial.ext fun l => by
  rw [coeff_eq_lem_174, coeff_monomial, coeff_monomial]
  split_ifs with e <;> simp [e]
theorem core_arithmetic_eq_zero_lem_70 {Q : a.H[X]} (h : ∀ y (s : ℂˣ), Q.eval₂ (a.ev y).toRingHom s = 0) : Q = 0 := Polynomial.ext fun i => wittWittMvpolyDef_10 fun y => by
  simpa using congrArg (fun p : ℂ[X] => p.coeff i) (eq_zero_of_infinite_isRoot (Q.map (a.ev y).toRingHom)
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => (eval_map _ _).trans (h y (Units.mk0 s v))))

namespace CoreArithmeticNs2740
variable (S : CoreArithmeticNs2740 a k)
theorem matrix_linear_eq_lem_6336 (c : AlgebraicNumbers) : S.MatrixLinearNs910 (k * 0) (algebraMap AlgebraicNumbers _ c) (algebraMap ℂ _ c.1) := by
  rw [MatrixLinearNs910, mul_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
def R : Subalgebra AlgebraicNumbers S.F[X] :=
  { (mapRingHom S.ι).range.comap (matrix_linear_eq_of_mvpoly_poly_lem_4 S.ψ (S.ω ^ k)) with
    algebraMap_mem' := fun c => ⟨C (algebraMap ℂ _ c.1), (map_C _).trans ((congrArg C ((S.matrix_linear_eq_lem_6336 c).trans (by
      rw [pow_mul]))).trans (matrix_linear_eq_lem_3928 _ _ _ 0).symm)⟩ }
theorem matrix_linear_eq_lem_10464 : ∃ r : S.R →+* a.H[X], ∀ P, (r P).map S.ι = matrix_linear_eq_of_mvpoly_poly_lem_4 S.ψ (S.ω ^ k) P.1 :=
  computable_abs_exists_lem (α := mapRingHom S.ι) (map_injective _ S.inj) ((matrix_linear_eq_of_mvpoly_poly_lem_4 S.ψ (S.ω ^ k)).comp S.R.val.toRingHom) fun P => P.2
def r : S.R →+* a.H[X] := S.matrix_linear_eq_lem_10464.choose
variable {S} {x : S.F} {P : S.R} {π π' : S.F →+* S.F}
theorem artin_galois_iff_lem_136 {P : S.F[X]} : P ∈ S.R ↔ ∀ i, ∃ h, S.MatrixLinearNs910 (k * i) (P.coeff i) h :=
  (lifts_iff_coeff_lifts (f := S.ι) _).trans (forall_congr' fun i => by rw [coeff_eq_lem_174, ← pow_mul]; rfl)
theorem coeff_eq_lem_472 (P : S.R) (i : ℕ) : S.MatrixLinearNs910 (k * i) (P.1.coeff i) ((S.r P).coeff i) := by
  rw [MatrixLinearNs910, ← coeff_map, pow_mul, ← coeff_eq_lem_174]; exact congrArg (·.coeff i) (S.matrix_linear_eq_lem_10464.choose_spec P)
theorem MatrixLinearNs910.co (u : S.MatrixLinearNs910 (k * j) x h) (i : ℕ) : S.MatrixLinearNs910 (k * i) ((monomial j x).coeff i) ((monomial j h).coeff i) := by
  rw [coeff_monomial, coeff_monomial]
  split_ifs with e
  exacts [e ▸ u, by simp [MatrixLinearNs910]]
def MatrixLinearNs910.prod_eq_lem_2 (u : S.MatrixLinearNs910 (k * j) x h) : S.R := ⟨monomial j x, artin_galois_iff_lem_136.2 fun i => ⟨_, u.co i⟩⟩
theorem mvpoly_poly_eq_lem_348 (P : S.R) : P = ∑ i ∈ Finset.range (P.1.natDegree + 1), (coeff_eq_lem_472 P i).prod_eq_lem_2 :=
  Subtype.ext (P.1.as_sum_range.trans (map_sum S.R.val (fun i => (coeff_eq_lem_472 P i).prod_eq_lem_2) _).symm)
theorem artin_galois_mem_lem_808 {P : S.F[X]} (h : IsIntegral S.R P) : P ∈ S.R := artin_galois_iff_lem_136.2 fun i => by
  let := Polynomial.algebra a.H S.M
  have := (h.map_of_comp_eq S.r (matrix_linear_eq_of_mvpoly_poly_lem_4 S.ψ (S.ω ^ k)) (RingHom.ext S.matrix_linear_eq_lem_10464.choose_spec)).coeff i
  rw [coeff_eq_lem_174, ← pow_mul] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 this
theorem poly_abs_ne_zero_lem_2 (P : S.F[X]) : ∃ g : S.R, g.1 ≠ 0 ∧ P * g ∈ S.R := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v =>
    obtain ⟨g, matrixLinearDef_936, u⟩ := u
    obtain ⟨f, linear_recurrence_eq_lem_96, v⟩ := v
    exact ⟨g * f, mul_ne_zero matrixLinearDef_936 linear_recurrence_eq_lem_96, by
      convert add_mem (mul_mem u f.2) (mul_mem v g.2) using 1
      rw [MulMemClass.coe_mul]; ring⟩
  | monomial j x =>
    obtain ⟨-, -, -, y, h, sumDef_200, r, -⟩ := S.nu_2
    obtain ⟨i, b, matrix_linear_eq_lem_4104, ⟨_, u⟩, _, v⟩ := S.artin_galois_exists_lem_330 (x / y ^ j)
    refine ⟨u.prod_eq_lem_2, (monomial_eq_zero_iff _ _).not.2 matrix_linear_eq_lem_4104, ?_⟩
    convert mul_mem (r.pow j).prod_eq_lem_2.2 v.prod_eq_lem_2.2 using 1
    simp only [MatrixLinearNs910.prod_eq_lem_2, monomial_mul_monomial, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j sumDef_200)]
variable (S)
def X (_ : CoreArithmeticNs2740 a k) : Type := ℂˣ × a.Y
def subsetEqualIndicator (γ : a.G) (y : a.Y) : ℂˣ := Units.mk0 _ (artin_galois_ne_zero_lem_398 S.IsAbsPropPred42 γ (γ • y)) ^ k
instance : MulAction ℂˣ S.X where
  smul s x := (s * x.1, x.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
theorem matrix_linear_eq_lem_7206 (γ β : a.G) (y : a.Y) : S.subsetEqualIndicator (γ * β) y = S.subsetEqualIndicator β y * S.subsetEqualIndicator γ (β • y) := Units.ext (by
  simp [subsetEqualIndicator, S.IsAbsPropPred42.2, mul_smul, a.prop_fld_368, mul_pow, mul_comm])
instance : MulAction a.G S.X where
  smul γ x := (x.1 / S.subsetEqualIndicator γ x.2, γ • x.2)
  one_smul _ := Prod.ext (div_eq_self.2 (Units.ext (by simp [subsetEqualIndicator, S.IsAbsPropPred42.1]))) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext ((congrArg _ (S.matrix_linear_eq_lem_7206 _ _ _)).trans (div_div _ _ _).symm) (mul_smul _ _ _)
variable {S}
theorem poly_coeff_eq_lem_18 (u : S.MatrixLinearNs910 (k * j) x h) (e : P.1 = monomial j x) : S.r P = monomial j h :=
  Polynomial.ext fun i => ((coeff_eq_lem_472 P i).eq (u.co i)).2 (congrArg (·.coeff i) e)
def ev (y : S.X) : S.R →ₐ[AlgebraicNumbers] ℂ := ⟨(eval₂RingHom (a.ev y.2).toRingHom y.1.1).comp S.r, fun c =>
  (congrArg (eval₂ _ _) (poly_coeff_eq_lem_18 (S.matrix_linear_eq_lem_6336 c) rfl)).trans ((eval₂_C _ _).trans ((a.ev y.2).commutes _))⟩
theorem matrix_linear_iff_lem_1062 (u : S.MatrixLinearNs910 (k * j) x h) (e : P.1 = monomial j x) (y : S.X) : ev y P = a.ev y.2 h * y.1.1 ^ j :=
  (congrArg (eval₂ _ _) (poly_coeff_eq_lem_18 u e)).trans (eval₂_monomial _ _)
theorem matrix_linear_le_lem_12 : MatrixLinearNs2814 j (ev · P) ↔ ∃ x h, S.MatrixLinearNs910 (k * j) x h ∧ P.1 = monomial j x := by
  refine ⟨fun u => ⟨_, _, coeff_eq_lem_472 P j, Polynomial.ext fun i => ?_⟩, fun ⟨x, h, u, e⟩ s y => ?_⟩
  · have := sub_eq_zero.1 (core_arithmetic_eq_zero_lem_70 (Q := S.r P - monomial j ((S.r P).eval 1)) fun y s => by
      rw [eval₂_sub, eval₂_monomial, ← eval₂_at_one, mul_comm, sub_eq_zero]
      exact (congrArg (fun t : ℂˣ => eval₂ _ t.1 _) (mul_one s).symm).trans (u s (1, y)))
    rw [coeff_monomial]
    split_ifs with e
    exacts [e ▸ rfl, (coeff_eq_lem_472 P i).z.1 (by rw [this, coeff_monomial, if_neg e])]
  · simp only [matrix_linear_iff_lem_1062 u e]
    exact (congrArg _ (mul_pow _ _ _)).trans (mul_left_comm _ _ _)
theorem propIndicator (s : Set S.R) (h : LinearIndepOn AlgebraicNumbers id s) : LinearIndepOn ℂ (fun f x => ev x f) s :=
  linearIndepOn_iff'.2 fun t c u e i m => (Module.forall_dual_apply_eq_zero_iff AlgebraicNumbers _).1 fun Λ => by
    have := core_arithmetic_eq_zero_lem_70 (Q := ∑ b ∈ t, C (algebraMap ℂ _ (c b)) * S.r b) fun y s => by
      rw [eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((Finset.sum_apply (show S.X from (s, y)) t _).symm.trans (congrFun e _))
      rw [eval₂_mul, eval₂_C]
      exact congrArg (· * _) ((a.ev y).commutes _)
    refine linearIndepOn_iff'.1 h t (fun b => Λ (c b)) u (Subtype.ext (Polynomial.ext fun l => ?_)) i m
    simpa using IsSumLtPred (fun b => coeff_eq_lem_472 b l) (s := t) (c := c) (by
      simpa [Algebra.smul_def] using congrArg (·.coeff l) this) Λ
abbrev absDef_436 (π : S.F →+* S.F) : S.F[X] →+* S.F[X] := matrix_linear_eq_of_mvpoly_poly_lem_4 π (S.matrix_linear_eq_lem_128 π ^ k)
theorem abs_le_lem_1250 {h_eq_hyp_9308 : S.F →+* S.F} (e : ∀ x, π (π' x) = h_eq_hyp_9308 x) (P : S.F[X]) : absDef_436 π (absDef_436 π' P) = absDef_436 h_eq_hyp_9308 P :=
  Polynomial.ext fun i => by
    rw [coeff_eq_lem_174, coeff_eq_lem_174, coeff_eq_lem_174, show S.matrix_linear_eq_lem_128 h_eq_hyp_9308 = S.matrix_linear_eq_lem_128 π * π (S.matrix_linear_eq_lem_128 π') by simp only [matrix_linear_eq_lem_128, ← e]; exact S.matrix_linear_eq_lem_6396 π _, ← e]
    simp only [map_mul, map_pow]
    ring
theorem poly_mem_of_coeff_lem_4 {P : S.F[X]} (e : ∀ b, π (S.t b) = S.t b) (e' : ∀ i, π (P.coeff i) = P.coeff i) : absDef_436 π P = P :=
  Polynomial.ext fun i => by simp [coeff_eq_lem_174, S.matrix_det_eq_lem_212 e, e']
def polynomial_rings_eq_lem_90 (e : ∀ x, π (π' x) = x) (e' : ∀ x, π' (π x) = x) (m : ∀ P ∈ S.R, absDef_436 π P ∈ S.R) (m' : ∀ P ∈ S.R, absDef_436 π' P ∈ S.R) :
    S.R ≃+* S.R := .ofRingHom ((absDef_436 π).restrict _ _ m) ((absDef_436 π').restrict _ _ m')
  (RingHom.ext fun P => Subtype.ext ((abs_le_lem_1250 (h_eq_hyp_9308 := .id _) e P.1).trans (poly_mem_of_coeff_lem_4 (fun _ => rfl) fun _ => rfl)))
  (RingHom.ext fun P => Subtype.ext ((abs_le_lem_1250 (h_eq_hyp_9308 := .id _) e' P.1).trans (poly_mem_of_coeff_lem_4 (fun _ => rfl) fun _ => rfl)))
theorem matrix_linear_eq_lem_10444 (γ β : a.G) (x : S.F) : S.π γ (S.π β x) = S.π (γ * β) x := S.ψ.injective (by simp [S.prop_fld_1908])
theorem matrix_linear_eq_lem_6648 (x : S.F) : S.π 1 x = x := S.ψ.injective (by simp [S.prop_fld_1908])
theorem matrix_linear_mem_lem_1940 (γ : a.G) (c : AlgebraicNumbers) : S.π γ (algebraMap AlgebraicNumbers _ c) = algebraMap AlgebraicNumbers _ c := S.ψ.injective (by
  rw [S.prop_fld_1908, ← IsScalarTower.algebraMap_apply]; exact (S.ρ γ).commutes c.1)
theorem matrix_linear_mem_lem_1914 (γ : a.G) : ∀ P ∈ S.R, absDef_436 (S.π γ) P ∈ S.R := fun P u => artin_galois_iff_lem_136.2 fun i => ⟨_, by
  rw [coeff_eq_lem_174, ← pow_mul]; exact (coeff_eq_lem_472 ⟨P, u⟩ i).idealIdealDef γ⟩
theorem matrix_linear_ne_zero_lem_512 (c : AlgebraicNumbers) : absDef_436 π (algebraMap AlgebraicNumbers _ c) = C (π (algebraMap AlgebraicNumbers _ c)) := (matrix_linear_eq_lem_3928 _ _ _ 0).trans (by simp)
theorem matrix_linear_eq_lem_6790 {A : Subgroup a.G} {w : ℕ} {f g : a.H} (u : a.ArtinGaloisNs1316 A w f) (v : a.ArtinGaloisNs1316 A w g) (n : g ≠ 0) (e : S.ψ x * S.ι g = S.ι f)
    (m : γ ∈ A) : S.π γ x = x := S.ψ.injective (mul_right_cancel₀ (S.matrix_linear_ne_zero_of_matrix_lem_2 n) (by
  rw [e, ← u γ m, ← v γ m, map_mul, map_mul, ← S.prop_fld_1606, ← S.prop_fld_1606, ← e, map_mul, S.prop_fld_1908, mul_left_comm]))
variable (S)
def matrixLinearDef_204 : a.G →* (S.R ≃ₐ[AlgebraicNumbers] S.R) := .mk' (fun γ => .ofRingEquiv (f := polynomial_rings_eq_lem_90 (fun x => by rw [matrix_linear_eq_lem_10444, mul_inv_cancel, matrix_linear_eq_lem_6648])
  (fun x => by rw [matrix_linear_eq_lem_10444, inv_mul_cancel, matrix_linear_eq_lem_6648]) (matrix_linear_mem_lem_1914 γ) (matrix_linear_mem_lem_1914 γ⁻¹)) fun c => Subtype.ext ((matrix_linear_ne_zero_lem_512 c).trans
    (congrArg C (matrix_linear_mem_lem_1940 γ c)))) fun γ β => AlgEquiv.ext fun P => Subtype.ext (abs_le_lem_1250 (matrix_linear_eq_lem_10444 γ β) P.1).symm
theorem matrix_linear_eq_lem_5440 (γ : a.G) (e : P.1 = monomial j x) : (S.matrixLinearDef_204 γ P).1 = monomial j (S.π γ x * S.matrix_linear_eq_lem_128 (S.π γ) ^ (k * j)) :=
  (congrArg (absDef_436 (S.π γ)) e).trans (by rw [matrix_linear_eq_lem_3928, pow_mul])
theorem matrix_linear_eq_lem_3452 (γ : a.G) (P : S.R) (y : S.X) : ev (γ • y) (S.matrixLinearDef_204 γ P) = ev y P := by
  rw [mvpoly_poly_eq_lem_348 P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix_linear_iff_lem_1062 ((coeff_eq_lem_472 P i).idealIdealDef γ) (S.matrix_linear_eq_lem_5440 γ rfl), matrix_linear_iff_lem_1062 (coeff_eq_lem_472 P i) rfl]
  show a.ev (γ • y.2) _ * (y.1 / S.subsetEqualIndicator γ y.2).1 ^ i = _
  have := artin_galois_ne_zero_lem_398 S.IsAbsPropPred42 γ (γ • y.2)
  simp only [map_mul, map_pow, a.prop_fld_368, subsetEqualIndicator, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, ← pow_mul]
  field_simp
theorem val_lt_lem_294 (P : S.R) : ∃ A ∈ a.Op, ∀ γ ∈ A, S.matrixLinearDef_204 γ P = P := by
  obtain ⟨A, w, g, u, h⟩ := S.den (Sum.elim S.t fun i => P.1.coeff i) (Finset.univ.disjSum P.1.support)
  have q := fun γ (m : γ ∈ A) i v => (h i v).elim fun f e => matrix_linear_eq_lem_6790 e.1.2.1 u.2.1 u.2.2 e.2 m
  refine ⟨A, u.1, fun γ m => Subtype.ext (poly_mem_of_coeff_lem_4 (P := P.1) (fun b => q γ m (.inl b) (by simp)) fun i => ?_)⟩
  by_cases z : P.1.coeff i = 0
  exacts [by rw [z, map_zero], q γ m (.inr i) (by simpa using z)]
abbrev Ω := FractionRing S.F[X]
abbrev e : S.F[X] →+* S.Ω := algebraMap _ _
theorem convex_measure_ne_zero_lem_100 {P : S.F[X]} (h : P ≠ 0) : S.e P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h
theorem mvpoly_poly_exists_lem_126 : IsFractionRing S.R S.Ω := .of_field _ _ fun z => by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective S.F[X] z
  obtain ⟨f, linear_recurrence_eq_lem_96, u⟩ := poly_abs_ne_zero_lem_2 p
  obtain ⟨g, matrixLinearDef_936, v⟩ := poly_abs_ne_zero_lem_2 q
  refine ⟨⟨_, mul_mem u g.2⟩, ⟨_, mul_mem v f.2⟩, ?_⟩
  show _ = S.e (p * f * g) / S.e (q * g * f)
  rw [mul_assoc, mul_assoc, mul_comm g.1, map_mul, map_mul _ q, mul_div_mul_right _ _ (S.convex_measure_ne_zero_lem_100 (mul_ne_zero linear_recurrence_eq_lem_96 matrixLinearDef_936))]
theorem norm_integral_eq_of_measurable_lem : IsIntegrallyClosed S.R := by
  have := S.mvpoly_poly_exists_lem_126
  refine (isIntegrallyClosed_iff S.Ω).2 fun {z} u => ?_
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (u.tower_top (A := S.F[X]))
  exact ⟨⟨P, artin_galois_mem_lem_808 (isIntegral_algebraMap_iff.1 u)⟩, rfl⟩
theorem matrix_linear_iff_lem_1064 (j : ℕ) (x y : S.F) : S.e (monomial j x) / S.e (monomial j y) = (S.e.comp C) (x / y) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul,
    mul_div_mul_right _ _ (S.convex_measure_ne_zero_lem_100 (pow_ne_zero _ X_ne_zero)), map_div₀]
  rfl
theorem matrix_linear_iff_lem_150 (z : S.Ω) : z ∈ (S.e.comp C).range ↔ ∃ (j : ℕ) (f g : S.R), MatrixLinearNs2814 j (ev · f) ∧ MatrixLinearNs2814 j (ev · g) ∧ z = S.e f / S.e g := by
  refine ⟨?_, fun ⟨j, f, g, u, v, e⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, b, matrix_linear_eq_lem_4104, ⟨_, u⟩, _, v⟩ := S.artin_galois_exists_lem_330 x
    exact ⟨j, v.prod_eq_lem_2, u.prod_eq_lem_2, matrix_linear_le_lem_12.2 ⟨_, _, v, rfl⟩, matrix_linear_le_lem_12.2 ⟨_, _, u, rfl⟩, ((S.matrix_linear_iff_lem_1064 j _ b).trans (by
      rw [mul_div_cancel_right₀ _ matrix_linear_eq_lem_4104])).symm⟩
  obtain ⟨x, -, -, u⟩ := matrix_linear_le_lem_12.1 u
  obtain ⟨y, -, -, v⟩ := matrix_linear_le_lem_12.1 v
  exact ⟨x / y, by rw [e, u, v, matrix_linear_iff_lem_1064]⟩
theorem matrix_linear_eq_of_mvpoly_poly_lem : ∃ d : Module.Basis (Fin a.n) S.F (Derivation ℤ S.F S.F), ∀ p y, d p y = S.D p y := by
  let d : Fin a.n → Derivation ℤ S.F S.F := fun p => .mk' (AddMonoidHom.mk' _ (S.co.deriv_sum_eq_of_coeff_lem p).1).toIntLinearMap
    fun x y => ((S.co.deriv_sum_eq_of_coeff_lem p).2 x y).trans (congrArg _ (mul_comm _ _))
  have s : ∀ (c : Fin a.n → S.F) y, (∑ p, c p • d p) y = ∑ p, c p * S.D p y := fun c y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun p => c p • d p) _) y).trans (Finset.sum_apply _ _ _)
  exact ⟨.mk (v := d) (Fintype.linearIndependent_iff.2 fun c e b => by simpa [e, S.co.dt] using (s c (S.t b)).symm)
    fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => δ (S.t b), Derivation.ext fun y => (s _ y).trans
      (S.co.log_card_sum_le_lem (i := .id _) ⟨by simp, by simp [mul_comm]⟩ injective_id y).symm⟩,
    fun p y => by rw [Module.Basis.mk_apply]; rfl⟩
theorem derivDef_82 : ∃ q : S.R × S.Fˣ, MatrixLinearNs2814 1 (ev · q.1) ∧ q.1.1 * C q.2.1 = .X := by
  obtain ⟨-, -, -, y, h, sumDef_200, r, -⟩ := S.nu_2
  exact ⟨((r.pow 1).prod_eq_lem_2, (Units.mk0 y sumDef_200)⁻¹), matrix_linear_le_lem_12.2 ⟨_, _, r.pow 1, rfl⟩, by simp [MatrixLinearNs910.prod_eq_lem_2, monomial_mul_C, sumDef_200]; rfl⟩
def T : CombinatoricsGraphNs618 where
  X := S.X
  R := S.R
  norm_integral_eq_of_measurable_lem := S.norm_integral_eq_of_measurable_lem
  ev := ev
  matrixLinearDef_1292 f := ⟨_, _, fun i => matrix_linear_le_lem_12.2 ⟨_, _, coeff_eq_lem_472 f i, rfl⟩, mvpoly_poly_eq_lem_348 f⟩
  ind := propIndicator
  Ω := S.Ω
  mvpoly_poly_exists_lem_126 := S.mvpoly_poly_exists_lem_126
  F := S.F
  φ := S.e.comp C
  matrix_linear_iff_lem_150 := S.matrix_linear_iff_lem_150
  G := a.G
  polynomialRingsDef_124 _ _ _ := Prod.ext (mul_div_assoc _ _ _) rfl
  ρ := S.matrixLinearDef_204
  matrix_linear_eq_lem_3452 := S.matrix_linear_eq_lem_3452
  Op := a.Op
  up := a.up
  val_lt_lem_294 := S.val_lt_lem_294
  n := a.n
  k := k
  kpos := S.nu_2.1
  d := S.matrix_linear_eq_of_mvpoly_poly_lem.choose
  ν := S.derivDef_82.choose.1
  val_fld_3136 := ⟨fun z => X_ne_zero (S.derivDef_82.choose_spec.2.symm.trans (by rw [z]; exact zero_mul _)), S.derivDef_82.choose_spec.1⟩
  h := S.derivDef_82.choose.2
theorem convex_measure_eq_lem_7024 (y : Fin a.n → S.F) : S.T.convex_measure_eq_lem_7024 y = S.e (monomial 1 (S.matrix_det_sum_eq_lem y ^ k)) := by
  show S.e S.derivDef_82.choose.1.1 * S.e (C (S.derivDef_82.choose.2.1 * (Matrix.of fun p b => S.matrix_linear_eq_of_mvpoly_poly_lem.choose p (y b)).det ^ k)) = _
  rw [← map_mul, C_mul, ← mul_assoc, S.derivDef_82.choose_spec.2, mul_comm, C_mul_X_eq_monomial]
  simp only [S.matrix_linear_eq_of_mvpoly_poly_lem.choose_spec, matrix_det_sum_eq_lem]
theorem matrix_linear_prop_lem_62 {σ : ℂ ≃+* ℂ} {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = absDef_436 π P.1)
    (c : ∀ c : AlgebraicNumbers, ∃ c' : AlgebraicNumbers, c'.1 = σ c ∧ π (algebraMap AlgebraicNumbers _ c) = algebraMap AlgebraicNumbers _ c') : S.T.CoreArithmeticNs3736 σ Φ := by
  have := S.mvpoly_poly_exists_lem_126
  have q : ∀ P, IsFractionRing.ringEquivOfRingEquiv Φ (S.e P) = S.e (absDef_436 π P) := fun P => by
    obtain ⟨g, matrixLinearDef_936, u⟩ := poly_abs_ne_zero_lem_2 P
    have i : ∀ f : S.R, IsFractionRing.ringEquivOfRingEquiv Φ (S.e f) = S.e (absDef_436 π f) := fun f =>
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f).trans (congrArg S.e (h f))
    have := i ⟨_, u⟩
    rw [map_mul, map_mul, map_mul, map_mul, ← i] at this
    exact mul_right_cancel₀ ((_root_.map_ne_zero _).2 (S.convex_measure_ne_zero_lem_100 matrixLinearDef_936)) this
  refine ⟨fun b y => (c b).elim fun b' u => ((congrArg (ev y) (Subtype.ext ((h _).trans ((matrix_linear_ne_zero_lem_512 b).trans
    (congrArg C u.2))))).trans ((ev y).commutes b')).trans u.1, fun j (f : S.R) u => ?_, fun (y y' : Fin a.n → S.F) u => ?_⟩
  · obtain ⟨x, -, -, u⟩ := matrix_linear_le_lem_12.1 u
    have e := (h f).trans ((congrArg _ u).trans (matrix_linear_eq_lem_3928 _ _ _ _))
    exact matrix_linear_le_lem_12.2 ⟨_, _, coeff_eq_lem_472 (Φ f) j, e.trans (congrArg _ ((congrArg (·.coeff j) e).trans (coeff_monomial_same _ _)).symm)⟩
  obtain rfl : y' = fun b => π (y b) := funext fun b => (S.e.comp C).injective ((u b).trans ((q _).trans
    (congrArg S.e ((matrix_linear_eq_lem_3928 _ _ _ 0).trans (by simp)))))
  refine (S.convex_measure_eq_lem_7024 _).trans (Eq.trans ?_ ((congrArg _ (S.convex_measure_eq_lem_7024 y)).trans (q _)).symm)
  rw [matrix_linear_eq_lem_3928, matrix_linear_eq_lem_6396, mul_pow, map_pow, pow_one, mul_comm]
end CoreArithmeticNs2740

end PureShimura.MatrixLinearNs14.W
