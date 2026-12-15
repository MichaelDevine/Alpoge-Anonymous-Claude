import Proofs.ComplexAnalytic.MatrixLinearNs14ComplexAnalyticNs58
import Proofs.MatrixLinear.PolynomialRingsNs2190SumExistsLin

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs14.W
open MvPolynomial Set Function Matrix PureShimura.PolynomialRingsNs2190 PureShimura.ArtinGaloisNs1350
variable {a : ComplexAnalyticNs58} {A B : Subgroup a.G} {w w' k j : ℕ} {f g f' g' h : a.H} {κ : Type} {θ : κ → a.H} {γ : a.G}

scoped instance : IsAlgClosed AlgebraicNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem wittWittMvpolyDef_10 (h : ∀ y, a.ev y f = 0) : f = 0 := a.den f fun y _ => h y
theorem polynomial_rings_eq_lem_3212 (a : ComplexAnalyticNs58) : Nonempty a.Y := by_contra fun n => one_ne_zero (wittWittMvpolyDef_10 (f := 1) fun y => (n ⟨y⟩).elim)
theorem witt_subspace_eq_lem_688 (u : a.ArtinGaloisNs1316 A w f) (v : a.ArtinGaloisNs1316 A w' g) : a.ArtinGaloisNs1316 A (w + w') (f * g) := fun γ m => by
  rw [pow_add, map_mul, mul_mul_mul_comm, u γ m, v γ m]
theorem mvpoly_poly_weighted_homog_eq_lem_16 (u : a.ArtinGaloisNs1316 A w f) (n : ℕ) : a.ArtinGaloisNs1316 A (w * n) (f ^ n) := fun γ m => by rw [pow_mul, map_pow, ← mul_pow, u γ m]
theorem core_arithmetic_eq_lem_3866 (u : a.ArtinGaloisNs1316 A w f) (l : B ≤ A) : a.ArtinGaloisNs1316 B w f := fun γ m => u γ (l m)
theorem artin_galois_prop_of_mvpoly_poly_lem_408 [Finite κ] (u : ∀ i, a.ArtinGaloisNs1316 A w (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    a.ArtinGaloisNs1316 A (w * j) (aeval θ P) := fun γ m => by
  rw [pow_mul, mul_comm, show a.π γ (aeval θ P) = _ from comp_aeval_apply θ (a.π γ).toAlgHom P, ← matrix_linear_eq_of_mvpoly_poly_lem_112 p]
  exact congrArg (aeval · P) (_root_.funext fun i => (mul_comm _ _).trans (u i γ m))
theorem artin_galois_eq_lem_1762 (b : a.ComplexAnalyticNs18 A w θ) (i : κ) : a.ArtinGaloisNs1316 A w (θ i) :=
  mul_one w ▸ (b.full 1 _).2 ⟨X i, isHomogeneous_X ℂ i, (aeval_X θ i).symm⟩
def MatrixLinearNs972 (A : Subgroup a.G) (w : ℕ) (f g : a.H) : Prop :=
  (A ∈ a.Op ∧ a.ArtinGaloisNs1316 A w g ∧ g ≠ 0) ∧ a.ArtinGaloisNs1316 A w f ∧ ∀ y ∈ a.cm, a.ev y f / a.ev y g ∈ AlgebraicNumbers
theorem MatrixLinearNs972.mul (u : MatrixLinearNs972 A w f g) (v : MatrixLinearNs972 B w' f' g') : MatrixLinearNs972 (A ⊓ B) (w + w') (f * f') (g * g') :=
  ⟨⟨(a.up A u.1.1).2.1 B v.1.1, witt_subspace_eq_lem_688 (core_arithmetic_eq_lem_3866 u.1.2.1 inf_le_left) (core_arithmetic_eq_lem_3866 v.1.2.1 inf_le_right), mul_ne_zero u.1.2.2 v.1.2.2⟩,
    witt_subspace_eq_lem_688 (core_arithmetic_eq_lem_3866 u.2.1 inf_le_left) (core_arithmetic_eq_lem_3866 v.2.1 inf_le_right), fun y m => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (u.2.2 y m) (v.2.2 y m)⟩
theorem artin_galois_eq_zero_lem_56 (u : A ∈ a.Op ∧ a.ArtinGaloisNs1316 A w g ∧ g ≠ 0) : MatrixLinearNs972 A w g g := ⟨u, u.2.1, fun y _ => by
  by_cases z : a.ev y g = 0 <;> simp [z]⟩
theorem MatrixLinearNs972.add (u : MatrixLinearNs972 A w f g) (v : MatrixLinearNs972 A w f' g) : MatrixLinearNs972 A w (f + f') g := ⟨u.1, fun γ m => by
  rw [map_add, mul_add, u.2.1 γ m, v.2.1 γ m], fun y m => by rw [map_add, add_div]; exact add_mem (u.2.2 y m) (v.2.2 y m)⟩
structure AbelianHeightsNs16 (a : ComplexAnalyticNs58) where
  M : Type
  [combinatoricsGraphDef_404 : Field M]
  [aH : Algebra a.H M]
  [fr : IsFractionRing a.H M]
  [artinGaloisDef_152 : Algebra ℂ M]
  [t1 : IsScalarTower ℂ a.H M]
  F : Type
  [IsArtinGaloisExistsPred252 : Field F]
  [polynomial_rings_le_lem_80 : Algebra AlgebraicNumbers F]
  [AlgClosureLoc2 : Algebra F M]
  [t2 : IsScalarTower AlgebraicNumbers F M]
  mem : ∀ x, x ∈ (algebraMap F M).range ↔ ∃ A w f g, MatrixLinearNs972 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f
  δ : Fin a.n → M → M
  deriv_sum_eq_of_coeff_lem : ∀ p, PolynomialRingsNs448 (RingHom.id M) (δ p) ∧ ∀ f, δ p (algebraMap a.H M f) = algebraMap a.H M (a.d p f)
  ρ : a.G →* (M ≃ₐ[ℂ] M)
  prop_fld_1606 : ∀ γ f, ρ γ (algebraMap a.H M f) = algebraMap a.H M (a.π γ f)
attribute [instance] AbelianHeightsNs16.combinatoricsGraphDef_404 AbelianHeightsNs16.aH AbelianHeightsNs16.fr AbelianHeightsNs16.artinGaloisDef_152 AbelianHeightsNs16.t1 AbelianHeightsNs16.IsArtinGaloisExistsPred252 AbelianHeightsNs16.polynomial_rings_le_lem_80 AbelianHeightsNs16.AlgClosureLoc2 AbelianHeightsNs16.t2
theorem abelian_heights_prop_lem_462 (o : A ∈ a.Op) : Nonempty (AbelianHeightsNs16 a) := by
  let M := FractionRing a.H
  have n := IsFractionRing.injective a.H M
  have := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  choose ψ e using fun p => PolynomialRingsNs448.hom (i := algebraMap a.H M) (δ := fun f => algebraMap a.H M (a.d p f))
    ⟨by simp, by simp [mul_comm]⟩
  choose δ d1 d2 using fun p => artin_galois_eq_lem_10342 n (ψ p) fun f => (e p f).1
  let F : Subalgebra AlgebraicNumbers M :=
    { carrier := {x | ∃ A w f g, MatrixLinearNs972 A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f}
      mul_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, u.mul v, by rw [map_mul, map_mul, ← p, ← q]; ring⟩
      add_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, (u.mul (artin_galois_eq_zero_lem_56 v.1)).add ((artin_galois_eq_zero_lem_56 u.1).mul v), by simp only [map_add, map_mul, ← p, ← q]; ring⟩
      algebraMap_mem' := fun c => ⟨A, 0, algebraMap ℂ _ c.1, 1, ⟨⟨o, fun _ _ => by simp, one_ne_zero⟩, fun _ _ => by simp,
        fun _ _ => by simp⟩, by rw [map_one, mul_one]; rfl⟩ }
  refine ⟨⟨M, F.toIntermediateField fun x ⟨A, w, f, g, u, p⟩ => ?_, fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2,
    fun u => ⟨⟨x, u⟩, rfl⟩⟩,
    δ, fun p => ⟨d1 p, fun f => (d2 p f).trans (e p f).2⟩, (IsFractionRing.fieldEquivOfAlgEquivHom ℂ M).comp a.π,
    fun γ f => IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ M M _ f⟩⟩
  by_cases z : x = 0
  · rw [z, _root_.inv_zero]
    exact zero_mem F
  exact ⟨A, w, g, f, ⟨⟨u.1.1, u.2.1, (map_ne_zero_iff _ n).1 (p ▸ mul_ne_zero z ((map_ne_zero_iff _ n).2 u.1.2.2))⟩, u.1.2.1,
    fun y m => inv_div (a.ev y f) _ ▸ inv_mem (u.2.2 y m)⟩, by rw [← p, inv_mul_cancel_left₀ z]⟩

namespace AbelianHeightsNs16
variable (S : AbelianHeightsNs16 a)
abbrev ι : a.H →+* S.M := algebraMap _ _
abbrev ψ : S.F →+* S.M := algebraMap _ _
theorem inj : Injective S.ι := IsFractionRing.injective _ _
theorem matrix_linear_ne_zero_of_matrix_lem_2 (h : f ≠ 0) : S.ι f ≠ 0 := (map_ne_zero_iff _ S.inj).2 h
instance : CharZero S.F := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers S.F).injective
theorem den (x : κ → S.F) (s : Finset κ) : ∃ A w g, (A ∈ a.Op ∧ a.ArtinGaloisNs1316 A w g ∧ g ≠ 0) ∧
    ∀ i ∈ s, ∃ f, MatrixLinearNs972 A w f g ∧ S.ψ (x i) * S.ι g = S.ι f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨A, w, _, g, u, _⟩ := (S.mem 1).1 (one_mem _); ⟨A, w, g, u.1, nofun⟩
  | insert i s _ ih =>
    obtain ⟨A, w, g, u, h⟩ := ih
    obtain ⟨B, w', f', g', v, e⟩ := (S.mem _).1 ⟨x i, rfl⟩
    exact ⟨_, _, _, ((artin_galois_eq_zero_lem_56 u).mul v).1, (Finset.forall_mem_insert ..).2 ⟨⟨_, (artin_galois_eq_zero_lem_56 u).mul v, by
      rw [map_mul, map_mul, ← e, mul_left_comm]⟩, fun l m => (h l m).elim fun f p => ⟨_, p.1.mul (artin_galois_eq_zero_lem_56 v.1), by
        rw [map_mul, map_mul, ← p.2, mul_assoc]⟩⟩⟩
theorem matrix_linear_eq_lem_180 (c : ℂ) (f : a.H) : S.ι (c • f) = algebraMap ℂ S.M c * S.ι f :=
  (map_smul (IsScalarTower.toAlgHom ℂ a.H S.M) c f).trans (Algebra.smul_def _ _)
theorem matrix_linear_exists_lem_1206 (c : AlgebraicNumbers) (x : S.F) : S.ψ (c • x) = algebraMap ℂ S.M c.1 * S.ψ x :=
  (map_smul (IsScalarTower.toAlgHom AlgebraicNumbers S.F S.M) c x).trans (Algebra.smul_def _ _)
theorem idealSumDef (Λ : ℂ →ₗ[AlgebraicNumbers] AlgebraicNumbers) : ∃ L : S.M →ₗ[S.F] S.F, MatrixLinearNs342 Λ L := proj (fun _ s c x e Λ => by
  obtain ⟨A, w, g, u, h⟩ := S.den x s
  choose! f q p using h
  have r : ∀ c : _ → ℂ, S.ι (∑ i ∈ s, c i • f i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (x i)) * S.ι g := fun c => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [S.matrix_linear_eq_lem_180, ← p i m, mul_assoc]
  have z := S.inj ((r c).trans ((mul_eq_zero_of_left e _).trans (map_zero _).symm))
  have := (mul_eq_zero_iff_left u.2.2).1 (a.den (g * ∑ i ∈ s, (Λ (c i)).1 • f i) fun y m => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      choose! v core_arithmetic_eq_lem_15176 using fun i (b : i ∈ s) => show ∃ v : AlgebraicNumbers, a.ev y (f i) = v * a.ev y g from
        ⟨⟨_, (q i b).2.2 y m⟩, (div_mul_cancel₀ _ n).symm⟩
      have t : ∀ c : _ → ℂ, a.ev y (∑ i ∈ s, c i • f i) = (∑ i ∈ s, v i • c i) * a.ev y g := fun c => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i b => by rw [map_smul, core_arithmetic_eq_lem_15176 i b]; exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      have := congrArg Λ ((mul_eq_zero_iff_right n).1 ((t c).symm.trans (by rw [z, map_zero])))
      simp only [map_sum, map_smul, map_zero] at this
      exact (t _).trans (mul_eq_zero_of_left (by simpa [IntermediateField.smul_def] using congrArg Subtype.val this) _))))
  refine S.ψ.injective ((mul_left_inj' (S.matrix_linear_ne_zero_of_matrix_lem_2 u.2.2)).1 ?_)
  simp only [map_sum, matrix_linear_exists_lem_1206, ← r, this, map_zero, zero_mul]) Λ
theorem artin_galois_eq_of_mvpoly_poly_lem_170 (θ : κ → a.H) (P : MvPolynomial κ ℂ) : S.ι (aeval θ P) = aeval (fun i => S.ι (θ i)) P :=
  comp_aeval_apply θ (IsScalarTower.toAlgHom ℂ a.H S.M) P
theorem matrix_linear_eq_of_finrank_lem (c : a.MatrixLinearNs1254 k) (x : Fin (a.n + 1) → S.F) : ¬ AlgebraicIndependent AlgebraicNumbers x := fun i => by
  obtain ⟨A, w, g, u, h⟩ := S.den x Finset.univ
  choose f q p using fun i => h i (Finset.mem_univ i)
  obtain ⟨j, P, p0, p1, p2⟩ := (c.2 A u.1).2 w (fun o => o.elim g f) (Option.rec u.2.1 fun i => (q i).2.1)
  obtain ⟨Λ, n⟩ := matrix_linear_ne_zero_of_mvpoly_poly_lem_12 (k := AlgebraicNumbers) ((aeval_X_left_apply P).trans_ne p0)
  obtain ⟨L, l⟩ := S.idealSumDef Λ
  refine mvpolyPolyCoeffDef_20 (artin_galois_mem_lem_624 Λ p1) (fun z => n (by rw [z, map_zero])) (algebraicIndependent_iff.1 i _ ?_)
  rw [comp_aeval_apply, ← l.polynomial_rings_exists_lem_12, (mul_eq_zero_iff_right (pow_ne_zero j (S.matrix_linear_ne_zero_of_matrix_lem_2 u.2.2))).1 ((matrix_linear_eq_of_mvpoly_poly_lem_112 p1 _ _).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext (Option.rec (by simp) fun i => by simp [p])))
      ((S.artin_galois_eq_of_mvpoly_poly_lem_170 _ P).symm.trans ((congrArg _ p2).trans (map_zero _))))), map_zero]
def artinGaloisDef_26 (t : Fin a.n → S.M) : S.M := (of fun p b => S.δ p (t b)).det
theorem artinGaloisDef_50 (c : a.MatrixLinearNs1254 k) {t : Fin a.n → S.F} (h : S.artinGaloisDef_26 (fun b => S.ψ (t b)) ≠ 0) : ∃ D, MatrixLinearNs44 AlgebraicNumbers t D := by
  have i : AlgebraicIndependent AlgebraicNumbers t := .of_comp (IsScalarTower.toAlgHom AlgebraicNumbers S.F S.M) (matrix_eq_of_val_lem
    (D := fun b y => ∑ p, (of fun p b => S.δ p (S.ψ (t b)))⁻¹ b p * S.δ p y) (fun b => ⟨fun _ _ => by
      simp only [(S.deriv_sum_eq_of_coeff_lem _).1.1, mul_add, Finset.sum_add_distrib], fun _ _ => by
      simp only [(S.deriv_sum_eq_of_coeff_lem _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]⟩)
    (fun _ c => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ((congrArg _ (IsScalarTower.algebraMap_apply ℂ a.H S.M
      c.1)).trans (((S.deriv_sum_eq_of_coeff_lem p).2 _).trans (by simp)))) fun b c => (congrFun₂ (nonsing_inv_mul _ h.isUnit) b c).trans (by
        simp only [one_apply, eq_comm]))
  choose ψ e using fun b => PolynomialRingsNs448.hom (i := (aeval (R := AlgebraicNumbers) t).toRingHom) (δ := fun p => aeval t (pderiv b p))
    ⟨by simp, by simp [mul_comm]⟩
  choose D d1 d2 using fun b => artin_galois_eq_lem_10342 (i := (aeval (R := AlgebraicNumbers) t).toRingHom) i (ψ b) fun p => (e b p).1
  exact ⟨D, fun y => by_contra fun n => S.matrix_linear_eq_of_finrank_lem c _ (((i.option_iff_transcendental y).2 n).comp _
    (_root_.finSuccEquiv a.n).injective), d1, fun b c => by
      simpa [e, pderiv_X, Pi.single_apply, apply_ite (aeval t)] using d2 b (X c)⟩
theorem artin_galois_eq_lem_3002 (γ : a.G) (t : Fin a.n → S.M) : S.artinGaloisDef_26 (fun b => S.ρ γ (t b)) = S.ι (a.j γ) * S.ρ γ (S.artinGaloisDef_26 t) := by
  obtain ⟨B, e, h⟩ := a.ch γ
  have := charZero_of_injective_algebraMap (algebraMap ℂ a.H).injective
  rw [artinGaloisDef_26, artinGaloisDef_26, ← e, RingHom.map_det, AlgEquiv.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => sub_eq_zero.1 (PolynomialRingsNs448.mvpoly_poly_exists_of_ideal_prime_lem (A := a.H) (i := (S.ρ γ).toRingEquiv.toRingHom)
    (δ := fun x => S.δ p (S.ρ γ x) - ∑ q, S.ι (B p q) * S.ρ γ (S.δ q x)) ⟨fun _ _ => by
      simp only [map_add, (S.deriv_sum_eq_of_coeff_lem _).1.1, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
      simp [(S.deriv_sum_eq_of_coeff_lem _).1.2, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm (S.ι _)]
      ring⟩ (S.ρ γ).injective (fun f => by simp [S.prop_fld_1606, (S.deriv_sum_eq_of_coeff_lem _).2, h])
    ((IsLocalization.isAlgebraic S.M (nonZeroDivisors a.H)).1 _)))
theorem artin_galois_eq_lem_1574 {f : Fin (a.n + 1) → a.H} (n : f 0 ≠ 0) {u : Fin (a.n + 1) → S.F} (h : ∀ i, S.ψ (u i) * S.ι (f 0) = S.ι (f i)) :
    S.ι (a.deriv_dvd_lem f) = S.ι (f 0) ^ (a.n + 1) * S.artinGaloisDef_26 fun b => S.ψ (u b.succ) := by
  rw [artinGaloisDef_26, ← matrix_det_eq_lem_94 S.δ (fun p => (S.deriv_sum_eq_of_coeff_lem p).1) (fun i => S.ψ (u i)) ((mul_eq_right₀ (S.matrix_linear_ne_zero_of_matrix_lem_2 n)).1 (h 0)), ComplexAnalyticNs58.deriv_dvd_lem, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => by cases l using Fin.cases <;> simp [h, (S.deriv_sum_eq_of_coeff_lem _).2])
theorem linear_recurrence_le_lem (b : a.ComplexAnalyticNs18 A w θ) {l : κ} (n : θ l ≠ 0) (i : κ) : ∃ u, S.ψ u * S.ι (θ l) = S.ι (θ i) :=
  ((S.mem (S.ι (θ i) / S.ι (θ l))).2 ⟨A, w, _, _, ⟨⟨b.op.1, artin_galois_eq_lem_1762 b l, n⟩, artin_galois_eq_lem_1762 b i, fun y m => b.alg y m i l⟩,
    div_mul_cancel₀ _ (S.matrix_linear_ne_zero_of_matrix_lem_2 n)⟩).imp fun u e => by rw [e, div_mul_cancel₀ _ (S.matrix_linear_ne_zero_of_matrix_lem_2 n)]
end AbelianHeightsNs16

structure CoreArithmeticNs2740 (a : ComplexAnalyticNs58) (k : ℕ) extends AbelianHeightsNs16 a where
  cof : a.MatrixLinearNs1254 k
  t : Fin a.n → F
  D : Fin a.n → F → F
  co : MatrixLinearNs44 AlgebraicNumbers t D
  ω : M
  prop_fld_754 : ω ≠ 0 ∧ ω = toAbelianHeightsNs16.artinGaloisDef_26 fun b => toAbelianHeightsNs16.ψ (t b)
  IsAbsPropPred42 : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')
  π : a.G → F →+* F
  prop_fld_1908 : ∀ γ x, toAbelianHeightsNs16.ψ (π γ x) = ρ γ (toAbelianHeightsNs16.ψ x)
theorem artin_galois_exists_lem_498 (b : a.ComplexAnalyticNs18 A w θ) : ∃ I, θ (I 0) ≠ 0 ∧ a.deriv_dvd_lem (θ ∘ I) ≠ 0 := (polynomial_rings_eq_lem_3212 a).elim fun y => (b.wz y).imp fun _ n =>
  mul_ne_zero_iff.1 fun z => n (by rw [z, map_zero])
theorem artin_galois_ne_zero_lem_398 (c : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')) (γ : a.G) (y : a.Y) : a.ev y (a.j γ) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← c.2 γ γ⁻¹, mul_inv_cancel, c.1, map_one])
theorem artin_galois_eq_lem_6268 (γ : a.G) (f : a.H) (y : a.Y) : a.ev y (a.π γ f) = a.ev (γ⁻¹ • y) f := by rw [← a.prop_fld_368 γ f, smul_inv_smul]
theorem artin_galois_eq_lem_3596 (c : a.MatrixLinearNs1254 k) : Nonempty (CoreArithmeticNs2740 a k) := by
  obtain ⟨Γ, w, r, e, θ, b, -⟩ := c.1
  obtain ⟨S⟩ := abelian_heights_prop_lem_462 b.op.1
  obtain ⟨I, n, n'⟩ := artin_galois_exists_lem_498 b
  choose u hu using S.linear_recurrence_le_lem b n
  have o := right_ne_zero_of_mul ((S.artin_galois_eq_lem_1574 (f := θ ∘ I) n fun i => hu (I i)).symm.trans_ne (S.matrix_linear_ne_zero_of_matrix_lem_2 n'))
  obtain ⟨D, co⟩ := S.artinGaloisDef_50 c o
  have q : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ') := ⟨S.inj (mul_right_cancel₀ o (by
    simpa using (S.artin_galois_eq_lem_3002 1 _).symm)), fun γ γ' => S.inj (mul_right_cancel₀ ((map_ne_zero (S.ρ (γ * γ'))).2 o) (by
      rw [← S.artin_galois_eq_lem_3002, map_mul S.ρ, map_mul, ← S.prop_fld_1606, AlgEquiv.mul_apply, mul_assoc, ← map_mul (S.ρ γ), ← S.artin_galois_eq_lem_3002, ← S.artin_galois_eq_lem_3002]
      rfl))⟩
  have s : ∀ γ A w f, a.ArtinGaloisNs1316 A w f → a.ArtinGaloisNs1316 (A.map (MulAut.conj γ).toMonoidHom) w (a.j γ ^ w * a.π γ f) := by
    rintro γ A w f h _ ⟨β, m, rfl⟩
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← q.2, ← AlgEquiv.mul_apply, ← map_mul a.π,
      show (MulAut.conj γ).toMonoidHom β * γ = γ * β from inv_mul_cancel_right _ _, q.2, map_mul a.π, AlgEquiv.mul_apply,
      mul_pow, mul_assoc, ← map_pow, ← map_mul, h β m]
  choose π p using fun γ => computable_abs_exists_lem S.ψ.injective ((S.ρ γ).toRingEquiv.toRingHom.comp S.ψ) fun x => by
    obtain ⟨A, w, f, g, v, e⟩ := (S.mem _).1 ⟨x, rfl⟩
    refine (S.mem _).2 ⟨_, w, _, _, ⟨⟨(a.up A v.1.1).2.2 γ, s γ A w g v.1.2.1, mul_ne_zero (pow_ne_zero _ fun z =>
      (polynomial_rings_eq_lem_3212 a).elim fun y => artin_galois_ne_zero_lem_398 q γ y (by rw [z, map_zero])) ((map_ne_zero_iff _ (a.π γ).injective).2 v.1.2.2)⟩,
      s γ A w f v.2.1, fun y m => ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (artin_galois_ne_zero_lem_398 q γ y)), artin_galois_eq_lem_6268, artin_galois_eq_lem_6268]
      exact v.2.2 _ (a.prop_fld_1168 _ y m)
    · rw [map_mul, map_mul, ← S.prop_fld_1606, ← S.prop_fld_1606, ← e, map_mul, mul_left_comm]
      rfl
  exact ⟨⟨S, c, _, D, co, _, ⟨o, rfl⟩, q, π, p⟩⟩

namespace CoreArithmeticNs2740
variable (S : CoreArithmeticNs2740 a k)
def matrix_det_sum_eq_lem (y : Fin a.n → S.F) : S.F := (of fun p b => S.D p (y b)).det
def matrix_linear_eq_lem_128 (π : S.F →+* S.F) : S.F := S.matrix_det_sum_eq_lem fun b => π (S.t b)
theorem matrix_linear_eq_lem_6396 (π : S.F →+* S.F) (y : Fin a.n → S.F) : S.matrix_det_sum_eq_lem (fun b => π (y b)) = S.matrix_linear_eq_lem_128 π * π (S.matrix_det_sum_eq_lem y) :=
  S.co.det (δ := fun p y => S.D p (π y)) (fun p => ⟨by simp [(S.co.deriv_sum_eq_of_coeff_lem p).1], by simp [(S.co.deriv_sum_eq_of_coeff_lem p).2]⟩) π.injective y
theorem matrix_det_eq_lem_212 {π : S.F →+* S.F} (h : ∀ b, π (S.t b) = S.t b) : S.matrix_linear_eq_lem_128 π = 1 :=
  (congrArg det (Matrix.ext fun p b => by simp [h, S.co.dt, one_apply, eq_comm])).trans det_one
theorem det_eq_lem_146 (y : Fin a.n → S.F) : S.artinGaloisDef_26 (fun b => S.ψ (y b)) = S.ω * S.ψ (S.matrix_det_sum_eq_lem y) := S.prop_fld_754.2 ▸
  S.co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.deriv_sum_eq_of_coeff_lem p).1.1], by simp [(S.deriv_sum_eq_of_coeff_lem p).1.2]⟩) S.ψ.injective y
def MatrixLinearNs910 (w : ℕ) (x : S.F) (h : a.H) : Prop := S.ι h = S.ψ x * S.ω ^ w
variable {S} {x x' : S.F} {v : κ → S.F}
theorem MatrixLinearNs910.mul (u : S.MatrixLinearNs910 w x f) (v : S.MatrixLinearNs910 w' x' g) : S.MatrixLinearNs910 (w + w') (x * x') (f * g) := by
  rw [MatrixLinearNs910, map_mul, map_mul, u, v]; ring
theorem MatrixLinearNs910.pow (u : S.MatrixLinearNs910 w x f) (n : ℕ) : S.MatrixLinearNs910 (w * n) (x ^ n) (f ^ n) := by rw [MatrixLinearNs910, map_pow, map_pow, u]; ring
theorem MatrixLinearNs910.core_arithmetic_prop_lem_12 (u : S.MatrixLinearNs910 w x f) (v : S.MatrixLinearNs910 w x' g) : S.MatrixLinearNs910 w (x - x') (f - g) := by rw [MatrixLinearNs910, map_sub, map_sub, u, v, sub_mul]
theorem MatrixLinearNs910.eq (u : S.MatrixLinearNs910 w x f) (v : S.MatrixLinearNs910 w x' g) : f = g ↔ x = x' := by
  rw [← S.inj.eq_iff, u, v, mul_left_inj' (pow_ne_zero _ S.prop_fld_754.1), S.ψ.injective.eq_iff]
theorem MatrixLinearNs910.z (u : S.MatrixLinearNs910 w x f) : f = 0 ↔ x = 0 := u.eq (by simp [MatrixLinearNs910])
theorem sum_mem_lem_6 (u : ∀ i, S.MatrixLinearNs910 w (v i) (θ i)) (s : Finset κ) (c : κ → ℂ) :
    S.ι (∑ i ∈ s, c i • θ i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (v i)) * S.ω ^ w := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.matrix_linear_eq_lem_180, u, mul_assoc]
theorem sum_mem_lem_1038 (u : ∀ i, S.MatrixLinearNs910 w (v i) (θ i)) (s : Finset κ) (c : κ → AlgebraicNumbers) :
    S.MatrixLinearNs910 w (∑ i ∈ s, c i • v i) (∑ i ∈ s, algebraMap AlgebraicNumbers ℂ (c i) • θ i) := (sum_mem_lem_6 u s _).trans (by
  simp only [map_sum, S.matrix_linear_exists_lem_1206]; rfl)
theorem artin_galois_eq_of_mvpoly_poly_lem_278 [Finite κ] (u : ∀ i, S.MatrixLinearNs910 w (v i) (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    S.ι (aeval θ P) = aeval (fun i => S.ψ (v i)) P * S.ω ^ (w * j) := by
  rw [S.artin_galois_eq_of_mvpoly_poly_lem_170, pow_mul, ← matrix_linear_eq_of_mvpoly_poly_lem_112 p]
  exact congrArg (aeval · P) (_root_.funext u)
theorem artin_galois_eq_of_mvpoly_poly_lem_260 (v : κ → S.F) (Q : MvPolynomial κ AlgebraicNumbers) : aeval (fun i => S.ψ (v i)) (map (algebraMap AlgebraicNumbers ℂ) Q) = S.ψ (aeval v Q) :=
  (aeval_map_algebraMap ℂ _ Q).trans (comp_aeval_apply v (IsScalarTower.toAlgHom AlgebraicNumbers S.F S.M) Q).symm
theorem MatrixLinearNs910.idealIdealDef (u : S.MatrixLinearNs910 w x f) (γ : a.G) : S.MatrixLinearNs910 w (S.π γ x * S.matrix_linear_eq_lem_128 (S.π γ) ^ w) (a.j γ ^ w * a.π γ f) := by
  have := S.artin_galois_eq_lem_3002 γ fun b => S.ψ (S.t b)
  simp only [← S.prop_fld_1908, S.det_eq_lem_146 fun b => S.π γ (S.t b), ← S.prop_fld_754.2] at this
  rw [MatrixLinearNs910, map_mul, map_pow, ← S.prop_fld_1606, u, map_mul, map_pow, mul_left_comm, ← mul_pow, ← this, map_mul, map_pow, S.prop_fld_1908, matrix_linear_eq_lem_128]
  ring
theorem IsSumLtPred (u : ∀ i, S.MatrixLinearNs910 w (v i) (θ i)) {s : Finset κ} {c : κ → ℂ} (h : ∑ i ∈ s, c i • θ i = 0) (Λ : ℂ →ₗ[AlgebraicNumbers] AlgebraicNumbers) :
    ∑ i ∈ s, Λ (c i) • v i = 0 := by
  obtain ⟨L, l⟩ := S.idealSumDef Λ
  simpa only [map_sum, l _ _, map_zero] using congrArg L ((mul_eq_zero_iff_right (pow_ne_zero w S.prop_fld_754.1)).1
    ((sum_mem_lem_6 u s c).symm.trans (by rw [h, map_zero])))
variable (S)
theorem IsIdealAbsExistsPred [Finite κ] (b : a.ComplexAnalyticNs18 A w θ) : ∃ v : κ → S.F, (∀ i, S.MatrixLinearNs910 w (v i) (θ i)) ∧ ∃ E : Finset AlgebraicNumbers, ∀ π : S.F →+* S.F,
    (∀ c ∈ E, π (algebraMap AlgebraicNumbers _ c) = algebraMap AlgebraicNumbers _ c) → (∀ i l u, θ l ≠ 0 → S.ψ u * S.ι (θ l) = S.ι (θ i) → π u = u) →
      ∀ i, π (v i) * S.matrix_linear_eq_lem_128 π ^ w = v i := by
  obtain ⟨I, n, n'⟩ := artin_galois_exists_lem_498 b
  choose u hu using S.linear_recurrence_le_lem b n
  obtain ⟨Q, q, e⟩ := b.matrixLinearDef_1020 I
  have e1 : _ = S.ι (θ (I 0)) ^ _ * _ := S.artin_galois_eq_lem_1574 (f := θ ∘ I) n fun i => hu (I i)
  have e2 := congrArg S.ι e
  rw [S.artin_galois_eq_of_mvpoly_poly_lem_170, ← _root_.funext hu, matrix_linear_eq_of_mvpoly_poly_lem_112 (q.map _), artin_galois_eq_of_mvpoly_poly_lem_260, map_pow] at e2
  have q0 := left_ne_zero_of_mul (e2.symm.trans_ne (pow_ne_zero _ (S.matrix_linear_ne_zero_of_matrix_lem_2 n')))
  rw [e1, S.det_eq_lem_146, mul_pow, ← pow_mul, pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ (S.matrix_linear_ne_zero_of_matrix_lem_2 n))] at e2
  refine ⟨fun i => u i / aeval u Q * S.matrix_det_sum_eq_lem (fun b => u (I b.succ)) ^ w, fun i => ?_, Q.coeffs, fun π c r i => ?_⟩
  · rw [MatrixLinearNs910, map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm _ S.ω, e2, map_div₀, ← mul_assoc, div_mul_cancel₀ _ q0, hu]
  have p := fun i => r i _ _ n (hu i)
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (π _) (S.matrix_linear_eq_lem_128 π), ← S.matrix_linear_eq_lem_6396, map_div₀, aeval_def, eval₂_eq, map_sum,
    Finset.sum_congr rfl fun d m => by rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]]
  simp only [p, map_prod, map_pow]
theorem nu_2 : 0 < k ∧ ∃ Γ ∈ a.Op, ∃ x h, x ≠ 0 ∧ S.MatrixLinearNs910 k x h ∧ a.ArtinGaloisNs1316 Γ k h := by
  obtain ⟨Γ, w, r, e, θ, b, rfl⟩ := S.cof.1
  obtain ⟨v, u, -⟩ := S.IsIdealAbsExistsPred b
  obtain ⟨I, n, -⟩ := artin_galois_exists_lem_498 b
  exact ⟨mul_pos b.op.2 e.succ_pos, Γ, b.op.1, _, _, pow_ne_zero _ (mt (u _).z.2 n), (u _).pow _, mvpoly_poly_weighted_homog_eq_lem_16 (artin_galois_eq_lem_1762 b _) _⟩
theorem val_mem_lem (o : A ∈ a.Op) (m : a.ArtinGaloisNs1316 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.MatrixLinearNs910 (k * j) (x i) (h i)) ∧ f = ∑ i, c i • h i := by
  obtain ⟨-, Γ, o', x, h, x0, r, m'⟩ := S.nu_2
  obtain ⟨B, l, w, n, θ, b⟩ := (S.cof.2 _ ((a.up A o).2.1 Γ o')).1
  obtain ⟨v, u, -⟩ := S.IsIdealAbsExistsPred b
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have m := core_arithmetic_eq_lem_3866 m (l.trans inf_le_left)
  obtain ⟨P, p, e⟩ := (b.full (k * j) _).1 (mul_comm (k * j) _ ▸ mvpoly_poly_weighted_homog_eq_lem_16 m (w + 1))
  obtain ⟨P', p', e'⟩ := (b.full (k * j) (f * h ^ (w * j))).1 (by
    convert witt_subspace_eq_lem_688 m (mvpoly_poly_weighted_homog_eq_lem_16 (core_arithmetic_eq_lem_3866 m' (l.trans inf_le_right)) (w * j)) using 1; ring)
  have prop_fld_754 := S.prop_fld_754.1
  have := artin_galois_exists_lem_598 S.idealSumDef (G := {x | ∃ h, S.MatrixLinearNs910 (k * j) x h}) (m := S.ι f / S.ω ^ (k * j)) (N := w + 1) (by
    have x1 := (map_ne_zero S.ψ).2 x0
    have := (congrArg S.ι e').trans (artin_galois_eq_of_mvpoly_poly_lem_278 u p')
    rw [map_mul, map_pow, r] at this
    rw [show S.ι f / S.ω ^ (k * j) = aeval (fun i => S.ψ (v i)) P' * S.ψ (x ^ (w * j))⁻¹ by
      rw [map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ prop_fld_754) (pow_ne_zero _ x1)]
      refine mul_right_cancel₀ (pow_ne_zero (k * (w * j)) prop_fld_754) ?_
      linear_combination this, aeval_def, eval₂_eq, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(∏ i ∈ d.support, v i ^ d i) * (x ^ (w * j))⁻¹, by simp⟩) fun Λ L q y z => by
      rw [div_pow, ← map_pow, e, artin_galois_eq_of_mvpoly_poly_lem_278 u p, ← pow_mul, mul_comm (k * j), mul_div_cancel_right₀ _ (pow_ne_zero _ prop_fld_754), q.polynomial_rings_exists_lem_12] at z
      refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow w.succ_pos ?_
      rw [mul_pow, ← map_pow, z, ← pow_mul, mul_comm (k * j), ← artin_galois_eq_of_mvpoly_poly_lem_260, ← artin_galois_eq_of_mvpoly_poly_lem_278 u ((artin_galois_mem_lem_624 Λ p).map _)]
      exact isIntegral_algebraMap
  obtain ⟨l, c, y, z⟩ := Submodule.mem_span_set'.1 this
  choose x q q' using fun i => (y i).2
  choose h q using q
  refine ⟨l, c, x, h, q, S.inj ?_⟩
  rw [sum_mem_lem_6 q, ← div_eq_iff (pow_ne_zero _ prop_fld_754), ← z]
  simp only [q', Algebra.smul_def]
theorem log_height_log_le_lem_8 (o : A ∈ a.Op) (m : a.ArtinGaloisNs1316 A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.MatrixLinearNs910 (k * j) (x i) (h i) ∧ ∀ γ ∈ A, S.π γ (x i) * S.matrix_linear_eq_lem_128 (S.π γ) ^ (k * j) = x i) ∧ f = ∑ i, c i • h i := by
  obtain ⟨l, c, x, h, q, rfl⟩ := S.val_mem_lem o m
  obtain ⟨l', c', y, z⟩ := Submodule.mem_span_set'.1 (sum_eq_of_has_deriv_lem (k := AlgebraicNumbers) Finset.univ c h)
  choose Λ e using fun i => (y i).2
  refine ⟨l', c', _, _, fun i => ⟨sum_mem_lem_1038 q Finset.univ fun l => Λ i (c l), fun γ u => (((sum_mem_lem_1038 q _ _).idealIdealDef γ).eq
    (sum_mem_lem_1038 q _ _)).1 (sub_eq_zero.1 ?_)⟩, by simp only [e, z]⟩
  have r := fun l => ((q l).idealIdealDef γ).core_arithmetic_prop_lem_12 (q l)
  simpa [smul_sub, Finset.mul_sum, -algebraMap_smul, -IntermediateField.algebraMap_apply] using (sum_mem_lem_1038 r _ _).z.2
    (IsSumLtPred r (s := Finset.univ) (c := c) (by simpa [smul_sub, Finset.mul_sum, sub_eq_zero] using m γ u) (Λ i))
theorem artin_galois_exists_lem_330 (x : S.F) : ∃ j b, b ≠ 0 ∧ (∃ h, S.MatrixLinearNs910 (k * j) b h) ∧ ∃ h, S.MatrixLinearNs910 (k * j) (x * b) h := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 S.nu_2.1
  obtain ⟨l, c, y, h, q, z⟩ := S.val_mem_lem u.1.1 (j := w) (mul_comm w _ ▸ mvpoly_poly_weighted_homog_eq_lem_16 u.1.2.1 (k + 1))
  obtain ⟨l', c', y', h', q', z'⟩ := S.val_mem_lem u.1.1 (j := w) (f := f * g ^ k) (by
    convert witt_subspace_eq_lem_688 u.2.1 (mvpoly_poly_weighted_homog_eq_lem_16 u.1.2.1 k) using 1; ring)
  obtain ⟨Λ, n⟩ := sum_ne_zero_lem_90 (k := AlgebraicNumbers) (z.symm.trans_ne (pow_ne_zero _ u.1.2.2))
  obtain ⟨L, p⟩ := S.idealSumDef Λ
  refine ⟨w, _, mt (sum_mem_lem_1038 q _ _).z.2 n, ⟨_, sum_mem_lem_1038 q _ _⟩, _, (congrArg (S.MatrixLinearNs910 _ · _) ?_).mp (sum_mem_lem_1038 q' .univ fun i => Λ (c' i))⟩
  simp only [← p _ _, ← map_sum]
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]
  refine congrArg L (mul_right_cancel₀ (pow_ne_zero ((k + 1) * w) S.prop_fld_754.1) ?_)
  rw [mul_assoc, ← sum_mem_lem_6 q, ← sum_mem_lem_6 q', ← z, ← z', map_mul, ← e, pow_succ', map_mul, mul_assoc]
end CoreArithmeticNs2740

end PureShimura.MatrixLinearNs14.W
