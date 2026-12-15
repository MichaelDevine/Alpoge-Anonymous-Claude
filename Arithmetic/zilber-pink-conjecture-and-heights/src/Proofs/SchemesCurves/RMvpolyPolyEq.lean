import Proofs.SchemesCurves.PolynomialRingsNs526AlgebraicNumbers
import Proofs.SchemesCurves.ESchemesCurvesNs410

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.R
open ArtinGaloisNs1838.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open MvPolynomial (eval₂Hom eval₂Hom_X' X)
open TrivSqZeroExt (inl inr)
open scoped TensorProduct

variable {p n : ℕ} {R S T A B σ : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
abbrev ev (t : σ → R) : MvPolynomial σ ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem mvpoly_poly_eq_lem_580 {g g' : MvPolynomial σ ℤ →+* R} (h : ∀ i, g (X i) = g' (X i)) : g = g' := MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) h
theorem computable_eq_lem_1182 (φ : R →+* A) (t : σ → R) : φ.comp (ev t) = ev (φ ∘ t) := mvpoly_poly_eq_lem_580 (by simp)
theorem schemes_curves_eq_lem_3942 {f : A →+* B} {g : B →+* T} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale := RingHom.Etale.stableUnderComposition _ _ a b
theorem schemes_curves_eq_lem_1776 {f : A →+* B} (h : f.Etale) : SchemesCurvesNs856 p f := by algebraize [f]; exact matrix_linear_prop_lem_1848
theorem surj_exists_lem_10 {f : A →+* B} (h : f.Etale) {a : A} (r : IsRegular a) : IsRegular (f a) := by algebraize [f]; exact schemes_curves_eq_lem_2862 r
theorem matrixLinearDef_496 {f : S →+* R} (h : f.Etale) (ε : B →+* A) (s : Function.Surjective ε) (k : IsAdicComplete (RingHom.ker ε) B) (x : S →+* B)
    (z : R →+* A) (e : z.comp f = ε.comp x) : ∃ θ : R →+* B, (∀ a, ε (θ a) = z a) ∧ θ.comp f = x := by
  algebraize [f, x]
  let r := RingHom.quotientKerEquivOfSurjective s
  obtain ⟨ψ, e'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := S) (I := RingHom.ker ε)
    ⟨r.symm.toRingHom.comp z, fun a => r.symm_apply_eq.2 (DFunLike.congr_fun e a)⟩
  exact ⟨ψ, fun u => (r.symm_apply_eq.1 (DFunLike.congr_fun e' u).symm).symm, ψ.comp_algebraMap⟩
theorem schemes_curves_eq_of_ideal_lem_304 {f : S →+* R} (h : f.Etale) {J : Ideal B} (k : IsHausdorff J B) {g g' : R →+* B} (e : g.comp f = g'.comp f)
    (m : ∀ a, g a - g' a ∈ J) : g = g' := by
  algebraize [f, g.comp f]
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := S) (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', fun r => (DFunLike.congr_fun e r).symm⟩) J (by simpa using k.iInf_pow_smul) fun z => Ideal.Quotient.eq.2 (m z))
theorem polynomial_rings_eventually_of_mvpoly_poly_lem_14 (e : B ≃+ (σ → A)) (c : IsAdicComplete (I p A) A) : IsAdicComplete (I p B) B := by
  have a : ∀ {B : Type} [CommRing B] n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∃ w, x - y = p ^ n • w := fun n x y => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [nsmul_eq_mul, Nat.cast_pow]; rfl
  have b : ∀ n (x y : B), x ≡ y [SMOD (I p B ^ n • ⊤ : Submodule B B)] ↔ ∀ i, e x i ≡ e y i [SMOD (I p A ^ n • ⊤ : Submodule A A)] :=
    fun n x y => by
      simp only [a]
      refine ⟨fun ⟨w, h⟩ i => ⟨e w i, by rw [← Pi.sub_apply, ← map_sub, h, map_nsmul]; rfl⟩, fun h => ?_⟩
      choose w h using h
      exact ⟨e.symm w, e.injective (by rw [map_sub, map_nsmul, e.apply_symm_apply]; exact funext h)⟩
  refine (isAdicComplete_iff _ _).2 ⟨⟨fun x h => e.map_eq_zero_iff.1 (funext fun i => c.toIsHausdorff.haus _ fun n => by
    simpa using (b n x 0).1 (h n) i)⟩, ⟨fun f h => ?_⟩⟩
  choose L hL using fun i => c.toIsPrecomplete.prec (f := fun n => e (f n) i) fun l => (b _ _ _).1 (h l) i
  exact ⟨e.symm L, fun n => (b _ _ _).2 fun i => by rw [e.apply_symm_apply]; exact hL i n⟩
theorem convexMeasureDef_4 {g : A →+* B} (h : g.Etale) {P Q : Ideal B} (a : P.IsPrime) (b : Q.IsPrime) (l : P ≤ Q) (l' : Q.comap g ≤ P.comap g) : P = Q := by
  algebraize [g]
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) P Q l (le_antisymm (Ideal.comap_mono l) l')
theorem mvpoly_poly_exists_of_ideal_prime_lem [IsDomain B] {g : A →+* B} (h : g.Etale) {f : B} (n : f ≠ 0) : ∃ a, g a ≠ 0 ∧ f ∣ g a := by_contra fun q => by
  obtain ⟨Q, b, l, d⟩ := Ideal.exists_le_prime_disjoint (span {f}) (((nonZeroDivisors B).comap g).map g) (Set.disjoint_left.2 (by
    rintro _ m ⟨a, b, rfl⟩
    exact q ⟨a, nonZeroDivisors.ne_zero b, Ideal.mem_span_singleton.1 m⟩))
  exact n ((convexMeasureDef_4 h Ideal.isPrime_bot b bot_le fun a m => by_contra fun z =>
    Set.disjoint_left.1 d m ⟨a, mem_nonZeroDivisors_of_ne_zero z, rfl⟩).ge (l (Ideal.mem_span_singleton_self f)))
theorem norm_integral_eq_of_measurable_lem [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] {f : A →+* B} (h : f.Etale) : IsIntegrallyClosed B := by
  algebraize [f]
  let K := FractionRing A
  have : IsFractionRing B (B ⊗[A] K) := (IsLocalization.iff_of_le_of_exists_dvd (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) _
    (by rintro _ ⟨a, m, rfl⟩; exact (surj_exists_lem_10 h (isRegular_iff_mem_nonZeroDivisors.2 m)).mem_nonZeroDivisors) fun b m =>
      let ⟨a, a1, a2⟩ := mvpoly_poly_exists_of_ideal_prime_lem h (nonZeroDivisors.ne_zero m)
      ⟨_, ⟨a, mem_nonZeroDivisors_of_ne_zero fun e => a1 (e ▸ map_zero f), rfl⟩, a2⟩).1 inferInstance
  refine (isIntegrallyClosed_iff (B ⊗[A] K)).2 fun {z} i => ?_
  obtain ⟨x, e⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B) (B := K)).2 ⟨z, i⟩
  obtain rfl := congrArg Subtype.val e
  clear e i
  induction x with
  | add x y a b => rw [map_add]; exact (algebraMap B (B ⊗[A] K)).range.add_mem a b
  | tmul b a =>
    obtain ⟨a', e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral a.2
    refine ⟨a' • b, ?_⟩
    show (a' • b) ⊗ₜ 1 = b ⊗ₜ a.1
    rw [TensorProduct.smul_tmul, ← e, Algebra.algebraMap_eq_smul_one]
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (c : MatrixLinearNs1610 p A) [IsDomain (A ⧸ I p A)] : IsDomain A := by
  classical
  have f : ∀ a : A, a ≠ 0 → ∃ k b, a = p ^ k * b ∧ mk (I p A) b ≠ 0 := fun a n => by
    have h : ∃ k, ¬ (p : A) ^ (k + 1) ∣ a := not_forall.1 fun d => n (ideal_eq_zero_lem_26 c.witt_subspace_eq_zero_lem_8 pm fun k => (pow_dvd_pow _ k.le_succ).trans (d k))
    obtain ⟨b, e⟩ : (p : A) ^ Nat.find h ∣ a := by
      cases e : Nat.find h with
      | zero => simp
      | succ k => exact not_not.1 (Nat.find_min h (e ▸ k.lt_succ_self))
    exact ⟨_, b, e, fun z => Nat.find_spec h (by rw [pow_succ]; exact (mul_dvd_mul_left _ (core_arithmetic_exists_lem_28.1 z)).trans e.symm.dvd)⟩
  have := (mk (I p A)).domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} e => by_contra fun q => by
    obtain ⟨k, a, rfl, a0⟩ := f a fun z => q (.inl z)
    obtain ⟨l, b, rfl, matrix_linear_eq_lem_4104⟩ := f b fun z => q (.inr z)
    rw [mul_mul_mul_comm, ← pow_add, (c.1.pow _).1.mul_left_eq_zero_iff] at e
    exact mul_ne_zero a0 matrix_linear_eq_lem_4104 (by rw [← map_mul, e, map_zero])⟩
  exact NoZeroDivisors.to_isDomain A

abbrev norm_ne_zero_of_deriv_inj_lem (A : Type) [CommRing A] : DualNumber A →+* A := (TrivSqZeroExt.fstHom A A A).toRingHom
theorem ideal_eq_lem_72 : IsAdicComplete (RingHom.ker (norm_ne_zero_of_deriv_inj_lem A)) (DualNumber A) := schemes_curves_prop_of_ideal_lem_66 (TrivSqZeroExt.kerIdeal_sq A A)
def det_sum_exists_lem {φ : R →+* A} {δ : R →+ A} (h : MatrixLinearNs380 φ δ) : R →+* DualNumber A where
  toFun s := inl (φ s) + inr (δ s)
  map_one' := by ext <;> simp [show δ 1 = 0 by simpa using h 1 1]
  map_zero' := by simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h x y]
@[simp] theorem deriv_eq_of_mvpoly_poly_lem_28 {φ : R →+* A} {δ : R →+ A} (h : MatrixLinearNs380 φ δ) (s : R) : det_sum_exists_lem h s = inl (φ s) + inr (δ s) := rfl
theorem schemes_curves_eq_lem_1714 (θ : R →+* DualNumber R) (a : ∀ x, (θ x).fst = x) : ∃ d : Derivation ℤ R R, ∀ x, d x = (θ x).snd :=
  ⟨.mk' ((TrivSqZeroExt.sndHom R R).toAddMonoidHom.comp θ.toAddMonoidHom).toIntLinearMap fun x y => by simp [a, mul_comm], fun _ => rfl⟩
theorem sum_eq_lem_366 (φ : R →+* A) (d : Derivation ℤ R R) : MatrixLinearNs380 φ (φ.toAddMonoidHom.comp d.toAddMonoidHom) := fun a b => by simp [mul_comm]

variable {t : Fin n → R} (h : MatrixLinearNs2828 t)
include h
theorem log_card_sum_le_lem {d : Fin n → Derivation ℤ R R} (hd : LinearRecurrenceNs14 d t) {φ : R →+* A} {δ : R →+ A} (l : MatrixLinearNs380 φ δ) (a : R) :
    δ a = ∑ j, δ (t j) * φ (d j a) := by
  let δ' : R →+ A := .mk' (fun a => ∑ j, δ (t j) * φ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  have l' : MatrixLinearNs380 φ δ' := fun a b => by
    simp [δ', mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  simpa [δ'] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (schemes_curves_eq_of_ideal_lem_304 h ideal_eq_lem_72.toIsHausdorff (g := det_sum_exists_lem l) (g' := det_sum_exists_lem l')
    (mvpoly_poly_eq_lem_580 fun i => by simp [δ', hd _ _, apply_ite φ]) fun a => by simp [RingHom.mem_ker]) a)
theorem sum_mem_of_separable_lem_4 (v : Fin n → R) : ∃ d : Derivation ℤ R R, ∀ l, d (t l) = v l := by
  obtain ⟨θ, a, b⟩ := matrixLinearDef_496 h (norm_ne_zero_of_deriv_inj_lem R) TrivSqZeroExt.fst_surjective ideal_eq_lem_72 (ev fun l => inl (t l) + inr (v l)) (.id R) (mvpoly_poly_eq_lem_580 (by simp))
  obtain ⟨d, e⟩ := schemes_curves_eq_lem_1714 θ a
  exact ⟨d, fun l => (e _).trans (by simpa using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun b (X l)))⟩
theorem SchemesCurvesStruct68 : Algebra.FiniteType ℤ R := RingHom.finiteType_algebraMap.1 (RingHom.ext_int ((ev t).comp (algebraMap ℤ _)) (algebraMap ℤ R) ▸
  (RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).2.2).comp
    (RingHom.finiteType_algebraMap.2 inferInstance))
theorem submodule_mem_lem_352 : IsNoetherianRing R := have := SchemesCurvesStruct68 h; Algebra.FiniteType.isNoetherianRing ℤ R
theorem schemes_curves_iff_lem_50 {q : ℕ} (z : 0 < q) : IsRegular (q : R) := map_natCast (ev t) q ▸ surj_exists_lem_10 h (.of_ne_zero (Nat.cast_ne_zero.2 z.ne'))
theorem matrix_iff_lem_170 (φ : R →+* A) : MatrixLinearNs2828 (φ ∘ t) ↔ φ.Etale := by
  rw [MatrixLinearNs2828, ← ev, ← computable_eq_lem_1182]; exact ⟨witt_subspace_prop_lem_2 h, schemes_curves_eq_lem_3942 h⟩
theorem matrix_linear_eq_lem_128 {d : Fin n → Derivation ℤ R R} (hd : LinearRecurrenceNs14 d t) (τ : Fin n → R) (u : IsUnit (Matrix.of fun i j => d i (τ j))) : MatrixLinearNs2828 τ := by
  let := (ev τ).toAlgebra
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun T _ _ J s => ?_, RingHom.FinitePresentation.of_finiteType.1
    (.of_comp_finiteType (f := algebraMap ℤ _) (RingHom.ext_int (algebraMap ℤ R) ((ev τ).comp (algebraMap ℤ _)) ▸
      RingHom.finiteType_algebraMap.2 (SchemesCurvesStruct68 h)))⟩
  have sumDef_528 : ∀ y y' : R →+* T, (∀ f, y' f - y f ∈ J) → (fun l => y' (τ l) - y (τ l)) =
      Matrix.vecMul (fun i => y' (t i) - y (t i)) (y.mapMatrix (.of fun i l => d i (τ l))) := fun y y' m =>
    funext fun l => log_card_sum_le_lem h hd (φ := y) (δ := y'.toAddMonoidHom - y.toAddMonoidHom) (fun a b => by
      have : (y' a - y a) * (y' b - y b) = 0 := s.le (sq J ▸ Ideal.mul_mem_mul (m a) (m b))
      simp; linear_combination this) (τ l)
  have k : ∀ {B : Type} [CommRing B] [Algebra (MvPolynomial (Fin n) ℤ) B] (y : R →ₐ[MvPolynomial (Fin n) ℤ] B) l,
      y (τ l) = algebraMap (MvPolynomial (Fin n) ℤ) B (X l) := fun y l =>
    (congrArg y (eval₂Hom_X' (Int.castRingHom R) τ l).symm).trans (y.commutes (X l))
  refine ⟨fun y' y e => ?_, fun x => ?_⟩
  · have m : ∀ f, y' f - y f ∈ J := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun e _)
    have := Matrix.vecMul_injective_of_isUnit (u.map (y : R →+* T).mapMatrix) ((sumDef_528 y y' m).symm.trans
      ((funext fun l => sub_eq_zero.2 ((k y' l).trans (k y l).symm)).trans (Matrix.zero_vecMul _).symm))
    exact AlgHom.coe_ringHom_injective (schemes_curves_eq_of_ideal_lem_304 h (schemes_curves_prop_of_ideal_lem_66 s).toIsHausdorff (mvpoly_poly_eq_lem_580 fun i => by simpa [sub_eq_zero] using congrFun this i) m)
  have L : ∀ v : Fin n → T, (∀ i, mk J (v i) = x (t i)) → ∃ y : R →+* T, (∀ f, mk J (y f) = x f) ∧ ∀ i, y (t i) = v i := fun v e =>
    let ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrixLinearDef_496 h (mk J) mk_surjective (J.mk_ker.symm ▸ schemes_curves_prop_of_ideal_lem_66 s) (ev v) x (mvpoly_poly_eq_lem_580 (by simp [e]))
    ⟨y, core_arithmetic_le_lem_1694, fun i => by simpa using DFunLike.congr_fun y2 (X i)⟩
  choose v e using fun i => mk_surjective (x (t i))
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := L v e
  obtain ⟨N, hN⟩ := (u.map y.mapMatrix).exists_left_inv
  obtain ⟨y', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := L (v + Matrix.vecMul (fun l => algebraMap (MvPolynomial (Fin n) ℤ) T (X l) - y (τ l)) N) fun i =>
    (Ideal.Quotient.eq.2 (by
      rw [Pi.add_apply, add_sub_cancel_left, Matrix.vecMul, dotProduct]
      exact sum_mem fun l _ => J.mul_mem_right _ (Ideal.Quotient.eq.1 ((core_arithmetic_le_lem_1694 _).trans (k x l)).symm))).trans (e i)
  have := sumDef_528 y y' fun f => Ideal.Quotient.eq.1 ((matrix_linear_mem_lem_1776 f).trans (core_arithmetic_le_lem_1694 f).symm)
  simp only [y2, matrix_linear_ne_zero_lem_38, Pi.add_apply, add_sub_cancel_left, Matrix.vecMul_vecMul, hN, Matrix.vecMul_one] at this
  exact ⟨⟨y', DFunLike.congr_fun (mvpoly_poly_eq_lem_580 (g := y'.comp (ev τ)) fun l => by simpa using congrFun this l)⟩, AlgHom.ext matrix_linear_mem_lem_1776⟩
omit h

theorem deriv_sum_eq_of_coeff_lem : IsAnalyticDerivExistsPred := fun _ _ _ t h => ⟨Classical.skolem.1 fun i => sum_mem_of_separable_lem_4 h _, fun d hd => ⟨fun i j a => by
  simpa [LieRing.of_associative_ring_bracket, hd _ _, apply_ite (d _), sub_eq_zero] using log_card_sum_le_lem h hd (sum_eq_lem_366 (.id _) ⁅d i, d j⁆) a,
  fun _ _ _ _ => log_card_sum_le_lem h hd⟩⟩
theorem schemes_curves_eq_lem_1186 : IsMatrixIffPred16 := fun _ _ _ t h => ⟨submodule_mem_lem_352 h, SchemesCurvesStruct68 h, fun _ => schemes_curves_iff_lem_50 h, fun A _ φ => ⟨matrix_iff_lem_170 h φ, fun q e ⟨_, _, _⟩ ⟨_, _, _⟩ r d =>
  by_contra fun z => (surj_exists_lem_10 (ideal_iff_lem_6.1 (schemes_curves_eq_lem_1776 e)) (.of_ne_zero (mt core_arithmetic_exists_lem_28.1 z))).ne_zero (core_arithmetic_exists_lem_28.2 d)⟩, fun _ => ⟨norm_integral_eq_of_measurable_lem h, fun _ τ hd => matrix_linear_eq_lem_128 h hd τ⟩⟩
theorem schemes_curves_exists_lem_148 : SchemesCurvesStruct94 := by
  intro S R R' _ _ _ ψ ψ'
  algebraize [ψ, ψ']
  have U : ∀ (A : Type) [CommRing A] (ξ : R →+* A) (val_fld_48 : R' →+* A), ξ.comp ψ = val_fld_48.comp ψ' → ∃ ζ : R ⊗[S] R' →+* A,
      ζ.comp (algebraMap R _) = ξ ∧ ζ.comp Algebra.TensorProduct.includeRight.toRingHom = val_fld_48 := fun A _ ξ val_fld_48 e =>
    let := (ξ.comp ψ).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (⟨ξ, fun _ => rfl⟩ : R →ₐ[S] A) ⟨val_fld_48, fun r => (DFunLike.congr_fun e r).symm⟩).toRingHom,
      by ext; simp, by ext; simp⟩
  have c : (algebraMap R (R ⊗[S] R')).comp ψ = Algebra.TensorProduct.includeRight.toRingHom.comp ψ' :=
    RingHom.ext fun r => (Algebra.TensorProduct.includeRight.commutes r).symm
  refine ⟨R ⊗[S] R', inferInstance, _, _, c, eq_top_iff.2 fun x m => ?_,
    fun e => have : Algebra.Etale S R' := e; RingHom.etale_algebraMap.2 inferInstance,
    fun e => have : Module.Finite S R' := e; RingHom.finite_algebraMap.2 inferInstance, U, fun δ δ' l l' e => ?_⟩
  · clear m
    induction x with
    | add x y a b => exact add_mem a b
    | tmul a b =>
      rw [show a ⊗ₜ[S] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) by simp]
      exact mul_mem (SetLike.le_def.1 le_sup_left ⟨a, rfl⟩) (SetLike.le_def.1 le_sup_right ⟨b, rfl⟩)
  obtain ⟨θ, a, b⟩ := U _ (det_sum_exists_lem l) (det_sum_exists_lem l') (RingHom.ext fun s => congrArg₂ (inl · + inr ·) (DFunLike.congr_fun c s) (e s))
  obtain ⟨d, e⟩ := schemes_curves_eq_lem_1714 θ (DFunLike.congr_fun (Algebra.TensorProduct.ringHom_ext (f := (norm_ne_zero_of_deriv_inj_lem _).comp θ) (g := .id _)
    (RingHom.ext fun r => (congrArg (norm_ne_zero_of_deriv_inj_lem _) (DFunLike.congr_fun a r)).trans (by simp))
    (RingHom.ext fun r => (congrArg (norm_ne_zero_of_deriv_inj_lem _) (DFunLike.congr_fun b r)).trans (by simp))))
  exact ⟨d, fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp)),
    fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun b r)).trans (by simp))⟩
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_152 {ι : R →+* S} : LinearRecurrenceNatNs8 p ι ↔ MatrixLinearNs1610 p S ∧ MatrixLinearNs62 p ι := by
  simp only [LinearRecurrenceNatNs8, MatrixLinearNs1610, MatrixLinearNs62, and_assoc, ← sub_eq_iff_eq_add']; rfl
theorem bij_eq_lem_46 {ι : R →+* S} (i : MatrixLinearNs62 p ι) [IsDomain (R ⧸ I p R)] : IsDomain (S ⧸ I p S) :=
  (RingEquiv.ofBijective _ (det_card_iff_lem.1 i)).symm.toMulEquiv.isDomain _
theorem tendsto_eq_lem_400 : IsMatrixLinearEqPred1916 := fun p n R _ t hp ⟨h, _, _⟩ => by
  refine ⟨by simpa only [polynomial_rings_eq_zero_of_mvpoly_poly_lem_152] using ArtinGaloisNs1838.E.tendsto_eq_lem_400 (schemes_curves_iff_lem_50 h hp.pos), fun S _ ι c => ?_⟩
  obtain ⟨c, i⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_152.1 c
  have := bij_eq_lem_46 i
  have := submodule_mem_lem_352 h
  refine ⟨(injective_iff_map_eq_zero _).2 fun a e => ideal_eq_zero_lem_26 (.of_isDomain _ (Ideal.Quotient.nontrivial_iff.1 inferInstance)) pm fun k =>
    schemes_curves_dvd_lem_8 c.1 i.2 k a (e ▸ dvd_zero _), matrix_linear_prop_of_mvpoly_poly_lem_2 c, det_card_iff_lem.1 i,
    ⟨_, schemes_curves_eq_lem_3942 (.of_bijective (MvPolynomial.mapEquiv (Fin n) (Int.quotientSpanNatEquivZMod p).symm).bijective)
      (mvpoly_poly_iff_lem_144.1 (show SchemesCurvesNs856 p (ev (ι ∘ t)) from computable_eq_lem_1182 ι t ▸ (schemes_curves_eq_lem_1776 h).comp i.measurableDef_2)),
      fun l => (congrArg _ (MvPolynomial.map_X _ l)).trans (eval₂Hom_X' _ _ l)⟩,
    fun A _ f a => extend_2 c.1 i a pm f, fun d => ?_, fun A _ δ a e => AddMonoidHom.ext (matrix_det_eq_lem_252 i.1 a pm δ e)⟩
  obtain ⟨θ, a, -⟩ := extend_2 c.1 i (polynomial_rings_eventually_of_mvpoly_poly_lem_14 (B := DualNumber S) (LinearEquiv.finTwoArrow S S).symm.toAddEquiv c.2) pm (det_sum_exists_lem (sum_eq_lem_366 ι d))
  obtain ⟨d', e⟩ := schemes_curves_eq_lem_1714 θ (DFunLike.congr_fun (schemes_curves_eq_lem_3492 i.1 c.witt_subspace_eq_zero_lem_8 pm (g := (norm_ne_zero_of_deriv_inj_lem S).comp θ) (g' := .id S)
    (RingHom.ext fun r => (congrArg (norm_ne_zero_of_deriv_inj_lem _) (DFunLike.congr_fun a r)).trans (by simp))))
  exact ⟨d', fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp))⟩

end PureShimura.PolynomialRingsNs526.R
