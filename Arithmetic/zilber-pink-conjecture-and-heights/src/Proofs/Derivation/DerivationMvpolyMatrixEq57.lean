import Proofs.Derivation.DerivationMvpolyPoly71
import Proofs.MvPolynomial.MvpolyPolySubmodule42

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.R
open aux_sym_6390.E
open Ideal (span)
open Ideal.Quotient (mk mk_surjective eq_zero_iff_mem)
open MvPolynomial (eval₂Hom eval₂Hom_X' X)
open TrivSqZeroExt (inl inr)
open scoped TensorProduct

variable {p n : ℕ} {R S T A B σ : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
abbrev ev (t : σ → R) : MvPolynomial σ ℤ →+* R := eval₂Hom (Int.castRingHom R) t
theorem eq_of_mvpoly_ring_hom_lem_14 {g g' : MvPolynomial σ ℤ →+* R} (h : ∀ i, g (X i) = g' (X i)) : g = g' := MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) h
theorem aux_lem_29786 (φ : R →+* A) (t : σ → R) : φ.comp (ev t) = ev (φ ∘ t) := eq_of_mvpoly_ring_hom_lem_14 (by simp)
theorem aux_sym_10632 {f : A →+* B} {g : B →+* T} (a : f.Etale) (b : g.Etale) : (g.comp f).Etale := RingHom.Etale.stableUnderComposition _ _ a b
theorem aux_lem_14480 {f : A →+* B} (h : f.Etale) : aux_sym_9612 p f := by algebraize [f]; exact aux_lem_24507
theorem aux_sym_7756 {f : A →+* B} (h : f.Etale) {a : A} (r : IsRegular a) : IsRegular (f a) := by algebraize [f]; exact alg_hom_lem_154 r
theorem aux_sym_3519 {f : S →+* R} (h : f.Etale) (ε : B →+* A) (s : Function.Surjective ε) (k : IsAdicComplete (RingHom.ker ε) B) (x : S →+* B)
    (z : R →+* A) (e : z.comp f = ε.comp x) : ∃ θ : R →+* B, (∀ a, ε (θ a) = z a) ∧ θ.comp f = x := by
  algebraize [f, x]
  let r := RingHom.quotientKerEquivOfSurjective s
  obtain ⟨ψ, e'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := S) (I := RingHom.ker ε)
    ⟨r.symm.toRingHom.comp z, fun a => r.symm_apply_eq.2 (DFunLike.congr_fun e a)⟩
  exact ⟨ψ, fun u => (r.symm_apply_eq.1 (DFunLike.congr_fun e' u).symm).symm, ψ.comp_algebraMap⟩
theorem eq_of_ideal_ring_hom_lem_15 {f : S →+* R} (h : f.Etale) {J : Ideal B} (k : IsHausdorff J B) {g g' : R →+* B} (e : g.comp f = g'.comp f)
    (m : ∀ a, g a - g' a ∈ J) : g = g' := by
  algebraize [f, g.comp f]
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext_of_iInf (R := S) (g₁ := ⟨g, fun _ => rfl⟩)
    (g₂ := ⟨g', fun r => (DFunLike.congr_fun e r).symm⟩) J (by simpa using k.iInf_pow_smul) fun z => Ideal.Quotient.eq.2 (m z))
theorem aux_lem_12587 (e : B ≃+ (σ → A)) (c : IsAdicComplete (I p A) A) : IsAdicComplete (I p B) B := by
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
theorem aux_decl_62 {g : A →+* B} (h : g.Etale) {P Q : Ideal B} (a : P.IsPrime) (b : Q.IsPrime) (l : P ≤ Q) (l' : Q.comap g ≤ P.comap g) : P = Q := by
  algebraize [g]
  exact Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) P Q l (le_antisymm (Ideal.comap_mono l) l')
theorem aux_sym_299 [IsDomain B] {g : A →+* B} (h : g.Etale) {f : B} (n : f ≠ 0) : ∃ a, g a ≠ 0 ∧ f ∣ g a := by_contra fun q => by
  obtain ⟨Q, b, l, d⟩ := Ideal.exists_le_prime_disjoint (span {f}) (((nonZeroDivisors B).comap g).map g) (Set.disjoint_left.2 (by
    rintro _ m ⟨a, b, rfl⟩
    exact q ⟨a, nonZeroDivisors.ne_zero b, Ideal.mem_span_singleton.1 m⟩))
  exact n ((aux_decl_62 h Ideal.isPrime_bot b bot_le fun a m => by_contra fun z =>
    Set.disjoint_left.1 d m ⟨a, mem_nonZeroDivisors_of_ne_zero z, rfl⟩).ge (l (Ideal.mem_span_singleton_self f)))
theorem aux_sym_2804 [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] {f : A →+* B} (h : f.Etale) : IsIntegrallyClosed B := by
  algebraize [f]
  let K := FractionRing A
  have : IsFractionRing B (B ⊗[A] K) := (IsLocalization.iff_of_le_of_exists_dvd (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) _
    (by rintro _ ⟨a, m, rfl⟩; exact (aux_sym_7756 h (isRegular_iff_mem_nonZeroDivisors.2 m)).mem_nonZeroDivisors) fun b m =>
      let ⟨a, a1, a2⟩ := aux_sym_299 h (nonZeroDivisors.ne_zero m)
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
theorem aux_sym_94 (c : aux_sym_6279 p A) [IsDomain (A ⧸ I p A)] : IsDomain A := by
  classical
  have f : ∀ a : A, a ≠ 0 → ∃ k b, a = p ^ k * b ∧ mk (I p A) b ≠ 0 := fun a n => by
    have h : ∃ k, ¬ (p : A) ^ (k + 1) ∣ a := not_forall.1 fun d => n (eq_zero_of_ideal_lem_2 c.aux_lem_465 pm fun k => (pow_dvd_pow _ k.le_succ).trans (d k))
    obtain ⟨b, e⟩ : (p : A) ^ Nat.find h ∣ a := by
      cases e : Nat.find h with
      | zero => simp
      | succ k => exact not_not.1 (Nat.find_min h (e ▸ k.lt_succ_self))
    exact ⟨_, b, e, fun z => Nat.find_spec h (by rw [pow_succ]; exact (mul_dvd_mul_left _ (aux_lem_436.1 z)).trans e.symm.dvd)⟩
  have := (mk (I p A)).domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} e => by_contra fun q => by
    obtain ⟨k, a, rfl, a0⟩ := f a fun z => q (.inl z)
    obtain ⟨l, b, rfl, aux_sym_3389⟩ := f b fun z => q (.inr z)
    rw [mul_mul_mul_comm, ← pow_add, (c.1.pow _).1.mul_left_eq_zero_iff] at e
    exact mul_ne_zero a0 aux_sym_3389 (by rw [← map_mul, e, map_zero])⟩
  exact NoZeroDivisors.to_isDomain A

abbrev aux_sym_98 (A : Type) [CommRing A] : DualNumber A →+* A := (TrivSqZeroExt.fstHom A A A).toRingHom
theorem ring_hom_lem_4 : IsAdicComplete (RingHom.ker (aux_sym_98 A)) (DualNumber A) := of_ideal_lem_29 (TrivSqZeroExt.kerIdeal_sq A A)
def aux_decl_343 {φ : R →+* A} {δ : R →+ A} (h : aux_sym_1288 φ δ) : R →+* DualNumber A where
  toFun s := inl (φ s) + inr (δ s)
  map_one' := by ext <;> simp [show δ 1 = 0 by simpa using h 1 1]
  map_zero' := by simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h x y]
@[simp] theorem aux_eq_lem_2689 {φ : R →+* A} {δ : R →+ A} (h : aux_sym_1288 φ δ) (s : R) : aux_decl_343 h s = inl (φ s) + inr (δ s) := rfl
theorem derivation_eq_of_ring_hom_lem_3 (θ : R →+* DualNumber R) (a : ∀ x, (θ x).fst = x) : ∃ d : Derivation ℤ R R, ∀ x, d x = (θ x).snd :=
  ⟨.mk' ((TrivSqZeroExt.sndHom R R).toAddMonoidHom.comp θ.toAddMonoidHom).toIntLinearMap fun x y => by simp [a, mul_comm], fun _ => rfl⟩
theorem of_derivation_ring_hom_lem_2 (φ : R →+* A) (d : Derivation ℤ R R) : aux_sym_1288 φ (φ.toAddMonoidHom.comp d.toAddMonoidHom) := fun a b => by simp [mul_comm]

variable {t : Fin n → R} (h : aux_sym_10607 t)
include h
theorem aux_decl_49 {d : Fin n → Derivation ℤ R R} (hd : aux_sym_574 d t) {φ : R →+* A} {δ : R →+ A} (l : aux_sym_1288 φ δ) (a : R) :
    δ a = ∑ j, δ (t j) * φ (d j a) := by
  let δ' : R →+ A := .mk' (fun a => ∑ j, δ (t j) * φ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  have l' : aux_sym_1288 φ δ' := fun a b => by
    simp [δ', mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]
  simpa [δ'] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (eq_of_ideal_ring_hom_lem_15 h ring_hom_lem_4.toIsHausdorff (g := aux_decl_343 l) (g' := aux_decl_343 l')
    (eq_of_mvpoly_ring_hom_lem_14 fun i => by simp [δ', hd _ _, apply_ite φ]) fun a => by simp [RingHom.mem_ker]) a)
theorem aux_eq_lem_9706 (v : Fin n → R) : ∃ d : Derivation ℤ R R, ∀ l, d (t l) = v l := by
  obtain ⟨θ, a, b⟩ := aux_sym_3519 h (aux_sym_98 R) TrivSqZeroExt.fst_surjective ring_hom_lem_4 (ev fun l => inl (t l) + inr (v l)) (.id R) (eq_of_mvpoly_ring_hom_lem_14 (by simp))
  obtain ⟨d, e⟩ := derivation_eq_of_ring_hom_lem_3 θ a
  exact ⟨d, fun l => (e _).trans (by simpa using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun b (X l)))⟩
theorem aux_lem_7931 : Algebra.FiniteType ℤ R := RingHom.finiteType_algebraMap.1 (RingHom.ext_int ((ev t).comp (algebraMap ℤ _)) (algebraMap ℤ R) ▸
  (RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).2.2).comp
    (RingHom.finiteType_algebraMap.2 inferInstance))
theorem aux_sym_8437 : IsNoetherianRing R := have := aux_lem_7931 h; Algebra.FiniteType.isNoetherianRing ℤ R
theorem aux_lem_6309 {q : ℕ} (z : 0 < q) : IsRegular (q : R) := map_natCast (ev t) q ▸ aux_sym_7756 h (.of_ne_zero (Nat.cast_ne_zero.2 z.ne'))
theorem iff_of_ring_hom_lem_34 (φ : R →+* A) : aux_sym_10607 (φ ∘ t) ↔ φ.Etale := by
  rw [aux_sym_10607, ← ev, ← aux_lem_29786]; exact ⟨aux_lem_114 h, aux_sym_10632 h⟩
theorem aux_sym_211 {d : Fin n → Derivation ℤ R R} (hd : aux_sym_574 d t) (τ : Fin n → R) (u : IsUnit (Matrix.of fun i j => d i (τ j))) : aux_sym_10607 τ := by
  let := (ev τ).toAlgebra
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.2 fun T _ _ J s => ?_, RingHom.FinitePresentation.of_finiteType.1
    (.of_comp_finiteType (f := algebraMap ℤ _) (RingHom.ext_int (algebraMap ℤ R) ((ev τ).comp (algebraMap ℤ _)) ▸
      RingHom.finiteType_algebraMap.2 (aux_lem_7931 h)))⟩
  have aux_sym_8814 : ∀ y y' : R →+* T, (∀ f, y' f - y f ∈ J) → (fun l => y' (τ l) - y (τ l)) =
      Matrix.vecMul (fun i => y' (t i) - y (t i)) (y.mapMatrix (.of fun i l => d i (τ l))) := fun y y' m =>
    funext fun l => aux_decl_49 h hd (φ := y) (δ := y'.toAddMonoidHom - y.toAddMonoidHom) (fun a b => by
      have : (y' a - y a) * (y' b - y b) = 0 := s.le (sq J ▸ Ideal.mul_mem_mul (m a) (m b))
      simp; linear_combination this) (τ l)
  have k : ∀ {B : Type} [CommRing B] [Algebra (MvPolynomial (Fin n) ℤ) B] (y : R →ₐ[MvPolynomial (Fin n) ℤ] B) l,
      y (τ l) = algebraMap (MvPolynomial (Fin n) ℤ) B (X l) := fun y l =>
    (congrArg y (eval₂Hom_X' (Int.castRingHom R) τ l).symm).trans (y.commutes (X l))
  refine ⟨fun y' y e => ?_, fun x => ?_⟩
  · have m : ∀ f, y' f - y f ∈ J := fun f => Ideal.Quotient.eq.1 (DFunLike.congr_fun e _)
    have := Matrix.vecMul_injective_of_isUnit (u.map (y : R →+* T).mapMatrix) ((aux_sym_8814 y y' m).symm.trans
      ((funext fun l => sub_eq_zero.2 ((k y' l).trans (k y l).symm)).trans (Matrix.zero_vecMul _).symm))
    exact AlgHom.coe_ringHom_injective (eq_of_ideal_ring_hom_lem_15 h (of_ideal_lem_29 s).toIsHausdorff (eq_of_mvpoly_ring_hom_lem_14 fun i => by simpa [sub_eq_zero] using congrFun this i) m)
  have L : ∀ v : Fin n → T, (∀ i, mk J (v i) = x (t i)) → ∃ y : R →+* T, (∀ f, mk J (y f) = x f) ∧ ∀ i, y (t i) = v i := fun v e =>
    let ⟨y, aux_sym_2778, y2⟩ := aux_sym_3519 h (mk J) mk_surjective (J.mk_ker.symm ▸ of_ideal_lem_29 s) (ev v) x (eq_of_mvpoly_ring_hom_lem_14 (by simp [e]))
    ⟨y, aux_sym_2778, fun i => by simpa using DFunLike.congr_fun y2 (X i)⟩
  choose v e using fun i => mk_surjective (x (t i))
  obtain ⟨y, aux_sym_2778, y2⟩ := L v e
  obtain ⟨N, hN⟩ := (u.map y.mapMatrix).exists_left_inv
  obtain ⟨y', aux_sym_7014, aux_sym_619⟩ := L (v + Matrix.vecMul (fun l => algebraMap (MvPolynomial (Fin n) ℤ) T (X l) - y (τ l)) N) fun i =>
    (Ideal.Quotient.eq.2 (by
      rw [Pi.add_apply, add_sub_cancel_left, Matrix.vecMul, dotProduct]
      exact sum_mem fun l _ => J.mul_mem_right _ (Ideal.Quotient.eq.1 ((aux_sym_2778 _).trans (k x l)).symm))).trans (e i)
  have := aux_sym_8814 y y' fun f => Ideal.Quotient.eq.1 ((aux_sym_7014 f).trans (aux_sym_2778 f).symm)
  simp only [y2, aux_sym_619, Pi.add_apply, add_sub_cancel_left, Matrix.vecMul_vecMul, hN, Matrix.vecMul_one] at this
  exact ⟨⟨y', DFunLike.congr_fun (eq_of_mvpoly_ring_hom_lem_14 (g := y'.comp (ev τ)) fun l => by simpa using congrFun this l)⟩, AlgHom.ext aux_sym_7014⟩
omit h

theorem aux_sym_1508 : auxDef_13631 := fun _ _ _ t h => ⟨Classical.skolem.1 fun i => aux_eq_lem_9706 h _, fun d hd => ⟨fun i j a => by
  simpa [LieRing.of_associative_ring_bracket, hd _ _, apply_ite (d _), sub_eq_zero] using aux_decl_49 h hd (of_derivation_ring_hom_lem_2 (.id _) ⁅d i, d j⁆) a,
  fun _ _ _ _ => aux_decl_49 h hd⟩⟩
theorem aux_sym_3403 : matrixRingHomDef_5 := fun _ _ _ t h => ⟨aux_sym_8437 h, aux_lem_7931 h, fun _ => aux_lem_6309 h, fun A _ φ => ⟨iff_of_ring_hom_lem_34 h φ, fun q e ⟨_, _, _⟩ ⟨_, _, _⟩ r d =>
  by_contra fun z => (aux_sym_7756 (iff_of_ring_hom_lem.1 (aux_lem_14480 e)) (.of_ne_zero (mt aux_lem_436.1 z))).ne_zero (aux_lem_436.2 d)⟩, fun _ => ⟨aux_sym_2804 h, fun _ τ hd => aux_sym_211 h hd τ⟩⟩
theorem aux_sym_5310 : derivationRingHomDef_4 := by
  intro S R R' _ _ _ ψ ψ'
  algebraize [ψ, ψ']
  have U : ∀ (A : Type) [CommRing A] (ξ : R →+* A) (aux_sym_444 : R' →+* A), ξ.comp ψ = aux_sym_444.comp ψ' → ∃ ζ : R ⊗[S] R' →+* A,
      ζ.comp (algebraMap R _) = ξ ∧ ζ.comp Algebra.TensorProduct.includeRight.toRingHom = aux_sym_444 := fun A _ ξ aux_sym_444 e =>
    let := (ξ.comp ψ).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (⟨ξ, fun _ => rfl⟩ : R →ₐ[S] A) ⟨aux_sym_444, fun r => (DFunLike.congr_fun e r).symm⟩).toRingHom,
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
  obtain ⟨θ, a, b⟩ := U _ (aux_decl_343 l) (aux_decl_343 l') (RingHom.ext fun s => congrArg₂ (inl · + inr ·) (DFunLike.congr_fun c s) (e s))
  obtain ⟨d, e⟩ := derivation_eq_of_ring_hom_lem_3 θ (DFunLike.congr_fun (Algebra.TensorProduct.ringHom_ext (f := (aux_sym_98 _).comp θ) (g := .id _)
    (RingHom.ext fun r => (congrArg (aux_sym_98 _) (DFunLike.congr_fun a r)).trans (by simp))
    (RingHom.ext fun r => (congrArg (aux_sym_98 _) (DFunLike.congr_fun b r)).trans (by simp))))
  exact ⟨d, fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp)),
    fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun b r)).trans (by simp))⟩
theorem aux_iff_lem_1207 {ι : R →+* S} : aux_sym_7783 p ι ↔ aux_sym_6279 p S ∧ AuxNs199 p ι := by
  simp only [aux_sym_7783, aux_sym_6279, AuxNs199, and_assoc, ← sub_eq_iff_eq_add']; rfl
theorem aux_sym_9991 {ι : R →+* S} (i : AuxNs199 p ι) [IsDomain (R ⧸ I p R)] : IsDomain (S ⧸ I p S) :=
  (RingEquiv.ofBijective _ (aux_iff_lem_1971.1 i)).symm.toMulEquiv.isDomain _
theorem aux_sym_7045 : auxDef_13510 := fun p n R _ t hp ⟨h, _, _⟩ => by
  refine ⟨by simpa only [aux_iff_lem_1207] using aux_sym_6390.E.aux_sym_7045 (aux_lem_6309 h hp.pos), fun S _ ι c => ?_⟩
  obtain ⟨c, i⟩ := aux_iff_lem_1207.1 c
  have := aux_sym_9991 i
  have := aux_sym_8437 h
  refine ⟨(injective_iff_map_eq_zero _).2 fun a e => eq_zero_of_ideal_lem_2 (.of_isDomain _ (Ideal.Quotient.nontrivial_iff.1 inferInstance)) pm fun k =>
    of_ring_hom_lem_125 c.1 i.2 k a (e ▸ dvd_zero _), aux_sym_94 c, aux_iff_lem_1971.1 i,
    ⟨_, aux_sym_10632 (.of_bijective (MvPolynomial.mapEquiv (Fin n) (Int.quotientSpanNatEquivZMod p).symm).bijective)
      (eval_iff_lem_8.1 (show aux_sym_9612 p (ev (ι ∘ t)) from aux_lem_29786 ι t ▸ (aux_lem_14480 h).comp i.aux_sym_4369)),
      fun l => (congrArg _ (MvPolynomial.map_X _ l)).trans (eval₂Hom_X' _ _ l)⟩,
    fun A _ f a => aux_sym_383 c.1 i a pm f, fun d => ?_, fun A _ δ a e => AddMonoidHom.ext (aux_sym_7754 i.1 a pm δ e)⟩
  obtain ⟨θ, a, -⟩ := aux_sym_383 c.1 i (aux_lem_12587 (B := DualNumber S) (LinearEquiv.finTwoArrow S S).symm.toAddEquiv c.2) pm (aux_decl_343 (of_derivation_ring_hom_lem_2 ι d))
  obtain ⟨d', e⟩ := derivation_eq_of_ring_hom_lem_3 θ (DFunLike.congr_fun (aux_sym_9549 i.1 c.aux_lem_465 pm (g := (aux_sym_98 S).comp θ) (g' := .id S)
    (RingHom.ext fun r => (congrArg (aux_sym_98 _) (DFunLike.congr_fun a r)).trans (by simp))))
  exact ⟨d', fun r => (e _).trans ((congrArg _ (DFunLike.congr_fun a r)).trans (by simp))⟩

end aux_sym_6671.aux_sym_2206.R
