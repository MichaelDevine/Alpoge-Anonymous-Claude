import Proofs.CoreArithmetic.PolynomialRingsNs1080CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs1080Lift
import Proofs.PolynomialRings.MatrixLinearNs2644MvpolyPolyCoeff
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.ConstantZeroInjEq352

set_option autoImplicit false
set_option linter.deprecated false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.M.MatrixLinearNs840
section
open MvPolynomial Matrix PureShimura.PolynomialRingsNs2190
open Function hiding eval
variable {k L B σ τ ν : Type} [Field k] [Field L] [CommRing B] [Algebra k L] [Algebra k B]

theorem mvpoly_poly_exists_lem_126 (z : σ → B) (g h : B) (Q : MvPolynomial (σ ⊕ Unit) k) : ∃ (r : B) (N : ℕ), ∀ ψ : B →ₐ[k] L, ψ h ≠ 0 →
    aeval (Sum.elim (fun i => ψ (z i)) fun _ => ψ g / ψ h) Q = ψ r / ψ h ^ N := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap k B c, 0, fun ψ _ => by simp⟩
  | add p q a b =>
    obtain ⟨r, N, a⟩ := a
    obtain ⟨r', N', b⟩ := b
    exact ⟨r * h ^ N' + r' * h ^ N, N + N', fun ψ n => by rw [map_add, a ψ n, b ψ n]; simp only [map_add, map_mul, map_pow]; field_simp; ring⟩
  | mul_X p i a =>
    obtain ⟨r, N, a⟩ := a
    rcases i with i | i
    · exact ⟨r * z i, N, fun ψ n => by rw [map_mul, a ψ n, aeval_X, map_mul, Sum.elim_inl, mul_div_right_comm]⟩
    · exact ⟨r * g, N + 1, fun ψ n => by rw [map_mul, a ψ n, aeval_X, map_mul, Sum.elim_inr, div_mul_div_comm, pow_succ]⟩
theorem convex_measure_eq_lem_120 {A : Subalgebra k B} {f : B} (h : IsAlgebraic A f) {φ : B →ₐ[k] L} (i : Injective φ) :
    {y | ∃ ψ : B →ₐ[k] L, (∀ a ∈ A, ψ a = φ a) ∧ ψ f = y}.Finite := by
  obtain ⟨p, p0, e⟩ := h
  refine (Polynomial.finite_setOf_isRoot ((Polynomial.map_ne_zero_iff (f := φ.toRingHom.comp (algebraMap A B))
    (i.comp Subtype.val_injective)).2 p0)).subset ?_
  rintro _ ⟨ψ, u, rfl⟩
  have := congrArg ψ.toRingHom e
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show ψ.toRingHom.comp (algebraMap A B) =
    φ.toRingHom.comp (algebraMap A B) from RingHom.ext fun a => u a a.2] at this
  exact (Polynomial.eval_map _ _).trans this
def mvpoly_poly_eq_lem (x : σ → B) : MvPolynomial ((σ × Unit) ⊕ Unit) k →ₐ[k] Polynomial B :=
  aeval (Sum.elim (fun i => Polynomial.C (x i.1)) fun _ => Polynomial.X)
theorem matrix_linear_eq_lem_5838 {B' : Type} [CommRing B'] [Algebra k B'] (x : σ → B) (ψ : B →ₐ[k] B') (t : B') (H) :
    (mvpoly_poly_eq_lem x H).eval₂ ψ.toRingHom t = aeval (R := k) (Sum.elim (fun i => ψ (x i.1)) fun _ => t) H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [mvpoly_poly_eq_lem]
  | add p q a b => rw [map_add, map_add, Polynomial.eval₂_add, a, b]
  | mul_X p i a => rw [map_mul, map_mul, Polynomial.eval₂_mul, a]; cases i <;> simp [mvpoly_poly_eq_lem]
theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_112 [IsDomain B] (ψ : B →ₐ[k] L) (η : σ → B) (θ : τ → B) (h : ∀ P : MvPolynomial σ k, ψ (aeval η P) = 0 → aeval η P = 0)
    (r : ∀ j, ∃ Q : MvPolynomial ((σ × Unit) ⊕ Unit) k, aeval (Sum.elim (fun i => η i.1) fun _ => θ j) Q = 0 ∧
      ∃ t, aeval (Sum.elim (fun i => ψ (η i.1)) fun _ => t) Q ≠ 0) (P : MvPolynomial (σ ⊕ τ) k)
    (z : ψ (aeval (Sum.elim η θ) P) = 0) : aeval (Sum.elim η θ) P = 0 := by
  let A := (aeval (R := k) η).range
  let x : σ → A := fun i => ⟨η i, X i, aeval_X η i⟩
  have al : aeval (Sum.elim η θ) P ∈ Subalgebra.algebraicClosure A B := by
    clear z
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact isAlgebraic_algebraMap (algebraMap k A c)
    | add p q u v => rw [map_add]; exact add_mem u v
    | mul_X p i u =>
      rw [map_mul, aeval_X]
      refine mul_mem u (i.rec (fun i => isAlgebraic_algebraMap (x i)) fun j => ?_)
      obtain ⟨Q, q, t, n⟩ := r j
      exact ⟨mvpoly_poly_eq_lem x Q, fun e => n ((matrix_linear_eq_lem_5838 x (ψ.comp A.val) t Q).symm.trans (by rw [e, Polynomial.eval₂_zero])),
        (matrix_linear_eq_lem_5838 x A.val _ Q).trans q⟩
  refine by_contra fun n => Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker ψ) n z al (eq_bot_iff.2 ?_)
  rintro ⟨_, p, rfl⟩ u
  exact Subtype.ext (h p u)
theorem convexMeasureDef_4 {a : σ → L} {c : τ → L} (J : Ideal (MvPolynomial (σ ⊕ τ) k)) [J.IsPrime] (l : ∀ P ∈ J, aeval (Sum.elim a c) P = 0)
    (h : ∀ P, aeval a P = 0 → rename .inl P ∈ J) (r : ∀ j, ∃ Q : MvPolynomial ((σ × Unit) ⊕ Unit) k,
      rename (Sum.map Prod.fst fun _ => j) Q ∈ J ∧ ∃ t, aeval (Sum.elim (fun i => a i.1) fun _ => t) Q ≠ 0)
    (P) (z : aeval (Sum.elim a c) P = 0) : P ∈ J := by
  obtain ⟨B, _, _, _, π, ψ, p, q⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (π : _ →ₐ[k] B) (ψ : B →ₐ[k] L),
      (∀ P, π P = 0 ↔ P ∈ J) ∧ ∀ P, ψ (π P) = aeval (Sum.elim a c) P := ⟨_, _, inferInstance, _, Ideal.Quotient.mkₐ k J, Ideal.Quotient.liftₐ J (aeval (Sum.elim a c)) l,
    fun _ => Ideal.Quotient.eq_zero_iff_mem, AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp J (aeval (Sum.elim a c)) l)⟩
  have e : ∀ {υ : Type} (f : υ → σ ⊕ τ) {y}, (∀ i, y i = π (X (f i))) → ∀ P, aeval y P = π (rename f P) := fun f y u =>
    AlgHom.congr_fun (MvPolynomial.algHom_ext (g := π.comp (rename f)) fun i => by simp [u])
  have e0 := e id (y := Sum.elim (fun i => π (X (.inl i))) fun j => π (X (.inr j))) (Sum.rec (fun _ => rfl) fun _ => rfl) P
  rw [rename_id_apply] at e0
  refine (p P).1 (e0.symm.trans (matrix_linear_eq_zero_of_mvpoly_poly_lem_112 ψ _ _ (fun P u => ?_) (fun j => (r j).imp fun Q u => ⟨?_, ?_⟩) P (by rw [e0, q, z])))
  · rw [e .inl (y := fun i => π (X (.inl i))) fun _ => rfl] at u ⊢
    exact (p _).2 (h P (by rwa [q, aeval_rename] at u))
  · exact (e (Sum.map Prod.fst fun _ => j) (by rintro (_ | _) <;> rfl) Q).trans ((p _).2 u.1)
  · simpa only [q, aeval_X, Sum.elim_inl] using u.2
variable [Fintype σ]
theorem log_card_sum_le_lem {D : L → L} (d : PolynomialRingsNs448 (RingHom.id L) D) (z : ∀ a, D (algebraMap k L a) = 0) (c : σ → L) (P : MvPolynomial σ k) :
    D (aeval c P) = ∑ l, D (c l) * aeval c (pderiv l P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [z]
  | add p q u v => simp [d.1, u, v, mul_add, Finset.sum_add_distrib]
  | mul_X p i u =>
    rw [map_mul, d.2, u]
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply, apply_ite, mul_comm, mul_left_comm, Finset.mul_sum, aeval_def, mul_assoc]
theorem artin_galois_eq_of_mvpoly_poly_lem_104 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra k Ω] (e : Ω →ₐ[k] L) (c : σ → Ω) (v : σ → L)
    (h : ∀ P : MvPolynomial σ k, aeval c P = 0 → ∑ l, v l * e (aeval c (pderiv l P)) = 0) (j : σ)
    (kl : ∀ D, PolynomialRingsNs448 (RingHom.id Ω) D → (∀ l, v l = 0 → D (c l) = 0) → D (c j) = 0) : v j = 0 := by
  classical
  let := e.toRingHom.toAlgebra
  refine (Module.forall_dual_apply_eq_zero_iff Ω _).1 fun φ => ?_
  obtain ⟨ψ, p⟩ := PolynomialRingsNs448.hom (i := (aeval (R := k) c).toRingHom) (δ := fun P => ∑ l, φ (v l) * aeval c (pderiv l P))
    ⟨fun a b => by simp [mul_add, Finset.sum_add_distrib], fun a b => by
      simp [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]⟩
  obtain ⟨D, d, q⟩ := artin_galois_eq_lem_10342 (RingHom.kerLift_injective (aeval (R := k) c).toRingHom) (Ideal.Quotient.lift _ ψ fun P u =>
    TrivSqZeroExt.ext ((p P).1.trans u) ((p P).2.trans (by
      rw [TrivSqZeroExt.snd_zero, ← map_zero φ, ← h P u, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [mul_comm, mul_comm (v l), ← smul_eq_mul, ← map_smul]; rfl)))
    fun a => a.inductionOn fun P => (p P).1
  have s : ∀ l, D (c l) = φ (v l) := fun l => (congrArg D (aeval_X c l).symm).trans ((q (Ideal.Quotient.mk _ (X l))).trans
    ((p _).2.trans (by simp [Pi.single_apply, apply_ite])))
  exact (s j).symm.trans (kl D d fun l u => by rw [s, u, map_zero])
theorem abs_eq_zero_of_mvpoly_poly_lem_16 [Infinite k] {H : MvPolynomial ((σ × Unit) ⊕ Unit) k} (n : H ≠ 0) :
    {w : σ → k | ∀ v, eval (Sum.elim (fun i => v i.1) fun _ => w ⬝ᵥ v) H = 0}.Finite := by
  classical
  have e := fun (v : σ → k) t => matrix_linear_eq_lem_5838 (X : σ → MvPolynomial σ k) (aeval v) t H
  simp only [aeval_X] at e
  refine ((Polynomial.finite_setOf_isRoot (p := mvpoly_poly_eq_lem (X : σ → MvPolynomial σ k) H) fun z => n (MvPolynomial.funext fun y => ?_)).preimage
    (f := fun w : σ → k => ∑ i, w i • X i) fun w _ w' _ u => funext fun i => ?_).subset fun w u => MvPolynomial.funext fun v => ?_
  · have := e (fun i => y (.inl (i, ()))) (y (.inr ()))
    rw [z, Polynomial.eval₂_zero] at this
    exact (congrArg (eval · H) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans this.symm
  · simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) u
  · refine (Polynomial.eval₂_at_apply (eval v) _).symm.trans ((e v _).trans (Eq.trans ?_ (u v)))
    simp [dotProduct]
omit [Fintype σ]
def CoreArithmeticNs1678 (i : ℕ) : Submodule k (MvPowerSeries ν k) where
  carrier := {f | ∀ d, d.degree < i → MvPowerSeries.coeff d f = 0}
  add_mem' a b d l := by rw [map_add, a d l, b d l, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c _ a d l := by rw [map_smul, a d l, smul_zero]
theorem artin_galois_ne_zero_lem_252 {i j : ℕ} {f g : MvPowerSeries ν k} (a : f ∈ CoreArithmeticNs1678 i) (b : g ∈ CoreArithmeticNs1678 j) : f * g ∈ CoreArithmeticNs1678 (i + j) := fun d l => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p m => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, map_add] at l
  exact mul_eq_zero.2 ((lt_or_ge p.1.degree i).imp (a _) fun u => b _ (by omega))
theorem low {u : σ → MvPowerSeries ν k} {w : σ → MvPolynomial ν k} (h : ∀ i, (w i).IsHomogeneous 1 ∧ u i - w i ∈ CoreArithmeticNs1678 2)
    {Q : MvPolynomial σ k} (n : Q ≠ 0) (z : aeval u Q = 0) : ∃ a, homogeneousComponent a Q ≠ 0 ∧ aeval w (homogeneousComponent a Q) = 0 := by
  classical
  have hw : ∀ {a} {H : MvPolynomial σ k}, H.IsHomogeneous a → (aeval w H).IsHomogeneous a := fun e => by
    simpa using e.aeval w fun i => (h i).1
  have combinatoricsGraphDef_452 : ∀ {a} {H : MvPolynomial σ k}, H.IsHomogeneous a → (aeval w H : MvPowerSeries ν k) ∈ CoreArithmeticNs1678 a := fun e d l =>
    (hw e).coeff_eq_zero l.ne
  have mvpolyPolyDef_182 : ∀ {i j} {f : MvPowerSeries ν k}, f ∈ CoreArithmeticNs1678 j → i ≤ j → f ∈ CoreArithmeticNs1678 i := fun a l d m => a d (m.trans_le l)
  let δ := (aeval u).toLinearMap - ((coeToMvPowerSeries.algHom k).comp (aeval w)).toLinearMap
  have mvpoly_poly_det_exists_lem_2 : ∀ H, δ H = aeval u H - (aeval w H : MvPolynomial ν k) := fun H => by simp [δ]
  have r : ∀ a, ∀ H ∈ homogeneousSubmodule σ k 1 ^ a, δ H ∈ CoreArithmeticNs1678 (a + 1) := fun a H m => by
    induction m using Submodule.pow_induction_on_left' with
    | algebraMap c => simp [δ]
    | add x y i _ _ p q => rw [map_add]; exact add_mem p q
    | mem_mul x hx i y hy q =>
      have p : δ x ∈ CoreArithmeticNs1678 2 := (homogeneousSubmodule_one_eq_span_X.trans_le (Submodule.span_le (p := (CoreArithmeticNs1678 2).comap δ).2
        (by rintro _ ⟨i, rfl⟩; simpa [mvpoly_poly_det_exists_lem_2] using (h i).2))) hx
      rw [homogeneousSubmodule_one_pow] at hy
      rw [show δ (x * y) = δ x * δ y + δ x * (aeval w y : MvPolynomial ν k) + (aeval w x : MvPolynomial ν k) * δ y by
        simp only [mvpoly_poly_det_exists_lem_2, map_mul, coe_mul]; ring]
      exact add_mem (add_mem (mvpolyPolyDef_182 (artin_galois_ne_zero_lem_252 p q) (by omega)) (mvpolyPolyDef_182 (artin_galois_ne_zero_lem_252 p (combinatoricsGraphDef_452 hy)) (by omega))) (mvpolyPolyDef_182 (artin_galois_ne_zero_lem_252 (combinatoricsGraphDef_452 hx) q) (by omega))
  have r := fun a => r a _ ((homogeneousSubmodule_one_pow _ a).ge (homogeneousComponent_mem a Q))
  have ex : ∃ a, homogeneousComponent a Q ≠ 0 := by_contra fun c => n (Q.sum_homogeneousComponent.symm.trans
    (Finset.sum_eq_zero fun a _ => not_not.1 (not_exists.1 c a)))
  refine ⟨_, Nat.find_spec ex, MvPolynomial.ext _ _ fun d => by_contra fun c => c ?_⟩
  have e : d.degree = Nat.find ex := by_contra fun e => c ((hw (homogeneousComponent_isHomogeneous _ Q)).coeff_eq_zero e)
  have s : ∀ a, d.degree ≤ a → MvPowerSeries.coeff d (aeval u (homogeneousComponent a Q)) = (aeval w (homogeneousComponent a Q)).coeff d :=
    fun a l => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (mvpoly_poly_det_exists_lem_2 _ ▸ r a d (Nat.lt_succ_of_le l)))
  refine (s _ e.le).symm.trans (Eq.trans ?_ (congrArg (MvPowerSeries.coeff d) z))
  conv_rhs => rw [← Q.sum_homogeneousComponent, map_sum, map_sum]
  symm
  refine Finset.sum_eq_single (Nat.find ex) (fun a _ v => v.lt_or_gt.elim (fun l => ?_) fun l => ?_) fun v => ?_
  · rw [not_not.1 (Nat.find_min ex l), map_zero, map_zero]
  · exact (s a (e.le.trans l.le)).trans ((hw (homogeneousComponent_isHomogeneous _ Q)).coeff_eq_zero (e.trans_ne l.ne))
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using v), map_zero, map_zero]
theorem det_eq_of_coeff_lem [Fintype σ] [Infinite k] {y : σ → k} {φ : MvPowerSeries σ k} {P Q : MvPolynomial ((σ × Unit) ⊕ Unit) k}
    (q : ∀ w, eval w Q = eval (Sum.elim (fun i => y i.1) (fun _ => MvPowerSeries.constantCoeff φ) + w) P) (n : P ≠ 0)
    (z : aeval (Sum.elim (fun i => .C (y i.1) + .X i.1) fun _ => φ) P = 0) : ∃ a, homogeneousComponent a Q ≠ 0 ∧ ∀ v : σ → k,
      eval (Sum.elim (fun i => v i.1) fun _ => (fun i => MvPowerSeries.coeff (.single i 1) φ) ⬝ᵥ v) (homogeneousComponent a Q) = 0 := by
  classical
  generalize e : MvPowerSeries.constantCoeff φ = c at q
  have matrix_linear_ne_zero_lem_334 : Q = aeval (fun i => C (Sum.elim (fun i => y i.1) (fun _ => c) i) + X i) P := MvPolynomial.funext fun w => by
    refine (q w).trans (Eq.trans ?_ (comp_aeval_apply _ (aeval w) P).symm)
    simp only [map_add, aeval_X, aeval_C]
    rfl
  refine (low (u := Sum.elim (fun i => .X i.1) fun _ => φ - .C c)
    (w := Sum.elim (fun i => X i.1) fun _ => ∑ i, MvPowerSeries.coeff (.single i 1) φ • X i) (Q := Q)
    (Sum.rec (fun i => ⟨isHomogeneous_X _ _, by simp⟩) fun _ => ⟨IsHomogeneous.sum _ _ _ fun i _ =>
      (homogeneousSubmodule _ k 1).smul_mem _ (isHomogeneous_X _ i), fun d l => ?ga⟩)
    (fun u => n (MvPolynomial.funext fun w => ?gb)) ?gc).imp fun a h => ⟨h.1, fun v => ?tac_step_4⟩
  case ga =>
    obtain rfl | ⟨i, rfl⟩ : d = 0 ∨ ∃ i, d = .single i 1 := (Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ l)).imp
      (Finsupp.degree_eq_zero_iff d).1 fun e => ((Finsupp.range_single_one.ge e).imp fun _ => Eq.symm)
    · rw [map_sub, coeff_coe]
      simp [e]
    · simp [coeff_X, MvPowerSeries.coeff_C, Finsupp.single_left_inj]
  case gb => rw [← add_sub_cancel (Sum.elim (fun i : σ × Unit => y i.1) fun _ => c) w, ← q, u, map_zero, map_zero]
  case gc =>
    rw [matrix_linear_ne_zero_lem_334, comp_aeval_apply, ← z]
    refine congrArg (aeval · P) (funext ?_)
    rintro (_ | _) <;> simp [MvPowerSeries.algebraMap_apply]
  case tac_step_4 =>
    have := congrArg (aeval v) h.2
    rw [comp_aeval_apply, map_zero] at this
    refine (congrArg (aeval · (homogeneousComponent a Q)) (funext ?_)).trans this
    rintro (_ | _) <;> simp [dotProduct]
end
open MvPolynomial Matrix K K.P PolynomialRingsNs274
open Function hiding eval
open PureShimura.ArtinGaloisNs1350 (AlgebraicNumbers)
variable {σ τ α β : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] {n i j k : ℕ} {s : Sc}
theorem lift {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 n P) : ∃ Q : MvPolynomial σ AlgebraicNumbers, map (algebraMap AlgebraicNumbers ℂ) Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; let ⟨p, a, _, _, z⟩ := h.2 ν
    ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, a, z⟩)⟩, e.symm⟩
theorem matrix_linear_eventually_of_cont_lem {P : MvPolynomial (MatrixLinearNs44.ι ℂ α) ℂ} (h : PolynomialRingsNs8 n P) : MatrixLinearNs2040 ℂ n fun a : α => ev a P := fun _ => ⟨P, h, fun _ => rfl⟩
theorem deriv_supp_mem_of_mvpoly_poly_lem_2 {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 (s.convex_measure_le_lem_54 j) P) (l : σ) : PolynomialRingsNs8 (s.convex_measure_le_lem_54 (j + 1)) (pderiv l P) :=
  ⟨((PolynomialRingsNs1080.deriv_supp_le_of_mvpoly_poly_lem l P).trans h.1).trans s.up, fun m => by
    rw [coeff_pderiv]
    by_cases z : P.coeff (m + .single l 1) = 0
    · rw [z, zero_mul]; exact polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _))
    have := card_supp_le_of_tot_deg_lem_4 h.1 (mem_support_iff.2 z) l
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
    refine polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (h.2 _) ?_ (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _))) (s.matrix_linear_le_lem_32 j 4)
    exact_mod_cast polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := (m l + 1 : ℕ)) ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 this)) (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _))⟩
variable [Fintype σ] [Fintype τ]
theorem coeff_tot_deg_eq_zero_of_mvpoly_poly_lem {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 n P) : MatrixLinearNs2040 ℂ n fun w : σ → ℂ => eval w P := fun _ =>
  ⟨rename (·, ()) P, ⟨(totalDegree_rename_le _ P).trans h.1, fun m => by
    by_cases z : (rename (·, ()) P).coeff m = 0
    · exact z ▸ polynomial_rings_le_lem_102 (abs_le_lem_52 (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ P m z
      exact coeff_rename_mapDomain (fun i : σ => (i, ())) (fun _ _ => congrArg Prod.fst) P u ▸ h.2 u⟩, fun w => by rw [ev, eval_rename]; rfl⟩
variable (o : PolynomialRingsNs712 s.F)
include o
theorem polynomial_rings_le_lem_80 (h : k ≤ 9 := by omega) : A k (s.convex_measure_le_lem_54 j) ≤ s.convex_measure_le_lem_54 (j + 1) :=
  ((monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h _).trans (o.le _)).trans (s.computable_eq_lem_30 j).ge
theorem matrixMatrixDef_114 : ArtinGaloisNs1484 artinGaloisDef_1422 s := PolynomialRingsNs1080.core_arithmetic_eq_lem_8224.coreArithmeticDef_1832 o s.matrix_linear_mem_of_mvpoly_poly_lem_134
theorem coeff_nat_deg_sum_iff_lem (S : α × β → Prop) (n : ℕ) [h : CoreArithmeticNs2824 artinGaloisDef_1422 s (fun _ => S) i] {a c} (m : S (a, c)) (f : {c' | S (a, c')}.Countable)
    (l : i < n := by first | decide | omega) : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 n) a c :=
  have u : diff_deriv_eq_lem ℂ α + diff_deriv_eq_lem ℂ β ≤ s.convex_measure_le_lem_54 i := Fintype.card_sum.ge.trans h.c
  fun x => (((PolynomialRingsNs1080.polynomial_rings_eq_lem_1386 α β _ (s.abs_lt_lem_418 i) (le_of_add_le_left u) (le_of_add_le_right u) _ h.h () a c m).2 f).1 x).imp fun _ q =>
    ⟨polynomial_rings_eq_lem_1320 q.1 ((polynomial_rings_le_lem_80 o).trans (s.up l)), q.2⟩
theorem abs_exists_lem_532 [CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ α) i] [CoreArithmeticNs1070 s (diff_deriv_eq_lem ℂ β) k] {a : α} {c : β} (h : IsArtinGaloisEqPred1018 ℂ (s.convex_measure_le_lem_54 j) a) (r : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 j) a c)
    (l : i ≤ j ∧ k ≤ j := by first | decide | omega) : IsArtinGaloisEqPred1018 ℂ (s.convex_measure_le_lem_54 (j + 1)) c :=
  fun x => polynomial_rings_le_lem_1476 (MatrixLinearNs2644.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 α β _ (s.abs_lt_lem_418 j) (absDef s _ _ l.1) (absDef s _ _ l.2) a c h r x) (polynomial_rings_le_lem_80 o)
theorem core_arithmetic_eq_lem_236 (id : CardStruct106) (l : Fintype.card σ ≤ s.convex_measure_le_lem_54 1) (l' : Fintype.card τ ≤ s.convex_measure_le_lem_54 1) {Z : (σ → ℂ) → Prop} (d : IsArtinGaloisEqPred1512 (s.convex_measure_le_lem_54 1) Z) {a} {c : τ → ℂ} (m : Z a)
    (g : ∀ w, Z w → ∀ P : MvPolynomial σ AlgebraicNumbers, aeval a P = 0 → aeval w P = 0) (r : ArtinGaloisNs2632 ℂ (s.convex_measure_le_lem_54 1) a c) (P : MvPolynomial (σ ⊕ τ) AlgebraicNumbers)
    (z : aeval (Sum.elim a c) P = 0) : map (algebraMap AlgebraicNumbers ℂ) P ∈ Ideal.span {Q | PolynomialRingsNs8 (s.convex_measure_le_lem_54 12) Q ∧ eval (Sum.elim a c) Q = 0} := by
  choose p p1 p2 core_arithmetic_ne_zero_lem_70 using fun x => r (x, ())
  have : CoreArithmeticNs1070 s _ 1 := ⟨l⟩
  have : CoreArithmeticNs1070 s _ 1 := ⟨l'⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := s) d).comp
  have := fun x => (CoreArithmeticNs226.convexMeasureDef_16 (s := s) (matrix_linear_eventually_of_cont_lem (p1 x))).comp
  have h := (id Unit (σ ⊕ τ) _
    (fun w => Z (w.2 ∘ .inl) ∧ ∀ x, ev (w.2 ∘ .inl, w.2 (.inr x)) (p x) = 0) () (s.abs_lt_lem_418 11) (absDef s _ _) (absDef s _ _) (polynomial_rings_mem_lem_620 s 11)).2
  have := RingHom.ker_isPrime (eval (Sum.elim a c))
  obtain ⟨J, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := Ideal.exists_minimalPrimes_le (J := RingHom.ker (eval (Sum.elim a c))) (I := vanishingIdeal ℂ
    {w : σ ⊕ τ → ℂ | Z (w ∘ .inl) ∧ ∀ x, ev (w ∘ .inl, w (.inr x)) (p x) = 0}) fun f u => u _ ⟨m, p2⟩
  have := mvpolyPolyDef_950.1.1
  refine Ideal.span_mono (fun f u => And.intro (polynomial_rings_eq_lem_1320 u.2 (polynomial_rings_le_lem_80 (j := 11) o)) (core_arithmetic_eq_lem_9840 u.1)) (((h J (.inr mvpolyPolyDef_950)).2 nofun).le (convexMeasureDef_4 (J.comap (map (algebraMap AlgebraicNumbers ℂ)))
    (fun f u => (eval_map _ _ _).symm.trans (core_arithmetic_eq_lem_9840 u)) (fun f u => mvpolyPolyDef_950.1.2 fun w v => ?_) (fun x => ?_) P z))
  · rw [aeval_map_algebraMap, aeval_rename]
    exact g _ v.1 f u
  · obtain ⟨Q, e⟩ := lift (p1 x)
    refine ⟨Q, mvpolyPolyDef_950.1.2 fun w v => ?_, (core_arithmetic_ne_zero_lem_70 x).imp fun t u y => u (e ▸ (eval_map _ _ _).trans y)⟩
    rw [aeval_map_algebraMap, aeval_rename]
    exact (congrArg (aeval · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans ((eval_map _ _ _).symm.trans (e ▸ v.2 x :))
theorem mvpoly_poly_ideal_eq_zero_lem_10 (l : Fintype.card σ ≤ s.convex_measure_le_lem_54 2) {y : σ → ℂ} {φ : MvPowerSeries σ ℂ} (hy : IsArtinGaloisEqPred1018 ℂ (s.convex_measure_le_lem_54 2) y)
    (h0 : IsArtinGaloisEqPred1018 ℂ (s.convex_measure_le_lem_54 2) (MvPowerSeries.constantCoeff φ)) {P : MvPolynomial ((σ × Unit) ⊕ Unit) ℂ} (p1 : PolynomialRingsNs8 (s.convex_measure_le_lem_54 20) P)
    {w : (σ → ℂ) × ℂ} (n : ev w P ≠ 0) (z : aeval (Sum.elim (fun i => .C (y i.1) + .X i.1) fun _ => φ) P = 0) :
    IsArtinGaloisEqPred1018 ℂ (s.convex_measure_le_lem_54 99) fun i => MvPowerSeries.coeff (.single i 1) φ := by
  classical
  have : CoreArithmeticNs1070 s _ 2 := ⟨l⟩
  have := matrixMatrixDef_114 o
  have : LinearRecurrenceNs138 ℂ s y 2 := ⟨hy⟩
  have : LinearRecurrenceNs138 ℂ s _ 2 := ⟨h0⟩
  have := (CoreArithmeticNs226.convexMeasureDef_16 (s := s) (matrix_linear_eventually_of_cont_lem (α := (σ → ℂ) × ℂ) p1)).comp
  have q : MatrixLinearNs2040 ℂ (s.convex_measure_le_lem_54 25) fun w : (σ → ℂ) × ℂ => ev (y + w.1, MvPowerSeries.constantCoeff φ + w.2) P := mvpoly_poly_coeff_ne_zero_lem s 25
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := q ()
  obtain ⟨a, a0, a1⟩ := det_eq_of_coeff_lem (Q := Q) (fun w => ((congrArg (eval · Q) (funext (by rintro (_ | _) <;> rfl))).trans
    (core_arithmetic_exists_lem_182 (fun i => w (.inl (i, ())), w (.inr ()))).symm).trans (congrArg (eval · P) (funext (by rintro (_ | _) <;> rfl))))
    (fun u => n (u ▸ map_zero _)) z
  have : PolynomialRingsNs8 (s.convex_measure_le_lem_54 25) (homogeneousComponent a Q) :=
    ⟨(Finset.sup_mono (support_homogeneousComponent a Q ▸ Finset.filter_subset _ _)).trans witt_subspace_eq_lem_336.1, fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [witt_subspace_eq_lem_336.2 d, polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 (s.abs_lt_lem_418 _))]⟩
  generalize homogeneousComponent a Q = H at a0 a1 this
  have := (CoreArithmeticNs226.convexMeasureDef_16 (s := s) (matrix_linear_eventually_of_cont_lem this)).comp
  exact abs_exists_lem_532 (j := 98) o (a := ()) nofun (coeff_nat_deg_sum_iff_lem o (fun w : Unit × (σ → ℂ) => ∀ v : σ → ℂ, ev (v, w.2 ⬝ᵥ v) H = 0) 98 a1
    (abs_eq_zero_of_mvpoly_poly_lem_16 a0).countable)

end PureShimuraBounds.M.MatrixLinearNs840
