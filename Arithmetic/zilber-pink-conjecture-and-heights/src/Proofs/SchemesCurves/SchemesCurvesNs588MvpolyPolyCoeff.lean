import Proofs.SchemesCurves.SchemesCurvesNs588PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.SchemesCurvesNs588
open Matrix Polynomial IsLocalRing
variable {R B A A' : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing A'] {p r : ℕ} {V : ValuationSubring ℂ}

def mvpoly_poly_coeff_ne_zero_lem : (Fin r → A) →ₗ[A] A[X] := Fintype.linearCombination A fun l => X ^ l.1
theorem core_arithmetic_ne_zero_lem_494 (a : Fin r → A) : mvpoly_poly_coeff_ne_zero_lem a = ∑ l, C (a l) * X ^ l.1 := by simp [mvpoly_poly_coeff_ne_zero_lem, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem coeff_eq_lem_664 (a : Fin r → A) (l : Fin r) : (mvpoly_poly_coeff_ne_zero_lem a).coeff l = a l := by simp [core_arithmetic_ne_zero_lem_494, coeff_X_pow, Fin.val_inj]
theorem poly_eq_lem_64 (f : A →+* A') (a : Fin r → A) : (mvpoly_poly_coeff_ne_zero_lem a).map f = mvpoly_poly_coeff_ne_zero_lem (f ∘ a) := by simp [core_arithmetic_ne_zero_lem_494, Polynomial.map_sum]
abbrev log_sum_prod_exists_lem (f : A →+* A') : A[X][X] →+* A'[X][X] := mapRingHom (mapRingHom f)
theorem witt_subspace_eq_lem_746 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) : (log_sum_prod_exists_lem f D).eval (mvpoly_poly_coeff_ne_zero_lem (f ∘ a)) = (D.eval (mvpoly_poly_coeff_ne_zero_lem a)).map f :=
  poly_eq_lem_64 f a ▸ (eval_map _ _).trans (eval₂_at_apply (mapRingHom f) _)
theorem deriv_eq_lem_82 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) :
    (log_sum_prod_exists_lem f D).derivative.eval (mvpoly_poly_coeff_ne_zero_lem (f ∘ a)) = (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem a)).map f := (congrArg _ (derivative_map _ _)).trans (witt_subspace_eq_lem_746 f _ a)
def MatrixLinearNs2280 (r : ℕ) (Q : A[X]) (μ : ℕ) : Matrix (Fin r) (Fin r) A := of fun j l => (Q * X ^ l.1).coeff (μ + j)
theorem matrix_det_coeff_ne_zero_lem_6 (f : A →+* A') (Q : A[X]) (μ : ℕ) : f (MatrixLinearNs2280 r Q μ).det = (MatrixLinearNs2280 r (Q.map f) μ).det :=
  (f.map_det _).trans (congrArg det (Matrix.ext fun j l => by simp [MatrixLinearNs2280, ← coeff_map]))
theorem det_nat_deg_ne_zero_lem [IsDomain A] {Q : A[X]} (q : Q ≠ 0) : (MatrixLinearNs2280 r Q Q.natDegree).det ≠ 0 := by
  rw [det_of_upperTriangular (M := MatrixLinearNs2280 r Q Q.natDegree) fun j l (c : l < j) => coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ q]; omega)]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by simpa [MatrixLinearNs2280] using q
theorem norm_le_lem_740 (D : A[X][X]) {I J : Ideal A} (l : J ≤ I) {u₀ u z : Fin r → A} (a : ∀ i, (u - u₀) i ∈ I) (b : ∀ i, z i ∈ J) (μ : ℕ)
    (j : Fin r) : (D.eval (mvpoly_poly_coeff_ne_zero_lem (u + z))).coeff (μ + j) - (D.eval (mvpoly_poly_coeff_ne_zero_lem u)).coeff (μ + j) -
      (MatrixLinearNs2280 r (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem u₀)) μ *ᵥ z) j ∈ J * I := by
  have m : ∀ (I : Ideal A) (a : Fin r → A), (∀ i, a i ∈ I) → mvpoly_poly_coeff_ne_zero_lem a ∈ I.map C := fun I a t =>
    core_arithmetic_ne_zero_lem_494 a ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (t i))
  obtain ⟨k, e⟩ := D.binomExpansion (mvpoly_poly_coeff_ne_zero_lem u) (mvpoly_poly_coeff_ne_zero_lem z)
  obtain ⟨k', e'⟩ := D.derivative.evalSubFactor (mvpoly_poly_coeff_ne_zero_lem u) (mvpoly_poly_coeff_ne_zero_lem u₀)
  rw [show (MatrixLinearNs2280 r (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem u₀)) μ *ᵥ z) j = (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem u₀) * mvpoly_poly_coeff_ne_zero_lem z).coeff (μ + j) by
    simp [MatrixLinearNs2280, mulVec, dotProduct, core_arithmetic_ne_zero_lem_494 z, Finset.mul_sum, mul_left_comm _ (C _), mul_comm (z _)], ← coeff_sub, ← coeff_sub,
    map_add mvpoly_poly_coeff_ne_zero_lem, show D.eval (mvpoly_poly_coeff_ne_zero_lem u + mvpoly_poly_coeff_ne_zero_lem z) - D.eval (mvpoly_poly_coeff_ne_zero_lem u) - D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem u₀) * mvpoly_poly_coeff_ne_zero_lem z =
      mvpoly_poly_coeff_ne_zero_lem z * (k' * mvpoly_poly_coeff_ne_zero_lem (u - u₀) + k * mvpoly_poly_coeff_ne_zero_lem z) by rw [map_sub]; linear_combination e + mvpoly_poly_coeff_ne_zero_lem z * e']
  exact Ideal.mem_map_C_iff.1 (Ideal.map_mul C J I ▸ Ideal.mul_mem_mul (m _ _ b) (add_mem (Ideal.mul_mem_left _ _ (m _ _ a))
    (Ideal.mul_mem_left _ _ (m _ _ fun i => l (b i))))) _
variable (i : Fin r)
def PolynomialRingsNs280 (φ : R →+* A) (u : A[X]) : MvPolynomial (Option (Fin r)) R →+* A[X][X] := MvPolynomial.eval₂Hom (C.comp (C.comp φ))
  fun q => q.elim X fun l => C ((if l = i then u else 0) - X ^ l.1)
theorem mvpoly_poly_eq_lem_146 (f : A →+* A') (φ : R →+* A) (u : A[X]) (Δ) : log_sum_prod_exists_lem f (PolynomialRingsNs280 i φ u Δ) = PolynomialRingsNs280 i (f.comp φ) (u.map f) Δ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (log_sum_prod_exists_lem f).comp (PolynomialRingsNs280 i φ u)) (by simp [PolynomialRingsNs280]) fun q => by
    cases q <;> simp [PolynomialRingsNs280, apply_ite (Polynomial.map f), -map_sub]) Δ
theorem prod_eq_of_mvpoly_poly_lem_20 {K : Type} [Fintype K] {x : R →+* A} {Δ c} {a : K → Option (Fin r) → A} (u : A[X])
    (h : MvPolynomial.map x Δ = ∏ k, .C c * ∑ q, .C (a k q) * .X q) :
    PolynomialRingsNs280 i x u Δ = ∏ k, C (C c) * (C (C (a k none)) * X + C (C (a k i) * u - mvpoly_poly_coeff_ne_zero_lem fun l => a k (some l))) := by
  rw [show PolynomialRingsNs280 i x u Δ = PolynomialRingsNs280 i (.id A) u (Δ.map x) from
    (MvPolynomial.eval₂_map x _ (C.comp (C.comp (.id A))) Δ).symm, h]
  simp [PolynomialRingsNs280, core_arithmetic_ne_zero_lem_494, mul_sub, apply_ite C]
variable (ι : R →+* B) (g : Fin r → B) (F₀ : Fin r → R)
def IsSubmoduleCardProdLePred (x' : B →+* V) : Prop := x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
variable {i ι g F₀}
theorem IsConvexMeasureExistsPred2 {K : Type} [Fintype K] {z : K → B →+* V} {x : R →+* V} {c : V} (c0 : c ≠ 0) (matrix_linear_mem_lem_1776 : Function.Injective z)
    (matrix_linear_ne_zero_lem_38 : ∀ x' : B →+* V, x'.comp ι = x ↔ ∃ k, z k = x') {Δ : B → MvPolynomial (Option (Fin r)) R} (matrix_linear_mem_lem_616 : ∀ β,
      MvPolynomial.map x (Δ β) = ∏ k, .C c * ∑ q : Option (Fin r), .C (z k (q.elim (g i * β) g)) * .X q)
    (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) (u : ∃! x' : B →+* V, x'.comp ι = x ∧ IsSubmoduleCardProdLePred i ι g F₀ x') :
    ∃ (x' : B →+* V) (F : Fin r → V) (P : V[X][X]) (γ : V), x'.comp ι = x ∧ IsSubmoduleCardProdLePred i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * F j) ∧
      residue V ∘ F = residue V ∘ x ∘ F₀ ∧ γ ≠ 0 ∧ (P.eval (mvpoly_poly_coeff_ne_zero_lem F)).map (residue V) ≠ 0 ∧
      PolynomialRingsNs280 i x 0 (Δ 1) = C (C γ) * ((X - C (mvpoly_poly_coeff_ne_zero_lem F)) * P) ∧ ∀ β, (PolynomialRingsNs280 i x (mvpoly_poly_coeff_ne_zero_lem F) (Δ β)).coeff 1 = C (γ * x' β) * P.eval (mvpoly_poly_coeff_ne_zero_lem F) := by
  classical
  obtain ⟨x', ⟨a1, a2⟩, a3⟩ := u
  obtain ⟨k₀, rfl⟩ := (matrix_linear_ne_zero_lem_38 _).1 a1
  choose F f1 f2 using a2.2
  have linear_recurrence_eq_lem_228 : ∀ j, residue V (F j) = residue V (x (F₀ j)) := fun j => a1 ▸ Ideal.Quotient.eq.2 (f2 j)
  have : ∀ k, ∃ (γ : V) (a : Fin r → V), γ ≠ 0 ∧ (∀ l, z k (g l) = γ * a l) ∧
      (k ≠ k₀ → (C (a i) * mvpoly_poly_coeff_ne_zero_lem F - mvpoly_poly_coeff_ne_zero_lem a).map (residue V) ≠ 0) := fun k => by
    have : Nonempty (Fin r) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun l => V.valuation (z k (g l))
    choose a ha using fun l => (V.valuation_le_iff _ _).1 (hj l)
    replace ha : ∀ l, z k (g l) = z k (g j) * a l := fun l => Subtype.ext ((ha l).symm.trans (mul_comm _ _))
    have ideal_zmod_eventually_lem : z k (g j) ≠ 0 := fun e => (n (z k)).elim fun l t => t (by rw [ha, e, zero_mul])
    refine ⟨_, a, ideal_zmod_eventually_lem, ha, fun t e => t (matrix_linear_mem_lem_1776 (a3 _ ⟨(matrix_linear_ne_zero_lem_38 _).2 ⟨k, rfl⟩, ?_⟩))⟩
    replace e : ∀ l, residue V (a i) * residue V (F l) = residue V (a l) := fun l => by
      simpa [coeff_eq_lem_664, sub_eq_zero] using congrArg (coeff · l) e
    obtain ⟨w, hw⟩ := (residue_ne_zero_iff_isUnit (a i)).1 (left_ne_zero_of_mul_eq_one ((e j).trans (by
      rw [← mul_left_cancel₀ ideal_zmod_eventually_lem ((mul_one _).trans (ha j)), map_one])))
    refine ⟨ha i ▸ mul_ne_zero ideal_zmod_eventually_lem (hw ▸ w.ne_zero), fun l => ⟨w⁻¹.1 * a l, by
      rw [ha i, ← hw, mul_assoc, w.mul_inv_cancel_left, ← ha], (residue_eq_zero_iff _).1 ?_⟩⟩
    rw [map_sub, map_mul, ← e, ← hw, ← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul, linear_recurrence_eq_lem_228, ← (matrix_linear_ne_zero_lem_38 _).2 ⟨k, rfl⟩]
    exact sub_self _
  choose γ a mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using this
  have p1 : ∀ k, (mvpoly_poly_coeff_ne_zero_lem fun l => z k (g l)) = C (γ k) * mvpoly_poly_coeff_ne_zero_lem (a k) := fun k => by
    rw [← smul_eq_C_mul, ← map_smul]; exact congrArg mvpoly_poly_coeff_ne_zero_lem (funext (polynomial_rings_eq_lem_4406 k))
  have p2 : (mvpoly_poly_coeff_ne_zero_lem fun l => z k₀ (g l)) = C (z k₀ (g i)) * mvpoly_poly_coeff_ne_zero_lem F := by rw [← smul_eq_C_mul, ← map_smul]; exact congrArg mvpoly_poly_coeff_ne_zero_lem (funext f1)
  refine ⟨_, F, ∏ k ∈ Finset.univ.erase k₀, (C (C (a k i)) * X - C (mvpoly_poly_coeff_ne_zero_lem (a k))), c * z k₀ (g i) * ∏ k ∈ Finset.univ.erase k₀, c * γ k,
    a1, a2, f1, funext linear_recurrence_eq_lem_228, mul_ne_zero (mul_ne_zero c0 a2.1) (Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero c0 (mvpoly_poly_eq_lem_1986 k)), ?_, ?_,
    fun β => ?_⟩
  · rw [eval_prod, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k t => by simpa only [eval_sub, eval_mul, eval_C, eval_X] using polynomial_rings_eq_lem_3516 k (Finset.ne_of_mem_erase t)
  · rw [prod_eq_of_mvpoly_poly_lem_20 i 0 (matrix_linear_mem_lem_616 1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), map_mul, map_mul, map_prod, map_prod,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Option.elim, mul_one, mul_zero, zero_sub]
    exact congrArg₂ _ (by rw [p2]; simp only [map_mul, map_neg]; ring) (Finset.prod_congr rfl fun k _ => by
      rw [p1, polynomial_rings_eq_lem_4406]; simp only [map_mul, map_neg]; ring)
  · rw [prod_eq_of_mvpoly_poly_lem_20 i _ (matrix_linear_mem_lem_616 β), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    simp only [Option.elim]
    rw [p2, sub_self, map_zero, add_zero, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_prod, eval_prod, mul_right_comm _ _ (z k₀ β), map_mul C, map_prod, mul_assoc (C _), ← Finset.prod_mul_distrib,
      ← mul_assoc, ← map_mul, map_mul (z k₀), ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, p1, polynomial_rings_eq_lem_4406 k i, map_mul]; ring)
theorem cont_eq_zero_lem [IsLocalRing A] (D : A[X][X]) {u F F' : Fin r → A} {μ : ℕ} (d : IsUnit (MatrixLinearNs2280 r (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem u)) μ).det)
    (a : residue A ∘ F = residue A ∘ u) (a' : residue A ∘ F' = residue A ∘ u) (b : D.eval (mvpoly_poly_coeff_ne_zero_lem F) = 0)
    (b' : ∀ j : Fin r, (D.eval (mvpoly_poly_coeff_ne_zero_lem F')).coeff (μ + j) = 0) : F' = F := by
  have l : Ideal.span (Set.range (F' - F)) ≤ maximalIdeal A :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.1 (congrFun (a'.trans a.symm) j))
  have e := norm_le_lem_740 D l (fun j => Ideal.Quotient.eq.1 (congrFun a j)) (fun j => Ideal.subset_span ⟨j, rfl⟩) μ
  simp only [add_sub_cancel, b, b', coeff_zero, sub_self, zero_sub, neg_mem_iff, mul_comm _ (maximalIdeal A)] at e
  refine sub_eq_zero.1 (funext fun j => (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Submodule.fg_span
    (Set.finite_range (F' - F))) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (maximalIdeal_le_jacobson _)).le
      (Ideal.subset_span ⟨j, rfl⟩))
  rw [show (F' - F) j = ((MatrixLinearNs2280 r (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem u)) μ)⁻¹ *ᵥ MatrixLinearNs2280 r (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem u)) μ *ᵥ (F' - F)) j by
    rw [mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec], mulVec, dotProduct]
  exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (e k)
theorem sum_exists_lem_6 {Y : (A →+* V) → Prop} (polynomial_rings_eq_lem_934 : ¬ IsUnit (p : V)) (p0 : (p : V) ≠ 0) (d : ∀ f, ¬ (p : A) ∣ f → ∃ y, Y y ∧ IsUnit (y f))
    (a : ℕ) (f : A) (h : ∀ y, Y y → (p : V) ^ a ∣ y f) : (p : A) ^ a ∣ f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    obtain ⟨f, rfl⟩ : (p : A) ∣ f := by_contra fun c => (d f c).elim fun y t =>
      polynomial_rings_eq_lem_934 (isUnit_of_dvd_unit ((dvd_pow_self _ a.succ_ne_zero).trans (h y t.1)) t.2)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih f fun y t => (mul_dvd_mul_iff_left p0).1 (by simpa only [pow_succ', map_mul, map_natCast] using h y t))
theorem deriv_norm_le_lem_2 {𝒳 : Set (R →+* V)} (hp : p.Prime) (polynomial_rings_eq_lem_3886 : IsRegular (p : R)) [IsHausdorff (Ideal.span {(p : R)}) R] (P : Prime (p : R))
    (polynomial_rings_eq_lem_934 : ¬ IsUnit (p : V)) (artin_galois_mem_lem_526 : ι.Finite) (measurableDef_2 : (Localization.awayMap ι p).Etale) (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0)
    (d : ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) (u : ∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ IsSubmoduleCardProdLePred i ι g F₀ x') :
    ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S), IsRegular (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S →
    IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → IsSubmoduleCardProdLePred i ι g F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F) := by
  have := schemes_curves_prop_of_scheme_lem_40 P polynomial_rings_eq_lem_3886
  have p0 : (p : V) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have nd : ∀ {a b : R}, ¬ (p : R) ∣ a → ¬ (p : R) ∣ b → ¬ (p : R) ∣ a * b := fun a b c => (P.dvd_or_dvd c).elim a b
  obtain ⟨h₀, h0, h_step_hyp_61374, hΔ⟩ := norm_eq_lem_128 (κ := Option (Fin r)) (V := V) ι hp.ne_zero artin_galois_mem_lem_526 measurableDef_2
  obtain ⟨k, h₁, rfl, h1⟩ := (schemes_curves_exists_of_ideal_lem_36 (π := (p : R))).2 h₀ h0
  obtain ⟨Δ, h_eq_hyp_5196⟩ : ∃ Δ : B → _, ∀ β, Δ β = h_step_hyp_61374 fun q => q.elim (g i * β) g := ⟨_, fun _ => rfl⟩
  have PT := fun (x : R →+* V) m (t : IsUnit (x h₁)) => have c : x (p ^ k * h₁) ≠ 0 := by simp [p0, t.ne_zero]
    (hΔ x c).elim fun _ a => a.elim fun _ a => a.elim fun z a => IsConvexMeasureExistsPred2 c a.1 a.2.1 (Δ := Δ) (fun β => h_eq_hyp_5196 β ▸ a.2.2 _) n (u x m)
  have coreArithmeticDef_1244 : ∀ x : R →+* V, log_sum_prod_exists_lem x (PolynomialRingsNs280 i (.id R) 0 (Δ 1)) = PolynomialRingsNs280 i x 0 (Δ 1) := fun x => by rw [mvpoly_poly_eq_lem_146, Polynomial.map_zero]; rfl
  obtain ⟨a, D, e, d0⟩ : ∃ a D, PolynomialRingsNs280 i (.id R) 0 (Δ 1) = C (C (p : R)) ^ a * D ∧ ¬ C (C (p : R)) ∣ D :=
    ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 fun c => by
      obtain ⟨x, m, t⟩ := d h₁ h1
      obtain ⟨-, F, W, γ, -, -, -, -, matrixLinearDef_936, polynomial_rings_lt_lem_158, e, -⟩ := PT x m t
      simp only [← map_pow, C_dvd_iff_dvd_coeff] at c
      rw [← coreArithmeticDef_1244, show PolynomialRingsNs280 i (.id R) 0 (Δ 1) = 0 from ext fun a => ext fun b => schemes_curves_exists_of_ideal_lem_36.1 _ fun k => c k a b, map_zero] at e
      exact mul_ne_zero (by simpa) (mul_ne_zero (X_sub_C_ne_zero _) fun o => polynomial_rings_lt_lem_158 (by simp [o])) e.symm).exists_eq_pow_mul_and_not_dvd⟩
  simp only [C_dvd_iff_dvd_coeff, not_forall] at d0
  obtain ⟨a1, a2, d0⟩ := d0
  have PT : ∀ x ∈ 𝒳, IsUnit (x h₁) → ∃ (x' : B →+* V) (F : Fin r → V), x'.comp ι = x ∧ IsSubmoduleCardProdLePred i ι g F₀ x' ∧
      (∀ j, x' (g j) = x' (g i) * F j) ∧ residue V ∘ F = residue V ∘ x ∘ F₀ ∧ (log_sum_prod_exists_lem x D).eval (mvpoly_poly_coeff_ne_zero_lem F) = 0 ∧
      (IsUnit (x ((D.coeff a1).coeff a2)) → ((log_sum_prod_exists_lem x D).derivative.eval (mvpoly_poly_coeff_ne_zero_lem F)).map (residue V) ≠ 0) ∧
      ∀ β, (PolynomialRingsNs280 i x (mvpoly_poly_coeff_ne_zero_lem F) (Δ β)).coeff 1 = C (p ^ a * x' β) * (log_sum_prod_exists_lem x D).derivative.eval (mvpoly_poly_coeff_ne_zero_lem F) := fun x m t => by
    obtain ⟨x', F, W, γ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, matrixLinearDef_936, polynomial_rings_lt_lem_158, o, core_arithmetic_le_lem_4402⟩ := PT x m t
    rw [← coreArithmeticDef_1244, e, map_mul, show log_sum_prod_exists_lem x (C (C (p : R)) ^ a) = C (C ((p : V) ^ a)) by simp] at o
    have matrix_linear_le_lem_2040 := congrArg (fun E => E.derivative.eval (mvpoly_poly_coeff_ne_zero_lem F)) o
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, zero_mul, zero_add, sub_zero, one_mul, eval_mul,
      eval_add, eval_C, eval_sub, eval_X, sub_self, add_zero] at matrix_linear_le_lem_2040
    refine ⟨x', F, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, (mul_eq_zero_iff_left (C_ne_zero.2 (pow_ne_zero a p0))).1 (by
      simpa only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] using congrArg (eval (mvpoly_poly_coeff_ne_zero_lem F)) o),
      fun c z => polynomial_rings_lt_lem_158 ?_, fun β => by rw [core_arithmetic_le_lem_4402, map_mul, map_mul, mul_right_comm, ← matrix_linear_le_lem_2040, mul_right_comm]⟩
    obtain ⟨w, hw⟩ : γ ∣ p ^ a := c.dvd_mul_right.1 ⟨_, by
      simpa only [coeff_C_mul, coe_mapRingHom, coeff_map] using congrArg (fun E => (E.coeff a1).coeff a2) o⟩
    rw [hw, map_mul, mul_assoc] at matrix_linear_le_lem_2040
    rw [← mul_left_cancel₀ (C_ne_zero.2 matrixLinearDef_936) matrix_linear_le_lem_2040, Polynomial.map_mul, z, mul_zero]
  have := (Ideal.span_singleton_prime P.1).2 P
  have q0 : (D.derivative.eval (mvpoly_poly_coeff_ne_zero_lem F₀)).map (Ideal.Quotient.mk (.span {(p : R)})) ≠ 0 := fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 d0)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, -, o, -⟩ := PT x m t.1
    refine o t.2 (ext fun j => ?_)
    obtain ⟨w, hw⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((coeff_map _ j).symm.trans (congrArg (coeff · j) c))
    rw [← deriv_eq_lem_82, b, deriv_eq_lem_82, deriv_eq_lem_82, coeff_map, coeff_map, hw, map_mul, map_mul, map_natCast x, (residue_eq_zero_iff _).2 polynomial_rings_eq_lem_934,
      zero_mul, coeff_zero]
  have PolynomialRingsNs1206 : ∀ j, (p : R) ∣ (D.eval (mvpoly_poly_coeff_ne_zero_lem F₀)).coeff j := fun j => by_contra fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 c)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, o, -⟩ := PT x m t.1
    refine (residue_ne_zero_iff_isUnit _).2 t.2 ?_
    rw [← coeff_map, ← coeff_map, ← witt_subspace_eq_lem_746, ← witt_subspace_eq_lem_746, ← b, witt_subspace_eq_lem_746, o]; simp
  have witt_subspace_eq_lem_336 := det_nat_deg_ne_zero_lem (r := r) q0
  rw [← leadingCoeff_ne_zero, leadingCoeff, coeff_map] at q0
  rw [← matrix_det_coeff_ne_zero_lem_6] at witt_subspace_eq_lem_336
  generalize natDegree (R := R ⧸ Ideal.span {(p : R)}) _ = μ at q0 witt_subspace_eq_lem_336
  refine ⟨_, nd h1 (nd (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 witt_subspace_eq_lem_336) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q0)),
    fun S _ η ⟨matrixLinearDef_666, _⟩ t core_arithmetic_eq_lem_10620 => ?_⟩
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, matrix_det_coeff_ne_zero_lem_6, ← coeff_map, ← deriv_eq_lem_82] at t
  obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩, -⟩ := schemes_curves_exists_of_matrix_det_lem_2 (I := .span {(p : S)}) (fun w j => ((log_sum_prod_exists_lem η D).eval (mvpoly_poly_coeff_ne_zero_lem (η ∘ F₀ + w))).coeff (μ + j.1)) t.2.1
    (fun j => by rw [add_zero, witt_subspace_eq_lem_746, coeff_map]; exact ideal_inj_exists_lem η (Ideal.mem_span_singleton.2 (PolynomialRingsNs1206 _))) fun k v z b c j => by
      simpa only [add_assoc, ← pow_succ] using! norm_le_lem_740 (log_sum_prod_exists_lem η D) (Ideal.pow_le_self k.succ_ne_zero) (u := η ∘ F₀ + v)
        (fun j => by simpa using b j) c μ j
  replace abelianHeightsDef_260 : ∀ j, (η ∘ F₀ + w) j - η (F₀ j) ∈ Ideal.span {(p : S)} := by simpa using abelianHeightsDef_260
  generalize η ∘ F₀ + w = F at abelianHeightsDef_260 complexAnalyticDef_38
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : IsUnit (((log_sum_prod_exists_lem η D).derivative.eval (mvpoly_poly_coeff_ne_zero_lem F)).coeff μ) := by
    simpa using combinatorics_graph_eq_lem_2092 t.2.2 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (.span {(p : S)})
      (((log_sum_prod_exists_lem η D).derivative.eval (mvpoly_poly_coeff_ne_zero_lem F)).coeff μ) = Ideal.Quotient.mk _ (((log_sum_prod_exists_lem η D).derivative.eval (mvpoly_poly_coeff_ne_zero_lem (η ∘ F₀))).coeff μ) by
        rw [← coeff_map, ← coeff_map, ← deriv_eq_lem_82, ← deriv_eq_lem_82]; congr 3
        exact congrArg mvpoly_poly_coeff_ne_zero_lem (_root_.funext fun j => Ideal.Quotient.eq.2 (abelianHeightsDef_260 j))))
  have : ∀ y : S →+* V, y.comp η ∈ 𝒳 → ∃ x' : B →+* V, x'.comp ι = y.comp η ∧ IsSubmoduleCardProdLePred i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * y (F j)) ∧
      ∀ β, y (((PolynomialRingsNs280 i η (mvpoly_poly_coeff_ne_zero_lem F) (Δ β)).coeff 1).coeff μ) = p ^ a * (x' β * y v) := fun y m => by
    obtain ⟨x', F', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, -, val_fld_2500⟩ := PT _ m (t.1.map y)
    have c : log_sum_prod_exists_lem (y.comp η) D = log_sum_prod_exists_lem y (log_sum_prod_exists_lem η D) := by simp [Polynomial.map_map, mapRingHom_comp]
    rw [c] at core_arithmetic_le_lem_4402 val_fld_2500
    obtain rfl : y ∘ F = F' := cont_eq_zero_lem _ (u := y ∘ η ∘ F₀) (μ := μ) (by rw [deriv_eq_lem_82, ← matrix_det_coeff_ne_zero_lem_6]; exact t.2.1.map y) polynomial_rings_exists_lem_690
      (funext fun j => Ideal.Quotient.eq.2 ((Ideal.span_singleton_le_iff_mem _).2 polynomial_rings_eq_lem_934 (map_sub y _ _ ▸ ideal_inj_exists_lem y (abelianHeightsDef_260 j)))) core_arithmetic_le_lem_4402
      fun j => by rw [witt_subspace_eq_lem_746, coeff_map, congrFun complexAnalyticDef_38 j]; exact map_zero y
    refine ⟨x', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, fun β => ?_⟩
    have := val_fld_2500 β
    rw [deriv_eq_lem_82, ← poly_eq_lem_64, ← mvpoly_poly_eq_lem_146, coe_mapRingHom (mapRingHom y), coeff_map, coe_mapRingHom y] at this
    rw [← coeff_map, this, coeff_C_mul, coeff_map, core_arithmetic_eq_lem_15176, mul_assoc]
  choose x' c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 using this
  choose c hc using fun β => sum_exists_lem_6 polynomial_rings_eq_lem_934 p0 core_arithmetic_eq_lem_10620 a _ fun y m => ⟨_, combinatoricsGraphDef_634 y m β⟩
  have artinGaloisDef_1116 : ∀ y m β, y (v⁻¹.1 * c β) = x' y m β := fun y m β => by
    have := combinatoricsGraphDef_634 y m β
    rw [hc, map_mul, map_pow, map_natCast] at this
    rw [map_mul, mul_left_cancel₀ (pow_ne_zero a p0) this, mul_left_comm, ← map_mul, v.inv_mul, map_one, mul_one]
  have ex : ∀ {f f' : S}, (∀ y : S →+* V, y.comp η ∈ 𝒳 → y f = y f') → f = f' := fun o => sub_eq_zero.1 (schemes_curves_exists_of_ideal_lem_36.1 _ fun k =>
    sum_exists_lem_6 polynomial_rings_eq_lem_934 p0 core_arithmetic_eq_lem_10620 k _ fun y m => by rw [map_sub, o y m, sub_self]; exact dvd_zero _)
  obtain ⟨s, hs⟩ : ∃ s : B →+* S, ∀ β, s β = v⁻¹.1 * c β := ⟨
    { toFun β := v⁻¹.1 * c β
      map_one' := ex fun y m => by rw [artinGaloisDef_1116 y m, map_one, map_one]
      map_mul' _ _ := ex fun y m => by rw [artinGaloisDef_1116 y m, map_mul (x' y m), map_mul y, artinGaloisDef_1116 y m, artinGaloisDef_1116 y m]
      map_zero' := ex fun y m => by rw [artinGaloisDef_1116 y m, map_zero, map_zero]
      map_add' _ _ := ex fun y m => by rw [artinGaloisDef_1116 y m, map_add (x' y m), map_add y, artinGaloisDef_1116 y m, artinGaloisDef_1116 y m] }, fun _ => rfl⟩
  simp only [← hs] at artinGaloisDef_1116
  have T : ∀ β, (p : S) ^ a * v.1 * s β ∈ η.range ⊔ Subring.closure (Set.range F) := fun β => by
    rw [hs, mul_assoc, v.mul_inv_cancel_left, ← hc]
    have := mvpoly_poly_eq_lem_146 i (Subring.subtype _) (η.codRestrict (η.range ⊔ Subring.closure (Set.range F)) fun z =>
      le_sup_left (a := η.range) ⟨z, rfl⟩) (mvpoly_poly_coeff_ne_zero_lem fun j => ⟨F j, le_sup_right (a := η.range) (Subring.subset_closure ⟨j, rfl⟩)⟩) (Δ β)
    rw [poly_eq_lem_64] at this
    rw [show PolynomialRingsNs280 i η (mvpoly_poly_coeff_ne_zero_lem F) (Δ β) = _ from this.symm, coe_mapRingHom, coeff_map, coe_mapRingHom, coeff_map]
    exact Subtype.prop _
  exact ⟨s, F, RingHom.ext fun z => ex fun y m => (artinGaloisDef_1116 y m _).trans (DFunLike.congr_fun (c1 y m) z), fun j => ⟨ex fun y m => by
    rw [map_mul, artinGaloisDef_1116 y m, artinGaloisDef_1116 y m, matrix_linear_eq_lem_12938], Ideal.mem_span_singleton.1 (abelianHeightsDef_260 j)⟩, fun y m => (RingHom.ext (artinGaloisDef_1116 y m) : y.comp s = _) ▸ c2 y m,
    _, by simpa using T 1, (matrixLinearDef_666.pow a).mul v.isRegular, T⟩

end PureShimura.SchemesCurvesNs588
