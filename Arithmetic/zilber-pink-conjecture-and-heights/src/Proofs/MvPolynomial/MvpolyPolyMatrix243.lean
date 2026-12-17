import Proofs.MvPolynomial.MvpolyMatrixDet238

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6522
open Matrix Polynomial IsLocalRing
variable {R B A A' : Type} [CommRing R] [CommRing B] [CommRing A] [CommRing A'] {p r : ℕ} {V : ValuationSubring ℂ}

def aux_sym_68 : (Fin r → A) →ₗ[A] A[X] := Fintype.linearCombination A fun l => X ^ l.1
theorem aux_eq_lem_9843 (a : Fin r → A) : aux_sym_68 a = ∑ l, C (a l) * X ^ l.1 := by simp [aux_sym_68, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem coeff_eq_lem_131 (a : Fin r → A) (l : Fin r) : (aux_sym_68 a).coeff l = a l := by simp [aux_eq_lem_9843, coeff_X_pow, Fin.val_inj]
theorem eq_of_ring_hom_lem_104 (f : A →+* A') (a : Fin r → A) : (aux_sym_68 a).map f = aux_sym_68 (f ∘ a) := by simp [aux_eq_lem_9843, Polynomial.map_sum]
abbrev aux_sym_1112 (f : A →+* A') : A[X][X] →+* A'[X][X] := mapRingHom (mapRingHom f)
theorem aux_lem_7174 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) : (aux_sym_1112 f D).eval (aux_sym_68 (f ∘ a)) = (D.eval (aux_sym_68 a)).map f :=
  eq_of_ring_hom_lem_104 f a ▸ (eval_map _ _).trans (eval₂_at_apply (mapRingHom f) _)
theorem eq_of_ring_hom_lem_46 (f : A →+* A') (D : A[X][X]) (a : Fin r → A) :
    (aux_sym_1112 f D).derivative.eval (aux_sym_68 (f ∘ a)) = (D.derivative.eval (aux_sym_68 a)).map f := (congrArg _ (derivative_map _ _)).trans (aux_lem_7174 f _ a)
def aux_sym_8736 (r : ℕ) (Q : A[X]) (μ : ℕ) : Matrix (Fin r) (Fin r) A := of fun j l => (Q * X ^ l.1).coeff (μ + j)
theorem det_eq_of_poly_ring_hom_lem (f : A →+* A') (Q : A[X]) (μ : ℕ) : f (aux_sym_8736 r Q μ).det = (aux_sym_8736 r (Q.map f) μ).det :=
  (f.map_det _).trans (congrArg det (Matrix.ext fun j l => by simp [aux_sym_8736, ← coeff_map]))
theorem poly_det_ne_zero_lem [IsDomain A] {Q : A[X]} (q : Q ≠ 0) : (aux_sym_8736 r Q Q.natDegree).det ≠ 0 := by
  rw [det_of_upperTriangular (M := aux_sym_8736 r Q Q.natDegree) fun j l (c : l < j) => coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ q]; omega)]
  exact Finset.prod_ne_zero_iff.2 fun j _ => by simpa [aux_sym_8736] using q
theorem aux_sym_6827 (D : A[X][X]) {I J : Ideal A} (l : J ≤ I) {u₀ u z : Fin r → A} (a : ∀ i, (u - u₀) i ∈ I) (b : ∀ i, z i ∈ J) (μ : ℕ)
    (j : Fin r) : (D.eval (aux_sym_68 (u + z))).coeff (μ + j) - (D.eval (aux_sym_68 u)).coeff (μ + j) -
      (aux_sym_8736 r (D.derivative.eval (aux_sym_68 u₀)) μ *ᵥ z) j ∈ J * I := by
  have m : ∀ (I : Ideal A) (a : Fin r → A), (∀ i, a i ∈ I) → aux_sym_68 a ∈ I.map C := fun I a t =>
    aux_eq_lem_9843 a ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (t i))
  obtain ⟨k, e⟩ := D.binomExpansion (aux_sym_68 u) (aux_sym_68 z)
  obtain ⟨k', e'⟩ := D.derivative.evalSubFactor (aux_sym_68 u) (aux_sym_68 u₀)
  rw [show (aux_sym_8736 r (D.derivative.eval (aux_sym_68 u₀)) μ *ᵥ z) j = (D.derivative.eval (aux_sym_68 u₀) * aux_sym_68 z).coeff (μ + j) by
    simp [aux_sym_8736, mulVec, dotProduct, aux_eq_lem_9843 z, Finset.mul_sum, mul_left_comm _ (C _), mul_comm (z _)], ← coeff_sub, ← coeff_sub,
    map_add aux_sym_68, show D.eval (aux_sym_68 u + aux_sym_68 z) - D.eval (aux_sym_68 u) - D.derivative.eval (aux_sym_68 u₀) * aux_sym_68 z =
      aux_sym_68 z * (k' * aux_sym_68 (u - u₀) + k * aux_sym_68 z) by rw [map_sub]; linear_combination e + aux_sym_68 z * e']
  exact Ideal.mem_map_C_iff.1 (Ideal.map_mul C J I ▸ Ideal.mul_mem_mul (m _ _ b) (add_mem (Ideal.mul_mem_left _ _ (m _ _ a))
    (Ideal.mul_mem_left _ _ (m _ _ fun i => l (b i))))) _
variable (i : Fin r)
def AuxStruct54 (φ : R →+* A) (u : A[X]) : MvPolynomial (Option (Fin r)) R →+* A[X][X] := MvPolynomial.eval₂Hom (C.comp (C.comp φ))
  fun q => q.elim X fun l => C ((if l = i then u else 0) - X ^ l.1)
theorem eq_of_poly_ring_hom_lem_5 (f : A →+* A') (φ : R →+* A) (u : A[X]) (Δ) : aux_sym_1112 f (AuxStruct54 i φ u Δ) = AuxStruct54 i (f.comp φ) (u.map f) Δ :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (aux_sym_1112 f).comp (AuxStruct54 i φ u)) (by simp [AuxStruct54]) fun q => by
    cases q <;> simp [AuxStruct54, apply_ite (Polynomial.map f), -map_sub]) Δ
theorem prod_eq_of_mvpoly_poly_lem_2 {K : Type} [Fintype K] {x : R →+* A} {Δ c} {a : K → Option (Fin r) → A} (u : A[X])
    (h : MvPolynomial.map x Δ = ∏ k, .C c * ∑ q, .C (a k q) * .X q) :
    AuxStruct54 i x u Δ = ∏ k, C (C c) * (C (C (a k none)) * X + C (C (a k i) * u - aux_sym_68 fun l => a k (some l))) := by
  rw [show AuxStruct54 i x u Δ = AuxStruct54 i (.id A) u (Δ.map x) from
    (MvPolynomial.eval₂_map x _ (C.comp (C.comp (.id A))) Δ).symm, h]
  simp [AuxStruct54, aux_eq_lem_9843, mul_sub, apply_ite C]
variable (ι : R →+* B) (g : Fin r → B) (F₀ : Fin r → R)
def aux_sym_3717 (x' : B →+* V) : Prop := x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
variable {i ι g F₀}
theorem aux_sym_283 {K : Type} [Fintype K] {z : K → B →+* V} {x : R →+* V} {c : V} (c0 : c ≠ 0) (aux_sym_7014 : Function.Injective z)
    (aux_sym_619 : ∀ x' : B →+* V, x'.comp ι = x ↔ ∃ k, z k = x') {Δ : B → MvPolynomial (Option (Fin r)) R} (aux_sym_2634 : ∀ β,
      MvPolynomial.map x (Δ β) = ∏ k, .C c * ∑ q : Option (Fin r), .C (z k (q.elim (g i * β) g)) * .X q)
    (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) (u : ∃! x' : B →+* V, x'.comp ι = x ∧ aux_sym_3717 i ι g F₀ x') :
    ∃ (x' : B →+* V) (F : Fin r → V) (P : V[X][X]) (γ : V), x'.comp ι = x ∧ aux_sym_3717 i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * F j) ∧
      residue V ∘ F = residue V ∘ x ∘ F₀ ∧ γ ≠ 0 ∧ (P.eval (aux_sym_68 F)).map (residue V) ≠ 0 ∧
      AuxStruct54 i x 0 (Δ 1) = C (C γ) * ((X - C (aux_sym_68 F)) * P) ∧ ∀ β, (AuxStruct54 i x (aux_sym_68 F) (Δ β)).coeff 1 = C (γ * x' β) * P.eval (aux_sym_68 F) := by
  classical
  obtain ⟨x', ⟨a1, a2⟩, a3⟩ := u
  obtain ⟨k₀, rfl⟩ := (aux_sym_619 _).1 a1
  choose F f1 f2 using a2.2
  have aux_sym_2616 : ∀ j, residue V (F j) = residue V (x (F₀ j)) := fun j => a1 ▸ Ideal.Quotient.eq.2 (f2 j)
  have : ∀ k, ∃ (γ : V) (a : Fin r → V), γ ≠ 0 ∧ (∀ l, z k (g l) = γ * a l) ∧
      (k ≠ k₀ → (C (a i) * aux_sym_68 F - aux_sym_68 a).map (residue V) ≠ 0) := fun k => by
    have : Nonempty (Fin r) := ⟨i⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun l => V.valuation (z k (g l))
    choose a ha using fun l => (V.valuation_le_iff _ _).1 (hj l)
    replace ha : ∀ l, z k (g l) = z k (g j) * a l := fun l => Subtype.ext ((ha l).symm.trans (mul_comm _ _))
    have aux_sym_3336 : z k (g j) ≠ 0 := fun e => (n (z k)).elim fun l t => t (by rw [ha, e, zero_mul])
    refine ⟨_, a, aux_sym_3336, ha, fun t e => t (aux_sym_7014 (a3 _ ⟨(aux_sym_619 _).2 ⟨k, rfl⟩, ?_⟩))⟩
    replace e : ∀ l, residue V (a i) * residue V (F l) = residue V (a l) := fun l => by
      simpa [coeff_eq_lem_131, sub_eq_zero] using congrArg (coeff · l) e
    obtain ⟨w, hw⟩ := (residue_ne_zero_iff_isUnit (a i)).1 (left_ne_zero_of_mul_eq_one ((e j).trans (by
      rw [← mul_left_cancel₀ aux_sym_3336 ((mul_one _).trans (ha j)), map_one])))
    refine ⟨ha i ▸ mul_ne_zero aux_sym_3336 (hw ▸ w.ne_zero), fun l => ⟨w⁻¹.1 * a l, by
      rw [ha i, ← hw, mul_assoc, w.mul_inv_cancel_left, ← ha], (residue_eq_zero_iff _).1 ?_⟩⟩
    rw [map_sub, map_mul, ← e, ← hw, ← mul_assoc, ← map_mul, w.inv_mul, map_one, one_mul, aux_sym_2616, ← (aux_sym_619 _).2 ⟨k, rfl⟩]
    exact sub_self _
  choose γ a aux_sym_8407 aux_sym_6691 aux_sym_5404 using this
  have p1 : ∀ k, (aux_sym_68 fun l => z k (g l)) = C (γ k) * aux_sym_68 (a k) := fun k => by
    rw [← smul_eq_C_mul, ← map_smul]; exact congrArg aux_sym_68 (funext (aux_sym_6691 k))
  have p2 : (aux_sym_68 fun l => z k₀ (g l)) = C (z k₀ (g i)) * aux_sym_68 F := by rw [← smul_eq_C_mul, ← map_smul]; exact congrArg aux_sym_68 (funext f1)
  refine ⟨_, F, ∏ k ∈ Finset.univ.erase k₀, (C (C (a k i)) * X - C (aux_sym_68 (a k))), c * z k₀ (g i) * ∏ k ∈ Finset.univ.erase k₀, c * γ k,
    a1, a2, f1, funext aux_sym_2616, mul_ne_zero (mul_ne_zero c0 a2.1) (Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero c0 (aux_sym_8407 k)), ?_, ?_,
    fun β => ?_⟩
  · rw [eval_prod, Polynomial.map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k t => by simpa only [eval_sub, eval_mul, eval_C, eval_X] using aux_sym_5404 k (Finset.ne_of_mem_erase t)
  · rw [prod_eq_of_mvpoly_poly_lem_2 i 0 (aux_sym_2634 1), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), map_mul, map_mul, map_prod, map_prod,
      mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [Option.elim, mul_one, mul_zero, zero_sub]
    exact congrArg₂ _ (by rw [p2]; simp only [map_mul, map_neg]; ring) (Finset.prod_congr rfl fun k _ => by
      rw [p1, aux_sym_6691]; simp only [map_mul, map_neg]; ring)
  · rw [prod_eq_of_mvpoly_poly_lem_2 i _ (aux_sym_2634 β), ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
    simp only [Option.elim]
    rw [p2, sub_self, map_zero, add_zero, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_prod, eval_prod, mul_right_comm _ _ (z k₀ β), map_mul C, map_prod, mul_assoc (C _), ← Finset.prod_mul_distrib,
      ← mul_assoc, ← map_mul, map_mul (z k₀), ← mul_assoc]
    exact congrArg _ (Finset.prod_congr rfl fun k _ => by
      simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, p1, aux_sym_6691 k i, map_mul]; ring)
theorem aux_sym_1952 [IsLocalRing A] (D : A[X][X]) {u F F' : Fin r → A} {μ : ℕ} (d : IsUnit (aux_sym_8736 r (D.derivative.eval (aux_sym_68 u)) μ).det)
    (a : residue A ∘ F = residue A ∘ u) (a' : residue A ∘ F' = residue A ∘ u) (b : D.eval (aux_sym_68 F) = 0)
    (b' : ∀ j : Fin r, (D.eval (aux_sym_68 F')).coeff (μ + j) = 0) : F' = F := by
  have l : Ideal.span (Set.range (F' - F)) ≤ maximalIdeal A :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.Quotient.eq.1 (congrFun (a'.trans a.symm) j))
  have e := aux_sym_6827 D l (fun j => Ideal.Quotient.eq.1 (congrFun a j)) (fun j => Ideal.subset_span ⟨j, rfl⟩) μ
  simp only [add_sub_cancel, b, b', coeff_zero, sub_self, zero_sub, neg_mem_iff, mul_comm _ (maximalIdeal A)] at e
  refine sub_eq_zero.1 (funext fun j => (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (Submodule.fg_span
    (Set.finite_range (F' - F))) (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (maximalIdeal_le_jacobson _)).le
      (Ideal.subset_span ⟨j, rfl⟩))
  rw [show (F' - F) j = ((aux_sym_8736 r (D.derivative.eval (aux_sym_68 u)) μ)⁻¹ *ᵥ aux_sym_8736 r (D.derivative.eval (aux_sym_68 u)) μ *ᵥ (F' - F)) j by
    rw [mulVec_mulVec, nonsing_inv_mul _ d, one_mulVec], mulVec, dotProduct]
  exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (e k)
theorem aux_decl_321 {Y : (A →+* V) → Prop} (aux_sym_1632 : ¬ IsUnit (p : V)) (p0 : (p : V) ≠ 0) (d : ∀ f, ¬ (p : A) ∣ f → ∃ y, Y y ∧ IsUnit (y f))
    (a : ℕ) (f : A) (h : ∀ y, Y y → (p : V) ^ a ∣ y f) : (p : A) ^ a ∣ f := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    obtain ⟨f, rfl⟩ : (p : A) ∣ f := by_contra fun c => (d f c).elim fun y t =>
      aux_sym_1632 (isUnit_of_dvd_unit ((dvd_pow_self _ a.succ_ne_zero).trans (h y t.1)) t.2)
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih f fun y t => (mul_dvd_mul_iff_left p0).1 (by simpa only [pow_succ', map_mul, map_natCast] using h y t))
theorem aux_lem_4004 {𝒳 : Set (R →+* V)} (hp : p.Prime) (aux_sym_5923 : IsRegular (p : R)) [IsHausdorff (Ideal.span {(p : R)}) R] (P : Prime (p : R))
    (aux_sym_1632 : ¬ IsUnit (p : V)) (aux_sym_4494 : ι.Finite) (aux_sym_4369 : (Localization.awayMap ι p).Etale) (n : ∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0)
    (d : ∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) (u : ∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ aux_sym_3717 i ι g F₀ x') :
    ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S), IsRegular (p : S) ∧ IsAdicComplete (Ideal.span {(p : S)}) S →
    IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → aux_sym_3717 i ι g F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F) := by
  have := aux_lem_1528 P aux_sym_5923
  have p0 : (p : V) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have nd : ∀ {a b : R}, ¬ (p : R) ∣ a → ¬ (p : R) ∣ b → ¬ (p : R) ∣ a * b := fun a b c => (P.dvd_or_dvd c).elim a b
  obtain ⟨h₀, h0, h_step_54303, hΔ⟩ := aux_lem_9447 (κ := Option (Fin r)) (V := V) ι hp.ne_zero aux_sym_4494 aux_sym_4369
  obtain ⟨k, h₁, rfl, h1⟩ := (ne_zero_of_ideal_lem_7 (π := (p : R))).2 h₀ h0
  obtain ⟨Δ, h_step_30130⟩ : ∃ Δ : B → _, ∀ β, Δ β = h_step_54303 fun q => q.elim (g i * β) g := ⟨_, fun _ => rfl⟩
  have PT := fun (x : R →+* V) m (t : IsUnit (x h₁)) => have c : x (p ^ k * h₁) ≠ 0 := by simp [p0, t.ne_zero]
    (hΔ x c).elim fun _ a => a.elim fun _ a => a.elim fun z a => aux_sym_283 c a.1 a.2.1 (Δ := Δ) (fun β => h_step_30130 β ▸ a.2.2 _) n (u x m)
  have aux_sym_4757 : ∀ x : R →+* V, aux_sym_1112 x (AuxStruct54 i (.id R) 0 (Δ 1)) = AuxStruct54 i x 0 (Δ 1) := fun x => by rw [eq_of_poly_ring_hom_lem_5, Polynomial.map_zero]; rfl
  obtain ⟨a, D, e, d0⟩ : ∃ a D, AuxStruct54 i (.id R) 0 (Δ 1) = C (C (p : R)) ^ a * D ∧ ¬ C (C (p : R)) ∣ D :=
    ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 fun c => by
      obtain ⟨x, m, t⟩ := d h₁ h1
      obtain ⟨-, F, W, γ, -, -, -, -, aux_sym_6713, aux_sym_6643, e, -⟩ := PT x m t
      simp only [← map_pow, C_dvd_iff_dvd_coeff] at c
      rw [← aux_sym_4757, show AuxStruct54 i (.id R) 0 (Δ 1) = 0 from ext fun a => ext fun b => ne_zero_of_ideal_lem_7.1 _ fun k => c k a b, map_zero] at e
      exact mul_ne_zero (by simpa) (mul_ne_zero (X_sub_C_ne_zero _) fun o => aux_sym_6643 (by simp [o])) e.symm).exists_eq_pow_mul_and_not_dvd⟩
  simp only [C_dvd_iff_dvd_coeff, not_forall] at d0
  obtain ⟨a1, a2, d0⟩ := d0
  have PT : ∀ x ∈ 𝒳, IsUnit (x h₁) → ∃ (x' : B →+* V) (F : Fin r → V), x'.comp ι = x ∧ aux_sym_3717 i ι g F₀ x' ∧
      (∀ j, x' (g j) = x' (g i) * F j) ∧ residue V ∘ F = residue V ∘ x ∘ F₀ ∧ (aux_sym_1112 x D).eval (aux_sym_68 F) = 0 ∧
      (IsUnit (x ((D.coeff a1).coeff a2)) → ((aux_sym_1112 x D).derivative.eval (aux_sym_68 F)).map (residue V) ≠ 0) ∧
      ∀ β, (AuxStruct54 i x (aux_sym_68 F) (Δ β)).coeff 1 = C (p ^ a * x' β) * (aux_sym_1112 x D).derivative.eval (aux_sym_68 F) := fun x m t => by
    obtain ⟨x', F, W, γ, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_6713, aux_sym_6643, o, aux_sym_7089⟩ := PT x m t
    rw [← aux_sym_4757, e, map_mul, show aux_sym_1112 x (C (C (p : R)) ^ a) = C (C ((p : V) ^ a)) by simp] at o
    have aux_sym_9003 := congrArg (fun E => E.derivative.eval (aux_sym_68 F)) o
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, zero_mul, zero_add, sub_zero, one_mul, eval_mul,
      eval_add, eval_C, eval_sub, eval_X, sub_self, add_zero] at aux_sym_9003
    refine ⟨x', F, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, (mul_eq_zero_iff_left (C_ne_zero.2 (pow_ne_zero a p0))).1 (by
      simpa only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, mul_zero] using congrArg (eval (aux_sym_68 F)) o),
      fun c z => aux_sym_6643 ?_, fun β => by rw [aux_sym_7089, map_mul, map_mul, mul_right_comm, ← aux_sym_9003, mul_right_comm]⟩
    obtain ⟨w, hw⟩ : γ ∣ p ^ a := c.dvd_mul_right.1 ⟨_, by
      simpa only [coeff_C_mul, coe_mapRingHom, coeff_map] using congrArg (fun E => (E.coeff a1).coeff a2) o⟩
    rw [hw, map_mul, mul_assoc] at aux_sym_9003
    rw [← mul_left_cancel₀ (C_ne_zero.2 aux_sym_6713) aux_sym_9003, Polynomial.map_mul, z, mul_zero]
  have := (Ideal.span_singleton_prime P.1).2 P
  have q0 : (D.derivative.eval (aux_sym_68 F₀)).map (Ideal.Quotient.mk (.span {(p : R)})) ≠ 0 := fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 d0)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, -, o, -⟩ := PT x m t.1
    refine o t.2 (ext fun j => ?_)
    obtain ⟨w, hw⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 ((coeff_map _ j).symm.trans (congrArg (coeff · j) c))
    rw [← eq_of_ring_hom_lem_46, b, eq_of_ring_hom_lem_46, eq_of_ring_hom_lem_46, coeff_map, coeff_map, hw, map_mul, map_mul, map_natCast x, (residue_eq_zero_iff _).2 aux_sym_1632,
      zero_mul, coeff_zero]
  have aux_sym_5432 : ∀ j, (p : R) ∣ (D.eval (aux_sym_68 F₀)).coeff j := fun j => by_contra fun c => by
    obtain ⟨x, m, t⟩ := d _ (nd h1 c)
    rw [map_mul, IsUnit.mul_iff] at t
    obtain ⟨-, F, -, -, -, b, o, -⟩ := PT x m t.1
    refine (residue_ne_zero_iff_isUnit _).2 t.2 ?_
    rw [← coeff_map, ← coeff_map, ← aux_lem_7174, ← aux_lem_7174, ← b, aux_lem_7174, o]; simp
  have aux_sym_1323 := poly_det_ne_zero_lem (r := r) q0
  rw [← leadingCoeff_ne_zero, leadingCoeff, coeff_map] at q0
  rw [← det_eq_of_poly_ring_hom_lem] at aux_sym_1323
  generalize natDegree (R := R ⧸ Ideal.span {(p : R)}) _ = μ at q0 aux_sym_1323
  refine ⟨_, nd h1 (nd (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 aux_sym_1323) (mt (Ideal.Quotient.eq_zero_iff_dvd _ _).2 q0)),
    fun S _ η ⟨aux_sym_4713, _⟩ t aux_sym_4711 => ?_⟩
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff, det_eq_of_poly_ring_hom_lem, ← coeff_map, ← eq_of_ring_hom_lem_46] at t
  obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, -⟩ := eq_zero_of_matrix_det_lem_10 (I := .span {(p : S)}) (fun w j => ((aux_sym_1112 η D).eval (aux_sym_68 (η ∘ F₀ + w))).coeff (μ + j.1)) t.2.1
    (fun j => by rw [add_zero, aux_lem_7174, coeff_map]; exact ideal_comap_le_of_ring_hom_lem_3 η (Ideal.mem_span_singleton.2 (aux_sym_5432 _))) fun k v z b c j => by
      simpa only [add_assoc, ← pow_succ] using! aux_sym_6827 (aux_sym_1112 η D) (Ideal.pow_le_self k.succ_ne_zero) (u := η ∘ F₀ + v)
        (fun j => by simpa using b j) c μ j
  replace aux_sym_3055 : ∀ j, (η ∘ F₀ + w) j - η (F₀ j) ∈ Ideal.span {(p : S)} := by simpa using aux_sym_3055
  generalize η ∘ F₀ + w = F at aux_sym_3055 aux_sym_2416
  obtain ⟨v, aux_sym_6589⟩ : IsUnit (((aux_sym_1112 η D).derivative.eval (aux_sym_68 F)).coeff μ) := by
    simpa using aux_lem_11522 t.2.2 (Ideal.Quotient.eq.1 (show Ideal.Quotient.mk (.span {(p : S)})
      (((aux_sym_1112 η D).derivative.eval (aux_sym_68 F)).coeff μ) = Ideal.Quotient.mk _ (((aux_sym_1112 η D).derivative.eval (aux_sym_68 (η ∘ F₀))).coeff μ) by
        rw [← coeff_map, ← coeff_map, ← eq_of_ring_hom_lem_46, ← eq_of_ring_hom_lem_46]; congr 3
        exact congrArg aux_sym_68 (_root_.funext fun j => Ideal.Quotient.eq.2 (aux_sym_3055 j))))
  have : ∀ y : S →+* V, y.comp η ∈ 𝒳 → ∃ x' : B →+* V, x'.comp ι = y.comp η ∧ aux_sym_3717 i ι g F₀ x' ∧ (∀ j, x' (g j) = x' (g i) * y (F j)) ∧
      ∀ β, y (((AuxStruct54 i η (aux_sym_68 F) (Δ β)).coeff 1).coeff μ) = p ^ a * (x' β * y v) := fun y m => by
    obtain ⟨x', F', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, -, aux_sym_4226⟩ := PT _ m (t.1.map y)
    have c : aux_sym_1112 (y.comp η) D = aux_sym_1112 y (aux_sym_1112 η D) := by simp [Polynomial.map_map, mapRingHom_comp]
    rw [c] at aux_sym_7089 aux_sym_4226
    obtain rfl : y ∘ F = F' := aux_sym_1952 _ (u := y ∘ η ∘ F₀) (μ := μ) (by rw [eq_of_ring_hom_lem_46, ← det_eq_of_poly_ring_hom_lem]; exact t.2.1.map y) aux_sym_9087
      (funext fun j => Ideal.Quotient.eq.2 ((Ideal.span_singleton_le_iff_mem _).2 aux_sym_1632 (map_sub y _ _ ▸ ideal_comap_le_of_ring_hom_lem_3 y (aux_sym_3055 j)))) aux_sym_7089
      fun j => by rw [aux_lem_7174, coeff_map, congrFun aux_sym_2416 j]; exact map_zero y
    refine ⟨x', aux_sym_8407, aux_sym_6691, aux_sym_5404, fun β => ?_⟩
    have := aux_sym_4226 β
    rw [eq_of_ring_hom_lem_46, ← eq_of_ring_hom_lem_104, ← eq_of_poly_ring_hom_lem_5, coe_mapRingHom (mapRingHom y), coeff_map, coe_mapRingHom y] at this
    rw [← coeff_map, this, coeff_C_mul, coeff_map, aux_sym_6589, mul_assoc]
  choose x' c1 c2 aux_sym_10146 aux_sym_10046 using this
  choose c hc using fun β => aux_decl_321 aux_sym_1632 p0 aux_sym_4711 a _ fun y m => ⟨_, aux_sym_10046 y m β⟩
  have aux_sym_7479 : ∀ y m β, y (v⁻¹.1 * c β) = x' y m β := fun y m β => by
    have := aux_sym_10046 y m β
    rw [hc, map_mul, map_pow, map_natCast] at this
    rw [map_mul, mul_left_cancel₀ (pow_ne_zero a p0) this, mul_left_comm, ← map_mul, v.inv_mul, map_one, mul_one]
  have ex : ∀ {f f' : S}, (∀ y : S →+* V, y.comp η ∈ 𝒳 → y f = y f') → f = f' := fun o => sub_eq_zero.1 (ne_zero_of_ideal_lem_7.1 _ fun k =>
    aux_decl_321 aux_sym_1632 p0 aux_sym_4711 k _ fun y m => by rw [map_sub, o y m, sub_self]; exact dvd_zero _)
  obtain ⟨s, hs⟩ : ∃ s : B →+* S, ∀ β, s β = v⁻¹.1 * c β := ⟨
    { toFun β := v⁻¹.1 * c β
      map_one' := ex fun y m => by rw [aux_sym_7479 y m, map_one, map_one]
      map_mul' _ _ := ex fun y m => by rw [aux_sym_7479 y m, map_mul (x' y m), map_mul y, aux_sym_7479 y m, aux_sym_7479 y m]
      map_zero' := ex fun y m => by rw [aux_sym_7479 y m, map_zero, map_zero]
      map_add' _ _ := ex fun y m => by rw [aux_sym_7479 y m, map_add (x' y m), map_add y, aux_sym_7479 y m, aux_sym_7479 y m] }, fun _ => rfl⟩
  simp only [← hs] at aux_sym_7479
  have T : ∀ β, (p : S) ^ a * v.1 * s β ∈ η.range ⊔ Subring.closure (Set.range F) := fun β => by
    rw [hs, mul_assoc, v.mul_inv_cancel_left, ← hc]
    have := eq_of_poly_ring_hom_lem_5 i (Subring.subtype _) (η.codRestrict (η.range ⊔ Subring.closure (Set.range F)) fun z =>
      le_sup_left (a := η.range) ⟨z, rfl⟩) (aux_sym_68 fun j => ⟨F j, le_sup_right (a := η.range) (Subring.subset_closure ⟨j, rfl⟩)⟩) (Δ β)
    rw [eq_of_ring_hom_lem_104] at this
    rw [show AuxStruct54 i η (aux_sym_68 F) (Δ β) = _ from this.symm, coe_mapRingHom, coeff_map, coe_mapRingHom, coeff_map]
    exact Subtype.prop _
  exact ⟨s, F, RingHom.ext fun z => ex fun y m => (aux_sym_7479 y m _).trans (DFunLike.congr_fun (c1 y m) z), fun j => ⟨ex fun y m => by
    rw [map_mul, aux_sym_7479 y m, aux_sym_7479 y m, aux_sym_10146], Ideal.mem_span_singleton.1 (aux_sym_3055 j)⟩, fun y m => (RingHom.ext (aux_sym_7479 y m) : y.comp s = _) ▸ c2 y m,
    _, by simpa using T 1, (aux_sym_4713.pow a).mul v.isRegular, T⟩

end aux_sym_6671.aux_sym_6522
