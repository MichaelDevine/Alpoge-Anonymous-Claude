import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq11
import Proofs.Galois.GaloisIntermediateFieldNumberField26
import Proofs.Scheme.SchemeMvpolyIdealEq5
import Proofs.Scheme.SchemeMvpolySubmodule5

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5197

open MvPolynomial
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]

theorem AuxNs5606.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j,
    ι j → Ω}
    {y : α → κ → Ω} (h : AuxNs5606 e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    AuxNs5606 e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, aux_sym_838⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((eval_prod_of_mvpoly_lem _ (p1 i) (hc b₀)).symm.trans
      (congrFun e i))).resolve_left
      (prod_ne_zero_lem_2 d (c0 b₀))
  · obtain ⟨u, hu⟩ := aux_sym_838 (a b)
    obtain ⟨v, aux_sym_6589⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [eval_prod_of_mvpoly_lem _ (p1 i) (hc b), congrFun hu i, aux_sym_6589]
    simp [mul_assoc]

theorem AuxNs5606.aux_sym_188 (k : intermediateFieldDef_80) {x : α → ∀ j, ι j → auxDef_6726} {y : α → κ →
    auxDef_6726}
    (h : AuxNs5606 (RingHom.id auxDef_6726) x y) (hg : ∀ (g : auxDef_8156 k) a, ∃ b,
      (∀ j, ∃ c : auxDef_6726, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : auxDef_6726, (fun i => g.1 (y b i)) = c • y a) :
          AuxNs5606 (algebraMap k auxDef_6726) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, aux_sym_838⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := alg_hom_eq_of_finset_lem_4 (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (auxDef_8156 k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : auxDef_6726) ∈ k :=
    fun z => aux_mem_lem_904 k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → auxDef_6726 := fun q a i =>
    eval₂ ((s q).1 : auxDef_6726 →+* auxDef_6726) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k auxDef_6726) (fun t => x a t.1 t.2)
      (mvpolyCoeffSumDef_24 (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [coeff_eval_mem_of_mvpoly_lem]
    simp only [V, eval₂_eq, dite_eq_left (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* auxDef_6726 := fun q => (L.val : L →* auxDef_6726).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L auxDef_6726).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : auxDef_6726, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, aux_sym_6589⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := aux_sym_838 b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : auxDef_6726 →+* auxDef_6726) (RingHom.id auxDef_6726)
      (fun t => x b t.1 t.2) (p i)
    have aux_sym_7858 := eval_prod_of_mvpoly_lem ((s q).1 : auxDef_6726 →+* auxDef_6726) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc,
      eq_inv_mul_iff_mul_eq₀ (prod_ne_zero_lem_2 d c0), mul_assoc]
    exact (e2.trans aux_sym_7858).symm.trans (congrArg _ (congrFun aux_sym_6589 i))
  refine ⟨fun i => mvpolyCoeffSumDef_24 _ (p i), d, fun i => of_mvpoly_lem_54 _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end aux_sym_4781.AuxNs5197

end

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5197

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
section

private theorem mvpoly_ideal_eq_zero_of_ring_hom_lem_4 {ι L : Type} [Field L] (ε : auxDef_6726 →+* L)
    (f : MvPolynomial ι L) :
    ∃ T : Set (MvPolynomial ι auxDef_6726), f ∈ Ideal.span (map ε '' T) ∧
      ∀ z : ι → auxDef_6726, eval (ε ∘ z) f = 0 → ∀ q ∈ T, eval z q = 0 := by
  classical
  let _ := ε.toAlgebra
  let b := Module.Basis.ofVectorSpace auxDef_6726 L
  let q := fun m => ∑ d ∈ f.support, monomial d (b.repr (f.coeff d) m)
  let M := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  have e : f = ∑ m ∈ M, C (b m) * map ε (q m) := by
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
    rw [← map_sum]
    refine congrArg _ ((b.linearCombination_repr _).symm.trans ?_)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd) _ (by simp)]
    exact Finset.sum_congr rfl fun m _ => (Algebra.smul_def _ _).trans (mul_comm _ _)
  refine ⟨q '' M, e ▸ Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨_, ⟨m, hm, rfl⟩, rfl⟩), fun z hz => ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  refine linearIndependent_iff'.1 b.linearIndependent M (fun m => eval z (q m)) ?_ m hm
  rw [← hz, congrArg (eval _) e, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, eval_C, MvPolynomial.eval_map, ← eval₂_comp, Algebra.smul_def, mul_comm]
  rfl

variable {k : intermediateFieldDef_80} {G ι : Type} [MulAction (auxDef_8156 k) G] {x : G → ι → auxDef_6726}

variable (k x) in
noncomputable def mvpolyIdealRingHomDef_8 : Ideal (MvPolynomial ι k) :=
  RingHom.ker (RingHom.pi fun z : G × auxDef_6726 =>
    eval₂Hom (algebraMap k auxDef_6726) (z.2 • x z.1))

omit [MulAction (auxDef_8156 k) G] in
private theorem alg_hom_eval_iff_of_mvpoly_lem_8 {p : MvPolynomial ι k} :
    p ∈ mvpolyIdealRingHomDef_8 k x ↔ ∀ a (c : auxDef_6726),
      eval₂ (algebraMap k auxDef_6726) (c • x a) p = 0 :=
  funext_iff.trans Prod.forall

omit [MulAction (auxDef_8156 k) G] in
private theorem mem_of_mvpoly_lem_107 {p : MvPolynomial ι k}
    (h : p ∈ mvpolyIdealRingHomDef_8 k x) (n : ℕ) :
    homogeneousComponent n p ∈ mvpolyIdealRingHomDef_8 k x := by
  refine alg_hom_eval_iff_of_mvpoly_lem_8.2 fun a c => ?_
  have : (∑ i ∈ Finset.range (p.totalDegree + 1), Polynomial.monomial i
      (eval₂ (algebraMap k auxDef_6726) (x a) (homogeneousComponent i p))) = 0 :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_zero, ← alg_hom_eval_iff_of_mvpoly_lem_8.1 h a c, ← congrArg (eval₂ _ _)
        (sum_homogeneousComponent p), eval₂_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [eval_eq_of_mvpoly_ring_hom_lem_36 (homogeneousComponent_isHomogeneous i p),
          Polynomial.eval_monomial, mul_comm]
  have := congrArg (Polynomial.coeff · n) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range, Polynomial.coeff_zero] at this
  split_ifs at this with c
  · rw [eval_eq_of_mvpoly_ring_hom_lem_36 (homogeneousComponent_isHomogeneous n p), this, mul_zero]
  · rw [homogeneousComponent_eq_zero _ _ (by omega), eval₂_zero]

private theorem eq_zero_of_mvpoly_ring_hom_lem_6 (h : AuxNs3679 k x) {R : Type} [CommRing R]
    (τ : MvPolynomial ι auxDef_6726 →+* R)
    (hτ : ∀ p ∈ mvpolyIdealRingHomDef_8 k x, τ (map (algebraMap k auxDef_6726) p) = 0)
      {f : MvPolynomial ι auxDef_6726}
    (hf : ∀ a (c : auxDef_6726), eval (c • x a) f = 0) : τ f = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := mvpoly_ideal_eq_zero_lem_4 k f
  refine (Ideal.span_le (I := RingHom.ker τ)).2 (fun m hm => ?_) h2
  obtain ⟨p, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap k auxDef_6726) (x := m)).2
    fun c hc => by
      obtain ⟨d, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h1 m hm d⟩, rfl⟩
  refine hτ p (alg_hom_eval_iff_of_mvpoly_lem_8.2 fun a c =>
    (MvPolynomial.eval_map _ _ _).symm.trans (h3 _ (fun g => ?_) _ hm))
  obtain ⟨c', e⟩ := h.smul g a
  rw [← hf (g • a) (g.1 c * c'), mul_smul, ← e]
  exact congrArg (eval · f) (funext fun i => map_mul g.1 _ _)

open TensorProduct in
private theorem of_mvpoly_alg_hom_lem_23 (h : AuxNs3679 k x) {A : Type}
    [CommRing A]
    [Algebra k A]
    {π : MvPolynomial ι k →ₐ[k] A} (hπ : Function.Surjective π) (z : ∀ p, π p = 0 ↔
      p ∈ mvpolyIdealRingHomDef_8 k x)
    (L : Type) [Field L] [Algebra k L] : IsDomain (L ⊗[k] A) := by
  wlog _ : IsAlgClosed L generalizing L with H
  · have := H (AlgebraicClosure L) inferInstance
    exact Function.Injective.isDomain (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k L (AlgebraicClosure L)) (AlgHom.id k A))
      (Module.Flat.rTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k L (AlgebraicClosure L)).toLinearMap (RingHom.injective _))
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic k auxDef_6726 := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  let ε : auxDef_6726 →ₐ[k] L := IsAlgClosed.lift
  let τ : MvPolynomial ι L →ₐ[L] L ⊗[k] A := aeval fun i => 1 ⊗ₜ π (X i)
  have t1 : ∀ p, τ (map ε.toRingHom (map (algebraMap k auxDef_6726) p)) = 1 ⊗ₜ π p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [map_C, map_C, aeval_C, show ε.toRingHom _ = _ from ε.commutes a,
        ← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
      exact congrArg _ (π.commutes a).symm
    | add p q hp hq => simp only [map_add, hp, hq, tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp, map_mul, map_X, map_X, aeval_X,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have t2 : Function.Surjective τ := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l a =>
      obtain ⟨p, rfl⟩ := hπ a
      exact ⟨_, (map_smul τ l _).trans ((congrArg _ (t1 p)).trans (by simp [smul_tmul']))⟩
    | add _ _ a b =>
      obtain ⟨f, rfl⟩ := a
      obtain ⟨g, rfl⟩ := b
      exact ⟨f + g, map_add _ _ _⟩
  have aux_sym_9222 : ∀ a (c : auxDef_6726) f, τ f = 0 → eval (ε.toRingHom ∘ (c • x a)) f = 0 :=
    fun a c f hf => by
    let ψ : A →+* L := π.toRingHom.liftOfSurjective hπ ⟨(ε.comp (aeval (c • x a))).toRingHom,
      fun p hp => (congrArg ε (alg_hom_eval_iff_of_mvpoly_lem_8.1 ((z p).1 hp) a c)).trans (map_zero _)⟩
    have hψ : ∀ p, ψ (π p) = ε (aeval (c • x a) p) := RingHom.liftOfSurjective_comp_apply _ _ _
    let Φ := Algebra.TensorProduct.lift (AlgHom.id k L) ⟨ψ, fun r =>
      (congrArg ψ (π.commutes r).symm).trans ((hψ _).trans ((ε.comp (aeval (c • x a))).commutes r))⟩
      fun _ _ => .all _ _
    rw [← map_zero Φ, ← hf]
    refine RingHom.congr_fun (ringHom_ext (f := eval _) (g := Φ.toRingHom.comp τ.toRingHom)
      (fun l => ?_) fun i => ?_) f
    · simp [Φ, τ]
    · simp [Φ, τ, hψ]
  have aux_sym_8421 : ∀ {f T}, f ∈ Ideal.span (map ε.toRingHom '' T) →
      (∀ q ∈ T, ∀ a (c : auxDef_6726), eval (c • x a) q = 0) → τ f = 0 := fun hf hT =>
    (Ideal.span_le (I := RingHom.ker τ)).2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact eq_zero_of_mvpoly_ring_hom_lem_6 h (τ.toRingHom.comp (map ε.toRingHom)) (fun p hp =>
        (t1 p).trans (by
        rw [(z p).2 hp, tmul_zero])) (hT q hq)) hf
  have : Nontrivial (L ⊗[k] A) := ⟨1, 0, fun e =>
    h.nonempty.elim fun a => by simpa using aux_sym_9222 a 1 1 ((map_one τ).trans e)⟩
  have : NoZeroDivisors (L ⊗[k] A) := ⟨fun {z w} e => by
    obtain ⟨f, rfl⟩ := t2 z
    obtain ⟨g, rfl⟩ := t2 w
    obtain ⟨T, a1, a2⟩ := mvpoly_ideal_eq_zero_of_ring_hom_lem_4 ε.toRingHom f
    obtain ⟨T', aux_sym_8407, aux_sym_6691⟩ := mvpoly_ideal_eq_zero_of_ring_hom_lem_4 ε.toRingHom g
    refine or_iff_not_imp_left.2 fun c => aux_sym_8421 aux_sym_8407 fun q' hq' => by_contra fun c' =>
      c (aux_sym_8421 a1 fun q hq => (h.aux_sym_4779 q q' fun a c => ?_).resolve_right c')
    have := aux_sym_9222 a c _ ((map_mul τ f g).trans e)
    rw [map_mul, mul_eq_zero] at this ⊢
    exact this.imp (a2 _ · q hq) (aux_sym_6691 _ · q' hq')⟩
  exact NoZeroDivisors.to_isDomain _

end

theorem AuxNs3679.scheme_mvpoly_iff_lem_2 {k : intermediateFieldDef_80} {G ι : Type} [Finite ι]
    [MulAction (auxDef_8156 k) G] {x : G → ι → auxDef_6726}
    (h : AuxNs3679 k x) : ∃ (X : Over (Spec (.of k))) (_ : IsProper X.hom)
      (_ : GeometricallyIntegral X.hom) (c : AuxNs1505 X ι)
        (θ : (schemeRingHomDef_17 (algebraMap k auxDef_6726) ⟶ X) ≃ G),
      (∀ P, c.AuxNs3792 P.left (x (θ P))) ∧ ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : schemeRingHomDef_17 e ⟶ X, c.AuxNs3792 P.left y) ↔
          ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k auxDef_6726) (x a) p = 0) →
            eval₂ e y p = 0) := by
  obtain ⟨A, _, _, π, hπ, z⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A)
      (π : MvPolynomial ι k →ₐ[k] A), Function.Surjective π ∧ ∀ p, π p = 0 ↔
        p ∈ mvpolyIdealRingHomDef_8 k x :=
    ⟨_, _, _, Ideal.Quotient.mkₐ k (mvpolyIdealRingHomDef_8 k x), Ideal.Quotient.mkₐ_surjective k _,
      fun p => Ideal.Quotient.eq_zero_iff_mem⟩
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 := fun p n e =>
    (z _).2 (mem_of_mvpoly_lem_107 ((z _).1 e) n)
  obtain ⟨_⟩ := nonempty_of_mvpoly_alg_hom_lem_3 hπ hk
  have g : ∀ n a, a ∈ (homogeneousSubmodule ι k n).map π.toLinearMap ↔
      ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ π p = a := fun _ _ => Iff.rfl
  have : IsDomain A :=
    have := of_mvpoly_alg_hom_lem_23 h hπ z k
    (Algebra.TensorProduct.lid k _).symm.toMulEquiv.isDomain _
  have : GeometricallyIntegral (schemeRingHomDef_28 (algebraMap k A)) := by
    refine ⟨geometrically_iff_of_commRing.2 fun L _ _ Z a b H => ?_⟩
    have := of_mvpoly_alg_hom_lem_23 h hπ z L
    exact IsIntegral.of_isIso (H.flip.isoPullback ≪≫ pullbackSpecIso k L _).inv
  have un : ∀ y : ι → auxDef_6726, y ≠ 0 → ∃ j, IsUnit (y j) := fun y hy =>
    (Function.ne_iff.1 hy).imp fun _ => Ne.isUnit
  have aux_sym_8060 : ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R), (∃ j, IsUnit (y j)) →
      ((∃ P : schemeRingHomDef_17 e ⟶ schemeAlgHomDef_19 _, (schemeMvpolyLocalizationDef g hπ).AuxNs3792 P.left y) ↔
        ∀ (p : MvPolynomial ι k) d,
        p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k auxDef_6726) (x a) p = 0) → eval₂ e y p = 0) :=
    fun R _ e y hy => (mvpoly_eval_iff_of_ring_hom_lem g hπ hk e hy).trans (forall₃_congr fun p d hp =>
      imp_congr_left
      ((z p).trans (alg_hom_eval_iff_of_mvpoly_lem_8.trans ⟨fun H a => by simpa using H a 1, fun H a c => by
        rw [eval_eq_of_mvpoly_ring_hom_lem_36 hp, H, mul_zero]⟩)))
  choose P hP using fun a =>
    (aux_sym_8060 _ (algebraMap k auxDef_6726) (x a) (un _ (h.ne a))).2 fun _ _ _ H => H a
  have bij : Function.Bijective P := ⟨fun a b e => by
    obtain ⟨u, hu⟩ := (AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 _ (hP b)).1 (e ▸ hP a)
    exact h.inj a b u hu, fun Q => by
    obtain ⟨y, hy⟩ := (schemeMvpolyLocalizationDef g hπ).aux_lem_29750 Q.left
    have aux_sym_2778 : ∃ j, IsUnit (y j) := hy.imp fun _ H => H.2.1
    have aux_sym_3129 : y ≠ 0 := fun e => aux_sym_2778.elim fun j H => H.ne_zero (congrFun e j)
    obtain ⟨a, c, rfl⟩ :=
      h.closed y aux_sym_3129 fun f hf => eq_zero_of_mvpoly_ring_hom_lem_6 h (eval y) (fun p hp => by
      rw [MvPolynomial.eval_map, ← sum_homogeneousComponent p, eval₂_sum]
      exact Finset.sum_eq_zero fun n _ => (mvpoly_eval_iff_of_ring_hom_lem g hπ hk _ aux_sym_2778).1 ⟨Q, hy⟩ _ n
        (homogeneousComponent_isHomogeneous n p) (hk p n ((z p).2 hp))) hf
    exact ⟨a, AuxNs1505.AuxNs3792.ext _ ((AuxNs1505.AuxNs3792.iff_of_scheme_lem_14 _ (hP a)).2
      ⟨Units.mk0 c (left_ne_zero_of_smul aux_sym_3129), rfl⟩) hy⟩⟩
  obtain ⟨a⟩ := h.nonempty
  obtain ⟨j, hj⟩ := un _ (h.ne a)
  refine ⟨_, aux_lem_5895 g hπ,
    of_alg_hom_lem_180 _ (aux_mem_lem_1887 g j) fun e => hj.ne_zero ?_,
    schemeMvpolyLocalizationDef g hπ, (Equiv.ofBijective P bij).symm, fun Q => ?_, aux_sym_8060⟩
  · simpa using alg_hom_eval_iff_of_mvpoly_lem_8.1 ((z _).1 e) a 1
  · obtain ⟨a, rfl⟩ := bij.2 Q
    rw [Equiv.ofBijective_symm_apply_apply]
    exact hP a

end aux_sym_4781.AuxNs5197

end

section
open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5197

open CategoryTheory AlgebraicGeometry Limits MvPolynomial MonoidalCategory CartesianMonoidalCategory
section
variable {k : intermediateFieldDef_80} {G ι : Type} [AddCommGroup G] {x : G → ι →
    auxDef_6726} {X : Over (Spec (.of k))}
  {c : AuxNs1505 X ι} {θ : (schemeRingHomDef_17 (algebraMap k auxDef_6726) ⟶ X) ≃ G} (h₁ : ∀ P,
    c.AuxNs3792 P.left (x (θ P)))
include h₁

theorem scheme_eq_zero_lem (h0 : x 0 ≠ 0)
    (aux_sym_10448 : ∀ g : auxDef_8156 k, ∃ u : auxDef_6726, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := galois_lem_4 ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := aux_sym_10448 ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ :=
    AuxNs1505.AuxNs3792.aux_sym_188 c (RingHom.id k) (algebraMap k auxDef_6726) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.iff_of_scheme_lem_14.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem AuxNs3679.aux_lem_18434 {k : intermediateFieldDef_80} {G ι : Type} [Finite ι]
    [AddCommGroup G] [DistribMulAction (auxDef_8156 k) G]
    {x : G → ι → auxDef_6726} (h : AuxNs3679 k x)
    (law : AuxNs5606 (RingHom.id auxDef_6726) (fun (a : G × G) (j : Fin 2) =>
      x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) :
        ∃ (A : AuxNs4790 k) (c : AuxNs1505 A.X ι) (θ : auxDef_4766 A ≃+ G),
      (∀ (g : auxDef_8156 k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.AuxNs3792 P.schemeRingHomDef (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : AuxNs5425 A e, c.AuxNs3792 P.schemeRingHomDef y) ↔
          ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k auxDef_6726) (x a) p = 0) →
            eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.scheme_mvpoly_iff_lem_2
  have key : ∀ (P : schemeRingHomDef_17 (algebraMap k auxDef_6726) ⟶ X) a, c.AuxNs3792 P.left (x a) →
    θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.iff_of_scheme_lem_14.1 (h₁ P)
    exact h.inj _ _ u hu
  have aux_sym_10448 : ∀ (g : auxDef_8156 k) a, ∃ u : auxDef_6726, u ≠ 0 ∧
    (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := of_scheme_lem_383 X X
  obtain ⟨_, _⟩ := of_scheme_lem_383 (X ⊗ X) X
  have aux_sym_6281 : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      schemeDef_22 ((·.left) '' (Set.univ : Set (schemeRingHomDef_17 (algebraMap k auxDef_6726) ⟶ T))) :=
        fun T _ => by
    rw [Set.image_univ]
    exact of_scheme_ring_hom_lem_5 _ T
  have aux_sym_11000 := law.aux_sym_188 k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using aux_sym_10448 g (g⁻¹ • a.1)
    · simpa using aux_sym_10448 g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := aux_eq_lem_8893 c (aux_sym_6281 (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (le_of_scheme_lem_74 h₁ ![fst X X, snd X X] aux_sym_11000 P.1).imp fun _ a => a.imp fun _ b =>
        ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := scheme_eq_zero_lem h₁ (h.ne 0) fun g => by simpa using aux_sym_10448 g 0
  obtain ⟨grp, hg⟩ := aux_eq_lem_4241 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => aux_eq_lem_5402 (aux_sym_6281 X) fun P _ => e P) fun f g e =>
      aux_eq_lem_5402 (aux_sym_6281 _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := aux_sym_10448 g (θ P)
  refine ((h₁ P).map c (g.1 : auxDef_6726 →+* auxDef_6726)).iff_of_scheme_lem_14.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end aux_sym_4781.AuxNs5197

end
