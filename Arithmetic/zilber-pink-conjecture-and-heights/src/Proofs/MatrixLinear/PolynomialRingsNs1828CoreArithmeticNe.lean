import Proofs.ArtinGalois.PolynomialRingsNs1828MatrixLinearNs1282
import Proofs.PolynomialRings.PPolynomialRingsNe
import Proofs.LinearRecurrence.MatrixLinearNs2048LinearRecurrenceIff
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.CoreArithmetic.PolynomialRingsNs1196PolynomialRingsChain

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.PolynomialRingsNs1828
open Set Function PureShimura.MatrixLinearNs2048.P PureShimura.PolynomialRingsNs2190
open MvPolynomial (aeval X)
open ArtinGaloisNs1350 (AlgebraicNumbers CombinatoricsGraphNs618 ArtinGaloisNs300 Is)
open Algebra (adjoin)
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {n : ℕ} {x : T.X} {f g : T.R} {ι κ : Type}

scoped instance : Algebra AlgebraicNumbers T.F := (linearRecurrenceDef_76 T).toAlgebra
scoped instance : CharZero T.F := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers T.F).injective
theorem core_arithmetic_ne_zero_lem_582 (h : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ inj_eq_lem_352).2 h
def contDerivSumDef (z : T.R) (δ : T.R →ₐ[AlgebraicNumbers] T.F) : Prop := ∀ j f, T.PolynomialRingsNs64 j f → T.φ (δ f) = T.ι f / T.ι z ^ j
theorem polynomialRingsDef_188 (h : T.PolynomialRingsNs64 1 g) : ∃ δ, contDerivSumDef g δ := by
  have e : ∀ j f, T.PolynomialRingsNs64 j f → (Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.artinGaloisDef_1432.toRingHom f = T.ι f / T.ι g ^ j := fun j f a =>
    (congrArg (Polynomial.eval₂ _ _) (CombinatoricsGraphNs618.artin_galois_eq_lem_9866 a)).trans (by rw [Polynomial.eval₂_monomial, inv_pow, div_eq_mul_inv])
  obtain ⟨δ, p⟩ := computable_abs_exists_lem T.φ.injective ((Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.artinGaloisDef_1432.toRingHom) fun f => by
    obtain ⟨N, a, b, rfl⟩ := T.matrixLinearDef_1292 f
    rw [map_sum]
    exact sum_mem fun j _ => (T.matrix_linear_iff_lem_150 _).2 ⟨j, _, _, b j, one_mul j ▸ CombinatoricsGraphNs618.tot_deg_le_of_mvpoly_poly_lem_204 h j, by rw [e j _ (b j), map_pow]⟩
  exact ⟨⟨δ, fun q => T.φ.injective (((p _).trans (e 0 _ (matrix_linear_mem_lem_526 q))).trans
    (Eq.trans (by rw [pow_zero, div_one]) (linear_recurrence_exists_lem_36 q).symm))⟩,
    fun j f a => (p f).trans (e j f a)⟩
theorem convex_measure_prop_lem_432 (A : Subgroup T.G) (x : T.X) (q : AlgebraicNumbers) : Val A x (algebraMap AlgebraicNumbers T.F q) q :=
  ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, linear_recurrence_mem_lem_82, matrix_linear_mem_lem_526 _, linear_recurrence_eq_lem_462, by simp, by
    rw [map_one, mul_one]; exact linear_recurrence_exists_lem_36 q, by simp⟩
theorem val_eq_of_prime_spectrum_ideal_lem {A : Subgroup T.G} {a z} (s : ℂˣ) : Val A x a z → Val A (s • x) a z := fun ⟨j, f, a, g, b, c, d, e, p, q⟩ =>
  ⟨j, f, a, g, b, c, d, (d s x).trans_ne (mul_ne_zero (pow_ne_zero _ s.ne_zero) e), p, by
    rw [linear_recurrence_iff_lem_20.1 c, linear_recurrence_iff_lem_20.1 d, ← q, mul_left_comm]⟩
theorem val_iff_lem_56 {a z} (h : Val ⊥ x a z) (matrixLinearDef_936 : g ≠ 0) (e : T.φ a = T.ι f / T.ι g) (p : T.ev x f ≠ 0) : T.ev x g ≠ 0 := by
  obtain ⟨j, f', -, g', -, -, -, q, r, -⟩ := h
  rw [e, div_mul_eq_mul_div, div_eq_iff (core_arithmetic_ne_zero_lem_582 matrixLinearDef_936), ← map_mul, ← map_mul] at r
  exact right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (inj_eq_lem_352 r ▸ (map_mul _ _ _).trans_ne (mul_ne_zero p q)))

variable (m) in
def CoreArithmeticNs1746 (f g : T.R) : Prop := ∃ k, ∃ q ∈ adjoin AlgebraicNumbers (range m.z), g ^ k = f * q
theorem matrixMatrixDef_208 (i : m.κ) : m.z i ∈ adjoin AlgebraicNumbers (range m.z) := Algebra.subset_adjoin ⟨i, rfl⟩
theorem CoreArithmeticNs1746.sum_prod_mem_of_mvpoly_poly_lem {s : Finset ι} {f : ι → T.R} (h : ∀ i ∈ s, CoreArithmeticNs1746 m (f i) g) : CoreArithmeticNs1746 m (∏ i ∈ s, f i) g :=
  Finset.prod_induction f (CoreArithmeticNs1746 m · g) (fun _ _ ⟨k, q, a, b⟩ ⟨k', q', a', b'⟩ =>
    ⟨k + k', _, mul_mem a a', by rw [pow_add, b, b', mul_mul_mul_comm]⟩) ⟨0, 1, one_mem _, by simp⟩ h
theorem CoreArithmeticNs1746.trans {u : T.R} : CoreArithmeticNs1746 m f g → CoreArithmeticNs1746 m g u → CoreArithmeticNs1746 m f u := fun ⟨k, _, a, b⟩ ⟨k', _, a', b'⟩ =>
  ⟨k' * k, _, mul_mem a (pow_mem a' k), by rw [pow_mul, b', mul_pow, b, mul_assoc]⟩
theorem prod_mem_lem_322 {s : Finset ι} {f : ι → T.R} (h : ∀ i, f i ∈ adjoin AlgebraicNumbers (range m.z)) {i : ι} (p : i ∈ s) :
    CoreArithmeticNs1746 m (f i) (∏ i ∈ s, f i) := by
  classical
  exact ⟨1, _, prod_mem fun i _ => h i, by rw [pow_one, Finset.mul_prod_erase _ _ p]⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_412 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {o : ArtinGaloisNs300 T D} {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m) (li : PolynomialRingsNs1196.PolynomialRingsChainNs4 C o m ε) :
    (∀ c ∈ m.χ, ∃ A ∈ C.𝒯 3, ∀ l ∈ A, CoreArithmeticNs1746 m (m.z (ε.symm l)) (m.prod_eq_lem_2 c)) ∧
      ∀ A ∈ C.𝒯 3, ∀ i, ∃ c ∈ m.χ, CoreArithmeticNs1746 m (m.prod_eq_lem_2 c) (∏ l ∈ insert i A, m.z (ε.symm l)) := by
  classical
  obtain ⟨a, e, v1, v2, v3⟩ := is.prodDef_104
  obtain ⟨-, b, hb⟩ := li
  have rel : ∀ i, m.z i ^ (a + 2) = m.z (e.symm fun _ => ε i) * ∏ j, m.z (ε.symm (e i j)) := fun i => CombinatoricsGraphNs618.polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
    obtain ⟨s, p⟩ := v1 x
    obtain ⟨t, q⟩ := (o.im.2 _ _).1 (o.sc _ (polynomial_rings_ne_zero_lem_376 o x)).1
    have r : ∀ i, T.ev x (m.z i) = t * b * C.θ 3 (o.pr x) (ε i) := fun i => (congrArg (T.ev · _) q).trans (by
      rw [linear_recurrence_iff_lem_20.1 (m.matrix_linear_mem_lem_1776 i), hb _ (polynomial_rings_ne_zero_lem_376 o x), pow_one, mul_assoc])
    rw [show CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 1 (o.pr x) = o.pr x from (congrArg (Matrix.mulVec · _) L.matrix_eq_lem_870).trans (Matrix.one_mulVec _)] at p
    rw [pow_succ, map_mul, map_pow, map_mul, map_prod, p (e.symm _), congrArg₂ (· ^ (a + 1) * ·) (r i) (p i)]
    simp only [r, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  refine ⟨fun c h => ((v3 c).1 h).2.imp fun A h => ⟨h.1, fun l p => ?_⟩, fun A h i => ⟨.single (e.symm fun _ => i) (m.e - A.card) +
    ∑ l ∈ A, .single (e.symm fun _ => l) 1, (v3 _).2 ⟨by
      simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.sub_add_cancel (v2 A h)],
      A, h, fun l p => ⟨e.symm fun _ => l,
      Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.add_pos_right _ ?_)), 0, by simp⟩⟩, CoreArithmeticNs1746.sum_prod_mem_of_mvpoly_poly_lem fun k p => ?_⟩⟩
  · obtain ⟨i, q, j, rfl⟩ := h.2 l p
    exact ((prod_mem_lem_322 (f := fun j => m.z (ε.symm (e i j))) (fun _ => matrixMatrixDef_208 _) (Finset.mem_univ j)).trans
      ⟨_, _, matrixMatrixDef_208 _, (rel i).trans (mul_comm _ _)⟩).trans (CoreArithmeticNs1746.trans ⟨1, _, pow_mem (matrixMatrixDef_208 i) (c i - 1), by
        rw [pow_one, mul_pow_sub_one (Finsupp.mem_support_iff.1 q)]⟩ (prod_mem_lem_322 (fun i => pow_mem (matrixMatrixDef_208 i) (c i)) q))
  · rw [Finsupp.finset_sum_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨l, p, by simp⟩
  · obtain ⟨l, q, rfl⟩ : ∃ l ∈ insert i A, k = e.symm fun _ => l := by
      by_contra! z
      rw [Finset.forall_mem_insert] at z
      exact Finsupp.mem_support_iff.1 p (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne z.1, Finsupp.finset_sum_apply,
          Finset.sum_eq_zero fun l q => Finsupp.single_eq_of_ne (z.2 l q), add_zero])
    exact CoreArithmeticNs1746.trans ⟨_, 1, one_mem _, (mul_one _).symm⟩ (CoreArithmeticNs1746.trans ⟨_, _, prod_mem fun _ _ => matrixMatrixDef_208 _,
      ε.apply_symm_apply l ▸ rel (ε.symm l)⟩ (prod_mem_lem_322 (f := fun l => m.z (ε.symm l)) (fun _ => matrixMatrixDef_208 _) q))
theorem deg_tot_deg_exists_of_mvpoly_poly_lem (ε : m.κ ≃ κ) (h : f ∈ adjoin AlgebraicNumbers (range m.z)) : ∃ Q : MvPolynomial κ AlgebraicNumbers, aeval (m.z ∘ ε.symm) Q = f :=
  artin_galois_le_lem_1782.1 (by rwa [ε.symm.surjective.range_comp])
theorem mvpoly_poly_coeff_exists_lem_2 (ε : m.κ ≃ κ) {j e : ℕ} (a : T.PolynomialRingsNs64 j f) (b : T.PolynomialRingsNs64 e g) (p : g ∈ adjoin AlgebraicNumbers (range m.z)) (h : CoreArithmeticNs1746 m f g) :
    ∃ (k d : ℕ) (Q : MvPolynomial κ AlgebraicNumbers), Q.IsHomogeneous d ∧ f * aeval (m.z ∘ ε.symm) Q = g ^ (k + 1) := by
  obtain ⟨k, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := h
  obtain ⟨Q, hQ⟩ := deg_tot_deg_exists_of_mvpoly_poly_lem ε (mul_mem witt_subspace_eq_lem_336 p)
  have r := fun i => CombinatoricsGraphNs618.artin_galois_eq_lem_9866 ((congrArg (T.PolynomialRingsNs64 i) (MvPolynomial.aeval_rename ε.symm m.z (MvPolynomial.homogeneousComponent i Q))).mp
    (mvpoly_poly_prop_lem_10 m (MvPolynomial.homogeneousComponent_isHomogeneous i Q).rename_isHomogeneous))
  have := CombinatoricsGraphNs618.artin_galois_eq_lem_9866 (CombinatoricsGraphNs618.tot_deg_le_of_mvpoly_poly_lem_204 b (k + 1))
  conv_lhs at this => rw [pow_succ, core_arithmetic_exists_lem_182, mul_assoc, ← hQ, map_mul, CombinatoricsGraphNs618.artin_galois_eq_lem_9866 a, ← Q.sum_homogeneousComponent]
  replace this := congrArg (·.coeff (e * (k + 1))) this
  simp only [map_sum, r, ← Polynomial.C_mul_X_pow_eq_monomial (a := f), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at this
  split_ifs at this
  exacts [⟨k, _, _, MvPolynomial.homogeneousComponent_isHomogeneous _ Q, this⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩]
theorem mvpoly_poly_exists_of_sum_lem (ε : m.κ ≃ κ) [Fintype ι] {u b : ι → T.R} (hu : ∀ j, u j ∈ adjoin AlgebraicNumbers (range m.z)) (hb : ∀ j, b j ∈ T.polynomial_rings_exists_lem m.Γ) {k : ℕ}
    (e : f ^ k = ∑ j, b j * u j) (p : g ∈ adjoin AlgebraicNumbers (range m.z)) (h : CoreArithmeticNs1746 m f g) (r : ι → ℕ) :
    ∃ (M : ℕ) (c : ι → MvPolynomial κ AlgebraicNumbers), g ^ M = ∑ j, aeval (m.z ∘ ε.symm) (c j) * u j ^ r j := by
  obtain ⟨l, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := h
  let I : Ideal (adjoin AlgebraicNumbers (range m.z)) := .span (range fun j => ⟨u j, hu j⟩ ^ r j)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_of_pow_mem (I := I) (x := ⟨g, p⟩) (m := l * k) ((congrArg (· ∈ I.radical) (Subtype.ext (by
    simp [pow_mul, core_arithmetic_exists_lem_182, mul_pow, e]))).mp (I.radical.mul_mem_right (⟨q, witt_subspace_eq_lem_336⟩ ^ k) (I.radical.sum_mem (t := .univ) fun j _ =>
      I.radical.mul_mem_left ⟨_, (m.full _).1 (hb j)⟩ (b := ⟨u j, hu j⟩) ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hM
  choose Q hQ using fun j => deg_tot_deg_exists_of_mvpoly_poly_lem ε (c j).2
  exact ⟨M, Q, by simpa [hQ] using congrArg Subtype.val hc.symm⟩

variable (a : SchemesCurvesNs4 m n) {δ : T.R →ₐ[AlgebraicNumbers] T.F} (h : contDerivSumDef (m.z (a.I 0)) δ)
theorem core_arithmetic_mem_lem_318 : a.u ∈ Subring.closure (algebraMap AlgebraicNumbers T.R '' a.cs ∪ range m.z) ∧
    ∃ c ∈ m.χ, CoreArithmeticNs1746 m (m.z (a.I 0)) a.u ∧ CoreArithmeticNs1746 m (m.prod_eq_lem_2 c) a.u ∧ (a.u ≠ 0 → m.z (a.I 0) ≠ 0) := by
  obtain ⟨c, p, u, e, s⟩ := a.hu.2
  have z := fun i => Subring.subset_closure (s := algebraMap AlgebraicNumbers T.R '' a.cs ∪ range m.z) (.inr ⟨i, rfl⟩)
  have l := (Subring.closure_le (t := (adjoin AlgebraicNumbers (range m.z)).toSubring) (s := algebraMap AlgebraicNumbers T.R '' a.cs ∪ range m.z)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, matrixMatrixDef_208 i])
  have k : m.prod_eq_lem_2 c ∈ _ := prod_mem fun i _ => pow_mem (z i) _
  exact ⟨e ▸ mul_mem (mul_mem (mul_mem (z _) (s (.inr rfl))) k) (s (.inl rfl)), c, p,
    ⟨1, _, l (mul_mem (mul_mem (s (.inr rfl)) k) (s (.inl rfl))), by rw [e]; ring⟩,
    ⟨1, _, l (mul_mem (mul_mem (z (a.I 0)) (s (.inr rfl))) (s (.inl rfl))), by rw [e]; ring⟩, fun h z => h (by simp [e, z])⟩
include h
theorem artin_galois_eq_lem_1032 : a.A = .closure (insert (δ a.u)⁻¹ (algebraMap AlgebraicNumbers T.F '' a.cs ∪ range fun i => δ (m.z i))) :=
  SetLike.coe_injective (image_injective.2 T.φ.injective (congrArg (fun S : Subring T.Ω => (S : Set T.Ω)) (a.hA.trans (Eq.trans (by
    simp only [image_insert_eq, image_union, image_image, ← range_comp', map_inv₀, h _ _ a.hu.1, inv_div, fun i => h _ _ (m.matrix_linear_mem_lem_1776 i),
      pow_one, show ∀ q, T.φ (algebraMap AlgebraicNumbers T.F q) = _ from linear_recurrence_exists_lem_36]) (T.φ.map_closure _).symm))))
theorem matrix_linear_ne_zero_lem_798 (u0 : a.u ≠ 0) (v : ∀ f ∈ a.A, ∃ z, Val ⊥ x f z) : T.ev x a.u ≠ 0 := by
  rw [artin_galois_eq_lem_1032 a h] at v
  obtain ⟨c, p, q⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 fun z : c = 0 => m.deg_lt_fld_2.1.ne' ((m.deg_lt_fld_2.2 c p).symm.trans (by simp [z]))
  exact val_iff_lem_56 (v _ (Subring.subset_closure (.inl rfl))).choose_spec u0 (by rw [map_inv₀, h _ _ a.hu.1, inv_div, ← map_pow])
    ((map_pow _ _ _).trans_ne (pow_ne_zero _ (val_iff_lem_56 (v _ (Subring.subset_closure (.inr (.inr ⟨i, rfl⟩)))).choose_spec
      ((core_arithmetic_mem_lem_318 a).2.choose_spec.2.2.2 u0) (by rw [h _ _ (m.matrix_linear_mem_lem_1776 i), pow_one]) (q i r))))
omit h in
def convexMeasureDef_860 (δ : T.R →ₐ[AlgebraicNumbers] T.F) (γ : ι → AlgebraicNumbers) : ι ⊕ Option m.κ → T.F :=
  Sum.elim (algebraMap AlgebraicNumbers T.F ∘ γ) fun o => o.elim (δ a.u)⁻¹ fun i => δ (m.z i)
theorem ring1 {O : Type} [CommRing O] (j : O →+* AlgebraicNumbers) {γ : ι → O} (hγ : Submodule.span ℤ (range γ) = ⊤) {N : ℕ} (MatrixLinearNs996 : 0 < N)
    (cs : ∀ q ∈ a.cs, ∃ b, j b = N * q) {S : Subring T.F} (hS : S = MatrixLinearNs1282 (convexMeasureDef_860 a δ (j ∘ γ)) N) :
    (∀ b, algebraMap AlgebraicNumbers T.F (j b) ∈ S) ∧ a.A ≤ S ∧ (∀ B : Subring T.F, a.A ≤ B →
      (∀ q, algebraMap AlgebraicNumbers T.F q ∈ S → algebraMap AlgebraicNumbers T.F q ∈ B) → S ≤ B) ∧ (∀ i, ∀ f ∈ S, a.d i f ∈ S) ∧ ∀ k, a.u ≠ 0 →
        S = .closure (range ((algebraMap AlgebraicNumbers T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪ {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹}) := by
  have n0 : (N : T.F) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have w := hS ▸ artin_galois_mem_lem_836 (convexMeasureDef_860 a δ (j ∘ γ)) N
  have i := hS ▸ artin_galois_lt_lem_930 (convexMeasureDef_860 a δ (j ∘ γ)) N
  have s1 : ∀ b, algebraMap AlgebraicNumbers T.F (j b) ∈ S := fun b => (Submodule.span_le
    (p := (S.comap ((algebraMap AlgebraicNumbers T.F).comp j)).toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 fun l => w (.inl l)) (hγ.ge trivial)
  have c : ∀ B : Subring T.F, (N : T.F)⁻¹ ∈ B → (∀ b, algebraMap AlgebraicNumbers T.F (j b) ∈ B) → ∀ q ∈ a.cs, algebraMap AlgebraicNumbers T.F q ∈ B :=
    fun B p r q e => let ⟨b, t⟩ := cs q e
      (congrArg (· ∈ B) (by rw [t, map_mul, map_natCast, inv_mul_cancel_left₀ n0])).mp (mul_mem p (r b))
  have s2 : a.A ≤ S := (artin_galois_eq_lem_1032 a h).trans_le (Subring.closure_le.2 (insert_subset (w (.inr none))
    (union_subset (image_subset_iff.2 (c S i s1)) (range_subset_iff.2 fun l => w (.inr (some l))))))
  have witt_subspace_eq_lem_2272 : ∀ B : Subring T.F, a.A ≤ B → (∀ q, algebraMap AlgebraicNumbers T.F q ∈ S → algebraMap AlgebraicNumbers T.F q ∈ B) → S ≤ B := fun B p q =>
    have e : algebraMap AlgebraicNumbers T.F (N : AlgebraicNumbers)⁻¹ = (N : T.F)⁻¹ := by rw [map_inv₀, map_natCast]
    have r := Subring.closure_le.1 ((artin_galois_eq_lem_1032 a h).ge.trans p)
    hS.trans_le (Subring.closure_le.2 (insert_subset (e ▸ q _ (e.symm ▸ i)) (range_subset_iff.2 fun
      | .inl _ => q _ (s1 _)
      | .inr none => r (.inl rfl)
      | .inr (some l) => r (.inr (.inr ⟨l, rfl⟩)))))
  refine ⟨s1, s2, witt_subspace_eq_lem_2272, fun l f p => (witt_subspace_eq_lem_2272
    { carrier := {f | f ∈ S ∧ a.d l f ∈ S}
      mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [Derivation.leibniz]; exact add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun p q => ⟨add_mem p.1 q.1, by rw [map_add]; exact add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun p => ⟨neg_mem p.1, by rw [map_neg]; exact neg_mem p.2⟩ } (fun f p => ⟨s2 p, s2 (a.st l f p)⟩)
    (fun q p => ⟨p, by rw [linear_recurrence_eq_zero_lem_6]; exact zero_mem _⟩) p).2, fun k u0 => le_antisymm ?_ (Subring.closure_le.2 (union_subset
      (union_subset (range_subset_iff.2 s1) (range_subset_iff.2 fun l => w (.inr (some l)))) (insert_subset i (singleton_subset_iff.2
        (by rw [mul_inv, ← inv_pow]; exact mul_mem i (pow_mem (w (.inr none)) _))))))⟩
  have t := Subring.subset_closure (s := range ((algebraMap AlgebraicNumbers T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪
    {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹})
  generalize Subring.closure (R := T.F) _ = B at t
  have d0 : δ a.u ≠ 0 := (map_ne_zero T.φ).1 (h _ _ a.hu.1 ▸ div_ne_zero (core_arithmetic_ne_zero_lem_582 u0)
    (pow_ne_zero _ (core_arithmetic_ne_zero_lem_582 ((core_arithmetic_mem_lem_318 a).2.choose_spec.2.2.2 u0))))
  have du : δ a.u ∈ B := (Subring.closure_le (t := B.comap δ.toRingHom)).2 (union_subset (image_subset_iff.2 fun q e =>
    (congrArg (· ∈ B) (δ.commutes q)).mpr (c B (t (.inr (.inl rfl))) (fun b => t (.inl (.inl ⟨b, rfl⟩))) q e))
      (range_subset_iff.2 fun l => t (.inl (.inr ⟨l, rfl⟩)))) (core_arithmetic_mem_lem_318 a).1
  exact hS.trans_le (Subring.closure_le.2 (insert_subset (t (.inr (.inl rfl))) (range_subset_iff.2 fun
    | .inl _ => t (.inl (.inl ⟨_, rfl⟩))
    | .inr none => (congrArg (· ∈ B) (show _ = (δ a.u)⁻¹ by field_simp; ring)).mp
        (mul_mem (t (.inr (.inr rfl))) (mul_mem (natCast_mem B N) (pow_mem du k)))
    | .inr (some l) => t (.inl (.inr ⟨l, rfl⟩)))))

end PureShimura.MatrixLinearNs2048.PolynomialRingsNs1828
