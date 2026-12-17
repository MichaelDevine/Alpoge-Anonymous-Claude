import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation89
import Proofs.MvPolynomial.MvpolyPolyMatrixMem9
import Proofs.Derivation.DerivationMvpolyPolyIff3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.Matrix.MatrixPrimeCoprime2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.aux_sym_8648
open Set Function aux_sym_6671.aux_sym_7961.P aux_sym_6671.AuxNs6506
open MvPolynomial (aeval X)
open aux_sym_4702 (aux_sym_4014 aux_sym_6157 AuxNs895 Is)
open Algebra (adjoin)
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {n : ℕ} {x : T.X} {f g : T.R} {ι κ : Type}

scoped instance : Algebra aux_sym_4014 T.F := (ringHomAlgHomDef_26 T).toAlgebra
scoped instance : CharZero T.F := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 T.F).injective
theorem aux_ne_zero_lem_883 (h : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ aux_injective_lem_259).2 h
def aux_sym_5554 (z : T.R) (δ : T.R →ₐ[aux_sym_4014] T.F) : Prop := ∀ j f, T.aux_sym_235 j f → T.φ (δ f) = T.ι f / T.ι z ^ j
theorem aux_sym_1602 (h : T.aux_sym_235 1 g) : ∃ δ, aux_sym_5554 g δ := by
  have e : ∀ j f, T.aux_sym_235 j f → (Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.aux_sym_9676.toRingHom f = T.ι f / T.ι g ^ j := fun j f a =>
    (congrArg (Polynomial.eval₂ _ _) (aux_sym_6157.aux_eq_lem_15515 a)).trans (by rw [Polynomial.eval₂_monomial, inv_pow, div_eq_mul_inv])
  obtain ⟨δ, p⟩ := aux_sym_111 T.φ.injective ((Polynomial.eval₂RingHom T.ι (T.ι g)⁻¹).comp T.aux_sym_9676.toRingHom) fun f => by
    obtain ⟨N, a, b, rfl⟩ := T.aux_sym_8744 f
    rw [map_sum]
    exact sum_mem fun j _ => (T.aux_sym_1453 _).2 ⟨j, _, _, b j, one_mul j ▸ aux_sym_6157.aux_lem_17953 h j, by rw [e j _ (b j), map_pow]⟩
  exact ⟨⟨δ, fun q => T.φ.injective (((p _).trans (e 0 _ (alg_hom_lem_50 q))).trans
    (Eq.trans (by rw [pow_zero, div_one]) (alg_hom_eq_lem_115 q).symm))⟩,
    fun j f a => (p f).trans (e j f a)⟩
theorem aux_sym_2845 (A : Subgroup T.G) (x : T.X) (q : aux_sym_4014) : Val A x (algebraMap aux_sym_4014 T.F q) q :=
  ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, mem_of_subgroup_lem_17, alg_hom_lem_50 _, aux_lem_15338, by simp, by
    rw [map_one, mul_one]; exact alg_hom_eq_lem_115 q, by simp⟩
theorem aux_lem_119 {A : Subgroup T.G} {a z} (s : ℂˣ) : Val A x a z → Val A (s • x) a z := fun ⟨j, f, a, g, b, c, d, e, p, q⟩ =>
  ⟨j, f, a, g, b, c, d, (d s x).trans_ne (mul_ne_zero (pow_ne_zero _ s.ne_zero) e), p, by
    rw [complex_iff_lem_18.1 c, complex_iff_lem_18.1 d, ← q, mul_left_comm]⟩
theorem aux_lem_2587 {a z} (h : Val ⊥ x a z) (aux_sym_6713 : g ≠ 0) (e : T.φ a = T.ι f / T.ι g) (p : T.ev x f ≠ 0) : T.ev x g ≠ 0 := by
  obtain ⟨j, f', -, g', -, -, -, q, r, -⟩ := h
  rw [e, div_mul_eq_mul_div, div_eq_iff (aux_ne_zero_lem_883 aux_sym_6713), ← map_mul, ← map_mul] at r
  exact right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (aux_injective_lem_259 r ▸ (map_mul _ _ _).trans_ne (mul_ne_zero p q)))

variable (m) in
def aux_sym_4569 (f g : T.R) : Prop := ∃ k, ∃ q ∈ adjoin aux_sym_4014 (range m.z), g ^ k = f * q
theorem aux_sym_7081 (i : m.κ) : m.z i ∈ adjoin aux_sym_4014 (range m.z) := Algebra.subset_adjoin ⟨i, rfl⟩
theorem aux_sym_4569.aux_decl_100 {s : Finset ι} {f : ι → T.R} (h : ∀ i ∈ s, aux_sym_4569 m (f i) g) : aux_sym_4569 m (∏ i ∈ s, f i) g :=
  Finset.prod_induction f (aux_sym_4569 m · g) (fun _ _ ⟨k, q, a, b⟩ ⟨k', q', a', b'⟩ =>
    ⟨k + k', _, mul_mem a a', by rw [pow_add, b, b', mul_mul_mul_comm]⟩) ⟨0, 1, one_mem _, by simp⟩ h
theorem aux_sym_4569.trans {u : T.R} : aux_sym_4569 m f g → aux_sym_4569 m g u → aux_sym_4569 m f u := fun ⟨k, _, a, b⟩ ⟨k', _, a', b'⟩ =>
  ⟨k' * k, _, mul_mem a (pow_mem a' k), by rw [pow_mul, b', mul_pow, b, mul_assoc]⟩
theorem prod_mem_of_finset_lem_26 {s : Finset ι} {f : ι → T.R} (h : ∀ i, f i ∈ adjoin aux_sym_4014 (range m.z)) {i : ι} (p : i ∈ s) :
    aux_sym_4569 m (f i) (∏ i ∈ s, f i) := by
  classical
  exact ⟨1, _, prod_mem fun i _ => h i, by rw [pow_one, Finset.mul_prod_erase _ _ p]⟩

theorem aux_sym_4076 {D : AuxStruct54} {C : D.AuxNs171} {o : AuxNs895 T D} {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m) (li : AuxNs3532.aux_sym_9993 C o m ε) :
    (∀ c ∈ m.χ, ∃ A ∈ C.𝒯 3, ∀ l ∈ A, aux_sym_4569 m (m.z (ε.symm l)) (m.aux_sym_176 c)) ∧
      ∀ A ∈ C.𝒯 3, ∀ i, ∃ c ∈ m.χ, aux_sym_4569 m (m.aux_sym_176 c) (∏ l ∈ insert i A, m.z (ε.symm l)) := by
  classical
  obtain ⟨a, e, v1, v2, v3⟩ := is.aux_sym_7313
  obtain ⟨-, b, hb⟩ := li
  have rel : ∀ i, m.z i ^ (a + 2) = m.z (e.symm fun _ => ε i) * ∏ j, m.z (ε.symm (e i j)) := fun i => aux_sym_6157.aux_eq_lem_11073 fun x => by
    obtain ⟨s, p⟩ := v1 x
    obtain ⟨t, q⟩ := (o.im.2 _ _).1 (o.sc _ (aux_mem_lem_2199 o x)).1
    have r : ∀ i, T.ev x (m.z i) = t * b * C.θ 3 (o.pr x) (ε i) := fun i => (congrArg (T.ev · _) q).trans (by
      rw [complex_iff_lem_18.1 (m.aux_sym_7014 i), hb _ (aux_mem_lem_2199 o x), pow_one, mul_assoc])
    rw [show AuxNs6498.aux_sym_79 1 (o.pr x) = o.pr x from (congrArg (Matrix.mulVec · _) L.aux_eq_lem_4667).trans (Matrix.one_mulVec _)] at p
    rw [pow_succ, map_mul, map_pow, map_mul, map_prod, p (e.symm _), congrArg₂ (· ^ (a + 1) * ·) (r i) (p i)]
    simp only [r, Equiv.apply_symm_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    ring
  refine ⟨fun c h => ((v3 c).1 h).2.imp fun A h => ⟨h.1, fun l p => ?_⟩, fun A h i => ⟨.single (e.symm fun _ => i) (m.e - A.card) +
    ∑ l ∈ A, .single (e.symm fun _ => l) 1, (v3 _).2 ⟨by
      simp only [map_add, map_sum, Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Nat.sub_add_cancel (v2 A h)],
      A, h, fun l p => ⟨e.symm fun _ => l,
      Finsupp.mem_support_iff.2 (Nat.pos_iff_ne_zero.1 (Nat.add_pos_right _ ?_)), 0, by simp⟩⟩, aux_sym_4569.aux_decl_100 fun k p => ?_⟩⟩
  · obtain ⟨i, q, j, rfl⟩ := h.2 l p
    exact ((prod_mem_of_finset_lem_26 (f := fun j => m.z (ε.symm (e i j))) (fun _ => aux_sym_7081 _) (Finset.mem_univ j)).trans
      ⟨_, _, aux_sym_7081 _, (rel i).trans (mul_comm _ _)⟩).trans (aux_sym_4569.trans ⟨1, _, pow_mem (aux_sym_7081 i) (c i - 1), by
        rw [pow_one, mul_pow_sub_one (Finsupp.mem_support_iff.1 q)]⟩ (prod_mem_of_finset_lem_26 (fun i => pow_mem (aux_sym_7081 i) (c i)) q))
  · rw [Finsupp.finset_sum_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨l, p, by simp⟩
  · obtain ⟨l, q, rfl⟩ : ∃ l ∈ insert i A, k = e.symm fun _ => l := by
      by_contra! z
      rw [Finset.forall_mem_insert] at z
      exact Finsupp.mem_support_iff.1 p (by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne z.1, Finsupp.finset_sum_apply,
          Finset.sum_eq_zero fun l q => Finsupp.single_eq_of_ne (z.2 l q), add_zero])
    exact aux_sym_4569.trans ⟨_, 1, one_mem _, (mul_one _).symm⟩ (aux_sym_4569.trans ⟨_, _, prod_mem fun _ _ => aux_sym_7081 _,
      ε.apply_symm_apply l ▸ rel (ε.symm l)⟩ (prod_mem_of_finset_lem_26 (f := fun l => m.z (ε.symm l)) (fun _ => aux_sym_7081 _) q))
theorem aux_eq_lem_5891 (ε : m.κ ≃ κ) (h : f ∈ adjoin aux_sym_4014 (range m.z)) : ∃ Q : MvPolynomial κ aux_sym_4014, aeval (m.z ∘ ε.symm) Q = f :=
  aux_lem_16176.1 (by rwa [ε.symm.surjective.range_comp])
theorem mvpoly_aeval_eq_lem_2 (ε : m.κ ≃ κ) {j e : ℕ} (a : T.aux_sym_235 j f) (b : T.aux_sym_235 e g) (p : g ∈ adjoin aux_sym_4014 (range m.z)) (h : aux_sym_4569 m f g) :
    ∃ (k d : ℕ) (Q : MvPolynomial κ aux_sym_4014), Q.IsHomogeneous d ∧ f * aeval (m.z ∘ ε.symm) Q = g ^ (k + 1) := by
  obtain ⟨k, q, aux_sym_1323, aux_sym_1492⟩ := h
  obtain ⟨Q, hQ⟩ := aux_eq_lem_5891 ε (mul_mem aux_sym_1323 p)
  have r := fun i => aux_sym_6157.aux_eq_lem_15515 ((congrArg (T.aux_sym_235 i) (MvPolynomial.aeval_rename ε.symm m.z (MvPolynomial.homogeneousComponent i Q))).mp
    (mvpoly_aeval_lem_3 m (MvPolynomial.homogeneousComponent_isHomogeneous i Q).rename_isHomogeneous))
  have := aux_sym_6157.aux_eq_lem_15515 (aux_sym_6157.aux_lem_17953 b (k + 1))
  conv_lhs at this => rw [pow_succ, aux_sym_1492, mul_assoc, ← hQ, map_mul, aux_sym_6157.aux_eq_lem_15515 a, ← Q.sum_homogeneousComponent]
  replace this := congrArg (·.coeff (e * (k + 1))) this
  simp only [map_sum, r, ← Polynomial.C_mul_X_pow_eq_monomial (a := f), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at this
  split_ifs at this
  exacts [⟨k, _, _, MvPolynomial.homogeneousComponent_isHomogeneous _ Q, this⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩,
    ⟨k, 0, 0, MvPolynomial.isHomogeneous_zero _ _ _, by rwa [map_zero]⟩]
theorem mvpoly_aeval_eq_lem_78 (ε : m.κ ≃ κ) [Fintype ι] {u b : ι → T.R} (hu : ∀ j, u j ∈ adjoin aux_sym_4014 (range m.z)) (hb : ∀ j, b j ∈ T.aux_sym_35 m.Γ) {k : ℕ}
    (e : f ^ k = ∑ j, b j * u j) (p : g ∈ adjoin aux_sym_4014 (range m.z)) (h : aux_sym_4569 m f g) (r : ι → ℕ) :
    ∃ (M : ℕ) (c : ι → MvPolynomial κ aux_sym_4014), g ^ M = ∑ j, aeval (m.z ∘ ε.symm) (c j) * u j ^ r j := by
  obtain ⟨l, q, aux_sym_1323, aux_sym_1492⟩ := h
  let I : Ideal (adjoin aux_sym_4014 (range m.z)) := .span (range fun j => ⟨u j, hu j⟩ ^ r j)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_of_pow_mem (I := I) (x := ⟨g, p⟩) (m := l * k) ((congrArg (· ∈ I.radical) (Subtype.ext (by
    simp [pow_mul, aux_sym_1492, mul_pow, e]))).mp (I.radical.mul_mem_right (⟨q, aux_sym_1323⟩ ^ k) (I.radical.sum_mem (t := .univ) fun j _ =>
      I.radical.mul_mem_left ⟨_, (m.full _).1 (hb j)⟩ (b := ⟨u j, hu j⟩) ⟨r j, Ideal.subset_span ⟨j, rfl⟩⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hM
  choose Q hQ using fun j => aux_eq_lem_5891 ε (c j).2
  exact ⟨M, Q, by simpa [hQ] using congrArg Subtype.val hc.symm⟩

variable (a : AuxStruct8 m n) {δ : T.R →ₐ[aux_sym_4014] T.F} (h : aux_sym_5554 (m.z (a.I 0)) δ)
theorem aux_lem_7351 : a.u ∈ Subring.closure (algebraMap aux_sym_4014 T.R '' a.cs ∪ range m.z) ∧
    ∃ c ∈ m.χ, aux_sym_4569 m (m.z (a.I 0)) a.u ∧ aux_sym_4569 m (m.aux_sym_176 c) a.u ∧ (a.u ≠ 0 → m.z (a.I 0) ≠ 0) := by
  obtain ⟨c, p, u, e, s⟩ := a.hu.2
  have z := fun i => Subring.subset_closure (s := algebraMap aux_sym_4014 T.R '' a.cs ∪ range m.z) (.inr ⟨i, rfl⟩)
  have l := (Subring.closure_le (t := (adjoin aux_sym_4014 (range m.z)).toSubring) (s := algebraMap aux_sym_4014 T.R '' a.cs ∪ range m.z)).2 (by
    rintro _ (⟨q, -, rfl⟩ | ⟨i, rfl⟩); exacts [Subalgebra.algebraMap_mem _ q, aux_sym_7081 i])
  have k : m.aux_sym_176 c ∈ _ := prod_mem fun i _ => pow_mem (z i) _
  exact ⟨e ▸ mul_mem (mul_mem (mul_mem (z _) (s (.inr rfl))) k) (s (.inl rfl)), c, p,
    ⟨1, _, l (mul_mem (mul_mem (s (.inr rfl)) k) (s (.inl rfl))), by rw [e]; ring⟩,
    ⟨1, _, l (mul_mem (mul_mem (z (a.I 0)) (s (.inr rfl))) (s (.inl rfl))), by rw [e]; ring⟩, fun h z => h (by simp [e, z])⟩
include h
theorem aux_eq_lem_1785 : a.A = .closure (insert (δ a.u)⁻¹ (algebraMap aux_sym_4014 T.F '' a.cs ∪ range fun i => δ (m.z i))) :=
  SetLike.coe_injective (image_injective.2 T.φ.injective (congrArg (fun S : Subring T.Ω => (S : Set T.Ω)) (a.hA.trans (Eq.trans (by
    simp only [image_insert_eq, image_union, image_image, ← range_comp', map_inv₀, h _ _ a.hu.1, inv_div, fun i => h _ _ (m.aux_sym_7014 i),
      pow_one, show ∀ q, T.φ (algebraMap aux_sym_4014 T.F q) = _ from alg_hom_eq_lem_115]) (T.φ.map_closure _).symm))))
theorem aux_lem_31101 (u0 : a.u ≠ 0) (v : ∀ f ∈ a.A, ∃ z, Val ⊥ x f z) : T.ev x a.u ≠ 0 := by
  rw [aux_eq_lem_1785 a h] at v
  obtain ⟨c, p, q⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  obtain ⟨i, r⟩ := Finsupp.support_nonempty_iff.2 fun z : c = 0 => m.aux_sym_9719.1.ne' ((m.aux_sym_9719.2 c p).symm.trans (by simp [z]))
  exact aux_lem_2587 (v _ (Subring.subset_closure (.inl rfl))).choose_spec u0 (by rw [map_inv₀, h _ _ a.hu.1, inv_div, ← map_pow])
    ((map_pow _ _ _).trans_ne (pow_ne_zero _ (aux_lem_2587 (v _ (Subring.subset_closure (.inr (.inr ⟨i, rfl⟩)))).choose_spec
      ((aux_lem_7351 a).2.choose_spec.2.2.2 u0) (by rw [h _ _ (m.aux_sym_7014 i), pow_one]) (q i r))))
omit h in
def aux_sym_10449 (δ : T.R →ₐ[aux_sym_4014] T.F) (γ : ι → aux_sym_4014) : ι ⊕ Option m.κ → T.F :=
  Sum.elim (algebraMap aux_sym_4014 T.F ∘ γ) fun o => o.elim (δ a.u)⁻¹ fun i => δ (m.z i)
theorem ring1 {O : Type} [CommRing O] (j : O →+* aux_sym_4014) {γ : ι → O} (hγ : Submodule.span ℤ (range γ) = ⊤) {N : ℕ} (aux_sym_3759 : 0 < N)
    (cs : ∀ q ∈ a.cs, ∃ b, j b = N * q) {S : Subring T.F} (hS : S = aux_sym_4990 (aux_sym_10449 a δ (j ∘ γ)) N) :
    (∀ b, algebraMap aux_sym_4014 T.F (j b) ∈ S) ∧ a.A ≤ S ∧ (∀ B : Subring T.F, a.A ≤ B →
      (∀ q, algebraMap aux_sym_4014 T.F q ∈ S → algebraMap aux_sym_4014 T.F q ∈ B) → S ≤ B) ∧ (∀ i, ∀ f ∈ S, a.d i f ∈ S) ∧ ∀ k, a.u ≠ 0 →
        S = .closure (range ((algebraMap aux_sym_4014 T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪ {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹}) := by
  have n0 : (N : T.F) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have w := hS ▸ aux_mem_lem_1670 (aux_sym_10449 a δ (j ∘ γ)) N
  have i := hS ▸ aux_lem_33152 (aux_sym_10449 a δ (j ∘ γ)) N
  have s1 : ∀ b, algebraMap aux_sym_4014 T.F (j b) ∈ S := fun b => (Submodule.span_le
    (p := (S.comap ((algebraMap aux_sym_4014 T.F).comp j)).toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 fun l => w (.inl l)) (hγ.ge trivial)
  have c : ∀ B : Subring T.F, (N : T.F)⁻¹ ∈ B → (∀ b, algebraMap aux_sym_4014 T.F (j b) ∈ B) → ∀ q ∈ a.cs, algebraMap aux_sym_4014 T.F q ∈ B :=
    fun B p r q e => let ⟨b, t⟩ := cs q e
      (congrArg (· ∈ B) (by rw [t, map_mul, map_natCast, inv_mul_cancel_left₀ n0])).mp (mul_mem p (r b))
  have s2 : a.A ≤ S := (aux_eq_lem_1785 a h).trans_le (Subring.closure_le.2 (insert_subset (w (.inr none))
    (union_subset (image_subset_iff.2 (c S i s1)) (range_subset_iff.2 fun l => w (.inr (some l))))))
  have aux_sym_7098 : ∀ B : Subring T.F, a.A ≤ B → (∀ q, algebraMap aux_sym_4014 T.F q ∈ S → algebraMap aux_sym_4014 T.F q ∈ B) → S ≤ B := fun B p q =>
    have e : algebraMap aux_sym_4014 T.F (N : aux_sym_4014)⁻¹ = (N : T.F)⁻¹ := by rw [map_inv₀, map_natCast]
    have r := Subring.closure_le.1 ((aux_eq_lem_1785 a h).ge.trans p)
    hS.trans_le (Subring.closure_le.2 (insert_subset (e ▸ q _ (e.symm ▸ i)) (range_subset_iff.2 fun
      | .inl _ => q _ (s1 _)
      | .inr none => r (.inl rfl)
      | .inr (some l) => r (.inr (.inr ⟨l, rfl⟩)))))
  refine ⟨s1, s2, aux_sym_7098, fun l f p => (aux_sym_7098
    { carrier := {f | f ∈ S ∧ a.d l f ∈ S}
      mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [Derivation.leibniz]; exact add_mem (mul_mem p.1 q.2) (mul_mem q.1 p.2)⟩
      one_mem' := ⟨one_mem _, by simp⟩
      add_mem' := fun p q => ⟨add_mem p.1 q.1, by rw [map_add]; exact add_mem p.2 q.2⟩
      zero_mem' := ⟨zero_mem _, by simp⟩
      neg_mem' := fun p => ⟨neg_mem p.1, by rw [map_neg]; exact neg_mem p.2⟩ } (fun f p => ⟨s2 p, s2 (a.st l f p)⟩)
    (fun q p => ⟨p, by rw [eq_zero_of_derivation_ring_hom_lem_2]; exact zero_mem _⟩) p).2, fun k u0 => le_antisymm ?_ (Subring.closure_le.2 (union_subset
      (union_subset (range_subset_iff.2 s1) (range_subset_iff.2 fun l => w (.inr (some l)))) (insert_subset i (singleton_subset_iff.2
        (by rw [mul_inv, ← inv_pow]; exact mul_mem i (pow_mem (w (.inr none)) _))))))⟩
  have t := Subring.subset_closure (s := range ((algebraMap aux_sym_4014 T.F).comp j) ∪ (range fun i => δ (m.z i)) ∪
    {(N : T.F)⁻¹, (N * δ a.u ^ (k + 1))⁻¹})
  generalize Subring.closure (R := T.F) _ = B at t
  have d0 : δ a.u ≠ 0 := (map_ne_zero T.φ).1 (h _ _ a.hu.1 ▸ div_ne_zero (aux_ne_zero_lem_883 u0)
    (pow_ne_zero _ (aux_ne_zero_lem_883 ((aux_lem_7351 a).2.choose_spec.2.2.2 u0))))
  have du : δ a.u ∈ B := (Subring.closure_le (t := B.comap δ.toRingHom)).2 (union_subset (image_subset_iff.2 fun q e =>
    (congrArg (· ∈ B) (δ.commutes q)).mpr (c B (t (.inr (.inl rfl))) (fun b => t (.inl (.inl ⟨b, rfl⟩))) q e))
      (range_subset_iff.2 fun l => t (.inl (.inr ⟨l, rfl⟩)))) (aux_lem_7351 a).1
  exact hS.trans_le (Subring.closure_le.2 (insert_subset (t (.inr (.inl rfl))) (range_subset_iff.2 fun
    | .inl _ => t (.inl (.inl ⟨_, rfl⟩))
    | .inr none => (congrArg (· ∈ B) (show _ = (δ a.u)⁻¹ by field_simp; ring)).mp
        (mul_mem (t (.inr (.inr rfl))) (mul_mem (natCast_mem B N) (pow_mem du k)))
    | .inr (some l) => t (.inl (.inr ⟨l, rfl⟩)))))

end aux_sym_6671.aux_sym_7961.aux_sym_8648
