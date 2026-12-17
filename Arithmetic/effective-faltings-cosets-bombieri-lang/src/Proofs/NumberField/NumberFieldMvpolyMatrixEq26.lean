import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq6

section

section
open Module
namespace aux_sym_4781.AuxNs6036.AuxNs4048

private theorem finset_sum_eq_lem_10 {R : Type} [Ring R] (T : R) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), T ^ i = (1 + T) * ∑ i ∈ Finset.range k, (T ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      mul_add, ← pow_mul, add_mul 1 T (T ^ _), one_mul, pow_succ' T (2 * k), add_assoc]

private theorem finset_sum_eq_lem_150 {R : Type} [Ring R] (S : R) (k : ℕ) :
    ∃ U V : R, ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = k + 2 * U ∧ (1 + 4 * S) ^ k = 1 + 2 * V := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨U, V, a, b⟩ := ih
    refine ⟨U + V, V + 2 * S + 4 * (V * S), ?_, ?_⟩
    · rw [Finset.sum_range_succ, a, b]
      push_cast
      noncomm_ring
    · rw [pow_succ, b]
      noncomm_ring

theorem finset_sum_eq_lem_146 {R : Type} [Ring R] {k : ℕ} (aux_sym_5270 : k ≠ 0) :
    ∃ v : ℕ, ∀ S : R, ∃ U : R,
    ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = 2 ^ v • (1 + 2 * U) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · obtain ⟨v, h⟩ := ih m (by omega) (by omega)
      refine ⟨v + 1, fun S => ?_⟩
      obtain ⟨U, e⟩ := h (2 * S + 4 * (S * S))
      refine ⟨S + U + 2 * (S * U), ?_⟩
      rw [finset_sum_eq_lem_10, show (1 + 4 * S) ^ 2 = 1 + 4 * (2 * S + 4 * (S * S)) by noncomm_ring, e,
        mul_smul_comm, pow_succ, mul_smul]
      congr 1
      noncomm_ring
    · refine ⟨0, fun S => ?_⟩
      obtain ⟨U, -, a, -⟩ := finset_sum_eq_lem_150 S (2 * m + 1)
      refine ⟨m + U, ?_⟩
      rw [a, pow_zero, one_smul]
      push_cast
      noncomm_ring

theorem aux_eq_lem_6379 {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] (B : ℕ →
    Λ) {k : ℕ} (aux_sym_5270 : k ≠ 0)
    (h : B k = B 0) (T : ∀ j : ℕ, ∃ S : Λ →+ Λ, ∀ i < k, ∃ z,
      B (i + 1) = B i + 4 • S (B i) + 2 ^ j • z) :
    B 1 = B 0 := by
  obtain ⟨v, aux_sym_6589⟩ := finset_sum_eq_lem_146 (R := Module.End ℤ Λ) aux_sym_5270
  have c {a b : Λ} {m : ℕ} (e : 2 ^ m • a = 2 ^ m • b) : a = b :=
    smul_right_injective Λ (pow_ne_zero m (two_ne_zero' ℤ)) (by
      simpa only [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat] using e)
  have aux_sym_3308 (U : Module.End ℤ Λ) (m : ℕ) :
    ∀ D z : Λ, D + 2 • U D = 2 ^ m • z → ∃ w, D = 2 ^ m • w := by
    induction m with
    | zero => exact fun D _ _ => ⟨D, by simp⟩
    | succ m ih =>
      intro D z e
      obtain ⟨D', rfl⟩ : ∃ D', D = 2 • D' :=
        ⟨2 ^ m • z - U D, by rw [smul_sub, ← mul_smul, ← pow_succ', ← e, add_sub_cancel_right]⟩
      obtain ⟨w, rfl⟩ := ih D' z (c (m := 1) (by
        rw [pow_one, smul_add, ← mul_smul 2 (2 ^ m), ← pow_succ', ← e, map_nsmul]))
      exact ⟨w, by rw [← mul_smul, ← pow_succ']⟩
  have key (m : ℕ) : ∃ w, B 1 - B 0 = 2 ^ m • w := by
    obtain ⟨S, hS⟩ := T (v + m)
    obtain ⟨U, hU⟩ := aux_sym_6589 S.toIntLinearMap
    set A : Module.End ℤ Λ := 1 + 4 * S.toIntLinearMap with hA
    have a (x) : A x = x + 4 • S x := by simp [hA]
    have d (i) (l : i < k) : ∃ z, B (i + 1) - B i = (A ^ i) (B 1 - B 0) + 2 ^ (v + m) • z := by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨z, e⟩ := ih (by omega)
        obtain ⟨x, ex⟩ := hS i (by omega)
        obtain ⟨y, aux_sym_5223⟩ := hS (i + 1) l
        rw [← a] at ex aux_sym_5223
        refine ⟨A z + y - x, ?_⟩
        rw [pow_succ', Module.End.mul_apply, smul_sub, smul_add, ← map_nsmul, add_sub, ← add_assoc,
          ← map_add, ← e, map_sub, aux_sym_5223]
        nth_rw 2 [ex]
        abel
    choose! z hz using d
    have s := Finset.sum_range_sub B k
    rw [Finset.sum_congr rfl fun i l => hz i (Finset.mem_range.1 l), Finset.sum_add_distrib,
      ← LinearMap.sum_apply, hU, ← Finset.smul_sum, h, sub_self, pow_add, mul_smul] at s
    refine aux_sym_3308 U m _ (-∑ i ∈ Finset.range k, z i) (c (m := v) ?_)
    rw [smul_neg, smul_neg, eq_neg_iff_add_eq_zero, ← s, LinearMap.smul_apply]
    simp
  let b := Free.chooseBasis ℤ Λ
  refine sub_eq_zero.1 (b.ext_elem fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨w, e⟩ := key (b.repr (B 1 - B 0) i).natAbs
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := 2 ^ (b.repr (B 1 - B 0) i).natAbs)
    ⟨b.repr w i, ?_⟩ ?_
  · conv_lhs => rw [e]
    simp
  · rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self

end aux_sym_4781.AuxNs6036.AuxNs4048

end

namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {V B C G ι : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup C]

theorem aux_eq_lem_9824 [Monoid G] (w : G →* AddMonoid.End C) (ρ : ι →
    V →+ C) (Λ : AddSubgroup V)
    (k : ∀ a, (∀ i, ρ i a = 0) → a ∈ Λ) (t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a')
    (s : ∀ γ, ∀ a ∈ Λ, ∃ a' ∈ Λ, ∀ i, w γ (ρ i a) = ρ i a') :
    ∃ Φ : G →* AddMonoid.End (V ⧸ Λ), ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → Φ γ a = a' := by
  have q : ∀ a b : V, (∀ i, ρ i a = ρ i b) → (a : V ⧸ Λ) = b := fun a b h =>
    QuotientAddGroup.eq_iff_sub_mem.2 (k _ fun i => by rw [map_sub, h, sub_self])
  choose F hF using t
  let f : G → V →+ V ⧸ Λ := fun γ => AddMonoidHom.mk' (fun a => (F γ a : V ⧸ Λ)) fun a b =>
    (q _ (F γ a + F γ b) fun i => by simp only [map_add, ← hF]).trans (QuotientAddGroup.mk_add ..)
  let φ : G → AddMonoid.End (V ⧸ Λ) := fun γ => QuotientAddGroup.lift Λ (f γ) fun a ha => by
    obtain ⟨a', m, e⟩ := s γ a ha
    exact (q (F γ a) a' fun i => by rw [← hF, e]).trans ((QuotientAddGroup.eq_zero_iff _).2 m)
  have h : ∀ γ (a a' : V), (∀ i, w γ (ρ i a) = ρ i a') → φ γ a = a' := fun γ a a' e =>
    q (F γ a) a' fun i => by rw [← hF, e]
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun γ γ' => AddMonoidHom.ext fun y => ?_⟩, h⟩
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact h 1 a a fun i => by rw [map_one]; rfl
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    change φ (γ * γ') a = φ γ (φ γ' a)
    rw [h γ' a _ (hF γ' a), h γ _ _ (hF γ _)]
    exact h _ _ _ fun i => by rw [← hF, ← hF, map_mul]; rfl

theorem eq_zero_of_coprime_lem_3 {c j : ℕ} (hc : c.Coprime 2) {x : C} (p : c • x = 0)
    (q : 2 ^ j • x = 0) : x = 0 := by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right j)
  rw [← one_smul ℤ x, ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, p, q]
  simp

theorem eq_zero_of_coprime_lem_5 (π : V →+ B) (D : B →+ C) {n c k : ℕ} (hc : c.Coprime 2)
    (d : n ∣ c * 2 ^ k)
    (v : ∀ a : V, ∃ b, a = 2 ^ k • b) (h : ∀ (j : ℕ) a, 2 ^ j • π a = 0 → n • D (π a) = 0) (j : ℕ)
    (a : V) (p : 2 ^ j • π a = 0) : D (π a) = 0 := by
  obtain ⟨b, rfl⟩ := v a
  obtain ⟨d, e⟩ := d
  refine eq_zero_of_coprime_lem_3 (j := j) hc ?_ (by rw [← map_nsmul, p, map_zero])
  rw [map_nsmul, map_nsmul, smul_smul, e, mul_comm, mul_smul, h (j + k) b (by
    rw [pow_add, mul_smul, ← map_nsmul π (2 ^ k), p]), smul_zero]

end aux_sym_4781.AuxNs6036.AuxNs4048

section
open aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M L : intermediateFieldDef_80} [NumberField K] [NumberField M] [NumberField L] {A : AuxNs4790 K}
  {e : auxDef_6726 →+* ℂ} {ε : ℚ → auxDef_6726} {g l : ℕ} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ}

theorem subgroup_iff_lem {G C : Type} [Group G] [AddCommGroup C]
    (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne',
    k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q =>
        Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

end

section

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open Filter Topology CategoryTheory AlgebraicGeometry aux_sym_4781.AuxNs6036.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : intermediateFieldDef_80} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {A : AuxNs4790 F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure AuxNs5584 (u : E → AuxNs5425 A σ) : Prop where
  zero : u 0 = 0
  aux_sym_5811 : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).schemeRingHomDef ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).schemeRingHomDef ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z =>
      aux_sym_3936 (u z).schemeRingHomDef V s) 0

theorem of_complex_lem_622 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ AuxNs5425 A σ}
    (h : complex_deriv_aux t u) : AuxNs5584 u :=
  ⟨u.map_zero, fun W s hs => have := (h.aux_sym_5811 W s).1.mem_nhds hs
    ⟨this, (h.aux_sym_5811 W s).2.differentiableAt this⟩⟩

theorem AuxNs5584.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E →
    AuxNs5425 A σ}
    (h : AuxNs5584 u) (L : E' →L[ℂ] E) : AuxNs5584 fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.aux_sym_5811 W s hs).1,
      DifferentiableAt.comp (g := fun z => aux_sym_3936 (u z).schemeRingHomDef W s) 0
        (L.map_zero ▸ (h.aux_sym_5811 W s hs).2)
        L.differentiableAt⟩⟩

section
variable (C : AuxNs4495 A n)

noncomputable def AuxNs4495.aux_sym_167 (l : Fin n) : C.S :=
  algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def AuxNs4495.auxDef_10856 (l : Fin n) : Γ(A.X.left, C.U) :=
  (C.sec (C.aux_sym_167 l)).choose

theorem AuxNs4495.complex_eq_of_ring_hom_lem_23 {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    aux_sym_3936 (Affine.schemeRingHomDef_7 w ≫ Complex.schemeDef_245 C.θ) C.U (C.auxDef_10856 l) = w
      (C.aux_sym_167 l) :=
  ((le_of_scheme_ring_hom_lem_2 C.le w).2 _).trans (congrArg w (C.sec (C.aux_sym_167 l)).choose_spec)

theorem AuxNs4495.aux_eq_lem_117 {R : Type} [CommRing R] [Algebra F R] :
    (1 : Complex.schemeDef_53 F R ⟶ A.X) = Complex.algHomDef_170 ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [Complex.eq_of_alg_hom_lem_6, Category.assoc, ← C.one, MonObj.comp_one]

theorem AuxNs4495.eq_of_ring_hom_complex_lem_26 (σ : F →+* ℂ) :
    (0 : AuxNs5425 A σ).schemeRingHomDef = Affine.schemeRingHomDef_7 (σ.comp C.o.toRingHom) ≫ Complex.schemeDef_245
    C.θ :=
  letI := σ.toAlgebra
  congrArg Complex.schemeDef_245 C.aux_eq_lem_117

theorem AuxNs4495.complex_iff_lem_54 :
    ⊤ ≤ (0 : AuxNs5425 A σ).schemeRingHomDef ⁻¹ᵁ V ↔
    ⊤ ≤ (Affine.schemeRingHomDef_7 C.o.toRingHom ≫ Complex.schemeDef_245 C.θ) ⁻¹ᵁ V := by
  rw [C.eq_of_ring_hom_complex_lem_26]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := ring_hom_ne_zero_of_scheme_lem_2 _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [Affine.eq_of_ring_hom_lem_353, Category.assoc] using (le_of_scheme_ring_hom_lem_2 h σ).1

theorem AuxNs4495.aux_lem_477 {u : E → AuxNs5425 A σ} (h : AuxNs5584 u) :
    ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0,
      (u x).schemeRingHomDef = Affine.schemeRingHomDef_7 (Z x) ≫ Complex.schemeDef_245 C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).schemeRingHomDef ⁻¹ᵁ C.U →
        (u x).schemeRingHomDef = Affine.schemeRingHomDef_7 w ≫ Complex.schemeDef_245 C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).schemeRingHomDef ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ :=
        Affine.ring_hom_eq_of_scheme_lem_10 (Complex.schemeDef_245 C.θ) (u x).schemeRingHomDef (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := Complex.alg_hom_eq_of_ring_hom_lem_5 C.θ (P := (u x).aux_sym_4280) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).schemeRingHomDef ⁻¹ᵁ C.U :=
    h.zero ▸ C.eq_of_ring_hom_complex_lem_26 σ ▸ (le_of_scheme_ring_hom_lem_2 C.le _).1
  have h3 := (h.aux_sym_5811 _ 0 h0).1.mono h2
  refine ⟨Z, Affine.eq_of_ring_hom_lem_413 (Complex.schemeDef_245 C.θ)
    ((h2 0 h0).symm.trans (h.zero ▸ C.eq_of_ring_hom_complex_lem_26 σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.aux_sym_5811 _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (le_of_scheme_ring_hom_lem_2 C.le _).2])

theorem AuxNs4495.complex_deriv_lem_59 {I : Type} [Fintype I]
    (h0 : ⊤ ≤ (Affine.schemeRingHomDef_7 C.o.toRingHom ≫ Complex.schemeDef_245 C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → AuxNs5425 A σ), AuxNs5584 u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => aux_sym_3936 (u z).schemeRingHomDef C.U (C.auxDef_10856 l)) L 0 ∧
        HasFDerivAt (fun z i => aux_sym_3936 (u z).schemeRingHomDef V (t i)) M 0 ∧ ∀ v,
          M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => ring_hom_complex_eq_of_scheme_lem (fun a =>
    mvpoly_alg_hom_of_ring_hom_lem_3 (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := C.aux_lem_477 h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((aux_sym_619 (C.aux_sym_167 l)).hasFDerivAt).congr_of_eventuallyEq
    (aux_sym_2634.mono fun x hx => by simp only [hx, AuxNs4495.complex_eq_of_ring_hom_lem_23]), hasFDerivAt_pi.2 fun i =>
    ((complex_deriv_le_of_scheme_lem _ aux_sym_619 (by
      simpa only [z0, Affine.eq_of_ring_hom_lem_353,
        Category.assoc] using (le_of_scheme_ring_hom_lem_2 h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (aux_sym_2634.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 aux_sym_7014 aux_sym_619, mulVec, dotProduct, AuxNs4495.aux_sym_167]

theorem AuxNs4495.of_ring_hom_complex_lem_76 (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ AuxNs5425 A σ, complex_deriv_aux C.auxDef_10856 u ∧
    DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ AuxNs5425 A σ)
      (L : E →L[ℂ] Fin n → ℂ), AuxNs5584 w → HasFDerivAt (fun z l =>
        aux_sym_3936 (w z).schemeRingHomDef C.U (C.auxDef_10856 l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, aux_sym_5086⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = Complex.algHomDef_170 o ≫ C.θ := aux_sym_5086 ▸ C.aux_eq_lem_117
  obtain ⟨e₀, a1, a2, a3⟩ := mvpoly_alg_hom_eq_lem_49 (n := n) o
  have aux_sym_3389 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have aux_sym_8407 : e₀.symm 0 = o := by rw [← aux_sym_3389, e₀.left_inv a1]
  obtain ⟨e, e1, e2, aux_sym_7858⟩ : ∃ e : OpenPartialHomeomorph (Complex.schemeDef_53 F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (Complex.algHomDef_170 w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = Complex.algHomDef_170 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (Complex.alg_hom_complex_of_scheme_lem C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (Complex.alg_hom_complex_of_scheme_lem C.θ), fun _ =>
        rfl⟩
  have aux_sym_5420 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : Complex.schemeDef_53 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      Complex.algHomDef_170 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (Complex.algHomDef_170 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z aux_sym_5944 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      Complex.alg_hom_complex_ne_zero_of_scheme_lem C.θ h (congrArg Complex.schemeDef_245 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((aux_sym_5944 (g (C.aux_sym_167 l))).div ((aux_sym_5944 f).pow (k (C.aux_sym_167 l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.aux_sym_167 l)))).congr ?_
    filter_upwards [(aux_sym_5944 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : ComplexAnalyticStruct e := ⟨e1, by rw [ho, e2, aux_sym_3389], by
    simp only [aux_sym_7858, Complex.of_alg_hom_complex_lem_16]
    refine aux_sym_5420 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← Complex.of_alg_hom_complex_lem_16, Prod.fst_zero, Prod.snd_zero, aux_sym_8407, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := Complex.complex_compact_lem_2 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := Complex.complex_deriv_ne_zero_lem_2 A
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, ⟨k, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩, u4⟩ := submodule_complex_eq_zero_of_compact_lem_2 hc hd
  have aux_sym_6987 : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [aux_sym_5555]; exact (a3 a).differentiableAt)
      aux_sym_3657.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ Complex.schemeDef_245 (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ Complex.schemeDef_245 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => aux_sym_3936 (Complex.schemeDef_245 (u x).toMul) W s) z :=
          fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := Complex.scheme_alg_hom_eq_lem_4 (u z).toMul
    have aux_sym_5830 : ∀ᶠ x in 𝓝 0, Complex.schemeDef_245 (u (z + x)).toMul = Affine.schemeRingHomDef_7
      (productMap w (e₀.symm (k x))).toRingHom ≫
        Complex.schemeDef_245 ((Complex.algHomDef_170 includeLeft ≫ κ) *
          (Complex.algHomDef_170 includeRight ≫ C.θ)) := aux_sym_5336.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, aux_sym_7858, Complex.of_alg_hom_complex_lem_16]; rfl
    obtain ⟨aux_sym_1323, aux_sym_1492⟩ :=
      complex_deriv_le_of_scheme_lem (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (aux_sym_6987 b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← aux_sym_5830.self_of_nhds, add_zero]; exact hz) s
    have aux_sym_3795 : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(aux_sym_3795.eventually (aux_sym_5830.and aux_sym_1323)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ aux_sym_1492)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((aux_sym_3795.eventually aux_sym_5830).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (aux_sym_3936 · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, aux_sym_8753, aux_sym_10939,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : AuxNs5425 A σ => ⊤ ≤ P.schemeRingHomDef ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.eq_of_ring_hom_complex_lem_26 σ ▸ (le_of_scheme_ring_hom_lem_2 C.le _).1)
  · refine (aux_sym_3657.add_const fun l => o (C.aux_sym_167 l)).congr_of_eventuallyEq ?_
    filter_upwards [aux_sym_5336, (aux_sym_5555 ▸ aux_sym_3657.continuousAt.tendsto :).eventually
      (aux_sym_3389 ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [aux_sym_7858] at h1
    refine (congrArg (fun P => aux_sym_3936 (Complex.schemeDef_245 P) C.U (C.auxDef_10856 l))
      h1).trans ((C.complex_eq_of_ring_hom_lem_23 _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := C.aux_lem_477 hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, aux_sym_7014 x⟩
    have aux_sym_6603 : ∀ᶠ x in 𝓝 0, (w x).aux_sym_4280 = Complex.algHomDef_170 (Z' x) ≫ C.θ :=
      aux_sym_2634.mono fun x hx => Over.OverMorphism.ext hx
    have h_step_14060 : Z' 0 = o := aux_sym_5086 ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (aux_sym_6603.mono fun x hx => hx.symm) ?_
      rw [ho, ← h_step_14060]
      exact ((Complex.alg_hom_complex_lem_10 C.θ).tendsto _).comp
        (Complex.tendsto_nhds_iff_of_alg_hom_lem.2 fun a => (aux_sym_619 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.aux_sym_167 l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [aux_sym_2634, aux_sym_6603] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, AuxNs4495.complex_eq_of_ring_hom_lem_23]
      rfl

end

theorem det_eq_of_matrix_complex_lem_14 {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem submodule_ring_hom_eq_lem {t : Fin (auxDef_14242 A) →
    Γ(A.X.left, V)} {u : (Fin (auxDef_14242 A) → ℂ) →+ AuxNs5425 A σ}
    (h : complex_deriv_aux t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (auxDef_14242 A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (auxDef_14242 A) → ℂ) →+ AuxNs5425 A τ, complex_deriv_aux t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ AuxNs5425 A σ)
      (M : E →L[ℂ] Fin (auxDef_14242 A) → ℂ), AuxNs5584 w → HasFDerivAt (fun z i =>
        aux_sym_3936 (w z).schemeRingHomDef V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := aux_nonempty_lem_96 A
  have h0 := C.complex_iff_lem_54.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.complex_deriv_lem_59 h0 t
  obtain ⟨L, M, l1, aux_sym_1247, aux_sym_2187⟩ := hc σ _ u (of_complex_lem_622 h)
  obtain rfl := h.deriv.unique aux_sym_1247
  obtain ⟨c1, c2⟩ := det_eq_of_matrix_complex_lem_14 aux_sym_2187
  obtain ⟨u₀, -, aux_sym_5555, aux_sym_3657, aux_sym_9236⟩ := C.of_ring_hom_complex_lem_76 σ
  have e := aux_sym_9236 _ u L (of_complex_lem_622 h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((aux_sym_2187 _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (aux_sym_2187 _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (aux_sym_3657.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (aux_sym_2187 v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.of_ring_hom_complex_lem_76 τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, aux_sym_1112, aux_sym_9946⟩ := hc τ _ _ ((of_complex_lem_622 v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l =>
      aux_sym_3936 (v z).schemeRingHomDef C.U (C.auxDef_10856 l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.aux_sym_5811 W s).1.preimage N.continuous,
        (v1.aux_sym_5811 W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.complex_iff_lem_54.2 h0, aux_sym_1112.congr_fderiv (ContinuousLinearMap.ext
        fun x => ?_)⟩
    rw [aux_sym_9946, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, aux_sym_1112, aux_sym_9946⟩ := hc σ _ w hw
    rw [aux_sym_9236 E w L' hw m1, e, hM.unique aux_sym_1112, c2, aux_sym_9946, (inv σ _).1]

end aux_sym_4781.AuxNs6036

end

namespace aux_sym_4781.AuxNs6036

open Filter Topology CategoryTheory AlgebraicGeometry Limits aux_sym_4781.AuxNs6036.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem aux_lem_20305 : auxDef_9572 := fun _ X => by
  obtain ⟨C⟩ := aux_nonempty_lem_96 X
  exact ⟨⟨C.U, C.auxDef_10856, fun σ => (C.of_ring_hom_complex_lem_76 σ).imp fun _ h => h.1⟩⟩

theorem aux_lem_32552 : submoduleRingHomComplexDef_5 :=
  fun _ _ _ _ _ _ h => (submodule_ring_hom_eq_lem h).1

end aux_sym_4781.AuxNs6036

section
open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs6036

open NumberField
variable {K : intermediateFieldDef_80} [NumberField K]

theorem aux_lem_20477 : cardDef_104 := by
  exact aux_lem_31709 aux_lem_20305 aux_lem_32552

end aux_sym_4781.AuxNs6036

end

namespace aux_sym_4781.AuxNs6036

open Filter Topology CategoryTheory AlgebraicGeometry Limits aux_sym_4781.AuxNs6036.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem aux_lem_7620 : ringHomComplexDef_30 :=
  fun _ _ _ _ _ τ _ h => (submodule_ring_hom_eq_lem h).2.1 τ

end aux_sym_4781.AuxNs6036

end
