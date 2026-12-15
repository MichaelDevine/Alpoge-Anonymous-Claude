import Proofs.SchemesCurves.AbelianVarietySchemesCurvesEq

section

section
open Module
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

private theorem sum_mem_lem_168 {R : Type} [Ring R] (T : R) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), T ^ i = (1 + T) * ∑ i ∈ Finset.range k, (T ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      mul_add, ← pow_mul, add_mul 1 T (T ^ _), one_mul, pow_succ' T (2 * k), add_assoc]

private theorem sum_mem_lem_1872 {R : Type} [Ring R] (S : R) (k : ℕ) :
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

theorem sum_mem_lem_1838 {R : Type} [Ring R] {k : ℕ} (linear_recurrence_eq_lem_476 : k ≠ 0) :
    ∃ v : ℕ, ∀ S : R, ∃ U : R,
    ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = 2 ^ v • (1 + 2 * U) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · obtain ⟨v, h⟩ := ih m (by omega) (by omega)
      refine ⟨v + 1, fun S => ?_⟩
      obtain ⟨U, e⟩ := h (2 * S + 4 * (S * S))
      refine ⟨S + U + 2 * (S * U), ?_⟩
      rw [sum_mem_lem_168, show (1 + 4 * S) ^ 2 = 1 + 4 * (2 * S + 4 * (S * S)) by noncomm_ring, e,
        mul_smul_comm, pow_succ, mul_smul]
      congr 1
      noncomm_ring
    · refine ⟨0, fun S => ?_⟩
      obtain ⟨U, -, a, -⟩ := sum_mem_lem_1872 S (2 * m + 1)
      refine ⟨m + U, ?_⟩
      rw [a, pow_zero, one_smul]
      push_cast
      noncomm_ring

theorem schemes_curves_eq_lem_1574 {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] (B : ℕ →
    Λ) {k : ℕ} (linear_recurrence_eq_lem_476 : k ≠ 0)
    (h : B k = B 0) (T : ∀ j : ℕ, ∃ S : Λ →+ Λ, ∀ i < k, ∃ z,
      B (i + 1) = B i + 4 • S (B i) + 2 ^ j • z) :
    B 1 = B 0 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := sum_mem_lem_1838 (R := Module.End ℤ Λ) linear_recurrence_eq_lem_476
  have c {a b : Λ} {m : ℕ} (e : 2 ^ m • a = 2 ^ m • b) : a = b :=
    smul_right_injective Λ (pow_ne_zero m (two_ne_zero' ℤ)) (by
      simpa only [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat] using e)
  have val_iff_lem_160 (U : Module.End ℤ Λ) (m : ℕ) :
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
    obtain ⟨U, hU⟩ := core_arithmetic_eq_lem_15176 S.toIntLinearMap
    set A : Module.End ℤ Λ := 1 + 4 * S.toIntLinearMap with hA
    have a (x) : A x = x + 4 • S x := by simp [hA]
    have d (i) (l : i < k) : ∃ z, B (i + 1) - B i = (A ^ i) (B 1 - B 0) + 2 ^ (v + m) • z := by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨z, e⟩ := ih (by omega)
        obtain ⟨x, ex⟩ := hS i (by omega)
        obtain ⟨y, mvpolyPolyMvpolyDef_202⟩ := hS (i + 1) l
        rw [← a] at ex mvpolyPolyMvpolyDef_202
        refine ⟨A z + y - x, ?_⟩
        rw [pow_succ', Module.End.mul_apply, smul_sub, smul_add, ← map_nsmul, add_sub, ← add_assoc,
          ← map_add, ← e, map_sub, mvpolyPolyMvpolyDef_202]
        nth_rw 2 [ex]
        abel
    choose! z hz using d
    have s := Finset.sum_range_sub B k
    rw [Finset.sum_congr rfl fun i l => hz i (Finset.mem_range.1 l), Finset.sum_add_distrib,
      ← LinearMap.sum_apply, hU, ← Finset.smul_sum, h, sub_self, pow_add, mul_smul] at s
    refine val_iff_lem_160 U m _ (-∑ i ∈ Finset.range k, z i) (c (m := v) ?_)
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

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {V B C G ι : Type} [AddCommGroup V] [AddCommGroup B] [AddCommGroup C]

theorem schemes_curves_eq_lem_2436 [Monoid G] (w : G →* AddMonoid.End C) (ρ : ι →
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

theorem schemes_curves_eq_zero_of_coprime_lem {c j : ℕ} (hc : c.Coprime 2) {x : C} (p : c • x = 0)
    (q : 2 ^ j • x = 0) : x = 0 := by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right j)
  rw [← one_smul ℤ x, ← e, add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, p, q]
  simp

theorem schemes_curves_eq_zero_of_coprime_lem_2 (π : V →+ B) (D : B →+ C) {n c k : ℕ} (hc : c.Coprime 2)
    (d : n ∣ c * 2 ^ k)
    (v : ∀ a : V, ∃ b, a = 2 ^ k • b) (h : ∀ (j : ℕ) a, 2 ^ j • π a = 0 → n • D (π a) = 0) (j : ℕ)
    (a : V) (p : 2 ^ j • π a = 0) : D (π a) = 0 := by
  obtain ⟨b, rfl⟩ := v a
  obtain ⟨d, e⟩ := d
  refine schemes_curves_eq_zero_of_coprime_lem (j := j) hc ?_ (by rw [← map_nsmul, p, map_zero])
  rw [map_nsmul, map_nsmul, smul_smul, e, mul_comm, mul_smul, h (j + k) b (by
    rw [pow_add, mul_smul, ← map_nsmul π (2 ^ k), p]), smul_zero]

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

section
open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22
open Matrix Module
noncomputable section
namespace ExplicitBounds.AbelianVariety.AbelianHeightsNs338

variable {K M L : artinGaloisDef_1604} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesPointsNs K}
  {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ → artinGaloisDef_782} {g l : ℕ} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ}

theorem schemes_curves_iff_of_ncard_abs_lem {G C : Type} [Group G] [AddCommGroup C]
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

end ExplicitBounds.AbelianVariety.AbelianHeightsNs338

end

end

end

section

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open Filter Topology CategoryTheory AlgebraicGeometry ExplicitBounds.AbelianVariety.Complex MonObj Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F : artinGaloisDef_1604} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {A : SchemesCurvesPointsNs F} {σ : F →+* ℂ}
  {V : A.X.left.Opens}

structure SchemesCurvesNs788 (u : E → SchemesCurvesPointsNs2 A σ) : Prop where
  zero : u 0 = 0
  artin_galois_prop_lem_1672 : ∀ (V : A.X.left.Opens) (s : Γ(A.X.left, V)), ⊤ ≤ (u 0).schemesCurvesDef ⁻¹ᵁ V →
    (∀ᶠ z in 𝓝 0, ⊤ ≤ (u z).schemesCurvesDef ⁻¹ᵁ V) ∧ DifferentiableAt ℂ (fun z =>
      sectionValue (u z).schemesCurvesDef V s) 0

theorem schemes_curves_prop_lem_1098 {I : Type} [Fintype I] {t : I → Γ(A.X.left, V)} {u : (I →
    ℂ) →+ SchemesCurvesPointsNs2 A σ}
    (h : SchemesCurvesStruct122 t u) : SchemesCurvesNs788 u :=
  ⟨u.map_zero, fun W s hs => have := (h.artin_galois_prop_lem_1672 W s).1.mem_nhds hs
    ⟨this, (h.artin_galois_prop_lem_1672 W s).2.differentiableAt this⟩⟩

theorem SchemesCurvesNs788.comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E →
    SchemesCurvesPointsNs2 A σ}
    (h : SchemesCurvesNs788 u) (L : E' →L[ℂ] E) : SchemesCurvesNs788 fun z => u (L z) :=
  ⟨by rw [map_zero, h.zero], fun W s hs => by
    rw [map_zero] at hs
    exact ⟨(L.continuous.tendsto' 0 0 L.map_zero).eventually (h.artin_galois_prop_lem_1672 W s hs).1,
      DifferentiableAt.comp (g := fun z => sectionValue (u z).schemesCurvesDef W s) 0
        (L.map_zero ▸ (h.artin_galois_prop_lem_1672 W s hs).2)
        L.differentiableAt⟩⟩

section
variable (C : SchemesCurvesNs632 A n)

noncomputable def SchemesCurvesNs632.wittSubspaceDef_16 (l : Fin n) : C.S :=
  algebraMap (MvPolynomial (Fin n) F) C.S (.X l)

noncomputable def SchemesCurvesNs632.schemesCurvesDef_676 (l : Fin n) : Γ(A.X.left, C.U) :=
  (C.sec (C.wittSubspaceDef_16 l)).choose

theorem SchemesCurvesNs632.schemes_curves_eq_lem_3948 {R : Type} [CommRing R] (w : C.S →+* R) (l : Fin n) :
    sectionValue (Affine.schemesCurvesDef_170 w ≫ Complex.IsSchemesCurvesExistsPred136 C.θ) C.U (C.schemesCurvesDef_676 l) = w
      (C.wittSubspaceDef_16 l) :=
  ((schemes_curves_le_lem_438 C.le w).2 _).trans (congrArg w (C.sec (C.wittSubspaceDef_16 l)).choose_spec)

theorem SchemesCurvesNs632.exp_norm_eq_lem {R : Type} [CommRing R] [Algebra F R] :
    (1 : Complex.specOver F R ⟶ A.X) = Complex.schemesCurvesDef_564 ((Algebra.ofId F R).comp C.o) ≫ C.θ := by
  rw [Complex.schemes_curves_eq_lem_96, Category.assoc, ← C.one, MonObj.comp_one]

theorem SchemesCurvesNs632.schemes_curves_eq_lem_1054 (σ : F →+* ℂ) :
    (0 : SchemesCurvesPointsNs2 A σ).schemesCurvesDef = Affine.schemesCurvesDef_170 (σ.comp C.o.toRingHom) ≫ Complex.IsSchemesCurvesExistsPred136
    C.θ :=
  letI := σ.toAlgebra
  congrArg Complex.IsSchemesCurvesExistsPred136 C.exp_norm_eq_lem

theorem SchemesCurvesNs632.schemes_curves_iff_lem_172 :
    ⊤ ≤ (0 : SchemesCurvesPointsNs2 A σ).schemesCurvesDef ⁻¹ᵁ V ↔
    ⊤ ≤ (Affine.schemesCurvesDef_170 C.o.toRingHom ≫ Complex.IsSchemesCurvesExistsPred136 C.θ) ⁻¹ᵁ V := by
  rw [C.schemes_curves_eq_lem_1054]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, g, h1, h2⟩ := schemes_curves_ne_zero_lem_150 _ h 0
    exact (h2 F _ ((map_ne_zero σ).1 h1)).1
  · simpa only [Affine.schemes_curves_eq_lem_3210, Category.assoc] using (schemes_curves_le_lem_438 h σ).1

theorem SchemesCurvesNs632.convex_measure_prop_lem_20 {u : E → SchemesCurvesPointsNs2 A σ} (h : SchemesCurvesNs788 u) :
    ∃ Z : E → C.S →+* ℂ,
    Z 0 = σ.comp C.o.toRingHom ∧ (∀ x q, Z x (algebraMap F _ q) = σ q) ∧
    (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) ∧ ∀ᶠ x in 𝓝 0,
      (u x).schemesCurvesDef = Affine.schemesCurvesDef_170 (Z x) ≫ Complex.IsSchemesCurvesExistsPred136 C.θ := by
  let _ := σ.toAlgebra
  have ex : ∀ x, ∃ w : C.S →+* ℂ, (∀ q, w (algebraMap F _ q) = σ q) ∧
      (⊤ ≤ (u x).schemesCurvesDef ⁻¹ᵁ C.U →
        (u x).schemesCurvesDef = Affine.schemesCurvesDef_170 w ≫ Complex.IsSchemesCurvesExistsPred136 C.θ) := fun x => by
    by_cases hx : ⊤ ≤ (u x).schemesCurvesDef ⁻¹ᵁ C.U
    · obtain ⟨w, hw⟩ :=
        Affine.schemes_curves_eq_lem_3568 (Complex.IsSchemesCurvesExistsPred136 C.θ) (u x).schemesCurvesDef (by
        rintro _ ⟨y, rfl⟩
        exact C.mem _ (hx (Set.mem_univ y)))
      obtain ⟨w', -, h2⟩ := Complex.schemes_curves_eq_lem_1650 C.θ (P := (u x).schemesCurvesDef_356) hw
      exact ⟨w, fun q => (h2 _).symm.trans (w'.commutes q), fun _ => hw⟩
    · exact ⟨σ.comp C.o.toRingHom, fun q => congrArg σ (C.o.commutes q), fun h => (hx h).elim⟩
  choose Z h1 h2 using ex
  have h0 : ⊤ ≤ (u 0).schemesCurvesDef ⁻¹ᵁ C.U :=
    h.zero ▸ C.schemes_curves_eq_lem_1054 σ ▸ (schemes_curves_le_lem_438 C.le _).1
  have h3 := (h.artin_galois_prop_lem_1672 _ 0 h0).1.mono h2
  refine ⟨Z, Affine.schemes_curves_eq_lem_3716 (Complex.IsSchemesCurvesExistsPred136 C.θ)
    ((h2 0 h0).symm.trans (h.zero ▸ C.schemes_curves_eq_lem_1054 σ)), h1,
    fun a => ?_, h3⟩
  obtain ⟨s, rfl⟩ := C.sec a
  exact (h.artin_galois_prop_lem_1672 _ s h0).2.congr_of_eventuallyEq (h3.mono fun x hx => by
    simp only [hx, (schemes_curves_le_lem_438 C.le _).2])

theorem SchemesCurvesNs632.det_deriv_exists_lem {I : Type} [Fintype I]
    (h0 : ⊤ ≤ (Affine.schemesCurvesDef_170 C.o.toRingHom ≫ Complex.IsSchemesCurvesExistsPred136 C.θ) ⁻¹ᵁ V)
    (t : I → Γ(A.X.left, V)) : ∃ c : Matrix I (Fin n) F, ∀ (σ : F →+* ℂ) (E : Type)
      [NormedAddCommGroup E] [NormedSpace ℂ E] (u : E → SchemesCurvesPointsNs2 A σ), SchemesCurvesNs788 u →
      ∃ (L : E →L[ℂ] Fin n → ℂ) (M : E →L[ℂ] I → ℂ),
        HasFDerivAt (fun z l => sectionValue (u z).schemesCurvesDef C.U (C.schemesCurvesDef_676 l)) L 0 ∧
        HasFDerivAt (fun z i => sectionValue (u z).schemesCurvesDef V (t i)) M 0 ∧ ∀ v,
          M v = c.map σ *ᵥ L v := by
  choose c hc using fun i => diff_deriv_sum_eq_lem_4 (fun a =>
    mvpoly_poly_eq_lem_2402 (n := n) C.o.toRingHom a 0) _ h0 (t i)
  refine ⟨of c, fun σ E _ _ u h => ?_⟩
  obtain ⟨Z, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := C.convex_measure_prop_lem_20 h
  refine ⟨_, _, hasFDerivAt_pi.2 fun l => ((matrix_linear_ne_zero_lem_38 (C.wittSubspaceDef_16 l)).hasFDerivAt).congr_of_eventuallyEq
    (matrix_linear_mem_lem_616.mono fun x hx => by simp only [hx, SchemesCurvesNs632.schemes_curves_eq_lem_3948]), hasFDerivAt_pi.2 fun i =>
    ((diff_eventually_lem_6 _ matrix_linear_ne_zero_lem_38 (by
      simpa only [z0, Affine.schemes_curves_eq_lem_3210,
        Category.assoc] using (schemes_curves_le_lem_438 h0 σ).1)
      (t i)).2.hasFDerivAt).congr_of_eventuallyEq (matrix_linear_mem_lem_616.mono fun x hx => by simp only [hx]),
    fun v => funext fun i => ?_⟩
  simp [hc i σ E Z z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38, mulVec, dotProduct, SchemesCurvesNs632.wittSubspaceDef_16]

theorem SchemesCurvesNs632.core_arithmetic_exists_lem_1310 (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ SchemesCurvesPointsNs2 A σ, SchemesCurvesStruct122 C.schemesCurvesDef_676 u ∧
    DiscreteTopology u.ker ∧
    Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ SchemesCurvesPointsNs2 A σ)
      (L : E →L[ℂ] Fin n → ℂ), SchemesCurvesNs788 w → HasFDerivAt (fun z l =>
        sectionValue (w z).schemesCurvesDef C.U (C.schemesCurvesDef_676 l)) L 0 →
      ∀ v, w v = u (L v) := by
  let _ := σ.toAlgebra
  obtain ⟨o, sumZmodDef_10⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = Complex.schemesCurvesDef_564 o ≫ C.θ := sumZmodDef_10 ▸ C.exp_norm_eq_lem
  obtain ⟨e₀, a1, a2, a3⟩ := mvpoly_poly_mem_lem_224 (n := n) o
  have matrix_linear_eq_lem_4104 : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have mvpoly_poly_eq_lem_1986 : e₀.symm 0 = o := by rw [← matrix_linear_eq_lem_4104, e₀.left_inv a1]
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ e : OpenPartialHomeomorph (Complex.specOver F ℂ ⟶ A.X) (Fin n → ℂ),
    1 ∈ e.source ∧
      (∀ w, e (Complex.schemesCurvesDef_564 w ≫ C.θ) = e₀ w) ∧ ∀ x,
        e.symm x = Complex.schemesCurvesDef_564 (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (Complex.schemes_curves_eq_lem_2394 C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (Complex.schemes_curves_eq_lem_2394 C.θ), fun _ =>
        rfl⟩
  have matrix_linear_eq_lem_6810 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : Complex.specOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      Complex.schemesCurvesDef_564 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x =>
        e (Complex.schemesCurvesDef_564 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z IsConvexMeasureExistsPred82 h1
    obtain ⟨f, g, k, h0, -, h2⟩ :=
      Complex.schemes_curves_exists_lem_126 C.θ h (congrArg Complex.IsSchemesCurvesExistsPred136 (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l =>
      ((((IsConvexMeasureExistsPred82 (g (C.wittSubspaceDef_16 l))).div ((IsConvexMeasureExistsPred82 f).pow (k (C.wittSubspaceDef_16 l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (C.wittSubspaceDef_16 l)))).congr ?_
    filter_upwards [(IsConvexMeasureExistsPred82 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : SchemesCurvesStruct62 e := ⟨e1, by rw [ho, e2, matrix_linear_eq_lem_4104], by
    simp only [matrix_linear_eq_lem_9940, Complex.schemes_curves_eq_lem_2756]
    refine matrix_linear_eq_lem_6810 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by
        rw [← Complex.schemes_curves_eq_lem_2756, Prod.fst_zero, Prod.snd_zero, mvpoly_poly_eq_lem_1986, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := Complex.schemes_curves_eq_lem_1758 (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := Complex.diff_cont_eq_of_surj_lem A
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩, u4⟩ := submodule_surj_eventually_lem_2 hc hd
  have IsHasSumEqPred : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [linear_recurrence_eq_lem_500]; exact (a3 a).differentiableAt)
      linear_recurrence_eq_lem_320.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ Complex.IsSchemesCurvesExistsPred136 (u z).toMul ⁻¹ᵁ W →
        (∀ᶠ x in 𝓝 z, ⊤ ≤ Complex.IsSchemesCurvesExistsPred136 (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => sectionValue (Complex.IsSchemesCurvesExistsPred136 (u x).toMul) W s) z :=
          fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := Complex.SchemesCurvesStruct254 (u z).toMul
    have matrix_linear_prop_of_mvpoly_poly_lem_276 : ∀ᶠ x in 𝓝 0, Complex.IsSchemesCurvesExistsPred136 (u (z + x)).toMul = Affine.schemesCurvesDef_170
      (productMap w (e₀.symm (k x))).toRingHom ≫
        Complex.IsSchemesCurvesExistsPred136 ((Complex.schemesCurvesDef_564 includeLeft ≫ κ) *
          (Complex.schemesCurvesDef_564 includeRight ≫ C.θ)) := linear_recurrence_eq_lem_486.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, matrix_linear_eq_lem_9940, Complex.schemes_curves_eq_lem_2756]; rfl
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ :=
      diff_eventually_lem_6 (V := W) (Z := fun x =>
      (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (IsHasSumEqPred b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← matrix_linear_prop_of_mvpoly_poly_lem_276.self_of_nhds, add_zero]; exact hz) s
    have MatrixLinearSizeNs : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(MatrixLinearSizeNs.eventually (matrix_linear_prop_of_mvpoly_poly_lem_276.and witt_subspace_eq_lem_336)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ core_arithmetic_exists_lem_182)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((MatrixLinearSizeNs.eventually matrix_linear_prop_of_mvpoly_poly_lem_276).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (sectionValue · W s) hx
  refine ⟨u, ⟨u1, fun W s => ⟨isOpen_iff_mem_nhds.2 fun z hz => (key z W s hz).1,
    fun z hz => (key z W s hz).2.differentiableWithinAt⟩, ?_, ?_⟩, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84,
    fun E _ _ w L hw hL => ?_⟩
  · exact (congrArg (fun P : SchemesCurvesPointsNs2 A σ => ⊤ ≤ P.schemesCurvesDef ⁻¹ᵁ C.U) u.map_zero).mpr
      (C.schemes_curves_eq_lem_1054 σ ▸ (schemes_curves_le_lem_438 C.le _).1)
  · refine (linear_recurrence_eq_lem_320.add_const fun l => o (C.wittSubspaceDef_16 l)).congr_of_eventuallyEq ?_
    filter_upwards [linear_recurrence_eq_lem_486, (linear_recurrence_eq_lem_500 ▸ linear_recurrence_eq_lem_320.continuousAt.tendsto :).eventually
      (matrix_linear_eq_lem_4104 ▸ e₀.eventually_right_inverse' a1)] with x h1 h2
    funext l
    rw [matrix_linear_eq_lem_9940] at h1
    refine (congrArg (fun P => sectionValue (Complex.IsSchemesCurvesExistsPred136 P) C.U (C.schemesCurvesDef_676 l))
      h1).trans ((C.schemes_curves_eq_lem_3948 _ l).trans ?_)
    rw [Pi.add_apply, ← congrFun h2 l, a2]
    exact (sub_add_cancel _ _).symm
  · obtain ⟨Z, z0, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := C.convex_measure_prop_lem_20 hw
    let Z' : E → C.S →ₐ[F] ℂ := fun x => ⟨Z x, matrix_linear_mem_lem_1776 x⟩
    have polynomialRingsDef_754 : ∀ᶠ x in 𝓝 0, (w x).schemesCurvesDef_356 = Complex.schemesCurvesDef_564 (Z' x) ≫ C.θ :=
      matrix_linear_mem_lem_616.mono fun x hx => Over.OverMorphism.ext hx
    have h_step_hyp_15942 : Z' 0 = o := sumZmodDef_10 ▸ AlgHom.coe_ringHom_injective z0
    let _ := NormedSpace.complexToReal (E := E)
    refine u4 E w (L.restrictScalars ℝ) ?_ ?_
    · refine Tendsto.congr' (polynomialRingsDef_754.mono fun x hx => hx.symm) ?_
      rw [ho, ← h_step_hyp_15942]
      exact ((Complex.schemes_curves_eq_of_cont_lem_2 C.θ).tendsto _).comp
        (Complex.tendsto_iff_lem_16.2 fun a => (matrix_linear_ne_zero_lem_38 a).continuousAt)
    · refine ((hL.sub_const fun l => o (C.wittSubspaceDef_16 l)).restrictScalars ℝ).congr_of_eventuallyEq ?_
      filter_upwards [matrix_linear_mem_lem_616, polynomialRingsDef_754] with x h1 h2
      funext l
      refine (congrFun ((congrArg e h2).trans (e2 _)) l).trans ((a2 _ l).trans ?_)
      rw [Pi.sub_apply, h1, SchemesCurvesNs632.schemes_curves_eq_lem_3948]
      rfl

end

theorem det_eq_of_matrix_lem_164 {c : Matrix (Fin n) (Fin n) F} {L : (Fin n → ℂ) →L[ℂ] Fin n → ℂ}
    (h : ∀ v, v = c.map σ *ᵥ L v) : IsUnit c.det ∧ ∀ v, L v = c⁻¹.map σ *ᵥ v := by
  have h1 : IsUnit (c.map σ) := mulVec_surjective_iff_isUnit.1 fun v => ⟨_, (h v).symm⟩
  have h2 : IsUnit c.det := by
    rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero,
      _root_.map_ne_zero] at h1
    exact h1.isUnit
  refine ⟨h2, fun v => ?_⟩
  conv_rhs => rw [h v, mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ h2]
  simp

theorem submodule_exists_lem_40 {t : Fin (schemesCurvesDef_874 A) →
    Γ(A.X.left, V)} {u : (Fin (schemesCurvesDef_874 A) → ℂ) →+ SchemesCurvesPointsNs2 A σ}
    (h : SchemesCurvesStruct122 t u) : (DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin (schemesCurvesDef_874 A) → ℂ)) = ⊤) ∧
    (∀ τ : F →+* ℂ, ∃ v : (Fin (schemesCurvesDef_874 A) → ℂ) →+ SchemesCurvesPointsNs2 A τ, SchemesCurvesStruct122 t v) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (w : E →+ SchemesCurvesPointsNs2 A σ)
      (M : E →L[ℂ] Fin (schemesCurvesDef_874 A) → ℂ), SchemesCurvesNs788 w → HasFDerivAt (fun z i =>
        sectionValue (w z).schemesCurvesDef V (t i)) M 0 →
      ∀ z, w z = u (M z) := by
  obtain ⟨C⟩ := schemes_curves_eq_lem_3434 A
  have h0 := C.schemes_curves_iff_lem_172.1 (u.map_zero ▸ h.mem)
  obtain ⟨c, hc⟩ := C.det_deriv_exists_lem h0 t
  obtain ⟨L, M, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := hc σ _ u (schemes_curves_prop_lem_1098 h)
  obtain rfl := h.deriv.unique sqrtNormIntegralDef
  obtain ⟨c1, c2⟩ := det_eq_of_matrix_lem_164 core_arithmetic_le_lem_1308
  obtain ⟨u₀, -, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := C.core_arithmetic_exists_lem_1310 σ
  have e := linear_recurrence_eq_lem_844 _ u L (schemes_curves_prop_lem_1098 h) l1
  have inv : ∀ (τ : F →+* ℂ) v, c⁻¹.map τ *ᵥ c.map τ *ᵥ v = v ∧ c.map τ *ᵥ c⁻¹.map τ *ᵥ v = v :=
    fun τ v => by
      simp [mulVec_mulVec, ← Matrix.map_mul, nonsing_inv_mul _ c1, mul_nonsing_inv _ c1]
  refine ⟨⟨?_, ?_⟩, fun τ => ?_, fun E _ _ w M hw hM z => ?_⟩
  · exact DiscreteTopology.of_continuous_injective (β := u₀.ker)
      (f := fun x => ⟨L x.1, (e x.1).symm.trans x.2⟩) (by fun_prop)
      fun x y h => Subtype.ext ((core_arithmetic_le_lem_1308 _).trans ((congrArg (c.map σ *ᵥ ·)
        (congrArg Subtype.val h)).trans (core_arithmetic_le_lem_1308 _).symm))
  · refine eq_top_iff.2 fun v _ => ?_
    have := Submodule.mem_map_of_mem (f := ((c.map σ).mulVecLin).restrictScalars ℝ)
      (linear_recurrence_eq_lem_320.ge (Submodule.mem_top (x := L v)))
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ ((congrArg (· ∈ _) (core_arithmetic_le_lem_1308 v)).mpr this)
    rintro _ ⟨x, hx, rfl⟩
    exact (e _).trans ((congrArg u₀ ((c2 _).trans (inv σ x).1)).trans hx)
  · obtain ⟨v, v1, -⟩ := C.core_arithmetic_exists_lem_1310 τ
    let N := LinearMap.toContinuousLinearMap (c⁻¹.map τ).mulVecLin
    obtain ⟨L', M', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := hc τ _ _ ((schemes_curves_prop_lem_1098 v1).comp N)
    have := m1.unique (HasFDerivAt.comp (g := fun z l =>
      sectionValue (v z).schemesCurvesDef C.U (C.schemesCurvesDef_676 l)) 0
      (N.map_zero ▸ v1.deriv) N.hasFDerivAt)
    refine ⟨v.comp N.toLinearMap.toAddMonoidHom,
      v1.surj.comp fun x => ⟨_, (inv τ x).1⟩, fun W s => ⟨(v1.artin_galois_prop_lem_1672 W s).1.preimage N.continuous,
        (v1.artin_galois_prop_lem_1672 W s).2.comp N.differentiable.differentiableOn fun _ hx => hx⟩,
      by rw [map_zero]; exact C.schemes_curves_iff_lem_172.2 h0, log_sum_prod_exists_lem.congr_fderiv (ContinuousLinearMap.ext
        fun x => ?_)⟩
    rw [abelian_heights_eq_lem_2914, this]
    exact (inv τ x).2
  · obtain ⟨L', M', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := hc σ _ w hw
    rw [linear_recurrence_eq_lem_844 E w L' hw m1, e, hM.unique log_sum_prod_exists_lem, c2, abelian_heights_eq_lem_2914, (inv σ _).1]

end ExplicitBounds.AbelianVariety

end

namespace ExplicitBounds.AbelianVariety

open Filter Topology CategoryTheory AlgebraicGeometry Limits ExplicitBounds.AbelianVariety.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem schemes_curves_eq_lem_2508 : IsSchemesCurvesEqPred288 := fun _ X => by
  obtain ⟨C⟩ := schemes_curves_eq_lem_3434 X
  exact ⟨⟨C.U, C.schemesCurvesDef_676, fun σ => (C.core_arithmetic_exists_lem_1310 σ).imp fun _ h => h.1⟩⟩

theorem schemes_curves_eq_lem_3990 : IsSubmoduleEqPred30 :=
  fun _ _ _ _ _ _ h => (submodule_exists_lem_40 h).1

end ExplicitBounds.AbelianVariety

section
open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.AbelianVariety

open NumberField
variable {K : artinGaloisDef_1604} [NumberField K]

theorem matrix_eq_lem_1900 : IsSurjNeZeroPred2 := by
  exact schemes_curves_prop_lem_1594 schemes_curves_eq_lem_2508 schemes_curves_eq_lem_3990

end ExplicitBounds.AbelianVariety

end

namespace ExplicitBounds.AbelianVariety

open Filter Topology CategoryTheory AlgebraicGeometry Limits ExplicitBounds.AbelianVariety.Complex Matrix
    TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem schemes_curves_eq_lem_928 : IsSchemesCurvesExistsPred82 :=
  fun _ _ _ _ _ τ _ h => (submodule_exists_lem_40 h).2.1 τ

end ExplicitBounds.AbelianVariety

end
