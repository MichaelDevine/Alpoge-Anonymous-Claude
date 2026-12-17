module
public import Proofs.MvPolynomial.MvpolyDetSubmoduleDefs
public import Proofs.Derivation.DerivationKaehlerPoly

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60.AuxNs299

open MvPolynomial TrivSqZeroExt

variable (k : Type) [Field k] [CharP k 2]

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev aux_sym_4228 : AuxNs1802 k where
  Base := MvPolynomial Unit ℤ
  Red := MvPolynomial Unit k
  AuxStruct121 := Unit
  Func := Unit
  AuxNs781 := Bool
  Frame := Unit
  Coord := Unit
  dim := 1
  order := 0
  aux_sym_10907 := 1
  rank := 1
  red := map (Int.castRingHom k)
  grade := homogeneousSubmodule Unit k
  frame _ := X
  jacobian _ := 1
  fld_1684 := 0
  fld_1201 _ := by rw [map_one]; exact isHomogeneous_one Unit k
  fld_139 := 0
  aux_sym_4039 := 0
  fld_1433 := 0

noncomputable def mvpolyDef_265 : AuxNs1260 ℤ (X : Unit → MvPolynomial Unit ℤ) 1 where
  part := pderiv
  aux_sym_4559 _ _ := by simp
  expand b := by
    induction b using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp_all [add_smul]
    | mul_X a i ha => simp_all [add_smul, smul_smul, mul_comm]

theorem aux_sym_10019 {B R : Type} [CommRing B] [CommRing R] [CharP R 2] (π : B →+* R) :
    (aux_sym_9223 π).AuxNs506 1 := fun z γ => by
  have h : ∀ l j, (aux_sym_9223 π).form l ((aux_sym_3970 π).linearMapDef_2 (z j)) =
      cond l 1 0 * (z j : DualNumber R).snd := fun l j => by
    cases l
    exacts [(zero_mul _).symm, (one_mul _).symm]
  refine (Matrix.det_fin_two _).trans ?_
  simp only [Matrix.of_apply, h]
  ring

noncomputable abbrev aux_decl_200 : AuxNs400 (aux_sym_4228 k) (MvPolynomial Unit k) where
  fld_850 := MvPolynomial Unit ℤ
  Lift := Polynomial (MvPolynomial Unit ℤ)
  Total := DualNumber (MvPolynomial Unit k)
  aux_sym_3970 := aux_sym_3970 (map (Int.castRingHom k))
  coord := AlgHom.id _ _
  alg_hom_fld_30 _ := rfl
  smooth := by
    convert Algebra.instFormallySmoothMvPolynomial (R := ℤ) Unit
    exact Subsingleton.elim _ _
  fld_2353 := inferInstance
  aux_sym_9004 _ := mvpolyDef_265
  aux_sym_9223 := aux_sym_9223 _
  aux_sym_10019 := aux_sym_10019 _

noncomputable def ringHomDef_150 {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (aux_sym_3970 π).AuxStruct202 (aux_sym_3970 π') where
  aux_sym_9295 := φ
  onFun := ringHomDef_3 φ
  matrix := 1
  alg_hom_fld_15 r := by ext <;> simp [algebraMap_eq_inl, ringHomDef_3]
  fld_2804 _ _ _ := trivial
  fld_1696 _ := map_one _
  sum_fld_2 b z := by
    obtain rfl : b = 0 := Subsingleton.elim b 0
    ext <;> simp [aux_sym_3970, aux_eq_lem_14368, ringHomDef_3]

theorem of_ring_hom_lem_2 {B R B' R' : Type} [CommRing B] [CommRing R] [CharP R 2] [CommRing B']
    [CommRing R'] [CharP R' 2] (π : B →+* R) (π' : B' →+* R') (φ : R →+* R') :
    (aux_sym_9223 π).AuxNs178 (aux_sym_9223 π') (ringHomDef_150 π π' φ) 1 1 :=
  ⟨fun _ => by ext <;> simp [aux_sym_9223, ringHomDef_150, ringHomDef_3], fun l ω => by
    cases l <;> simp [aux_sym_9223, ringHomDef_150, ringHomDef_3, aux_sym_2482.AuxStruct202.push]⟩

noncomputable def aux_sym_226 {A : Type} [CommRing A] (V : Type) [CommRing V] (ξ : A →+* V) (τ x : V) :
    MvPolynomial Unit A →+* V := eval₂Hom ξ fun _ => τ * x

theorem eq_of_mvpoly_ring_hom_lem_57 {A V : Type} [CommRing A] [CommRing V] (ξ : MvPolynomial Unit A →+* V)
    (τ : V) {d : ℕ} {a : MvPolynomial Unit A} (ha : a.IsHomogeneous d) :
    aux_sym_226 V (ξ.comp C) τ (ξ (X ())) a = τ ^ d * ξ a := by
  induction ha using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, mul_add]
  | monomial e r he =>
    obtain rfl : e () = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using he
    simp [aux_sym_226, monomial_eq, Finsupp.prod_fintype, mul_pow, mul_left_comm]

def mvpolyPolyDef_16 (d : ℤ) : Set (Polynomial (MvPolynomial Unit ℤ)) :=
  {w | ∃ (m j : ℕ) (b : MvPolynomial Unit ℤ),
    d = m ∧ b.IsHomogeneous m ∧ w = Polynomial.monomial j b}

theorem i_union_mem_of_mvpoly_poly_lem (v : Polynomial (MvPolynomial Unit ℤ)) :
    v ∈ AddSubgroup.closure (⋃ d, mvpolyPolyDef_16 d) := by
  induction v using Polynomial.induction_on' with
  | add a b ha hb => exact add_mem ha hb
  | monomial j b =>
    rw [← sum_homogeneousComponent b, map_sum]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, j, _, rfl, homogeneousComponent_isHomogeneous m b, rfl⟩)

noncomputable def polyDef_166 : (aux_decl_200 k).aux_sym_3970.RingHomAlgHomIUnionStruct where
  fld_600 d := {b : MvPolynomial Unit ℤ | ∃ m : ℕ, d = m ∧ b.IsHomogeneous m}
  degree := mvpolyPolyDef_16
  algebraMap_mem _ b := fun ⟨m, hm, hb⟩ => ⟨m, 0, b, hm, hb, rfl⟩
  i_union_fld_3 := top_unique fun (b : MvPolynomial Unit ℤ) _ => by
    rw [← sum_homogeneousComponent b]
    exact sum_mem fun m _ => AddSubgroup.subset_closure
      (Set.mem_iUnion.2 ⟨m, m, rfl, homogeneousComponent_isHomogeneous m b⟩)
  i_union_fld := top_unique fun v _ => i_union_mem_of_mvpoly_poly_lem v
  fld_2468 _ v _ :=
    AddSubgroup.closure_mono (Set.subset_inter le_rfl fun _ _ => trivial) (i_union_mem_of_mvpoly_poly_lem v)
  twist V _ ξ τ := by
    let h_step_30717 : Polynomial (MvPolynomial Unit ℤ) →+* V := ξ
    refine ⟨Polynomial.eval₂RingHom (aux_sym_226 V ((h_step_30717.comp Polynomial.C).comp C) τ
      (h_step_30717.comp Polynomial.C (X ()))) (h_step_30717 Polynomial.X), ?_⟩
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change Polynomial.eval₂ _ _ _ = _ * h_step_30717 _
    rw [Polynomial.eval₂_monomial, eq_of_mvpoly_ring_hom_lem_57 _ _ hb, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [mul_assoc]

noncomputable def mvpolyAlgHomAevalDef_3 (t : kˣ) : MvPolynomial Unit k →ₐ[k] MvPolynomial Unit k :=
  aeval fun _ => C (t : k) * X ()

omit [CharP k 2] in
theorem eq_of_mvpoly_lem_225 (t : kˣ) {d : ℕ} {a : MvPolynomial Unit k} (ha : a.IsHomogeneous d) :
    mvpolyAlgHomAevalDef_3 k t a = C ((t : k) ^ d) * a := by
  rw [map_pow]
  exact eq_of_mvpoly_ring_hom_lem_57 (RingHom.id (MvPolynomial Unit k)) (C (t : k)) ha

noncomputable def mvpolyPolyMatrixDef_9 (t : kˣ) : (aux_decl_200 k).AuxNs6431 (polyDef_166 k) t where
  toAuxStruct202 := ringHomDef_150 (map (Int.castRingHom k)) (map (Int.castRingHom k))
    (mvpolyAlgHomAevalDef_3 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  alg_hom_fld_27 := mvpolyAlgHomAevalDef_3 k t
  fld_1172 _ _ ha := by rw [eq_of_mvpoly_lem_225 k t ha, smul_eq_C_mul]
  fld_1938 _ := rfl
  fld_2482 := by
    rintro _ _ ⟨m, j, b, rfl, hb, rfl⟩
    change ringHomDef_3 _ (Polynomial.eval₂ _ _ _) = C _ • Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    have h : ringHomDef_3 (mvpolyAlgHomAevalDef_3 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
        DualNumber.eps = DualNumber.eps := by ext1 <;> simp [ringHomDef_3]
    rw [h, ← smul_mul_assoc]
    congr 1
    ext1 <;> simp [ringHomDef_3, algebraMap_eq_inl, eq_of_mvpoly_lem_225 k t (hb.map _)]
  compatible := by
    simpa only [zpow_zero, map_one] using of_ring_hom_lem_2 (map (Int.castRingHom k))
      (map (Int.castRingHom k)) (mvpolyAlgHomAevalDef_3 k t : MvPolynomial Unit k →+* MvPolynomial Unit k)
  det_fld_2 := by
    rw [zpow_zero, map_one]
    exact Matrix.det_one

noncomputable abbrev aux_decl_61 : AuxStruct20 (aux_sym_4228 k) where
  Gen := MvPolynomial Unit k
  Index := Unit
  Loc _ := MvPolynomial Unit k
  gen := aux_decl_200 k
  loc _ := aux_decl_200 k
  res _ :=
    { toAuxStruct202 := ringHomDef_150 (map (Int.castRingHom k)) (map (Int.castRingHom k)) (RingHom.id _)
      onBase := RingHom.id _
      ring_hom_fld_5 := RingHom.id _
      alg_hom_fld_37 _ := rfl
      fld_2688 _ := by ext1 <;> simp [ringHomDef_150, ringHomDef_3]
      fld_1017 _ _ _ := trivial
      alg_hom_fld_11 _ := rfl
      fld_1938 _ := rfl
      fld_2922 := Function.injective_id
      compatible := of_ring_hom_lem_2 _ _ _
      det_fld_2 := Matrix.det_one }
  aux_sym_10295 := Function.injective_id
  aux_sym_7249 z _ := ⟨z, rfl⟩
  fld_2763 _ := by rw [map_one, map_one]; exact isUnit_one
  split _ := of_ring_hom_lem_22 _
  aux_sym_3532 := polyDef_166 k
  alg_hom_fld_2 _ i := ⟨1, rfl, isHomogeneous_X ℤ i⟩
  aux_sym_930 := mvpolyPolyMatrixDef_9 k

theorem of_mvpoly_ring_hom_lem_18 {A : Type} [Field A] (x : MvPolynomial Unit k →+* A) :
    (aux_decl_61 k).AuxNs315 x := by
  refine ⟨(), x, fun _ => rfl, ⟨x.comp ((fstHom k _ _).toRingHom.comp
    (Subalgebra.val ⊤).toRingHom), fun _ => rfl⟩, fun _ => (), ?_⟩
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h₁ : x 1 = 0 := congrFun h true
  simp at h₁

theorem of_mvpoly_ring_hom_lem_12 {A : Type} [CommRing A] (x : MvPolynomial Unit k →+* A) :
    (aux_decl_61 k).AuxNs295 x :=
  ⟨Set.univ, Ideal.span_univ, fun _ _ => ⟨(), (algebraMap A _).comp x, fun _ => rfl⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs60.AuxNs299
