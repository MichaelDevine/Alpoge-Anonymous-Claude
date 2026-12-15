module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2158
open MvPolynomial TensorProduct

private theorem artin_galois_eq_lem_8794 {E B K M n : Type} [Field E] [CommRing B] [Field K] [Field M]
    [Algebra E B] [Algebra E K] [Algebra E M] (i : B →ₐ[E] K) (hi : Function.Injective i) (φ : B →ₐ[E] M)
    (β : n → B) : PolynomialRingsNs808 E (fun l => i (β l)) (fun l => φ (β l)) := by
  intro q hq
  rw [MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32] at hq ⊢
  rw [hi (hq.trans (map_zero i).symm), map_zero]

private theorem artin_galois_eq_of_inj_lem_58 {E A K M n n' : Type} [Field E] [CommRing A] [Field K] [Field M]
    [Algebra E A] [Algebra E K] [Algebra E M] (i : A →ₐ[E] K) (hi : Function.Injective i) (φ : A →ₐ[E] M)
    (d : A) (hd : φ d ≠ 0) (w : n → A) (z : n' → A) :
    PolynomialRingsNs808 E (Sum.elim (fun l => i (w l) / i d) fun l => i (z l))
      (Sum.elim (fun l => φ (w l) / φ d) fun l => φ (z l)) := by
  have hd' : i d ≠ 0 := fun h => hd (by rw [hi (h.trans (map_zero i).symm), map_zero])
  let B := Localization.Away d
  have hu : ∀ y : Submonoid.powers d, IsUnit (i y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd')
  have hu' : ∀ y : Submonoid.powers d, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd)
  let abs_mem_lem_250 : B →ₐ[E] K := IsLocalization.liftAlgHom hu
  let h_mem_hyp_1896 : B →ₐ[E] M := IsLocalization.liftAlgHom hu'
  have h_step_hyp_18294 : ∀ a, abs_mem_lem_250 (algebraMap A B a) = i a := fun a => IsLocalization.lift_eq hu a
  have h_step_hyp_34598 : ∀ a, h_mem_hyp_1896 (algebraMap A B a) = φ a := fun a => IsLocalization.lift_eq hu' a
  let mvpoly_poly_det_exists_lem_2 : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  have artin_galois_eq_lem_782 : ∀ {F : Type} [Field F] [Algebra E F] (g : B →ₐ[E] F) (a : A), g (algebraMap A B d) ≠ 0 →
      g (IsLocalization.mk' B a mvpoly_poly_det_exists_lem_2) = g (algebraMap A B a) / g (algebraMap A B d) := by
    intro F _ _ g a h
    refine eq_div_of_mul_eq h ?_
    rw [← map_mul, IsLocalization.mk'_spec]
  have h_inj_hyp_184 : Function.Injective abs_mem_lem_250 := by
    refine (injective_iff_map_eq_zero abs_mem_lem_250).2 fun c hc => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) c
    have h1 := congrArg abs_mem_lem_250 (IsLocalization.mk'_spec B a y)
    rw [map_mul, hc, zero_mul, h_step_hyp_18294] at h1
    rw [hi (h1.symm.trans (map_zero i).symm)]
    exact IsLocalization.mk'_zero y
  have h := artin_galois_eq_lem_8794 abs_mem_lem_250 h_inj_hyp_184 h_mem_hyp_1896
    (Sum.elim (fun l => IsLocalization.mk' B (w l) mvpoly_poly_det_exists_lem_2) fun l => algebraMap A B (z l))
  convert h using 1
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [artin_galois_eq_lem_782 abs_mem_lem_250 _ (by rwa [h_step_hyp_18294]), h_step_hyp_18294, h_step_hyp_18294]
    | inr l => simp only [Sum.elim_inr]; rw [h_step_hyp_18294]
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [artin_galois_eq_lem_782 h_mem_hyp_1896 _ (by rwa [h_step_hyp_34598]), h_step_hyp_34598, h_step_hyp_34598]
    | inr l => simp only [Sum.elim_inr]; rw [h_step_hyp_34598]

private theorem mvpoly_poly_inj_prop_lem_20 {E C L K₂ n : Type} [Field E] [Field C] [Field L] [Field K₂]
    [Algebra E C] [Algebra E L] [Algebra E K₂] (i : C →ₐ[E] K₂) (i' : L →ₐ[E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) (a : n → C) (a' : n → L) :
    Function.Injective (Algebra.TensorProduct.productMap
      (i.comp (aeval a : MvPolynomial n E →ₐ[E] C).range.val)
      (i'.comp (aeval a' : MvPolynomial n E →ₐ[E] L).range.val)) := by
  set A := (aeval a : MvPolynomial n E →ₐ[E] C).range
  let A' := (aeval a' : MvPolynomial n E →ₐ[E] L).range
  have : Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val) =
      (Algebra.TensorProduct.productMap i i').comp (Algebra.TensorProduct.map A.val A'.val) :=
    Algebra.TensorProduct.ext' fun x y => by simp
  rw [this]
  exact hi.comp (TensorProduct.map_injective_of_flat_flat A.val.toLinearMap A'.val.toLinearMap
    Subtype.val_injective Subtype.val_injective)

private theorem artin_galois_mem_of_mvpoly_poly_lem_90 {E K n : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    (y : n → K) (hy : ∀ l, y l ∈ F) (p : MvPolynomial n E) : aeval y p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact F.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

private theorem polynomial_rings_eq_lem_6208 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : PolynomialRingsNs1216 ρ} {K : Type} [Field K] [Algebra k K] {P : ω.CoreArithmeticNs62 K} {x y : Fin (r + 1) → K} (hx : P.ConvexMeasureNs74 x)
    (hy : P.ConvexMeasureNs74 y) {o : Fin (r + 1)} (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.artin_galois_ne_zero_lem_280 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  rw [hu, one_smul]

private theorem artin_galois_le_lem_2810 {E L m p : Type} [Field E] [Field L] [Algebra E L]
    (v : m → L) (g : p → L) (core_arithmetic_eq_lem_15176 : ∀ j, IsAlgebraic (IntermediateField.adjoin E (Set.range g)) (v j)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Cardinal.mk p := by
  classical
  set F := IntermediateField.adjoin E (Set.range (Sum.elim v g))
  have h_step_hyp_31844 : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inl j, rfl⟩
  have constantH : ∀ j, g j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inr j, rfl⟩
  let v' : m → F := fun j => ⟨v j, h_step_hyp_31844 j⟩
  let g' : p → F := fun j => ⟨g j, constantH j⟩
  set F₀ := IntermediateField.adjoin E (Set.range g')
  have mvpoly_poly_coeff_eq_lem_106 : F₀.map F.val = IntermediateField.adjoin E (Set.range g) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hv' : ∀ j, IsAlgebraic F₀ (v' j) := by
    intro j
    let e : F₀ ≃+* IntermediateField.adjoin E (Set.range g) :=
      ((F₀.equivMap F.val).trans (IntermediateField.equivOfEq mvpoly_poly_coeff_eq_lem_106)).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (F.val : F →+* L) Subtype.val_injective
      (RingHom.ext fun _ => rfl)).1 (core_arithmetic_eq_lem_15176 j)
  have hg' : ∀ j, IsAlgebraic F₀ (g' j) := fun j =>
    isAlgebraic_algebraMap (⟨g' j, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩ : F₀)
  have htop : IntermediateField.adjoin E (Set.range (Sum.elim v' g')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    congr 2
    funext j
    cases j <;> rfl
  haveI : Algebra.IsAlgebraic F₀ F := by
    have hle : (⊤ : IntermediateField E F) ≤ (algebraicClosure F₀ F).restrictScalars E := by
      rw [← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | j, rfl⟩
      · exact mem_algebraicClosure_iff.2 (hv' j)
      · exact mem_algebraicClosure_iff.2 (hg' j)
    exact ⟨fun a => mem_algebraicClosure_iff.1 (hle IntermediateField.mem_top)⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range g')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have hle : IntermediateField.adjoin E (Set.range v) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_step_hyp_31844)
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Algebra.trdeg E F :=
        trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    _ ≤ Cardinal.mk (Set.range g') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range g')
    _ ≤ Cardinal.mk p := Cardinal.mk_range_le

private theorem artin_galois_prop_lem_2816 {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
    (f : L →ₐ[E] L') {s : Set L} {a : L} (h : IsAlgebraic (IntermediateField.adjoin E s) a) {s' : Set L'}
    (hs : f '' s ⊆ s') : IsAlgebraic (IntermediateField.adjoin E s') (f a) := by
  let e : IntermediateField.adjoin E s ≃+* IntermediateField.adjoin E (f '' s) :=
    (((IntermediateField.adjoin E s).equivMap f).trans
      (IntermediateField.equivOfEq (IntermediateField.adjoin_map E s f))).toRingEquiv
  have h1 : IsAlgebraic (IntermediateField.adjoin E (f '' s)) (f a) :=
    (isAlgebraic_ringHom_iff_of_comp_eq e (f : L →+* L') f.toRingHom.injective
      (RingHom.ext fun _ => rfl)).2 h
  exact IsAlgebraic.tower_top_of_subalgebra_le (A := (IntermediateField.adjoin E (f '' s)).toSubalgebra)
    (B := (IntermediateField.adjoin E s').toSubalgebra) (IntermediateField.adjoin.mono E _ _ hs) h1

section ConvexMeasureIndexNs2

variable (S : MatrixLinearNs708) {C L K₂ : Type} [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

private theorem artin_galois_prop_of_inj_lem_14 {K M A : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {P Q : S.G.CoreArithmeticNs62 K} {p q : S.G.CoreArithmeticNs62 M}
    (z z' : Fin (S.r + 1) → A) (hP : P.ConvexMeasureNs74 fun l => i (z l)) (hp : p.ConvexMeasureNs74 fun l => φ (z l))
    (hQ : Q.ConvexMeasureNs74 fun l => i (z' l)) (hq : q.ConvexMeasureNs74 fun l => φ (z' l)) :
    ∃ w : Fin (S.r + 1) → A, (P + Q).ConvexMeasureNs74 (fun l => i (w l)) ∧ (p + q).ConvexMeasureNs74 fun l => φ (w l) := by
  obtain ⟨J, matrix_eq_zero_lem_168, -⟩ := S.convex_measure_eq_of_measurable_lem_46 i hi φ
  exact (matrix_eq_zero_lem_168 _ _).1 (J.add_mem ((matrix_eq_zero_lem_168 P p).2 ⟨z, hP, hp⟩) ((matrix_eq_zero_lem_168 Q q).2 ⟨z', hQ, hq⟩))

private theorem artin_galois_prop_of_inj_lem_12 (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.CoreArithmeticNs62 C}
    {IsNormNormLePred : Fin (S.r + 1) → C} (hκ : κ.ConvexMeasureNs74 IsNormNormLePred) {h_eq_hyp_7248 : Fin (S.r + 1)} (h_step_hyp_49120 : IsNormNormLePred h_eq_hyp_7248 = 1) (δ : S.G.CoreArithmeticNs62 L)
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {X η : S.G.CoreArithmeticNs62 M}
    {x y : Fin (S.r + 1) → M} (hX : X.ConvexMeasureNs74 x) (hxo : x h_eq_hyp_7248 = 1) (hη : η.ConvexMeasureNs74 y) (hyo : y h_eq_hyp_7248 = 1)
    (hκη : κ.Specialises S.E η) (h_step_hyp_53792 : δ.Specialises S.E (X - η)) :
    ∃ x₂ : Fin (S.r + 1) → K₂, (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).ConvexMeasureNs74 x₂ ∧ x₂ h_eq_hyp_7248 = 1 ∧
      PolynomialRingsNs808 S.E (Sum.elim x₂ fun l => i (IsNormNormLePred l)) (Sum.elim x y) := by
  obtain ⟨b', ξ, h_step_hyp_39182, h_step_hyp_12968, h_lt_hyp_698, -, -, hs⟩ := h_step_hyp_53792.convex_measure_exists_lem_112 S.homogeneous
  obtain ⟨h_step_hyp_19734, h_step_hyp_3834⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) IsNormNormLePred y
    ((PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 hκ hη h_step_hyp_49120 hyo).1 hκη)
  obtain ⟨h_step_hyp_41022, h_step_hyp_50470⟩ := MatrixLinearNs2620.mvpoly_poly_eq_lem_324 (E := S.E) ξ h_step_hyp_39182 hs
  let A := (aeval IsNormNormLePred : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_le_hyp_14212 : Function.Injective iR := mvpoly_poly_inj_prop_lem_20 i i' hi IsNormNormLePred ξ
  let h_step_hyp_50160 : A ⊗[S.E] A' →ₐ[S.E] M := Algebra.TensorProduct.productMap h_step_hyp_19734 h_step_hyp_41022
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨IsNormNormLePred l, MvPolynomial.X l, aeval_X IsNormNormLePred l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨ξ l, MvPolynomial.X l, aeval_X ξ l⟩ : A')
  have e1 : ∀ l, iR (z l) = i (IsNormNormLePred l) := fun l => by simp [iR, z]
  have e2 : ∀ l, iR (z' l) = i' (ξ l) := fun l => by simp [iR, z']
  have matrix_linear_eq_lem_9940 : ∀ l, h_step_hyp_50160 (z l) = y l := fun l => by simp [h_step_hyp_50160, z, h_step_hyp_3834]
  have matrix_linear_eq_lem_662 : ∀ l, h_step_hyp_50160 (z' l) = h_step_hyp_39182 l := fun l => by simp [h_step_hyp_50160, z', h_step_hyp_50470]
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).ConvexMeasureNs74 fun l => iR (z l) := by
    simpa only [e1, AlgHom.coe_restrictScalars'] using S.G.polynomial_rings_eq_lem_3870 S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).ConvexMeasureNs74 fun l => iR (z' l) := by
    simpa only [e2, AlgHom.coe_restrictScalars'] using S.G.polynomial_rings_eq_lem_3870 S.homogeneous (i'.restrictScalars S.k) h_step_hyp_12968
  have hp : η.ConvexMeasureNs74 fun l => h_step_hyp_50160 (z l) := by simpa only [matrix_linear_eq_lem_9940] using hη
  have hq : (X - η).ConvexMeasureNs74 fun l => h_step_hyp_50160 (z' l) := by simpa only [matrix_linear_eq_lem_662] using h_lt_hyp_698
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := artin_galois_prop_of_inj_lem_14 S iR h_le_hyp_14212 h_step_hyp_50160 z z' hP hp hQ hq
  rw [add_sub_cancel] at core_arithmetic_exists_lem_718
  obtain ⟨u, -, hxu⟩ := core_arithmetic_exists_lem_718.artin_galois_ne_zero_lem_280 hX
  have hxl : ∀ l, x l = u * h_step_hyp_50160 (w l) := fun l => by rw [hxu]; rfl
  have hu : u * h_step_hyp_50160 (w h_eq_hyp_7248) = 1 := (hxl h_eq_hyp_7248).symm.trans hxo
  have h_le_hyp_3500 : h_step_hyp_50160 (w h_eq_hyp_7248) ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hd : iR (w h_eq_hyp_7248) ≠ 0 := fun h => h_le_hyp_3500 (by rw [h_le_hyp_14212 (h.trans (map_zero iR).symm), map_zero])
  have hspec := artin_galois_eq_of_inj_lem_58 iR h_le_hyp_14212 h_step_hyp_50160 (w h_eq_hyp_7248) h_le_hyp_3500 w z
  have hx' : ∀ l, h_step_hyp_50160 (w l) / h_step_hyp_50160 (w h_eq_hyp_7248) = x l := fun l => by
    rw [hxl, eq_inv_of_mul_eq_one_left hu, div_eq_mul_inv, mul_comm]
  simp only [hx', e1, matrix_linear_eq_lem_9940] at hspec
  refine ⟨fun l => iR (w l) / iR (w h_eq_hyp_7248), ?_, div_self hd, hspec⟩
  have := hw1.smul (inv_ne_zero hd)
  convert this using 1
  funext l
  simp [div_eq_mul_inv, mul_comm]

private theorem artin_galois_prop_of_inj_lem_16 (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.CoreArithmeticNs62 C}
    {IsNormNormLePred : Fin (S.r + 1) → C} (hκ : κ.ConvexMeasureNs74 IsNormNormLePred) {δ : S.G.CoreArithmeticNs62 L} {b : Fin (S.r + 1) → L} (hb : δ.ConvexMeasureNs74 b)
    {h_eq_hyp_7248 : Fin (S.r + 1)} {x₂ : Fin (S.r + 1) → K₂} (h : (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).ConvexMeasureNs74 x₂) (hxo : x₂ h_eq_hyp_7248 = 1) (l : Fin (S.r + 1)) :
    x₂ l ∈ IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (IsNormNormLePred l)) fun l => i' (b l))) := by
  set V := IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (IsNormNormLePred l)) fun l => i' (b l)))
  let A := (aeval IsNormNormLePred : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval b : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_le_hyp_14212 : Function.Injective iR := mvpoly_poly_inj_prop_lem_20 i i' hi IsNormNormLePred b
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨IsNormNormLePred l, MvPolynomial.X l, aeval_X IsNormNormLePred l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨b l, MvPolynomial.X l, aeval_X b l⟩ : A')
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).ConvexMeasureNs74 fun l => iR (z l) := by
    simpa [iR, z] using S.G.polynomial_rings_eq_lem_3870 S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).ConvexMeasureNs74 fun l => iR (z' l) := by
    simpa [iR, z'] using S.G.polynomial_rings_eq_lem_3870 S.homogeneous (i'.restrictScalars S.k) hb
  obtain ⟨w, hw, -⟩ := artin_galois_prop_of_inj_lem_14 S iR h_le_hyp_14212 iR z z' hP hP hQ hQ
  have hmem : ∀ c, iR c ∈ V := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem V
    | tmul a a' =>
      obtain ⟨_, p, rfl⟩ := a
      obtain ⟨_, p', rfl⟩ := a'
      simp only [iR, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      show i (aeval IsNormNormLePred p) * i' (aeval b p') ∈ V
      rw [← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32, ← MatrixLinearNs2620.artin_galois_eq_of_mvpoly_poly_lem_32]
      exact mul_mem (artin_galois_mem_of_mvpoly_poly_lem_90 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩) p)
        (artin_galois_mem_of_mvpoly_poly_lem_90 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inr l, rfl⟩) p')
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  obtain ⟨u, -, hxu⟩ := hw.artin_galois_ne_zero_lem_280 h
  have hxl : ∀ l, x₂ l = u * iR (w l) := fun l => by rw [hxu]; rfl
  have hu : u * iR (w h_eq_hyp_7248) = 1 := (hxl h_eq_hyp_7248).symm.trans hxo
  rw [hxl, eq_inv_of_mul_eq_one_left hu]
  exact mul_mem (inv_mem (hmem _)) (hmem _)

end ConvexMeasureIndexNs2

variable (S : MatrixLinearNs708) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem artin_galois_prop_lem_2188 (δ : S.G.CoreArithmeticNs62 L) (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1)))
    (hb : δ.ConvexMeasureNs74 b) (hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l))
    (tensorLiouvilleDef_130 : S.G.CoreArithmeticNs62 Ω) (h_eq_hyp_7248 : Fin (S.r + 1)) (wittSubspaceDef_1026 : Fin (S.r + 1) → Ω) (hx : tensorLiouvilleDef_130.ConvexMeasureNs74 wittSubspaceDef_1026) (hxo : wittSubspaceDef_1026 h_eq_hyp_7248 = 1)
    (T₀ : Finset (Fin (S.r + 1))) (hxi : AlgebraicIndependent S.E fun t : T₀ => wittSubspaceDef_1026 t)
    (κ : S.G.CoreArithmeticNs62 C) (IsNormNormLePred : Fin (S.r + 1) → C) (hκ : κ.ConvexMeasureNs74 IsNormNormLePred) (h_step_hyp_49120 : IsNormNormLePred h_eq_hyp_7248 = 1) (t : Finset (Fin (S.r + 1)))
    (hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (IsNormNormLePred '' ↑(T₀ \ t))) (IsNormNormLePred l))
    (hcard : (T₀ \ t).card + T.card ≤ T₀.card)
    (hδ : δ.Specialises S.E (tensorLiouvilleDef_130 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (X : S.G.CoreArithmeticNs62 M) (x : Fin (S.r + 1) → M) (hX : X.ConvexMeasureNs74 x) (h_step_hyp_9638 : x h_eq_hyp_7248 = 1)
    (η : S.G.CoreArithmeticNs62 M) (y : Fin (S.r + 1) → M) (hκη : κ.Specialises S.E η) (h_step_hyp_53792 : δ.Specialises S.E (X - η))
    (hη : η.ConvexMeasureNs74 y) (hyo : y h_eq_hyp_7248 = 1) :
    PolynomialRingsNs808 S.E (Sum.elim wittSubspaceDef_1026 fun l => algebraMap C Ω (IsNormNormLePred l)) (Sum.elim x y) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := MatrixLinearNs2620.InjStruct32 S.k S.E C L
  set ι := IsScalarTower.toAlgHom S.E C Ω
  have hι : ι.restrictScalars S.k = IsScalarTower.toAlgHom S.k C Ω := AlgHom.ext fun _ => rfl
  have val_fld_4128 := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hκ
  have h_card_le_hyp_96 : κ.Specialises S.E (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) :=
    PolynomialRingsNs1216.CoreArithmeticNs62.artin_galois_prop_of_inj_lem_4 (AlgHom.id S.E C) (fun _ _ h => h) ι IsNormNormLePred (by simpa using hκ)
      (by simpa [← hι] using val_fld_4128)
  obtain ⟨x₂, hx₂, h_step_hyp_1754, hgen⟩ := artin_galois_prop_of_inj_lem_12 S i i' hi hκ h_step_hyp_49120 δ hx hxo val_fld_4128
    (by simp [h_step_hyp_49120]) h_card_le_hyp_96 hδ
  obtain ⟨x₂', hx₂', h_step_hyp_15416, h_step_hyp_46490⟩ := artin_galois_prop_of_inj_lem_12 S i i' hi hκ h_step_hyp_49120 δ hX h_step_hyp_9638 hη hyo hκη h_step_hyp_53792
  obtain rfl := polynomial_rings_eq_lem_6208 hx₂' hx₂ h_step_hyp_15416 h_step_hyp_1754
  set g : (↥(T₀ \ t) ⊕ ↥T) → K₂ := Sum.elim (fun s => i (IsNormNormLePred s)) fun s => i' (b s)
  set F₀ := IntermediateField.adjoin S.E (Set.range g)
  have hV : IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (IsNormNormLePred l)) fun l => i' (b l))) ≤
      (algebraicClosure F₀ K₂).restrictScalars S.E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l | l, rfl⟩
    · refine mem_algebraicClosure_iff.2 (artin_galois_prop_lem_2816 i (hka l) ?_)
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · refine mem_algebraicClosure_iff.2 (artin_galois_prop_lem_2816 i' (hba l) ?_)
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Sum.inr s, rfl⟩
  have core_arithmetic_eq_lem_15176 : ∀ j, IsAlgebraic F₀ ((Sum.elim x₂' fun l => i (IsNormNormLePred l)) j) := by
    rintro (l | l)
    · exact mem_algebraicClosure_iff.1 (hV (artin_galois_prop_of_inj_lem_16 S i i' hi hκ hb hx₂' h_step_hyp_15416 l))
    · exact mem_algebraicClosure_iff.1 (hV (IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩))
  have mvpoly_poly_ideal_exists_lem_42 := artin_galois_le_lem_2810 _ g core_arithmetic_eq_lem_15176
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((T₀.card : ℕ) : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E
      (Set.range (Sum.elim wittSubspaceDef_1026 fun l => algebraMap C Ω (IsNormNormLePred l)))) := by
    set F := IntermediateField.adjoin S.E (Set.range (Sum.elim wittSubspaceDef_1026 fun l => algebraMap C Ω (IsNormNormLePred l)))
    let f : T₀ → F := fun s => ⟨wittSubspaceDef_1026 s, IntermediateField.subset_adjoin S.E _ ⟨Sum.inl s, rfl⟩⟩
    have hf : AlgebraicIndependent S.E f := AlgebraicIndependent.of_comp F.val hxi
    simpa using hf.cardinalMk_le_trdeg
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range (Sum.elim x₂' fun l => i (IsNormNormLePred l)))) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E
        (Set.range (Sum.elim wittSubspaceDef_1026 fun l => algebraMap C Ω (IsNormNormLePred l)))) := by
    refine mvpoly_poly_ideal_exists_lem_42.trans (le_trans ?_ polynomial_rings_le_of_mvpoly_poly_lem_152)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
    exact_mod_cast hcard
  intro q hq
  exact h_step_hyp_46490 q (MatrixLinearNs2620.polynomial_rings_eq_zero_of_mvpoly_poly_lem_162 _ _ hgen ht q hq)

end Corollaries.LogCotangent.ArtinGaloisNs2158
