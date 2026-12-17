module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4688
open MvPolynomial TensorProduct

private theorem of_alg_hom_lem_186 {E B K M n : Type} [Field E] [CommRing B] [Field K] [Field M]
    [Algebra E B] [Algebra E K] [Algebra E M] (i : B →ₐ[E] K) (hi : Function.Injective i) (φ : B →ₐ[E] M)
    (β : n → B) : AuxNs2546 E (fun l => i (β l)) (fun l => φ (β l)) := by
  intro q hq
  rw [AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5] at hq ⊢
  rw [hi (hq.trans (map_zero i).symm), map_zero]

private theorem of_alg_hom_lem_214 {E A K M n n' : Type} [Field E] [CommRing A] [Field K] [Field M]
    [Algebra E A] [Algebra E K] [Algebra E M] (i : A →ₐ[E] K) (hi : Function.Injective i) (φ : A →ₐ[E] M)
    (d : A) (hd : φ d ≠ 0) (w : n → A) (z : n' → A) :
    AuxNs2546 E (Sum.elim (fun l => i (w l) / i d) fun l => i (z l))
      (Sum.elim (fun l => φ (w l) / φ d) fun l => φ (z l)) := by
  have hd' : i d ≠ 0 := fun h => hd (by rw [hi (h.trans (map_zero i).symm), map_zero])
  let B := Localization.Away d
  have hu : ∀ y : Submonoid.powers d, IsUnit (i y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd')
  have hu' : ∀ y : Submonoid.powers d, IsUnit (φ y) := by
    rintro ⟨_, n, rfl⟩
    exact isUnit_iff_ne_zero.2 (by rw [map_pow]; exact pow_ne_zero _ hd)
  let aux_sym_6562 : B →ₐ[E] K := IsLocalization.liftAlgHom hu
  let h_step_23937 : B →ₐ[E] M := IsLocalization.liftAlgHom hu'
  have h_step_16162 : ∀ a, aux_sym_6562 (algebraMap A B a) = i a := fun a => IsLocalization.lift_eq hu a
  have h_step_30491 : ∀ a, h_step_23937 (algebraMap A B a) = φ a := fun a => IsLocalization.lift_eq hu' a
  let aux_sym_4684 : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  have aux_sym_1068 : ∀ {F : Type} [Field F] [Algebra E F] (g : B →ₐ[E] F) (a : A), g (algebraMap A B d) ≠ 0 →
      g (IsLocalization.mk' B a aux_sym_4684) = g (algebraMap A B a) / g (algebraMap A B d) := by
    intro F _ _ g a h
    refine eq_div_of_mul_eq h ?_
    rw [← map_mul, IsLocalization.mk'_spec]
  have h_step_31301 : Function.Injective aux_sym_6562 := by
    refine (injective_iff_map_eq_zero aux_sym_6562).2 fun c hc => ?_
    obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d) c
    have h1 := congrArg aux_sym_6562 (IsLocalization.mk'_spec B a y)
    rw [map_mul, hc, zero_mul, h_step_16162] at h1
    rw [hi (h1.symm.trans (map_zero i).symm)]
    exact IsLocalization.mk'_zero y
  have h := of_alg_hom_lem_186 aux_sym_6562 h_step_31301 h_step_23937
    (Sum.elim (fun l => IsLocalization.mk' B (w l) aux_sym_4684) fun l => algebraMap A B (z l))
  convert h using 1
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [aux_sym_1068 aux_sym_6562 _ (by rwa [h_step_16162]), h_step_16162, h_step_16162]
    | inr l => simp only [Sum.elim_inr]; rw [h_step_16162]
  · funext l
    cases l with
    | inl l => simp only [Sum.elim_inl]; rw [aux_sym_1068 h_step_23937 _ (by rwa [h_step_30491]), h_step_30491, h_step_30491]
    | inr l => simp only [Sum.elim_inr]; rw [h_step_30491]

private theorem mvpoly_alg_hom_injective_lem_6 {E C L K₂ n : Type} [Field E] [Field C] [Field L] [Field K₂]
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

private theorem aux_sym_8037 {E K n : Type} [Field E] [Field K] [Algebra E K] (F : IntermediateField E K)
    (y : n → K) (hy : ∀ l, y l ∈ F) (p : MvPolynomial n E) : aeval y p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact F.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

private theorem aux_eq_lem_13837 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} {K : Type} [Field K] [Algebra k K] {P : ω.AuxStruct13 K} {x y : Fin (r + 1) → K} (hx : P.AuxNs346 x)
    (hy : P.AuxNs346 y) {o : Fin (r + 1)} (hxo : x o = 1) (hyo : y o = 1) : x = y := by
  obtain ⟨u, -, rfl⟩ := hx.aux_lem_11091 hy
  have hu : u = 1 := by simpa [hxo] using hyo
  rw [hu, one_smul]

private theorem intermediate_field_le_lem_6 {E L m p : Type} [Field E] [Field L] [Algebra E L]
    (v : m → L) (g : p → L) (aux_sym_6589 : ∀ j, IsAlgebraic (IntermediateField.adjoin E (Set.range g)) (v j)) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Cardinal.mk p := by
  classical
  set F := IntermediateField.adjoin E (Set.range (Sum.elim v g))
  have h_step_28090 : ∀ j, v j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inl j, rfl⟩
  have aux_sym_3576 : ∀ j, g j ∈ F := fun j => IntermediateField.subset_adjoin E _ ⟨Sum.inr j, rfl⟩
  let v' : m → F := fun j => ⟨v j, h_step_28090 j⟩
  let g' : p → F := fun j => ⟨g j, aux_sym_3576 j⟩
  set F₀ := IntermediateField.adjoin E (Set.range g')
  have aux_sym_5060 : F₀.map F.val = IntermediateField.adjoin E (Set.range g) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hv' : ∀ j, IsAlgebraic F₀ (v' j) := by
    intro j
    let e : F₀ ≃+* IntermediateField.adjoin E (Set.range g) :=
      ((F₀.equivMap F.val).trans (IntermediateField.equivOfEq aux_sym_5060)).toRingEquiv
    exact (isAlgebraic_ringHom_iff_of_comp_eq e (F.val : F →+* L) Subtype.val_injective
      (RingHom.ext fun _ => rfl)).1 (aux_sym_6589 j)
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
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h_step_28090)
  calc Algebra.trdeg E (IntermediateField.adjoin E (Set.range v)) ≤ Algebra.trdeg E F :=
        trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
    _ ≤ Cardinal.mk (Set.range g') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range g')
    _ ≤ Cardinal.mk p := Cardinal.mk_range_le

private theorem intermediate_field_of_alg_hom_lem_2 {E L L' : Type} [Field E] [Field L] [Field L'] [Algebra E L] [Algebra E L']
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

section AuxNs4045

variable (S : AuxNs1802) {C L K₂ : Type} [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]

private theorem exists_of_alg_hom_lem_5 {K M A : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] [CommRing A] [Algebra S.E A]
    (i : A →ₐ[S.E] K) (hi : Function.Injective i) (φ : A →ₐ[S.E] M) {P Q : S.G.AuxStruct13 K} {p q : S.G.AuxStruct13 M}
    (z z' : Fin (S.r + 1) → A) (hP : P.AuxNs346 fun l => i (z l)) (hp : p.AuxNs346 fun l => φ (z l))
    (hQ : Q.AuxNs346 fun l => i (z' l)) (hq : q.AuxNs346 fun l => φ (z' l)) :
    ∃ w : Fin (S.r + 1) → A, (P + Q).AuxNs346 (fun l => i (w l)) ∧ (p + q).AuxNs346 fun l => φ (w l) := by
  obtain ⟨J, aux_sym_5952, -⟩ := S.aux_lem_8981 i hi φ
  exact (aux_sym_5952 _ _).1 (J.add_mem ((aux_sym_5952 P p).2 ⟨z, hP, hp⟩) ((aux_sym_5952 Q q).2 ⟨z', hQ, hq⟩))

private theorem eq_of_alg_hom_lem_63 (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.AuxStruct13 C}
    {aux_sym_5653 : Fin (S.r + 1) → C} (hκ : κ.AuxNs346 aux_sym_5653) {h_step_41578 : Fin (S.r + 1)} (h_step_43452 : aux_sym_5653 h_step_41578 = 1) (δ : S.G.AuxStruct13 L)
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] {X η : S.G.AuxStruct13 M}
    {x y : Fin (S.r + 1) → M} (hX : X.AuxNs346 x) (hxo : x h_step_41578 = 1) (hη : η.AuxNs346 y) (hyo : y h_step_41578 = 1)
    (hκη : κ.AuxNs3351 S.E η) (h_step_47612 : δ.AuxNs3351 S.E (X - η)) :
    ∃ x₂ : Fin (S.r + 1) → K₂, (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).AuxNs346 x₂ ∧ x₂ h_step_41578 = 1 ∧
      AuxNs2546 S.E (Sum.elim x₂ fun l => i (aux_sym_5653 l)) (Sum.elim x y) := by
  obtain ⟨b', ξ, h_step_34628, h_step_11440, h_step_17883, -, -, hs⟩ := h_step_47612.aux_lem_7012 S.homogeneous
  obtain ⟨h_step_17476, h_step_3375⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) aux_sym_5653 y
    ((AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 hκ hη h_step_43452 hyo).1 hκη)
  obtain ⟨h_step_36225, h_step_44662⟩ := AuxNs6160.mvpoly_alg_hom_eq_lem_9 (E := S.E) ξ h_step_34628 hs
  let A := (aeval aux_sym_5653 : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_step_51390 : Function.Injective iR := mvpoly_alg_hom_injective_lem_6 i i' hi aux_sym_5653 ξ
  let h_step_44398 : A ⊗[S.E] A' →ₐ[S.E] M := Algebra.TensorProduct.productMap h_step_17476 h_step_36225
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨aux_sym_5653 l, MvPolynomial.X l, aeval_X aux_sym_5653 l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨ξ l, MvPolynomial.X l, aeval_X ξ l⟩ : A')
  have e1 : ∀ l, iR (z l) = i (aux_sym_5653 l) := fun l => by simp [iR, z]
  have e2 : ∀ l, iR (z' l) = i' (ξ l) := fun l => by simp [iR, z']
  have aux_sym_7858 : ∀ l, h_step_44398 (z l) = y l := fun l => by simp [h_step_44398, z, h_step_3375]
  have aux_sym_755 : ∀ l, h_step_44398 (z' l) = h_step_34628 l := fun l => by simp [h_step_44398, z', h_step_44662]
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).AuxNs346 fun l => iR (z l) := by
    simpa only [e1, AlgHom.coe_restrictScalars'] using S.G.aux_lem_17408 S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).AuxNs346 fun l => iR (z' l) := by
    simpa only [e2, AlgHom.coe_restrictScalars'] using S.G.aux_lem_17408 S.homogeneous (i'.restrictScalars S.k) h_step_11440
  have hp : η.AuxNs346 fun l => h_step_44398 (z l) := by simpa only [aux_sym_7858] using hη
  have hq : (X - η).AuxNs346 fun l => h_step_44398 (z' l) := by simpa only [aux_sym_755] using h_step_17883
  obtain ⟨w, hw1, aux_sym_5848⟩ := exists_of_alg_hom_lem_5 S iR h_step_51390 h_step_44398 z z' hP hp hQ hq
  rw [add_sub_cancel] at aux_sym_5848
  obtain ⟨u, -, hxu⟩ := aux_sym_5848.aux_lem_11091 hX
  have hxl : ∀ l, x l = u * h_step_44398 (w l) := fun l => by rw [hxu]; rfl
  have hu : u * h_step_44398 (w h_step_41578) = 1 := (hxl h_step_41578).symm.trans hxo
  have h_step_12727 : h_step_44398 (w h_step_41578) ≠ 0 := right_ne_zero_of_mul_eq_one hu
  have hd : iR (w h_step_41578) ≠ 0 := fun h => h_step_12727 (by rw [h_step_51390 (h.trans (map_zero iR).symm), map_zero])
  have hspec := of_alg_hom_lem_214 iR h_step_51390 h_step_44398 (w h_step_41578) h_step_12727 w z
  have hx' : ∀ l, h_step_44398 (w l) / h_step_44398 (w h_step_41578) = x l := fun l => by
    rw [hxl, eq_inv_of_mul_eq_one_left hu, div_eq_mul_inv, mul_comm]
  simp only [hx', e1, aux_sym_7858] at hspec
  refine ⟨fun l => iR (w l) / iR (w h_step_41578), ?_, div_self hd, hspec⟩
  have := hw1.smul (inv_ne_zero hd)
  convert this using 1
  funext l
  simp [div_eq_mul_inv, mul_comm]

private theorem intermediate_field_mem_of_alg_hom_lem (i : C →ₐ[S.E] K₂) (i' : L →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {κ : S.G.AuxStruct13 C}
    {aux_sym_5653 : Fin (S.r + 1) → C} (hκ : κ.AuxNs346 aux_sym_5653) {δ : S.G.AuxStruct13 L} {b : Fin (S.r + 1) → L} (hb : δ.AuxNs346 b)
    {h_step_41578 : Fin (S.r + 1)} {x₂ : Fin (S.r + 1) → K₂} (h : (S.G.map S.homogeneous (i.restrictScalars S.k) κ +
      S.G.map S.homogeneous (i'.restrictScalars S.k) δ).AuxNs346 x₂) (hxo : x₂ h_step_41578 = 1) (l : Fin (S.r + 1)) :
    x₂ l ∈ IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (aux_sym_5653 l)) fun l => i' (b l))) := by
  set V := IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (aux_sym_5653 l)) fun l => i' (b l)))
  let A := (aeval aux_sym_5653 : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] C).range
  let A' := (aeval b : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L).range
  let iR : A ⊗[S.E] A' →ₐ[S.E] K₂ := Algebra.TensorProduct.productMap (i.comp A.val) (i'.comp A'.val)
  have h_step_51390 : Function.Injective iR := mvpoly_alg_hom_injective_lem_6 i i' hi aux_sym_5653 b
  let z : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (⟨aux_sym_5653 l, MvPolynomial.X l, aeval_X aux_sym_5653 l⟩ : A) ⊗ₜ (1 : A')
  let z' : Fin (S.r + 1) → A ⊗[S.E] A' := fun l => (1 : A) ⊗ₜ (⟨b l, MvPolynomial.X l, aeval_X b l⟩ : A')
  have hP : (S.G.map S.homogeneous (i.restrictScalars S.k) κ).AuxNs346 fun l => iR (z l) := by
    simpa [iR, z] using S.G.aux_lem_17408 S.homogeneous (i.restrictScalars S.k) hκ
  have hQ : (S.G.map S.homogeneous (i'.restrictScalars S.k) δ).AuxNs346 fun l => iR (z' l) := by
    simpa [iR, z'] using S.G.aux_lem_17408 S.homogeneous (i'.restrictScalars S.k) hb
  obtain ⟨w, hw, -⟩ := exists_of_alg_hom_lem_5 S iR h_step_51390 iR z z' hP hP hQ hQ
  have hmem : ∀ c, iR c ∈ V := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem V
    | tmul a a' =>
      obtain ⟨_, p, rfl⟩ := a
      obtain ⟨_, p', rfl⟩ := a'
      simp only [iR, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
      show i (aeval aux_sym_5653 p) * i' (aeval b p') ∈ V
      rw [← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5, ← AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5]
      exact mul_mem (aux_sym_8037 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩) p)
        (aux_sym_8037 V _ (fun l => IntermediateField.subset_adjoin S.E _ ⟨Sum.inr l, rfl⟩) p')
    | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  obtain ⟨u, -, hxu⟩ := hw.aux_lem_11091 h
  have hxl : ∀ l, x₂ l = u * iR (w l) := fun l => by rw [hxu]; rfl
  have hu : u * iR (w h_step_41578) = 1 := (hxl h_step_41578).symm.trans hxo
  rw [hxl, eq_inv_of_mul_eq_one_left hu]
  exact mul_mem (inv_mem (hmem _)) (hmem _)

end AuxNs4045

variable (S : AuxNs1802) {Ω C : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω] [IsScalarTower S.E C Ω]
  [IsScalarTower S.k C Ω] {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem alg_hom_of_intermediate_field_finset_lem (δ : S.G.AuxStruct13 L) (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1)))
    (hb : δ.AuxNs346 b) (hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l))
    (aux_sym_6377 : S.G.AuxStruct13 Ω) (h_step_41578 : Fin (S.r + 1)) (aux_sym_10735 : Fin (S.r + 1) → Ω) (hx : aux_sym_6377.AuxNs346 aux_sym_10735) (hxo : aux_sym_10735 h_step_41578 = 1)
    (T₀ : Finset (Fin (S.r + 1))) (hxi : AlgebraicIndependent S.E fun t : T₀ => aux_sym_10735 t)
    (κ : S.G.AuxStruct13 C) (aux_sym_5653 : Fin (S.r + 1) → C) (hκ : κ.AuxNs346 aux_sym_5653) (h_step_43452 : aux_sym_5653 h_step_41578 = 1) (t : Finset (Fin (S.r + 1)))
    (hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (aux_sym_5653 '' ↑(T₀ \ t))) (aux_sym_5653 l))
    (hcard : (T₀ \ t).card + T.card ≤ T₀.card)
    (hδ : δ.AuxNs3351 S.E (aux_sym_6377 - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ))
    (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (X : S.G.AuxStruct13 M) (x : Fin (S.r + 1) → M) (hX : X.AuxNs346 x) (h_step_8473 : x h_step_41578 = 1)
    (η : S.G.AuxStruct13 M) (y : Fin (S.r + 1) → M) (hκη : κ.AuxNs3351 S.E η) (h_step_47612 : δ.AuxNs3351 S.E (X - η))
    (hη : η.AuxNs346 y) (hyo : y h_step_41578 = 1) :
    AuxNs2546 S.E (Sum.elim aux_sym_10735 fun l => algebraMap C Ω (aux_sym_5653 l)) (Sum.elim x y) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := AuxNs6160.alg_hom_exists_lem_8 S.k S.E C L
  set ι := IsScalarTower.toAlgHom S.E C Ω
  have hι : ι.restrictScalars S.k = IsScalarTower.toAlgHom S.k C Ω := AlgHom.ext fun _ => rfl
  have aux_sym_6897 := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hκ
  have h_step_13970 : κ.AuxNs3351 S.E (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) :=
    AuxNs3590.AuxStruct13.aux_sym_1130 (AlgHom.id S.E C) (fun _ _ h => h) ι aux_sym_5653 (by simpa using hκ)
      (by simpa [← hι] using aux_sym_6897)
  obtain ⟨x₂, hx₂, h_step_1524, hgen⟩ := eq_of_alg_hom_lem_63 S i i' hi hκ h_step_43452 δ hx hxo aux_sym_6897
    (by simp [h_step_43452]) h_step_13970 hδ
  obtain ⟨x₂', hx₂', h_step_13618, h_step_41060⟩ := eq_of_alg_hom_lem_63 S i i' hi hκ h_step_43452 δ hX h_step_8473 hη hyo hκη h_step_47612
  obtain rfl := aux_eq_lem_13837 hx₂' hx₂ h_step_13618 h_step_1524
  set g : (↥(T₀ \ t) ⊕ ↥T) → K₂ := Sum.elim (fun s => i (aux_sym_5653 s)) fun s => i' (b s)
  set F₀ := IntermediateField.adjoin S.E (Set.range g)
  have hV : IntermediateField.adjoin S.E (Set.range (Sum.elim (fun l => i (aux_sym_5653 l)) fun l => i' (b l))) ≤
      (algebraicClosure F₀ K₂).restrictScalars S.E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l | l, rfl⟩
    · refine mem_algebraicClosure_iff.2 (intermediate_field_of_alg_hom_lem_2 i (hka l) ?_)
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨Sum.inl ⟨s, hs⟩, rfl⟩
    · refine mem_algebraicClosure_iff.2 (intermediate_field_of_alg_hom_lem_2 i' (hba l) ?_)
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨Sum.inr s, rfl⟩
  have aux_sym_6589 : ∀ j, IsAlgebraic F₀ ((Sum.elim x₂' fun l => i (aux_sym_5653 l)) j) := by
    rintro (l | l)
    · exact mem_algebraicClosure_iff.1 (hV (intermediate_field_mem_of_alg_hom_lem S i i' hi hκ hb hx₂' h_step_13618 l))
    · exact mem_algebraicClosure_iff.1 (hV (IntermediateField.subset_adjoin S.E _ ⟨Sum.inl l, rfl⟩))
  have aux_sym_10764 := intermediate_field_le_lem_6 _ g aux_sym_6589
  have aux_sym_8976 : ((T₀.card : ℕ) : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E
      (Set.range (Sum.elim aux_sym_10735 fun l => algebraMap C Ω (aux_sym_5653 l)))) := by
    set F := IntermediateField.adjoin S.E (Set.range (Sum.elim aux_sym_10735 fun l => algebraMap C Ω (aux_sym_5653 l)))
    let f : T₀ → F := fun s => ⟨aux_sym_10735 s, IntermediateField.subset_adjoin S.E _ ⟨Sum.inl s, rfl⟩⟩
    have hf : AlgebraicIndependent S.E f := AlgebraicIndependent.of_comp F.val hxi
    simpa using hf.cardinalMk_le_trdeg
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range (Sum.elim x₂' fun l => i (aux_sym_5653 l)))) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E
        (Set.range (Sum.elim aux_sym_10735 fun l => algebraMap C Ω (aux_sym_5653 l)))) := by
    refine aux_sym_10764.trans (le_trans ?_ aux_sym_8976)
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
    exact_mod_cast hcard
  intro q hq
  exact h_step_41060 q (AuxNs6160.aeval_eq_zero_of_intermediate_field_mvpoly_lem _ _ hgen ht q hq)

end AuxNs3019.AuxNs3294.AuxNs4688
