import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

namespace AuxNs2576

section

open CartesianMonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AuxNs6036 k}

abbrev gen (R k : Type) [Field k] [CommRing R] [Algebra R k] : Spec (.of k) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R k))

abbrev auxDef_136 (𝒩 : AuxNs4412 A R) : Over (Spec (.of R)) := Over.mk 𝒩.hom

abbrev aux_sym_347 (k : Type) [Field k] [Algebra R k] (X : Over (Spec (.of R))) : Over (Spec (.of k)) :=
  Over.mk (pullback.snd X.hom (gen R k))

def aux_sym_362 (X : Over (Spec (.of R))) : Over.mk ((aux_sym_347 k X).hom ≫ gen R k) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (𝒩 : AuxNs4412 A R)

def aux_sym_283 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P : Over.mk y ⟶ A.toOver) :
    Over.mk (y ≫ gen R k) ⟶ auxDef_136 𝒩 :=
  Over.homMk (P.left ≫ 𝒩.aux_sym_7162) (by
    have h := Over.w P
    simp only [Over.mk_hom] at h ⊢
    rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, h])

lemma aux_eq_lem_244 {T : Over (Spec (.of k))} {u v : T ⟶ A.toOver}
    (h : u.left ≫ 𝒩.aux_sym_7162 = v.left ≫ 𝒩.aux_sym_7162) : u = v :=
  Over.OverMorphism.ext (𝒩.isPullback.hom_ext h (by rw [Over.w u, Over.w v]))

lemma eq_of_scheme_lem_171 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {P Q : Over.mk y ⟶ A.toOver}
    (h : aux_sym_283 𝒩 P = aux_sym_283 𝒩 Q) : P = Q :=
  aux_eq_lem_244 𝒩 (congrArg CommaMorphism.left h)

def aux_sym_4045 {X : Over (Spec (.of R))} (h : X ⟶ auxDef_136 𝒩) : aux_sym_347 k X ⟶ A.toOver :=
  Over.homMk (𝒩.isPullback.lift (pullback.fst _ _ ≫ h.left) (pullback.snd _ _) (by
    have e := Over.w h
    simp only [Over.mk_hom] at e
    rw [Category.assoc, e]; exact pullback.condition)) (𝒩.isPullback.lift_snd _ _ _)

@[simp] lemma eq_of_scheme_lem_39 {X : Over (Spec (.of R))} (h : X ⟶ auxDef_136 𝒩) :
    (aux_sym_4045 𝒩 h).left ≫ 𝒩.aux_sym_7162 = pullback.fst _ _ ≫ h.left := by
  simp [aux_sym_4045]

lemma eq_of_scheme_lem_77 {X : Over (Spec (.of R))} (h : X ⟶ auxDef_136 𝒩) : aux_sym_283 𝒩 (aux_sym_4045 𝒩 h) = aux_sym_362 X ≫ h := by
  ext; simp [aux_sym_283, aux_sym_362]

variable {𝒩}

lemma aux_lem_361 (hN : 𝒩.schemeAlgHomDef_3) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ auxDef_136 𝒩}
    (h : aux_sym_362 (k := k) X ≫ f = aux_sym_362 X ≫ g) : f = g := by
  have h' : pullback.fst X.hom (gen R k) ≫ f.left = pullback.fst _ _ ≫ g.left :=
    congrArg CommaMorphism.left h
  obtain ⟨F, -, hF⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) (aux_sym_4045 𝒩 f).left (Over.w (aux_sym_4045 𝒩 f))
  apply Over.OverMorphism.ext
  rw [hF f.left ⟨Over.w f, (eq_of_scheme_lem_39 𝒩 f).symm⟩,
    hF g.left ⟨Over.w g, h'.symm.trans (eq_of_scheme_lem_39 𝒩 f).symm⟩]

lemma eq_of_scheme_lem_278 (hN : 𝒩.schemeAlgHomDef_3) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ auxDef_136 𝒩}
    (h : aux_sym_4045 𝒩 f = aux_sym_4045 𝒩 g) : f = g :=
  aux_lem_361 hN (by rw [← eq_of_scheme_lem_77, ← eq_of_scheme_lem_77, h])

lemma eq_of_scheme_lem_389 (hN : 𝒩.schemeAlgHomDef_3) {X : Over (Spec (.of R))} [Smooth X.hom]
    (u : aux_sym_347 k X ⟶ A.toOver) : ∃ f : X ⟶ auxDef_136 𝒩, aux_sym_4045 𝒩 f = u := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) u.left (Over.w u)
  exact ⟨Over.homMk F h1, aux_eq_lem_244 𝒩 (by rw [eq_of_scheme_lem_39]; exact h2)⟩

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AuxNs6036 k}

instance h_step_44944 {S : Scheme.{0}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]; infer_instance

instance h_step_2371 {S : Scheme.{0}} : Smooth (𝟙_ (Over S)).hom := by
  rw [Over.tensorUnit_hom]
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

instance h_step_2290 (𝒩 : AuxNs4412 A R) : Smooth (auxDef_136 𝒩).hom := 𝒩.smooth

variable {𝒩 : AuxNs4412 A R}

lemma eq_of_scheme_lem_345 (hB : AuxNs1289) [law : GrpObj (auxDef_136 𝒩)] (hL : AuxNs3158 𝒩 law)
    {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P Q : Over.mk y ⟶ A.toOver) :
    aux_sym_283 𝒩 (P * Q) = aux_sym_283 𝒩 P * aux_sym_283 𝒩 Q ∧ aux_sym_283 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (Over.mk 𝒩.hom)) Y y (y ≫ gen R k) rfl
  have key : ∀ P : Over.mk y ⟶ A.toOver, B (P ≫ φ.hom.hom) = aux_sym_283 𝒩 P := fun P => by
    apply Over.OverMorphism.ext
    rw [hB]
    exact (Category.assoc _ _ _).trans (congrArg (Over.Hom.left P ≫ ·) hφ)
  refine ⟨?_, ?_⟩
  · rw [← key, ← key, ← key, MonObj.mul_comp, map_mul]
  · rw [← key, MonObj.one_comp, map_one]

lemma aux_eq_lem_402 (hB : AuxNs1289) [law : GrpObj (auxDef_136 𝒩)] (hL : AuxNs3158 𝒩 law) :
    aux_sym_362 (k := k) (auxDef_136 𝒩 ⊗ auxDef_136 𝒩) ≫ μ = aux_sym_283 𝒩 (aux_sym_4045 𝒩 (fst _ _) * aux_sym_4045 𝒩 (snd _ _)) := by
  rw [(eq_of_scheme_lem_345 hB hL _ _).1, eq_of_scheme_lem_77, eq_of_scheme_lem_77, CategoryTheory.Hom.mul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id]

lemma aux_eq_lem_9475 (hN : 𝒩.schemeAlgHomDef_3) (hB : AuxNs1289) (l₁ l₂ : GrpObj (auxDef_136 𝒩))
    (h₁ : AuxNs3158 𝒩 l₁) (h₂ : AuxNs3158 𝒩 l₂) : l₁ = l₂ := by
  apply GrpObj.ext
  apply MonObj.ext
  apply aux_lem_361 (k := k) hN
  rw [aux_eq_lem_402 (law := l₁) hB h₁, aux_eq_lem_402 (law := l₂) hB h₂]

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AuxNs6036 k}
  {𝒩 : AuxNs4412 A R}

def aux_decl_411 {X Z : Over (Spec (.of R))} (h : X ⟶ Z) : aux_sym_347 k X ⟶ aux_sym_347 k Z :=
  Over.homMk (pullback.lift (pullback.fst X.hom (gen R k) ≫ h.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition)) (pullback.lift_snd _ _ _)

lemma eq_of_scheme_lem_427 {X Z : Over (Spec (.of R))} (h : X ⟶ Z) (f : Z ⟶ auxDef_136 𝒩) :
    aux_sym_4045 𝒩 (h ≫ f) = aux_decl_411 h ≫ aux_sym_4045 𝒩 f :=
  aux_eq_lem_244 𝒩 (by
    simp only [aux_decl_411, Over.comp_left, Over.homMk_left, Category.assoc, eq_of_scheme_lem_39]
    rw [pullback.lift_fst_assoc, Category.assoc])

def ext' (hN : 𝒩.schemeAlgHomDef_3) (X : Over (Spec (.of R))) [Smooth X.hom] (u : aux_sym_347 k X ⟶ A.toOver) :
    X ⟶ auxDef_136 𝒩 :=
  (eq_of_scheme_lem_389 hN u).choose

lemma eq_of_scheme_lem_131 (hN : 𝒩.schemeAlgHomDef_3) (X : Over (Spec (.of R))) [Smooth X.hom]
    (u : aux_sym_347 k X ⟶ A.toOver) : aux_sym_4045 𝒩 (ext' hN X u) = u :=
  (eq_of_scheme_lem_389 hN u).choose_spec

def auxDef_5907 (hN : 𝒩.schemeAlgHomDef_3) : 𝟙_ _ ⟶ auxDef_136 𝒩 := ext' hN _ 1

def auxDef_13241 (hN : 𝒩.schemeAlgHomDef_3) : auxDef_136 𝒩 ⊗ auxDef_136 𝒩 ⟶ auxDef_136 𝒩 :=
  ext' hN _ (aux_sym_4045 𝒩 (fst _ _) * aux_sym_4045 𝒩 (snd _ _))

def aux_decl_600 (hN : 𝒩.schemeAlgHomDef_3) : auxDef_136 𝒩 ⟶ auxDef_136 𝒩 := ext' hN _ (aux_sym_4045 𝒩 (𝟙 _))⁻¹

lemma eq_of_scheme_lem_496 (hN : 𝒩.schemeAlgHomDef_3) {X : Over (Spec (.of R))} (h : X ⟶ 𝟙_ _) :
    aux_sym_4045 𝒩 (h ≫ auxDef_5907 hN) = 1 := by
  rw [eq_of_scheme_lem_427, auxDef_5907, eq_of_scheme_lem_131, MonObj.comp_one]

lemma eq_of_scheme_lem_40 (hN : 𝒩.schemeAlgHomDef_3) {X : Over (Spec (.of R))} (h : X ⟶ auxDef_136 𝒩 ⊗ auxDef_136 𝒩) :
    aux_sym_4045 𝒩 (h ≫ auxDef_13241 hN) = aux_sym_4045 𝒩 (h ≫ fst _ _) * aux_sym_4045 𝒩 (h ≫ snd _ _) := by
  rw [eq_of_scheme_lem_427, auxDef_13241, eq_of_scheme_lem_131, MonObj.comp_mul, ← eq_of_scheme_lem_427, ← eq_of_scheme_lem_427]

lemma eq_of_scheme_lem_516 (hN : 𝒩.schemeAlgHomDef_3) {X : Over (Spec (.of R))} (h : X ⟶ auxDef_136 𝒩) :
    aux_sym_4045 𝒩 (h ≫ aux_decl_600 hN) = (aux_sym_4045 𝒩 h)⁻¹ := by
  rw [eq_of_scheme_lem_427, aux_decl_600, eq_of_scheme_lem_131, GrpObj.comp_inv, ← eq_of_scheme_lem_427, Category.comp_id]

abbrev aux_decl_3 (hN : 𝒩.schemeAlgHomDef_3) : GrpObj (auxDef_136 𝒩) where
  one := auxDef_5907 hN
  mul := auxDef_13241 hN
  inv := aux_decl_600 hN
  one_mul := eq_of_scheme_lem_278 hN (by
    rw [eq_of_scheme_lem_40, whiskerRight_fst, whiskerRight_snd, eq_of_scheme_lem_496, _root_.one_mul, leftUnitor_hom])
  mul_one := eq_of_scheme_lem_278 hN (by
    rw [eq_of_scheme_lem_40, whiskerLeft_fst, whiskerLeft_snd, eq_of_scheme_lem_496, _root_.mul_one, rightUnitor_hom])
  mul_assoc := eq_of_scheme_lem_278 hN (by
    rw [eq_of_scheme_lem_40, whiskerRight_fst, whiskerRight_snd, eq_of_scheme_lem_40, ← Category.assoc, eq_of_scheme_lem_40,
      Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      eq_of_scheme_lem_40, associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, _root_.mul_assoc])
  left_inv := eq_of_scheme_lem_278 hN (by
    rw [eq_of_scheme_lem_40, lift_fst, lift_snd, eq_of_scheme_lem_496, ← Category.id_comp (aux_decl_600 hN), eq_of_scheme_lem_516,
      inv_mul_cancel])
  right_inv := eq_of_scheme_lem_278 hN (by
    rw [eq_of_scheme_lem_40, lift_fst, lift_snd, eq_of_scheme_lem_496, ← Category.id_comp (aux_decl_600 hN), eq_of_scheme_lem_516,
      mul_inv_cancel])

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AuxNs6036 k}
  {𝒩 : AuxNs4412 A R}

def aux_decl_406 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) : Over.mk y ⟶ aux_sym_347 k Z :=
  Over.homMk (pullback.lift L.left y (Over.w L)) (pullback.lift_snd _ _ _)

lemma eq_of_scheme_lem_471 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) (f : Z ⟶ auxDef_136 𝒩) : aux_sym_283 𝒩 (aux_decl_406 L ≫ aux_sym_4045 𝒩 f) = L ≫ f := by
  ext
  simp only [aux_sym_283, aux_decl_406, Over.comp_left, Over.homMk_left, Category.assoc, eq_of_scheme_lem_39]
  rw [pullback.lift_fst_assoc]

lemma of_scheme_lem_431 (hN : 𝒩.schemeAlgHomDef_3) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)}
    (P Q : Over.mk y ⟶ A.toOver) : letI := aux_decl_3 hN; aux_sym_283 𝒩 (P * Q) = aux_sym_283 𝒩 P * aux_sym_283 𝒩 Q := by
  let := aux_decl_3 hN
  have hP : aux_decl_406 (lift (aux_sym_283 𝒩 P) (aux_sym_283 𝒩 Q)) ≫ aux_sym_4045 𝒩 (fst _ _) = P :=
    eq_of_scheme_lem_171 𝒩 (by rw [eq_of_scheme_lem_471, lift_fst])
  have hQ : aux_decl_406 (lift (aux_sym_283 𝒩 P) (aux_sym_283 𝒩 Q)) ≫ aux_sym_4045 𝒩 (snd _ _) = Q :=
    eq_of_scheme_lem_171 𝒩 (by rw [eq_of_scheme_lem_471, lift_snd])
  have e : aux_sym_283 𝒩 P * aux_sym_283 𝒩 Q = aux_sym_283 𝒩 (aux_decl_406 (lift (aux_sym_283 𝒩 P) (aux_sym_283 𝒩 Q)) ≫ aux_sym_4045 𝒩 (auxDef_13241 hN)) :=
    (eq_of_scheme_lem_471 _ (auxDef_13241 hN)).symm
  rw [e, auxDef_13241, eq_of_scheme_lem_131, MonObj.comp_mul, hP, hQ]

lemma of_scheme_lem_259 (hN : 𝒩.schemeAlgHomDef_3) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} :
    letI := aux_decl_3 hN; aux_sym_283 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  let := aux_decl_3 hN
  have e : (1 : Over.mk (y ≫ gen R k) ⟶ auxDef_136 𝒩) = aux_sym_283 𝒩 (aux_decl_406 (toUnit _) ≫ aux_sym_4045 𝒩 (auxDef_5907 hN)) :=
    (eq_of_scheme_lem_471 _ (auxDef_5907 hN)).symm
  rw [e, auxDef_5907, eq_of_scheme_lem_131, MonObj.comp_one]

variable (𝒩) in
def aux_sym_5027 [GrpObj (auxDef_136 𝒩)] : A.toOver ⟶ (aux_sym_125 (algebraMap R k) (Grp.mk (auxDef_136 𝒩))).X :=
  Over.homMk 𝒩.isPullback.isoPullback.hom 𝒩.isPullback.isoPullback_hom_snd

lemma aux_lem_32582 (hB : AuxNs1289) (hN : 𝒩.schemeAlgHomDef_3) : AuxNs3158 𝒩 (aux_decl_3 hN) := by
  let := aux_decl_3 hN
  have key : ∀ T : Over (Spec (.of k)),
      ∃ B : (T ⟶ (aux_sym_125 (algebraMap R k) (Grp.mk (auxDef_136 𝒩))).X) ≃*
        (Over.mk (T.hom ≫ gen R k) ⟶ auxDef_136 𝒩),
        ∀ u : T ⟶ A.toOver, B (u ≫ aux_sym_5027 𝒩) = aux_sym_283 𝒩 (y := T.hom) u := by
    intro T
    obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (auxDef_136 𝒩)) T.left T.hom (T.hom ≫ gen R k) rfl
    refine ⟨B, fun u => Over.OverMorphism.ext ?_⟩
    rw [hB]
    simp only [aux_sym_5027, aux_sym_283, Over.homMk_left]
    exact congrArg (u.left ≫ ·) 𝒩.isPullback.isoPullback_hom_fst
  have aux_sym_10358 : η ≫ aux_sym_5027 𝒩 = η[(aux_sym_125 (algebraMap R k) (Grp.mk (auxDef_136 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (𝟙_ (Over (Spec (.of k))))
    apply B.injective
    rw [hB', MonObj.one_eq_one (M := A.toOver)]
    refine (of_scheme_lem_259 hN).trans ?_
    rw [MonObj.one_eq_one, map_one]
  have aux_sym_1677 : μ ≫ aux_sym_5027 𝒩 =
      (aux_sym_5027 𝒩 ⊗ₘ aux_sym_5027 𝒩) ≫ μ[(aux_sym_125 (algebraMap R k) (Grp.mk (auxDef_136 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (A.toOver ⊗ A.toOver)
    apply B.injective
    have e1 : (μ : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← lift_fst_comp_snd_comp, ← CategoryTheory.Hom.mul_def, map_mul, hB', hB', hB', e1]
    exact of_scheme_lem_431 hN _ _
  exact ⟨Grp.homMk'' (A := Grp.mk A.toOver) (B := aux_sym_125 (algebraMap R k) (Grp.mk (auxDef_136 𝒩)))
    (aux_sym_5027 𝒩) aux_sym_10358 aux_sym_1677, 𝒩.isPullback.isoPullback_hom_fst⟩

end

end AuxNs2576

theorem aux_lem_848 : auxDef_6240 := by
  intro hB k R _ _ _ A 𝒩 hN
  exact ⟨AuxNs2576.aux_decl_3 hN, AuxNs2576.aux_lem_32582 hB hN,
    fun l hl => AuxNs2576.aux_eq_lem_9475 hN hB l _ hl (AuxNs2576.aux_lem_32582 hB hN)⟩

end aux_sym_5167.aux_sym_6953.aux_sym_8254
