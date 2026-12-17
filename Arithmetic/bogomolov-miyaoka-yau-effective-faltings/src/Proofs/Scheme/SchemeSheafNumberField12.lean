import Proofs.General.AuxDefs37

noncomputable section

namespace aux_sym_5167.AuxNs2369.AuxNs409



namespace AuxNs4203

open CategoryTheory AlgebraicGeometry KaehlerDifferential

section Extend
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def aux_decl_310 (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem aux_sym_8109 (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    aux_decl_310 (K := K) d b s = aux_decl_310 d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold aux_decl_310
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def aux_sym_383 (d : Derivation O B B) (x : K) : K :=
  aux_decl_310 d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem alg_hom_eq_of_derivation_lem_41 (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    aux_sym_383 d (algebraMap B K b / algebraMap B K s) = aux_decl_310 d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact aux_sym_8109 d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem aux_sym_4111 (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem aux_eq_lem_6161 (d : Derivation O B B) (x y : K) :
    aux_sym_383 d (x + y) = aux_sym_383 d x + aux_sym_383 d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := aux_sym_4111 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := aux_sym_4111 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, alg_hom_eq_of_derivation_lem_41 d _ _ (mul_ne_zero hs ht), alg_hom_eq_of_derivation_lem_41 d _ _ hs, alg_hom_eq_of_derivation_lem_41 d _ _ ht]
  unfold aux_decl_310
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem aux_eq_lem_6842 (d : Derivation O B B) (x y : K) :
    aux_sym_383 d (x * y) = x * aux_sym_383 d y + y * aux_sym_383 d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := aux_sym_4111 (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := aux_sym_4111 (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, alg_hom_eq_of_derivation_lem_41 d _ _ (mul_ne_zero hs ht), alg_hom_eq_of_derivation_lem_41 d _ _ hs, alg_hom_eq_of_derivation_lem_41 d _ _ ht]
  unfold aux_decl_310
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem aux_lem_8827 (d : Derivation O B B) (b : B) :
    aux_sym_383 d (algebraMap B K b) = algebraMap B K (d b) := by
  have := alg_hom_eq_of_derivation_lem_41 (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold aux_decl_310; simp

end Extend

section AuxNs4657
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def derivationLinearMapRingHomDef_13 (E : K → K) (aux_sym_1264 : ∀ x y, E (x + y) = E x + E y)
    (hmul : ∀ x y, E (x * y) = x * E y + y * E x) (hc : ∀ c : F, E (algebraMap F K c) = 0) :
    Derivation F K K :=
  Derivation.mk' { toFun := E, map_add' := aux_sym_1264, map_smul' := fun c x => (by
      simp only [Algebra.smul_def, hmul, hc, mul_zero, add_zero, RingHom.id_apply]) }
    (fun x y => by simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; exact hmul x y)

theorem aux_lem_538 (t : K) (d : Derivation F K K) (hd : ∀ x, D F K x = d x • D F K t)
    (δ : Derivation F K K) (x : K) : δ x = d x * δ t := by
  rw [← δ.liftKaehlerDifferential_comp_D x, hd x, LinearMap.map_smul,
    δ.liftKaehlerDifferential_comp_D, smul_eq_mul]

end AuxNs4657

section AuxStruct209
variable {F : Type} [Field F] [NumberField F] (C : AuxNs2369 F)

omit [NumberField F] in
theorem aux_eq_lem_10160 (c : F) : algebraMap (Base C.hom) C.field
    ((Spec (.of F)).presheaf.germ ⊤ (C.hom (genericPoint C.X)) trivial
      ((Scheme.ΓSpecIso (.of F)).inv c)) = algebraMap F C.field c :=
  Scheme.Hom.germ_stalkMap_apply C.hom ⊤ (genericPoint C.X) trivial _

omit [NumberField F] in
theorem alg_hom_eq_lem_302 (b : Base C.hom) :
    ∃ c : F, algebraMap (Base C.hom) C.field b = algebraMap F C.field c := by
  obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (Spec (.of F)).presheaf b
  have htop : W = ⊤ := by
    refine eq_top_iff.2 fun q _ => ?_
    have : q = C.hom (genericPoint C.X) := Subsingleton.elim (α := PrimeSpectrum F) _ _
    rw [this]; exact hW
  subst htop
  refine ⟨(Scheme.ΓSpecIso (.of F)).hom s, ?_⟩
  rw [← aux_eq_lem_10160 C, Iso.hom_inv_id_apply]

variable {C}

def derivationLinearMapRingHomDef_5 (d : Derivation F C.field C.field) : Derivation (Base C.hom) C.field C.field :=
  Derivation.mk' { toFun := d, map_add' := d.map_add, map_smul' := fun b x => (by
      obtain ⟨c, hc⟩ := alg_hom_eq_lem_302 C b
      simp only [Algebra.smul_def, hc, Derivation.leibniz, Derivation.map_algebraMap,
        Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero]) }
    (fun x y => by simp only [LinearMap.coe_mk, AddHom.coe_mk]; exact d.leibniz x y)

omit [NumberField F] in
theorem eq_of_derivation_lem_767 (t : C.field) (d : Derivation F C.field C.field)
    (hd : ∀ x, D F C.field x = d x • D F C.field t) (x : C.field) :
    D (Base C.hom) C.field x = d x • D (Base C.hom) C.field t := by
  let _ : Algebra F (Base C.hom) :=
    (((Spec (.of F)).presheaf.germ ⊤ (C.hom (genericPoint C.X)) trivial).hom.comp
      (Scheme.ΓSpecIso (.of F)).inv.hom).toAlgebra
  have : IsScalarTower F (Base C.hom) C.field :=
    IsScalarTower.of_algebraMap_eq fun c => (aux_eq_lem_10160 C c).symm
  have h1 := KaehlerDifferential.map_D F (Base C.hom) C.field C.field x
  have h2 := KaehlerDifferential.map_D F (Base C.hom) C.field C.field t
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 h2
  rw [← h1, ← h2, hd x, LinearMap.map_smul]

variable (C)

theorem derivation_eq_lem_15 (hG : AuxStruct43) : ∃ (t : C.field) (d : Derivation F C.field C.field),
    Transcendental F t ∧ d t = 1 ∧ (∀ x, D F C.field x = d x • D F C.field t) ∧
      ∀ s s' : C.field, s • D F C.field t = s' • D F C.field t → s = s' := by
  have hW := (hG.words' F C).1
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hG.aux_sym_6575 F C.field hW.1
  let φ : C.field →ₗ[C.field] Ω[C.field⁄F] :=
    LinearMap.toSpanSingleton C.field _ (D F C.field t)
  let q := LinearEquiv.ofBijective φ (hbij t ht)
  refine ⟨t, (q.symm : Ω[C.field⁄F] →ₗ[C.field] C.field).compDer (D F C.field), ht.1, ?_,
    fun x => ?_, fun s s' h => (hbij t ht).1 h⟩
  · show q.symm (D F C.field t) = 1
    rw [LinearEquiv.symm_apply_eq]
    show D F C.field t = (1 : C.field) • D F C.field t
    rw [one_smul]
  · exact (q.apply_symm_apply (D F C.field x)).symm

omit [NumberField F] in
theorem aux_sym_7565 (hG : AuxStruct43) (hS : aux_sym_7744) (t : C.field) (d : Derivation F C.field C.field)
    (hd : ∀ x, D F C.field x = d x • D F C.field t)
    (hinj : ∀ s s' : C.field, s • D F C.field t = s' • D F C.field t → s = s') (y : C.X) :
    ∃ (U : C.X.Opens) (e : C.field), y ∈ U ∧ IsNodalChart2 C.hom U (e • D (Base C.hom) C.field t) ∧
      e ≠ 0 ∧ ∀ z ∈ U, ∀ s : C.field,
        (s • D F C.field t ∈ submoduleDef_49 F (aux_sym_5398 z : Set C.field) ↔ s / e ∈ aux_sym_5398 z) := by
  obtain ⟨V, hV, U, hU, hyU, hle, aux_sym_4595⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := C.hom) y
  have hη : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hyU⟩
  let _ : Algebra Γ(Spec (.of F), V) Γ(C.X, U) := (C.hom.appLE V U hle).hom.toAlgebra
  obtain ⟨δ, h_step_35907, h_step_26873⟩ := hS _ _ aux_sym_4595
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen C.X U hU
  let g : Γ(C.X, U) →+* C.field := (C.X.presheaf.germ U _ hη).hom
  have ginj : Function.Injective g := germ_injective_of_isIntegral C.X _ hη
  let E : C.field → C.field := aux_sym_383 (K := C.field) δ
  have h_step_6029 : ∀ a, E (g a) = g (δ a) := fun a => aux_lem_8827 δ a
  have h_step_6366 := hG.sections' F C.X C.hom U hη
  have hconst : ∀ c : F, E (algebraMap F C.field c) = 0 := by
    intro c
    have h1 : algebraMap F C.field c = g (algebraMap Γ(Spec (.of F), V) Γ(C.X, U)
        ((Spec (.of F)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of F)).inv c))) := by
      show (C.X.presheaf.germ ⊤ _ trivial) (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv c)) =
        (C.X.presheaf.germ U _ hη) (C.hom.appLE V U hle
          ((Spec (.of F)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of F)).inv c)))
      have h2 : ∀ s, C.hom.appLE V U hle ((Spec (.of F)).presheaf.map (homOfLE le_top).op s) =
          C.X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (C.hom.appTop s) := by
        intro s
        rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
        rfl
      rw [h2, C.X.presheaf.germ_res_apply]
    rw [h1, h_step_6029, Derivation.map_algebraMap, map_zero]
  let aux_sym_6275 := derivationLinearMapRingHomDef_13 (F := F) E (aux_eq_lem_6161 δ) (aux_eq_lem_6842 δ) hconst
  have h_step_1732 : ∀ x, E x = d x * E t := fun x => aux_lem_538 t d hd aux_sym_6275 x
  have h_step_31211 : E t ≠ 0 := by
    intro h0
    have hz : ∀ a, δ a = 0 := fun a => ginj (by rw [← h_step_6029, h_step_1732, h0, mul_zero, map_zero])
    have h1 : (1 : Γ(C.X, U)) ∈ Ideal.span (Set.range δ) := h_step_26873 ▸ Submodule.mem_top
    have hr : Set.range δ ⊆ {0} := by rintro _ ⟨a, rfl⟩; exact hz a
    have h2 := Ideal.span_mono hr h1
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h2
    exact one_ne_zero h2
  obtain ⟨e, h_step_49467⟩ : ∃ e, e = (E t)⁻¹ := ⟨_, rfl⟩
  have he : e ≠ 0 := h_step_49467 ▸ inv_ne_zero h_step_31211
  have h_step_44231 : ∀ a, d (g a) = g (δ a) * e := by
    intro a
    have h1 := h_step_1732 (g a)
    rw [h_step_6029] at h1
    rw [h1, h_step_49467, mul_assoc, mul_inv_cancel₀ h_step_31211, mul_one]
  have nodal : auxDef_4549 δ := by
    unfold auxDef_4549
    rw [h_step_26873]
    have : Subsingleton (Γ(C.X, U) ⧸ (⊤ : Ideal Γ(C.X, U))) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    exact ⟨Module.subsingleton (Γ(C.X, U) ⧸ (⊤ : Ideal Γ(C.X, U))) _⟩
  refine ⟨U, e, hyU, ⟨V, hle, hη, hU, hV, δ, h_step_35907, nodal, fun a => ?_⟩, he, fun z hz s => ?_⟩
  · show D (Base C.hom) C.field (g a) = g (δ a) • e • D (Base C.hom) C.field t
    rw [eq_of_derivation_lem_767 t d hd, h_step_44231, mul_smul]
  have hloc : ∀ a, g a ∈ aux_sym_5398 z := fun a => ((h_step_6366.2.1 (g a)).1 ⟨hη, a, rfl⟩) z hz
  have h_step_37027 : ∀ c : F, algebraMap F C.field c ∈ aux_sym_5398 z :=
    fun c => ((h_step_6366.2.1 _).1 (h_step_6366.1 c)) z hz
  have h_step_30063 : ∀ u ∈ aux_sym_5398 z, E u ∈ aux_sym_5398 z := by
    intro u hu
    obtain ⟨w, ⟨h1, σ, rfl⟩, hw0, hwi, ⟨h2, β, hβ⟩⟩ := h_step_6366.2.2 hU |>.1 z hz u hu
    have hm := aux_eq_lem_6842 (K := C.field) δ (g σ) u
    have hβ' : g β = g σ * u := hβ
    have h3 : E u = (g σ)⁻¹ * (E (g β) - u * E (g σ)) := by
      have h_step_27701 : g σ ≠ 0 := hw0
      rw [hβ']; change E (g σ * u) = _ at hm
      rw [hm, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ h_step_27701, one_mul]
    rw [h3, h_step_6029, h_step_6029]
    exact mul_mem hwi (sub_mem (hloc _) (mul_mem hu (hloc _)))
  have hsub : ∀ ω ∈ submoduleDef_49 F (aux_sym_5398 z : Set C.field),
      ∃ q ∈ aux_sym_5398 z, ω = (q * e) • D F C.field t := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, u, hu, rfl⟩ := hx
      refine ⟨c * E u, mul_mem hc (h_step_30063 u hu), ?_⟩
      rw [hd u, smul_smul, h_step_1732 u, h_step_49467]
      congr 1
      field_simp
    | zero => exact ⟨0, zero_mem _, by rw [zero_mul, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨p + q, add_mem hp hq, by rw [add_mul, add_smul]⟩
    | smul r x _ hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      refine ⟨algebraMap F C.field r * q, mul_mem (h_step_37027 r) hq, ?_⟩
      rw [← algebraMap_smul C.field r, smul_smul, mul_assoc]
  constructor
  · intro hs
    obtain ⟨q, hq, hq'⟩ := hsub _ hs
    rw [hinj _ _ hq', mul_div_assoc, div_self he, mul_one]
    exact hq
  · intro hs
    have h1 : (1 : Γ(C.X, U)) ∈ Submodule.span Γ(C.X, U) (Set.range δ) := by
      change (1 : Γ(C.X, U)) ∈ Ideal.span (Set.range δ)
      rw [h_step_26873]; exact Submodule.mem_top
    obtain ⟨n, f, w, hw⟩ := Submodule.mem_span_set'.1 h1
    choose a ha using fun i => (w i).2
    have key : ∑ i, g (f i) * g (δ (a i)) = 1 := by
      rw [← map_one g, ← hw, map_sum]
      simp only [ha, smul_eq_mul, map_mul]
    have h_step_12338 : ∀ i, (s / e * g (f i)) • D F C.field (g (a i)) =
        (s / e * g (f i) * (g (δ (a i)) * e)) • D F C.field t := by
      intro i; rw [hd (g (a i)), h_step_44231, smul_smul]
    have heq : s • D F C.field t = ∑ i, (s / e * g (f i)) • D F C.field (g (a i)) := by
      rw [Finset.sum_congr rfl fun i _ => h_step_12338 i, ← Finset.sum_smul]
      congr 1
      calc s = s / e * e * ∑ i, g (f i) * g (δ (a i)) := by
              rw [key, div_mul_cancel₀ s he, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.subset_span ⟨_, mul_mem hs (hloc _), _, hloc _, rfl⟩

end AuxStruct209

end AuxNs4203

theorem AuxNs4203 : auxDef_818 := by
  intro hG hS _ F _ _ C
  obtain ⟨t, d, aux_sym_6778, hdt, hd, hinj⟩ := AuxNs4203.derivation_eq_lem_15 C hG
  choose U e hyU h_step_48930 he aux_sym_4336 using AuxNs4203.aux_sym_7565 C hG hS t d hd hinj
  refine ⟨t, e, ⟨aux_sym_6778, fun y => ⟨he y, fun s => aux_sym_4336 y y (hyU y) s⟩⟩, ?_,
    fun y => ⟨U y, e y, hyU y, h_step_48930 y, fun z hz => ?_⟩⟩
  · intro h0
    have h := (AuxNs4203.derivationLinearMapRingHomDef_5 d).liftKaehlerDifferential_comp_D t
    rw [h0, map_zero] at h
    exact zero_ne_one (h.trans hdt)
  · have hy : e y • KaehlerDifferential.D F C.field t ∈ submoduleDef_49 F (aux_sym_5398 z : Set C.field) :=
      (aux_sym_4336 y z hz (e y)).2 (by rw [div_self (he y)]; exact one_mem _)
    have hz' : e z • KaehlerDifferential.D F C.field t ∈ submoduleDef_49 F (aux_sym_5398 z : Set C.field) :=
      (aux_sym_4336 z z (hyU z) (e z)).2 (by rw [div_self (he z)]; exact one_mem _)
    refine ⟨div_ne_zero (he y) (he z), (aux_sym_4336 z z (hyU z) (e y)).1 hy, ?_⟩
    rw [inv_div]
    exact (aux_sym_4336 y z hz (e z)).1 hz'

end aux_sym_5167.AuxNs2369.AuxNs409
