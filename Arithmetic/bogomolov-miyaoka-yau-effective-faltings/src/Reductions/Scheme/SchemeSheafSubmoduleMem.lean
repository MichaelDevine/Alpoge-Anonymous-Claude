import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq4

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

namespace AuxNs6572

private theorem linear_map_alg_hom_mem_of_ideal_lem {R A' : Type*} [CommRing R] [CommRing A'] [Algebra R A']
    (K : Ideal R) (y : K ⊗[R] A') :
    (TensorProduct.lid R A') (LinearMap.rTensor A' K.subtype y) ∈ K.map (algebraMap R A') := by
  induction y using TensorProduct.induction_on with
  | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
  | tmul k a =>
      have hka : (TensorProduct.lid R A') (LinearMap.rTensor A' K.subtype (k ⊗ₜ[R] a))
          = (k : R) • a := by simp
      rw [hka, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ k.2)
  | add y z hy hz =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hy hz

private theorem alg_hom_eq_lem_356 {A B A' : Type*} [CommRing A] [CommRing B] [CommRing A']
    [Algebra A B] [Algebra A A'] (a : A) :
    (algebraMap A B a) ⊗ₜ[A] (1 : A') = (1 : B) ⊗ₜ[A] (algebraMap A A' a) := by
  calc (algebraMap A B a) ⊗ₜ[A] (1 : A') = (a • (1 : B)) ⊗ₜ[A] (1 : A') := by
        rw [Algebra.algebraMap_eq_smul_one]
    _ = a • ((1 : B) ⊗ₜ[A] (1 : A')) := TensorProduct.smul_tmul' a (1 : B) (1 : A')
    _ = (1 : B) ⊗ₜ[A] (a • (1 : A')) := (TensorProduct.tmul_smul a (1 : B) (1 : A')).symm
    _ = (1 : B) ⊗ₜ[A] (algebraMap A A' a) := by rw [Algebra.algebraMap_eq_smul_one]

theorem ring_hom_alg_hom_lem_4 (R B A' : Type*) [CommRing R] [CommRing B] [CommRing A']
    [Algebra R B] [Algebra R A'] [Module.Flat R A'] :
    RingHom.ker (Algebra.TensorProduct.includeRight : A' →ₐ[R] B ⊗[R] A').toRingHom =
      (RingHom.ker (algebraMap R B)).map (algebraMap R A') := by
  have hex : Function.Exact ((RingHom.ker (algebraMap R B)).subtype) (Algebra.linearMap R B) := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    ext r
    simp [RingHom.mem_ker]
  have aux_sym_10493 : Function.Exact
      (LinearMap.rTensor A' ((RingHom.ker (algebraMap R B)).subtype))
      (LinearMap.rTensor A' (Algebra.linearMap R B)) :=
    Module.Flat.rTensor_exact (R := R) (M := A') hex
  apply le_antisymm
  · intro x hx
    have hx0 : (1 : B) ⊗ₜ[R] x = 0 := by
      simpa [RingHom.mem_ker, Algebra.TensorProduct.includeRight_apply,
        AlgHom.toRingHom_eq_coe] using hx
    have key : (LinearMap.rTensor A' (Algebra.linearMap R B)) ((1 : R) ⊗ₜ[R] x) = 0 := by
      simpa using hx0
    have hmem : (1 : R) ⊗ₜ[R] x ∈
        LinearMap.range (LinearMap.rTensor A' ((RingHom.ker (algebraMap R B)).subtype)) := by
      rw [← LinearMap.exact_iff.mp aux_sym_10493]
      exact LinearMap.mem_ker.mpr key
    obtain ⟨y, hy⟩ := hmem
    have hx1 : x = (TensorProduct.lid R A') ((1 : R) ⊗ₜ[R] x) := by simp
    rw [hx1, ← hy]
    exact linear_map_alg_hom_mem_of_ideal_lem _ y
  · rw [Ideal.map_le_iff_le_comap]
    intro k hk
    have aux_sym_6142 : algebraMap R B k = 0 := RingHom.mem_ker.mp hk
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have e1 : (Algebra.TensorProduct.includeRight : A' →ₐ[R] B ⊗[R] A')
        (algebraMap R A' k) = 0 := by
      rw [Algebra.TensorProduct.includeRight_apply, ← alg_hom_eq_lem_356, aux_sym_6142,
        TensorProduct.zero_tmul]
    exact e1

theorem of_scheme_lem_446 {Z X X' Z' : Scheme.{u}} {h : Z ⟶ X} {g : X' ⟶ X}
    {g' : Z' ⟶ Z} {h' : Z' ⟶ X'} (H : IsPullback g' h' h g) [QuasiCompact h] :
    QuasiCompact h' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact) H ‹QuasiCompact h›

private theorem mem_of_ideal_localization_lem_4 {A Af : Type*} [CommRing A] [CommRing Af]
    [Algebra A Af] (f : A) [IsLocalization.Away f Af] {I J : Ideal A}
    (hle : I.map (algebraMap A Af) ≤ J.map (algebraMap A Af)) {x : A} (hx : x ∈ I) :
    ∃ n : ℕ, f ^ n * x ∈ J := by
  have hmem : algebraMap A Af x ∈ J.map (algebraMap A Af) :=
    hle (Ideal.mem_map_of_mem _ hx)
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Af] at hmem
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, hxy⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  rw [← map_mul] at hxy
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) Af).mp hxy
  obtain ⟨l, hl⟩ := c.2
  have hl' : f ^ l = (c : A) := hl
  have hc' : (c : A) * (x * m) = (c : A) * y := hc
  refine ⟨l + k, ?_⟩
  have key : f ^ (l + k) * x = (c : A) * (x * m) := by
    rw [pow_add, hl', ← hk']; ring
  rw [key, hc']
  exact Ideal.mul_mem_left _ _ hy

private theorem eq_of_ideal_lem_97 {A : Type*} [CommRing A] {I J : Ideal A} {s : Set A}
    (h_step_26873 : Ideal.span s = ⊤)
    (hIJ : ∀ f ∈ s, ∀ x ∈ I, ∃ n : ℕ, f ^ n * x ∈ J)
    (hJI : ∀ f ∈ s, ∀ x ∈ J, ∃ n : ℕ, f ^ n * x ∈ I) : I = J := by
  apply le_antisymm
  · intro x hx
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem J s h_step_26873 x ?_
    rintro ⟨f, hf⟩
    obtain ⟨n, hn⟩ := hIJ f hf x hx
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
  · intro x hx
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem I s h_step_26873 x ?_
    rintro ⟨f, hf⟩
    obtain ⟨n, hn⟩ := hJI f hf x hx
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩

private theorem eq_of_scheme_sheaf_lem_232 {X : Scheme.{u}} (I J : X.IdealSheafData) (V : X.affineOpens)
    (s : Set Γ(X, (V : X.Opens))) (h_step_26873 : Ideal.span s = ⊤)
    (hs : ∀ f ∈ s, I.ideal (X.affineBasicOpen f) = J.ideal (X.affineBasicOpen f)) :
    I.ideal V = J.ideal V := by
  have key : ∀ I J : X.IdealSheafData,
      (∀ f ∈ s, I.ideal (X.affineBasicOpen f) = J.ideal (X.affineBasicOpen f)) →
      ∀ f ∈ s, ∀ x ∈ I.ideal V, ∃ n : ℕ, f ^ n * x ∈ J.ideal V := by
    intro I J hs f hf x hx
    have := V.2.isLocalization_basicOpen f
    have aux_sym_5060 : (I.ideal V).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
        = (J.ideal V).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := by
      rw [I.map_ideal_basicOpen V f, J.map_ideal_basicOpen V f, hs f hf]
    exact mem_of_ideal_localization_lem_4 (Af := ↑Γ(X, X.basicOpen f)) f (le_of_eq aux_sym_5060) hx
  exact eq_of_ideal_lem_97 h_step_26873 (key I J hs) (key J I fun f hf => (hs f hf).symm)

private theorem ideal_eq_of_scheme_i_sup_lem {X : Scheme.{u}} (V : X.affineOpens)
    (s : Set ↑Γ(X, (V : X.Opens)))
    (hcov : (V : X.Opens) ≤ ⨆ f : s, X.basicOpen (f : ↑Γ(X, (V : X.Opens)))) :
    Ideal.span s = ⊤ :=
  (V.2.self_le_iSup_basicOpen_iff (s := s)).mp hcov

private theorem eq_of_scheme_lem_43 {X Y : Scheme.{u}} {f f' : X ⟶ Y} (hf : f = f')
    (U : Y.Opens) (W : X.Opens) (e : W ≤ f ⁻¹ᵁ U) (e' : W ≤ f' ⁻¹ᵁ U) :
    f.appLE U W e = f'.appLE U W e' := by
  subst hf; rfl

private theorem aux_eq_zero_lem_1040 {R A' : Type*} [CommRing R] [CommRing A'] [Algebra R A']
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ι → Type*) [∀ j, CommRing (B j)]
    [∀ j, Algebra R (B j)] (s : A') (hs : ∀ j, (1 : B j) ⊗ₜ[R] s = 0) :
    (1 : ∀ j, B j) ⊗ₜ[R] s = 0 := by
  have h1 : (1 : ∀ j, B j) = ∑ j : ι, Pi.single j (1 : B j) := by
    ext k
    simp [Finset.sum_apply]
  rw [h1, TensorProduct.sum_tmul]
  refine Finset.sum_eq_zero ?_
  intro j _
  have h2 : (Pi.single j (1 : B j)) ⊗ₜ[R] s
      = LinearMap.rTensor A' (LinearMap.single R B j) ((1 : B j) ⊗ₜ[R] s) := by
    simp
  rw [h2, hs j, map_zero]

private theorem ideal_ring_hom_mem_lem {R A' : Type*} [CommRing R] [CommRing A']
    [Algebra R A'] [Module.Flat R A'] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Type*) [∀ j, CommRing (B j)] [∀ j, Algebra R (B j)] (s : A')
    (hs : ∀ j, (1 : B j) ⊗ₜ[R] s = 0) :
    s ∈ Ideal.map (algebraMap R A') (⨅ j, RingHom.ker (algebraMap R (B j))) := by
  have h0 : (1 : ∀ j, B j) ⊗ₜ[R] s = 0 := aux_eq_zero_lem_1040 B s hs
  have hk : RingHom.ker (algebraMap R (∀ j, B j)) = ⨅ j, RingHom.ker (algebraMap R (B j)) := by
    ext r
    simp [RingHom.mem_ker, Submodule.mem_iInf, funext_iff]
  rw [← hk, ← ring_hom_alg_hom_lem_4 R (∀ j, B j) A']
  simpa [RingHom.mem_ker] using h0

private theorem le_of_scheme_lem_81 {Z : Scheme.{u}} (K : Z.Opens) (z : Z) (hz : z ∈ K) :
    ∃ W : Z.affineOpens, (W : Z.Opens) ≤ K ∧ z ∈ (W : Z.Opens) := by
  obtain ⟨y, hy⟩ := Z.affineCover.covers z
  have h_step_45073 : IsAffineOpen (Z.affineCover.f (Z.affineCover.idx z)).opensRange :=
    isAffineOpen_opensRange _
  have aux_sym_10234 : z ∈ (Z.affineCover.f (Z.affineCover.idx z)).opensRange := ⟨y, hy⟩
  obtain ⟨f, h_step_48416, hzf⟩ := h_step_45073.exists_basicOpen_le (V := K) ⟨z, hz⟩ aux_sym_10234
  exact ⟨⟨Z.basicOpen f, h_step_45073.basicOpen f⟩, h_step_48416, hzf⟩

private theorem scheme_eq_lem_75 {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V)
    {S : CommRingCat.{u}} (ρ : Γ(Y, V) ⟶ S) (q : Spec S ⟶ Y)
    (h_step_12378 : q = Spec.map ρ ≫ hV.fromSpec) (e : (⊤ : (Spec S).Opens) ≤ q ⁻¹ᵁ V) :
    q.appLE V ⊤ e ≫ (Scheme.ΓSpecIso S).hom = ρ := by
  subst h_step_12378
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  have h1 : Spec.map ((Spec.map ρ ≫ hV.fromSpec).appLE V ⊤ e) ≫ hV.fromSpec
      = (isAffineOpen_top (Spec S)).fromSpec ≫ (Spec.map ρ ≫ hV.fromSpec) :=
    IsAffineOpen.SpecMap_appLE_fromSpec _ hV (isAffineOpen_top (Spec S)) e
  have h2 : (isAffineOpen_top (Spec S)).fromSpec = Spec.map (Scheme.ΓSpecIso S).inv := by
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  rw [h2, ← Category.assoc, ← Spec.map_comp] at h1
  have h3 := (cancel_mono hV.fromSpec).mp h1
  have h4 := Spec.map_injective h3
  rw [h4, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem eq_zero_of_scheme_alg_hom_lem {Z X X' Z' : Scheme.{u}} {h : Z ⟶ X} {g : X' ⟶ X}
    {g' : Z' ⟶ Z} {h' : Z' ⟶ X'} (H : IsPullback g' h' h g)
    (U : X.affineOpens) (V : X'.affineOpens) (e : (V : X'.Opens) ≤ g ⁻¹ᵁ (U : X.Opens))
    (W : Z.affineOpens) (hW : (W : Z.Opens) ≤ h ⁻¹ᵁ (U : X.Opens))
    [Algebra ↑Γ(X, (U : X.Opens)) ↑Γ(X', (V : X'.Opens))]
    [Algebra ↑Γ(X, (U : X.Opens)) ↑Γ(Z, (W : Z.Opens))]
    (aux_sym_9141 : (algebraMap ↑Γ(X, (U : X.Opens)) ↑Γ(X', (V : X'.Opens)))
        = (g.appLE (U : X.Opens) (V : X'.Opens) e).hom)
    (h_step_42474 : (algebraMap ↑Γ(X, (U : X.Opens)) ↑Γ(Z, (W : Z.Opens)))
        = (h.appLE (U : X.Opens) (W : Z.Opens) hW).hom)
    (s : ↑Γ(X', (V : X'.Opens))) (hs : (h'.app (V : X'.Opens)).hom s = 0) :
    (1 : ↑Γ(Z, (W : Z.Opens))) ⊗ₜ[↑Γ(X, (U : X.Opens))] s = 0 := by
  have h_step_32797 : IsAffineOpen (U : X.Opens) := U.2
  have h_step_24819 : IsAffineOpen (V : X'.Opens) := V.2
  have h_step_45073 : IsAffineOpen (W : Z.Opens) := W.2
  set T : CommRingCat.{u} :=
    CommRingCat.of (↑Γ(Z, (W : Z.Opens)) ⊗[↑Γ(X, (U : X.Opens))] ↑Γ(X', (V : X'.Opens))) with hT
  set aux_sym_3428 : Γ(Z, (W : Z.Opens)) ⟶ T :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom) with aux_sym_5033
  set ir : Γ(X', (V : X'.Opens)) ⟶ T :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight).toRingHom with hir
  have h3 : h.appLE (U : X.Opens) (W : Z.Opens) hW ≫ aux_sym_3428
      = g.appLE (U : X.Opens) (V : X'.Opens) e ≫ ir := by
    ext a
    show ((h.appLE (U : X.Opens) (W : Z.Opens) hW).hom a) ⊗ₜ[↑Γ(X, (U : X.Opens))]
        (1 : ↑Γ(X', (V : X'.Opens)))
      = (1 : ↑Γ(Z, (W : Z.Opens))) ⊗ₜ[↑Γ(X, (U : X.Opens))]
        ((g.appLE (U : X.Opens) (V : X'.Opens) e).hom a)
    rw [← h_step_42474, ← aux_sym_9141]
    exact alg_hom_eq_lem_356 a
  set p : Spec T ⟶ Z := Spec.map aux_sym_3428 ≫ h_step_45073.fromSpec with hp
  set q : Spec T ⟶ X' := Spec.map ir ≫ h_step_24819.fromSpec with hq
  have hcomm : p ≫ h = q ≫ g := by
    have h1 : Spec.map (h.appLE (U : X.Opens) (W : Z.Opens) hW) ≫ h_step_32797.fromSpec
        = h_step_45073.fromSpec ≫ h := IsAffineOpen.SpecMap_appLE_fromSpec h h_step_32797 h_step_45073 hW
    have h2 : Spec.map (g.appLE (U : X.Opens) (V : X'.Opens) e) ≫ h_step_32797.fromSpec
        = h_step_24819.fromSpec ≫ g := IsAffineOpen.SpecMap_appLE_fromSpec g h_step_32797 h_step_24819 e
    calc p ≫ h = Spec.map aux_sym_3428 ≫ (h_step_45073.fromSpec ≫ h) := by rw [hp, Category.assoc]
      _ = Spec.map aux_sym_3428 ≫ Spec.map (h.appLE (U : X.Opens) (W   : Z.Opens) hW) ≫ h_step_32797.fromSpec := by
          rw [h1]
      _ = Spec.map (h.appLE (U : X.Opens) (W : Z.Opens) hW        ≫ aux_sym_3428) ≫ h_step_32797.fromSpec := by
          rw [Spec.map_comp, Category.assoc]
      _ = Spec.map (g.appLE (U : X.Opens) (V : X'.Opens) e        ≫ ir) ≫ h_step_32797.fromSpec := by rw [h3]
      _ = Spec.map ir ≫ Spec.map (g.appLE (U : X.Opens) (V        : X'.Opens) e) ≫ h_step_32797.fromSpec := by
          rw [Spec.map_comp, Category.assoc]
      _ = Spec.map ir ≫ (h_step_24819.fromSpec ≫ g) := by rw [h2]
      _ = q ≫ g := by rw [hq, Category.assoc]
  have hr : H.lift p q hcomm ≫ h' = q := H.lift_snd p q hcomm
  have h_step_17521 : q ⁻¹ᵁ (V : X'.Opens) = ⊤ := by
    rw [hq, Scheme.Hom.comp_preimage, h_step_24819.fromSpec_preimage_self, Scheme.Hom.preimage_top]
  have e1 : (⊤ : (Spec T).Opens) ≤ q ⁻¹ᵁ (V : X'.Opens) := h_step_17521.ge
  have hrp : H.lift p q hcomm ⁻¹ᵁ (h' ⁻¹ᵁ (V : X'.Opens)) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, hr, h_step_17521]
  have e2 : (⊤ : (Spec T).Opens) ≤ H.lift p q hcomm ⁻¹ᵁ (h' ⁻¹ᵁ (V : X'.Opens)) := hrp.ge
  have hsplit : q.appLE (V : X'.Opens) ⊤ e1
      = h'.appLE (V : X'.Opens) (h' ⁻¹ᵁ (V : X'.Opens)) le_rfl
        ≫ (H.lift p q hcomm).appLE (h' ⁻¹ᵁ (V : X'.Opens)) ⊤ e2 := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact eq_of_scheme_lem_43 hr.symm _ _ _ _
  have hA : (q.appLE (V : X'.Opens) ⊤ e1).hom s = 0 := by
    rw [hsplit]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [← Scheme.Hom.app_eq_appLE h' (U := (V : X'.Opens)), hs, map_zero]
  have hfin : q.appLE (V : X'.Opens) ⊤ e1 ≫ (Scheme.ΓSpecIso T).hom = ir :=
    scheme_eq_lem_75 h_step_24819 ir q hq e1
  have step : ir.hom s = 0 := by
    rw [← hfin]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [hA, map_zero]
  exact step

private theorem ideal_ring_hom_of_scheme_lem_2 {Z X X' Z' : Scheme.{u}} {h : Z ⟶ X} {g : X' ⟶ X}
    {g' : Z' ⟶ Z} {h' : Z' ⟶ X'} (H : IsPullback g' h' h g) [QuasiCompact h]
    [AlgebraicGeometry.Flat g] (U : X.affineOpens) (V : X'.affineOpens)
    (e : (V : X'.Opens) ≤ g ⁻¹ᵁ (U : X.Opens)) :
    RingHom.ker (h'.app (V : X'.Opens)).hom =
      Ideal.map (g.appLE (U : X.Opens) (V : X'.Opens) e).hom
        (RingHom.ker (h.app (U : X.Opens)).hom) := by
  classical
  have hpre : h' ⁻¹ᵁ (V : X'.Opens) ≤ g' ⁻¹ᵁ (h ⁻¹ᵁ (U : X.Opens)) := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
    exact fun x hx => e hx
  have hcomm : h.appLE (U : X.Opens) (h ⁻¹ᵁ (U : X.Opens)) le_rfl
      ≫ g'.appLE (h ⁻¹ᵁ (U : X.Opens)) (h' ⁻¹ᵁ (V : X'.Opens)) hpre
      = g.appLE (U : X.Opens) (V : X'.Opens) e
        ≫ h'.appLE (V : X'.Opens) (h' ⁻¹ᵁ (V : X'.Opens)) le_rfl := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact eq_of_scheme_lem_43 H.w _ _ _ _
  apply le_antisymm
  · intro s hs
    have hs0 : (h'.app (V : X'.Opens)).hom s = 0 := RingHom.mem_ker.mp hs
    have hKc : IsCompact (((h ⁻¹ᵁ (U : X.Opens)) : Z.Opens) : Set Z) :=
      QuasiCompact.isCompact_preimage (f := h) (((U : X.Opens)) : Set X)
        (U : X.Opens).isOpen U.2.isCompact
    have hcov : (((h ⁻¹ᵁ (U : X.Opens)) : Z.Opens) : Set Z)
        ⊆ ⋃ W : {W : Z.affineOpens // (W : Z.Opens) ≤ h ⁻¹ᵁ (U : X.Opens)},
            (((W.1 : Z.affineOpens) : Z.Opens) : Set Z) := by
      intro z hz
      obtain ⟨W, aux_sym_6200, aux_sym_4620⟩ := le_of_scheme_lem_81 (h ⁻¹ᵁ (U : X.Opens)) z hz
      exact Set.mem_iUnion.mpr ⟨⟨W, aux_sym_6200⟩, aux_sym_4620⟩
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover
      (fun W : {W : Z.affineOpens // (W : Z.Opens) ≤ h ⁻¹ᵁ (U : X.Opens)} =>
        (((W.1 : Z.affineOpens) : Z.Opens) : Set Z))
      (fun W => ((W.1 : Z.affineOpens) : Z.Opens).isOpen) hcov
    let _ : Algebra ↑Γ(X, (U : X.Opens)) ↑Γ(X', (V : X'.Opens)) :=
      (g.appLE (U : X.Opens) (V : X'.Opens) e).hom.toAlgebra
    have aux_sym_10493 : RingHom.Flat (g.appLE (U : X.Opens) (V : X'.Opens) e).hom :=
      AlgebraicGeometry.HasRingHomProperty.appLE (P := @AlgebraicGeometry.Flat) g ‹_› U V e
    have : Module.Flat ↑Γ(X, (U : X.Opens)) ↑Γ(X', (V : X'.Opens)) := aux_sym_10493
    let _ : ∀ j : {x // x ∈ t},
        Algebra ↑Γ(X, (U : X.Opens)) ↑Γ(Z, ((j.1.1 : Z.affineOpens) : Z.Opens)) :=
      fun j => (h.appLE (U : X.Opens) ((j.1.1 : Z.affineOpens) : Z.Opens) j.1.2).hom.toAlgebra
    have aux_sym_6647 : ∀ j : {x // x ∈ t},
        (1 : ↑Γ(Z, ((j.1.1 : Z.affineOpens) : Z.Opens)))
          ⊗ₜ[↑Γ(X, (U : X.Opens))] s = 0 := by
      intro j
      exact eq_zero_of_scheme_alg_hom_lem H U V e j.1.1 j.1.2 rfl rfl s hs0
    have hmem := ideal_ring_hom_mem_lem
      (fun j : {x // x ∈ t} => ↑Γ(Z, ((j.1.1 : Z.affineOpens) : Z.Opens))) s aux_sym_6647
    have h_step_20536 : (h ⁻¹ᵁ (U : X.Opens))
        ≤ ⨆ j : {x // x ∈ t}, ((j.1.1 : Z.affineOpens) : Z.Opens) := by
      intro z hz
      obtain ⟨W, aux_sym_6200, aux_sym_4620⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, aux_sym_6200⟩, aux_sym_4620⟩
    have aux_sym_5181 : (⨅ j : {x // x ∈ t}, RingHom.ker
          (algebraMap ↑Γ(X, (U : X.Opens)) ↑Γ(Z, ((j.1.1 : Z.affineOpens) : Z.Opens))))
        ≤ RingHom.ker (h.app (U : X.Opens)).hom := by
      intro a ha
      rw [RingHom.mem_ker]
      refine Z.sheaf.eq_of_locally_eq'
        (fun j : {x // x ∈ t} => ((j.1.1 : Z.affineOpens) : Z.Opens))
        (h ⁻¹ᵁ (U : X.Opens)) (fun j => homOfLE j.1.2) h_step_20536 _ 0 ?_
      intro j
      have ha' : (algebraMap ↑Γ(X, (U : X.Opens))
          ↑Γ(Z, ((j.1.1 : Z.affineOpens) : Z.Opens))) a = 0 :=
        RingHom.mem_ker.mp ((Submodule.mem_iInf _).mp ha j)
      have aux_sym_8664 : (Z.presheaf.map (homOfLE j.1.2).op).hom
          ((h.app (U : X.Opens)).hom a) = 0 := ha'
      refine aux_sym_8664.trans ?_
      exact (map_zero _).symm
    exact Ideal.map_mono aux_sym_5181 hmem
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have h1 := congrArg (fun m : Γ(X, (U : X.Opens)) ⟶ Γ(Z', h' ⁻¹ᵁ (V : X'.Opens)) =>
      (CommRingCat.Hom.hom m) a) hcomm
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1
    have aux_sym_6647 : (h.appLE (U : X.Opens) (h ⁻¹ᵁ (U : X.Opens)) le_rfl).hom a = 0 := by
      rw [← Scheme.Hom.app_eq_appLE h (U := (U : X.Opens))]
      exact RingHom.mem_ker.mp ha
    rw [Scheme.Hom.app_eq_appLE h' (U := (V : X'.Opens)), ← h1, aux_sym_6647, map_zero]

theorem comap_eq_of_scheme_lem_39 {Z X X' Z' : Scheme.{u}} {h : Z ⟶ X} {g : X' ⟶ X}
    {g' : Z' ⟶ Z} {h' : Z' ⟶ X'} (H : IsPullback g' h' h g)
    [QuasiCompact h] [QuasiCompact h'] [AlgebraicGeometry.Flat g] :
    h'.ker = h.ker.comap g := by
  classical
  apply Scheme.IdealSheafData.ext
  funext V
  set s : Set Γ(X', (V : X'.Opens)) :=
    {f | ∃ U : X.affineOpens, X'.basicOpen f ≤ g ⁻¹ᵁ (U : X.Opens)} with h_step_2211
  have hs : ∀ f ∈ s, h'.ker.ideal (X'.affineBasicOpen f)
      = (h.ker.comap g).ideal (X'.affineBasicOpen f) := by
    rintro f ⟨U, hU⟩
    have hV' : ((X'.affineBasicOpen f : X'.affineOpens) : X'.Opens) ≤ g ⁻¹ᵁ (U : X.Opens) := hU
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 h.ker g U
      (X'.affineBasicOpen f) hV', Scheme.Hom.ker_apply, Scheme.Hom.ker_apply]
    exact ideal_ring_hom_of_scheme_lem_2 H U (X'.affineBasicOpen f) hV'
  have h_step_26873 : Ideal.span s = ⊤ := by
    refine ideal_eq_of_scheme_i_sup_lem V s ?_
    intro x hx
    obtain ⟨y, hy⟩ := X.affineCover.covers (g.base x)
    have h_step_32797 : IsAffineOpen (X.affineCover.f (X.affineCover.idx (g.base x))).opensRange :=
      isAffineOpen_opensRange _
    have hgx : g.base x ∈ (X.affineCover.f (X.affineCover.idx (g.base x))).opensRange := ⟨y, hy⟩
    have hx2 : x ∈ ((V : X'.Opens) ⊓
        g ⁻¹ᵁ (X.affineCover.f (X.affineCover.idx (g.base x))).opensRange) := ⟨hx, hgx⟩
    obtain ⟨f, h_step_48416, hxf⟩ := V.2.exists_basicOpen_le
      (V := (V : X'.Opens) ⊓ g ⁻¹ᵁ (X.affineCover.f (X.affineCover.idx (g.base x))).opensRange)
      ⟨x, hx2⟩ hx
    have aux_sym_6822 : f ∈ s :=
      ⟨⟨(X.affineCover.f (X.affineCover.idx (g.base x))).opensRange, h_step_32797⟩,
        le_trans h_step_48416 inf_le_right⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, aux_sym_6822⟩, hxf⟩
  exact eq_of_scheme_sheaf_lem_232 _ _ V s h_step_26873 hs

end AuxNs6572
