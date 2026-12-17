import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

namespace AuxNs5666

variable {k : Type} [Field k]

lemma aux_eq_lem_7905 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    schemeRingHomDef_27 ψ ≫ schemeRingHomDef_27 φ = schemeRingHomDef_27 (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [schemeRingHomDef_27, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma eq_of_alg_hom_lem_168 [Fintype k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (m : ℕ) : aux_decl_111 k S m ≫ schemeRingHomDef_27 ψ = schemeRingHomDef_27 ψ ≫ aux_decl_111 k R m := by
  rw [aux_decl_111, aux_decl_111, aux_eq_lem_7905, aux_eq_lem_7905]
  congr 1
  ext a
  simp only [AlgHom.comp_apply]
  induction m generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [_root_.pow_succ, AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ← map_pow, ih]

lemma scheme_eq_of_ring_hom_lem_9 {A L R : Type} [CommRing A] [CommRing L] [CommRing R] (i : A →+* L)
    (hi : Injective i) (t : Spec (.of A) ⟶ Spec (.of R)) (a : R →+* A)
    (h : Spec.map (CommRingCat.ofHom i) ≫ t = Spec.map (CommRingCat.ofHom (i.comp a))) :
    t = Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_preimage t] at h ⊢
  rw [← Spec.map_comp, Spec.map_inj] at h
  rw [Spec.map_inj]
  ext r
  apply hi
  have := congr_arg (fun φ => φ.hom r) h
  simpa using this

lemma aux_mem_lem_658 {K : Type} [Field K] (O : ValuationSubring K) (y : K) (q : ℕ) (hq : 2 ≤ q)
    (h : y ^ q = y) : y ∈ O := by
  rcases O.mem_or_inv_mem y with hy | hy
  · exact hy
  · by_cases h0 : y = 0
    · rw [h0]; exact zero_mem O
    · have h2 : y * y ^ (q - 2) = 1 := by
        have h3 : y ^ (q - 2) * y * y = 1 * y := by
          rw [_root_.one_mul, ← _root_.pow_succ, ← _root_.pow_succ]
          convert h using 2
          omega
        rw [_root_.mul_comm]; exact mul_right_cancel₀ h0 h3
      rw [eq_inv_of_mul_eq_one_left h2, ← _root_.inv_pow]
      exact pow_mem hy _

end AuxNs5666

open AuxNs5666 in
theorem aux_lem_24509 : AuxNs4406 := by
  intro h_step_47516 h_step_51950 h_step_17875 k Ω _ _ _ _ _ B m P hm
  let X := B.toOver.left
  have hx : X.fromSpecStalk (genericPoint X) ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B.auxDef_212)) := by
    have h1 := AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of k)
    calc X.fromSpecStalk _ ≫ B.toOver.hom
        = X.fromSpecStalk _ ≫ B.toOver.hom ≫ (Spec (.of k)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso _).inv := by rw [h1, Category.comp_id]
      _ = _ := by
        rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp,
          ← Spec.map_comp]
        rfl
  let x : spec k B.auxDef_212 ⟶ B.toOver := Over.homMk (X.fromSpecStalk (genericPoint X)) hx
  obtain ⟨j, hj⟩ := h_step_17875 k B m x hm rfl

  obtain ⟨x0, aux_sym_1305, hP⟩ : ∃ (x0 : X) (aux_sym_1305 : X.presheaf.stalk x0 ⟶ CommRingCat.of Ω),
      Spec.map aux_sym_1305 ≫ X.fromSpecStalk x0 = P.left :=
    ⟨_, _, Scheme.Spec_stalkClosedPointTo_fromSpecStalk P.left⟩
  let i : X.presheaf.stalk x0 →+* B.auxDef_212 :=
    algebraMap (X.presheaf.stalk x0) X.functionField
  have hi : Injective i := IsFractionRing.injective (X.presheaf.stalk x0) X.functionField
  have hiS : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecStalk x0 =
      X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x0)
  obtain ⟨O, e, hO, he⟩ := h_step_47516 (X.presheaf.stalk x0) B.auxDef_212 Ω (j.toRingHom.comp i)
    aux_sym_1305.hom (j.toRingHom.injective.comp hi)
  have hk : ∀ c : k, algebraMap k B.auxDef_212 c ∈ O := fun c =>
    aux_mem_lem_658 O _ (Fintype.card k) Fintype.one_lt_card
      (by rw [← map_pow, FiniteField.pow_card])
  let _ : Algebra k O := ((algebraMap k B.auxDef_212).codRestrict O hk).toAlgebra
  have _ : IsScalarTower k O B.auxDef_212 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨aux_sym_6249, hxt⟩ := (h_step_51950 k O B.auxDef_212 B.toOver B.proper).2 x
  let g : X.presheaf.stalk x0 →+* O := (j.toRingHom.comp i).codRestrict O hO
  have hgi : CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap O B.auxDef_212) =
      CommRingCat.ofHom i ≫ CommRingCat.ofHom (j : B.auxDef_212 →+* B.auxDef_212) := by
    ext a; rfl
  have hz : Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    apply scheme_eq_of_ring_hom_lem_9 (algebraMap O B.auxDef_212) Subtype.val_injective
    rw [← Spec.map_comp_assoc, hgi, Spec.map_comp_assoc, reassoc_of% hiS, hx, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact j.commutes c

  let z : spec k O ⟶ B.toOver :=
    Over.homMk (Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0)
      ((Category.assoc _ _ _).trans hz)
  have hPz : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      P.left := by
    rw [← Spec.map_comp_assoc, ← hP]
    congr 2
    ext a
    exact he a
  have aux_sym_7719 : ∀ c, e (algebraMap k O c) = algebraMap k Ω c := by
    have h1 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (algebraMap k O)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      calc _ = (Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫
            X.fromSpecStalk x0) ≫ B.toOver.hom := by rw [← hz]; simp only [Category.assoc]
        _ = _ := by rw [hPz]; exact Over.w P
    rw [← Spec.map_comp, Spec.map_inj] at h1
    intro c
    exact congr_arg (fun φ => φ.hom c) h1
  let e' : O →ₐ[k] Ω := { e with commutes' := aux_sym_7719 }
  have h_step_19638 : schemeRingHomDef_27 (IsScalarTower.toAlgHom k O B.auxDef_212) ≫ aux_sym_6249 = x := hxt
  have aux_sym_10280 : schemeRingHomDef_27 (IsScalarTower.toAlgHom k O B.auxDef_212) ≫ z = schemeRingHomDef_27 j ≫ x := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (algebraMap O B.auxDef_212)) ≫
        Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      Spec.map (CommRingCat.ofHom (j : B.auxDef_212 →+* B.auxDef_212)) ≫
        X.fromSpecStalk (genericPoint X)
    rw [← hiS, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hgi]
  have E2 : schemeRingHomDef_27 e' ≫ z = P := Over.OverMorphism.ext hPz
  have aux_sym_2639 : aux_decl_111 k O m ≫ aux_sym_6249 = z * aux_sym_6249 := by
    apply (h_step_51950 k O B.auxDef_212 B.toOver B.proper).1
    show schemeRingHomDef_27 (IsScalarTower.toAlgHom k O B.auxDef_212) ≫ aux_decl_111 k O m ≫ aux_sym_6249 =
      schemeRingHomDef_27 (IsScalarTower.toAlgHom k O B.auxDef_212) ≫ (z * aux_sym_6249)
    rw [← Category.assoc, ← eq_of_alg_hom_lem_168, Category.assoc, h_step_19638, hj, MonObj.comp_mul, aux_sym_10280, h_step_19638]
  refine ⟨schemeRingHomDef_27 e' ≫ aux_sym_6249, ?_⟩
  rw [← Category.assoc, eq_of_alg_hom_lem_168, Category.assoc, aux_sym_2639, MonObj.comp_mul, E2]

end aux_sym_5167.aux_sym_6953.aux_sym_8254
