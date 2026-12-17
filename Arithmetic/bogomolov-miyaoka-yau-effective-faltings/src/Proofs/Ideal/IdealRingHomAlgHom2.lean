import Proofs.General.AuxDefs38

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs5063

theorem transfer {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (e : R ≃+* R') (ψ : A ≃+* A')
    (h : ∀ r, ψ (algebraMap R A r) = algebraMap R' A' (e r)) :
    (Module.Finite R' A' → Module.Finite R A) ∧
      (Algebra.FormallyUnramified R' A' → Algebra.FormallyUnramified R A) := by
  let : Algebra R R' := e.toRingHom.toAlgebra
  let : Algebra R A' := ((algebraMap R' A').comp e.toRingHom).toAlgebra
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ' : A ≃ₐ[R] A' := { ψ with commutes' := h }
  have hs : Function.Surjective (algebraMap R R') := e.surjective
  constructor
  · intro _
    have : Module.Finite R R' := Module.Finite.of_surjective (Algebra.linearMap R R') hs
    have : Module.Finite R A' := Module.Finite.trans R' A'
    exact Module.Finite.equiv ψ'.symm.toLinearEquiv
  · intro _
    have : Algebra.FormallyUnramified R R' :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId R R') hs
    have : Algebra.FormallyUnramified R A' := Algebra.FormallyUnramified.comp R R' A'
    exact Algebra.FormallyUnramified.of_equiv ψ'.symm

end AuxNs5063

theorem AuxNs5063 : auxDef_294 := by
  intro b h_step_41516 h_step_10328 F K _ _ _ _ g w O j hO hg ht hg0 T I hI hD
  obtain ⟨ι, μ, O', B, hdisc, h_step_27837, hB, h_step_26873, aux_sym_4595, hfin, h_step_51652⟩ := hD
  have e : O' = O.toSubring := Subring.ext fun a => (h_step_27837 a).trans (hO a).symm
  subst e
  obtain ⟨V, φ, hfoc, hV⟩ := h_step_10328 F K g w O j hO hg ht hg0 ι μ B hdisc hB h_step_26873 aux_sym_4595
  obtain ⟨aux_sym_446, -, -, -⟩ := h_step_41516 F K g w O j hO hg ht V φ hfoc
  have hreg := (b.aux_sym_2113 F K g j hg ht).1
  refine ⟨V, φ, hfoc, ?_⟩
  have hmem : ∀ c : aux_sym_354 O φ.1, j c.1 ∈ regularOff_2 j := fun c =>
    (hreg _).2 ⟨c.1, ((aux_sym_446 c.1).1 c.2).1, rfl⟩
  have h_step_33645 : ∀ c : aux_sym_354 O φ.1, (⟨j c.1, hmem c⟩ : regularOff_2 j) ∈ B := fun c =>
    (hV c.1 _ rfl).2 ((aux_sym_446 c.1).1 c.2).2
  let aux_sym_2052 : aux_sym_354 O φ.1 →+* B :=
    { toFun := fun c => ⟨⟨j c.1, hmem c⟩, h_step_33645 c⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hinj : Function.Injective aux_sym_2052 := fun x y hxy => by
    have := congrArg (fun z : B => z.1.1) hxy
    exact Subtype.ext (j.toRingHom.injective this)
  have hsurj : Function.Surjective aux_sym_2052 := by
    intro z
    obtain ⟨f, hf, hfz⟩ := (hreg z.1.1).1 z.1.2
    have h_step_6581 : f ∈ V := (hV f z.1 hfz).1 z.2
    exact ⟨⟨f, (aux_sym_446 f).2 ⟨hf, h_step_6581⟩⟩, Subtype.ext (Subtype.ext hfz)⟩
  let ψ := RingEquiv.ofBijective aux_sym_2052 ⟨hinj, hsurj⟩
  let J : Ideal (aux_sym_354 O φ.1) := (I.comap B.val).comap (ψ : aux_sym_354 O φ.1 →+* B)
  have aux_sym_5952 : I.comap B.val = J.map (ψ : aux_sym_354 O φ.1 →+* B) :=
    (Ideal.map_comap_of_surjective (ψ : aux_sym_354 O φ.1 →+* B) ψ.surjective _).symm
  let Q := Ideal.quotientEquiv J (I.comap B.val) ψ aux_sym_5952
  let e : O ≃+* O.toSubring :=
    { toFun := fun a => ⟨a.1, a.2⟩, invFun := fun a => ⟨a.1, a.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  have hc : ∀ r, Q (algebraMap O _ r) = algebraMap O.toSubring _ (e r) := by
    intro r
    show Q (Ideal.Quotient.mk J (algebraMap O _ r)) =
      Ideal.Quotient.mk (I.comap B.val) (algebraMap O.toSubring B (e r))
    rw [Ideal.quotientEquiv_mk]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    show j (algebraMap F K r.1) = algebraMap F _ r.1
    exact j.commutes r.1
  exact ⟨J, fun c => hI c.1 (ψ c).1 rfl, (AuxNs5063.transfer e Q hc).1 hfin,
    (AuxNs5063.transfer e Q hc).2 h_step_51652⟩

end aux_sym_5167.AuxNs2369
