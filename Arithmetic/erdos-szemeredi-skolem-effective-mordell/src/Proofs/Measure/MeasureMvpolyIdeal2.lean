module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {h' h : R}

private abbrev subalgebraDef_34 (hle : aux_decl_45 K h' ≤ aux_decl_45 K h) : Algebra (aux_decl_45 K h') (aux_decl_45 K h) :=
  (Subalgebra.inclusion hle).toRingHom.toAlgebra

private theorem aux_lem_14040 (hle : aux_decl_45 K h' ≤ aux_decl_45 K h)
    [IsLocalization.Away h (aux_decl_45 K h)] :
    letI := subalgebraDef_34 hle
    IsLocalization.Away (algebraMap R (aux_decl_45 K h') h) (aux_decl_45 K h) := by
  let := subalgebraDef_34 hle
  have hR (r : R) : algebraMap (aux_decl_45 K h') (aux_decl_45 K h) (algebraMap R _ r) = algebraMap R _ r := rfl
  refine ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [hR] using (IsLocalization.Away.algebraMap_isUnit (S := aux_decl_45 K h) h).pow n
  · obtain ⟨⟨r, _, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨⟨algebraMap R _ r, _, n, rfl⟩, by simpa [hR] using hz⟩
  · simp [Subalgebra.inclusion_injective hle hab]

private theorem aux_eq_lem_9704 {A B ι ν : Type} [CommRing A] [CommRing B] [Algebra A K] [Algebra B K]
    {g : ℕ} {y : ι → K} (P : AuxNs1344 A ν g y) (P' : AuxNs1344 B ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.fld_1612 = P.fld_1612)
    (aux_sym_6589 : P'.volume = P.volume) (E : Fin g → ν) (j : Fin g) (v : K) :
    P'.field E j v = P.field E j v := by
  simp [AuxNs1344.field, AuxNs1344.aux_sym_9082, hd, hc, aux_sym_6589]

theorem aux_lem_13186 : auxDef_612 := by
  intro hA hC hP hR hF hN hW hV R K _ _ _ g F i E h hh hdvd
  obtain ⟨hloc, hsub⟩ := hA R K F.injective h hh
  have hle := hsub _ (dvd_of_mul_right_dvd hdvd)
  let := subalgebraDef_34 hle
  have : IsScalarTower (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K := .of_algebraMap_eq fun _ => rfl
  have := aux_lem_14040 hle
  set M := Submonoid.powers (algebraMap R (aux_decl_45 K (F.den i)) h)
  obtain ⟨P, hd, hc, aux_sym_6589, hm, hf⟩ :=
    hP (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K _ _ M g F.coord (F.fld_1200 i)
  obtain ⟨l, hl, hs⟩ :=
    hF (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K _ _ M F.coord _ (F.form i) (F.sum_fld_4 i)
  have hl' (f : F.AuxNs781) (t : K) (ht ht') :
      l f ⟨t, ht'⟩ = algebraMap (aux_decl_45 K (F.den i)) (aux_decl_45 K h) (F.form i f ⟨t, ht⟩) := by
    obtain ⟨_, e⟩ := hl f t ht
    exact e
  have hunit : IsUnit (algebraMap R (aux_decl_45 K h) h) := IsLocalization.Away.algebraMap_isUnit h
  have := F.fld_2353 i
  have : Algebra.FormallySmooth (aux_decl_45 K (F.den i)) (aux_decl_45 K h) := .of_isLocalization M
  refine ⟨{
    base := E
    fld_1200 := P
    deriv_eq := fun j f => (hd j f).trans (F.deriv_fld_2 i j f)
    fld_2633 := hc.trans (F.fld_2086 i)
    aux_sym_3572 := aux_sym_6589.trans (F.measure_fld_2 i)
    aux_sym_4906 := fun E => by rw [hm, F.aux_sym_6143]; rfl
    fld_1266 := by
      rw [hm, F.aux_sym_6143]
      exact (isUnit_of_dvd_unit (map_dvd _ (dvd_of_mul_left_dvd hdvd)) hunit :)
    injective := Subtype.val_injective
    smooth := fun c => (hC (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K _ M F.coord).1 c (F.smooth i c)
    faithful := fun c => hf c (F.faithful i c)
    aux_sym_6678 := (hR (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K _ M F.coord).2 (F.aux_sym_6678 i)
    aux_sym_597 := fun T _ _ q m hm => by
      let : Algebra (aux_decl_45 K (F.den i)) T :=
        ((algebraMap (aux_decl_45 K h) T).comp (algebraMap (aux_decl_45 K (F.den i)) (aux_decl_45 K h))).toAlgebra
      rw [mvpolyIdealAlgHomDef_19, (hR (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K _ M F.coord).1, mvpolyIdealAlgHomDef_19,
        Ideal.map_map]
      convert hV _ T _ _ q m (F.aux_sym_597 i T q m hm) using 2
      exact RingHom.ext (map_map _ _)
    rank_le := hN (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K _ M F.coord _ _ Subtype.val_injective
      Subtype.val_injective (F.finrank_eq i)
    form := l
    fld_1752 := fun f γ => by rw [hl' f _ (aux_sym_4486 _ _ _), F.fld_1752]; rfl
    sum_fld_4 := hs
    independent := fun A _ x hb => by
      obtain ⟨β, hβ⟩ := F.independent i A (x.comp (algebraMap _ _)) hb
      refine ⟨β, ?_⟩
      convert hβ using 3 with b f
      simp only [RingHom.comp_apply, aux_eq_lem_9704 _ _ hd hc aux_sym_6589]
      rw [← hl']
    exists_point := fun A _ x => by
      obtain ⟨e, he⟩ := F.exists_point i A (x.comp (algebraMap _ _))
      exact (hC (aux_decl_45 K (F.den i)) (aux_decl_45 K h) K _ M F.coord).2.2 A F.origin x e he
    fld_1221 := .comp ℤ (aux_decl_45 K (F.den i)) (aux_decl_45 K h)
    fld_2353 := .of_isLocalization (Submonoid.powers h)
    aux_sym_9004 := fun f => (hW (aux_decl_45 K (F.den i)) (aux_decl_45 K h) _ M _ _ (F.aux_sym_9004 i f)).some }, rfl⟩

end aux_sym_5167.aux_sym_6953.AuxNs1443
