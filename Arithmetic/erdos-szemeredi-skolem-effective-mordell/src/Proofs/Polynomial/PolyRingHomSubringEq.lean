module
public import Proofs.Polynomial.PolyRingHomSubringLt
public import Proofs.Polynomial.PolyRingHomFinset7

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {R S : Type} [CommRing R] [CommRing S]

namespace AuxNs484

variable (P : AuxNs484 R) (b : AuxNs1848 s R) (A B : s.σ.Γ) (e : ℕ)

theorem eq_of_ring_hom_lem_47 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.ringHomDef_94 f).ringHomDef_94 g = P.ringHomDef_94 (g.comp f) := by
  simp only [AuxNs484.ringHomDef_94, Polynomial.map_map, mapRingHom_comp, RingHom.comp_apply]

theorem eq_of_ring_hom_lem_337 (f : R →+* S) : (P.ringHomDef_94 f).polyCoeffDef_32 = P.polyCoeffDef_32.map f := by
  simp only [polyCoeffDef_32, AuxNs484.ringHomDef_94, coeff_map, coe_mapRingHom, Polynomial.map_mul, map_C]

theorem aux_lem_29128 : (P.aux_sym_69 b A e).Finite := by
  exact (((((((((of_poly_lem_76 _).union (of_poly_lem_76 _)).union (of_poly_lem_76 _)).union
    (of_poly_lem_76 _)).union (of_poly_lem_76 _)).union (of_poly_lem_269 _)).union (of_poly_lem_269 _)).union
      (of_poly_lem_269 _)).union (Set.finite_iUnion fun _ => of_poly_lem_76 _)).insert _

theorem eq_of_ring_hom_lem_28 (f : R →+* S) : (P.ringHomDef_94 f).aux_sym_69 (b.ringHomDef_94 f) A e = f '' P.aux_sym_69 b A e := by
  have hG : (b.aux_sym_4716 A).Monic := AuxNs38.poly_lem_7 b.core A
  simp only [aux_sym_69, Set.image_insert_eq, Set.image_union, Set.image_iUnion, ← eq_of_poly_ring_hom_lem_2, ← eq_of_poly_ring_hom_lem_61,
    AuxNs1848.aux_eq_lem_865, AuxNs1848.aux_eq_lem_6479, eq_of_ring_hom_lem_337, ← Polynomial.map_pow,
    ← map_modByMonic _ hG]
  rfl

theorem subring_eq_lem_6 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ P' : AuxNs484 A, P'.ringHomDef_94 A.subtype = P := by
  refine ⟨polyCoeffDef_23 P.num ∪ polyCoeffDef_23 P.den ∪ polyCoeffDef_23 P.fld_2484 ∪ polyCoeffDef_23 P.fld_918 ∪
    coeffDef_19 P.n ∪ coeffDef_19 P.fld_1584 ∪ coeffDef_19 P.a ∪ polyCoeffDef_23 P.χ ∪ {P.lcInv}, ?_, fun A hA => ?_⟩
  · exact ((((((((of_poly_lem_76 _).union (of_poly_lem_76 _)).union (of_poly_lem_76 _)).union
      (of_poly_lem_76 _)).union (of_poly_lem_269 _)).union (of_poly_lem_269 _)).union (of_poly_lem_269 _)).union
        (of_poly_lem_76 _)).union (Set.finite_singleton _)
  simp only [Set.union_subset_iff, Set.singleton_subset_iff] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, aux_sym_10106⟩, h7⟩, h_step_21241⟩, h_step_256⟩ := hA
  obtain ⟨num, hnum⟩ := poly_eq_of_subring_lem h1
  obtain ⟨den, hden⟩ := poly_eq_of_subring_lem h2
  obtain ⟨pc, hpc⟩ := poly_eq_of_subring_lem h3
  obtain ⟨aux_sym_1733, hwc⟩ := poly_eq_of_subring_lem h4
  obtain ⟨n, hn⟩ := aux_eq_lem_14136 h5
  obtain ⟨w, hw⟩ := aux_eq_lem_14136 aux_sym_10106
  obtain ⟨a, ha⟩ := aux_eq_lem_14136 h7
  obtain ⟨χ, hχ⟩ := poly_eq_of_subring_lem h_step_21241
  refine ⟨⟨num, den, pc, aux_sym_1733, n, w, P.fld_462, a, χ, ⟨P.lcInv, h_step_256⟩⟩, ?_⟩
  simp only [AuxNs484.ringHomDef_94, hnum, hden, hpc, hwc, hn, hw, ha, hχ, Subring.coe_subtype]

variable {P b A B e}

theorem AuxNs5487.map (h : P.AuxNs5487 b A B e) (f : R →+* S) :
    (P.ringHomDef_94 f).AuxNs5487 (b.ringHomDef_94 f) A B e := by
  have hE : (b.ringHomDef_94 f).aux_sym_4716 = fun c => (b.aux_sym_4716 c).map (mapRingHom f) :=
    funext (AuxNs1848.aux_eq_lem_865 b f)
  have hN : (b.ringHomDef_94 f).aux_sym_1845 A = fun t => (b.aux_sym_1845 A t).map (mapRingHom f) :=
    funext (AuxNs1848.aux_eq_lem_6479 b f A)
  have hD {x y : R[X][Y]} (hxy : x ∣ y) : x.map (mapRingHom f) ∣ y.map (mapRingHom f) :=
    Polynomial.map_dvd _ hxy
  refine ⟨?_, h.nonzero.map f, ?_, ?_, h.fld_2830.map _, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hE, hN]
    simpa [AuxNs484.ringHomDef_94] using hD h.fraction
  · rw [hE]
    simpa [AuxNs484.ringHomDef_94, derivative_map] using hD h.polar
  · rw [hE, eq_of_ring_hom_lem_337]
    simpa [AuxNs484.ringHomDef_94, of_poly_ring_hom_lem_12] using hD h.wronskian
  · simp only [AuxNs484.ringHomDef_94, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h.poly_coeff_fld j)
  · rw [hE, hN]
    simpa [AuxNs484.ringHomDef_94, Polynomial.map_sum, AuxNs38.of_poly_ring_hom_lem_34] using hD h.eqn
  · rw [eq_of_ring_hom_lem_337]
    exact h.aux_sym_9797.map f
  · rw [eq_of_ring_hom_lem_337]
    simpa [AuxNs484.ringHomDef_94] using Polynomial.map_dvd f h.aux_sym_1393

theorem AuxNs5487.of_ring_hom_lem_44 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : AuxNs2235 f)
    (h : ∀ o, (P.ringHomDef_94 (f o)).AuxNs5487 (b.ringHomDef_94 (f o)) A B e) : P.AuxNs5487 b A B e := by
  have hF := hf.polynomial
  have hG : (b.aux_sym_4716 A).Monic := AuxNs38.poly_lem_7 b.core A
  have hE (o : Ω) : (b.ringHomDef_94 (f o)).aux_sym_4716 = fun c => (b.aux_sym_4716 c).map (mapRingHom (f o)) :=
    funext (AuxNs1848.aux_eq_lem_865 b (f o))
  have hN (o : Ω) : (b.ringHomDef_94 (f o)).aux_sym_1845 A = fun t => (b.aux_sym_1845 A t).map (mapRingHom (f o)) :=
    funext (AuxNs1848.aux_eq_lem_6479 b (f o) A)
  have hnorm : AuxNs5820 (s.σ.auxDef_1669 * s.σ.auxDef_1669) P.polyCoeffDef_32 :=
    hf.of_poly_lem_288 fun o => eq_of_ring_hom_lem_337 P (f o) ▸ (h o).aux_sym_9797
  refine ⟨hF.aux_sym_148 hG fun o => ?_, hf.of_poly_lem_214 fun o => (h o).nonzero, hF.aux_sym_148 hG fun o => ?_,
    hF.aux_sym_148 hG fun o => ?_, hF.of_poly_lem_288 fun o => (h o).fld_2830, fun j => hf.poly_le_lem_3 fun o => ?_,
    hF.aux_sym_148 hG fun o => ?_, hnorm, hf.aux_sym_148 (hnorm.aux_decl_332.pow e) fun o => ?_⟩
  · have h1 := (h o).fraction
    rw [hE, hN] at h1
    simpa [AuxNs484.ringHomDef_94] using h1
  · have h1 := (h o).polar
    rw [hE] at h1
    simpa [AuxNs484.ringHomDef_94, derivative_map] using h1
  · have h1 := (h o).wronskian
    rw [hE, eq_of_ring_hom_lem_337] at h1
    simpa [AuxNs484.ringHomDef_94, of_poly_ring_hom_lem_12] using h1
  · simpa [AuxNs484.ringHomDef_94, coeff_map] using (h o).poly_coeff_fld j
  · have h1 := (h o).eqn
    rw [hE, hN] at h1
    simpa [AuxNs484.ringHomDef_94, Polynomial.map_sum, AuxNs38.of_poly_ring_hom_lem_34] using h1
  · have h1 := (h o).aux_sym_1393
    rw [eq_of_ring_hom_lem_337] at h1
    simpa [AuxNs484.ringHomDef_94] using h1

end AuxNs484

end aux_sym_5167.aux_sym_3096
