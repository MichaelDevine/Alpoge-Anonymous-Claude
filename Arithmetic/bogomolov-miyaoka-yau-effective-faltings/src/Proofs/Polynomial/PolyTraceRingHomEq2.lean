module
public import Proofs.IntermediateField.IntermediateFieldPolyTraceDefs

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {κ : Type} {N n m : ℕ} {R S : Type} [CommRing R] [CommRing S] {L : AuxNs3029 κ R} {t : AuxNs1363 κ N R}

theorem AuxNs3029.eq_of_ring_hom_lem_328 (L : AuxNs3029 κ R) (f : R →+* S) : (L.ringHomDef_94 f).aux_sym_4650 = L.aux_sym_4650.map f := by
  simp [AuxNs3029.aux_sym_4650, AuxNs3029.ringHomDef_94, Polynomial.map_mul, Polynomial.map_sub]

theorem AuxNs3029.AuxNs1637.map (h : L.AuxNs1637 n m) (f : R →+* S) : (L.ringHomDef_94 f).AuxNs1637 n m := by
  refine ⟨h.fld_362.map (mapRingHom f), h.fld_672.map f, ?_⟩
  simp only [AuxNs3029.ringHomDef_94]
  rw [← map_mul, h.unit, map_one]

theorem AuxNs1363.aux_eq_lem_195 {T : Type} [CommRing T] (t : AuxNs1363 κ N R) (f : R →+* S) (g : S →+* T) :
    (t.ringHomDef_94 f).ringHomDef_94 g = t.ringHomDef_94 (g.comp f) := by
  simp only [AuxNs1363.ringHomDef_94, Polynomial.map_map, mapRingHom_comp]

theorem AuxNs1363.aux_lem_17765 [Finite κ] (t : AuxNs1363 κ N R) : t.aux_decl_325.Finite := by
  exact (Set.finite_iUnion fun c => of_poly_lem_76 (t.χ c)).union
    (Set.finite_iUnion fun γ => of_poly_lem_269 (t.τ γ))

theorem AuxNs1363.eq_of_ring_hom_lem_320 (t : AuxNs1363 κ N R) (f : R →+* S) : (t.ringHomDef_94 f).aux_decl_325 = f '' t.aux_decl_325 := by
  simp only [AuxNs1363.aux_decl_325, AuxNs1363.ringHomDef_94, eq_of_poly_ring_hom_lem_2, eq_of_poly_ring_hom_lem_61, Set.image_union, Set.image_iUnion]

theorem AuxNs1363.aux_eq_lem_14136 {A : Subring R} (h : t.aux_decl_325 ⊆ A) :
    ∃ t' : AuxNs1363 κ N A, t'.ringHomDef_94 A.subtype = t := by
  choose χ' hχ' using fun c => poly_eq_of_subring_lem (A := A) (q := t.χ c) fun x hx =>
    h (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩))
  choose τ' hτ' using fun γ => aux_sym_5167.aux_sym_3096.aux_eq_lem_14136 (A := A) (q := t.τ γ) fun x hx =>
    h (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩))
  refine ⟨⟨χ', τ'⟩, ?_⟩
  cases t
  simp only [AuxNs1363.ringHomDef_94, hχ', hτ']

private theorem finset_coeff_mem_of_ring_hom_lem (t : AuxNs1363 κ N R) (L : AuxNs3029 κ R) (f : R →+* S) (c : κ) :
    (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.aux_sym_4650) * L.num c ^ j *
      C (L.D.comp L.aux_sym_4650) ^ (L.wt c * (n * m - j))).map (mapRingHom f) =
    ∑ j ∈ Finset.range (n * m + 1), C ((((t.ringHomDef_94 f).χ c).coeff j).comp (L.ringHomDef_94 f).aux_sym_4650) *
      (L.ringHomDef_94 f).num c ^ j *
        C ((L.ringHomDef_94 f).D.comp (L.ringHomDef_94 f).aux_sym_4650) ^ ((L.ringHomDef_94 f).wt c * (n * m - j)) := by
  rw [AuxNs3029.eq_of_ring_hom_lem_328]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, coe_mapRingHom,
    Polynomial.map_comp, AuxNs1363.ringHomDef_94, AuxNs3029.ringHomDef_94, coeff_map]

private theorem sum_prod_of_ring_hom_lem [Fintype κ] (hm : 0 < m) (hL : L.AuxNs1637 n m) (t : AuxNs1363 κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.ringHomDef_94 f).τ γ * (L.ringHomDef_94 f).D ^ (∑ c, (L.ringHomDef_94 f).wt c * γ c) ∧
    ((polyDef_28 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (polyDef_28 n m (L.ringHomDef_94 f).G (L.ringHomDef_94 f).π (∏ c, (L.ringHomDef_94 f).num c ^ (γ c : ℕ))).comp
        (C (L.ringHomDef_94 f).ρ * X + C (L.ringHomDef_94 f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, AuxNs1363.ringHomDef_94, AuxNs3029.ringHomDef_94], ?_⟩
  have hP : (∏ c, (L.ringHomDef_94 f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, AuxNs3029.ringHomDef_94]
  rw [hP, show (L.ringHomDef_94 f).G = L.G.map (mapRingHom f) from rfl, show (L.ringHomDef_94 f).π = L.π.map f from rfl,
    eq_of_poly_ring_hom_lem_44 f hm hL.fld_362.aux_decl_332 hL.fld_672, Polynomial.map_comp]
  simp [AuxNs3029.ringHomDef_94]

variable [Fintype κ]

theorem AuxNs1363.AuxNs545.map (hm : 0 < m) (hL : L.AuxNs1637 n m) (h : t.AuxNs545 L n m) (f : R →+* S) :
    (t.ringHomDef_94 f).AuxNs545 (L.ringHomDef_94 f) n m := by
  refine ⟨fun c => (h.monic c).map (mapRingHom f), fun c => ?_, fun γ => ?_⟩
  · rw [← finset_coeff_mem_of_ring_hom_lem]
    exact Polynomial.map_dvd _ (h.eqn c)
  · obtain ⟨h1, h2⟩ := sum_prod_of_ring_hom_lem hm hL t f γ
    rw [← h1, ← h2, h.trace γ]

theorem AuxNs1363.AuxNs545.of_ring_hom_lem_44 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : AuxNs2235 f) (hm : 0 < m) (hL : L.AuxNs1637 n m)
    (h : ∀ o, (t.ringHomDef_94 (f o)).AuxNs545 (L.ringHomDef_94 (f o)) n m) : t.AuxNs545 L n m := by
  refine ⟨fun c => hf.polynomial.of_poly_lem_288 fun o => (h o).monic c, fun c => ?_, fun γ => ?_⟩
  · refine hf.polynomial.aux_sym_148 hL.fld_362.aux_decl_332 fun o => ?_
    rw [finset_coeff_mem_of_ring_hom_lem]
    exact (h o).eqn c
  · refine hf.polynomial.eq fun o => ?_
    obtain ⟨h1, h2⟩ := sum_prod_of_ring_hom_lem hm hL t (f o) γ
    simp only [coe_mapRingHom]
    rw [h1, h2]
    exact (h o).trace γ

end aux_sym_5167.aux_sym_3096
