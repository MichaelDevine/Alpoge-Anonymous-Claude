module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs1328

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {κ : Type} {N n m : ℕ} {R S : Type} [CommRing R] [CommRing S] {L : ArtinGaloisNs1328 κ R} {t : CoreArithmeticNs704 κ N R}

theorem ArtinGaloisNs1328.poly_eq_lem_250 (L : ArtinGaloisNs1328 κ R) (f : R →+* S) : (L.schemesCurvesDef_528 f).mvpolyPolyDef_630 = L.mvpolyPolyDef_630.map f := by
  simp [ArtinGaloisNs1328.mvpolyPolyDef_630, ArtinGaloisNs1328.schemesCurvesDef_528, Polynomial.map_mul, Polynomial.map_sub]

theorem ArtinGaloisNs1328.ArtinGaloisNs664.map (h : L.ArtinGaloisNs664 n m) (f : R →+* S) : (L.schemesCurvesDef_528 f).ArtinGaloisNs664 n m := by
  refine ⟨h.val_fld_782.map (mapRingHom f), h.val_fld_1472.map f, ?_⟩
  simp only [ArtinGaloisNs1328.schemesCurvesDef_528]
  rw [← map_mul, h.unit, map_one]

theorem CoreArithmeticNs704.matrix_eq_lem_46 {T : Type} [CommRing T] (t : CoreArithmeticNs704 κ N R) (f : R →+* S) (g : S →+* T) :
    (t.schemesCurvesDef_528 f).schemesCurvesDef_528 g = t.schemesCurvesDef_528 (g.comp f) := by
  simp only [CoreArithmeticNs704.schemesCurvesDef_528, Polynomial.map_map, mapRingHom_comp]

theorem CoreArithmeticNs704.core_arithmetic_eq_lem_13758 [Finite κ] (t : CoreArithmeticNs704 κ N R) : t.coeffDef_2.Finite := by
  exact (Set.finite_iUnion fun c => coeff_nat_deg_le_lem_18 (t.χ c)).union
    (Set.finite_iUnion fun γ => coeff_nat_deg_le_lem_128 (t.τ γ))

theorem CoreArithmeticNs704.core_arithmetic_exists_lem_1000 (t : CoreArithmeticNs704 κ N R) (f : R →+* S) : (t.schemesCurvesDef_528 f).coeffDef_2 = f '' t.coeffDef_2 := by
  simp only [CoreArithmeticNs704.coeffDef_2, CoreArithmeticNs704.schemesCurvesDef_528, coeff_exists_lem_8, coeff_eq_lem_984, Set.image_union, Set.image_iUnion]

theorem CoreArithmeticNs704.mvpoly_poly_eq_lem_2260 {A : Subring R} (h : t.coeffDef_2 ⊆ A) :
    ∃ t' : CoreArithmeticNs704 κ N A, t'.schemesCurvesDef_528 A.subtype = t := by
  choose χ' hχ' using fun c => core_arithmetic_eq_lem_14552 (A := A) (q := t.χ c) fun x hx =>
    h (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩))
  choose τ' hτ' using fun γ => Arithmetic2.CurveReduction.mvpoly_poly_eq_lem_2260 (A := A) (q := t.τ γ) fun x hx =>
    h (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩))
  refine ⟨⟨χ', τ'⟩, ?_⟩
  cases t
  simp only [CoreArithmeticNs704.schemesCurvesDef_528, hχ', hτ']

private theorem coeff_sum_mem_lem_94 (t : CoreArithmeticNs704 κ N R) (L : ArtinGaloisNs1328 κ R) (f : R →+* S) (c : κ) :
    (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.mvpolyPolyDef_630) * L.num c ^ j *
      C (L.D.comp L.mvpolyPolyDef_630) ^ (L.wt c * (n * m - j))).map (mapRingHom f) =
    ∑ j ∈ Finset.range (n * m + 1), C ((((t.schemesCurvesDef_528 f).χ c).coeff j).comp (L.schemesCurvesDef_528 f).mvpolyPolyDef_630) *
      (L.schemesCurvesDef_528 f).num c ^ j *
        C ((L.schemesCurvesDef_528 f).D.comp (L.schemesCurvesDef_528 f).mvpolyPolyDef_630) ^ ((L.schemesCurvesDef_528 f).wt c * (n * m - j)) := by
  rw [ArtinGaloisNs1328.poly_eq_lem_250]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, coe_mapRingHom,
    Polynomial.map_comp, CoreArithmeticNs704.schemesCurvesDef_528, ArtinGaloisNs1328.schemesCurvesDef_528, coeff_map]

private theorem sum_prod_eq_lem_88 [Fintype κ] (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m) (t : CoreArithmeticNs704 κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.schemesCurvesDef_528 f).τ γ * (L.schemesCurvesDef_528 f).D ^ (∑ c, (L.schemesCurvesDef_528 f).wt c * γ c) ∧
    ((IsArtinGaloisLtPred10 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (IsArtinGaloisLtPred10 n m (L.schemesCurvesDef_528 f).G (L.schemesCurvesDef_528 f).π (∏ c, (L.schemesCurvesDef_528 f).num c ^ (γ c : ℕ))).comp
        (C (L.schemesCurvesDef_528 f).ρ * X + C (L.schemesCurvesDef_528 f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, CoreArithmeticNs704.schemesCurvesDef_528, ArtinGaloisNs1328.schemesCurvesDef_528], ?_⟩
  have hP : (∏ c, (L.schemesCurvesDef_528 f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, ArtinGaloisNs1328.schemesCurvesDef_528]
  rw [hP, show (L.schemesCurvesDef_528 f).G = L.G.map (mapRingHom f) from rfl, show (L.schemesCurvesDef_528 f).π = L.π.map f from rfl,
    artin_galois_eq_lem_7910 f hm hL.val_fld_782.coeff_le_lem_2 hL.val_fld_1472, Polynomial.map_comp]
  simp [ArtinGaloisNs1328.schemesCurvesDef_528]

variable [Fintype κ]

theorem CoreArithmeticNs704.CoreArithmeticNs294.map (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m) (h : t.CoreArithmeticNs294 L n m) (f : R →+* S) :
    (t.schemesCurvesDef_528 f).CoreArithmeticNs294 (L.schemesCurvesDef_528 f) n m := by
  refine ⟨fun c => (h.monic c).map (mapRingHom f), fun c => ?_, fun γ => ?_⟩
  · rw [← coeff_sum_mem_lem_94]
    exact Polynomial.map_dvd _ (h.eqn c)
  · obtain ⟨h1, h2⟩ := sum_prod_eq_lem_88 hm hL t f γ
    rw [← h1, ← h2, h.trace γ]

theorem CoreArithmeticNs704.CoreArithmeticNs294.core_arithmetic_prop_lem_704 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : CoreArithmeticNs1260 f) (hm : 0 < m) (hL : L.ArtinGaloisNs664 n m)
    (h : ∀ o, (t.schemesCurvesDef_528 (f o)).CoreArithmeticNs294 (L.schemesCurvesDef_528 (f o)) n m) : t.CoreArithmeticNs294 L n m := by
  refine ⟨fun c => hf.polynomial.polynomial_rings_prop_lem_1958 fun o => (h o).monic c, fun c => ?_, fun γ => ?_⟩
  · refine hf.polynomial.discr_finrank_dvd_lem hL.val_fld_782.coeff_le_lem_2 fun o => ?_
    rw [coeff_sum_mem_lem_94]
    exact (h o).eqn c
  · refine hf.polynomial.eq fun o => ?_
    obtain ⟨h1, h2⟩ := sum_prod_eq_lem_88 hm hL t (f o) γ
    simp only [coe_mapRingHom]
    rw [h1, h2]
    exact (h o).trace γ

end Arithmetic2.CurveReduction
