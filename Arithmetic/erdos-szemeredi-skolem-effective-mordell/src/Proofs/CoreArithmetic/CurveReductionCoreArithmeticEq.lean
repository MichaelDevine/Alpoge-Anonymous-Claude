module
public import Proofs.CoreArithmetic.CurveReductionAbsLt340
public import Proofs.CoreArithmetic.CurveReductionMvpolyPolyNat

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {R S : Type} [CommRing R] [CommRing S]

namespace CoreArithmeticNs244

variable (P : CoreArithmeticNs244 R) (b : CoreArithmeticNs1012 s R) (A B : s.σ.Γ) (e : ℕ)

theorem core_arithmetic_eq_lem_2474 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.schemesCurvesDef_528 f).schemesCurvesDef_528 g = P.schemesCurvesDef_528 (g.comp f) := by
  simp only [CoreArithmeticNs244.schemesCurvesDef_528, Polynomial.map_map, mapRingHom_comp, RingHom.comp_apply]

theorem poly_coeff_eq_lem_42 (f : R →+* S) : (P.schemesCurvesDef_528 f).coeffDef_66 = P.coeffDef_66.map f := by
  simp only [coeffDef_66, CoreArithmeticNs244.schemesCurvesDef_528, coeff_map, coe_mapRingHom, Polynomial.map_mul, map_C]

theorem core_arithmetic_eq_lem_22520 : (P.core_arithmetic_le_lem_12 b A e).Finite := by
  exact (((((((((coeff_nat_deg_le_lem_18 _).union (coeff_nat_deg_le_lem_18 _)).union (coeff_nat_deg_le_lem_18 _)).union
    (coeff_nat_deg_le_lem_18 _)).union (coeff_nat_deg_le_lem_18 _)).union (coeff_nat_deg_le_lem_128 _)).union (coeff_nat_deg_le_lem_128 _)).union
      (coeff_nat_deg_le_lem_128 _)).union (Set.finite_iUnion fun _ => coeff_nat_deg_le_lem_18 _)).insert _

theorem core_arithmetic_eq_lem_1530 (f : R →+* S) : (P.schemesCurvesDef_528 f).core_arithmetic_le_lem_12 (b.schemesCurvesDef_528 f) A e = f '' P.core_arithmetic_le_lem_12 b A e := by
  have hG : (b.mvpolyPolyDef_636 A).Monic := WittSubspaceNs8.nat_deg_eq_lem_10 b.core A
  simp only [core_arithmetic_le_lem_12, Set.image_insert_eq, Set.image_union, Set.image_iUnion, ← coeff_exists_lem_8, ← coeff_eq_lem_984,
    CoreArithmeticNs1012.core_arithmetic_eq_lem_1166, CoreArithmeticNs1012.core_arithmetic_eq_lem_10068, poly_coeff_eq_lem_42, ← Polynomial.map_pow,
    ← map_modByMonic _ hG]
  rfl

theorem core_arithmetic_eq_lem_16360 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ P' : CoreArithmeticNs244 A, P'.schemesCurvesDef_528 A.subtype = P := by
  refine ⟨coeffDef_48 P.num ∪ coeffDef_48 P.den ∪ coeffDef_48 P.prop_fld_1980 ∪ coeffDef_48 P.prop_fld_684 ∪
    mvpolyPolyDef_422 P.n ∪ mvpolyPolyDef_422 P.prop_fld_1234 ∪ mvpolyPolyDef_422 P.a ∪ coeffDef_48 P.χ ∪ {P.lcInv}, ?_, fun A hA => ?_⟩
  · exact ((((((((coeff_nat_deg_le_lem_18 _).union (coeff_nat_deg_le_lem_18 _)).union (coeff_nat_deg_le_lem_18 _)).union
      (coeff_nat_deg_le_lem_18 _)).union (coeff_nat_deg_le_lem_128 _)).union (coeff_nat_deg_le_lem_128 _)).union (coeff_nat_deg_le_lem_128 _)).union
        (coeff_nat_deg_le_lem_18 _)).union (Set.finite_singleton _)
  simp only [Set.union_subset_iff, Set.singleton_subset_iff] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, core_arithmetic_eq_lem_23628⟩, h7⟩, h_dvd_hyp_98⟩, h_eq_hyp_32⟩ := hA
  obtain ⟨num, hnum⟩ := core_arithmetic_eq_lem_14552 h1
  obtain ⟨den, hden⟩ := core_arithmetic_eq_lem_14552 h2
  obtain ⟨pc, hpc⟩ := core_arithmetic_eq_lem_14552 h3
  obtain ⟨cont_eq_lem_72, hwc⟩ := core_arithmetic_eq_lem_14552 h4
  obtain ⟨n, hn⟩ := mvpoly_poly_eq_lem_2260 h5
  obtain ⟨w, hw⟩ := mvpoly_poly_eq_lem_2260 core_arithmetic_eq_lem_23628
  obtain ⟨a, ha⟩ := mvpoly_poly_eq_lem_2260 h7
  obtain ⟨χ, hχ⟩ := core_arithmetic_eq_lem_14552 h_dvd_hyp_98
  refine ⟨⟨num, den, pc, cont_eq_lem_72, n, w, P.prop_fld_352, a, χ, ⟨P.lcInv, h_eq_hyp_32⟩⟩, ?_⟩
  simp only [CoreArithmeticNs244.schemesCurvesDef_528, hnum, hden, hpc, hwc, hn, hw, ha, hχ, Subring.coe_subtype]

variable {P b A B e}

theorem ArtinGaloisNs2492.map (h : P.ArtinGaloisNs2492 b A B e) (f : R →+* S) :
    (P.schemesCurvesDef_528 f).ArtinGaloisNs2492 (b.schemesCurvesDef_528 f) A B e := by
  have hE : (b.schemesCurvesDef_528 f).mvpolyPolyDef_636 = fun c => (b.mvpolyPolyDef_636 c).map (mapRingHom f) :=
    funext (CoreArithmeticNs1012.core_arithmetic_eq_lem_1166 b f)
  have hN : (b.schemesCurvesDef_528 f).coreArithmeticDef_472 A = fun t => (b.coreArithmeticDef_472 A t).map (mapRingHom f) :=
    funext (CoreArithmeticNs1012.core_arithmetic_eq_lem_10068 b f A)
  have hD {x y : R[X][Y]} (hxy : x ∣ y) : x.map (mapRingHom f) ∣ y.map (mapRingHom f) :=
    Polynomial.map_dvd _ hxy
  refine ⟨?_, h.nonzero.map f, ?_, ?_, h.val_fld_6388.map _, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hE, hN]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using hD h.fraction
  · rw [hE]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, derivative_map] using hD h.polar
  · rw [hE, poly_coeff_eq_lem_42]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, core_arithmetic_eq_lem_5680] using hD h.wronskian
  · simp only [CoreArithmeticNs244.schemesCurvesDef_528, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h.coeff_nat_deg_le_fld j)
  · rw [hE, hN]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, Polynomial.map_sum, WittSubspaceNs8.polynomial_rings_eq_lem_6674] using hD h.eqn
  · rw [poly_coeff_eq_lem_42]
    exact h.detDef_34.map f
  · rw [poly_coeff_eq_lem_42]
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using Polynomial.map_dvd f h.artin_galois_eq_lem_1140

theorem ArtinGaloisNs2492.core_arithmetic_prop_lem_704 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : CoreArithmeticNs1260 f)
    (h : ∀ o, (P.schemesCurvesDef_528 (f o)).ArtinGaloisNs2492 (b.schemesCurvesDef_528 (f o)) A B e) : P.ArtinGaloisNs2492 b A B e := by
  have hF := hf.polynomial
  have hG : (b.mvpolyPolyDef_636 A).Monic := WittSubspaceNs8.nat_deg_eq_lem_10 b.core A
  have hE (o : Ω) : (b.schemesCurvesDef_528 (f o)).mvpolyPolyDef_636 = fun c => (b.mvpolyPolyDef_636 c).map (mapRingHom (f o)) :=
    funext (CoreArithmeticNs1012.core_arithmetic_eq_lem_1166 b (f o))
  have hN (o : Ω) : (b.schemesCurvesDef_528 (f o)).coreArithmeticDef_472 A = fun t => (b.coreArithmeticDef_472 A t).map (mapRingHom (f o)) :=
    funext (CoreArithmeticNs1012.core_arithmetic_eq_lem_10068 b (f o) A)
  have hnorm : CoreArithmeticNs3424 (s.σ.coreArithmeticDef_362 * s.σ.coreArithmeticDef_362) P.coeffDef_66 :=
    hf.polynomial_rings_prop_lem_1958 fun o => poly_coeff_eq_lem_42 P (f o) ▸ (h o).detDef_34
  refine ⟨hF.discr_finrank_dvd_lem hG fun o => ?_, hf.polynomial_rings_prop_lem_1514 fun o => (h o).nonzero, hF.discr_finrank_dvd_lem hG fun o => ?_,
    hF.discr_finrank_dvd_lem hG fun o => ?_, hF.polynomial_rings_prop_lem_1958 fun o => (h o).val_fld_6388, fun j => hf.nat_deg_abs_le_lem_2 fun o => ?_,
    hF.discr_finrank_dvd_lem hG fun o => ?_, hnorm, hf.discr_finrank_dvd_lem (hnorm.coeff_le_lem_2.pow e) fun o => ?_⟩
  · have h1 := (h o).fraction
    rw [hE, hN] at h1
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h1
  · have h1 := (h o).polar
    rw [hE] at h1
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, derivative_map] using h1
  · have h1 := (h o).wronskian
    rw [hE, poly_coeff_eq_lem_42] at h1
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, core_arithmetic_eq_lem_5680] using h1
  · simpa [CoreArithmeticNs244.schemesCurvesDef_528, coeff_map] using (h o).coeff_nat_deg_le_fld j
  · have h1 := (h o).eqn
    rw [hE, hN] at h1
    simpa [CoreArithmeticNs244.schemesCurvesDef_528, Polynomial.map_sum, WittSubspaceNs8.polynomial_rings_eq_lem_6674] using h1
  · have h1 := (h o).artin_galois_eq_lem_1140
    rw [poly_coeff_eq_lem_42] at h1
    simpa [CoreArithmeticNs244.schemesCurvesDef_528] using h1

end CoreArithmeticNs244

end Arithmetic2.CurveReduction
