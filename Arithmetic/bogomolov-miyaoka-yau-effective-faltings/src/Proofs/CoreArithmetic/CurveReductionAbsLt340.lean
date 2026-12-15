module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs88
public import Proofs.CoreArithmetic.CurveReductionPolyEq250
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsLePart2

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {s : ArtinGaloisNs502} {R S : Type} [CommRing R] [CommRing S]

theorem ArtinGaloisNs502.abs_lt_lem_340 (s : ArtinGaloisNs502) (η : s.CoreArithmeticStruct60) : 0 < s.coreArithmeticDef_238 η := by
  rcases η with c | v
  · simp [ArtinGaloisNs502.coreArithmeticDef_238]
  · simpa [ArtinGaloisNs502.coreArithmeticDef_238] using s.β.d_pos

theorem ArtinGaloisNs502.deg_abs_le_lem_2 (s : ArtinGaloisNs502) (η : s.CoreArithmeticStruct60) : s.σ.coreArithmeticDef_362 * s.coreArithmeticDef_238 η < s.coreArithmeticDef_822 := by
  have hd := s.β.d_pos
  rcases η with c | v
  · simp only [ArtinGaloisNs502.coreArithmeticDef_238, ArtinGaloisNs502.coreArithmeticDef_822, Sum.elim_inl, mul_one]
    have := Nat.mul_le_mul_left s.σ.coreArithmeticDef_362 hd
    omega
  · simp [ArtinGaloisNs502.coreArithmeticDef_238, ArtinGaloisNs502.coreArithmeticDef_822]

namespace CoreArithmeticNs1012

variable (b : CoreArithmeticNs1012 s R) (f : R →+* S)

theorem core_arithmetic_eq_lem_1166 (c : s.σ.Γ) : (b.schemesCurvesDef_528 f).mvpolyPolyDef_636 c = (b.mvpolyPolyDef_636 c).map (mapRingHom f) :=
  WittSubspaceNs8.polynomial_rings_eq_lem_166 f b.core c

theorem core_arithmetic_eq_lem_10068 (c : s.σ.Γ) (t : s.σ.CoreArithmeticStepNs2) : (b.schemesCurvesDef_528 f).coreArithmeticDef_472 c t = (b.coreArithmeticDef_472 c t).map (mapRingHom f) :=
  WittSubspaceNs8.polynomial_rings_eq_lem_3174 f b.core c t

theorem core_arithmetic_eq_lem_25474 (i : Fin s.β.r) : (b.schemesCurvesDef_528 f).value_2 i = f (b.value_2 i) := rfl

theorem core_arithmetic_eq_lem_14606 (q : CoreArithmeticNs2110 (Fin s.β.r)) : (b.schemesCurvesDef_528 f).artin_galois_eq_lem_56 q = f (b.artin_galois_eq_lem_56 q) := by
  simp only [artin_galois_eq_lem_56, core_arithmetic_eq_lem_25474, map_mul, map_sub]
  rfl

theorem abs_eq_lem_260 (η : s.CoreArithmeticStruct60) : (b.schemesCurvesDef_528 f).coreArithmeticDef_1302 η = (b.coreArithmeticDef_1302 η).map f := by
  rcases η with c | v
  · simp [coreArithmeticDef_1302]
  · simp only [coreArithmeticDef_1302, Sum.elim_inr]
    exact CoreArithmeticNs2576.polynomial_rings_eq_lem_6918 f b.branch

theorem abs_eq_lem_1076 (η : s.CoreArithmeticStruct60) : (b.schemesCurvesDef_528 f).polynomial_rings_prop_lem_22 η = f (b.polynomial_rings_prop_lem_22 η) := by
  rcases η with c | v
  · simp [polynomial_rings_prop_lem_22]
  · rfl

theorem abs_eq_lem_1428 (η : s.CoreArithmeticStruct60) : (b.schemesCurvesDef_528 f).finrankExpDef η = f (b.finrankExpDef η) := by
  rcases η with c | v
  · simp [finrankExpDef]
  · simp only [finrankExpDef, Sum.elim_inr, core_arithmetic_eq_lem_25474, map_sub]

theorem abs_eq_lem_702 (η : s.CoreArithmeticStruct60) : (b.schemesCurvesDef_528 f).coreArithmeticDef_2306 η = f (b.coreArithmeticDef_2306 η) := by
  rcases η with c | v
  · simp [coreArithmeticDef_2306]
  · rfl

theorem poly_eq_lem_154 (η : s.CoreArithmeticStruct60) : (b.schemesCurvesDef_528 f).mvpolyPolyDef_630 η = (b.mvpolyPolyDef_630 η).map f := by
  simp only [mvpolyPolyDef_630, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, abs_eq_lem_702,
    abs_eq_lem_260, abs_eq_lem_1076]

theorem core_arithmetic_eq_lem_21708 (η : s.CoreArithmeticStruct60) :
    (b.schemesCurvesDef_528 f).derivAbsDef_16 η = (b.derivAbsDef_16 η).map (mapRingHom f) := by
  rcases η with c | v
  · simp only [derivAbsDef_16, core_arithmetic_eq_lem_1166, derivative_map, Polynomial.map_pow]
  · have hr : (b.schemesCurvesDef_528 f).artin_galois_eq_lem_56 = fun q => f (b.artin_galois_eq_lem_56 q) := funext (core_arithmetic_eq_lem_14606 b f)
    simp only [derivAbsDef_16, hr, core_arithmetic_eq_lem_17196, poly_eq_lem_154, Polynomial.map_C, coe_mapRingHom,
      Polynomial.map_comp]

theorem core_arithmetic_eq_lem_20816 (sc : CoreArithmeticStruct444 s.σ.g → R) (η : s.CoreArithmeticStruct60) :
    (b.schemesCurvesDef_528 f).matrixDef_10 (fun i => f (sc i)) η = (b.matrixDef_10 sc η).schemesCurvesDef_528 f := by
  simp only [matrixDef_10, ArtinGaloisNs1328.schemesCurvesDef_528, core_arithmetic_eq_lem_1166, abs_eq_lem_260, abs_eq_lem_1076, abs_eq_lem_1428,
    abs_eq_lem_702, ArtinGaloisNs1328.mk.injEq, true_and]
  refine ⟨rfl, funext fun c => ?_, trivial⟩
  rcases c with i | _ | _
  · simp [core_arithmetic_eq_lem_10068, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C]
    rfl
  · simp [Polynomial.map_mul, Polynomial.map_C]
  · simp [core_arithmetic_eq_lem_21708, Polynomial.map_mul, Polynomial.map_C]

theorem core_arithmetic_eq_lem_20882 (sc : CoreArithmeticStruct444 s.σ.g → R) (η : s.CoreArithmeticStruct60) : (b.matrixDef_10 sc η).mvpolyPolyDef_630 = b.mvpolyPolyDef_630 η := rfl

theorem core_arithmetic_eq_lem_2474 {T : Type} [CommRing T] (g : S →+* T) : (b.schemesCurvesDef_528 f).schemesCurvesDef_528 g = b.schemesCurvesDef_528 (g.comp f) := by
  simp only [schemesCurvesDef_528, RingHom.comp_apply, Polynomial.map_map, mapRingHom_comp]

theorem abs_eq_lem_1458 (c : s.σ.Γ) : CoreArithmeticNs3424 s.σ.coreArithmeticDef_362 (b.mvpolyPolyDef_636 c) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.mvpolyPolyDef_636 c) 0]⟩
  · exact coeff_nat_deg_eq_lem_26 (WittSubspaceNs8.nat_deg_eq_lem_10 _ _) (WittSubspaceNs8.nat_deg_eq_lem_148 _ _)

theorem abs_exists_lem_352 (η : s.CoreArithmeticStruct60) : CoreArithmeticNs3424 (s.coreArithmeticDef_238 η) (b.coreArithmeticDef_1302 η) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨Subsingleton.elim _ _, by simp [Subsingleton.elim (b.coreArithmeticDef_1302 η) 0]⟩
  rcases η with c | v
  · exact coeff_nat_deg_eq_lem_26 monic_X (by simp [coreArithmeticDef_1302, ArtinGaloisNs502.coreArithmeticDef_238])
  · exact coeff_nat_deg_eq_lem_26 (CoreArithmeticNs2576.deg_nat_deg_eq_lem_10 _) (CoreArithmeticNs2576.deg_nat_deg_eq_lem_8 _)

theorem core_arithmetic_eq_lem_16360 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ b' : CoreArithmeticNs1012 s A, b'.schemesCurvesDef_528 A.subtype = b := by
  refine ⟨Set.range b.core ∪ Set.range b.branch ∪
      Set.range (fun p : Σ k : CoreArithmeticNs88 s.σ.g, Fin (coreArithmeticDef_1262 s.σ.g k.1) × CoreArithmeticStruct2 (k.1 * s.σ.coreArithmeticDef_362 ^ 2) =>
        b.left p.1 p.2.1 p.2.2) ∪ {b.U, b.prop_fld_1488, b.q, b.abs_eq_lem_636} ∪
      ⋃ η, coeffDef_48 (b.mvpolyPolyMvpolyDef_354 η) ∪ mvpolyPolyDef_422 (b.denom η) ∪ mvpolyPolyDef_422 (b.prop_fld_1540 η), ?_, fun A hA => ?_⟩
  · exact ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.toFinite _)).union (Set.finite_iUnion fun η =>
        ((coeff_nat_deg_le_lem_18 _).union (coeff_nat_deg_le_lem_128 _)).union (coeff_nat_deg_le_lem_128 _))
  choose cof h_eq_hyp_4600 using fun η => core_arithmetic_eq_lem_14552 (A := A) (q := b.mvpolyPolyMvpolyDef_354 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩))
  choose den hden using fun η => mvpoly_poly_eq_lem_2260 (A := A) (q := b.denom η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩))
  choose coeff_nat_deg_sum_iff_lem hwit using fun η => mvpoly_poly_eq_lem_2260 (A := A) (q := b.prop_fld_1540 η) fun x hx =>
    hA (Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩))
  refine ⟨⟨fun l => ⟨b.core l, hA (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))⟩,
    fun l => ⟨b.branch l, hA (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))⟩,
    fun k a c => ⟨b.left k a c, hA (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))⟩,
    ⟨b.U, hA (Or.inl (Or.inr (Or.inl rfl)))⟩, ⟨b.prop_fld_1488, hA (Or.inl (Or.inr (Or.inr (Or.inl rfl))))⟩,
    ⟨b.q, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
    ⟨b.abs_eq_lem_636, hA (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩, cof, den, coeff_nat_deg_sum_iff_lem, b.prop_fld_352⟩, ?_⟩
  simp only [schemesCurvesDef_528, h_eq_hyp_4600, hden, hwit]
  rfl

variable {b}

theorem core_arithmetic_prop_lem_1332 (h : CoreArithmeticNs2576.MatrixLinearNs118 b.branch b.core) (sc : CoreArithmeticStruct444 s.σ.g → R) (η : s.CoreArithmeticStruct60) :
    (b.matrixDef_10 sc η).ArtinGaloisNs664 s.σ.coreArithmeticDef_362 (s.coreArithmeticDef_238 η) := by
  refine ⟨b.abs_eq_lem_1458 _, b.abs_exists_lem_352 η, ?_⟩
  rcases η with c | v
  · simp [matrixDef_10, finrankExpDef, coreArithmeticDef_2306]
  · exact h.inverse _ _ (Ne.symm v.2.1)

private theorem deriv_eq_lem_356 (η : s.CoreArithmeticStruct60) :
    (b.mvpolyPolyMvpolyDef_354 η * (derivative (b.mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 * C (derivative (b.coreArithmeticDef_1302 η))) -
      C (C (b.finrankExpDef η)) * b.derivAbsDef_16 η * C ((b.denom η).comp (b.mvpolyPolyDef_630 η))).map (mapRingHom f) =
    (b.schemesCurvesDef_528 f).mvpolyPolyMvpolyDef_354 η * (derivative ((b.schemesCurvesDef_528 f).mvpolyPolyDef_636 (s.coreArithmeticDef_2152 η)) ^ s.σ.coreArithmeticDef_362 *
      C (derivative ((b.schemesCurvesDef_528 f).coreArithmeticDef_1302 η))) - C (C ((b.schemesCurvesDef_528 f).finrankExpDef η)) * (b.schemesCurvesDef_528 f).derivAbsDef_16 η *
      C (((b.schemesCurvesDef_528 f).denom η).comp ((b.schemesCurvesDef_528 f).mvpolyPolyDef_630 η)) := by
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, coe_mapRingHom,
    derivative_map, core_arithmetic_eq_lem_1166, abs_eq_lem_260, abs_eq_lem_1428, core_arithmetic_eq_lem_21708, poly_eq_lem_154,
    Polynomial.map_comp]
  rfl

theorem ArtinGaloisNs2492.map (h : b.ArtinGaloisNs2492) : (b.schemesCurvesDef_528 f).ArtinGaloisNs2492 := by
  refine ⟨h.core.map f, h.branch.map f, fun k => (h.independent k).map f, ?_, ?_, fun η => (h.nonzero η).map f,
    fun η => ?_⟩
  · change f b.U * f b.prop_fld_1488 = 1
    rw [← map_mul, h.prop_fld_1530, map_one]
  · change f b.q * f b.abs_eq_lem_636 = 1
    rw [← map_mul, h.prop_fld_1588, map_one]
  · have := Polynomial.map_dvd (mapRingHom f) (h.mvpolyPolyMvpolyDef_354 η)
    rw [deriv_eq_lem_356, ← core_arithmetic_eq_lem_1166] at this
    exact this

private theorem core_arithmetic_ne_zero_lem_500 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)]
    {f : ∀ o, R →+* T o} (hf : CoreArithmeticNs1260 f) :
    ∃ o : {r : R // r ≠ 0} → Ω, CoreArithmeticNs1260 fun r => f (o r) := by
  have hex : ∀ r : {r : R // r ≠ 0}, ∃ o, f o r.1 ≠ 0 := fun r =>
    not_forall.1 fun hr => r.2 (hf _ hr)
  choose o ho using hex
  refine ⟨o, fun r hr => ?_⟩
  by_contra h0
  exact ho ⟨r, h0⟩ (hr ⟨r, h0⟩)

theorem ArtinGaloisNs2492.core_arithmetic_prop_lem_704 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : CoreArithmeticNs1260 f) (h : ∀ o, (b.schemesCurvesDef_528 (f o)).ArtinGaloisNs2492) : b.ArtinGaloisNs2492 := by
  obtain ⟨o, ho⟩ := core_arithmetic_ne_zero_lem_500 hf
  refine ⟨?_, ?_, fun k => ?_, ?_, ?_, fun η => ?_, fun η => ?_⟩
  · exact (WittSubspaceNs8.polynomial_rings_eq_lem_2958 (ι := s.σ.AbsVariant6) id).core_arithmetic_prop_lem_704 _ ho (x := b.core) fun r => (h (o r)).core
  · exact (CoreArithmeticNs2576.polynomial_rings_eq_lem_286 (ι := s.σ.AbsVariant6 ⊕ s.β.CoeffAbsVariant) Sum.inl Sum.inr).core_arithmetic_prop_lem_704 _ ho
      (x := Sum.elim b.core b.branch) fun r => (h (o r)).branch
  · exact (WittSubspaceNs8.polynomial_rings_eq_lem_4026 (ι := s.σ.AbsVariant6 ⊕ Fin (coreArithmeticDef_1262 s.σ.g k.1) × CoreArithmeticStruct2 (k.1 * s.σ.coreArithmeticDef_362 ^ 2))
      (fun a => s.basis ⟨k, a⟩) Sum.inl fun a q => Sum.inr (a, q)).core_arithmetic_prop_lem_704 _ ho
      (x := Sum.elim b.core fun p => b.left k p.1 p.2) fun r => (h (o r)).independent k
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).prop_fld_1530
  · refine hf.eq fun o => ?_
    rw [map_mul, map_one]
    exact (h o).prop_fld_1588
  · exact hf.polynomial_rings_prop_lem_1514 fun o => (h o).nonzero η
  · refine hf.polynomial.discr_finrank_dvd_lem (WittSubspaceNs8.nat_deg_eq_lem_10 _ _) fun o => ?_
    rw [deriv_eq_lem_356, ← core_arithmetic_eq_lem_1166]
    exact (h o).mvpolyPolyMvpolyDef_354 η

end CoreArithmeticNs1012

end Arithmetic2.CurveReduction
