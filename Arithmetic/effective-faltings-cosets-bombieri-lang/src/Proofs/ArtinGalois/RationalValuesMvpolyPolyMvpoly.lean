module
public import Proofs.PolynomialRings.ArtinGaloisNs2772PolynomialRingsEq
public import Proofs.CombinatoricsGraph.PolynomialRingsNs496CombinatoricsGraphProd

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.V.EffectiveForm NumberField Height Module Filter ArtinGaloisNs2772

def mvpolyPolyMvpolyDef_426 (H : MvPolynomial (Fin 2) ℤ) : BinaryPolynomial := aeval ![(Polynomial.C Polynomial.X : BinaryPolynomial), Polynomial.X] H

theorem poly_eq_of_mvpoly_lem_174 {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (H : MvPolynomial (Fin 2) ℤ) :
    Polynomial.aevalAeval u v (mvpolyPolyMvpolyDef_426 H) = aeval ![u, v] H := by
  have := comp_aeval_apply (f := ![(Polynomial.C Polynomial.X : BinaryPolynomial), Polynomial.X])
    ((Polynomial.aevalAeval u v : BinaryPolynomial →ₐ[ℚ] A).restrictScalars ℤ) H
  rw [AlgHom.restrictScalars_apply] at this
  rw [mvpolyPolyMvpolyDef_426, this]
  congr 2
  funext i
  fin_cases i <;> simp

theorem artin_galois_eq_lem_558 : IsCoreArithmeticEqPred1436 := by
  intro G h_step_hyp_30772 K _ _ P s m φ hK hind hreg
  classical
  set a : Fin 4 → K := ![1, P.x, P.y, s] with ha
  have h0 : a 0 = 1 := rfl
  have hb := mvpoly_poly_prop_lem_22 a h0
  let V := cone_2 a h0
  let L := V.SchemesCurvesStruct8
  let w := IsCardAbsSumLePred2 V (1 : ℚ) hb
  let T : Fin 2 → Fin (V.M + 1) := ![1, 2]
  let t : Fin 2 → L := fun l => w (some (T l))
  let e : L ≃+* K := RingEquiv.ofBijective (mvpolyPolyDef_80 a h0) (bij_prop_lem_54 a h0 hK)
  have he : ∀ o, e (w o) = o.elim 1 a := polynomial_rings_eq_of_mvpoly_poly_lem_312 a h0 hb
  have het : ∀ l, e (t l) = ![P.x, P.y] l := fun l => by
    fin_cases l
    exacts [he (some 1), he (some 2)]
  have h_step_hyp_44922 := polynomial_rings_prop_lem_1636 P
  have htop : IntermediateField.adjoin ℚ (Set.range fun o => e (w o)) = ⊤ := by
    rw [eq_top_iff, ← hK, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;> apply IntermediateField.subset_adjoin
    exacts [⟨some 1, he _⟩, ⟨some 2, he _⟩, ⟨some 3, he _⟩]
  have h_eq_hyp_9734 : (fun l => e (t l)) = ![P.x, P.y] := funext het
  have hq := fun i => polynomial_rings_eventually_lem_24 e w htop (e.symm (φ i))
  have hr := fun o => polynomial_rings_eventually_lem_78 e t (w o) (by rw [h_eq_hyp_9734]; exact h_step_hyp_44922.isAlgebraic.isAlgebraic _)
  obtain ⟨g, h_le_hyp_15442, hgr, hgq⟩ :=
    ((eventually_ge_atTop (V.M + m)).and ((eventually_all.2 hr).and (eventually_all.2 hq))).exists
  have hS := mvpoly_poly_abs_eq_lem_76 (Fin 2) (G g)
  let CoreArithmeticNs1650 : Finset (MvPolynomial (Fin 2) ℤ) := hS.toFinset.filter (· ≠ 0)
  have IsConvexMeasureExistsPred82 := P.independent.restrictScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨∏ H ∈ CoreArithmeticNs1650, mvpolyPolyMvpolyDef_426 H, fun h => ?_, fun F _ _ => ?_⟩
  · have := congrArg (Polynomial.aevalAeval P.x P.y) h
    rw [map_zero, map_prod] at this
    obtain ⟨H, hH, hz⟩ := Finset.prod_eq_zero_iff.1 this
    rw [poly_eq_of_mvpoly_lem_174] at hz
    exact (Finset.mem_filter.1 hH).2 (IsConvexMeasureExistsPred82.eq_zero_of_aeval_eq_zero H hz)
  have hθ : IntermediateField.adjoin ℚ {(1 : ℚ)} = ⊤ := eq_top_iff.2 fun q _ => by
    simpa using IntermediateField.algebraMap_mem (IntermediateField.adjoin ℚ {(1 : ℚ)}) q
  set H₀ : ℝ := G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F
  have hfin := Northcott.finite_le (h := (logHeight₁ : F → ℝ)) H₀
  refine (Set.Finite.pi (t := fun _ : Fin 3 => {z : F | logHeight₁ z ≤ H₀}) fun _ => hfin).subset ?_
  rintro p ⟨h_eq_hyp_7056, h_le_hyp_7664⟩
  rw [Set.mem_univ_pi]
  intro j
  let x : Fin (V.M + 1) → F := Fin.cons 1 p
  have matrix_linear_exists_lem_288 : V.IsWittSubspacePropPred52 x := by
    refine ⟨fun h => one_ne_zero (congrFun h 0), fun R hR => ?_⟩
    have hR' : aeval ![P.x, P.y, s] (aeval (Fin.cons 1 X : Fin 4 → MvPolynomial (Fin 3) ℚ) R) = 0 :=
      (mvpoly_poly_eq_lem_2002 ![P.x, P.y, s] R).trans (polynomial_rings_eq_zero_of_mvpoly_poly_lem_86 a R hR)
    exact (mvpoly_poly_eq_lem_2002 p R).symm.trans (h_eq_hyp_7056 _ hR')
  rcases h_step_hyp_30772 g ℚ 1 V 0 hb 2 m T (fun i => e.symm (φ i)) hθ h_le_hyp_15442
      (polynomial_rings_prop_lem_256 e (by rw [← h_eq_hyp_9734] at h_step_hyp_44922; exact h_step_hyp_44922.1)) hgr hgq
      (polynomial_rings_eq_lem_6764 P e t het m φ hind hreg) F x matrix_linear_exists_lem_288 one_ne_zero with ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ | hineq
  · exfalso
    have hxy : (fun l => x (T l) / x 0) = ![p 0, p 1] := funext fun l => by fin_cases l <;> exact div_one _
    rw [hxy] at h_step_hyp_24646
    rw [map_prod] at h_le_hyp_7664
    have hmem : H ∈ CoreArithmeticNs1650 := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 h_step_hyp_60686, h_ne_zero_hyp_280⟩
    exact Finset.prod_ne_zero_iff.1 h_le_hyp_7664 H hmem (by rw [poly_eq_of_mvpoly_lem_174]; exact h_step_hyp_24646)
  · have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    rw [div_le_iff₀ hd] at hineq
    exact (Arithmetic2.V.PolynomialRingsNs496.log_height_le_lem_38       p j).trans hineq

end Arithmetic2.Deduction.RationalValues
