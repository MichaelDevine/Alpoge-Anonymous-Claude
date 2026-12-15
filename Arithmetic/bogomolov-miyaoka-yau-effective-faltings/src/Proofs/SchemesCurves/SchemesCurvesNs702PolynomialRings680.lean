module
public import Proofs.WittSubspace.CompleteVarietiesWittSubspace994
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

noncomputable section

namespace Arithmetic2.CompleteVarieties.SchemesCurvesNs702
open AlgebraicGeometry Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs Cardinal

variable {k : Type} [Field k] (V : SchemesCurvesNs610 k)

private def polynomialRingsDef_680 (x : V.X) : Fin (V.M + 1) := (V.prop_fld_1276 x).choose

private theorem schemes_curves_mem_lem_422 (x : V.X) : x ∈ (V.artin_galois_eq_lem_7100 (polynomialRingsDef_680 V x)).1 :=
  (V.prop_fld_1276 x).choose_spec

private theorem schemes_curves_prop_lem_630 {x : V.X} {a b : Fin (V.M + 1)} (ha : x ∈ (V.artin_galois_eq_lem_7100 a).1)
    (hb : x ∈ (V.artin_galois_eq_lem_7100 b).1) :
    SchemesCurvesPointsNs.IsUnitAt (V := wittSubspaceDef_994 V) x (V.coord a / V.coord b) := by
  refine ⟨div_ne_zero (V.core_arithmetic_ne_zero_lem_780 a) (V.core_arithmetic_ne_zero_lem_780 b), (V.mvpoly_poly_eq_lem_1330 b x).1 hb a, ?_⟩
  rw [inv_div]
  exact (V.mvpoly_poly_eq_lem_1330 a x).1 ha b

private def schemesCurvesDef_338 : (wittSubspaceDef_994 V).SchemesCurvesNs8 where
  eqn x := V.coord 0 / V.coord (polynomialRingsDef_680 V x)
  locally x := ⟨(V.artin_galois_eq_lem_7100 (polynomialRingsDef_680 V x)).1, schemes_curves_mem_lem_422 V x, fun y hy => by
    rw [div_div_div_cancel_left' _ _ (V.core_arithmetic_ne_zero_lem_780 0)]
    exact schemes_curves_prop_lem_630 V (schemes_curves_mem_lem_422 V y) hy⟩

private theorem schemes_curves_eq_lem_2568 : IsWittSubspaceEqPred1520 V (schemesCurvesDef_338 V) := by
  intro b x hx
  change SchemesCurvesPointsNs.IsUnitAt (V := wittSubspaceDef_994 V) x
    (V.coord 0 / V.coord b / (V.coord 0 / V.coord (polynomialRingsDef_680 V x)))
  rw [div_div_div_cancel_left' _ _ (V.core_arithmetic_ne_zero_lem_780 0)]
  exact schemes_curves_prop_lem_630 V (schemes_curves_mem_lem_422 V x) hx

private theorem schemes_curves_prop_lem_1492 (i : Fin (V.M + 1)) :
    (schemesCurvesDef_338 V).AbelianHeightsNs520 1 (V.coord i / V.coord 0) := by
  intro x
  change PolynomialRingsNs314 x (V.coord i / V.coord 0 * (V.coord 0 / V.coord (polynomialRingsDef_680 V x)) ^ 1)
  rw [pow_one, div_mul_div_cancel₀ (V.core_arithmetic_ne_zero_lem_780 0)]
  exact (V.mvpoly_poly_eq_lem_1330 _ x).1 (schemes_curves_mem_lem_422 V x) i

private theorem schemes_curves_mem_lem_160 : genericPoint V.X ∈ (V.artin_galois_eq_lem_7100 0).1 :=
  (V.mvpoly_poly_eq_lem_1330 0 _).2 fun _ => schemes_curves_mem_lem_336 _

private theorem artin_galois_prop_lem_2 (hS : SchemesCurvesNs190) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord 0)) V.K := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hb, hba⟩ := hS k (wittSubspaceDef_994 V) (V.artin_galois_eq_lem_7100 0) (genericPoint V.X) f
    (schemes_curves_mem_lem_160 V) (schemes_curves_mem_lem_336 f)
  have ha' := (V.prop_fld_1564 0 a).1 fun y hy => (hab y hy).1
  have hb' := (V.prop_fld_1564 0 b).1 fun y hy => (hab y hy).2
  refine ⟨Polynomial.C ⟨b, hb'⟩ * Polynomial.X - Polynomial.C ⟨a, ha'⟩, fun h => hb.1 ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simpa using congrArg Subtype.val h1
  · simp [hba]

private theorem artin_galois_prop_of_sum_lem_16 [NumberField k] (hS : SchemesCurvesNs190)
    (hA : PolynomialRingsStruct268) : ∃ τ : Fin V.dim → V.K, AlgebraicIndependent k τ ∧
      ∀ l, ∃ i, τ l = V.coord i / V.coord 0 := by
  have := artin_galois_prop_lem_2 V hS
  have : FaithfulSMul k V.K :=
    (faithfulSMul_iff_algebraMap_injective k V.K).2 (algebraMap k V.K).injective
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := k)
    (Set.range fun i => V.coord i / V.coord 0)
  obtain ⟨q, s, 𝒜, -, -⟩ := hA k (wittSubspaceDef_994 V) Empty Empty.elim
  have hτ : AlgebraicIndependent k (𝒜.t 0 ∘ 𝒜.base) := 𝒜.independent.extendScalars k
  have hle : #(Fin V.dim) ≤ #t := hτ.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  refine ⟨fun l => (e l : V.K), ht.1.comp e e.injective, fun l => ?_⟩
  obtain ⟨i, hi⟩ := primeSpectrumIdealPrimeDef (e l).2
  exact ⟨i, hi.symm⟩

private theorem schemes_curves_exists_lem_40 [NumberField k] (hS : SchemesCurvesNs190) (hA : PolynomialRingsStruct268) :
    ∃ σ, (schemesCurvesDef_338 V).IsCoreArithmeticNeZeroPred6 1 σ := by
  obtain ⟨τ, hτ, h_mem_hyp_4058⟩ := artin_galois_prop_of_sum_lem_16 V hS hA
  refine ⟨Fin.cons (1 : V.K) τ, one_pos, by simp, fun l => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) l
    · have h := schemes_curves_prop_lem_1492 V 0
      rwa [div_self (V.core_arithmetic_ne_zero_lem_780 0)] at h
    · obtain ⟨i, hi⟩ := h_mem_hyp_4058 j
      simpa [hi] using schemes_curves_prop_lem_1492 V i
  · convert hτ using 1
    funext l
    simp

end Arithmetic2.CompleteVarieties.SchemesCurvesNs702

namespace Arithmetic2.CompleteVarieties

public theorem schemes_curves_eq_lem_1008 : SchemesCurvesNs702 := by
  intro hS hA _ hB k _ _ V
  obtain ⟨σ, hσ⟩ := SchemesCurvesNs702.schemes_curves_exists_lem_40 V hS hA
  exact ⟨SchemesCurvesNs702.schemesCurvesDef_338 V, SchemesCurvesNs702.schemes_curves_eq_lem_2568 V,
    hB k (wittSubspaceDef_994 V) _ 1 σ hσ⟩

end Arithmetic2.CompleteVarieties
