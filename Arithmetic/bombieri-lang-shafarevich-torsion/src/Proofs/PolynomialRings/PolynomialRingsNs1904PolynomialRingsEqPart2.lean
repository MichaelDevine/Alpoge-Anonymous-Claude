module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1114

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat

variable {g M s : ℕ}

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B]
    (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) : e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1018 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) : Bounded2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem polynomial_rings_eq_lem_5312 (o : Option (CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M))) :
    coreArithmeticDef_1292 g (polynomialRingsDef_1114 g M o) = wittSubspaceDef_970 g M (.inl o) :=
  IsFractionRing.lift_algebraMap _ _

private theorem polynomial_rings_eq_of_matrix_lem_32 {k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : PolynomialRingsNs1654 s M k u)
    (f : Frame g M) {F : combinatoricsGraphDef_64 g} (hF : ∀ x : absDef_104 g, F.1 x = x.1 none ^ k * u (matrixDef_182 x.1)) :
    AlgOfSize s (fun i => coreArithmeticDef_1292 g (wittSubspaceDef_198 M (f i))) (injDef_124 g F) := by
  obtain ⟨P, hP0, hPb, hP⟩ := h f
  refine ⟨P, hP0, hPb, ?_⟩
  have core_arithmetic_eq_lem_15176 : (fun o : Option (Option (matrixDef_580 g)) =>
      o.elim (injDef_124 g F) fun i => coreArithmeticDef_1292 g (wittSubspaceDef_198 M (f i))) =
      fun o => injDef_124 g (o.elim F fun i => matrixSumMatrixDef_10 M (f i)) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact IsFractionRing.lift_algebraMap _ _
  rw [core_arithmetic_eq_lem_15176, ← polynomial_rings_eq_of_mvpoly_poly_lem_142 (injDef_124 g)]
  convert map_zero (injDef_124 g)
  refine Subtype.ext (funext fun x => ?_)
  change Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x (aeval _ P) = 0
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
  convert hP (x.1 none, matrixDef_182 x.1) x.2 using 2
  congr 1
  funext o
  cases o with
  | none => exact hF x
  | some i => exact combinatorics_graph_eq_lem_210 M (f i) x

theorem polynomial_rings_eq_lem_5164 (hR : IsIdealMatrixNormExistsPred g M s) (f : Frame g M)
    (o : CoreArithmeticNs3768 g M ⊕ Frame g M ⊕ (Fin g → CoreArithmeticNs3768 g M)) :
    AlgOfSize s (fun i => coreArithmeticDef_1292 g (wittSubspaceDef_198 M (f i))) (wittSubspaceDef_970 g M (.inl (some o))) := by
  obtain ⟨h1, h2, h3, -⟩ := hR
  rcases o with a | f' | E
  · exact polynomial_rings_eq_of_matrix_lem_32 (h1 a) f fun x => (combinatorics_graph_eq_lem_210 M a x).trans (by rw [pow_one])
  · exact polynomial_rings_eq_of_matrix_lem_32 (h2 f') f (combinatorics_graph_eq_lem_4014 M f')
  · exact polynomial_rings_eq_of_matrix_lem_32 (h3 E) f (combinatorics_graph_eq_lem_3500 M E)

private def polynomialRingsDef_1120 (g : ℕ) :
    Option (matrixDef_580 g) ⊕ Fin (g + 2) → Option (Option (matrixDef_580 g) ⊕ Fin (g + 1)) :=
  Sum.elim (fun i => some (.inl i)) (Fin.snoc (α := fun _ => Option (Option (matrixDef_580 g) ⊕ Fin (g + 1)))
    (fun j => some (.inr j)) none)

private theorem inj_abs_lt_lem_22 : Function.Injective (polynomialRingsDef_1120 g) := by
  rintro (i | j) (i' | j') h
  · simpa [polynomialRingsDef_1120] using h
  · induction j' using Fin.lastCases <;> simp [polynomialRingsDef_1120] at h
  · induction j using Fin.lastCases <;> simp [polynomialRingsDef_1120] at h
  · induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;> simp_all [polynomialRingsDef_1120]

theorem polynomial_rings_eq_lem_1506 (hR : IsIdealMatrixNormExistsPred g M s) (f : Frame g M) (c : Fin (g + 1) → CoreArithmeticNs3768 g M)
    (a : CoreArithmeticNs3768 g M) :
    AlgOfSize s (Sum.elim (fun i => coreArithmeticDef_1292 g (wittSubspaceDef_198 M (f i))) fun j => coreArithmeticDef_2682 M (c j))
      (coreArithmeticDef_2682 M a) := by
  set c' : Fin (g + 2) → CoreArithmeticNs3768 g M := Fin.snoc (α := fun _ => CoreArithmeticNs3768 g M) c a with hc'
  obtain ⟨P, hP0, hPb, hP⟩ := hR.2.2.2 f c'
  refine ⟨rename (polynomialRingsDef_1120 g) P, fun h => hP0 (rename_injective _ inj_abs_lt_lem_22 (by rw [h, map_zero])),
    polynomial_rings_prop_of_mvpoly_poly_lem_1018 inj_abs_lt_lem_22 hPb, ?_⟩
  let W : Option (matrixDef_580 g) ⊕ Fin (g + 2) → combinatoricsGraphDef_514 g :=
    Sum.elim (fun i => combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M (f i))) fun j => combinatoricsGraphDef_348 M (c' j)
  have core_arithmetic_eq_lem_15176 : (fun o : Option (Option (matrixDef_580 g) ⊕ Fin (g + 1)) => o.elim (coreArithmeticDef_2682 M a)
      (Sum.elim (fun i => coreArithmeticDef_1292 g (wittSubspaceDef_198 M (f i))) fun j => coreArithmeticDef_2682 M (c j))) ∘
      polynomialRingsDef_1120 g = fun i => algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (W i) := by
    funext i
    rcases i with i | j
    · exact IsFractionRing.lift_algebraMap _ _
    · induction j using Fin.lastCases with
      | last => simp [polynomialRingsDef_1120, W, hc', coreArithmeticDef_2682]
      | cast j => simp [polynomialRingsDef_1120, W, hc', coreArithmeticDef_2682]
  rw [aeval_rename, core_arithmetic_eq_lem_15176, ← polynomial_rings_eq_of_mvpoly_poly_lem_142 (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g))]
  convert map_zero (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g))
  refine Subtype.ext (funext fun x => ?_)
  change Arithmetic2.PolynomialRingsNs260.MatrixLinearNs2920.value_2 x (aeval W P) = 0
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_142]
  convert hP ((x.1 (.inl none), x.1 (.inr none)), matrixDef_182 (fun t => x.1 (.inl t)), fun j => x.1 (.inr (some j)))
    x.2 using 2
  congr 1
  funext i
  rcases i with i | j
  · exact combinatorics_graph_eq_lem_210 M (f i) ⟨fun t => x.1 (.inl t), x.2⟩
  · change x.1 (.inr none) * matrixDef_900 0 M _ _ (c' j) = _
    simp only [Sum.elim_inr, combinatorics_graph_eq_of_matrix_lem_98, one_smul]

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
