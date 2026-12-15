module
public import Proofs.PolynomialRings.MatrixLinearNs726ValuedStruct22

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual IsLocalRing Polynomial MatrixLinearNs726 ArtinGaloisUnitsNs
open scoped NNReal

namespace ArtinGaloisNs2838
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra ArtinGaloisStruct462 F] [Algebra ArtinGaloisStruct462 E] [Algebra ArtinGaloisStruct462 Ω]
  (s : ArtinGaloisDefsNs6) (w : Valuation Ω ℝ≥0) (a : F →ₐ[ArtinGaloisStruct462] Ω) (b : E →ₐ[ArtinGaloisStruct462] Ω)

theorem artin_galois_prop_lem_2322 {k K Y : Type} [Field k] [Field K] [Field Y] [Algebra k K] [Algebra K Y]
    [Algebra k Y] [IsScalarTower k K Y] (S : Set Y) {y : Y} (h : IsAlgebraic (Algebra.adjoin k S) y) :
    IsAlgebraic (Algebra.adjoin K S) y := by
  have hle : Algebra.adjoin k S ≤ (Algebra.adjoin K S).restrictScalars k :=
    Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
  let φ : Algebra.adjoin k S →+* Algebra.adjoin K S :=
    { toFun := fun z => ⟨z, (Subalgebra.mem_restrictScalars k).1 (hle z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Algebra.adjoin k S) (Algebra.adjoin K S) := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k S) (Algebra.adjoin K S) Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars fun z z' hz => Subtype.ext (show (z : Y) = z' from congrArg Subtype.val hz)

theorem artin_galois_prop_lem_2768 {K Y : Type} [Field K] [Field Y] [Algebra K Y] {g : ℕ}
    (u t : Fin g → Y) (hu : AlgebraicIndependent K u)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range t)) (u i)) : AlgebraicIndependent K t := by
  set M := AlgebraicIndependent.matroid K Y
  have hI : M.Indep (Set.range u) :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_subtype_range hu.injective).2 hu)
  have h_mem_hyp_2968 : Set.range u ⊆ M.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact halg i
  have h3 : (Set.range u).encard ≤ M.eRk (Set.range t) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset h_mem_hyp_2968
  have hu' : (Set.range u).encard = (Set.univ : Set (Fin g)).encard := by
    rw [← Set.image_univ]
    exact hu.injective.encard_image _
  have ht' : (Set.univ.image t).encard ≤ (Set.univ : Set (Fin g)).encard := Set.encard_image_le _ _
  rw [Set.image_univ] at ht'
  have h4 := M.eRk_le_encard (Set.range t)
  have hfin : (Set.univ : Set (Fin g)).encard ≠ ⊤ := Set.encard_ne_top_iff.2 Set.finite_univ
  have heq : (Set.range t).encard = (Set.univ : Set (Fin g)).encard := le_antisymm ht' (hu' ▸ h3.trans h4)
  have hrk : M.eRk (Set.range t) = (Set.range t).encard := le_antisymm h4 (heq ▸ hu' ▸ h3)
  have hS : M.Indep (Set.range t) := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)).2 hrk
  have hinj : Function.Injective t := by
    rw [← Set.injOn_univ]
    refine Set.Finite.injOn_of_encard_image_eq Set.finite_univ ?_
    rw [Set.image_univ]
    exact heq
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hS)

theorem artin_galois_prop_lem_3120 (h_eq_hyp_4562 : ArtinGaloisNs2030) (hW : IsArtinGaloisExistsPred20 s w) (g : ℕ) (T : Fin g → F)
    (hch : IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w a)) (hG : IsArtinGaloisEqPred516 b w (a ∘ T)) : WittSubspaceNs64 s w a b := by
  obtain ⟨sumDef_210, h_mem_hyp_1064⟩ := hch
  have hcF := sum_le_lem_1106 s w a hW
  have h_step_hyp_39136 := sum_le_lem_1106 s w b hW
  letI h_step_hyp_48996 : Algebra (ValStruct22 s) (ResidueField (mvpolyPolyDerivDef_50 w a).valuationSubring) := IsMvpolyPolyValLePred s (mvpolyPolyDerivDef_50 w a) hcF
  letI h_step_hyp_39318 : Algebra (ValStruct22 s) (ResidueField w.valuationSubring) := IsMvpolyPolyValLePred s w hW.1
  letI h_step_hyp_43428 : Algebra (ResidueField (mvpolyPolyDerivDef_50 w b).valuationSubring) (ResidueField w.valuationSubring) :=
    IsValLePred6 w (b : E →+* Ω)
  letI iK : Algebra (ValStruct22 s) (ResidueField (mvpolyPolyDerivDef_50 w b).valuationSubring) := IsMvpolyPolyValLePred s (mvpolyPolyDerivDef_50 w b) h_step_hyp_39136
  haveI : IsScalarTower (ValStruct22 s) (ResidueField (mvpolyPolyDerivDef_50 w b).valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    change residue _ (IsValLePred s w hW.1 c) = residue _ (valDef_10 w (b : E →+* Ω) (IsValLePred s (mvpolyPolyDerivDef_50 w b) h_step_hyp_39136 c))
    congr 1
    exact Subtype.ext (b.commutes c).symm
  haveI := polynomial_rings_eq_lem_3664 s
  let a' : ResidueField (mvpolyPolyDerivDef_50 w a).valuationSubring →ₐ[ValStruct22 s] ResidueField w.valuationSubring :=
    { ResidueField.map (valDef_10 w (a : F →+* Ω)) with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        change residue _ (valDef_10 w (a : F →+* Ω) (IsValLePred s (mvpolyPolyDerivDef_50 w a) hcF c)) = residue _ (IsValLePred s w hW.1 c)
        congr 1
        exact Subtype.ext (a.commutes c) }
  have ha' : ∀ (y : F) (hy : mvpolyPolyDerivDef_50 w a y ≤ 1), a' (residue _ ⟨y, hy⟩) = residue _ ⟨a y, hy⟩ :=
    fun y hy => ResidueField.map_residue _ _
  have h_step_hyp_48352 : ∀ i, mvpolyPolyDerivDef_50 w a (sumDef_210 i) ≤ 1 := h_mem_hyp_1064.frame.mem
  set prod_eq_of_matrix_sum_lem := IsMvpolyPolyValLePred2 (mvpolyPolyDerivDef_50 w a) sumDef_210 h_step_hyp_48352
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (ValStruct22 s) (Set.range prod_eq_of_matrix_sum_lem))
      (ResidueField (mvpolyPolyDerivDef_50 w a).valuationSubring) := ⟨fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
    obtain ⟨q, hq, h0, h1⟩ := h_mem_hyp_1064.IsMvpolyPolyExistsPred114 x hx
    exact polynomial_rings_prop_of_deriv_coeff_lem s (mvpolyPolyDerivDef_50 w a) hcF sumDef_210 h_step_hyp_48352 h_mem_hyp_1064.matrix_linear_dvd_of_ideal_prime_lem hx q
      (fun i => (Subfield.closure_le (t := (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range sumDef_210)).toSubfield).2
        (IntermediateField.subset_adjoin ArtinGaloisStruct462 _) (hq i).1)) (fun i => (hq i).2) h0 h1⟩
  have h_step_hyp_35408 : ∀ i, w (a (T i)) ≤ 1 := fun i => by
    letI := (b : E →+* Ω).toAlgebra
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simp at h
    exact h.le
  have hind := polynomial_rings_prop_lem_1774 w (b : E →+* Ω) (a ∘ T) h_step_hyp_35408 hG
  have h_step_hyp_4320 : ∀ i, w ((a ∘ sumDef_210) i) ≤ 1 := h_step_hyp_48352
  have h_step_hyp_22296 : ArtinGaloisNs1820 s.v w (a ∘ sumDef_210) := fun P => by
    have h := h_mem_hyp_1064.matrix_linear_dvd_of_ideal_prime_lem P
    change w (a (MvPolynomial.aeval sumDef_210 P)) = _ at h
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h
  have hres : IsMvpolyPolyValLePred2 w (a ∘ sumDef_210) h_step_hyp_4320 = a' ∘ prod_eq_of_matrix_sum_lem := funext fun j => (ha' (sumDef_210 j) (h_step_hyp_48352 j)).symm
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (ResidueField (mvpolyPolyDerivDef_50 w b).valuationSubring)
      (Set.range (a' ∘ prod_eq_of_matrix_sum_lem))) (IsMvpolyPolyValLePred2 w (a ∘ T) h_step_hyp_35408 i) := fun i => by
    obtain ⟨q, hq, h0, h1⟩ := h_mem_hyp_1064.IsMvpolyPolyExistsPred114 (T i) (h_step_hyp_35408 i)
    have polynomial_rings_eq_lem_148 : Subfield.closure (Set.range sumDef_210) ≤
        (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (a ∘ sumDef_210))).toSubfield.comap (a : F →+* Ω) :=
      Subfield.closure_le.2 fun _ ⟨j, hj⟩ => hj ▸ IntermediateField.subset_adjoin ArtinGaloisStruct462 _ ⟨j, rfl⟩
    have he : ∀ p : F[X], (p.map (a : F →+* Ω)).eval (a (T i)) = a (p.eval (T i)) := fun p => by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (a : F →+* Ω) (T i)
    have hs := polynomial_rings_prop_of_deriv_coeff_lem s w hW.1 (a ∘ sumDef_210) h_step_hyp_4320 h_step_hyp_22296 (x := a (T i)) (h_step_hyp_35408 i) (q.map (a : F →+* Ω))
      (fun j => by rw [Polynomial.coeff_map]; exact polynomial_rings_eq_lem_148 (hq j).1) (fun j => by rw [Polynomial.coeff_map]; exact (hq j).2)
      (by rw [he]; exact h0) (by rw [Polynomial.derivative_map, he]; exact h1)
    rw [hres] at hs
    exact artin_galois_prop_lem_2322 (k := ValStruct22 s) _
      ((IntermediateField.isAlgebraic_adjoin_iff).1 hs.isIntegral.isAlgebraic)
  have h_step_hyp_29772 : AlgebraicIndependent (ResidueField (mvpolyPolyDerivDef_50 w b).valuationSubring) (a' ∘ prod_eq_of_matrix_sum_lem) :=
    artin_galois_prop_lem_2768 _ _ hind halg
  have hdis := h_eq_hyp_4562 (ValStruct22 s) (ResidueField (mvpolyPolyDerivDef_50 w a).valuationSubring) (ResidueField (mvpolyPolyDerivDef_50 w b).valuationSubring)
    (ResidueField w.valuationSubring) a' g prod_eq_of_matrix_sum_lem hsep h_step_hyp_29772
  refine polynomial_rings_prop_lem_1178 s w a b hW fun n x h1 hli => ?_
  have h2 := hdis n (IsMvpolyPolyValLePred2 (mvpolyPolyDerivDef_50 w a) x h1) hli
  convert h2 using 1
  exact funext fun i => (ha' (x i) (h1 i)).symm

end ArtinGaloisNs2838

public theorem artin_galois_eq_lem_10594 : IsCoreArithmeticEqPred2480 := by
  intro _ h_eq_hyp_4562 F E Ω _ _ _ _ _ _ a b s w hW g T hch hG
  exact ArtinGaloisNs2838.artin_galois_prop_lem_3120 s w a b h_eq_hyp_4562 hW g T hch hG

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
