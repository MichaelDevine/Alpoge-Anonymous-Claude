module
public import Proofs.PolynomialRings.AbelianHeightsNs50PolynomialRingsShift
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs168SumExists262
public import Proofs.PolynomialRings.AbelianHeightsNs50ShiftPolynomialRings1146
public import Proofs.ArtinGalois.AbelianHeightsNs50MvpolyPoly724
public import Proofs.ArtinGalois.AbelianHeightsNs268RingArtinGaloisLe
public import Proofs.ArtinGalois.GoodReductionPrimeSpectrum2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50
open NumberField IsDedekindDomain MvPolynomial

variable {g M : ℕ} {hM : 0 < M} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}

theorem schemes_curves_eq_of_mvpoly_poly_lem_14 (hρ : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0) :
    IsDiffMatrixMatrixEventuallyPred hM ρ (IsMatrixLinearLtPred38 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem polynomial_rings_eq_lem_6338 : IntermediateField.adjoin L (Set.range (IsDiffMatrixMatrixEventuallyPred hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (mvpolyPolyDef_804 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem sum_eq_lem_882 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [Algebra (mvpolyPolyDef_804 hM ρ) K'] (j : L →+* L')
    (hj : (algebraMap L' K').comp j =
      (algebraMap (mvpolyPolyDef_804 hM ρ) K').comp (algebraMap L (mvpolyPolyDef_804 hM ρ)))
    (a : CoreArithmeticNs3768 g M → L) :
    mvpolyPolyDef_894 hM ρ (fun c => j (a c)) = algebraMap (mvpolyPolyDef_804 hM ρ) K'
      (∑ c, algebraMap L (mvpolyPolyDef_804 hM ρ) (a c) * IsDiffMatrixMatrixEventuallyPred hM ρ c) := by
  simp only [mvpolyPolyDef_894, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← RingHom.comp_apply (algebraMap L' K') j, hj, RingHom.comp_apply]

theorem polynomial_rings_prop_lem_48 (a : CoreArithmeticNs3768 g M → L) :
    mvpolyPolyDef_894 hM ρ (L' := L) (K' := mvpolyPolyDef_804 hM ρ) a =
      ∑ c, algebraMap L (mvpolyPolyDef_804 hM ρ) (a c) * IsDiffMatrixMatrixEventuallyPred hM ρ c := by
  simp [mvpolyPolyDef_894]

theorem sum_eq_lem_2164 (hρ : ρ (X (IsMatrixLinearLtPred38 hM)) ≠ 0) :
    ∑ c, algebraMap L (mvpolyPolyDef_804 hM ρ)
      (if c = IsMatrixLinearLtPred38 hM then 1 else 0) * IsDiffMatrixMatrixEventuallyPred hM ρ c = 1 := by
  simp [apply_ite, ite_mul, schemes_curves_eq_of_mvpoly_poly_lem_14 hρ]

theorem schemes_curves_mem_lem_314 (hA : PolynomialRingsShiftNs) (hP : MvpolyPolyStruct40) (hU : AbelianHeightsNs268)
    (hG : GoodReduction) : AbelianHeightsNs50 := by
  intro h_step_hyp_13586 _ h_step_hyp_11906 _ g M hM L _ _ F _ _ ρ δ hρ IsPolyCoeffNatDegLePred6 halg matrix_linear_mem_lem_1702
  obtain ⟨combinatorics_graph_le_lem_1364, hind, hint⟩ := hA L (mvpolyPolyDef_804 hM ρ) g _ (IsDiffMatrixMatrixEventuallyPred hM ρ)
    polynomial_rings_eq_lem_6338 matrix_linear_mem_lem_1702
  obtain ⟨u, hu⟩ : ∃ u : Fin g → mvpolyPolyDef_804 hM ρ,
      u = fun j => ∑ c, algebraMap L _ (combinatorics_graph_le_lem_1364 j c) * IsDiffMatrixMatrixEventuallyPred hM ρ c := ⟨_, rfl⟩
  rw [← hu] at hind hint
  let a' : Fin (g + 1) → CoreArithmeticNs3768 g M → L :=
    Fin.cons (fun c => if c = IsMatrixLinearLtPred38 hM then 1 else 0) combinatorics_graph_le_lem_1364
  have h_sum_hyp_288 : ∑ c, algebraMap L (mvpolyPolyDef_804 hM ρ) (a' 0 c) * IsDiffMatrixMatrixEventuallyPred hM ρ c = 1 :=
    sum_eq_lem_2164 hρ
  have h_sum_hyp_42 : ∀ i, ∑ c, algebraMap L (mvpolyPolyDef_804 hM ρ) (a' i.succ c) *
      IsDiffMatrixMatrixEventuallyPred hM ρ c = u i := fun i => by simp [a', hu]
  have hu' : (fun i : Fin g => mvpolyPolyDef_894 hM ρ (L' := L) (K' := mvpolyPolyDef_804 hM ρ)
      (a' i.succ) / mvpolyPolyDef_894 hM ρ (a' 0)) = u := by
    funext i
    rw [polynomial_rings_prop_lem_48, polynomial_rings_prop_lem_48, h_sum_hyp_288, div_one, h_sum_hyp_42]
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u))
      (mvpolyPolyDef_804 hM ρ) := by
    have h := (IsPolyCoeffNatDegLePred6 L (mvpolyPolyDef_804 hM ρ) a' (by simp) (by rw [hu']; exact hind)).1
    rwa [hu'] at h
  have val_prod_le_lem_4 : IsTranscendenceBasis L u := by
    obtain ⟨x, hx⟩ := matrix_linear_mem_lem_1702
    exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  obtain ⟨θ, f, A, B, D, hadj, h_step_hyp_18768, witt_subspace_prop_of_mvpoly_poly_lem_138, h_step_hyp_22856, hD⟩ := hP L _ g u hind hfin
  obtain ⟨S, hS⟩ := hG L (mvpolyPolyDef_804 hM ρ) g u θ f A B D (CoreArithmeticNs3768 g M)
    (Fin g × CoreArithmeticNs3768 g M) (IsDiffMatrixMatrixEventuallyPred hM ρ) (fun p => combinatorics_graph_le_lem_1364 p.1 p.2) val_prod_le_lem_4 halg hadj witt_subspace_prop_of_mvpoly_poly_lem_138 hD
    hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hc : IsCompositum b (algebraMap L (mvpolyPolyDef_804 hM ρ)) (algebraMap L' K')
      (algebraMap (mvpolyPolyDef_804 hM ρ) K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨h_inj_hyp_40, h_eq_hyp_3164, h_coeff_eq_hyp_52, hf, hB', h_prod_le_hyp_10, h_step_hyp_5912, he, hs⟩ :=
    hS L' K' b (algebraMap _ K') hc w' hw'
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap (mvpolyPolyDef_804 hM ρ) K').comp
    (algebraMap L (mvpolyPolyDef_804 hM ρ))).toAlgebra
  haveI : IsScalarTower L (mvpolyPolyDef_804 hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hj x).symm
  let a'' : Fin (g + 1) → CoreArithmeticNs3768 g M → L' := fun i c => b (a' i c)
  have matrixLinearDef_1242 : ∀ i, mvpolyPolyDef_894 hM ρ (K' := K') (a'' i) = algebraMap _ K'
      (∑ c, algebraMap L (mvpolyPolyDef_804 hM ρ) (a' i c) * IsDiffMatrixMatrixEventuallyPred hM ρ c) :=
    fun i => sum_eq_lem_882 b hj (a' i)
  have hT : (fun i : Fin g => mvpolyPolyDef_894 hM ρ (K' := K') (a'' i.succ) /
      mvpolyPolyDef_894 hM ρ (K' := K') (a'' 0)) = algebraMap _ K' ∘ u := by
    funext i
    rw [matrixLinearDef_1242, matrixLinearDef_1242, h_sum_hyp_288, map_one, div_one, h_sum_hyp_42]
    rfl
  have htop := CombinatoricsGraphNs168.combinatorics_graph_eq_lem_6364 b hc
  have h_finite_hyp_38 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap _ K' ∘ u))) K' := by
    have h := (IsPolyCoeffNatDegLePred6 L' K' a'' htop (by rw [hT]; exact h_inj_hyp_40)).1
    rwa [hT] at h
  obtain ⟨O, h_eq_hyp_7290, h_step_hyp_48764, hrank⟩ := h_step_hyp_13586 L' K' g (algebraMap _ K' ∘ u) w' h_inj_hyp_40
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_step_hyp_40712 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_step_hyp_22856
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨zmodDef_48, hres⟩ := hU L' K' g (algebraMap _ K' ∘ u) (algebraMap _ K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O h_eq_hyp_3164 (h_step_hyp_18768.map _) h_coeff_eq_hyp_52 h_step_hyp_40712
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_prod_le_hyp_10 d)
    (by obtain ⟨d, hd⟩ := h_step_hyp_5912; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    h_eq_hyp_7290 h_step_hyp_48764 hrank
  obtain ⟨O', h_subset_hyp_190, h_step_hyp_260⟩ := h_step_hyp_11906 L' K' g w' O (algebraMap _ K' ∘ u) h_inj_hyp_40 h_finite_hyp_38 h_eq_hyp_7290 zmodDef_48 hres
  refine ⟨a'', 0, 1, O', by simp, ?_, ?_, ?_, ?_⟩
  · intro i c
    refine Fin.cases ?_ (fun i => ?_) i
    · by_cases h : c = IsMatrixLinearLtPred38 hM <;> simp [a'', a', h]
    · simpa [a'', a'] using he (i, c)
  · rw [matrixLinearDef_1242, h_sum_hyp_288, map_one]
    exact one_ne_zero
  · intro c
    rw [matrixLinearDef_1242, h_sum_hyp_288, map_one, div_one, ← SetLike.mem_coe, h_subset_hyp_190]
    exact hs O h_eq_hyp_7290 c
  · convert h_step_hyp_260 using 1
    rw [← hT]
    funext i
    simp

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50

namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164

public theorem polynomial_rings_eq_lem_558 : AbelianHeightsNs50 :=
  AbelianHeightsNs50.schemes_curves_mem_lem_314 AbelianHeightsNs50.polynomial_rings_eq_lem_3246 AbelianHeightsNs50.artin_galois_eq_lem_5074
    AbelianHeightsNs50.artin_galois_eq_lem_8464 AbelianHeightsNs50.mvpoly_poly_exists_lem

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164
