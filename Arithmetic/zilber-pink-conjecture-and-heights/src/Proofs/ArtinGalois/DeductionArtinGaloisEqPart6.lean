import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart12
import Proofs.WittSubspace.DeductionWittSubspaceEqPart5
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart17
import Proofs.WittSubspace.DeductionWittSubspaceEq

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem artin_galois_eq_lem_6352 (σ : Gal(M/K)) (x : Mˣ) :
    ((IsArtinGaloisMemPred34 K M σ x : Mˣ) : M) = σ (x : M) := rfl

private noncomputable def IsCoreArithmeticLePred332 (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out

private theorem artin_galois_prop_of_inf_place_lem_12 (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • IsCoreArithmeticLePred332 (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [IsCoreArithmeticLePred332, ← hg, inv_smul_smul]

private theorem artin_galois_prop_of_inf_place_lem_10 (σ : Gal(M/K)) (w : InfinitePlace M) :
    IsCoreArithmeticLePred332 (K := K) (σ • w) = IsCoreArithmeticLePred332 (K := K) w := by
  unfold IsCoreArithmeticLePred332
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))

private noncomputable def combinatoricsGraphDef_260 (w : InfinitePlace M) : Gal(M/K) :=
  (artin_galois_prop_of_inf_place_lem_12 (K := K) w).choose

private theorem artin_galois_eq_of_inf_place_lem_2 (w : InfinitePlace M) : combinatoricsGraphDef_260 (K := K) w • IsCoreArithmeticLePred332 (K := K) w = w :=
  (artin_galois_prop_of_inf_place_lem_12 (K := K) w).choose_spec

private noncomputable def infPlaceDef_36 (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (artin_galois_eq_of_inf_place_log_lem (K := K) v).choose

private theorem log_prop_of_inf_place_lem (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((infPlaceDef_36 (K := K) v : Mˣ) : M)) < 0 :=
  (artin_galois_eq_of_inf_place_log_lem (K := K) v).choose_spec.1 w h

private theorem artin_galois_prop_of_inf_place_lem_8 (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((infPlaceDef_36 (K := K) v : Mˣ) : M) = (infPlaceDef_36 (K := K) v : Mˣ) :=
  (artin_galois_eq_of_inf_place_log_lem (K := K) v).choose_spec.2 g h

private noncomputable def expDef_4 (w : InfinitePlace M) : Mˣ :=
  IsArtinGaloisMemPred34 K M (combinatoricsGraphDef_260 (K := K) w) (infPlaceDef_36 (K := K) (IsCoreArithmeticLePred332 (K := K) w))

private theorem inf_place_mem_lem_2 (w : InfinitePlace M) : expDef_4 (K := K) w ∈ infPlaceDef_28 M :=
  ideal_mem_lem_186 _ _ ⟨_, rfl⟩

private theorem artin_galois_prop_of_inf_place_lem (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • IsCoreArithmeticLePred332 (K := K) w = w) :
    expDef_4 (K := K) w = IsArtinGaloisMemPred34 K M g (infPlaceDef_36 (K := K) (IsCoreArithmeticLePred332 (K := K) w)) := by
  apply Units.ext
  rw [expDef_4, artin_galois_eq_lem_6352, artin_galois_eq_lem_6352]
  have hfix : (g⁻¹ * combinatoricsGraphDef_260 (K := K) w) • IsCoreArithmeticLePred332 (K := K) w = IsCoreArithmeticLePred332 (K := K) w := by
    rw [mul_smul, artin_galois_eq_of_inf_place_lem_2, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (artin_galois_prop_of_inf_place_lem_8 (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1

private theorem artin_galois_prop_of_inf_place_lem_4 (σ : Gal(M/K)) (w : InfinitePlace M) :
    IsArtinGaloisMemPred34 K M σ (expDef_4 (K := K) w) = expDef_4 (K := K) (σ • w) := by
  rw [artin_galois_prop_of_inf_place_lem (σ • w) (σ * combinatoricsGraphDef_260 (K := K) w) (by rw [artin_galois_prop_of_inf_place_lem_10, mul_smul, artin_galois_eq_of_inf_place_lem_2]), artin_galois_prop_of_inf_place_lem_10]
  apply Units.ext
  rw [expDef_4, artin_galois_eq_lem_6352, artin_galois_eq_lem_6352, artin_galois_eq_lem_6352, AlgEquiv.mul_apply]

private theorem log_prop_of_inf_place_lem_4 (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((expDef_4 (K := K) w : Mˣ) : M)) < 0 := by
  have coeff_ne_zero_of_val_lem : (combinatoricsGraphDef_260 (K := K) w)⁻¹ • w' ≠ IsCoreArithmeticLePred332 (K := K) w := by
    intro h'
    apply h
    rw [← artin_galois_eq_of_inf_place_lem_2 (K := K) w, ← h', smul_inv_smul]
  have := log_prop_of_inf_place_lem (K := K) (IsCoreArithmeticLePred332 (K := K) w) _ coeff_ne_zero_of_val_lem
  rw [InfinitePlace.smul_apply] at this
  simpa [expDef_4, artin_galois_eq_lem_6352, AlgEquiv.aut_inv] using this

private noncomputable def infPlaceProdInfPlaceDef_2 (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, expDef_4 (K := K) w ^ f w

private theorem inf_place_mem_lem (f : InfinitePlace M → ℤ) : infPlaceProdInfPlaceDef_2 (K := K) f ∈ infPlaceDef_28 M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (inf_place_mem_lem_2 w) _

private noncomputable def abelianHeightsDef_426 : sumDef_206 (InfinitePlace M) →+ Additive (infPlaceDef_28 M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ), inf_place_mem_lem (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change infPlaceProdInfPlaceDef_2 (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ) * infPlaceProdInfPlaceDef_2 (K := K) (g : InfinitePlace M → ℤ)
    simp only [infPlaceProdInfPlaceDef_2, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

private theorem artin_galois_prop_of_inf_place_lem_2 (f : sumDef_206 (InfinitePlace M)) :
    ((Additive.toMul (abelianHeightsDef_426 (K := K) f) : infPlaceDef_28 M) : Mˣ) = infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ) := rfl

private theorem log_prop_of_inf_place_lem_2 (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((expDef_4 (K := K) w : Mˣ) : M)) := by
  rw [infPlaceProdInfPlaceDef_2, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

theorem inf_place_eq_zero_lem_4 (σ : Gal(M/K)) :
    ∃ ψ : sumDef_206 (InfinitePlace M) →+ Additive (infPlaceDef_28 M),
      (∀ f, ψ (artinGaloisDef_230 (artinGaloisDef_362 (infPlaceDef_14 K M σ)) (sumDef_206 (InfinitePlace M))
          (witt_subspace_mem_lem_448 _) f) =
        artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨abelianHeightsDef_426 (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change infPlaceProdInfPlaceDef_2 (K := K) (fun w => (f : InfinitePlace M → ℤ) (infPlaceDef_14 K M σ w)) =
      IsArtinGaloisMemPred34 K M σ (infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ))
    rw [infPlaceProdInfPlaceDef_2, infPlaceProdInfPlaceDef_2, map_prod]
    simp only [map_zpow, artin_galois_prop_of_inf_place_lem_4]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [infPlaceDef_14, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (abelianHeightsDef_426 (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (abelianHeightsDef_426 (K := K) f))).mp hfin
      exact (infPlaceDef_28 M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((infPlaceProdInfPlaceDef_2 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := witt_subspace_eq_zero_of_sum_lem_8
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((expDef_4 (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (log_prop_of_inf_place_lem_4 w w' h))
      (fun w => by
        obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := inf_place_mem_lem_2 (K := K) w
        rw [← core_arithmetic_eq_lem_15176]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := log_prop_of_inf_place_lem_2 (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((expDef_4 (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((expDef_4 (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
