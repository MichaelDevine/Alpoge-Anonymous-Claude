module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearEqPart6
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLe
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNePart2
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

theorem sum_le_lem_1020 [IsAlgClosed k] [CoreArithmeticNs2252 k L] {coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
    [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380} (hP : R.ArtinGaloisNs92 x) {t : L} (ht : R.ArtinGaloisNs1984 t) {n : ℕ}
    {a b : Fin n → L} (ha : ∀ i, a i ∈ artinGaloisDef_962 k t) (hb : ∀ i, b i ∈ artinGaloisDef_962 k t)
    (h_step_hyp_27878 : ∀ i, a i ∈ R.W) (h_step_hyp_63144 : ∀ i, b i ∈ R.W) {Q : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380} (hQ : Q.1 (R.combinatoricsGraphDef_30 t) ≤ 1) :
    Q.1 (R.combinatoricsGraphDef_30 (∑ i, a i * matrixLinearDef_196 k x (b i))) ≤ WithZero.exp (submoduleSuppDef coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x) Q) := by
  rw [sum_mem_lem_1140 fun i _ => mul_mem (h_step_hyp_27878 i) (hP.prop_fld_50 _ (h_step_hyp_63144 i))]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [polynomial_rings_eq_lem_2366 (h_step_hyp_27878 i) (hP.prop_fld_50 _ (h_step_hyp_63144 i)), hP.prop_fld_2248 _ (h_step_hyp_63144 i), map_mul]
  exact mul_le_of_le_one_of_le (ht.artin_galois_mem_lem_1358 (ha i) Q hQ)
    (artin_galois_le_lem_2110 hP.val_fld_4008 (ht.artin_galois_mem_lem_1358 (hb i) Q hQ))

theorem matrix_linear_mem_of_submodule_lem_178 [IsAlgClosed k] [CoreArithmeticNs2252 k L] (hx : IsDerivCoeffExistsPred2 k x)
    (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) :
    ∃ T : Finset k, ∀ (coreArithmeticDef_352 MatrixLinearNs380 : Type) [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]
      (R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380), R.IsFrame x y → (∀ a ∈ T, a ∈ R.matrixLinearDef_1540) → R.ArtinGaloisNs92 x →
        genus k L = genus coreArithmeticDef_352 MatrixLinearNs380 := by
  classical
  let e := Module.finBasis k (matrixDef_200 (submoduleSuppDef k x))
  let u : Fin (finrank k (matrixDef_200 (submoduleSuppDef k x))) → L := fun i => (e i : L)
  have hu : LinearIndependent k u := e.linearIndependent.map' _ (matrixDef_200 (submoduleSuppDef k x)).ker_subtype
  have hmem : ∀ i, u i ∈ matrixDef_200 (submoduleSuppDef k x) := fun i => (e i).2
  have hxi : Transcendental k x⁻¹ := fun h => hx.1 (IsAlgebraic.inv_iff.1 h)
  choose n a b ha hb hab using fun i => sum_exists_lem_146 hx hx.1 (hmem i)
  choose n' a' b' ha' hb' hab' using fun i => sum_exists_lem_146 hx hxi (hmem i)
  obtain ⟨T₁, hT₁⟩ := matrix_linear_mem_of_lin_indep_submodule_lem hy hu
  let s : Finset L := Finset.univ.biUnion fun i =>
    (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪ (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i))
  obtain ⟨T₂, hT₂⟩ := matrix_linear_mem_of_submodule_lem_24 hy s
  refine ⟨T₁ ∪ T₂, fun coreArithmeticDef_352 MatrixLinearNs380 _ _ _ _ _ R hF hT hP => le_antisymm ?_ hF.val_fld_4866.artin_galois_le_of_finrank_lem_4⟩
  have hO := hT₁ coreArithmeticDef_352 MatrixLinearNs380 R hF fun c hc => hT c (Finset.mem_union_left _ hc)
  have hW := hT₂ coreArithmeticDef_352 MatrixLinearNs380 R hF fun c hc => hT c (Finset.mem_union_right _ hc)
  have h_step_hyp_59778 : ∀ i, ∀ {f : L}, f ∈ (Finset.univ.image (a i) ∪ Finset.univ.image (b i)) ∪
      (Finset.univ.image (a' i) ∪ Finset.univ.image (b' i)) → f ∈ s :=
    fun i _ hf => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hf⟩
  have core_arithmetic_eq_of_has_deriv_lem : ∀ {m : ℕ} {g : Fin m → L} (j : Fin m), g j ∈ Finset.univ.image g :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hs : ∀ i, (∀ j, a i j ∈ R.W) ∧ (∀ j, b i j ∈ R.W) ∧ (∀ j, a' i j ∈ R.W) ∧ (∀ j, b' i j ∈ R.W) :=
    fun i => ⟨fun j => hW _ (h_step_hyp_59778 i (Finset.mem_union_left _ (Finset.mem_union_left _ (core_arithmetic_eq_of_has_deriv_lem j)))),
      fun j => hW _ (h_step_hyp_59778 i (Finset.mem_union_left _ (Finset.mem_union_right _ (core_arithmetic_eq_of_has_deriv_lem j)))),
      fun j => hW _ (h_step_hyp_59778 i (Finset.mem_union_right _ (Finset.mem_union_left _ (core_arithmetic_eq_of_has_deriv_lem j)))),
      fun j => hW _ (h_step_hyp_59778 i (Finset.mem_union_right _ (Finset.mem_union_right _ (core_arithmetic_eq_of_has_deriv_lem j))))⟩
  have hres : ∀ i, R.combinatoricsGraphDef_30 (u i) ∈ matrixDef_200 (submoduleSuppDef coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) := by
    intro i Q
    by_cases hQ : Q.1 (R.combinatoricsGraphDef_30 x) ≤ 1
    · rw [hab i]
      exact sum_le_lem_1020 hP hF.val_fld_4866 (ha i) (hb i) (hs i).1 (hs i).2.1 hQ
    · have hQ' : Q.1 (R.combinatoricsGraphDef_30 x⁻¹) ≤ 1 := by
        rw [artin_galois_eq_zero_lem_860, map_inv₀]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hQ))
      rw [hab' i]
      exact sum_le_lem_1020 hP hF.val_fld_4866.core_arithmetic_eq_lem_90 (ha' i) (hb' i) (hs i).2.2.1 (hs i).2.2.2 hQ'
  have hli : LinearIndependent coreArithmeticDef_352 fun i => (⟨R.combinatoricsGraphDef_30 (u i), hres i⟩ : matrixDef_200 (submoduleSuppDef coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x))) :=
    LinearIndependent.of_comp (matrixDef_200 (submoduleSuppDef coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x))).subtype hO.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have h1 := (deg_eq_lem_46 hx).2
  have h2 := (deg_eq_lem_46 hP.val_fld_4008).2
  unfold tensorLiouvilleDef_12 at h1 h2
  omega

end MatrixLinearNs112

end Arithmetic2.CurveReduction
