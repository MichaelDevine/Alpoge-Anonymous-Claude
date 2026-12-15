import Proofs.MatrixLinear.MatrixLinearNs982MatrixLinearCoeff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

open Module IntermediateField Polynomial Arithmetic2.CoreArithmeticNs3662 MatrixLinearNs982

theorem artin_galois_eq_lem_4204 : IsMatrixLinearEqPred1148 := by
  intro matrix_linear_eq_lem_7804 form canon g hg Ω F _ _ _ _ hG n K _ _ hP
  obtain ⟨i, p, hip, hgen, h_step_hyp_28724⟩ := hP
  obtain ⟨hMU, -, hind⟩ := form g hg Ω F hG
  obtain ⟨t₀, ht₀, matrix_linear_mem_lem_1702, IsPolyCoeffNatDegLePred6⟩ := canon g hg Ω F hG
  have := hG.polynomial_rings_mem_of_has_deriv_deriv_lem
  have : FiniteDimensional Ω⟮t₀⟯ F :=
    (matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem.artinGaloisDef_748 Ω F t₀ fun c hc => matrix_linear_mem_lem_1702 (hc ▸ isAlgebraic_algebraMap c)).1
  have hU : ∀ μ : absDef_170 Ω F, algebraMap Ω F μ ∈ mvpolyPolyDef_1390 Ω F := fun μ => (hMU μ).2 μ.2
  have hpi : ∀ l, (p l).comp (matrixLinearDef_1196 hU) = i.toRingHom := fun l => RingHom.ext fun μ => hip l μ _ rfl
  let L : IntermediateField ℂ K := adjoin ℂ (Set.range i ∪ ⋃ l : Fin n, Set.range (p l.castSucc))
  have h_le_hyp_14560 : ∀ μ, i μ ∈ L := fun μ => subset_adjoin _ _ (Or.inl ⟨μ, rfl⟩)
  have h_step_hyp_46490 : adjoin ℂ ((L : Set K) ∪ Set.range (p (Fin.last n))) = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro x (⟨μ, rfl⟩ | hx)
    · exact subset_adjoin _ _ (Or.inl (h_le_hyp_14560 μ))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact subset_adjoin _ _ (Or.inr hl)
      | cast l =>
        exact subset_adjoin _ _ (Or.inl (subset_adjoin _ _ (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
  obtain ⟨hfd, hle⟩ := finrank_le_lem hU hind ht₀ matrix_linear_mem_lem_1702 L (p (Fin.last n)) i.toRingHom (hpi _) h_le_hyp_14560 h_step_hyp_46490
  refine ⟨L, p (Fin.last n) ⟨t₀, ht₀⟩, ?_, Module.finrank_pos, hle.trans IsPolyCoeffNatDegLePred6⟩
  intro halg
  let : Algebra (absDef_170 Ω F) K := i.toRingHom.toAlgebra
  have : IsScalarTower ℂ (absDef_170 Ω F) K := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  let s : Set K := Set.range fun l : Fin n => p l.castSucc ⟨t₀, ht₀⟩
  let R := Algebra.adjoin (absDef_170 Ω F) s
  have hR : ∀ x ∈ R, IsAlgebraic R x := fun x hx => isAlgebraic_algebraMap (⟨x, hx⟩ : R)
  have h_integrable_hyp_56 : ∀ μ, i μ ∈ R := fun μ => R.algebraMap_mem μ
  let MatrixLinearNs730 := IsArtinGaloisIffPred128 ℂ R K fun c => by rw [← i.commutes]; exact hR _ (h_integrable_hyp_56 _)
  have tensorLiouvilleDef_62 : ∀ μ, i μ ∈ MatrixLinearNs730 := fun μ => hR _ (h_integrable_hyp_56 μ)
  have h_mem_hyp_2430 : ∀ l, p l ⟨t₀, ht₀⟩ ∈ MatrixLinearNs730 → ∀ u, p l u ∈ MatrixLinearNs730 := fun l ht u =>
    matrix_linear_prop_lem_1432 hU hind ht₀ matrix_linear_mem_lem_1702 MatrixLinearNs730.toSubfield (fun _ hx => hx) (p l) i.toRingHom (hpi l) tensorLiouvilleDef_62 ht u
  have hcast : ∀ (l : Fin n) u, p l.castSucc u ∈ MatrixLinearNs730 := fun l =>
    h_mem_hyp_2430 _ (hR _ (Algebra.subset_adjoin ⟨l, rfl⟩))
  have h_ne_zero_hyp_538 : L ≤ MatrixLinearNs730 := by
    rw [adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact tensorLiouvilleDef_62 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      exact hcast l u
  have ht : p (Fin.last n) ⟨t₀, ht₀⟩ ∈ MatrixLinearNs730 := by
    obtain ⟨Q, h_ne_zero_hyp_604, hQ⟩ := halg
    refine matrix_linear_prop_of_coeff_lem (Q.map (algebraMap L K))
      ((Polynomial.map_ne_zero_iff (algebraMap L K).injective).mpr h_ne_zero_hyp_604) (fun m => ?_)
      (by rw [eval_map, ← aeval_def, hQ])
    rw [coeff_map]
    exact h_ne_zero_hyp_538 (Q.coeff m).2
  have h_ne_hyp_124 : MatrixLinearNs730 = ⊤ := by
    rw [eq_top_iff, ← hgen, adjoin_le_iff]
    rintro _ (⟨μ, rfl⟩ | hx)
    · exact tensorLiouvilleDef_62 μ
    · obtain ⟨l, u, rfl⟩ := Set.mem_iUnion.mp hx
      induction l using Fin.lastCases with
      | last => exact h_mem_hyp_2430 _ ht u
      | cast l => exact hcast l u
  have : Algebra.IsAlgebraic R K := ⟨fun x => (h_ne_hyp_124 ▸ IntermediateField.mem_top : x ∈ MatrixLinearNs730)⟩
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk (absDef_170 Ω F) s
  have h2 : Cardinal.mk s ≤ n := Cardinal.mk_range_le.trans (by simp)
  have h3 : Algebra.trdeg ℂ (absDef_170 Ω F) ≤ Algebra.trdeg ℂ Ω :=
    trdeg_le_of_injective (absDef_170 Ω F).val Subtype.val_injective
  have : FaithfulSMul ℂ (absDef_170 Ω F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (absDef_170 Ω F)).injective
  have : FaithfulSMul (absDef_170 Ω F) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap (absDef_170 Ω F) K).injective
  have h4 := trdeg_add_eq ℂ (absDef_170 Ω F) (A := K)
  rw [h_step_hyp_28724] at h4
  rw [hG.dim] at h3
  have h5 : ((3 * g - 3 + (n + 1) : ℕ) : Cardinal) ≤ ((3 * g - 3 + n : ℕ) : Cardinal) := by
    rw [← h4, Nat.cast_add]
    exact add_le_add h3 (h1.trans h2)
  norm_cast at h5
  omega

end Arithmetic2.CoreArithmeticNs3662.PointBounds
