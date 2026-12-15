import Proofs.AbelianHeights.OneAlgebraAbelianHeightsEq
import Proofs.WittSubspace.RelativeFormDefsOrder

noncomputable section
namespace Arithmetic2.RelativeForm
open MvPolynomial NumberField Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.One Arithmetic2.One.AbelianHeightsAlgebraNs Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

private theorem tot_deg_le_of_mvpoly_poly_lem_340 {γ ι F : Type} [Field F] (c : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem tot_deg_le_lem_8 : AbelianHeightsAlgebraNs := by
  intro IsLogPrimeEqPred witt_subspace_eq_of_mvpoly_poly_lem_350 gate F _ _ K k L Q s r 𝓛 c x V A J hk h_lt_hyp_880 hs hr hK hs' size h_le_hyp_8720 matrix_eq_zero_lem_168 hsum h_eq_hyp_1620
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : artinGaloisDef_40 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ wittSubspaceDef_372 K k L :=
    (core_arithmetic_le_lem_2330 witt_subspace_eq_of_mvpoly_poly_lem_350 l _ _ (le_trans (by omega) (abelian_heights_le_lem_1134 L K l))).trans
      (core_arithmetic_le_lem_5722 (le_trans (Nat.le_add_right _ 2) (hl ▸ core_arithmetic_le_lem_6780 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40) (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (tot_deg_le_of_mvpoly_poly_lem_340 _ _).trans (size.2.2 i).1) (hl ▸ abelian_heights_le_lem_518 K k L h_lt_hyp_880) hl.ge le_rfl
    size h_le_hyp_8720
  generalize artinGaloisDef_40 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ wittSubspaceDef_372 K k L = κ at le matrix_eq_zero_lem_168 ⊢
  have combinatorics_graph_eq_lem_462 : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, CombinatoricsGraphNs10 x A (Fin.elim0 : Matrix (Fin 0) _ F) q := fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => h_le_hyp_8720.submodule_exists_of_sum_prod_lem i j, Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := combinatorics_graph_eq_lem_462 i
      simp [Matrix.vecMul, dotProduct, h_le_hyp_8720.submodule_exists_of_sum_prod_lem]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [WittSubspaceNs70.logHeightFinrankDef_2, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ height_2 c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (IsLogPrimeEqPred F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le) (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) matrix_eq_zero_lem_168) hsum h_eq_hyp_1620
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective combinatorics_graph_eq_lem_462 α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end Arithmetic2.RelativeForm
