import Proofs.MvPolynomial.MvpolyMatrixDetEq12
import Proofs.NumberField.NumberFieldPlaceMvpoly11

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial NumberField aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One aux_sym_5167.One.AuxNs3470 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)

private theorem mvpoly_le_lem_333 {γ ι F : Type} [Field F] (c : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem aux_lem_1873 : AuxNs3470 := by
  intro aux_sym_7170 aux_sym_8186 gate F _ _ K k L Q s r 𝓛 c x V A J hk h_step_22207 hs hr hK hs' size h_step_31185 aux_sym_5952 hsum h_step_9445
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : aux_sym_217 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ auxDef_4408 K k L :=
    (aux_sym_3857 aux_sym_8186 l _ _ (le_trans (by omega) (aux_sym_10469 L K l))).trans
      (aux_lem_28060 (le_trans (Nat.le_add_right _ 2) (hl ▸ aux_lem_33159 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40) (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (mvpoly_le_lem_333 _ _).trans (size.2.2 i).1) (hl ▸ aux_le_lem_4481 K k L h_step_22207) hl.ge le_rfl
    size h_step_31185
  generalize aux_sym_217 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ auxDef_4408 K k L = κ at le aux_sym_5952 ⊢
  have aux_sym_1139 : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, AuxNs143 x A (Fin.elim0 : Matrix (Fin 0) _ F) q := fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => h_step_31185.aux_sym_1516 i j, Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := aux_sym_1139 i
      simp [Matrix.vecMul, dotProduct, h_step_31185.aux_sym_1516]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [aux_sym_349.aux_sym_2211, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ aux_decl_136 c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (aux_sym_7170 F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le) (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) aux_sym_5952) hsum h_step_9445
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective aux_sym_1139 α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end aux_sym_5167.AuxNs108
