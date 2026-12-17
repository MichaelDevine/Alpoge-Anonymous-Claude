import Proofs.NumberField.NumberFieldMatrixFinrankEq36

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5333

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']

private theorem of_finrank_lem_4 (f : ι → ι') (y : ι' × AuxNs1909 F → W)
    (a : ι × Fin (finrank ℚ F)) :
    aux_sym_47 W (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι')) y (Sum.inl (f a.1, a.2)) =
      aux_sym_47 W (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [aux_sym_9294, aux_sym_9362, Matrix.map_apply, matrixFinrankDef_3, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem of_finrank_lem_3 (f : ι → ι') (y : ι' × AuxNs1909 F → W)
    (a : ι × Fin (finrank ℚ F)) :
    aux_sym_47 W (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι')) y (Sum.inr (f a.1, a.2)) =
      aux_sym_47 W (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [aux_sym_9294, aux_sym_9362, Matrix.map_apply, matrixFinrankDef_3, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem of_finrank_lem_7 {M : AuxStruct26.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    AuxStruct26.Sub.map (aux_sym_9362 ℚ (matrixFinrankDef ω e ι)) Z =
        AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e ι)) Z := by
  classical
  exact AuxStruct26.Sub.eq_of_matrix_lem_882 (by rw [← AuxNs5324.eq_of_matrix_lem_2, aux_eq_lem_16554, AuxNs5324.matrix_eq_lem_6])
    (by rw [← AuxNs5324.eq_of_matrix_lem_2, aux_eq_lem_2981, AuxNs5324.matrix_eq_lem_6]) Z

end Helpers

private theorem mem_of_matrix_lem_51 {M : AuxStruct26.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => aux_sym_47 M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => aux_sym_47 M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [aux_sym_9294, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F} (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B) (e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem aux_lem_27805 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    auxDef_12118 aux_sym_8134 e (S.aux_sym_6126 S' : B.M.Sub (ι ⊕ κ)) =
      aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib ι κ (AuxNs1909 F)).symm
          (aux_sym_279.aux_decl_764 (auxDef_12118 aux_sym_8134 e S) (auxDef_12118 aux_sym_8134 e S')) := by
  unfold auxDef_12118
  rw [AuxNs5864.aux_lem_7366 aux_sym_8134.st]
  dsimp only [aux_sym_279.aux_sym_4418, aux_sym_279.aux_decl_764]
  rw [of_finrank_lem_7, of_finrank_lem_7, of_finrank_lem_7]
  refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ?_
  rw [AuxNs5324.aux_iff_lem_1709, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.iff_of_matrix_lem,
      AuxStruct26.Sub.aux_iff_lem_1132,
    AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_iff_lem_1132, AuxNs5324.aux_iff_lem_1709, AuxNs5324.aux_iff_lem_1709, AuxStruct26.Sub.aux_iff_lem_1132,
        AuxStruct26.Sub.aux_iff_lem_1132]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    of_finrank_lem_4 ω e (Sum.inl : ι → ι ⊕ κ),
        of_finrank_lem_4 ω e (Sum.inr : κ → ι ⊕ κ),
    of_finrank_lem_3 ω e (Sum.inl : ι → ι ⊕ κ),
        of_finrank_lem_3 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem aux_eq_lem_7627 (g : aux_sym_4202 aux_sym_247) (S : B.M.Sub ι) :
    auxDef_12118 aux_sym_8134 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (auxDef_12118 aux_sym_8134 e S) := by
  unfold auxDef_12118
  rw [aux_sym_8134.act, ← AuxNs5466.aux_eq_lem_12240]
  exact ((A.act.hom g).aux_sym_2216 _ _).symm

theorem aux_eq_lem_15722 (U : A.M.Sub Unit) : auxDef_12118 aux_sym_8134 e (B.ext U) = AuxStruct26.Sub.aux_decl_151 fun _ :
    AuxNs1909 F => U := by
  classical
  unfold auxDef_12118
  rw [aux_sym_8134.aux_sym_2495]
  dsimp only [aux_sym_279.aux_sym_4418, aux_sym_279.aux_decl_764]
  rw [of_finrank_lem_7]
  refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ?_
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_iff_lem_1132, AuxStruct26.Sub.aux_sym_46, AuxStruct26.Sub.aux_sym_46, AuxStruct26.Sub.aux_sym_46]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixFinrankDef ω e Unit))
        (aux_sym_47 A.M.W (aux_sym_9362 ℚ (matrixFinrankDef_3 ω e Unit)) y) = y := by
      rw [aux_sym_2966, ← AuxNs5324.eq_of_matrix_lem_2, aux_eq_lem_16554, AuxNs5324.matrix_eq_lem_6, aux_sym_324]
    rw [← hy]
    exact mem_of_matrix_lem_51 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => mem_of_matrix_lem_51 U _ y hz (Sum.inl ((), q)),
      fun q => mem_of_matrix_lem_51 U _ y hz (Sum.inr ((), q))⟩

end AuxNs5333

end aux_sym_5167.aux_sym_10058
