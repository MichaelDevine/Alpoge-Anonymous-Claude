import Proofs.NumberField.NumberFieldMatrixFinrank17
import Proofs.Matrix.MatrixSubmoduleAlgHom5

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

private def matrixDef_107 {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type) [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem matrix_alg_hom_eq_lem_4 {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    aux_decl_46 b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  AuxNs6263.matrix_alg_hom_eq_lem b t

private theorem matrix_eq_lem_296 {M : aux_sym_3844.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (AuxStruct26.Sub.aux_decl_151 fun _ : J => B).aux_sym_254 (Matrix.blockDiagonal fun _ : J => t) = AuxStruct26.Sub.aux_decl_151 fun _ : J => B.aux_sym_254 t :=
  AuxStruct26.Sub.ext fun x => by simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_46, AuxNs6263.matrix_lem_104]

namespace AuxNs3692
variable {A : aux_sym_279} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : AuxNs3692 A.toAuxStruct53 𝔽 ω)

private theorem card_lem_2 : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem aux_iff_lem_1596 {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : aux_sym_3844.aux_sym_6360 (S ⊓ T) = aux_sym_3844.aux_sym_6360 S := by
    have h3 := congrArg aux_sym_3844.aux_sym_6360 h1
    rw [E.st.aux_sym_6360, E.st.aux_sym_6360] at h3
    exact mul_left_cancel₀ card_lem_2.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (aux_sym_3844.aux_sym_4351 hlt).ne h2)

private theorem aux_sym_8880 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.aux_iff_lem_1596.1 h.le) (E.aux_iff_lem_1596.1 h.ge)

private theorem aux_eq_lem_82 {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.aux_sym_8880 (by rw [map_bot (E.st.e ι), E.aux_sym_2495]; exact AuxStruct26.Sub.aux_eq_lem_14133)

private theorem aux_lem_120 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) = E.ext ι U ⊓ E.ext ι V :=
  E.aux_sym_8880 (by rw [map_inf (E.st.e ι), E.aux_sym_2495, E.aux_sym_2495, E.aux_sym_2495]; exact AuxStruct26.Sub.aux_eq_lem_2226 (fun _ => U) fun _ => V)

private theorem aux_lem_205 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) = E.ext ι U ⊔ E.ext ι V :=
  E.aux_sym_8880 (by rw [map_sup (E.st.e ι), E.aux_sym_2495, E.aux_sym_2495, E.aux_sym_2495]; exact AuxStruct26.Sub.aux_eq_lem_14642 (fun _ => U) fun _ => V)

private theorem aux_eq_lem_62 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.aux_sym_8880 (by rw [E.st.map, E.aux_sym_2495, E.aux_sym_2495, matrix_alg_hom_eq_lem_4, AuxNs6263.aux_eq_lem_1473])

private theorem alg_hom_eq_of_matrix_lem_5 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.aux_sym_254 t) = (E.ext κ U).aux_sym_254 (t.map (algebraMap ℚ 𝔽)) :=
  E.aux_sym_8880 (by rw [E.st.comap, E.aux_sym_2495, E.aux_sym_2495, matrix_alg_hom_eq_lem_4, matrix_eq_lem_296])

private theorem aux_lem_19961 {ι : Type} [Fintype ι] (U : A.M.Sub ι) : aux_sym_3844.aux_sym_6360 (E.ext ι U) = aux_sym_3844.aux_sym_6360 U := by
  have h := E.st.aux_sym_6360 (E.ext ι U)
  rw [E.aux_sym_2495, aux_sym_3844.sum_eq_lem_443, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ card_lem_2.ne' h).symm

private theorem aux_eq_lem_12894 {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : AuxStruct315.aux_decl_247 (E.ext ι U) (E.ext ι V) = AuxStruct315.aux_decl_247 U V := by
  rw [AuxStruct315.aux_decl_247, AuxStruct315.aux_decl_247, ← E.aux_lem_205, ← E.aux_lem_120, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150,
    aux_sym_3844.aux_eq_lem_4150, E.aux_lem_19961, E.aux_lem_19961]

private theorem matrix_le_lem_46 {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521, aux_sym_324]
  exact S.1.smul_mem c hx

private theorem sum_eq_lem_923 {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem aux_eq_lem_9285 {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (matrixDef_107 E.b ι) = S := by
  refine E.aux_sym_8880 ?_
  rw [E.st.map, E.aux_sym_2495]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, aux_sym_6589, rfl⟩
    have key : aux_sym_4249.aux_sym_47 A.M.W (aux_decl_46 E.b (matrixDef_107 E.b ι)) v =
        ∑ m, aux_sym_4249.aux_sym_47 A.M.W (aux_decl_46 E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [aux_sym_9294, Finset.sum_apply, aux_decl_46, matrixDef_107, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (aux_decl_46 E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.matrix_le_lem_46 _ S)
    exact hle ⟨_, AuxStruct26.Sub.aux_sym_46.1 aux_sym_6589 m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, AuxStruct26.Sub.aux_sym_46.2 fun m => (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [aux_sym_9294, aux_decl_46, matrixDef_107, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_eq_lem_923, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem aux_sym_10175 {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : AuxStruct26.AuxNs457 E.B.aux_decl_72 ι S) :
    AuxStruct26.AuxNs457 A.aux_decl_72 (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.aux_sym_2495]
    exact AuxStruct26.AuxNs457.aux_decl_151 fun _ => AuxStruct26.AuxNs457.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact AuxStruct26.AuxNs457.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem aux_sym_11001 {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : AuxStruct26.AuxNs457 A.aux_decl_72 ι U) :
    AuxStruct26.AuxNs457 E.B.aux_decl_72 ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact AuxStruct26.AuxNs457.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.aux_eq_lem_82]; exact AuxStruct26.AuxNs457.bot _
  | inf _ _ a b => rw [E.aux_lem_120]; exact a.inf b
  | sup _ _ a b => rw [E.aux_lem_205]; exact a.sup b
  | map t _ a => rw [E.aux_eq_lem_62]; exact a.map _
  | comap t _ a => rw [E.alg_hom_eq_of_matrix_lem_5]; exact a.comap _

private theorem aux_lt_lem_486 {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', AuxStruct26.AuxNs457 E.B.aux_decl_72 ι S' ∧ AuxStruct315.aux_decl_247 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (matrixDef_107 E.b ι), (E.aux_sym_11001 hY).map _, ?_⟩
  calc AuxStruct315.aux_decl_247 S ((E.ext _ Y).map (matrixDef_107 E.b ι))
      = AuxStruct315.aux_decl_247 ((E.ext _ (E.st.e ι S)).map (matrixDef_107 E.b ι)) ((E.ext _ Y).map (matrixDef_107 E.b ι)) := by
        rw [E.aux_eq_lem_9285]
    _ ≤ AuxStruct315.aux_decl_247 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := aux_sym_3844.le_of_matrix_lem_186 _ _ _
    _ = AuxStruct315.aux_decl_247 (E.st.e ι S) Y := E.aux_eq_lem_12894 _ _
    _ < ε := hd

end AuxNs3692

theorem aux_lem_26725 : auxDef_7433 := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.aux_sym_10175 h, fun _ _ _ h => E.aux_sym_11001 h, fun _ _ S ε hε => E.aux_lt_lem_486 S ε hε⟩

end aux_sym_5167.aux_sym_10058
