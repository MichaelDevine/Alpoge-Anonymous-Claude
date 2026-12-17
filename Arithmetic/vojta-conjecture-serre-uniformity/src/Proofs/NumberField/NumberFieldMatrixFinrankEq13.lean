import Proofs.NumberField.NumberFieldMatrixFinrankLe7
import Proofs.NumberField.NumberFieldMatrixFinrankLe

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F}
namespace AuxNs1473

private theorem matrix_eq_lem_4 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] (X : (B.pl ℓ).T.toAuxStruct26.Sub ι) :
    B.op ℓ (1 : Matrix ι ι (𝓞 F)) X = X := by
  have h := B.matrix_fld_17 ℓ (1 : Matrix ι ι ℤ) X
  rw [AuxStruct26.Sub.aux_lem_78] at h
  simpa [aux_sym_9362] using h

private theorem eq_of_matrix_lem_531 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_step_36891 : t' * t = 1) (X : (B.pl ℓ).T.toAuxStruct26.Sub ι) : B.op ℓ t' (B.op ℓ t X) = X := by
  rw [← B.op_mul, h_step_36891, matrix_eq_lem_4]

private theorem le_of_matrix_lem_63 (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    {X Y : (B.pl ℓ).T.toAuxStruct26.Sub ι} (h : X ≤ Y) : B.op ℓ t X ≤ B.op ℓ t Y := by
  have := B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private def matrixDef_218 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_step_36891 : t' * t = 1) : (B.pl ℓ).T.toAuxStruct26.Sub ι ≃o (B.pl ℓ).T.toAuxStruct26.Sub ι where
  toFun := B.op ℓ t
  invFun := B.op ℓ t'
  left_inv := eq_of_matrix_lem_531 ℓ h_step_36891
  right_inv := eq_of_matrix_lem_531 ℓ (mul_eq_one_comm.1 h_step_36891)
  map_rel_iff' := by
    intro X Y
    refine ⟨fun h => ?_, le_of_matrix_lem_63 ℓ t⟩
    simpa only [Equiv.coe_fn_mk, eq_of_matrix_lem_531 ℓ h_step_36891] using le_of_matrix_lem_63 ℓ t' h

private theorem aux_sym_6195 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_step_36891 : t' * t = 1) (S : B.M.Sub ι) : B.aux_sym_2528 ℓ (S.map (aux_sym_137 t)) = B.op ℓ t (B.aux_sym_2528 ℓ S) := by
  refine le_antisymm ?_ (B.matrix_fld_13 ℓ t S)
  have hS : (S.map (aux_sym_137 t)).map (aux_sym_137 t') = S := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, aux_sym_137, aux_sym_137, ← Matrix.map_mul, h_step_36891, Matrix.map_one _ (map_zero _) (map_one _),
      AuxStruct26.Sub.aux_lem_78]
  calc B.aux_sym_2528 ℓ (S.map (aux_sym_137 t))
      = B.op ℓ t (B.op ℓ t' (B.aux_sym_2528 ℓ (S.map (aux_sym_137 t)))) :=
        (eq_of_matrix_lem_531 ℓ (mul_eq_one_comm.1 h_step_36891) _).symm
    _ ≤ B.op ℓ t (B.aux_sym_2528 ℓ ((S.map (aux_sym_137 t)).map (aux_sym_137 t'))) := le_of_matrix_lem_63 ℓ t (B.matrix_fld_13 ℓ t' _)
    _ = B.op ℓ t (B.aux_sym_2528 ℓ S) := by rw [hS]

private theorem eq_of_matrix_lem_452 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t t' : Matrix ι ι (𝓞 F)} (h_step_36891 : t' * t = 1) (X Y : (B.pl ℓ).T.toAuxStruct26.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) = (B.pl ℓ).T.rel X Y := by
  refine le_antisymm (h.le_of_matrix_lem_98 ℓ t X Y) ?_
  have := h.le_of_matrix_lem_98 ℓ t' (B.op ℓ t X) (B.op ℓ t Y)
  rwa [eq_of_matrix_lem_531 ℓ h_step_36891, eq_of_matrix_lem_531 ℓ h_step_36891] at this

private theorem aux_lem_389 (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι] {t t' : Matrix ι ι (𝓞 F)}
    (h_step_36891 : t' * t = 1) (n : B.X ℓ) (hn : B.aux_decl_355 ℓ n) : B.op ℓ t (n.pt.1.pow ι) = n.pt.1.pow ι := by
  refine le_antisymm (B.le_of_matrix_lem_71 ℓ t n hn) ?_
  calc n.pt.1.pow ι = B.op ℓ t (B.op ℓ t' (n.pt.1.pow ι)) := (eq_of_matrix_lem_531 ℓ (mul_eq_one_comm.1 h_step_36891) _).symm
    _ ≤ B.op ℓ t (n.pt.1.pow ι) := le_of_matrix_lem_63 ℓ t (B.le_of_matrix_lem_71 ℓ t' n hn)

theorem eq_of_matrix_lem_174 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ) (h_step_36891 : t' * t = 1) (hn : B.aux_decl_355 ℓ n) :
    B.aux_sym_7820 ℓ (S.map (aux_sym_137 t) : B.M.Sub ι) n = B.aux_sym_7820 ℓ S n := by
  have hX := (B.fld_288 ℓ S).1.1
  unfold AuxNs4244.aux_sym_7820 aux_sym_223.aux_sym_6907
  rw [aux_sym_6195 ℓ h_step_36891]
  congr 1
  funext φ
  unfold aux_sym_223.aux_sym_204
  rw [← h.eq_of_matrix_lem_268 ℓ t (-φ) hX]
  conv_lhs => rw [← aux_lem_389 ℓ h_step_36891 n hn]
  have hinf := (matrixDef_218 ℓ h_step_36891).map_inf (n.pt.1.pow ι) ((B.pl ℓ).T.aux_sym_9569 (-φ) (B.aux_sym_2528 ℓ S))
  change B.op ℓ t _ = B.op ℓ t _ ⊓ B.op ℓ t _ at hinf
  rw [← hinf, eq_of_matrix_lem_452 h ℓ h_step_36891, eq_of_matrix_lem_452 h ℓ h_step_36891]

end AuxNs1473

end aux_sym_5167.aux_sym_10058
