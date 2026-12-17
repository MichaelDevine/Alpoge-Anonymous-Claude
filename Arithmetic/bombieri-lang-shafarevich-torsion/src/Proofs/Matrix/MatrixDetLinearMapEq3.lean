module
public import Proofs.Derivation.DerivationMatrixDet6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open AuxNs60 Matrix

variable {k : Type} [Field k] {𝒮 : AuxNs1802 k} {T : Type} [CommRing T] [Algebra k T] (M : AuxNs400 𝒮 T)

theorem matrix_det_eq_lem_107 (l : AuxNs214 𝒮) (ω : M.aux_sym_3970.aux_sym_4531) :
    aux_sym_2944 M l ω = (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.aux_sym_9223.form (l.2 i) (j.elim 0 fun b => M.aux_sym_3970.linearMapDef_2 (M.aux_sym_9223.func (l.1 b)))) none
      fun i => M.aux_sym_9223.form (l.2 i) ω).det := by
  unfold aux_sym_2944
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply]

theorem aux_eq_lem_10655 (l : AuxNs214 𝒮) (ω ω' : M.aux_sym_3970.aux_sym_4531) : aux_sym_2944 M l (ω + ω') = aux_sym_2944 M l ω + aux_sym_2944 M l ω' := by
  have h : (fun i => M.aux_sym_9223.form (l.2 i) (ω + ω')) =
      (fun i => M.aux_sym_9223.form (l.2 i) ω) + fun i => M.aux_sym_9223.form (l.2 i) ω' :=
    funext fun i => map_add _ _ _
  rw [matrix_det_eq_lem_107, matrix_det_eq_lem_107, matrix_det_eq_lem_107 M l ω', h, det_updateCol_add]

theorem aux_eq_lem_10452 (l : AuxNs214 𝒮) (t : T) (ω : M.aux_sym_3970.aux_sym_4531) : aux_sym_2944 M l (t • ω) = t * aux_sym_2944 M l ω := by
  have h : (fun i => M.aux_sym_9223.form (l.2 i) (t • ω)) = t • fun i => M.aux_sym_9223.form (l.2 i) ω :=
    funext fun i => map_smul _ _ _
  rw [matrix_det_eq_lem_107, matrix_det_eq_lem_107, h, det_updateCol_smul]

def linearMapDef_70 (l : AuxNs214 𝒮) : M.aux_sym_3970.aux_sym_4531 →ₗ[T] T where
  toFun := aux_sym_2944 M l
  map_add' := aux_eq_lem_10655 M l
  map_smul' := aux_eq_lem_10452 M l

@[simp] theorem aux_eq_lem_7516 (l : AuxNs214 𝒮) (ω : M.aux_sym_3970.aux_sym_4531) : linearMapDef_70 M l ω = aux_sym_2944 M l ω := rfl

theorem aux_eq_zero_lem_2024 (l : AuxNs214 𝒮) (z : M.aux_sym_3970.aux_decl_58 𝒮.order) :
    aux_sym_2944 M l (M.aux_sym_3970.linearMapDef_2 z) = 0 := by
  have h := M.aux_sym_10019 (fun j => Option.elim (finSuccEquiv 𝒮.rank j) z fun b => M.aux_sym_9223.func (l.1 b))
    fun i => l.2 (finSuccEquiv 𝒮.rank i)
  rw [aux_sym_2944, ← det_submatrix_equiv_self (finSuccEquiv 𝒮.rank)]
  convert h using 2
  ext i j
  simp only [submatrix_apply, of_apply]
  cases finSuccEquiv 𝒮.rank j <;> rfl

theorem aux_eq_lem_5591 {T' : Type} [CommRing T'] [Algebra k T'] {M' : AuxNs400 𝒮 T'}
    {φ : M.aux_sym_3970.AuxStruct202 M'.aux_sym_3970} {u v : T'} (hc : M.aux_sym_9223.AuxNs178 M'.aux_sym_9223 φ u v) (l : AuxNs214 𝒮)
    (ω : M.aux_sym_3970.aux_sym_4531) : φ.aux_sym_9295 (aux_sym_2944 M l ω) = u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * aux_sym_2944 M' l (φ.push ω) := by
  have hdiff : ∀ γ j, φ.aux_sym_9295 (M.aux_sym_9223.form γ (M.aux_sym_3970.linearMapDef_2 (M.aux_sym_9223.func j))) =
      v * u * M'.aux_sym_9223.form γ (M'.aux_sym_3970.linearMapDef_2 (M'.aux_sym_9223.func j)) := by
    intro γ j
    have hz : (⟨φ.onFun (M.aux_sym_9223.func j), φ.aux_mem_lem_1763 (M.aux_sym_9223.func j).2⟩ :
        M'.aux_sym_3970.aux_decl_58 𝒮.order) = u • M'.aux_sym_9223.func j := Subtype.ext (hc.1 j)
    rw [hc.2, φ.aux_eq_lem_6142, hz, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hM : φ.aux_sym_9295.mapMatrix (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.aux_sym_9223.form (l.2 i) (j.elim ω fun b => M.aux_sym_3970.linearMapDef_2 (M.aux_sym_9223.func (l.1 b)))) =
      Matrix.of fun i j => (Option.elim j v fun _ => v * u) *
        (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
          M'.aux_sym_9223.form (l.2 i) (j.elim (φ.push ω) fun b => M'.aux_sym_3970.linearMapDef_2 (M'.aux_sym_9223.func (l.1 b)))) i j := by
    ext i (_ | b)
    · simp [hc.2]
    · simp [hdiff]
  rw [aux_sym_2944, RingHom.map_det, hM, det_mul_row, Fintype.prod_option]
  simp only [Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin, aux_sym_2944]
  ring

end aux_sym_5167.aux_sym_6953.AuxNs6656
