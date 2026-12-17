import Proofs.Matrix.MatrixSubmoduleLinearMap122
import Proofs.Matrix.MatrixDetSubmoduleDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix aux_sym_6671.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {ϖ m v : ι → ℤ}

theorem aux_lem_5745 (h : AuxNs153 Aᵀ v) (i : ι) : AuxNs153 Aᵀ (v - Pi.single i ((A *ᵥ v) i)) := by
  obtain ⟨j, m, o, rfl⟩ := h
  exact ⟨j, _, o.s m i, by rw [sub_sub, vecMul_transpose, mulVec_sub, mulVec_single_one]; rfl⟩
theorem aux_eq_lem_14259 (v w : ι → ℤ) (i : ι) : v ⬝ᵥ (w - Pi.single i (w i) ᵥ* A) = (v - Pi.single i ((A *ᵥ v) i)) ⬝ᵥ w := by
  rw [dotProduct_sub, sub_dotProduct, dotProduct_comm v (_ ᵥ* A), ← dotProduct_mulVec, single_dotProduct, single_dotProduct,
    mul_comm]
theorem aux_lem_33255 (h : auxDef_4564 Aᵀ ϖ) (o : aux_decl_482 A ϖ m) : auxDef_4564 Aᵀ (ϖ - m ᵥ* A) := by
  induction o with
  | z => rwa [zero_vecMul, sub_zero]
  | s m i _ ih => exact fun v k => by rw [add_vecMul, ← sub_sub, aux_eq_lem_14259]; exact ih _ (aux_lem_5745 k i)
theorem aux_sym_10323 (h : auxDef_4564 Aᵀ ϖ) (o : aux_decl_482 A ϖ m) (i : ι) : |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have := aux_lem_33255 h o _ ⟨i, 0, .z, rfl⟩
  rwa [sub_zero, single_dotProduct, one_mul] at this
theorem aux_lem_23118 (d : A.det ≠ 0) (h : auxDef_4564 Aᵀ ϖ) : ∃ s : Finset (ι → ℤ), (∀ m, m ∈ s ↔ aux_decl_482 A ϖ m) ∧
    (∀ m ∈ s, ∀ i, m + Pi.single i ((ϖ - m ᵥ* A) i) ∈ s) ∧ ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have f : {m | aux_decl_482 A ϖ m}.Finite := ((Set.finite_Icc (-1 : ι → ℤ) 1).preimage (f := fun m => ϖ - m ᵥ* A) fun a _ b _ e =>
    sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).subset fun m o =>
      ⟨fun i => (abs_le.1 (aux_sym_10323 h o i)).1, fun i => (abs_le.1 (aux_sym_10323 h o i)).2⟩
  exact ⟨f.toFinset, fun _ => f.mem_toFinset, fun m o i => f.mem_toFinset.2 (aux_decl_482.s m i (f.mem_toFinset.1 o)),
    fun m o => aux_sym_10323 h (f.mem_toFinset.1 o)⟩

theorem aux_lem_14020 : auxDef_229 := fun 𝔤 _ _ _ _ H r b ϖ h => by
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  have d : b.A.det ≠ 0 := nondegenerate_iff_det_ne_zero.1 b.nondegen
  obtain ⟨s, a, aux_sym_8801, aux_sym_2926⟩ := aux_lem_23118 d h.2
  obtain ⟨ρ, p, q, -⟩ := AuxNs297.matrix_linear_map_eq_zero_of_det_lem (e := b.e) (f := b.f) ⟨fun i j => by rw [(b.sl2 j).lie_e_f, b.lie_h_e], fun i j => by
    rw [(b.sl2 j).lie_e_f, b.lie_h_f], b.lie_e_f_ne⟩ d b.A_diag_eq_two (fun i => (b.sl2 i).e_ne_zero)
    (aux_lem_9844 b.A_diag_eq_two (aux_le_lem_9303 b).1 aux_sym_8801 aux_sym_2926) aux_eq_lem_1928 fun x => ⟨x, b.span_ef.ge trivial, by rw [sub_self]; exact zero_mem _⟩
  exact ⟨s, ρ, a, p, fun i => ⟨(q i).1, by rw [(q i).1, (q i).2]⟩⟩
end aux_sym_6671.LT.M
