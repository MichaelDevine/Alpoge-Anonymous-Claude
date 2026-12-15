import Proofs.MatrixLinear.LTPrime224
import Proofs.MatrixLinear.MMatrixLinearNs100

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.M
open Matrix PureShimura.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {ϖ m v : ι → ℤ}

theorem core_arithmetic_eq_lem_4434 (h : ComplexAnalyticNs2 Aᵀ v) (i : ι) : ComplexAnalyticNs2 Aᵀ (v - Pi.single i ((A *ᵥ v) i)) := by
  obtain ⟨j, m, o, rfl⟩ := h
  exact ⟨j, _, o.s m i, by rw [sub_sub, vecMul_transpose, mulVec_sub, mulVec_single_one]; rfl⟩
theorem core_arithmetic_eq_lem_22156 (v w : ι → ℤ) (i : ι) : v ⬝ᵥ (w - Pi.single i (w i) ᵥ* A) = (v - Pi.single i ((A *ᵥ v) i)) ⬝ᵥ w := by
  rw [dotProduct_sub, sub_dotProduct, dotProduct_comm v (_ ᵥ* A), ← dotProduct_mulVec, single_dotProduct, single_dotProduct,
    mul_comm]
theorem abs_le_lem_2446 (h : IsAbsLePred64 Aᵀ ϖ) (o : AbsVariant A ϖ m) : IsAbsLePred64 Aᵀ (ϖ - m ᵥ* A) := by
  induction o with
  | z => rwa [zero_vecMul, sub_zero]
  | s m i _ ih => exact fun v k => by rw [add_vecMul, ← sub_sub, core_arithmetic_eq_lem_22156]; exact ih _ (core_arithmetic_eq_lem_4434 k i)
theorem norm_abs_eq_zero_lem_6 (h : IsAbsLePred64 Aᵀ ϖ) (o : AbsVariant A ϖ m) (i : ι) : |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have := abs_le_lem_2446 h o _ ⟨i, 0, .z, rfl⟩
  rwa [sub_zero, single_dotProduct, one_mul] at this
theorem ncard_le_lem_68 (d : A.det ≠ 0) (h : IsAbsLePred64 Aᵀ ϖ) : ∃ s : Finset (ι → ℤ), (∀ m, m ∈ s ↔ AbsVariant A ϖ m) ∧
    (∀ m ∈ s, ∀ i, m + Pi.single i ((ϖ - m ᵥ* A) i) ∈ s) ∧ ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have f : {m | AbsVariant A ϖ m}.Finite := ((Set.finite_Icc (-1 : ι → ℤ) 1).preimage (f := fun m => ϖ - m ᵥ* A) fun a _ b _ e =>
    sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).subset fun m o =>
      ⟨fun i => (abs_le.1 (norm_abs_eq_zero_lem_6 h o i)).1, fun i => (abs_le.1 (norm_abs_eq_zero_lem_6 h o i)).2⟩
  exact ⟨f.toFinset, fun _ => f.mem_toFinset, fun m o i => f.mem_toFinset.2 (AbsVariant.s m i (f.mem_toFinset.1 o)),
    fun m o => norm_abs_eq_zero_lem_6 h (f.mem_toFinset.1 o)⟩

theorem core_arithmetic_eq_lem_10812 : ArtinGaloisStruct8 := fun 𝔤 _ _ _ _ H r b ϖ h => by
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  have d : b.A.det ≠ 0 := nondegenerate_iff_det_ne_zero.1 b.nondegen
  obtain ⟨s, a, norm_le_lem_972, IsMvpolyPolyCardExistsPred10⟩ := ncard_le_lem_68 d h.2
  obtain ⟨ρ, p, q, -⟩ := MatrixLinearNs100.matrix_eq_zero_of_det_lem (e := b.e) (f := b.f) ⟨fun i j => by rw [(b.sl2 j).lie_e_f, b.lie_h_e], fun i j => by
    rw [(b.sl2 j).lie_e_f, b.lie_h_f], b.lie_e_f_ne⟩ d b.A_diag_eq_two (fun i => (b.sl2 i).e_ne_zero)
    (matrix_linear_eq_lem_4156 b.A_diag_eq_two (matrix_linear_lt_lem_410 b).1 norm_le_lem_972 IsMvpolyPolyCardExistsPred10) matrix_sum_mem_lem_4 fun x => ⟨x, b.span_ef.ge trivial, by rw [sub_self]; exact zero_mem _⟩
  exact ⟨s, ρ, a, p, fun i => ⟨(q i).1, by rw [(q i).1, (q i).2]⟩⟩
end PureShimura.LT.M
