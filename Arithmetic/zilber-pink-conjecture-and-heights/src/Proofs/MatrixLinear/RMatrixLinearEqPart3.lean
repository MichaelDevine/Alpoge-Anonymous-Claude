import Proofs.MatrixLinear.RMatrixLinearNs1586
import Proofs.MatrixLinear.LTMatrixLinearEq
import Proofs.CoreArithmetic.MCoreArithmeticEqPart7
import Proofs.CoreArithmetic.LieCoreArithmeticMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.R
open Matrix PureShimura.Lie LieAlgebra Finset

theorem matrix_linear_eq_lem_8892 : IsSubmoduleExistsPred80 := fun 𝔤 _ _ _ _ H r b 𝔥 red ne ⟨μ, m, m0⟩ matrixLinearDef_184 => by
  obtain ⟨κ, _, B, w, W⟩ := MatrixLinearStruct62 b
  obtain ⟨R, rfl, va⟩ := matrix_linear_eq_of_sum_lem_14 b B W.norm_le_of_matrix_abs_lem_2 W.tor W.inj (fun i => W.ex (matrix_linear_eq_zero_lem_142 i)) (matrix_linear_eq_lem_384 b) fun _ => W.matrix_linear_eq_of_mvpoly_poly_lem_8
  have matrix_linear_le_lem_378 := matrix_linear_eq_lem_4722 b
  have mvpolyPolySumDef_62 := fun x => schemes_curves_iff_lem_194 (x := x) W.IsMvpolyPolyCoeffNeZeroPred fun _ => W.ex
  have matrix_linear_mem_lem_2576 : ∀ x ∈ convexMeasureDef_14 b 𝔥, x ∈ R.T 𝔥 := fun x ⟨_, z, a, p⟩ => show R.complexAnalyticDef_58 x ∈ 𝔥 from Set.mem_of_eq_of_mem (va ⟨z, a.2⟩ x fun i =>
    smul_left_injective ℂ (b.sl2 i).e_ne_zero ((b.baseSupp_apply_smul_e i _).trans
      ((p i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm))) a.1
  have key : ∀ {N}, ArtinGaloisNs1176 b.A N → ∀ i j, b.A i j = -1 → ∃ k, R.ω k ≠ 0 ∧ R.ω k ⬝ᵥ μ = 0 := fun tensorLiouvilleDef_126 i j q => by
    obtain ⟨v, v1, v2⟩ : ∃ v, ComplexAnalyticNs2 b.A v ∧ v ⬝ᵥ μ = 0 := by
      by_contra! c
      have p := m.1 _ (core_arithmetic_eq_lem_682 (matrix_linear_eq_zero_lem_142 i) j)
      have := c _ (core_arithmetic_eq_lem_682 (matrix_linear_eq_zero_lem_142 i) j)
      have := c _ (matrix_linear_eq_zero_lem_142 i); have := c _ (matrix_linear_eq_zero_lem_142 j); have := abs_le_lem_1870 m.1 i; have := abs_le_lem_1870 m.1 j
      simp only [core_arithmetic_eq_lem_22156, single_one_vecMul, row_apply, q, single_dotProduct, abs_le] at *
      omega
    obtain ⟨k, rfl⟩ := W.ex v1
    exact ⟨k, fun z => by simpa [z] using tensorLiouvilleDef_126.core_arithmetic_lt_lem_548 v1, v2⟩
  have core := fun {N} (tensorLiouvilleDef_126 : ArtinGaloisNs1176 b.A N) i j q => ArtinGaloisNs2632.matrix_linear_prop_of_matrix_lem (R := R) red.1 (fun z a c => red.2.1 z a fun y k => by
    rw [← lie_skew, c y k, neg_zero]) (fun I _ s => (IsSimple.eq_bot_or_eq_top (⟨I, fun {x z} a => s x trivial z a⟩ : LieIdeal ℂ 𝔤)).imp
      (congrArg LieSubmodule.toSubmodule) fun z _ _ => z.ge trivial) ne ⟨matrix_linear_mem_lem_2576 μ m, (mvpolyPolySumDef_62 μ).2 m.1, m0⟩ (key tensorLiouvilleDef_126 i j q).choose_spec
  have nm : ∀ {N}, ArtinGaloisNs1176 b.A N → MatrixLinearNs1586 b.A (ComplexAnalyticNs2 b.A) := fun tensorLiouvilleDef_126 => ⟨matrix_linear_le_lem_378.two, tensorLiouvilleDef_126.pos, ⟨tensorLiouvilleDef_126.core_arithmetic_lt_lem_548, tensorLiouvilleDef_126.abs_sum_eq_lem⟩⟩
  have rc : ∀ P : (Fin r → ℤ) → Prop, (∀ i, P (Pi.single i 1)) → (∀ v i, P v → P (v - Pi.single i ((v ᵥ* b.A) i))) →
      ∀ v, ComplexAnalyticNs2 b.A v → P v := fun P a c v => core_arithmetic_eq_lem_19530 a c
  have is : ∀ {n} {M : Matrix (Fin n) (Fin n) ℤ}, Is b.A M → Mᵀ = M → ∃ e : Fin r ≃ Fin n, b.A = M.submatrix e e ∧
      #{k | R.ω k = 0} = n ∧ ∃ N, ArtinGaloisNs1176 b.A N := fun ⟨e, q⟩ s =>
    have q' := (reindex e e).eq_symm_apply.2 q
    ⟨e, q', W.card.trans ((Fintype.card_congr e).trans (Fintype.card_fin _)), core_arithmetic_exists_lem_578 matrix_linear_le_lem_378 (by rw [q']; exact congrArg (submatrix · e e) s)⟩
  obtain q | q | ⟨l, q⟩ := (core_arithmetic_eq_lem_20314 r b.A _ matrix_linear_le_lem_378 (fun _ a => a.1) ⟨μ, m, m0⟩).resolve_left matrixLinearDef_184
  · obtain ⟨e, q, c, N, tensorLiouvilleDef_126⟩ := is q (by decide)
    exact core tensorLiouvilleDef_126 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      matrix_linear_prop_of_matrix_abs_lem_10 matrix_eq_lem_2828.1 e (by rw [← q]; exact nm tensorLiouvilleDef_126) (by rw [← q]; exact rc) W.IsMvpolyPolyCoeffNeZeroPred (fun _ => W.ex) W.inj c
      (.inl ⟨rfl, rfl, by rw [matrix_eq_lem_2828.2]⟩)⟩)
  · obtain ⟨e, q, c, N, tensorLiouvilleDef_126⟩ := is q (by decide)
    exact core tensorLiouvilleDef_126 (e.symm 0) (e.symm 2) (by rw [q, submatrix_apply, e.apply_symm_apply, e.apply_symm_apply]; rfl) (.inl ⟨_, _,
      matrix_linear_prop_of_matrix_abs_lem_10 matrix_eq_lem_606.1 e (by rw [← q]; exact nm tensorLiouvilleDef_126) (by rw [← q]; exact rc) W.IsMvpolyPolyCoeffNeZeroPred (fun _ => W.ex) W.inj c
      (.inr ⟨rfl, rfl, by rw [matrix_eq_lem_606.2]⟩)⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 3 := ⟨r - 4, by omega⟩
  obtain ⟨d, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ := matrix_exists_lem_14 (n + 1)
  generalize CoreArithmeticNs3762 (n + 1) = M₀ at d polynomial_rings_ne_zero_of_matrix_abs_lem
  obtain ⟨e, q, -, N, tensorLiouvilleDef_126⟩ := is q (by rw [d, transpose_mul, transpose_transpose])
  refine core tensorLiouvilleDef_126 (e.symm 0) (e.symm 1) (by simp [q, CartanMatrix.D]) (.inr ?_)
  have q' : b.A = M₀.submatrix e id * (M₀.submatrix e id)ᵀ := by rw [q, d]; rfl
  have abs_ne_zero_lem_124 : ∀ v, (v ∘ e) ᵥ* M₀.submatrix e id = v ᵥ* M₀ := fun v => by
    rw [submatrix_vecMul_equiv, Function.comp_assoc, e.self_comp_symm]; rfl
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, ⟨ϖ, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩, matrix_linear_eq_lem_10522⟩ := artin_galois_lt_lem_314 (M := M₀.submatrix e id) (ρ := ComplexAnalyticNs2 b.A) (O := AbsVariant b.A) (fun P ϖ m o a c => by
    rw [← q'] at c
    induction o with
    | z => exact a
    | s m i _ h => exact c m i h) (by rw [← q']; exact nm tensorLiouvilleDef_126) 0 fun i j => let ⟨⟨v, a⟩, w, c⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem i j
      ⟨⟨_, (abs_ne_zero_lem_124 v).trans a⟩, _, (abs_ne_zero_lem_124 w).trans c⟩
  have submodule_eq_lem_196 : ∀ {ϖ}, ϖ ≠ 0 ∧ abelianHeightsDef_240 (ComplexAnalyticNs2 b.A) ϖ → IsMatrixLinearNeZeroPred30 b.A ϖ := fun a => ⟨a.1, tensorLiouvilleDef_126.sym.symm ▸ a.2⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ : ∃ x ∈ convexMeasureDef_14 b 𝔥, ¬ CoreArithmeticNs6 b.A _ x := by_contra fun c => matrixLinearDef_184 ⟨_, submodule_eq_lem_196 core_arithmetic_ne_zero_lem_70, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  obtain ⟨x', core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ : ∃ x ∈ convexMeasureDef_14 b 𝔥, ¬ CoreArithmeticNs6 b.A _ x := by_contra fun c => matrixLinearDef_184 ⟨_, submodule_eq_lem_196 matrix_linear_le_lem_512, fun x a => by_contra fun n => c ⟨x, a, n⟩⟩
  refine ⟨{x | x ∈ R.T 𝔥 ∧ MatrixLinearNs2886 R.ω x ∧ Even (P 0 ⬝ᵥ x)}, fun _ a => a.1, ⟨x, ⟨matrix_linear_mem_lem_2576 x x1, (mvpolyPolySumDef_62 x).2 x1.1, (matrix_linear_eq_lem_10522 x x1.1).1 core_arithmetic_le_lem_5742⟩,
    fun z => core_arithmetic_le_lem_5742 fun _ _ _ _ => by simp [z]⟩, fun _ a => a.2.1, fun v y ⟨e, f, t⟩ x a c => ⟨sub_mem a.1 (zsmul_mem t.polynomial_rings_exists_lem_14.1 _), c, ?_⟩,
    matrix_linear_le_of_submodule_lem_36 p1 (fun x a => ⟨a.1, (matrix_linear_eq_lem_10522 x ((mvpolyPolySumDef_62 x).1 a.2.1)).2 a.2.2⟩) (matrix_linear_mem_lem_2576 x' core_arithmetic_le_lem_5916) (core_arithmetic_iff_lem_736 x' core_arithmetic_le_lem_5916.1 core_arithmetic_le_lem_306)⟩
  obtain ⟨s, ρ, s1, s2, witt_subspace_eq_lem_2272⟩ := M.core_arithmetic_eq_lem_10812 𝔤 H _ b _ (submodule_eq_lem_196 core_arithmetic_ne_zero_lem_70)
  rw [dotProduct_sub, dotProduct_smul]
  refine a.2.2.sub (Even.mul_left (matrix_linear_prop_of_matrix_sum_lem_8 p1 p2 s2 (h := b.h) (fun v => ?_) (o := Pi.single ⟨0, (s1 0).2 .z⟩ 1) (by simp)
    (fun j => ?_) t.t) _)
  · rw [← q', va _ _ (submodule_sum_ne_zero_lem_2 (b := b) v), AddSubmonoidClass.coe_finset_sum]; rfl
  rw [← (b.sl2 j).lie_e_f, s2, (witt_subspace_eq_lem_2272 j).2, (witt_subspace_eq_lem_2272 j).1]
  refine (congrArg (· *ᵥ _) (M.matrix_eq_lem_2804 matrix_linear_le_lem_378.two (fun m o i => (s1 _).2 (.s m i ((s1 _).1 o)))
    (fun m o => M.norm_abs_eq_zero_lem_6 (submodule_eq_lem_196 core_arithmetic_ne_zero_lem_70).2 ((s1 _).1 o)) j)).trans ?_
  rw [diagonal_mulVec_single, zero_vecMul, sub_zero, ← Pi.single_smul, smul_eq_mul]

end PureShimura.LT.R
