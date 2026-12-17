import Proofs.Matrix.MatrixDetSubmoduleDefs2
import Proofs.Polynomial.PolyMatrixTraceEq
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {K : Type} [Field K] [CharZero K] {m n k : Type} [Fintype n]
def aux_sym_3102 (A : Matrix m n K) : Matrix n k K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => A * Y, Matrix.mul_add A⟩, fun c Y => Matrix.mul_smul A c Y⟩
def aux_sym_6506 (B : Matrix n k K) : Matrix m n K →ₗ[K] Matrix m k K :=
  ⟨⟨fun Y => Y * B, fun X Y => Matrix.add_mul X Y B⟩, fun c Y => Matrix.smul_mul c Y B⟩
theorem mem_of_matrix_submodule_lem_12 {U : Submodule ℚ (Matrix m n ℚ)} {V : Submodule ℚ (Matrix n k ℚ)} {W : Submodule ℚ (Matrix m k ℚ)}
    (h : ∀ A ∈ U, ∀ b ∈ V, A * b ∈ W) : ∀ Y ∈ aux_sym_9204 K U, ∀ z ∈ aux_sym_9204 K V, Y * z ∈ aux_sym_9204 K W := fun Y hY z hz =>
  mem_of_matrix_submodule_lem_21 (aux_sym_6506 z) _ (fun A hA => mem_of_matrix_submodule_lem_21 (aux_sym_3102 (aux_sym_3549 K A)) _ (fun b hb => by
    have := aux_sym_8489 (K := K) (h A hA b hb)
    rwa [aux_sym_9370] at this) z hz) Y hY
theorem trace_eq_of_matrix_lem_5 (A : Matrix n n ℚ) : (aux_sym_3549 K A).trace = (A.trace : ℚ) := by simp [trace]
omit [Fintype n] in
theorem submodule_mem_of_matrix_linear_map_lem {W : Type} [AddCommGroup W] [Module K W] {s : Set (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ s, f (aux_sym_3549 K A) ∈ V) : ∀ A ∈ Submodule.span ℚ s, f (aux_sym_3549 K A) ∈ V := fun A hA => by
  induction hA using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [matrix_eq_zero_lem_22, map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [eq_of_matrix_lem_646, map_add]; exact add_mem a b
  | smul c x _ a => rw [eq_of_matrix_lem_400, map_smul]; exact V.smul_mem _ a
theorem eq_zero_of_matrix_trace_lem [Fintype k] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {x : Matrix n k ℝ} (h : (xᵀ * Q * x).trace = 0) : x = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same x).trace_eq_zero_iff.1 h
  ext i j
  by_contra h0
  have p := hQ.dotProduct_mulVec_pos (x := fun i => x i j) fun e => h0 (congrFun e i)
  rw [Matrix.mul_assoc] at this
  exact p.ne' (congrFun (congrFun this j) j)
end
theorem aux_mem_lem_37 {U V W : Lie g} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ aux_sym_4713 U, ∀ Z ∈ aux_sym_4713 V, Y * Z - Z * Y ∈ aux_sym_4713 W :=
  mem_of_matrix_submodule_lem_16 (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
section
variable (l1 : AuxNs382) {τ : aux_sym_3628 g} {κ : Type} [Fintype κ]
include l1
theorem aux_sym_115 (hτ : τ ∈ aux_sym_5808 g) {W : Submodule ℚ (Matrix (aux_sym_6975 g) κ ℚ)} (hW : ∀ w ∈ W, aux_sym_822 τ * aux_sym_3549 ℝ w ∈ aux_sym_9204 ℝ W) {x}
    (hx : x ∈ W) (h : ∀ w ∈ W, (xᵀ * J (Fin g) ℚ * w).trace = 0) : x = 0 := by
  have : ((aux_sym_3549 ℝ x)ᵀ * J (Fin g) ℝ * (aux_sym_822 τ * aux_sym_3549 ℝ x)).trace = 0 :=
    mem_of_matrix_submodule_lem_21 (traceLinearMap κ ℝ ℝ ∘ₗ aux_sym_3102 ((aux_sym_3549 ℝ x)ᵀ * J (Fin g) ℝ)) ⊥ (fun w hw => by
      have := trace_eq_of_matrix_lem_5 (K := ℝ) (xᵀ * J (Fin g) ℚ * w)
      rw [h w hw, aux_sym_9370, aux_sym_9370, aux_eq_lem_13394, Rat.cast_zero] at this
      exact this) _ (hW x hx)
  refine aux_lem_11776 (K := ℝ) ((eq_zero_of_matrix_trace_lem ((l1 g).1 τ hτ).2.2.1 ?_).trans matrix_eq_zero_lem_22.symm)
  rw [aux_sym_9137, Matrix.mul_neg, Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
theorem aux_decl_456 {𝒰 : Lie g} (hn : aux_sym_9078.aux_sym_5787 𝒰 τ) {B : Submodule ℚ (Matrix (aux_sym_6975 g) κ ℚ)} (h1 : ∀ x ∈ 𝒰, ∀ b ∈ B, x * b ∈ B)
    (h2 : ∀ w ∈ B, aux_sym_822 τ * aux_sym_3549 ℝ w ∈ aux_sym_9204 ℝ B) : ∀ b ∈ B, ∃ b₁ ∈ Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w},
      ∀ x ∈ 𝒰, x * (b - b₁) = 0 := fun b hb => by
  set W := Submodule.span ℚ {y | ∃ x ∈ 𝒰, ∃ w ∈ B, y = x * w}
  have le : W ≤ B := Submodule.span_le.2 (by rintro _ ⟨x, hx, w, hw, rfl⟩; exact h1 x hx w hw)
  have m := mem_of_matrix_submodule_lem_12 (K := ℝ) (U := 𝒰.toSubmodule) (V := B) (W := W) fun x hx w hw => Submodule.subset_span ⟨x, hx, w, hw, rfl⟩
  have hW : ∀ w ∈ W, aux_sym_822 τ * aux_sym_3549 ℝ w ∈ aux_sym_9204 ℝ W := submodule_mem_of_matrix_linear_map_lem (aux_sym_3102 (aux_sym_822 τ)) _ (by
    rintro _ ⟨x, hx, w, hw, rfl⟩
    have := add_mem (m _ (hn.2.2 x hx) _ (aux_sym_8489 hw)) (m _ (aux_sym_8489 hx) _ (h2 w hw))
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc] at this
    change aux_sym_822 τ * (aux_sym_3549 ℝ x * aux_sym_3549 ℝ w) - aux_sym_3549 ℝ x * (aux_sym_822 τ * aux_sym_3549 ℝ w) + aux_sym_3549 ℝ x * (aux_sym_822 τ * aux_sym_3549 ℝ w) ∈ aux_sym_9204 ℝ W at this
    rw [sub_add_cancel] at this
    rw [aux_sym_9370]; exact this)
  let aux_sym_5171 : LinearMap.BilinForm ℚ (Matrix (aux_sym_6975 g) κ ℚ) := LinearMap.mk₂ ℚ (fun b b' => (bᵀ * J (Fin g) ℚ * b').trace)
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add])
    fun _ _ _ => by simp
  have aux_sym_8801 : aux_sym_5171.IsRefl := fun x y h => by
    change (yᵀ * J (Fin g) ℚ * x).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
      trace_neg, neg_eq_zero, ← Matrix.mul_assoc]
    exact h
  have co := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (W := W) aux_sym_8801).2 (Submodule.disjoint_def.2 fun x hx ho =>
    aux_sym_115 l1 hn.1 hW hx fun w hw => aux_sym_8801 _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 ho w hw))
  obtain ⟨b₁, aux_sym_5336, b₂, aux_sym_5555, rfl⟩ := Submodule.mem_sup.1 (co.sup_eq_top ▸ Submodule.mem_top (x := b))
  refine ⟨b₁, aux_sym_5336, fun x hx => aux_sym_115 l1 hn.1 h2 (h1 x hx _ (sub_mem hb (le aux_sym_5336))) fun w hw => ?_⟩
  have : (b₂ᵀ * J (Fin g) ℚ * (x * w)).trace = 0 :=
    aux_sym_8801 _ _ (LinearMap.BilinForm.mem_orthogonal_iff.1 aux_sym_5555 _ (Submodule.subset_span ⟨x, hx, w, hw, rfl⟩))
  rw [add_sub_cancel_left, transpose_mul, Matrix.mul_assoc b₂ᵀ, eq_neg_of_add_eq_zero_left (hn.2.1 x hx), Matrix.mul_neg,
    Matrix.neg_mul, trace_neg, neg_eq_zero, ← this]
  simp only [Matrix.mul_assoc]
end
structure AuxNs6840 (𝒰 : Lie g) (ε : AuxNs196 g ℚ) : Prop where
  idem : ε * ε = ε
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  unit : ∀ y ∈ aux_sym_4713 𝒰, aux_sym_3549 ℝ ε * y = y
  kill : ∀ (κ : Type) (b : Matrix (aux_sym_6975 g) κ ℝ), (∀ x ∈ 𝒰, aux_sym_3549 ℝ x * b = 0) → aux_sym_3549 ℝ ε * b = 0
  comm : ∀ A : AuxNs196 g ℚ, (∀ y ∈ aux_sym_4713 𝒰, aux_sym_3549 ℝ A * y - y * aux_sym_3549 ℝ A ∈ aux_sym_4713 𝒰) → A * ε = ε * A
theorem aux_decl_401 (l1 : AuxNs382) {τ : aux_sym_3628 g} {𝒰 : Lie g} (hn : aux_sym_9078.aux_sym_5787 𝒰 τ) : ∃ ε, AuxNs6840 𝒰 ε := by
  obtain ⟨ε, e1, e2⟩ := aux_decl_456 l1 hn (κ := aux_sym_6975 g) (B := ⊤) (fun _ _ _ _ => trivial) (fun _ _ => linear_map_iff_of_matrix_submodule_lem.2 fun _ => trivial) 1 trivial
  have h_step_2713 : ∀ (κ : Type) (Y : Matrix κ (aux_sym_6975 g) ℝ), (∀ x ∈ 𝒰, Y * aux_sym_3549 ℝ x = 0) → Y * aux_sym_3549 ℝ ε = 0 := fun κ Y h =>
    submodule_mem_of_matrix_linear_map_lem (aux_sym_3102 Y) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change Y * aux_sym_3549 ℝ (x * w) = 0
      rw [aux_sym_9370, ← Matrix.mul_assoc, h x hx, Matrix.zero_mul]) ε e1
  have aux_sym_5952 := J_squared (Fin g) ℚ
  have a1 : ∀ x ∈ 𝒰, (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * x = 0 := fun x hx => by
    have := congrArg transpose (e2 x hx)
    have s := hn.2.1 x hx
    rw [transpose_mul, transpose_sub, transpose_one, transpose_zero] at this
    unfold aux_sym_2941 at s
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ - (1 - εᵀ) * s
  have a2 : (εᵀ * J (Fin g) ℚ - J (Fin g) ℚ) * ε = 0 := aux_lem_11776 (K := ℝ) (by
    rw [aux_sym_9370, matrix_eq_zero_lem_22]; exact h_step_2713 _ _ fun x hx => by rw [← aux_sym_9370, a1 x hx, matrix_eq_zero_lem_22])
  have adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε := by
    have := congrArg transpose a2
    rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, J_transpose, transpose_zero] at this
    linear_combination (norm := noncomm_ring) a2 + this
  have u1 : ∀ y ∈ aux_sym_4713 𝒰, (1 - aux_sym_3549 ℝ ε) * y = 0 := mem_of_submodule_linear_map_lem_3 (LinearMap.mulLeft ℝ _) ⊥ fun x hx => by
    change _ * aux_sym_3549 ℝ x = 0
    rw [← matrix_eq_lem_314, ← eq_of_matrix_lem_234, ← aux_sym_9370, ← matrix_eq_zero_lem_22]; congr 1
    linear_combination (norm := noncomm_ring) J (Fin g) ℚ * a1 x hx - J (Fin g) ℚ * adj * x + aux_sym_5952 * (1 - ε) * x
  have aux_sym_8753 : ∀ y ∈ aux_sym_4713 𝒰, y * (1 - aux_sym_3549 ℝ ε) = 0 := mem_of_submodule_linear_map_lem_3 (LinearMap.mulRight ℝ _) ⊥ fun x hx => by
    change aux_sym_3549 ℝ x * _ = 0
    rw [← matrix_eq_lem_314, ← eq_of_matrix_lem_234, ← aux_sym_9370, e2 x hx, matrix_eq_zero_lem_22]
  have h_step_24209 : ∀ (κ : Type) (b : Matrix (aux_sym_6975 g) κ ℝ), (∀ x ∈ 𝒰, aux_sym_3549 ℝ x * b = 0) → aux_sym_3549 ℝ ε * b = 0 := fun κ b h => by
    have := h_step_2713 κ (bᵀ * J (Fin g) ℝ) fun x hx => by
      rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (aux_lem_22403 (K := ℝ) (hn.2.1 x hx)), Matrix.mul_neg, ← Matrix.mul_assoc,
        ← transpose_mul, h x hx]; simp
    rw [Matrix.mul_assoc, ← aux_eq_lem_13394, ← aux_sym_9370, ← adj, aux_sym_9370, aux_eq_lem_13394, ← Matrix.mul_assoc] at this
    have k := congrArg (· * J (Fin g) ℝ) this
    simp only [Matrix.mul_assoc, J_squared, Matrix.mul_neg, Matrix.mul_one, Matrix.zero_mul, neg_eq_zero] at k
    rw [← transpose_eq_zero, transpose_mul]; exact k
  refine ⟨ε, ?_, adj, fun y hy => ?_, h_step_24209, fun A h => aux_lem_11776 (K := ℝ) ?_⟩
  · linear_combination (norm := noncomm_ring) J (Fin g) ℚ * adj * ε - J (Fin g) ℚ * a2 + aux_sym_5952 * (ε * ε - ε)
  · linear_combination (norm := noncomm_ring) -u1 y hy
  · have aux_sym_8407 := h_step_2713 _ ((1 - aux_sym_3549 ℝ ε) * aux_sym_3549 ℝ A) fun x hx => by
      have m : aux_sym_3549 ℝ x ∈ aux_sym_4713 𝒰 := aux_sym_7332 hx
      linear_combination (norm := noncomm_ring) u1 _ (h _ m) + u1 _ m * aux_sym_3549 ℝ A
    have aux_sym_6691 := h_step_24209 _ (aux_sym_3549 ℝ A * (1 - aux_sym_3549 ℝ ε)) fun x hx => by
      have m : aux_sym_3549 ℝ x ∈ aux_sym_4713 𝒰 := aux_sym_7332 hx
      linear_combination (norm := noncomm_ring) aux_sym_3549 ℝ A * aux_sym_8753 _ m - aux_sym_8753 _ (h _ m)
    rw [aux_sym_9370, aux_sym_9370]
    linear_combination (norm := noncomm_ring) aux_sym_8407 - aux_sym_6691

theorem trace_eq_zero_lem_6 (l1 : AuxNs382) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {z : AuxNs196 g ℝ} (h : z * aux_sym_822 τ = aux_sym_822 τ * z) :
    (zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace ≤ 0 ∧ ((zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace = 0 → z = 0) := by
  by_cases h0 : z = 0
  · simp [h0]
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := aux_lem_13115 a3 a3.inv (y := zᵀ) (by rwa [Ne, transpose_eq_zero])
  have aux_sym_5952 := J_squared (Fin g) ℝ
  rw [Matrix.inv_eq_right_inv (B := -(aux_sym_822 τ * J (Fin g) ℝ)) (by
    unfold aux_sym_9137; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - aux_sym_5952), transpose_transpose,
    show zᵀ * aux_sym_9137 τ * z * -(aux_sym_822 τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold aux_sym_9137
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * aux_sym_822 τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this
  exact ⟨by linarith, fun e => by linarith⟩
theorem trace_eq_lem_16 (x : AuxNs196 g ℝ) : (J (Fin g) ℝ * x * J (Fin g) ℝ).trace = -x.trace := by
  rw [trace_mul_comm, ← mul_assoc, J_squared]; simp
theorem aux_sym_9828 (l1 : AuxNs382) (aux_sym_10256 : aux_sym_3740) {𝔩 : Lie g} {τ : aux_sym_3628 g} (hn : aux_sym_9078.aux_sym_5787 𝔩 τ) {X : AuxNs196 g ℝ}
    (h : ∀ Y ∈ aux_sym_4713 𝔩, X * Y - Y * X ∈ aux_sym_4713 𝔩) : ∃ z, X - z ∈ aux_sym_4713 𝔩 ∧ (∀ Y ∈ aux_sym_4713 𝔩, z * Y = Y * z ∧ (z * Y).trace = 0) ∧
      (aux_sym_822 τ * X + X * aux_sym_822 τ = 0 → aux_sym_822 τ * z + z * aux_sym_822 τ = 0) := by
  obtain ⟨-, a2, ⟨N, a3⟩, aux_sym_6438, -, aux_sym_1912⟩ := aux_sym_10256 g 𝔩 τ hn
  obtain ⟨v, hp⟩ := (aux_sym_6438 N).1 a3
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_1912 N v hp
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  generalize aux_sym_387 (v.map (Int.cast : ℤ → ℝ)) = e at *
  have m := (aux_sym_4713 𝔩).smul_mem (N : ℝ)⁻¹ (aux_sym_8407 X)
  have aux_sym_1028 := aux_mem_lem_37 (U := 𝔩) fun _ a _ b => aux_sym_10238 a b
  have o : ∀ Y ∈ aux_sym_4713 𝔩, ((X - (N : ℝ)⁻¹ • e X) * Y).trace = 0 := fun Y hY => by
    rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, aux_sym_5404, aux_sym_6691 Y hY, mul_smul_comm, trace_smul, smul_smul,
      inv_mul_cancel₀ hN, one_smul, sub_self]
  refine ⟨X - (N : ℝ)⁻¹ • e X, by rwa [sub_sub_cancel], fun Y hY => ⟨sub_eq_zero.1 (a2 _ ?_ fun Z aux_sym_5944 => ?_), o Y hY⟩,
    fun k => ?_⟩
  · convert sub_mem (h Y hY) (aux_sym_1028 _ m Y hY) using 1
    generalize (N : ℝ)⁻¹ • e X = X'
    noncomm_ring
  · rw [← o _ (aux_sym_1028 Y hY Z aux_sym_5944)]
    generalize X - (N : ℝ)⁻¹ • e X = z
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc, trace_mul_comm Y, mul_assoc]
  · have s := ((l1 g).1 τ hn.1).1
    have e1 : aux_sym_822 τ * ((2⁻¹ : ℝ) • (X * aux_sym_822 τ)) - (2⁻¹ : ℝ) • (X * aux_sym_822 τ) * aux_sym_822 τ = X := by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, show aux_sym_822 τ * (X * aux_sym_822 τ) - X * aux_sym_822 τ * aux_sym_822 τ = X + X by
        linear_combination (norm := noncomm_ring) k * aux_sym_822 τ - 2 * X * s]
      module
    have e2 := aux_sym_9087 ((2⁻¹ : ℝ) • (X * aux_sym_822 τ))
    rw [e1] at e2
    have aux_sym_7858 : aux_sym_822 τ * e X + e X * aux_sym_822 τ = 0 := by
      rw [e2]
      generalize e ((2⁻¹ : ℝ) • (X * aux_sym_822 τ)) = y
      linear_combination (norm := noncomm_ring) s * y - y * s
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_add_sub_comm, ← smul_add, k, aux_sym_7858]; simp
theorem aux_lem_13982 {𝔪 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_9078.aux_sym_7570 𝔪 τ) : aux_sym_9078.aux_sym_5787 𝔪 τ :=
  ⟨h.1, h.2.1, fun _ hA => aux_mem_lem_37 (fun _ a _ b => aux_sym_10238 a b) _ h.2.2 _ (aux_sym_7332 hA)⟩
theorem aux_lem_21033 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) {𝔪 : Lie g} {τ : aux_sym_3628 g} (h : aux_sym_9078.aux_sym_7570 𝔪 τ) {x : AuxNs196 g ℚ} (x1 : aux_sym_2941 x)
    (aux_sym_9368 : x * x = 0) (aux_sym_9616 : x ∈ 𝔪.normalizer) : x ∈ 𝔪 := by
  obtain ⟨z, aux_sym_7014, aux_sym_619, -⟩ := aux_sym_9828 l1 aux_sym_10256 (aux_lem_13982 h) (aux_mem_lem_37 (fun _ a => aux_iff_lem_2036.1 a) (aux_sym_3549 ℝ x) (aux_sym_7332 aux_sym_9616))
  have s := aux_lem_8923 (aux_lem_22403 (K := ℝ) x1) (aux_lem_9645 aux_sym_3490 h.2.1 aux_sym_7014)
  rw [sub_sub_cancel] at s
  have aux_sym_647 : aux_sym_3549 ℝ x * aux_sym_3549 ℝ x = 0 := by rw [← aux_sym_9370, aux_sym_9368, matrix_eq_zero_lem_22]
  obtain ⟨c1, c2⟩ := aux_sym_619 _ aux_sym_7014
  have t : (z * aux_sym_3549 ℝ x).trace = 0 := (isNilpotent_trace_of_isNilpotent ⟨2, by
    linear_combination (norm := noncomm_ring) z * z * aux_sym_647 - z * c1 * aux_sym_3549 ℝ x⟩).eq_zero
  rw [mul_sub, trace_sub, t, zero_sub] at c2
  have := (trace_eq_zero_lem_6 l1 h.1 (aux_sym_619 _ h.2.2).1).2 (by
    rw [eq_neg_of_add_eq_zero_left s, neg_mul, neg_mul, trace_neg, mul_assoc (J (Fin g) ℝ) z z, trace_eq_lem_16, c2, neg_zero])
  rw [this, sub_zero] at aux_sym_7014
  exact mem_of_matrix_submodule_lem_8 (U := 𝔪.toSubmodule) aux_sym_7014
theorem aux_sym_2804 (aux_sym_3490 : aux_sym_1764) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) {A : AuxNs196 g ℚ} (h : aux_sym_3549 ℝ A * aux_sym_822 τ - aux_sym_822 τ * aux_sym_3549 ℝ A ∈ aux_sym_4713 (aux_sym_9078.aux_decl_364 τ)) :
    A ∈ (aux_sym_9078.aux_decl_364 τ).normalizer := aux_iff_lem_2036.2 fun _ hb =>
  (((aux_sym_3490 g).2.2.2.2 τ hτ).2 (aux_sym_212 A (aux_sym_9078.aux_decl_364 τ)) (aux_lem_4229 ((aux_sym_3490 g).2.2.2.2 τ hτ).1.2.2 h) hb).2
theorem aux_mem_lem_1053 {𝔪 : Lie g} {j Y : AuxNs196 g ℝ} (s : j * j = -1) (hj : j ∈ aux_sym_4713 𝔪) (a : j * Y + Y * j = 0)
    (h : Y * j - j * Y ∈ aux_sym_4713 𝔪) : Y ∈ aux_sym_4713 𝔪 := by
  refine ((aux_sym_4713 𝔪).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert aux_mem_lem_37 (fun _ a _ b => aux_sym_10238 a b) _ hj _ h using 1
  linear_combination (norm := noncomm_ring) s * Y + 3 * Y * s - 2 * a * j
theorem aux_lem_13768 {A : AuxNs196 g ℝ} (h : A + A = 0) : A = 0 := by
  rw [← two_smul ℝ] at h; simpa using h
theorem aux_sym_2534 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) {𝒰 : Lie g} {τ : aux_sym_3628 g} (hn : aux_sym_9078.aux_sym_5787 𝒰 τ) {Y x : AuxNs196 g ℝ}
    (a : aux_sym_822 τ * Y + Y * aux_sym_822 τ = 0) (c : ∀ y ∈ aux_sym_4713 𝒰, Y * y = y * Y) (hx : x ∈ aux_sym_4713 𝒰) (aux_sym_9368 : x * x = 0) : x * Y = 0 := by
  obtain ⟨s, -, a3, -⟩ := (l1 g).1 τ hn.1
  have m := (aux_sym_10256 g 𝒰 τ hn).1 x hx
  have c1 := c _ hx
  have c2 := c _ (add_mem hx m)
  have aux_sym_10146 := c _ (aux_mem_lem_1350 hn.2.2 x hx)
  have aux_sym_1211 := aux_lem_9645 aux_sym_3490 hn.2.1 (sub_mem hx m)
  unfold aux_sym_2941 at aux_sym_1211
  have p0 : (x + aux_sym_822 τ * x * aux_sym_822 τ) * Y = 0 := aux_lem_13768 (by
    generalize aux_sym_822 τ = j at *
    linear_combination (norm := noncomm_ring) j * aux_sym_10146 - c2 + s * x * Y - a * (j * x - x * j) + Y * s * x)
  have aux_sym_8598 : (x - aux_sym_822 τ * x * aux_sym_822 τ) * aux_sym_822 τ = aux_sym_822 τ * (x - aux_sym_822 τ * x * aux_sym_822 τ) := by
    linear_combination (norm := noncomm_ring) s * x * aux_sym_822 τ - aux_sym_822 τ * x * s
  have aux_sym_2730 : (x - aux_sym_822 τ * x * aux_sym_822 τ) * (x - aux_sym_822 τ * x * aux_sym_822 τ) * Y = 0 := by
    generalize aux_sym_822 τ * x * aux_sym_822 τ = u at *
    linear_combination (norm := noncomm_ring) 4 * aux_sym_9368 * Y - (x - u) * p0 - 2 * p0 * x + 2 * (x + u) * c1
  have aux_sym_5270 : (x - aux_sym_822 τ * x * aux_sym_822 τ) * Y = 0 := eq_zero_of_matrix_trace_lem a3 (by
    generalize x - aux_sym_822 τ * x * aux_sym_822 τ = k at *
    rw [← trace_zero (aux_sym_6975 g) ℝ, transpose_mul, aux_sym_9137]; congr 1
    linear_combination (norm := noncomm_ring) Yᵀ * J (Fin g) ℝ * aux_sym_8598 * k * Y + Yᵀ * J (Fin g) ℝ * aux_sym_822 τ * aux_sym_2730
      - Yᵀ * aux_sym_1211 * aux_sym_822 τ * k * Y)
  exact aux_lem_13768 (by linear_combination (norm := noncomm_ring) p0 + aux_sym_5270)

end aux_sym_2832.aux_sym_7288.G
