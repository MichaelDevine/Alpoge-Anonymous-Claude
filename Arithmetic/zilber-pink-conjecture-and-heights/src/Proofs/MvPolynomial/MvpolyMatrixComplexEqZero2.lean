import Proofs.Matrix.MatrixLinearMapAlgHom3
import Proofs.MvPolynomial.MvpolyMatrixComplexEq14
import Proofs.MvPolynomial.MvpolyMatrixComplexEq7
import Proofs.Matrix.MatrixSubmoduleSubmonoid
import Proofs.MvPolynomial.MvpolyMatrixComplex68
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_6091
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14)
open MvPolynomial (eval)
open aux_sym_2832.aux_sym_7288.aux_sym_7279 (aux_decl_967 aux_sym_1455 auxDef_9806)
variable {g r : ℕ}

def up (lam : ℝ) (T : aux_sym_3628 (g + r)) : aux_sym_3628 (g + r) := T + aux_sym_161 g (((lam : ℂ) * I) • (1 : aux_sym_3628 r))
@[simp] theorem aux_eq_zero_lem_1348 (S : aux_sym_3628 r) (i : Fin g) (b : Fin (g + r)) : aux_sym_161 g S (Fin.castAdd r i) b = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [aux_sym_161]
@[simp] theorem aux_eq_zero_lem_1522 (S : aux_sym_3628 r) (i : Fin g) (b : Fin (g + r)) : aux_sym_161 g S b (Fin.castAdd r i) = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [aux_sym_161]
@[simp] theorem aux_eq_lem_8895 (S : aux_sym_3628 r) (i j : Fin r) : aux_sym_161 g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [aux_sym_161]
theorem eq_of_matrix_lem_803 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h1 : ∀ i b, A (Fin.castAdd r i) b = B (Fin.castAdd r i) b) (h2 : ∀ i b, A b (Fin.castAdd r i) = B b (Fin.castAdd r i))
    (h3 : ∀ i j, A (Fin.natAdd g i) (Fin.natAdd g j) = B (Fin.natAdd g i) (Fin.natAdd g j)) : A = B := by
  ext a b
  refine Fin.addCases (fun i => h1 i b) (fun i => ?_) a
  exact Fin.addCases (fun j => h2 j _) (fun j => h3 i j) b
theorem aux_eq_lem_2818 (S S' : aux_sym_3628 r) : aux_sym_161 g S + aux_sym_161 g S' = aux_sym_161 g (S + S') := eq_of_matrix_lem_803 (by simp) (by simp) (by simp)
theorem aux_eq_zero_lem_2018 : aux_sym_161 g (0 : aux_sym_3628 r) = 0 := eq_of_matrix_lem_803 (by simp) (by simp) (by simp)
theorem aux_lem_21105 {S : aux_sym_3628 r} (h : S.IsSymm) : (aux_sym_161 g S).IsSymm :=
  eq_of_matrix_lem_803 (by simp) (by simp) fun i j => by simp [h.apply]
theorem of_complex_lem_378 (c : ℂ) : (c • (1 : aux_sym_3628 r)).IsSymm := isSymm_one.smul c
theorem aux_eq_lem_3622 (T : aux_sym_3628 (g + r)) (S : aux_sym_3628 r) : aux_sym_358 (T + aux_sym_161 g S) = aux_sym_358 T := by ext i j; simp [aux_sym_358]
theorem aux_mem_lem_1515 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) : T + aux_sym_161 g S ∈ aux_sym_10858 g r :=
  ⟨h.1.add (aux_lem_21105 hS), by have := aux_eq_lem_3622 T S; unfold aux_sym_358 at this; rw [this]; exact h.2⟩
theorem aux_mem_lem_2541 {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {τ : aux_sym_3628 G} (h : τ ∈ aux_sym_5808 G) :
    τ.submatrix ι ι ∈ aux_sym_5808 G' := ⟨h.1.submatrix ι, h.2.submatrix hι⟩
theorem aux_mem_lem_1075 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_5808 (g + r)) : T ∈ aux_sym_10858 g r :=
  ⟨h.1, aux_mem_lem_2541 (Fin.castAdd_injective _ _) h⟩
theorem aux_mem_lem_1639 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) (lam : ℝ) : up lam T ∈ aux_sym_10858 g r := aux_mem_lem_1515 h (of_complex_lem_378 _)
theorem aux_eq_lem_180 (lam : ℝ) (T : aux_sym_3628 (g + r)) : up lam T + aux_sym_161 g (-((lam : ℂ) * I) • (1 : aux_sym_3628 r)) = T := by
  rw [up, add_assoc, aux_eq_lem_2818, neg_smul, add_neg_cancel, aux_eq_zero_lem_2018, add_zero]

theorem aux_eq_lem_2325 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_47 γ.1 T ∈ aux_sym_10858 g r ∧ aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 (aux_sym_8626 γ.1) (aux_sym_358 T) ∧
      ∀ S : aux_sym_3628 r, S.IsSymm → aux_sym_47 γ.1 (T + aux_sym_161 g S) = aux_sym_47 γ.1 T + aux_sym_161 g S := by
  obtain ⟨γ₀, h0, b, c, hc, e⟩ := (((aux_sym_1112 g r).1 ℚ).1 _).1 ((aux_sym_1112 g r).2.2.1 γ hγ).1
  have e0 : aux_sym_345 (aux_sym_8626 γ.1) = γ₀ := (congrArg aux_sym_8626 e).trans (((aux_sym_1112 g r).1 ℚ).2.2 γ₀ h0 b c).1
  obtain ⟨t1, t2, -, aux_sym_8421⟩ := (aux_sym_9946 g r).1 T hT
  have h_step_23458 : complexDef_601 γ₀ (aux_sym_358 T) ∈ aux_sym_5808 g := (((aux_sym_1247 g).2.2.2 γ₀ h0).2 _ hT.2).1
  have s0 : (aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ₀ * aux_sym_4028 T))).IsSymm := by
    refine IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul ?_ _)) _
    simp only [IsSymm, aux_sym_6869, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have key : ∀ s : aux_sym_3628 r, s.IsSymm → aux_sym_47 γ.1 (aux_sym_283 (aux_sym_358 T) (aux_sym_4028 T) s) = aux_sym_283 (complexDef_601 γ₀ (aux_sym_358 T)) (toR γ₀ * aux_sym_4028 T + aux_sym_4062 b)
      (s + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ₀ * aux_sym_4028 T))) := fun s hs => by
    rw [(aux_sym_1247 _).1, e]; exact ((aux_sym_9946 g r).2.1 _ hT.2 _ s hs).2.2.2.2 γ₀ h0 b c hc
  have aux_sym_5336 := key _ t2
  rw [t1] at aux_sym_5336
  obtain ⟨u1, aux_sym_8753, aux_sym_10939, u4, -⟩ := (aux_sym_9946 g r).2.1 _ h_step_23458 (toR γ₀ * aux_sym_4028 T + aux_sym_4062 b) _ (t2.add s0)
  rw [← aux_sym_5336] at u1 aux_sym_8753 aux_sym_10939 u4
  refine ⟨u1, by rw [aux_sym_8753, (aux_sym_1247 g).1, e0], fun S hS => ?_⟩
  rw [aux_sym_8421, key _ (t2.add hS), ((aux_sym_9946 g r).1 _ u1).2.2.2, aux_sym_8753, aux_sym_10939, u4, add_right_comm]

theorem aux_eq_lem_14255 (aux_sym_1112 : auxDef_12460) {Γ : Type} [Group Γ] (ρ : Γ →* aux_sym_5458 (g + r)) (h : ∀ γ, AuxNs3229 (ρ γ)) :
    ∃ π : Γ →* aux_sym_5458 g, ∀ γ, (π γ).1 = aux_sym_8626 (ρ γ).1 := by
  choose π b c h1 h2 using fun γ => ((aux_sym_1112 g r).2.2.1 _ (h γ)).2
  have tm : ∀ {G : ℕ} (A B : AuxNs196 G ℤ), aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have sp : ∀ δ : aux_sym_5458 g, aux_sym_345 δ.1 ∈ symplecticGroup (Fin g) ℚ := fun δ => SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_), h1⟩
  have e1 : aux_sym_345 (ρ (γ * δ)).1 = aux_sym_345 (ρ γ).1 * aux_sym_345 (ρ δ).1 := by rw [map_mul]; exact tm _ _
  rw [h2, h2, h2, (((aux_sym_1112 g r).1 ℚ).2.2 _ (sp _) _ _).2.1] at e1
  have e2 := congrArg aux_sym_8626 e1
  rw [(((aux_sym_1112 g r).1 ℚ).2.2 _ (sp _) _ _).1, (((aux_sym_1112 g r).1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1, ← tm] at e2
  exact e2

theorem aux_sym_2245 (aux_sym_9946 : auxDef_13014) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (lam : ℝ) :
    up lam T ∈ aux_sym_5808 (g + r) ↔ ((aux_sym_9323 T).map im + lam • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨-, t2, -, aux_sym_8421⟩ := (aux_sym_9946 g r).1 T hT
  rw [((aux_sym_9946 g r).1 _ (aux_mem_lem_1639 hT lam)).2.2.1, up, aux_sym_8421, ((aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 _ _ (t2.add (of_complex_lem_378 _))).2.2.2.1]
  congr! 1
  ext i j
  by_cases e : i = j <;> simp [e]

theorem aux_le_lem_8356 (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {B : ℝ} (hB : aux_sym_5701 B (aux_sym_822 τ)) (x : Fin g → ℝ) (a : Fin g) :
    x a ^ 2 ≤ B * (x ⬝ᵥ τ.map im *ᵥ x) := by
  have := (aux_le_lem_7512 l1 τ h B hB (Sum.elim (τ.map re *ᵥ x) x) (.inr a)).2
  rwa [aux_lem_2437 τ h.1, sub_self, zero_dotProduct, zero_add] at this
theorem aux_eq_lem_1835 (T : aux_sym_3628 (g + r)) (x : Fin g → ℝ) :
    Fin.append x (0 : Fin r → ℝ) ⬝ᵥ T.map im *ᵥ Fin.append x 0 = x ⬝ᵥ (aux_sym_358 T).map im *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, aux_sym_358]
theorem sum_lem_160 (lam : ℝ) (T : aux_sym_3628 (g + r)) (x : Fin (g + r) → ℝ) : x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x =
    x ⬝ᵥ (up lam T).map im *ᵥ x + ∑ j, x (Fin.natAdd g j) ^ 2 := by
  have : (up (lam + 1) T).map im = (up lam T).map im + diagonal (Fin.append (0 : Fin g → ℝ) fun _ => 1) := by
    refine eq_of_matrix_lem_803 (fun i b => by simp [up, diagonal_apply]) (fun i b => ?_) fun i j => ?_
    · by_cases e : b = Fin.castAdd r i <;> simp [up, diagonal_apply, e]
    · by_cases e : i = j <;> simp [up, diagonal_apply, e, add_assoc]
  rw [this, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, sq]
def auxDef_2162 (lam : ℝ) (T : aux_sym_3628 (g + r)) : Prop := ∀ x : Fin (g + r) → ℝ, 0 ≤ x ⬝ᵥ (up lam T).map im *ᵥ x
theorem aux_lem_7791 {lam : ℝ} {T : aux_sym_3628 (g + r)} (h : up lam T ∈ aux_sym_5808 (g + r)) : auxDef_2162 lam T := fun x => by
  simpa using h.2.posSemidef.dotProduct_mulVec_nonneg x
theorem aux_lem_8432 (x : Fin (g + r) → ℝ) : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) =
    x - Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
theorem aux_lem_25358 {lam : ℝ} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (h : auxDef_2162 lam T) : up (lam + 1) T ∈ aux_sym_5808 (g + r) := by
  have hs := (aux_mem_lem_1639 hT (lam + 1)).1
  refine ⟨hs, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hs.map im)) fun x hx => ?_⟩
  rw [star_trivial]
  by_cases e : ∀ j, x (Fin.natAdd g j) = 0
  · have e1 : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) = x := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [e]
    rw [← e1, aux_eq_lem_1835, up, aux_eq_lem_3622]
    have := hT.2.2.dotProduct_mulVec_pos (x := fun i => x (Fin.castAdd r i)) fun e2 => hx (by
      funext a
      exact Fin.addCases (fun i => congrFun e2 i) (fun i => e i) a)
    rwa [star_trivial] at this
  · push Not at e
    obtain ⟨j, hj⟩ := e
    rw [sum_lem_160]
    exact add_pos_of_nonneg_of_pos (h x)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩)
theorem aux_lem_27025 (l1 : AuxNs382) {lam B M : ℝ} {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (h : auxDef_2162 lam T) (h0 : 0 ≤ B) (h1 : 0 ≤ M)
    (hB : aux_sym_5701 B (aux_sym_822 (aux_sym_358 T))) (hM : aux_sym_5701 M ((up (lam + 1) T).map im)) :
    aux_sym_5701 (1 + B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M)))) ((up (lam + 1) T).map im)⁻¹ := by
  have hQ := aux_lem_25358 hT h
  refine of_matrix_lem_149 hQ.2 (by positivity) fun x a => ?_
  have q0 := aux_lem_7791 hQ
  have a1 : ∀ j, x (Fin.natAdd g j) ^ 2 ≤ x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x := fun j => by
    rw [sum_lem_160]
    exact le_add_of_nonneg_of_le (h x)
      (Finset.single_le_sum (f := fun j => x (Fin.natAdd g j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have a2 := aux_lem_621 hM (x := Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) fun b =>
    Fin.addCases (fun i => by simpa using q0 x) (fun j => by simpa using a1 j) b
  have a3 := aux_eq_lem_1835 (up (lam + 1) T) fun i => x (Fin.castAdd r i)
  have aux_sym_6438 := q0 (x + Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j))
  have aux_sym_6135 := q0 x
  rw [aux_lem_8432, show aux_sym_358 (up (lam + 1) T) = aux_sym_358 T from aux_eq_lem_3622 _ _] at a3
  rw [Fintype.card_fin] at a2
  generalize (up (lam + 1) T).map im = Q at a1 a2 a3 aux_sym_6438 aux_sym_6135 ⊢
  generalize (Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) = y at a2 a3 aux_sym_6438
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a3 aux_sym_6438
  have aux_sym_1912 : 0 ≤ B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) := by positivity
  refine Fin.addCases (fun i => ?_) (fun j => by linarith [a1 j]) a
  have a7 := aux_le_lem_8356 l1 (show aux_sym_358 T ∈ aux_sym_5808 g from hT.2) hB (fun i => x (Fin.castAdd r i)) i
  have aux_sym_10581 := mul_le_mul_of_nonneg_left (show (fun i => x (Fin.castAdd r i)) ⬝ᵥ (aux_sym_358 T).map im *ᵥ (fun i => x (Fin.castAdd r i))
    ≤ (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) by linarith) h0
  linarith

section
variable {ι : Type} {B : ι → ℝ} (hB : ∀ i, 2 ≤ B i)
theorem aux_sym_5904.of_matrix_lem_32 {m n E : Type} [NormedRing E] {F : ι → Matrix m n E} {K : ι → ℝ} (h : aux_sym_207 B K) (e : ∀ i, aux_sym_5701 (K i) (F i)) :
    aux_sym_5904 B F := fun p q => h.aux_sym_224 fun i => (e i p q).trans (le_abs_self _)
theorem aux_sym_5904.aux_sym_152 {m n : Type} {F : ι → Matrix m n ℂ} (h : aux_sym_5904 B F) : aux_sym_5904 B fun i => (F i).map re := h.map abs_re_le_norm
theorem aux_sym_5904.aux_decl_375 {m n : Type} {F : ι → Matrix m n ℂ} (h : aux_sym_5904 B F) : aux_sym_5904 B fun i => (F i).map im := h.map abs_im_le_norm
theorem aux_sym_5904.aux_sym_267 {m n : Type} {F : ι → Matrix m n ℝ} (h : aux_sym_5904 B F) : aux_sym_5904 B fun i => aux_sym_267 (F i) := h.map fun x => (norm_real x).le
include hB
theorem aux_sym_207.aux_decl_6 : aux_sym_207 B B := aux_sym_207.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i))).le
theorem aux_sym_5904.aux_sym_822 {τ : ι → aux_sym_3628 g} (h : aux_sym_5904 B τ) (h' : aux_sym_5904 B fun i => ((τ i).map Complex.im)⁻¹) : aux_sym_5904 B fun i => aux_sym_822 (τ i) :=
  aux_sym_5904.aux_sym_97 (h.aux_sym_152.mul hB h') (h.aux_decl_375.add hB ((h.aux_sym_152.mul hB h').mul hB h.aux_sym_152)).aux_sym_191 h' (h'.mul hB h.aux_sym_152).aux_sym_191
theorem aux_sym_5904.aux_sym_3150 {c : ι → ℂ} (h : aux_sym_207 B c) : aux_sym_5904 B fun i => aux_sym_161 g (c i • (1 : aux_sym_3628 r)) :=
  (aux_sym_5904.aux_sym_97 (aux_sym_5904.const hB 0) (aux_sym_5904.const hB 0) (aux_sym_5904.const hB 0) fun p q => h.mul (aux_sym_207.const hB ((1 : aux_sym_3628 r) p q))).sub' _ _
theorem aux_sym_5904.aux_sym_4985 {τ : ι → aux_sym_3628 g} (h : ∀ i, τ i ∈ aux_sym_5808 g ∧ aux_sym_5701 (B i) (aux_sym_9078.aux_sym_822 (τ i))) : aux_sym_5904 B τ :=
  aux_sym_5904.of_matrix_lem_32 ((aux_sym_207.const hB ((g : ℝ) + 1)).mul ((aux_sym_207.aux_decl_6 hB).pow hB 2)) fun i =>
    aux_lem_30708 _ (h i).1 _ (one_le_two.trans (hB i)) (h i).2
end

theorem aux_sym_4440 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) : auxDef_9806 := by
  intro g r
  let ι := {x : ℝ × complexDef_360 (g + r) × ℝ // x.2.1 ∈ aux_sym_7103 (g + r) ∧ 2 ≤ x.2.2 ∧ |x.1| ≤ x.2.2 ∧ aux_sym_5701 x.2.2 (aux_sym_10930 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → aux_sym_3628 (g + r) := fun i => aux_decl_967 i.1.1 i.1.2.1
  have p1 : aux_sym_5904 B T := (aux_sym_5904.aux_sym_4985 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (aux_sym_5904.aux_sym_3150 hB (aux_sym_207.self fun i => by simpa using i.2.2.2.1))
  have p2 : aux_sym_5904 B fun i => aux_sym_358 (T i) := p1.sub' _ _
  have aux_sym_838 : aux_sym_5904 B fun i => ((aux_sym_358 (T i)).map im)⁻¹ := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i => by
    rw [show aux_sym_358 (T i) = aux_sym_358 (sym i.1.2.1) from aux_eq_lem_3622 _ _]
    refine of_matrix_lem_149 (aux_mem_lem_1075 i.2.1).2.2 (zero_le_two.trans (hB i)) fun x a => ?_
    have := aux_le_lem_8356 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [aux_eq_lem_1835, Fin.append_left] at this
  have aux_sym_2364 : aux_sym_5904 B fun i => aux_sym_5578 (T i) := p1.sub' _ _
  have aux_sym_7726 : aux_sym_5904 B fun i => aux_sym_4028 (T i) := by
    rintro (p | p) q
    exacts [(aux_sym_2364.aux_sym_152.aux_sym_60 hB (p2.aux_sym_152.mul hB (aux_sym_838.mul hB aux_sym_2364.aux_decl_375))) p q, (aux_sym_838.mul hB aux_sym_2364.aux_decl_375).aux_sym_191 p q]
  have aux_sym_8279 : aux_sym_5904 B fun i => aux_sym_267 (aux_sym_4028 (T i)).toRows₂ := aux_sym_5904.aux_sym_267 fun p q => aux_sym_7726 (.inr p) q
  have aux_sym_9678 : aux_sym_5904 B fun i => aux_sym_9323 (T i) := (p1.sub' _ _).add hB (((aux_sym_8279.aux_sym_79.mul hB aux_sym_2364).add hB (aux_sym_2364.aux_sym_79.mul hB aux_sym_8279)).smul hB _)
  obtain ⟨c, hc⟩ := (aux_sym_5904.aux_sym_97 (aux_sym_5904.aux_sym_97 p1 (aux_sym_5904.const hB 0) (aux_sym_5904.const hB 0) aux_sym_9678) (aux_sym_5904.const hB 0) (aux_sym_5904.const hB 0)
    (aux_sym_5904.aux_sym_3327 (p2.aux_sym_822 hB aux_sym_838).aux_sym_267 aux_sym_7726.aux_sym_267)).aux_sym_2926 hB
  refine ⟨c, fun lam w hw => ⟨aux_mem_lem_1515 (aux_mem_lem_1075 hw) (of_complex_lem_378 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [aux_decl_967, aux_decl_967, aux_eq_lem_10794 aux_sym_4350 γ w hw, (aux_eq_lem_2325 aux_sym_1247 aux_sym_1112 aux_sym_9946 hγ (aux_mem_lem_1075 hw)).2.2 _ (of_complex_lem_378 _)]
  · have := hc ⟨(lam, w, B), hw, h1, h2, h3⟩
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem aux_eq_lem_7026 {R : Type} [Field R] (c : R) (a : AuxNs196 g R) (v : aux_sym_2832.aux_sym_8656 g r R) (S : AuxNs4330 r R) :
    (∀ p q, aux_sym_241 c a v S (aux_sym_7858 g r (.inl p)) (aux_sym_7858 g r (.inl q)) = a p q) ∧
    (∀ p q, aux_sym_241 c a v S (aux_sym_7858 g r (.inl p)) (aux_sym_7858 g r (.inr (.inr q))) = v p q) ∧
    ∀ p q, aux_sym_241 c a v S (aux_sym_7858 g r (.inr (.inl p))) (aux_sym_7858 g r (.inr (.inr q))) = S p q := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> simp [aux_sym_241, aux_sym_7739]

theorem aux_sym_7969 (l1 : AuxNs382) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ aux_sym_10858 g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    auxDef_2162 lam T → aux_sym_5701 B (aux_sym_8744 T) → aux_sym_5701 (B ^ c) (aux_sym_822 (up (lam + 1) T)) := by
  let ι := {x : ℝ × aux_sym_3628 (g + r) × ℝ // x.2.1 ∈ aux_sym_10858 g r ∧ 2 ≤ x.2.2 ∧ |x.1 + 1| ≤ x.2.2 ∧ auxDef_2162 x.1 x.2.1 ∧ aux_sym_5701 x.2.2 (aux_sym_8744 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → aux_sym_3628 (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, aux_sym_5701 (B i) (aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 (T i)))) (I • aux_sym_267 (aux_sym_4028 (T i)) - aux_sym_267 (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i)))
      ((2 * I) • aux_sym_9323 (T i) - (2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_6869 (aux_sym_4028 (T i)) (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i))))) := fun i =>
    (aux_sym_3185 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have aux_sym_8407 : ∀ i, aux_sym_5701 (B i) (aux_sym_822 (aux_sym_358 (T i))) := fun i p q => by
    have := hg i (aux_sym_7858 g r (.inl p)) (aux_sym_7858 g r (.inl q))
    rw [(aux_eq_lem_7026 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : aux_sym_5904 B fun i => aux_sym_822 (aux_sym_358 (T i)) := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) aux_sym_8407
  have p2 : aux_sym_5904 B fun i => aux_sym_358 (T i) := aux_sym_5904.aux_sym_4985 hB fun i => ⟨i.2.1.2, aux_sym_8407 i⟩
  have aux_sym_838 : aux_sym_5904 B fun i => aux_sym_4028 (T i) := aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (aux_sym_7858 g r (.inl p)) (aux_sym_7858 g r (.inr (.inr q))))
    rw [(aux_eq_lem_7026 _ _ _ _).2.1] at this
    simpa [aux_sym_267] using this
  have aux_sym_2364 : aux_sym_5904 B fun i => (2 * I) • aux_sym_9323 (T i) - (2 : ℂ)⁻¹ • aux_sym_267 (aux_sym_6869 (aux_sym_4028 (T i)) (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i))) :=
    aux_sym_5904.of_matrix_lem_32 (aux_sym_207.aux_decl_6 hB) fun i p q => by
      have := hg i (aux_sym_7858 g r (.inr (.inl p))) (aux_sym_7858 g r (.inr (.inr q)))
      rwa [(aux_eq_lem_7026 _ _ _ _).2.2] at this
  have aux_sym_7726 := p1.mul hB aux_sym_838
  have aux_sym_8279 : aux_sym_5904 B fun i => aux_sym_6869 (aux_sym_4028 (T i)) (aux_sym_822 (aux_sym_358 (T i)) * aux_sym_4028 (T i)) :=
    ((aux_sym_7726.aux_sym_79.mul hB (aux_sym_5904.const hB _)).mul hB aux_sym_838).aux_sym_60 hB ((aux_sym_838.aux_sym_79.mul hB (aux_sym_5904.const hB _)).mul hB aux_sym_7726)
  have aux_sym_9678 : aux_sym_5904 B fun i => aux_sym_9323 (T i) := ((aux_sym_2364.add hB (aux_sym_8279.aux_sym_267.smul hB (2 : ℂ)⁻¹)).smul hB (2 * I)⁻¹).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have aux_sym_9482 : aux_sym_5904 B fun i => aux_sym_9036 (aux_sym_358 (T i)) * aux_sym_267 (aux_sym_4028 (T i)) := (aux_sym_5904.aux_sym_3327 (aux_sym_5904.const hB 1) p2.aux_sym_191).mul hB aux_sym_838.aux_sym_267
  have h_step_15049 : aux_sym_5904 B fun i => aux_sym_267 (aux_sym_4028 (T i)).toRows₂ := aux_sym_5904.aux_sym_267 fun p q => aux_sym_838 (.inr p) q
  have aux_sym_1323 : aux_sym_5904 B fun i => aux_sym_283 (aux_sym_358 (T i)) (aux_sym_4028 (T i)) (aux_sym_9323 (T i)) :=
    (aux_sym_5904.aux_sym_97 p2 aux_sym_9482 aux_sym_9482.aux_sym_79 (aux_sym_9678.aux_sym_60 hB (((h_step_15049.aux_sym_79.mul hB aux_sym_9482).add hB (aux_sym_9482.aux_sym_79.mul hB h_step_15049)).smul hB _))).sub' _ _
  have aux_sym_1492 : aux_sym_5904 B fun i => up (i.1.1 + 1) (T i) := (aux_sym_1323.congr fun i => ((aux_sym_9946 g r).1 _ i.2.1).1.symm).add hB
    (aux_sym_5904.aux_sym_3150 hB (aux_sym_207.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  obtain ⟨c, hc⟩ := aux_sym_1492.aux_decl_375.aux_sym_2926 hB
  have aux_sym_4257 : aux_sym_5904 B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := aux_sym_5904.of_matrix_lem_32
    ((aux_sym_207.const hB 1).add hB ((aux_sym_207.aux_decl_6 hB).mul ((aux_sym_207.const hB 2).add hB ((aux_sym_207.const hB 2).mul ((aux_sym_207.const hB _).mul
      ((aux_sym_207.const hB _).mul ((aux_sym_207.aux_decl_6 hB).pow hB c))))))) fun i =>
    aux_lem_27025 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i)) (pow_nonneg (zero_le_two.trans (hB i)) c) (aux_sym_8407 i) (hc i)
  obtain ⟨c', hc'⟩ := (aux_sym_1492.aux_sym_822 hB aux_sym_4257).aux_sym_2926 hB
  exact ⟨c', fun T h1 lam B h2 h3 h4 h5 => hc' ⟨(lam, T, B), h1, h2, h3, h4, h5⟩⟩

end aux_sym_2832.aux_sym_7288
