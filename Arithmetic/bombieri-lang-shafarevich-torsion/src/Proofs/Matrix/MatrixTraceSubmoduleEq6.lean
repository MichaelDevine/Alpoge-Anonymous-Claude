import Proofs.Matrix.MatrixTraceFinrank10
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.Matrix.MatrixTraceSubmoduleEq4
import Proofs.Matrix.MatrixDetTraceNeZero
import Proofs.Matrix.MatrixTraceSubmodule8

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs61
open Matrix
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822)
open aux_sym_3620 (aux_sym_6058)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra


theorem aux_eq_lem_14325 {κ : Type} [DecidableEq κ] : aux_sym_364 ℝ (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_lem_13 {α β : Type} : aux_sym_364 ℝ (0 : Matrix α β ℤ) = 0 := Matrix.map_zero _ Int.cast_zero

theorem eq_of_matrix_lem_853 {α β γ δ : Type} (A : Matrix α γ ℤ) (B : Matrix α δ ℤ) (C : Matrix β γ ℤ)
    (D : Matrix β δ ℤ) : aux_sym_364 ℝ (fromBlocks A B C D) = fromBlocks (aux_sym_364 ℝ A) (aux_sym_364 ℝ B) (aux_sym_364 ℝ C) (aux_sym_364 ℝ D) :=
  fromBlocks_map _ _ _ _ _

theorem eq_of_matrix_lem_876 {ι κ : Type} (A A' : Matrix ι ι ℤ) (B B' : Matrix ι κ ℤ) (C C' : Matrix κ ι ℤ) (D D' : Matrix κ κ ℤ) :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

theorem trace_eq_of_matrix_lem_13 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (C : Matrix κ ι ℤ) (D : Matrix κ κ ℤ) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem subgroup_iff_of_matrix_lem {ι : Type} [Fintype ι] [DecidableEq ι] (L : aux_sym_10109 Unit ι) (x : Matrix ι ι ℤ) :
    x ∈ Hom L L (⊥ : Subgroup Unit) ↔ aux_sym_364 ℝ x * L.j = L.j * aux_sym_364 ℝ x := by
  show (aux_sym_364 ℝ x * L.j = L.j * aux_sym_364 ℝ x ∧ ∀ s ∈ (⊥ : Subgroup Unit), aux_sym_364 aux_sym_6885 x * L.ρ s = L.ρ s * aux_sym_364 aux_sym_6885 x) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, fun s _ => ?_⟩⟩
  rw [Subsingleton.elim s 1, map_one, Matrix.mul_one, Matrix.one_mul]

theorem matrix_trace_iff_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (L : aux_sym_10109 Unit ι) (N : ℕ) : Proj (Hom L L ⊥) N ↔ (0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y,
    aux_sym_364 ℝ y * L.j = L.j * aux_sym_364 ℝ y ∧ ∀ z, aux_sym_364 ℝ z * L.j = L.j * aux_sym_364 ℝ z → ((N • x - y) * z).trace = 0) := by
  simp only [Proj, subgroup_iff_of_matrix_lem]

theorem eq_of_matrix_lem_908 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * -C = -C * A) : A * C = C * A := by
  rwa [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at h

theorem eq_of_matrix_lem_289 {ι : Type} [Fintype ι] {A C : Matrix ι ι ℝ} (h : A * C = C * A) : A * -C = -C * A := by
  rw [Matrix.mul_neg, Matrix.neg_mul, h]

theorem matrix_trace_eq_zero_lem_4 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j : Matrix ι ι ℝ} {M : Matrix κ κ ℝ} (a : Matrix κ ι ℤ) (b : Matrix ι κ ℤ)
    (hba : b * a = 1) (ha : aux_sym_364 ℝ a * j = M * aux_sym_364 ℝ a) (hb : aux_sym_364 ℝ b * M = j * aux_sym_364 ℝ b) {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, aux_sym_364 ℝ y * M = M * aux_sym_364 ℝ y ∧
      ∀ z, aux_sym_364 ℝ z * M = M * aux_sym_364 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix ι ι ℤ, ∃ y, aux_sym_364 ℝ y * j = j * aux_sym_364 ℝ y ∧
      ∀ z, aux_sym_364 ℝ z * j = j * aux_sym_364 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨y, hy, hyz⟩ := h.2 (a * x * b)
  refine ⟨b * y * a, ?_, fun z hz => ?_⟩
  · simp only [aux_sym_1428]
    calc aux_sym_364 ℝ b * aux_sym_364 ℝ y * aux_sym_364 ℝ a * j = aux_sym_364 ℝ b * (aux_sym_364 ℝ y * M) * aux_sym_364 ℝ a := by
          rw [Matrix.mul_assoc _ (aux_sym_364 ℝ a), ha]; simp only [Matrix.mul_assoc]
      _ = aux_sym_364 ℝ b * M * aux_sym_364 ℝ y * aux_sym_364 ℝ a := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = j * (aux_sym_364 ℝ b * aux_sym_364 ℝ y * aux_sym_364 ℝ a) := by rw [hb]; simp only [Matrix.mul_assoc]
  · have hw : aux_sym_364 ℝ (a * z * b) * M = M * aux_sym_364 ℝ (a * z * b) := by
      simp only [aux_sym_1428]
      calc aux_sym_364 ℝ a * aux_sym_364 ℝ z * aux_sym_364 ℝ b * M = aux_sym_364 ℝ a * (aux_sym_364 ℝ z * j) * aux_sym_364 ℝ b := by
            rw [Matrix.mul_assoc _ (aux_sym_364 ℝ b), hb]; simp only [Matrix.mul_assoc]
        _ = aux_sym_364 ℝ a * j * aux_sym_364 ℝ z * aux_sym_364 ℝ b := by rw [hz]; simp only [Matrix.mul_assoc]
        _ = M * (aux_sym_364 ℝ a * aux_sym_364 ℝ z * aux_sym_364 ℝ b) := by rw [ha]; simp only [Matrix.mul_assoc]
    have e1 : (a * x * b * (a * z * b)).trace = (x * z).trace := by
      rw [show a * x * b * (a * z * b) = a * (x * (b * a) * z * b) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, hba, Matrix.mul_one, Matrix.mul_assoc (x * z) b a,
        Matrix.mul_assoc x z (b * a), hba, Matrix.mul_one]
    have e2 : (y * (a * z * b)).trace = (b * y * a * z).trace := by
      rw [show y * (a * z * b) = y * a * z * b by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm,
        show b * (y * a * z) = b * y * a * z by simp only [Matrix.mul_assoc]]
    have key : ((N • (a * x * b) - y) * (a * z * b)).trace = ((N • x - b * y * a) * z).trace := by
      simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, e1, e2]
    rw [← key]; exact hyz _ hw

theorem matrix_trace_eq_zero_lem {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ} {N : ℕ}
    (h : 0 < N ∧ ∀ x : Matrix κ κ ℤ, ∃ y, aux_sym_364 ℝ y * M = M * aux_sym_364 ℝ y ∧
      ∀ z, aux_sym_364 ℝ z * M = M * aux_sym_364 ℝ z → ((N • x - y) * z).trace = 0) :
    0 < N ∧ ∀ x : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ, ∃ y, aux_sym_364 ℝ y * fromBlocks M 0 0 M = fromBlocks M 0 0 M * aux_sym_364 ℝ y ∧
      ∀ z, aux_sym_364 ℝ z * fromBlocks M 0 0 M = fromBlocks M 0 0 M * aux_sym_364 ℝ z → ((N • x - y) * z).trace = 0 := by
  refine ⟨h.1, fun x => ?_⟩
  choose f hf1 hf2 using h.2
  obtain ⟨x1, aux_sym_9368, aux_sym_9616, aux_sym_647, rfl⟩ : ∃ a b c d, x = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks x).symm⟩
  refine ⟨fromBlocks (f x1) (f aux_sym_9368) (f aux_sym_9616) (f aux_sym_647), ?_, fun z hz => ?_⟩
  · simp only [eq_of_matrix_lem_853, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hf1]
  · obtain ⟨aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603, rfl⟩ : ∃ a b c d, z = fromBlocks a b c d :=
      ⟨_, _, _, _, (fromBlocks_toBlocks z).symm⟩
    simp only [eq_of_matrix_lem_853, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromBlocks_inj] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    rw [fromBlocks_smul, eq_of_matrix_lem_876, fromBlocks_multiply, trace_eq_of_matrix_lem_13, Matrix.trace_add, Matrix.trace_add,
      hf2 _ _ h1, hf2 _ _ h2, hf2 _ _ h3, hf2 _ _ h4]
    simp


theorem aux_iff_lem_523 {h : ℕ} (S : Set (AuxNs196 h ℚ)) (x : AuxNs196 h ℚ) :
    x ∈ aux_sym_2859.aux_sym_6519 S ((⊥ : Submodule ℚ (AuxNs196 h ℚ)) : Set (AuxNs196 h ℚ)) ↔ ∀ y ∈ S, x * y = y * x := by
  simp only [aux_sym_2859.aux_sym_6519, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_bot, sub_eq_zero]

def matrixSubmoduleDef_3 {h : ℕ} (S : Set (AuxNs196 h ℚ)) : Submodule ℚ (AuxNs196 h ℚ) where
  carrier := aux_sym_2859.aux_sym_6519 S ((⊥ : Submodule ℚ (AuxNs196 h ℚ)) : Set (AuxNs196 h ℚ))
  add_mem' {x x'} hx hx' := (aux_iff_lem_523 S _).2 fun y hy => by
    rw [Matrix.add_mul, Matrix.mul_add, (aux_iff_lem_523 S x).1 hx y hy, (aux_iff_lem_523 S x').1 hx' y hy]
  zero_mem' := (aux_iff_lem_523 S _).2 fun y _ => by rw [Matrix.zero_mul, Matrix.mul_zero]
  smul_mem' c x hx := (aux_iff_lem_523 S _).2 fun y hy => by
    rw [Matrix.smul_mul, Matrix.mul_smul, (aux_iff_lem_523 S x).1 hx y hy]

theorem aux_sym_7129 {h : ℕ} {a b : aux_sym_9078.Lie h} (hle : a ≤ b) : aux_sym_9078.aux_sym_4713 a ≤ aux_sym_9078.aux_sym_4713 b := by
  unfold aux_sym_9078.aux_sym_4713 aux_sym_9078.submoduleDef_92
  exact Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 hle))

theorem aux_iff_lem_1950 {h : ℕ} {τ : aux_sym_3628 h} (hτ : τ ∈ aux_sym_5808 h) (x : AuxNs196 h ℚ) :
    x ∈ matrixSubmoduleDef_3 (aux_sym_9078.aux_decl_364 τ : Set (AuxNs196 h ℚ)) ↔ aux_sym_9078.toR x * aux_sym_822 τ = aux_sym_822 τ * aux_sym_9078.toR x := by
  obtain ⟨-, -, -, aux_sym_4296, hmt⟩ := aux_sym_9078.aux_lem_29848 h
  obtain ⟨𝔷, h_step_1529, h_step_43993⟩ := aux_sym_4296 {x}
  obtain ⟨hadm, aux_sym_2099⟩ := hmt τ hτ
  refine ⟨fun hx => ?_, fun hx => (aux_iff_lem_523 _ x).2 fun y hy => ?_⟩
  · have hle : aux_sym_9078.aux_decl_364 τ ≤ 𝔷 := fun y hy => (h_step_1529 y).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact ((aux_iff_lem_523 _ x).1 hx y hy).symm
    exact ((h_step_43993 (aux_sym_822 τ)).1 (aux_sym_7129 hle hadm.2.2) x (Set.mem_singleton x)).symm
  · have hcx : aux_sym_822 τ ∈ aux_sym_9078.aux_sym_4713 𝔷 := (h_step_43993 (aux_sym_822 τ)).2 fun B hB => by
      rw [Set.mem_singleton_iff.1 hB]; exact hx.symm
    exact ((h_step_1529 y).1 (aux_sym_2099 𝔷 hcx hy) x (Set.mem_singleton x)).symm

theorem aux_lem_30828 {ι : Type} [Fintype ι] [DecidableEq ι] {U : Set (Matrix ι ι ℚ)} {A B : ℝ}
    (h : aux_sym_2859.aux_sym_270 U A) (hAB : A ≤ B) : aux_sym_2859.aux_sym_270 U B := by
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro y ⟨hy, z, hz, hb⟩
  exact ⟨hy, z, hz, fun i k => (hb i k).trans hAB⟩

theorem aux_eq_lem_9101 {h : ℕ} (z : AuxNs196 h ℤ) : aux_sym_9078.toR (aux_sym_2859.aux_sym_3395 z) = aux_sym_364 ℝ z := by
  ext i k; simp [aux_sym_9078.toR, aux_sym_2859.aux_sym_3395]

theorem aux_eq_lem_8692 {h : ℕ} (z : AuxNs196 h ℤ) : aux_sym_9078.toR (aux_sym_9078.aux_sym_345 z) = aux_sym_364 ℝ z := by
  ext i k; simp [aux_sym_9078.toR, aux_sym_9078.aux_sym_345]

theorem aux_eq_lem_10221 {h : ℕ} (N : ℕ) (x B : AuxNs196 h ℤ) :
    aux_sym_2859.aux_sym_3395 (N • x - B) = (N : ℚ) • aux_sym_2859.aux_sym_3395 x - aux_sym_2859.aux_sym_3395 B := by
  ext i k
  simp only [aux_sym_2859.aux_sym_3395, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply]
  simp

theorem matrix_eq_lem_129 {h : ℕ} : (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ) = -Matrix.J (Fin h) ℝ := by
  rw [Matrix.map_neg _ Int.cast_neg, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_neg _ Int.cast_neg, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem matrix_lem_67 {h : ℕ} {τ : aux_sym_3628 h} (hτ : τ ∈ aux_sym_5808 h) :
    aux_sym_9716.AuxNs262 (fun _ => (1 : aux_sym_6885)) (aux_sym_10109.matrixDef_266 (-aux_sym_822 τ)) (-Matrix.J (Fin h) ℤ) := by
  obtain ⟨hsq, aux_sym_2720, hpos, -⟩ := (aux_sym_9078.aux_lem_18853 h).1 τ hτ
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · show -aux_sym_822 τ * -aux_sym_822 τ = -1
    rw [neg_mul_neg]; exact hsq
  · rw [Matrix.transpose_neg, Matrix.J_transpose]
  · show ((-aux_sym_822 τ)ᵀ * (-Matrix.J (Fin h) ℤ).map (Int.cast : ℤ → ℝ)).PosDef
    have e : (aux_sym_822 τ)ᵀ * Matrix.J (Fin h) ℝ = aux_sym_9078.aux_sym_9137 τ := by
      rw [aux_sym_9078.aux_sym_9137]; exact eq_neg_of_add_eq_zero_left aux_sym_2720
    rw [matrix_eq_lem_129, Matrix.transpose_neg, neg_mul_neg, e]; exact hpos
  · simp [aux_sym_10109.matrixDef_266]

theorem aux_lem_31850 {h : ℕ} {τ : aux_sym_3628 h} (adj : auxDef_3765) (hτ : τ ∈ aux_sym_5808 h) :
    aux_sym_2859.matrixTraceDef_3 (matrixSubmoduleDef_3 (aux_sym_9078.aux_decl_364 τ : Set (AuxNs196 h ℚ)) : Set (AuxNs196 h ℚ)) := by
  intro x hx h_step_6597
  obtain ⟨m, B, hm, hB⟩ := aux_sym_2859.Z.aux_sym_226 x
  have h_step_47263 := (adj Unit (aux_sym_6975 h) (aux_sym_10109.matrixDef_266 (-aux_sym_822 τ)) (fun _ => 1) (-Matrix.J (Fin h) ℤ) ⊥ (matrix_lem_67 hτ)).2
  have hxc := (aux_iff_lem_1950 hτ x).1 hx
  have h_step_31160 : aux_sym_364 ℝ B = (m : ℝ) • aux_sym_9078.toR x := by
    rw [← aux_eq_lem_9101, hB]; ext i k; simp [aux_sym_9078.toR]
  have aux_sym_6184 : B ∈ Hom (aux_sym_10109.matrixDef_266 (-aux_sym_822 τ)) (aux_sym_10109.matrixDef_266 (-aux_sym_822 τ)) ⊥ := by
    rw [subgroup_iff_of_matrix_lem]
    show aux_sym_364 ℝ B * -aux_sym_822 τ = -aux_sym_822 τ * aux_sym_364 ℝ B
    rw [h_step_31160, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, hxc]
  have h_step_37778 : ∀ z ∈ Hom (aux_sym_10109.matrixDef_266 (-aux_sym_822 τ)) (aux_sym_10109.matrixDef_266 (-aux_sym_822 τ)) ⊥, (B * z).trace = 0 := by
    intro z hz
    rw [subgroup_iff_of_matrix_lem] at hz
    have hz' : aux_sym_2859.aux_sym_3395 z ∈ matrixSubmoduleDef_3 (aux_sym_9078.aux_decl_364 τ : Set (AuxNs196 h ℚ)) :=
      (aux_iff_lem_1950 hτ _).2 (by rw [aux_eq_lem_9101]; exact eq_of_matrix_lem_908 hz)
    have : (((B * z).trace : ℤ) : ℚ) = 0 := by
      rw [← aux_sym_2859.Z.trace_eq_of_matrix_lem_2, hB, Matrix.smul_mul, Matrix.trace_smul, h_step_6597 _ hz', smul_zero]
    exact_mod_cast this
  have hB0 := h_step_47263 B aux_sym_6184 h_step_37778
  subst hB0
  have h0 : (m : ℚ) • x = 0 := by rw [← hB]; ext i k; simp [aux_sym_2859.aux_sym_3395]
  exact (smul_eq_zero.1 h0).resolve_left hm

theorem of_matrix_lem_279 {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ} {τ : aux_sym_3628 h} {j : Matrix ι ι ℝ}
    (hτ : τ ∈ aux_sym_5808 h) (hf : aux_sym_1505 j τ) (γ : aux_sym_9078.aux_sym_5458 h) : aux_sym_1505 j (aux_sym_9078.aux_sym_47 γ.1 τ) := by
  obtain ⟨a, b, hba, ha, hb⟩ := hf
  obtain ⟨hact, aux_sym_2720, -, hα⟩ := aux_sym_9078.aux_lem_15994 h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : aux_sym_364 ℝ (γ⁻¹).1 * aux_sym_364 ℝ γ.1 = 1 := by rw [← aux_sym_1428, h1, aux_eq_lem_14325]
  have h_step_43908 : ∀ {μ : Type} (Y : Matrix (aux_sym_6975 h) μ ℝ), aux_sym_364 ℝ (γ⁻¹).1 * (aux_sym_364 ℝ γ.1 * Y) = Y := by
    intro μ Y; rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]
  have hcx : aux_sym_822 (aux_sym_9078.aux_sym_47 γ.1 τ) = aux_sym_364 ℝ γ.1 * aux_sym_822 τ * aux_sym_364 ℝ (γ⁻¹).1 := by
    have := ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.1
    rw [← hact] at this
    rw [this, aux_eq_lem_8692, Matrix.inv_eq_left_inv hgi]
  refine ⟨γ.1 * a, b * (γ⁻¹).1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (γ⁻¹).1, h1, Matrix.one_mul, hba]
  · rw [aux_sym_1428, Matrix.mul_assoc, ha, hcx]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h_step_43908]
  · calc aux_sym_364 ℝ (b * (γ⁻¹).1) * -aux_sym_822 (aux_sym_9078.aux_sym_47 γ.1 τ) = -(aux_sym_364 ℝ b * (aux_sym_822 τ * aux_sym_364 ℝ (γ⁻¹).1)) := by
          rw [aux_sym_1428, hcx]; simp only [Matrix.mul_neg, Matrix.mul_assoc, h_step_43908]
      _ = aux_sym_364 ℝ b * -aux_sym_822 τ * aux_sym_364 ℝ (γ⁻¹).1 := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = j * aux_sym_364 ℝ (b * (γ⁻¹).1) := by rw [hb, aux_sym_1428, Matrix.mul_assoc]

theorem aux_sym_216 {h R X : ℕ} {τ : aux_sym_3628 h} (adj : auxDef_3765) (num : AuxNs1720) (hR : aux_sym_6058 R) (h4 : 4 * h ≤ R)
    (hτ : τ ∈ aux_sym_5808 h) (hc : aux_sym_9716.Core τ X) : ∃ N ≤ aux_sym_9569 4 R X, (0 < N ∧ ∀ x : Matrix (aux_sym_6975 h) (aux_sym_6975 h) ℤ, ∃ y,
      aux_sym_364 ℝ y * -aux_sym_822 τ = -aux_sym_822 τ * aux_sym_364 ℝ y ∧
        ∀ z, aux_sym_364 ℝ z * -aux_sym_822 τ = -aux_sym_822 τ * aux_sym_364 ℝ z → ((N • x - y) * z).trace = 0) := by
  have hcard : Fintype.card (aux_sym_6975 h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have key := aux_iff_lem_1950 hτ
  have aux_sym_4595 : aux_sym_2859.aux_sym_270 (matrixSubmoduleDef_3 (aux_sym_9078.aux_decl_364 τ : Set (AuxNs196 h ℚ)) : Set (AuxNs196 h ℚ)) (aux_sym_9569 2 R X : ℝ) := by
    obtain ⟨c2, aux_sym_514, H2⟩ := aux_sym_2859.Z.aux_lem_2048 aux_sym_2859.aux_decl_167 (aux_sym_6975 h) R hR hcard
    have hbot : aux_sym_2859.aux_sym_270 ((⊥ : Submodule ℚ (AuxNs196 h ℚ)) : Set (AuxNs196 h ℚ)) (X : ℝ) := by
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    have h2 := ((H2 X (Nat.cast_nonneg X)).2.2 (aux_sym_9078.aux_decl_364 τ).toSubmodule ⊥ hc.2 hbot).2.2
    refine aux_lem_30828 h2 ?_
    have : (X + 2) ^ c2 ≤ aux_sym_9569 2 R X := by
      show (X + 2) ^ c2 ≤ (X + 2) ^ aux_sym_3620.E 2 R
      exact Nat.pow_le_pow_right (by omega) aux_sym_514
    exact_mod_cast this
  have hnd := aux_lem_31850 adj hτ
  obtain ⟨c1, hc1, H1⟩ := aux_sym_2859.Z.aux_lem_9389 (aux_sym_6975 h) R hR hcard
  obtain ⟨N, hD, h_step_41110⟩ :=
    (H1 (matrixSubmoduleDef_3 (aux_sym_9078.aux_decl_364 τ : Set (AuxNs196 h ℚ))) (aux_sym_9569 2 R X : ℝ) (Nat.cast_nonneg _) aux_sym_4595).2 hnd
  have hN : N ≤ aux_sym_9569 4 R X := by
    have h0 : (aux_sym_9569 2 R X + 2) ^ c1 ≤ aux_sym_9569 1 R (aux_sym_9569 2 R X) := by
      show (aux_sym_9569 2 R X + 2) ^ c1 ≤ (aux_sym_9569 2 R X + 2) ^ aux_sym_3620.E 1 R
      exact Nat.pow_le_pow_right (by omega) hc1
    have h1 : (N : ℝ) ≤ (aux_sym_9569 1 R (aux_sym_9569 2 R X) : ℝ) := h_step_41110.trans (by exact_mod_cast h0)
    have h_step_48525 : N ≤ aux_sym_9569 1 R (aux_sym_9569 2 R X) := by exact_mod_cast h1
    exact h_step_48525.trans (num.1 1 2 4 R (aux_sym_9569 2 R X) X hR (by norm_num) (by norm_num) le_rfl)
  refine ⟨N, hN, hD.1, fun x => ?_⟩
  obtain ⟨B, hB, aux_sym_2192⟩ := hD.2 x
  refine ⟨B, eq_of_matrix_lem_289 (by rw [← aux_eq_lem_9101]; exact (key _).1 hB), fun z hz => ?_⟩
  have hz' : aux_sym_2859.aux_sym_3395 z ∈ matrixSubmoduleDef_3 (aux_sym_9078.aux_decl_364 τ : Set (AuxNs196 h ℚ)) :=
    (key _).2 (by rw [aux_eq_lem_9101]; exact eq_of_matrix_lem_908 hz)
  have : ((((N • x - B) * z).trace : ℤ) : ℚ) = 0 := by
    rw [← aux_sym_2859.Z.trace_eq_of_matrix_lem_2, aux_eq_lem_10221]; exact aux_sym_2192 _ hz'
  exact_mod_cast this

end aux_sym_9716.P.AuxNs61

open Matrix aux_sym_9716 aux_sym_9716.P.AuxNs61
open aux_sym_9078 (aux_sym_822)

theorem aux_sym_9716.P.aux_sym_3763 (adj : aux_sym_9716.auxDef_3765) (num : aux_sym_9716.AuxNs1720) : aux_sym_9716.auxDef_3040 := by
  intro ι _ _ h R X τ j hR h4 hfac hτ
  refine ⟨fun γ => of_matrix_lem_279 hτ hfac γ, fun hc => ?_⟩
  obtain ⟨N, hN, hP⟩ := aux_sym_216 adj num hR h4 hτ hc
  obtain ⟨a, b, hba, ha, hb⟩ := hfac
  have hb' : -(aux_sym_364 ℝ b * aux_sym_822 τ) = j * aux_sym_364 ℝ b := by rw [← Matrix.mul_neg]; exact hb
  refine ⟨N, hN, (matrix_trace_iff_lem_2 _ N).2 (matrix_trace_eq_zero_lem_4 a b hba ha hb hP), (matrix_trace_iff_lem_2 _ N).2 ?_⟩
  exact matrix_trace_eq_zero_lem_4 (j := fromBlocks j 0 0 (-aux_sym_822 τ)) (M := fromBlocks (-aux_sym_822 τ) 0 0 (-aux_sym_822 τ))
    (fromBlocks a 0 0 1) (fromBlocks b 0 0 1) (by simp [fromBlocks_multiply, hba])
    (by rw [eq_of_matrix_lem_853]; simp [fromBlocks_multiply, ha])
    (by rw [eq_of_matrix_lem_853]; simp [fromBlocks_multiply, hb]) (matrix_trace_eq_zero_lem hP)
