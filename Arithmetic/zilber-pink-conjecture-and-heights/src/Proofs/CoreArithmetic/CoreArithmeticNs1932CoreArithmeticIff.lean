module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetZmod

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs1932

open Matrix

variable {g : ℕ}

lemma core_arithmetic_iff_of_matrix_lem_16 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    CoreArithmeticNs3394 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [CoreArithmeticNs3394, Nat.cast_ofNat]

lemma core_arithmetic_prop_of_matrix_lem_60 {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ}
    (hM : CoreArithmeticNs3394 2 M) (hN : CoreArithmeticNs3394 2 N) : CoreArithmeticNs3394 2 (M * N) := by
  rw [core_arithmetic_iff_of_matrix_lem_16] at *
  intro i j
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => (hM i k).mul_right _) (hN i j)

lemma core_arithmetic_prop_of_matrix_lem_112 {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : CoreArithmeticNs3394 2 M) : CoreArithmeticNs3394 2 N := by
  rw [core_arithmetic_iff_of_matrix_lem_16] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma core_arithmetic_dvd_of_matrix_lem {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : CoreArithmeticNs3394 2 M) (v : ι → ℤ) (x : ι) : (2 : ℤ) ∣ (M *ᵥ v) x - v x := by
  have e : (M *ᵥ v) x - v x = ((M - 1) *ᵥ v) x := by simp [sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => ((core_arithmetic_iff_of_matrix_lem_16.1 hM) x k).mul_right _

lemma CoreArithmeticNs1756.core_arithmetic_prop_of_matrix_lem_6 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CoreArithmeticNs1756 γ) : CoreArithmeticNs3394 2 γ := by
  rw [core_arithmetic_iff_of_matrix_lem_16]
  rcases h with ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨U, hU, polynomial_rings_le_lem_644, rfl⟩
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · have hV := core_arithmetic_iff_of_matrix_lem_16.1 (core_arithmetic_prop_of_matrix_lem_112 (nonsing_inv_mul U hU) polynomial_rings_le_lem_644)
    have h_eq_hyp_8710 := core_arithmetic_iff_of_matrix_lem_16.1 polynomial_rings_le_lem_644
    rintro (i | i) (j | j)
    · simpa [one_apply] using h_eq_hyp_8710 i j
    · simp
    · simp
    · have := hV j i
      simp only [Matrix.sub_apply, one_apply] at this
      simp only [Matrix.sub_apply, fromBlocks_apply₂₂, transpose_apply, one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this

def absDef_586 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ | CoreArithmeticNs1756 γ.1}

lemma core_arithmetic_prop_lem_1852 {γ : symplecticGroup (Fin g) ℤ}
    (h : γ ∈ absDef_586 g) : CoreArithmeticNs3394 2 γ.1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact CoreArithmeticNs1756.core_arithmetic_prop_of_matrix_lem_6 hx
  | one => intro i j; simp
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact core_arithmetic_prop_of_matrix_lem_60 hx hy
  | inv x _ hx =>
    refine core_arithmetic_prop_of_matrix_lem_112 ?_ hx
    rw [← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

lemma CoreArithmeticNs1756.core_arithmetic_eq_lem_90 {γ : symplecticGroup (Fin g) ℤ} (h : CoreArithmeticNs1756 γ.1) :
    CoreArithmeticNs1756 (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, polynomial_rings_le_lem_644, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      core_arithmetic_prop_of_matrix_lem_112 (nonsing_inv_mul U hU) polynomial_rings_le_lem_644, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

lemma abs_mem_lem_184 {γ : symplecticGroup (Fin g) ℤ} (h : γ ∈ absDef_586 g) :
    γ.1 ∈ Submonoid.closure {δ | CoreArithmeticNs1756 δ} := by
  rw [absDef_586, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submonoid.subset_closure hx
    · have := CoreArithmeticNs1756.core_arithmetic_eq_lem_90 (γ := x⁻¹) (Set.mem_inv.1 hx)
      rw [inv_inv] at this
      exact Submonoid.subset_closure this
  | one => exact one_mem _
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact mul_mem hx hy

def matrixDef_290 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

def matrixDef_572 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

def matrixDef_6 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

lemma core_arithmetic_mem_of_matrix_lem_54 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : matrixDef_290 S hS ∈ absDef_586 g :=
  Subgroup.subset_closure (Or.inl ⟨S', hS', by subst h; rfl⟩)

lemma core_arithmetic_mem_of_matrix_lem_46 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : matrixDef_572 S hS ∈ absDef_586 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S', hS', by subst h; rfl⟩))

lemma core_arithmetic_mem_of_matrix_lem_38 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (hU : CoreArithmeticNs3394 2 U) : matrixDef_6 U V h ∈ absDef_586 g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, hU, by
    simp [matrixDef_6, inv_eq_right_inv h]⟩))

lemma core_arithmetic_eq_of_matrix_lem_60 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_290 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [matrixDef_290, fromBlocks_mulVec]

lemma core_arithmetic_eq_of_matrix_lem_812 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_572 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [matrixDef_572, fromBlocks_mulVec]

lemma matrix_linear_eq_of_matrix_lem_932 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (matrixDef_6 U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [matrixDef_6, fromBlocks_mulVec]

def CoreArithmeticNs3726 (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma CoreArithmeticNs3726.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : CoreArithmeticNs3726 F γ) (hδ : CoreArithmeticNs3726 F δ) : CoreArithmeticNs3726 F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

lemma core_arithmetic_exists_lem_1252 (F : Finset (Fin g)) : CoreArithmeticNs3726 F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

lemma core_arithmetic_eq_lem_4190 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma core_arithmetic_eq_lem_18784 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma core_arithmetic_eq_lem_22092 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← core_arithmetic_eq_lem_4190, h] at h2
  rw [core_arithmetic_eq_lem_4190, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma core_arithmetic_eq_lem_1218 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← core_arithmetic_eq_lem_18784, h] at h2
  rw [core_arithmetic_eq_lem_18784, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma CoreArithmeticNs3726.core_arithmetic_eq_lem_48 {F : Finset (Fin g)} {γ : symplecticGroup (Fin g) ℤ}
    (hγ : CoreArithmeticNs3726 F γ) (v : Fin g ⊕ Fin g → ℤ) {j : Fin g} (hj : j ∉ F) :
    (γ.1 *ᵥ v) (Sum.inl j) = v (Sum.inl j) ∧ (γ.1 *ᵥ v) (Sum.inr j) = v (Sum.inr j) := by
  constructor
  · simp [mulVec, dotProduct, core_arithmetic_eq_lem_1218 γ j (hγ j hj).2, J, Fintype.sum_sum_type,
      one_apply]
  · simp [mulVec, dotProduct, core_arithmetic_eq_lem_22092 γ j (hγ j hj).1, J, Fintype.sum_sum_type,
      one_apply]

def CoreArithmeticNs148 (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma CoreArithmeticNs148.core_arithmetic_prop_lem_30 {v : Fin g ⊕ Fin g → ℤ} (core_arithmetic_eq_lem_15176 : CoreArithmeticNs148 v)
    (γ : symplecticGroup (Fin g) ℤ) : CoreArithmeticNs148 (γ.1 *ᵥ v) := by
  intro d hd
  apply core_arithmetic_eq_lem_15176 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

lemma core_arithmetic_eq_lem_9112 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [core_arithmetic_eq_lem_4190, mulVec_single_one]; rfl

lemma core_arithmetic_eq_lem_3970 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [core_arithmetic_eq_lem_18784, mulVec_single_one]; rfl

def coreArithmeticDef_2338 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_290 (single i i (2 * k)) (by simp)

def coreArithmeticDef_2166 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_572 (single i i (2 * k)) (by simp)

def coreArithmeticDef_2766 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_290 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def coreArithmeticDef_738 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_572 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def coreArithmeticDef_970 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  matrixDef_6 (1 + single i j (2 * k)) (1 - single i j (2 * k)) (by
    have h0 : single i j (2 * k) * single i j (2 * k) = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

def IsCoreArithmeticLtPred68 (p : Fin g) : symplecticGroup (Fin g) ℤ :=
  matrixDef_6 (1 - single p p 2) (1 - single p p 2) (by
    ext x y
    by_cases hx : x = p <;> by_cases hy : y = p <;>
      simp [sub_mul, mul_sub, single_mul_single_same, hx, hy, one_apply, single_apply] <;> omega)

lemma core_arithmetic_mem_lem_800 (i : Fin g) (k : ℤ) : coreArithmeticDef_2338 i k ∈ absDef_586 g :=
  core_arithmetic_mem_of_matrix_lem_54 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma core_arithmetic_ne_lem_172 (i : Fin g) (k : ℤ) : coreArithmeticDef_2166 i k ∈ absDef_586 g :=
  core_arithmetic_mem_of_matrix_lem_46 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma core_arithmetic_mem_lem_610 (i j : Fin g) (k : ℤ) : coreArithmeticDef_2766 i j k ∈ absDef_586 g :=
  core_arithmetic_mem_of_matrix_lem_54 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma core_arithmetic_ne_lem_52 (i j : Fin g) (k : ℤ) : coreArithmeticDef_738 i j k ∈ absDef_586 g :=
  core_arithmetic_mem_of_matrix_lem_46 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma core_arithmetic_mem_lem_200 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    coreArithmeticDef_970 i j k hij ∈ absDef_586 g := by
  refine core_arithmetic_mem_of_matrix_lem_38 _ _ _ (core_arithmetic_iff_of_matrix_lem_16.2 fun x y => ?_)
  simp only [add_sub_cancel_left, single_apply]
  split_ifs <;> simp

lemma core_arithmetic_lt_lem_648 (p : Fin g) : IsCoreArithmeticLtPred68 p ∈ absDef_586 g := by
  refine core_arithmetic_mem_of_matrix_lem_38 _ _ _ (core_arithmetic_iff_of_matrix_lem_16.2 fun x y => ?_)
  simp only [sub_sub_cancel_left, neg_apply, single_apply]
  split_ifs <;> simp

lemma core_arithmetic_eq_lem_7350 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (coreArithmeticDef_2338 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (2 * k * c i)) c := by
  rw [coreArithmeticDef_2338, core_arithmetic_eq_of_matrix_lem_60]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma core_arithmetic_eq_lem_24958 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (coreArithmeticDef_2166 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (2 * k * a i) + c) := by
  rw [coreArithmeticDef_2166, core_arithmetic_eq_of_matrix_lem_812]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma core_arithmetic_eq_lem_10530 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (coreArithmeticDef_2766 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * c j) + Pi.single j (2 * k * c i)) c := by
  rw [coreArithmeticDef_2766, core_arithmetic_eq_of_matrix_lem_60]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply, add_assoc]

lemma core_arithmetic_eq_lem_5434 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (coreArithmeticDef_738 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim a (c + Pi.single i (2 * k * a j) + Pi.single j (2 * k * a i)) := by
  rw [coreArithmeticDef_738, core_arithmetic_eq_of_matrix_lem_812]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]
  ring

lemma core_arithmetic_eq_lem_21062 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (coreArithmeticDef_970 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * a j)) (c - Pi.single j (2 * k * c i)) := by
  rw [coreArithmeticDef_970, matrix_linear_eq_of_matrix_lem_932]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma core_arithmetic_eq_lem_15656 (p : Fin g) (a c : Fin g → ℤ) :
    (IsCoreArithmeticLtPred68 p).1 *ᵥ Sum.elim a c =
      Sum.elim (a - Pi.single p (2 * a p)) (c - Pi.single p (2 * c p)) := by
  rw [IsCoreArithmeticLtPred68, matrix_linear_eq_of_matrix_lem_932]
  congr 1 <;> funext x <;>
    simp [sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma core_arithmetic_prop_lem_1250 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    CoreArithmeticNs3726 F (coreArithmeticDef_2338 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [core_arithmetic_eq_lem_7350] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

lemma core_arithmetic_prop_lem_2738 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    CoreArithmeticNs3726 F (coreArithmeticDef_2166 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [core_arithmetic_eq_lem_24958] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

lemma core_arithmetic_prop_lem_3392 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : CoreArithmeticNs3726 F (coreArithmeticDef_2766 i j k) := by
  intro l hl
  have artin_galois_eq_lem_4524 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [core_arithmetic_eq_lem_10530] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, artin_galois_eq_lem_4524, hjl]

lemma core_arithmetic_prop_lem_1732 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : CoreArithmeticNs3726 F (coreArithmeticDef_738 i j k) := by
  intro l hl
  have artin_galois_eq_lem_4524 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [core_arithmetic_eq_lem_5434] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, artin_galois_eq_lem_4524, hjl]

lemma core_arithmetic_prop_lem_964 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : CoreArithmeticNs3726 F (coreArithmeticDef_970 i j k hij) := by
  intro l hl
  have artin_galois_eq_lem_4524 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [core_arithmetic_eq_lem_21062] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, artin_galois_eq_lem_4524, hjl]

lemma core_arithmetic_prop_lem_2256 {F : Finset (Fin g)} {p : Fin g} (hp : p ∈ F) :
    CoreArithmeticNs3726 F (IsCoreArithmeticLtPred68 p) := by
  intro l hl
  have matrix_linear_eq_lem_8968 : p ≠ l := fun h => hl (h ▸ hp)
  constructor <;> rw [core_arithmetic_eq_lem_15656] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, matrix_linear_eq_lem_8968]

end Arithmetic2.AbelianHeights.CoreArithmeticNs1932
