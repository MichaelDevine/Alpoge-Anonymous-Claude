module
public import Proofs.Matrix.MatrixDetSubmonoid

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.MatrixSubgroupNs3

open Matrix

variable {g : ℕ}

lemma iff_of_matrix_lem_39 {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    AuxNs5772 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [AuxNs5772, Nat.cast_ofNat]

lemma of_matrix_lem_165 {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℤ}
    (hM : AuxNs5772 2 M) (hN : AuxNs5772 2 N) : AuxNs5772 2 (M * N) := by
  rw [iff_of_matrix_lem_39] at *
  intro i j
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by rw [sub_mul, one_mul]; abel
  rw [e, Matrix.add_apply, mul_apply]
  exact dvd_add (Finset.dvd_sum fun k _ => (hM i k).mul_right _) (hN i j)

lemma of_matrix_lem_318 {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : AuxNs5772 2 M) : AuxNs5772 2 N := by
  rw [iff_of_matrix_lem_39] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma of_matrix_lem_134 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : AuxNs5772 2 M) (v : ι → ℤ) (x : ι) : (2 : ℤ) ∣ (M *ᵥ v) x - v x := by
  have e : (M *ᵥ v) x - v x = ((M - 1) *ᵥ v) x := by simp [sub_mulVec]
  rw [e, mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => ((iff_of_matrix_lem_39.1 hM) x k).mul_right _

lemma AuxNs3018.of_matrix_lem_6 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : AuxNs3018 γ) : AuxNs5772 2 γ := by
  rw [iff_of_matrix_lem_39]
  rcases h with ⟨B, -, rfl⟩ | ⟨B, -, rfl⟩ | ⟨U, hU, aux_sym_3777, rfl⟩
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · rintro (i | i) (j | j) <;> simp [one_apply, -nsmul_eq_mul]
  · have hV := iff_of_matrix_lem_39.1 (of_matrix_lem_318 (nonsing_inv_mul U hU) aux_sym_3777)
    have h_step_49787 := iff_of_matrix_lem_39.1 aux_sym_3777
    rintro (i | i) (j | j)
    · simpa [one_apply] using h_step_49787 i j
    · simp
    · simp
    · have := hV j i
      simp only [Matrix.sub_apply, one_apply] at this
      simp only [Matrix.sub_apply, fromBlocks_apply₂₂, transpose_apply, one_apply, Sum.inr.injEq]
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this

def subgroupDef_60 (g : ℕ) : Subgroup (symplecticGroup (Fin g) ℤ) :=
  Subgroup.closure {γ | AuxNs3018 γ.1}

lemma aux_lem_15854 {γ : symplecticGroup (Fin g) ℤ}
    (h : γ ∈ subgroupDef_60 g) : AuxNs5772 2 γ.1 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact AuxNs3018.of_matrix_lem_6 hx
  | one => intro i j; simp
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact of_matrix_lem_165 hx hy
  | inv x _ hx =>
    refine of_matrix_lem_318 ?_ hx
    rw [← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one]

lemma AuxNs3018.aux_decl_130 {γ : symplecticGroup (Fin g) ℤ} (h : AuxNs3018 γ.1) :
    AuxNs3018 (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, aux_sym_3777, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      of_matrix_lem_318 (nonsing_inv_mul U hU) aux_sym_3777, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

lemma submonoid_mem_lem {γ : symplecticGroup (Fin g) ℤ} (h : γ ∈ subgroupDef_60 g) :
    γ.1 ∈ Submonoid.closure {δ | AuxNs3018 δ} := by
  rw [subgroupDef_60, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at h
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact Submonoid.subset_closure hx
    · have := AuxNs3018.aux_decl_130 (γ := x⁻¹) (Set.mem_inv.1 hx)
      rw [inv_inv] at this
      exact Submonoid.subset_closure this
  | one => exact one_mem _
  | mul x y _ _ hx hy => rw [MulMemClass.coe_mul]; exact mul_mem hx hy

def matrixDef_106 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 S 0 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp [hS], by simp⟩⟩

def matrixDef_217 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks 1 0 S 1,
    SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp [hS], by simp, by simp⟩⟩

def matrixDef (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

lemma mem_of_matrix_lem_45 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : matrixDef_106 S hS ∈ subgroupDef_60 g :=
  Subgroup.subset_closure (Or.inl ⟨S', hS', by subst h; rfl⟩)

lemma mem_of_matrix_lem_36 (S S' : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (hS' : S'ᵀ = S') (h : S = 2 • S') : matrixDef_217 S hS ∈ subgroupDef_60 g :=
  Subgroup.subset_closure (Or.inr (Or.inl ⟨S', hS', by subst h; rfl⟩))

lemma mem_of_matrix_lem_33 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (hU : AuxNs5772 2 U) : matrixDef U V h ∈ subgroupDef_60 g :=
  Subgroup.subset_closure (Or.inr (Or.inr ⟨U, isUnit_det_of_right_inverse h, hU, by
    simp [matrixDef, inv_eq_right_inv h]⟩))

lemma eq_of_matrix_lem_66 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_106 S hS).1 *ᵥ Sum.elim a c = Sum.elim (a + S *ᵥ c) c := by
  simp [matrixDef_106, fromBlocks_mulVec]

lemma eq_of_matrix_lem_862 (S : Matrix (Fin g) (Fin g) ℤ) (hS : Sᵀ = S)
    (a c : Fin g → ℤ) :
    (matrixDef_217 S hS).1 *ᵥ Sum.elim a c = Sum.elim a (S *ᵥ a + c) := by
  simp [matrixDef_217, fromBlocks_mulVec]

lemma eq_of_matrix_lem_621 (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1)
    (a c : Fin g → ℤ) :
    (matrixDef U V h).1 *ᵥ Sum.elim a c = Sum.elim (U *ᵥ a) (Vᵀ *ᵥ c) := by
  simp [matrixDef, fromBlocks_mulVec]

def AuxNs6428 (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma AuxNs6428.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : AuxNs6428 F γ) (hδ : AuxNs6428 F δ) : AuxNs6428 F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

lemma of_finset_lem_366 (F : Finset (Fin g)) : AuxNs6428 F 1 := by
  intro j _
  simp only [OneMemClass.coe_one, one_mulVec, and_self]

lemma aux_eq_lem_2866 (j : Fin g) :
    (Sum.elim (Pi.single j 1) 0 : Fin g ⊕ Fin g → ℤ) = Pi.single (Sum.inl j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma aux_lem_24397 (j : Fin g) :
    (Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) : Fin g ⊕ Fin g → ℤ) =
      Pi.single (Sum.inr j) 1 := by
  funext x; cases x <;> simp [Pi.single_apply]

lemma aux_eq_lem_14228 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inr j) y = J (Fin g) ℤ y (Sum.inl j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inl j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← aux_eq_lem_2866, h] at h2
  rw [aux_eq_lem_2866, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma aux_eq_lem_892 (γ : symplecticGroup (Fin g) ℤ) (j : Fin g)
    (h : γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)) (y : Fin g ⊕ Fin g) :
    γ.1 (Sum.inl j) y = -J (Fin g) ℤ y (Sum.inr j) := by
  have key := SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrFun (congrArg (· *ᵥ Pi.single (Sum.inr j) (1 : ℤ)) key) y
  simp only [← mulVec_mulVec, ← aux_lem_24397, h] at h2
  rw [aux_lem_24397, mulVec_single_one] at h2
  simp [mulVec, dotProduct, Fintype.sum_sum_type, J, one_apply] at h2
  cases y <;> simp_all [J]

lemma AuxNs6428.eq_of_finset_lem_3 {F : Finset (Fin g)} {γ : symplecticGroup (Fin g) ℤ}
    (hγ : AuxNs6428 F γ) (v : Fin g ⊕ Fin g → ℤ) {j : Fin g} (hj : j ∉ F) :
    (γ.1 *ᵥ v) (Sum.inl j) = v (Sum.inl j) ∧ (γ.1 *ᵥ v) (Sum.inr j) = v (Sum.inr j) := by
  constructor
  · simp [mulVec, dotProduct, aux_eq_lem_892 γ j (hγ j hj).2, J, Fintype.sum_sum_type,
      one_apply]
  · simp [mulVec, dotProduct, aux_eq_lem_14228 γ j (hγ j hj).1, J, Fintype.sum_sum_type,
      one_apply]

def AuxNs294 (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma AuxNs294.aux_lem_300 {v : Fin g ⊕ Fin g → ℤ} (aux_sym_6589 : AuxNs294 v)
    (γ : symplecticGroup (Fin g) ℤ) : AuxNs294 (γ.1 *ᵥ v) := by
  intro d hd
  apply aux_sym_6589 d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

lemma aux_eq_lem_5842 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) : (γ.1 *ᵥ Sum.elim (Pi.single p 1) 0) x = γ.1 x (Sum.inl p) := by
  rw [aux_eq_lem_2866, mulVec_single_one]; rfl

lemma aux_eq_lem_2699 (γ : symplecticGroup (Fin g) ℤ) (p : Fin g)
    (x : Fin g ⊕ Fin g) :
    (γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single p 1)) x = γ.1 x (Sum.inr p) := by
  rw [aux_lem_24397, mulVec_single_one]; rfl

def auxDef_11348 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_106 (single i i (2 * k)) (by simp)

def auxDef_10261 (i : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_217 (single i i (2 * k)) (by simp)

def auxDef_13413 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_106 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def auxDef_3490 (i j : Fin g) (k : ℤ) : symplecticGroup (Fin g) ℤ :=
  matrixDef_217 (single i j (2 * k) + single j i (2 * k)) (by simp [add_comm])

def auxDef_4570 (i j : Fin g) (k : ℤ) (hij : i ≠ j) : symplecticGroup (Fin g) ℤ :=
  matrixDef (1 + single i j (2 * k)) (1 - single i j (2 * k)) (by
    have h0 : single i j (2 * k) * single i j (2 * k) = 0 := by simp [Ne.symm hij]
    rw [add_mul, one_mul, mul_sub, mul_one, h0]; abel)

def auxDef_10334 (p : Fin g) : symplecticGroup (Fin g) ℤ :=
  matrixDef (1 - single p p 2) (1 - single p p 2) (by
    ext x y
    by_cases hx : x = p <;> by_cases hy : y = p <;>
      simp [sub_mul, mul_sub, single_mul_single_same, hx, hy, one_apply, single_apply] <;> omega)

lemma aux_mem_lem_1705 (i : Fin g) (k : ℤ) : auxDef_11348 i k ∈ subgroupDef_60 g :=
  mem_of_matrix_lem_45 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma aux_mem_lem_1995 (i : Fin g) (k : ℤ) : auxDef_10261 i k ∈ subgroupDef_60 g :=
  mem_of_matrix_lem_36 _ (single i i k) _ (by simp) (by simp [smul_single])

lemma aux_mem_lem_1241 (i j : Fin g) (k : ℤ) : auxDef_13413 i j k ∈ subgroupDef_60 g :=
  mem_of_matrix_lem_45 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma aux_mem_lem_483 (i j : Fin g) (k : ℤ) : auxDef_3490 i j k ∈ subgroupDef_60 g :=
  mem_of_matrix_lem_36 _ (single i j k + single j i k) _ (by simp [add_comm])
    (by simp [smul_add, smul_single])

lemma aux_mem_lem_380 (i j : Fin g) (k : ℤ) (hij : i ≠ j) :
    auxDef_4570 i j k hij ∈ subgroupDef_60 g := by
  refine mem_of_matrix_lem_33 _ _ _ (iff_of_matrix_lem_39.2 fun x y => ?_)
  simp only [add_sub_cancel_left, single_apply]
  split_ifs <;> simp

lemma aux_mem_lem_1977 (p : Fin g) : auxDef_10334 p ∈ subgroupDef_60 g := by
  refine mem_of_matrix_lem_33 _ _ _ (iff_of_matrix_lem_39.2 fun x y => ?_)
  simp only [sub_sub_cancel_left, neg_apply, single_apply]
  split_ifs <;> simp

lemma aux_eq_lem_4786 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (auxDef_11348 i k).1 *ᵥ Sum.elim a c = Sum.elim (a + Pi.single i (2 * k * c i)) c := by
  rw [auxDef_11348, eq_of_matrix_lem_66]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma aux_eq_lem_16098 (i : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (auxDef_10261 i k).1 *ᵥ Sum.elim a c = Sum.elim a (Pi.single i (2 * k * a i) + c) := by
  rw [auxDef_10261, eq_of_matrix_lem_862]
  congr 1
  funext x
  simp [single_mulVec, Pi.single_apply, Function.update_apply]

lemma aux_lem_13627 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (auxDef_13413 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * c j) + Pi.single j (2 * k * c i)) c := by
  rw [auxDef_13413, eq_of_matrix_lem_66]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply, add_assoc]

lemma aux_lem_7052 (i j : Fin g) (k : ℤ) (a c : Fin g → ℤ) :
    (auxDef_3490 i j k).1 *ᵥ Sum.elim a c =
      Sum.elim a (c + Pi.single i (2 * k * a j) + Pi.single j (2 * k * a i)) := by
  rw [auxDef_3490, eq_of_matrix_lem_862]
  congr 1
  funext x
  simp [add_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]
  ring

lemma aux_lem_27205 (i j : Fin g) (k : ℤ) (hij : i ≠ j) (a c : Fin g → ℤ) :
    (auxDef_4570 i j k hij).1 *ᵥ Sum.elim a c =
      Sum.elim (a + Pi.single i (2 * k * a j)) (c - Pi.single j (2 * k * c i)) := by
  rw [auxDef_4570, eq_of_matrix_lem_621]
  congr 1 <;> funext x <;>
    simp [add_mulVec, sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma aux_lem_20240 (p : Fin g) (a c : Fin g → ℤ) :
    (auxDef_10334 p).1 *ᵥ Sum.elim a c =
      Sum.elim (a - Pi.single p (2 * a p)) (c - Pi.single p (2 * c p)) := by
  rw [auxDef_10334, eq_of_matrix_lem_621]
  congr 1 <;> funext x <;>
    simp [sub_mulVec, single_mulVec, Pi.single_apply, Function.update_apply]

lemma of_finset_lem_124 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    AuxNs6428 F (auxDef_11348 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [aux_eq_lem_4786] <;> congr 1 <;> funext x <;> simp [Pi.single_apply, hij]

lemma of_finset_lem_275 {F : Finset (Fin g)} {i : Fin g} (hi : i ∈ F) (k : ℤ) :
    AuxNs6428 F (auxDef_10261 i k) := by
  intro j hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  constructor <;> rw [aux_eq_lem_16098] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, hij]

lemma of_finset_lem_353 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : AuxNs6428 F (auxDef_13413 i j k) := by
  intro l hl
  have aux_sym_5033 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [aux_lem_13627] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, aux_sym_5033, hjl]

lemma of_finset_lem_169 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) : AuxNs6428 F (auxDef_3490 i j k) := by
  intro l hl
  have aux_sym_5033 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [aux_lem_7052] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, aux_sym_5033, hjl]

lemma of_finset_lem_89 {F : Finset (Fin g)} {i j : Fin g} (hi : i ∈ F) (hj : j ∈ F)
    (k : ℤ) (hij : i ≠ j) : AuxNs6428 F (auxDef_4570 i j k hij) := by
  intro l hl
  have aux_sym_5033 : i ≠ l := fun h => hl (h ▸ hi)
  have hjl : j ≠ l := fun h => hl (h ▸ hj)
  constructor <;> rw [aux_lem_27205] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, aux_sym_5033, hjl]

lemma of_finset_lem_214 {F : Finset (Fin g)} {p : Fin g} (hp : p ∈ F) :
    AuxNs6428 F (auxDef_10334 p) := by
  intro l hl
  have aux_sym_7039 : p ≠ l := fun h => hl (h ▸ hp)
  constructor <;> rw [aux_lem_20240] <;> congr 1 <;> funext x <;>
    simp [Pi.single_apply, aux_sym_7039]

end aux_sym_5167.aux_sym_6953.MatrixSubgroupNs3
