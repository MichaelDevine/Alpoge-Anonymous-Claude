import Proofs.Matrix.MatrixDetTraceEq43

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.aux_sym_2678
open Matrix Complex aux_sym_2281.B
open aux_sym_9078 (AuxNs196 aux_sym_5808 auxDef_6068)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 auxDef_4889 AuxNs326)

section
variable {n : ℕ} (L : MatrixSumStruct n) (J₀ : Fin n → ℝ)

lemma aux_sym_10662 (γ δ : GL (Fin n) ℤ) : aux_sym_6671.aux_sym_47 (γ * δ) = aux_sym_6671.aux_sym_47 γ ∘ aux_sym_6671.aux_sym_47 δ :=
  funext fun x => (congrArg (· *ᵥ x) (aux_eq_lem_4990 γ δ)).trans (mulVec_mulVec _ _ _).symm
lemma aux_sym_324 : aux_sym_6671.aux_sym_47 (1 : GL (Fin n) ℤ) = id := funext fun x => (congrArg (· *ᵥ x) aux_eq_lem_9070).trans (one_mulVec x)

def aux_sym_21 : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | auxDef_4889 L J₀ γ}
  one_mem' := ⟨fun x => by simp, by rw [aux_sym_324, Set.image_id]⟩
  mul_mem' := fun {γ δ} a b => ⟨fun x => by
    rw [Units.val_mul, mul_assoc, b.1, ← mul_assoc, a.1, mulVec_mulVec, mul_assoc],
    by rw [aux_sym_10662, Set.image_comp, b.2, a.2]⟩
  inv_mem' := fun {γ} a => ⟨fun x => by
    have := a.1 (γ⁻¹.1 *ᵥ x)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, this, Units.mul_inv_cancel_right], by
    conv_lhs => rw [← a.2, ← Set.image_comp, ← aux_sym_10662, inv_mul_cancel, aux_sym_324, Set.image_id]⟩

theorem aux_lem_358 : AuxNs326 L J₀ (aux_sym_21 L J₀) :=
  ⟨fun _ h => h, {1}, Set.finite_singleton _, fun γ h => ⟨1, rfl, by rwa [inv_one, one_mul]⟩⟩
end

def aux_decl_94 : MatrixSumStruct 3 where
  c := ![!![0, -2, 0; 0, 0, 1; 0, 0, 0], !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, 0, 0; -1, 0, 0; 0, 2, 0]]
  alt := by decide
  jac := by decide

def J₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]

lemma aux_eq_lem_13733 {R : Type} [CommRing R] (x : Fin 3 → R) :
    ad aux_decl_94 R x = !![2 * x 1, -2 * x 0, 0; -x 2, 0, x 0; 0, 2 * x 2, -2 * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, aux_decl_94, Fin.sum_univ_three, mul_comm]

lemma aux_eq_lem_4428 : aux_sym_9261 aux_decl_94 ℝ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by
  have : aux_sym_9261 aux_decl_94 ℤ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by decide
  rw [show aux_sym_9261 aux_decl_94 ℝ = (aux_sym_9261 aux_decl_94 ℤ).map (Int.cast : ℤ → ℝ) from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma aux_lem_9852 : ad aux_decl_94 ℝ J₀ = !![0, 1, 0; -1 / 2, 0, -1 / 2; 0, 1, 0] := by
  rw [aux_eq_lem_13733]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₀] <;> norm_num

theorem aux_sym_208 : J₀ ∈ aux_sym_8060 aux_decl_94 := by
  refine ⟨?_, ?_⟩
  · rw [aux_lem_9852, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [show -(aux_sym_9261 aux_decl_94 ℝ * (1 + (2 : ℝ) • ad aux_decl_94 ℝ J₀ ^ 2)) = diagonal ![4, 8, 4] by
      rw [aux_lem_9852, aux_eq_lem_4428, pow_two, one_fin_three]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

theorem aux_eq_lem_14501 : aux_sym_3558 aux_decl_94 J₀ = 1 := by
  have a := rank_le_width (ad aux_decl_94 ℝ J₀)
  have e : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * ad aux_decl_94 ℝ J₀ *
      (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [aux_lem_9852]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  have b := (rank_mul_le_left _ (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)).trans
    (rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) (ad aux_decl_94 ℝ J₀))
  rw [e, rank_one, Fintype.card_fin] at b
  rw [aux_sym_3558]
  omega

def aux_sym_2058 : Fin 3 → AuxNs196 1 ℤ := ![fromBlocks 0 1 0 0, fromBlocks 1 0 0 (-1), fromBlocks 0 0 1 0]

def AuxNs334 : aux_sym_280 aux_decl_94 J₀ 1 0 where
  ρ i := (Int.castRingHom ℚ).mapMatrix (aux_sym_2058 i)
  z := Fin.elim0
  t := Fin.elim0
  τ₀ := diagonal fun _ => I
  ind := Fintype.linearIndependent_iff.2 fun x h i => by
    have a := congrFun (congrFun h (.inl 0)) (.inr 0)
    have b := congrFun (congrFun h (.inl 0)) (.inl 0)
    have c := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Fin.sum_univ_three, aux_sym_2058] at a b c
    fin_cases i
    exacts [a, b, c]
  lie i j := by
    have : ∀ i j, aux_sym_2058 i * aux_sym_2058 j - aux_sym_2058 j * aux_sym_2058 i = ∑ k, aux_decl_94.c i k j • aux_sym_2058 k := by decide
    rw [← map_mul, ← map_mul, ← map_sub, this, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm
  fld_2670 i := by
    ext (p | p) (q | q) <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [aux_sym_2058, J, mul_apply]
  aux_sym_7711 k := k.elim0
  aux_sym_5619 k := k.elim0
  mem := ⟨isSymm_diagonal _, by
    rw [diagonal_map zero_im]
    exact posDef_diagonal_iff.2 fun _ => by simp⟩
  aux_sym_822 := by
    ext (p | p) q <;> fin_cases p <;> fin_cases q <;>
      simp [aux_sym_2058, J₀, mul_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> norm_num

def U {R : Type} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R := !![1, -2 * t, -t ^ 2; 0, 1, t; 0, 0, 1]

section
variable {R : Type} [CommRing R]
lemma aux_lem_28992 (s t : R) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
lemma aux_eq_lem_63 : U (0 : R) = 1 := by rw [one_fin_three]; simp [U]
lemma aux_eq_lem_15456 (t : R) (x : Fin 3 → R) : U t * ad aux_decl_94 R x = ad aux_decl_94 R (U t *ᵥ x) * U t := by
  rw [aux_eq_lem_13733, aux_eq_lem_13733]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
end

lemma aux_sym_10680 (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ aux_sym_8060 aux_decl_94) : U t *ᵥ x ∈ aux_sym_8060 aux_decl_94 := by
  have a : U t * U (-t) = 1 := by rw [aux_lem_28992, add_neg_cancel, aux_eq_lem_63]
  have u : IsUnit (U t) := isUnit_iff_exists.2 ⟨_, a, by rw [aux_lem_28992, neg_add_cancel, aux_eq_lem_63]⟩
  have s : ∀ k : ℕ, U t * ad aux_decl_94 ℝ x ^ k = ad aux_decl_94 ℝ (U t *ᵥ x) ^ k * U t := fun k =>
    SemiconjBy.pow_right (aux_eq_lem_15456 t x) k
  have k : star (U t) * aux_sym_9261 aux_decl_94 ℝ * U t = aux_sym_9261 aux_decl_94 ℝ := by
    rw [aux_eq_lem_4428]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨u.mul_right_cancel (by rw [← s, h.1, mul_neg, neg_mul, aux_eq_lem_15456]),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff u).1 ?_⟩
  rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (U t), add_mul, Matrix.smul_mul, ← s, one_mul, mul_add,
    Matrix.mul_smul, ← mul_assoc, k]
  have := h.2
  rwa [mul_add, mul_one, Matrix.mul_smul] at this

lemma aux_mem_lem_1346 (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ aux_sym_94 aux_decl_94 J₀) : U t *ᵥ x ∈ aux_sym_94 aux_decl_94 J₀ := by
  have c : Continuous fun t : ℝ => U t *ᵥ x := Continuous.matrix_mulVec (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop) continuous_const
  rw [aux_sym_94, connectedComponentIn_eq h]
  exact (isPreconnected_range c).subset_connectedComponentIn ⟨0, by beta_reduce; rw [aux_eq_lem_63, one_mulVec]⟩
    (by rintro _ ⟨s, rfl⟩; exact aux_sym_10680 s (connectedComponentIn_subset _ _ h)) ⟨t, rfl⟩

def V (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨U k, U (-k), by rw [aux_lem_28992, add_neg_cancel, aux_eq_lem_63], by rw [aux_lem_28992, neg_add_cancel, aux_eq_lem_63]⟩

lemma aux_lem_6860 (k : ℤ) : auxDef_4889 aux_decl_94 J₀ (V k) := by
  have e : ∀ x, aux_sym_6671.aux_sym_47 (V k) x = U (k : ℝ) *ᵥ x := fun x => congrArg (· *ᵥ x) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, U])
  refine ⟨aux_eq_lem_15456 k, Set.Subset.antisymm ?_ fun x h => ⟨_, aux_mem_lem_1346 (-k) h, ?_⟩⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [e]
    exact aux_mem_lem_1346 _ h
  · rw [e, mulVec_mulVec, aux_lem_28992, add_neg_cancel, aux_eq_lem_63, one_mulVec]

theorem ex : ∃ (L : MatrixSumStruct 3) (J₀ : Fin 3 → ℝ) (Γ : Subgroup (GL (Fin 3) ℤ)), J₀ ∈ aux_sym_8060 L ∧
    (∃ g m, Nonempty (aux_sym_280 L J₀ g m)) ∧ AuxNs326 L J₀ Γ ∧ aux_sym_3558 L J₀ = 1 ∧ (Γ : Set (GL (Fin 3) ℤ)).Infinite :=
  ⟨aux_decl_94, J₀, aux_sym_21 _ _, aux_sym_208, ⟨1, 0, ⟨AuxNs334⟩⟩, aux_lem_358 _ _, aux_eq_lem_14501, Set.infinite_of_injective_forall_mem (f := V)
    (fun _ _ h => congrArg (fun γ : GL (Fin 3) ℤ => γ.1 1 2) h) aux_lem_6860⟩

end aux_sym_2281.aux_sym_2678
