import Proofs.MvPolynomial.MvpolyMatrixDet195

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def aux_sym_92 {R : Type} [Field R] (a : R) (w : Fin n → R) : AuxNs4330 (n + 1) R := diagonal (Fin.cons a fun j => 2 * w j)
section
variable {R : Type} [Field R]
theorem aux_lem_19840 (a : R) (w : Fin n → R) : (aux_sym_92 a w).IsSymm := isSymm_diagonal _
theorem aux_lem_14571 (a a' : R) (w w' : Fin n → R) : aux_sym_92 a w + aux_sym_92 a' w' = aux_sym_92 (a + a') (w + w') := by
  rw [aux_sym_92, aux_sym_92, aux_sym_92, diagonal_add]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
theorem aux_eq_lem_8576 (t a : R) (w : Fin n → R) : t • aux_sym_92 a w = aux_sym_92 (t * a) (t • w) := by
  rw [aux_sym_92, aux_sym_92, ← diagonal_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
theorem aux_eq_lem_1784 (t : R) : t • (single 0 0 1 : AuxNs4330 (n + 1) R) = aux_sym_92 t 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [aux_sym_92, diagonal_apply, Matrix.single_apply, (Fin.succ_ne_zero _).symm]
theorem aux_eq_lem_14421 {S : Type} [Field S] (f : R →+* S) (a : R) (w : Fin n → R) :
    (aux_sym_92 a w).map f = aux_sym_92 (f a) fun j => f (w j) := by
  rw [aux_sym_92, aux_sym_92, diagonal_map (map_zero f)]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [map_ofNat]
theorem aux_eq_zero_lem_1796 (a : R) (w : Fin n → R) {i j} (h : i ≠ j) : aux_sym_92 a w i j = 0 := diagonal_apply_ne _ h
theorem aux_eq_lem_2918 [CharZero R] {s : AuxNs4330 (n + 1) R} (h : ∀ i j, i ≠ j → s i j = 0) :
    s = aux_sym_92 (s 0 0) fun j => s j.succ j.succ / 2 := by
  ext i j
  by_cases e : i = j
  · subst e
    rw [aux_sym_92, diagonal_apply_eq]
    refine Fin.cases rfl (fun i => ?_) i
    rw [Fin.cons_succ, mul_div_cancel₀ _ two_ne_zero]
  · rw [h i j e, aux_eq_zero_lem_1796 _ _ e]
theorem eq_of_matrix_lem_448 {ι : Type} {v : Matrix ι (Fin (n + 1)) R} (h : ∀ i (j : Fin n), v i j.succ = 0) : v = aux_sym_3836 n fun i => v i 0 := by
  ext i j
  exact Fin.cases rfl (fun j => h i j) j
theorem aux_eq_lem_8278 (p q : aux_sym_6975 g → R) : ∃ t, aux_sym_6869 (aux_sym_3836 n p) (aux_sym_3836 n q) = aux_sym_92 t 0 :=
  ⟨q ⬝ᵥ J (Fin g) R *ᵥ p - p ⬝ᵥ J (Fin g) R *ᵥ q, by
    rw [aux_sym_6869, Matrix.mul_assoc, Matrix.mul_assoc, eq_of_matrix_lem_222 (J (Fin g) R) p, eq_of_matrix_lem_222 (J (Fin g) R) q, aux_eq_lem_5497, aux_eq_lem_5497, ← sub_smul,
      aux_eq_lem_1784]⟩
variable (R) in
def matrixLinearMapDef_15 (ι : Type) (n : ℕ) : (ι → R) →ₗ[R] Matrix ι (Fin (n + 1)) R where
  toFun := aux_sym_3836 n
  map_add' := aux_eq_lem_14184
  map_smul' t p := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [aux_sym_3836]
variable (R) in
def aux_decl_271 (n : ℕ) : (Fin n → R) →ₗ[R] AuxNs4330 (n + 1) R where
  toFun := aux_sym_92 0
  map_add' w w' := by rw [aux_lem_14571, add_zero]
  map_smul' t w := by rw [aux_eq_lem_8576, mul_zero]; rfl
theorem submodule_iff_lem_12 {L : Submodule R (Fin n → R)} {s : AuxNs4330 (n + 1) R} :
    s ∈ Submodule.span R {(single 0 0 1 : AuxNs4330 (n + 1) R)} ⊔ L.map (aux_decl_271 R n) ↔ ∃ w ∈ L, ∃ a, s = aux_sym_92 a w := by
  have k : ∀ (a : R) (w : Fin n → R), a • (single 0 0 1 : AuxNs4330 (n + 1) R) + aux_decl_271 R n w = aux_sym_92 a w := fun a w => by
    rw [aux_eq_lem_1784]
    exact (aux_lem_14571 a 0 0 w).trans (by rw [add_zero, zero_add])
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨_, h, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨w, hw, a, k a w⟩
  · rintro ⟨w, hw, a, rfl⟩
    exact ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, ⟨w, hw, rfl⟩, k a w⟩
variable [CharZero R] {μ ν : Type}
theorem of_matrix_lem_314 (s : Set (Matrix μ ν ℚ)) :
    aux_sym_9204 R (Submodule.span ℚ s) = Submodule.span R ((fun A => A.map (Rat.cast : ℚ → R)) '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨A, hA, rfl⟩
  show A.map (Rat.cast : ℚ → R) ∈ Submodule.span R _
  induction hA using Submodule.span_induction with
  | mem A h => exact Submodule.subset_span ⟨A, h, rfl⟩
  | zero => rw [Matrix.map_zero _ Rat.cast_zero]; exact zero_mem _
  | add A B _ _ a b => rw [Matrix.map_add _ Rat.cast_add]; exact add_mem a b
  | smul q A _ a =>
    rw [show (q • A).map (Rat.cast : ℚ → R) = (q : R) • A.map (Rat.cast : ℚ → R) by ext i j; simp]
    exact Submodule.smul_mem _ _ a
theorem of_matrix_submodule_lem_6 (U V : Submodule ℚ (Matrix μ ν ℚ)) : aux_sym_9204 R (U ⊔ V) = aux_sym_9204 R U ⊔ aux_sym_9204 R V := by
  rw [show U ⊔ V = Submodule.span ℚ ((U : Set _) ∪ V) by rw [Submodule.span_union, U.span_eq, V.span_eq], of_matrix_lem_314,
    Set.image_union, Submodule.span_union]
  rfl
omit [CharZero R] in
theorem of_matrix_submodule_lem_3 {ι : Type} (f : (ι → ℚ) →ₗ[ℚ] Matrix μ ν ℚ) (f' : (ι → R) →ₗ[R] Matrix μ ν R)
    (h : ∀ b, (f b).map (Rat.cast : ℚ → R) = f' fun i => (b i : R)) (B : Submodule ℚ (ι → ℚ)) :
    aux_sym_9204 R (B.map f) = (submoduleDef_84 R (B : Set (ι → ℚ))).map f' := by
  rw [aux_sym_9204, submoduleDef_84, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun b _ => h b)
theorem submodule_eq_lem_3 : aux_sym_9204 R (aux_sym_1326 n) = Submodule.span R {(single 0 0 1 : AuxNs4330 (n + 1) R)} := by
  rw [aux_sym_1326, of_matrix_lem_314, Set.image_singleton]
  congr 2
  ext i j
  simp only [Matrix.map_apply, Matrix.single_apply]
  split_ifs <;> simp
omit [CharZero R] in
theorem submodule_lem {ι : Type} [Fintype ι] (x : ι → R) : x ∈ submoduleDef_84 R ((⊤ : Submodule ℚ (ι → ℚ)) : Set (ι → ℚ)) := by
  classical
  rw [pi_eq_sum_univ x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun j => if i = j then 1 else 0, trivial, funext fun j => ?_⟩)
  by_cases e : i = j <;> simp [e]
end
def aux_sym_5268 (L : Submodule ℚ (Fin n → ℚ)) : Sub (n + 1) := aux_sym_1326 n ⊔ L.map (aux_decl_271 ℚ n)
theorem iff_of_submodule_lem_18 {L : Submodule ℚ (Fin n → ℚ)} {s} : s ∈ aux_sym_5268 L ↔ ∃ w ∈ L, ∃ a, s = aux_sym_92 a w := submodule_iff_lem_12
theorem complex_iff_of_submodule_lem_2 {L : Submodule ℚ (Fin n → ℚ)} {s} :
    s ∈ aux_sym_9204 ℂ (aux_sym_5268 L) ↔ ∃ w ∈ submoduleDef_84 ℂ (L : Set (Fin n → ℚ)), ∃ a, s = aux_sym_92 a w := by
  rw [aux_sym_5268, of_matrix_submodule_lem_6, submodule_eq_lem_3, of_matrix_submodule_lem_3 (aux_decl_271 ℚ n) (aux_decl_271 ℂ n) fun b =>
    (aux_eq_lem_14421 (Rat.castHom ℂ) 0 b).trans (congrArg (fun a => aux_sym_92 a fun j => (b j : ℂ)) Rat.cast_zero)]
  exact submodule_iff_lem_12
theorem iff_of_submodule_lem_11 {B : Submodule ℚ (aux_sym_6975 g → ℚ)} {v} :
    v ∈ aux_sym_9204 ℝ (B.map (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)) ↔ ∃ x ∈ submoduleDef_84 ℝ (B : Set (aux_sym_6975 g → ℚ)), aux_sym_3836 n x = v := by
  rw [of_matrix_submodule_lem_3 (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n) (matrixLinearMapDef_15 ℝ (aux_sym_6975 g) n) fun b => aux_eq_lem_9478 _ Rat.cast_zero b]
  rfl
theorem aux_sym_9805 {𝔥 : Lie g} (h : auxDef_7669 𝔥) {B : Submodule ℚ (aux_sym_6975 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B)
    (L : Submodule ℚ (Fin n → ℚ)) : AuxNs2322 𝔥 (B.map (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)) (aux_sym_5268 L) := by
  refine ⟨h, fun S hS => ?_, ?_, ?_⟩
  · obtain ⟨w, -, a, rfl⟩ := iff_of_submodule_lem_18.1 hS
    exact aux_lem_19840 a w
  · rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨_, hB a ha b hb, (eq_of_matrix_lem_222 a b).symm⟩
  · rintro _ ⟨b, -, rfl⟩ _ ⟨b', -, rfl⟩
    exact iff_of_submodule_lem_18.2 ⟨0, zero_mem L, aux_eq_lem_8278 b b'⟩
theorem finrank_submodule_eq_lem_3 : Module.finrank ℚ ((⊤ : Submodule ℚ (aux_sym_6975 g → ℚ)).map (matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)) = g + g := by
  rw [Submodule.map_top, LinearMap.finrank_range_of_inj (f := matrixLinearMapDef_15 ℚ (aux_sym_6975 g) n)
    fun p q e => funext fun i => congrFun (congrFun e i) 0]
  simp
theorem finrank_submodule_eq_lem_10 : Module.finrank ℚ (aux_sym_5268 (⊤ : Submodule ℚ (Fin n → ℚ))) = n + 1 := by
  have : aux_sym_5268 (⊤ : Submodule ℚ (Fin n → ℚ)) = LinearMap.range (diagonalLinearMap (Fin (n + 1)) ℚ ℚ) := by
    ext s
    rw [iff_of_submodule_lem_18]
    constructor
    · rintro ⟨w, -, a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      exact ⟨_, trivial, _, aux_eq_lem_2918 fun i j e => diagonal_apply_ne d e⟩
  rw [this, LinearMap.finrank_range_of_inj (f := diagonalLinearMap (Fin (n + 1)) ℚ ℚ) fun _ _ e => diagonal_injective e]
  simp
theorem complex_eq_lem_319 (u : Fin n → ℂ) : ∃ k : Fin n → ℤ, aux_sym_6360 (fun j => aux_sym_2758 (u j)) = aux_sym_92 0 u + aux_sym_92 0 fun j => (k j : ℂ) := by
  choose k hk using fun j => Complex.exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero (2 * Real.pi * I * u j)))
  refine ⟨k, ?_⟩
  rw [aux_lem_14571, add_zero, aux_sym_6360, aux_sym_92]
  congr 2
  funext j
  have : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  rw [aux_sym_2758, hk j, div_eq_iff this, Pi.add_apply]
  ring
theorem aux_lem_5761 (o : Option {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}) (s : aux_sym_3628 (n + 1)) (k : Fin n → ℤ) :
    ex ((fun j => (aux_sym_317 o j : ℂ)) ⬝ᵥ (s + aux_sym_92 0 fun j => (k j : ℂ)) *ᵥ (fun j => (aux_sym_317 o j : ℂ)) / 2) =
      ex ((fun j => (aux_sym_317 o j : ℂ)) ⬝ᵥ s *ᵥ (fun j => (aux_sym_317 o j : ℂ)) / 2) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (n + 1) → ℤ, (fun j => (aux_sym_317 o j : ℂ)) = fun j => (m j : ℂ) := by
    cases o with
    | none => exact ⟨0, funext fun j => by simp [aux_sym_317]⟩
    | some p =>
      refine ⟨fun j => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, funext fun j => ?_⟩
      by_cases e : j = p.1.1 ∨ j = p.1.2 <;> simp [aux_sym_317, e]
  rw [hm]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨∑ j, m j.succ * k j * m j.succ, ?_⟩
  have : (fun j => (m j : ℂ)) ⬝ᵥ (aux_sym_92 0 fun j => (k j : ℂ)) *ᵥ (fun j => (m j : ℂ)) =
      2 * ((∑ j, m j.succ * k j * m j.succ : ℤ) : ℂ) := by
    simp only [aux_sym_92, dotProduct, mulVec_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [add_mulVec, dotProduct_add, this]
  ring
end U
end aux_sym_2832.aux_sym_220
