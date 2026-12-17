import Proofs.MvPolynomial.MvpolyMatrixSubmonoid
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091.G
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ring
variable {R : Type} [CommRing R]
def aux_sym_5049 (A : AuxNs196 g R) : aux_sym_6975 g × aux_sym_6975 g → R := fun p => A p.1 p.2
def aux_decl_215 (x : aux_sym_6975 g × aux_sym_6975 g → R) : AuxNs196 g R := Matrix.of fun i j => x (i, j)
theorem aux_eq_lem_5663 (v : aux_decl_822 g R) (A : AuxNs196 g R) : aux_sym_5049 (aux_sym_387 v A) = v *ᵥ aux_sym_5049 A := rfl
theorem aux_lem_29827 (v w : aux_decl_822 g R) (Y : AuxNs196 g R) : aux_sym_387 (v * w) Y = aux_sym_387 v (aux_sym_387 w Y) :=
  congrArg aux_decl_215 (Matrix.mulVec_mulVec (aux_sym_5049 Y) v w).symm
theorem aux_eq_lem_2903 (Y : AuxNs196 g R) : aux_sym_387 (1 : aux_decl_822 g R) Y = Y := congrArg aux_decl_215 (Matrix.one_mulVec (aux_sym_5049 Y))
theorem aux_eq_lem_4098 (v w : aux_decl_822 g R) (Y : AuxNs196 g R) : aux_sym_387 (v - w) Y = aux_sym_387 v Y - aux_sym_387 w Y :=
  congrArg aux_decl_215 (Matrix.sub_mulVec v w (aux_sym_5049 Y))
theorem aux_eq_lem_5425 (v w : aux_decl_822 g R) (Y : AuxNs196 g R) : aux_sym_387 (v + w) Y = aux_sym_387 v Y + aux_sym_387 w Y :=
  congrArg aux_decl_215 (Matrix.add_mulVec v w (aux_sym_5049 Y))
theorem aux_eq_lem_140 (a : R) (v : aux_decl_822 g R) (Y : AuxNs196 g R) : aux_sym_387 (a • v) Y = a • aux_sym_387 v Y :=
  congrArg aux_decl_215 (Matrix.smul_mulVec a v (aux_sym_5049 Y))
theorem aux_eq_zero_lem_1081 (Y : AuxNs196 g R) : aux_sym_387 (0 : aux_decl_822 g R) Y = 0 := congrArg aux_decl_215 (Matrix.zero_mulVec (aux_sym_5049 Y))
theorem aux_eq_lem_4365 {v w : aux_decl_822 g R} (h : ∀ Y, aux_sym_387 v Y = aux_sym_387 w Y) : v = w := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  exact congrArg aux_sym_5049 (h (aux_decl_215 x))
theorem aux_eq_lem_597 (a b Y : AuxNs196 g R) : aux_sym_387 (a ⊗ₖ b) Y = a * Y * bᵀ := by
  ext i j
  simp only [aux_sym_387, of_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem aux_eq_lem_14541 (x A : AuxNs196 g R) : aux_sym_387 (aux_decl_677 x) A = x * A - A * x := by
  rw [aux_decl_677, aux_eq_lem_4098, aux_eq_lem_597, aux_eq_lem_597]; simp
theorem aux_sym_2216 {S : Type} [CommRing S] (f : R →+* S) (v : aux_decl_822 g R) (Y : AuxNs196 g R) :
    (aux_sym_387 v Y).map f = aux_sym_387 (v.map f) (Y.map f) := by
  ext i j; simp [aux_sym_387]
theorem eq_of_ring_hom_lem_130 {S : Type} [CommRing S] (f : R →+* S) (x : AuxNs196 g R) : (aux_decl_677 x).map f = aux_decl_677 (x.map f) := by
  ext p q
  simp [aux_decl_677, kroneckerMap_apply, one_apply, apply_ite f]
def aux_sym_5248 (R : Type) [CommRing R] : AuxNs196 g R →ₗ[R] aux_decl_822 g R where
  toFun := aux_decl_677
  map_add' x y := aux_eq_lem_4365 fun A => by simp only [aux_eq_lem_5425, aux_eq_lem_14541]; noncomm_ring
  map_smul' a x := aux_eq_lem_4365 fun A => by simp [aux_eq_lem_140, aux_eq_lem_14541, smul_sub]
theorem aux_eq_lem_11355 (x y : AuxNs196 g R) : aux_decl_677 (x - y) = aux_decl_677 x - aux_decl_677 y := (aux_sym_5248 R).map_sub x y
theorem aux_eq_lem_7570 (x y : AuxNs196 g R) : aux_decl_677 (x + y) = aux_decl_677 x + aux_decl_677 y := (aux_sym_5248 R).map_add x y
theorem aux_eq_lem_1125 (a : R) (x : AuxNs196 g R) : aux_decl_677 (a • x) = a • aux_decl_677 x := (aux_sym_5248 R).map_smul a x
theorem aux_eq_lem_3405 (x y : AuxNs196 g R) : aux_decl_677 (x * y - y * x) = aux_decl_677 x * aux_decl_677 y - aux_decl_677 y * aux_decl_677 x :=
  aux_eq_lem_4365 fun A => by simp only [aux_eq_lem_4098, aux_lem_29827, aux_eq_lem_14541]; noncomm_ring
theorem aux_eq_lem_13019 (a b : AuxNs196 g R) (y : aux_decl_822 g R) : aux_sym_4596 a b y = aux_decl_677 a * y - y * aux_decl_677 b := rfl
theorem aux_eq_lem_12910 (a b a' b' : AuxNs196 g R) : aux_sym_4596 (a - a') (b - b') = aux_sym_4596 a b - aux_sym_4596 a' b' := by
  ext1 y; simp only [LinearMap.sub_apply, aux_eq_lem_13019, aux_eq_lem_11355]; noncomm_ring
theorem aux_eq_zero_lem_2076 (a : AuxNs196 g R) (h : a * a = -1) : aux_decl_677 a * aux_decl_677 a * aux_decl_677 a + 4 • aux_decl_677 a = 0 :=
  aux_eq_lem_4365 fun A => by
    have : (4 • aux_decl_677 a : aux_decl_822 g R) = aux_decl_677 a + aux_decl_677 a + aux_decl_677 a + aux_decl_677 a := by abel
    simp only [this, aux_eq_lem_5425, aux_lem_29827, aux_eq_lem_14541, aux_eq_zero_lem_1081]
    linear_combination (norm := noncomm_ring) h * a * A - 3 * h * A * a + 3 * a * A * h - A * a * h
theorem aux_eq_zero_lem_1877 (a : AuxNs196 g R) (h : a * a = -1) : aux_sym_4596 a a * (aux_sym_4596 a a ^ 2 + 4) * (aux_sym_4596 a a ^ 2 + 16) = 0 := by
  have k := aux_eq_zero_lem_2076 a h
  ext1 y
  simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, aux_eq_lem_13019, Module.End.ofNat_apply,
    LinearMap.zero_apply]
  generalize aux_decl_677 a = E at k
  linear_combination (norm := noncomm_ring) (E * E + 16) * k * y - 5 * E * k * y * E + 10 * k * y * E * E
    - y * (E * E + 16) * k + 5 * E * y * E * k - 10 * E * E * y * k
theorem aux_eq_lem_3513 (γ δ : aux_sym_5458 g) : aux_sym_2041 R (γ * δ) = aux_sym_2041 R γ * aux_sym_2041 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem aux_eq_lem_1694 : aux_sym_2041 R (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_14832 (γ : aux_sym_5458 g) : aux_sym_2041 R γ * aux_sym_2041 R γ⁻¹ = 1 := by rw [← aux_eq_lem_3513, mul_inv_cancel, aux_eq_lem_1694]
theorem aux_eq_lem_7315 (γ : aux_sym_5458 g) : aux_sym_2041 R γ⁻¹ * aux_sym_2041 R γ = 1 := by rw [← aux_eq_lem_3513, inv_mul_cancel, aux_eq_lem_1694]
theorem aux_eq_lem_2959 (γ : aux_sym_5458 g) : (aux_sym_2041 R γ)⁻¹ = aux_sym_2041 R γ⁻¹ := Matrix.inv_eq_right_inv (aux_eq_lem_14832 γ)
theorem aux_sym_2938 (γ δ : aux_sym_5458 g) (x : AuxNs196 g R) : auxDef_13176 R (γ * δ) x = auxDef_13176 R γ (auxDef_13176 R δ x) := by
  simp only [auxDef_13176, _root_.mul_inv_rev, aux_eq_lem_3513, mul_assoc]
theorem aux_sym_10022 (x : AuxNs196 g R) : auxDef_13176 R (1 : aux_sym_5458 g) x = x := by simp [auxDef_13176, aux_eq_lem_1694]
theorem aux_eq_lem_8543 (γ : aux_sym_5458 g) (x y : AuxNs196 g R) : auxDef_13176 R γ (x * y) = auxDef_13176 R γ x * auxDef_13176 R γ y := by
  have := aux_eq_lem_7315 (R := R) γ
  simp only [auxDef_13176]
  linear_combination (norm := noncomm_ring) -(aux_sym_2041 R γ * x * this * y * aux_sym_2041 R γ⁻¹)
theorem aux_eq_lem_9542 (γ : aux_sym_5458 g) (x y : AuxNs196 g R) : auxDef_13176 R γ (x - y) = auxDef_13176 R γ x - auxDef_13176 R γ y := by
  simp only [auxDef_13176]; noncomm_ring
theorem aux_eq_lem_9726 (γ : aux_sym_5458 g) (x : AuxNs196 g R) : auxDef_13176 R γ (auxDef_13176 R γ⁻¹ x) = x := by rw [← aux_sym_2938, mul_inv_cancel, aux_sym_10022]
theorem aux_eq_lem_3584 (γ : aux_sym_5458 g) (x : AuxNs196 g R) : auxDef_13176 R γ⁻¹ (auxDef_13176 R γ x) = x := by rw [← aux_sym_2938, inv_mul_cancel, aux_sym_10022]
theorem aux_eq_lem_3244 (γ : aux_sym_5458 g) (A : AuxNs196 g R) : aux_sym_387 ((auxDef_6169 γ).map (Int.cast : ℤ → R)) A = auxDef_13176 R γ A := by
  have : (auxDef_6169 γ).map (Int.cast : ℤ → R) = aux_sym_2041 R γ ⊗ₖ (aux_sym_2041 R γ⁻¹)ᵀ := by
    ext p q; simp [auxDef_6169, aux_sym_2041, kroneckerMap_apply]
  rw [this, aux_eq_lem_597, transpose_transpose]; rfl
theorem aux_eq_lem_14102 (γ : aux_sym_5458 g) (A : AuxNs196 g R) :
    (auxDef_6169 γ).map (Int.cast : ℤ → R) * aux_decl_677 A = aux_decl_677 (auxDef_13176 R γ A) * (auxDef_6169 γ).map (Int.cast : ℤ → R) :=
  aux_eq_lem_4365 fun Y => by simp only [aux_lem_29827, aux_eq_lem_14541, aux_eq_lem_3244, aux_eq_lem_9542, aux_eq_lem_8543]
theorem aux_eq_lem_7439 (γ : aux_sym_5458 g) : (aux_sym_2041 R γ)ᵀ * J (Fin g) R * aux_sym_2041 R γ = J (Fin g) R := by
  have h := congrArg (fun M : AuxNs196 g ℤ => M.map (Int.castRingHom R)) (SymplecticGroup.mem_iff'.1 γ.2)
  simp only [Matrix.map_mul, transpose_map] at h
  have aux_sym_5952 : (J (Fin g) ℤ).map (Int.castRingHom R) = J (Fin g) R := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [aux_sym_5952] at h; exact h
theorem aux_lem_31153 (γ : aux_sym_5458 g) (x : AuxNs196 g R) (h : aux_sym_2941 x) : aux_sym_2941 (auxDef_13176 R γ x) := by
  have h1 := aux_eq_lem_7439 (R := R) γ
  have h2 := aux_eq_lem_14832 (R := R) γ
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_one] at h3
  simp only [aux_sym_2941, auxDef_13176, transpose_mul] at h ⊢
  generalize aux_sym_2041 R γ⁻¹ = b at *
  generalize aux_sym_2041 R γ = a at *
  linear_combination (norm := noncomm_ring) bᵀ * h * b + bᵀ * xᵀ * h1 * b + bᵀ * h1 * x * b
    - bᵀ * xᵀ * aᵀ * J (Fin g) R * h2 - h3 * J (Fin g) R * a * x * b
theorem aux_lem_8923 {x y : AuxNs196 g R} (h : aux_sym_2941 x) (k : aux_sym_2941 y) : aux_sym_2941 (x - y) := by
  simp only [aux_sym_2941, transpose_sub] at h k ⊢
  linear_combination (norm := noncomm_ring) h - k
end ring

theorem aux_eq_lem_740 (γ δ : aux_sym_5458 g) : auxDef_6169 (γ * δ) = auxDef_6169 γ * auxDef_6169 δ := by
  simp only [auxDef_6169, ← mul_kronecker_mul, _root_.mul_inv_rev, Submonoid.coe_mul, transpose_mul]
theorem aux_eq_lem_8759 : auxDef_6169 (1 : aux_sym_5458 g) = 1 := by simp [auxDef_6169]
theorem aux_eq_lem_13210 (γ : aux_sym_5458 g) : auxDef_6169 γ * auxDef_6169 γ⁻¹ = 1 := by rw [← aux_eq_lem_740, mul_inv_cancel, aux_eq_lem_8759]
theorem aux_eq_lem_2144 (γ : aux_sym_5458 g) : auxDef_6169 γ⁻¹ * auxDef_6169 γ = 1 := by rw [← aux_eq_lem_740, inv_mul_cancel, aux_eq_lem_8759]
theorem aux_eq_lem_15436 (γ : aux_sym_5458 g) (A : AuxNs196 g ℤ) : aux_sym_387 (auxDef_6169 γ) A = γ.1 * A * (γ⁻¹).1 := by
  rw [auxDef_6169, aux_eq_lem_597, transpose_transpose]
theorem aux_eq_lem_12303 (γ : aux_sym_5458 g) : γ.1 * (γ⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
theorem aux_eq_lem_10173 (γ : aux_sym_5458 g) : (γ⁻¹).1 * γ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
theorem aux_eq_lem_4824 (γ : aux_sym_5458 g) (x : AuxNs196 g ℤ) : auxDef_6169 γ * aux_decl_677 x * auxDef_6169 γ⁻¹ = aux_decl_677 (γ.1 * x * (γ⁻¹).1) :=
  aux_eq_lem_4365 fun A => by
    have h := aux_eq_lem_12303 γ
    simp only [aux_lem_29827, aux_eq_lem_14541, aux_eq_lem_15436, inv_inv]
    linear_combination (norm := noncomm_ring) γ.1 * x * (γ⁻¹).1 * A * h - h * A * γ.1 * x * (γ⁻¹).1
section aux_sym_3308
variable {m n k : Type} {l : ℕ}
theorem of_matrix_lem_354 [Fintype n] (x : Matrix m n ℤ) {y : Matrix n k ℤ} (h : aux_sym_4569 l y) : aux_sym_4569 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h c b).mul_left _
theorem of_matrix_lem_129 [Fintype n] {x : Matrix m n ℤ} (h : aux_sym_4569 l x) (y : Matrix n k ℤ) : aux_sym_4569 l (x * y) :=
  fun a b => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun c _ => (h a c).mul_right _
theorem aux_lem_16951 {x y : Matrix m n ℤ} (h : aux_sym_4569 l x) (h' : aux_sym_4569 l y) : aux_sym_4569 l (x + y) := fun a b => (h a b).add (h' a b)
theorem aux_lem_14961 {x y : Matrix m n ℤ} (h : aux_sym_4569 l x) (h' : aux_sym_4569 l y) : aux_sym_4569 l (x - y) := fun a b => (h a b).sub (h' a b)
theorem aux_lem_30920 {x : Matrix m n ℤ} (h : aux_sym_4569 l x) : aux_sym_4569 l (-x) := fun a b => (h a b).neg_right
end aux_sym_3308
theorem aux_lem_17349 {N : ℕ} (γ : aux_sym_5458 g) (h : AuxNs1940 N γ.1 1) : AuxNs1940 N (γ⁻¹).1 1 := by
  have : (γ⁻¹).1 - 1 = -((γ⁻¹).1 * (γ.1 - 1)) := by rw [mul_sub, aux_eq_lem_10173]; simp
  have h2 : aux_sym_4569 N ((γ⁻¹).1 - 1) := this ▸ aux_lem_30920 (of_matrix_lem_354 _ h)
  exact h2
theorem aux_lem_4641 (γ : aux_sym_5458 g) (h : AuxNs1940 4 γ.1 1) : aux_sym_4569 4 (auxDef_6169 γ - 1) := by
  intro p q
  have e : (auxDef_6169 γ - 1) p q = (γ.1 - 1) p.1 q.1 * (γ⁻¹).1 q.2 p.2 + (1 : AuxNs196 g ℤ) p.1 q.1 * ((γ⁻¹).1 - 1) q.2 p.2 := by
    rw [← one_kronecker_one]
    simp only [auxDef_6169, Matrix.sub_apply, kroneckerMap_apply, transpose_apply, one_apply, eq_comm (a := q.2)]
    ring
  rw [e]
  exact ((h _ _).mul_right _).add ((aux_lem_17349 γ h _ _).mul_left _)
theorem aux_eq_lem_1406 (x y : aux_decl_822 g ℤ) : aux_sym_7674 (x * y) = aux_sym_7674 x * aux_sym_7674 y := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem aux_eq_lem_15106 (x y : aux_decl_822 g ℤ) : aux_sym_7674 (x - y) = aux_sym_7674 x - aux_sym_7674 y := by ext; simp [aux_sym_7674]
theorem aux_eq_lem_15978 : aux_sym_7674 (1 : aux_decl_822 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_6066 (x : AuxNs196 g ℤ) : toR (aux_sym_345 x) = x.map (Int.cast : ℤ → ℝ) := by ext; simp [toR, aux_sym_345]
theorem aux_eq_lem_15716 (x : AuxNs196 g ℤ) : aux_sym_7674 (aux_decl_677 x) = aux_decl_677 (x.map (Int.cast : ℤ → ℝ)) := eq_of_ring_hom_lem_130 (Int.castRingHom ℝ) x
theorem aux_eq_lem_11014 (γ : aux_sym_5458 g) (A : AuxNs196 g ℝ) : aux_sym_7674 (auxDef_6169 γ) * aux_decl_677 A = aux_decl_677 (auxDef_13176 ℝ γ A) * aux_sym_7674 (auxDef_6169 γ) := aux_eq_lem_14102 γ A
theorem aux_eq_lem_10481 (γ : aux_sym_5458 g) : aux_sym_7674 (auxDef_6169 γ) * aux_sym_7674 (auxDef_6169 γ⁻¹) = 1 := by rw [← aux_eq_lem_1406, aux_eq_lem_13210, aux_eq_lem_15978]
theorem aux_eq_lem_4605 (γ : aux_sym_5458 g) : aux_sym_7674 (auxDef_6169 γ⁻¹) * aux_sym_7674 (auxDef_6169 γ) = 1 := by rw [← aux_eq_lem_1406, aux_eq_lem_2144, aux_eq_lem_15978]
theorem aux_lem_6357 (γ δ : aux_sym_5458 g) (a b : AuxNs196 g ℝ) (y : aux_decl_822 g ℝ) : aux_sym_4596 (auxDef_13176 ℝ γ a) (auxDef_13176 ℝ δ b) (aux_sym_7674 (auxDef_6169 γ) * y * aux_sym_7674 (auxDef_6169 δ⁻¹)) =
    aux_sym_7674 (auxDef_6169 γ) * aux_sym_4596 a b y * aux_sym_7674 (auxDef_6169 δ⁻¹) := by
  have h1 := aux_eq_lem_11014 γ a
  have h2 := aux_eq_lem_11014 δ⁻¹ (auxDef_13176 ℝ δ b)
  rw [aux_eq_lem_3584] at h2
  simp only [aux_eq_lem_13019]
  linear_combination (norm := noncomm_ring) -(h1 * y * aux_sym_7674 (auxDef_6169 δ⁻¹)) - aux_sym_7674 (auxDef_6169 γ) * y * h2
theorem aux_eq_lem_16387 (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g ∧ aux_sym_822 (aux_sym_47 γ.1 τ) = auxDef_13176 ℝ γ (aux_sym_822 τ) := by
  obtain ⟨a1, a2, -, aux_sym_6438⟩ := aux_sym_1247 g
  obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (aux_sym_6438 _ (a2 γ).1).2 τ h
  rw [a1, aux_sym_6691, aux_eq_lem_6066]
  exact ⟨aux_sym_8407, congrArg (fun z => aux_sym_2041 ℝ γ * aux_sym_822 τ * z) (aux_eq_lem_2959 γ)⟩

theorem aux_sym_1003 : auxDef_10135 := fun _ => ⟨aux_eq_lem_740, aux_eq_lem_8759, aux_lem_4641, fun x => by rw [aux_eq_lem_15716, aux_eq_lem_6066],
  fun x => eq_of_ring_hom_lem_130 ofRealHom x, fun R _ => ⟨aux_lem_29827, fun _ _ => aux_eq_lem_4365, aux_eq_lem_14541,
    fun γ A => ⟨aux_eq_lem_3244 γ A, aux_eq_lem_14102 γ A⟩, ⟨aux_sym_5248 R, fun _ => rfl⟩, aux_eq_lem_3405, aux_eq_zero_lem_1877⟩⟩

section aux_sym_2926
variable {m n k R : Type} [SeminormedRing R] {a b : ℝ}
theorem aux_lem_804 {x : Matrix m n R} (h : aux_sym_5701 a x) (hab : a ≤ b) : aux_sym_5701 b x := fun i j => (h i j).trans hab
theorem aux_lem_9406 [Fintype n] {x : Matrix m n R} {y : Matrix n k R} (h : aux_sym_5701 a x) (h' : aux_sym_5701 b y) :
    aux_sym_5701 (Fintype.card n * (a * b)) (x * y) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun c _ => ?_).trans (by simp))
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i c)))
theorem aux_lem_4824 {x y : Matrix m n R} (h : aux_sym_5701 a x) (h' : aux_sym_5701 b y) : aux_sym_5701 (a + b) (x + y) :=
  fun i j => (norm_add_le _ _).trans (add_le_add (h i j) (h' i j))
theorem aux_lem_3376 {x y : Matrix m n R} (h : aux_sym_5701 a x) (h' : aux_sym_5701 b y) : aux_sym_5701 (a + b) (x - y) :=
  fun i j => (norm_sub_le _ _).trans (add_le_add (h i j) (h' i j))
theorem aux_lem_14407 {x : Matrix m n R} (h : aux_sym_5701 a x) : aux_sym_5701 a (-x) := fun i j => by simpa using h i j
theorem of_matrix_lem_127 {x : Matrix m n R} (h : aux_sym_5701 a x) : aux_sym_5701 a xᵀ := fun i j => h j i
theorem aux_lem_5066 [DecidableEq n] [NormOneClass R] : aux_sym_5701 1 (1 : Matrix n n R) := fun i j => by
  rw [one_apply]; split_ifs <;> simp
theorem of_matrix_lem_266 {x : Matrix m m R} {y : Matrix n n R} (h : aux_sym_5701 a x) (h' : aux_sym_5701 b y) : aux_sym_5701 (a * b) (x ⊗ₖ y) :=
  fun p q => (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h p.1 q.1)))
theorem iff_of_matrix_lem_4 {x : Matrix m n ℤ} : aux_sym_5701 a (x.map (Int.cast : ℤ → ℝ)) ↔ aux_sym_5701 a x := by
  simp only [aux_sym_5701, map_apply, Int.norm_cast_real]
theorem iff_of_matrix_lem_45 {x : Matrix m n ℝ} : aux_sym_5701 a (x.map ofReal) ↔ aux_sym_5701 a x := by
  simp only [aux_sym_5701, map_apply, Complex.norm_real]
end aux_sym_2926
theorem aux_lem_29361 {R : Type} [SeminormedCommRing R] [NormOneClass R] {a : ℝ} {x : AuxNs196 g R} (h : aux_sym_5701 a x) :
    aux_sym_5701 (2 * a) (aux_decl_677 x) := aux_lem_804 (aux_lem_3376 (of_matrix_lem_266 h aux_lem_5066) (of_matrix_lem_266 aux_lem_5066 (of_matrix_lem_127 h))) (by linarith)
theorem aux_le_lem_373 (C : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → C * B ^ k ≤ B ^ c := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + k, fun B hB => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hB n)) (by positivity)

end aux_sym_9078.aux_sym_6091.G
