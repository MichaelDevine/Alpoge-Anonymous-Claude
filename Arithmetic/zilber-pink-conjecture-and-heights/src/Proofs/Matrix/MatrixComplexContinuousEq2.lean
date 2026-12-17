import Proofs.Matrix.MatrixFinrankSubmodule33

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_2962
open Matrix Complex aux_sym_9078 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_sym_7463 {R : Type} [Field R] (c c' : R) (a a' : AuxNs196 g R) (v v' : aux_sym_8656 g r R) (S S' : aux_sym_2832.AuxNs4330 r R) :
    aux_sym_241 c a v S + aux_sym_241 c' a' v' S' = aux_sym_241 (c + c') (a + a') (v + v') (S + S') :=
  (map_add (linearMapDef_123 g r R) (c, a, v, S) (c', a', v', S')).symm

theorem aux_eq_lem_8458 {R : Type} [Field R] {c : R} {a a' : AuxNs196 g R} {v v' : aux_sym_8656 g r R} {S S' : aux_sym_2832.AuxNs4330 r R} (h1 : a = a')
    (h2 : v = v') (h3 : S = S') : aux_sym_241 c a v S = aux_sym_241 c a' v' S' := by rw [h1, h2, h3]

theorem aux_lem_24205 (A : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) (h : A.IsSymm) : aux_sym_209 A =
    aux_sym_241 0 (aux_sym_209 (A.submatrix (Fin.castAdd r) (Fin.castAdd r))) (fromRows (A.submatrix (Fin.castAdd r) (Fin.natAdd g)) 0)
      (A.submatrix (Fin.natAdd g) (Fin.natAdd g)) := by
  refine aux_eq_lem_2315 fun x y => ?_
  rw [aux_eq_lem_5852, transpose_fromRows, J, fromCols_mul_fromBlocks]
  rcases x with (x | x) | x | x <;> rcases y with (y | y) | y | y <;> simp [aux_sym_209, aux_sym_7858, h.apply]

theorem eq_of_matrix_lem_427 (v : aux_sym_8656 g r ℝ) (p : Matrix (Fin g) (Fin r) ℝ) :
    aux_sym_6869 v (fromRows p 0) = -(pᵀ * v.toRows₂ + v.toRows₂ᵀ * p) := by
  conv_lhs => rw [← fromRows_toRows v]
  simp only [aux_sym_6869, transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp
  abel

def aux_sym_6384 (X Z : Matrix (Fin g) (Fin g) ℝ) : AuxNs196 g ℝ := fromBlocks (X * Z) (-(X * Z * X)) Z (-(Z * X))
def aux_sym_3475 (j : AuxNs196 g ℝ) (v : aux_sym_8656 g r ℝ) : AuxNs196 (g + r) ℝ := aux_sym_241 0 j (-(j * v)) (-((2 : ℝ)⁻¹ • aux_sym_6869 v (j * v)))

theorem matrix_le_lem_43 (g r : ℕ) (B : ℝ) : ∃ C : ℝ, ∀ (X Z : Matrix (Fin g) (Fin g) ℝ) (v : aux_sym_8656 g r ℝ), (∀ a b, |X a b| ≤ B) →
    (∀ a b, |Z a b| ≤ B) → (∀ a b, |v a b| ≤ B) → ∀ a b, |aux_sym_3475 (aux_sym_6384 X Z) v a b| ≤ C := by
  have c0 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × aux_sym_8656 g r ℝ => aux_sym_6384 p.1 p.2.1 :=
    Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have c1 : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ × aux_sym_8656 g r ℝ =>
      aux_sym_3475 (aux_sym_6384 p.1 p.2.1) p.2.2 := by
    refine (linearMapDef_123 g r ℝ).continuous_of_finiteDimensional.comp (f := fun p : Matrix (Fin g) (Fin g) ℝ ×
      Matrix (Fin g) (Fin g) ℝ × aux_sym_8656 g r ℝ => ((0 : ℝ), aux_sym_6384 p.1 p.2.1, -(aux_sym_6384 p.1 p.2.1 * p.2.2),
        -((2 : ℝ)⁻¹ • aux_sym_6869 p.2.2 (aux_sym_6384 p.1 p.2.1 * p.2.2)))) ?_
    unfold aux_sym_6869
    fun_prop
  have k : ∀ {m n : Type}, IsCompact {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} := fun {m n} => by
    have := isCompact_univ_pi fun _ : m => isCompact_univ_pi fun _ : n => isCompact_Icc (a := -B) (b := B)
    have e : {A : Matrix m n ℝ | ∀ a b, |A a b| ≤ B} =
        (Set.univ.pi fun _ : m => Set.univ.pi fun _ : n => Set.Icc (-B) B : Set (m → n → ℝ)) :=
      Set.ext fun A => ⟨fun h a _ b _ => abs_le.1 (h a b), fun h a b => abs_le.2 (h a trivial b trivial)⟩
    rw [e]
    exact this
  obtain ⟨C, hC⟩ := (k.prod (k.prod k)).bddAbove_image
    (f := fun p => ∑ q : aux_sym_6975 (g + r) × aux_sym_6975 (g + r), |aux_sym_3475 (aux_sym_6384 p.1 p.2.1) p.2.2 q.1 q.2|)
    (continuous_finsetSum _ fun q _ => (c1.matrix_elem q.1 q.2).abs).continuousOn
  exact ⟨C, fun X Z v h1 h2 h3 a b => (Finset.single_le_sum (f := fun q : aux_sym_6975 (g + r) × aux_sym_6975 (g + r) =>
    |aux_sym_3475 (aux_sym_6384 X Z) v q.1 q.2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b))).trans
      (hC ⟨(X, Z, v), ⟨h1, h2, h3⟩, rfl⟩)⟩

theorem aux_eq_lem_7704 {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) :
    aux_sym_241 0 (aux_sym_822 (aux_sym_358 T)) (-(aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) (-(aux_sym_9323 T).map im - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) +
      aux_sym_209 (T.map im) = aux_sym_3475 (aux_sym_6384 ((aux_sym_358 T).map re) ((aux_sym_358 T).map im)⁻¹) (aux_sym_4028 T) := by
  have e1 : aux_sym_6384 ((aux_sym_358 T).map re) ((aux_sym_358 T).map im)⁻¹ = aux_sym_822 (aux_sym_358 T) + aux_sym_209 ((aux_sym_358 T).map im) := by
    simp [aux_sym_6384, aux_sym_822, aux_sym_209, fromBlocks_add]
  have e2 : aux_sym_209 ((aux_sym_358 T).map im) * aux_sym_4028 T = -fromRows ((aux_sym_5578 T).map im) 0 := by
    rw [aux_sym_209, aux_sym_4028, fromBlocks_mul_fromRows, fromRows_neg]
    simp [mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (show ((aux_sym_358 T).map im).PosDef from h.2.2).isUnit)]
  rw [aux_lem_24205 _ (h.1.map _), e1, aux_sym_3475, Matrix.add_mul, e2, aux_sym_7463, add_zero]
  refine aux_eq_lem_8458 rfl ?_ ?_
  · show _ + fromRows ((aux_sym_5578 T).map im) 0 = -(_ + -_)
    abel
  · have aux_sym_7858 : aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T + -fromRows ((aux_sym_5578 T).map im) 0) =
        aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T) - aux_sym_6869 (aux_sym_4028 T) (fromRows ((aux_sym_5578 T).map im) 0) := by
      rw [← sub_eq_add_neg]
      exact map_sub (matrixLinearMapDef_5 g r ℝ (aux_sym_4028 T)) _ _
    show _ - _ + _ = -((2 : ℝ)⁻¹ • aux_sym_6869 _ _)
    rw [aux_sym_7858, eq_of_matrix_lem_427]
    ext i j
    simp [aux_sym_9323, aux_sym_267, Matrix.mul_apply]
    ring

theorem aux_eq_lem_8070 (p q : aux_sym_8656 g r ℝ) : aux_sym_267 (aux_sym_6869 p q) = aux_sym_6869 (aux_sym_267 p) (aux_sym_267 q) := by
  have aux_sym_5952 : aux_sym_267 (J (Fin g) ℝ) = J (Fin g) ℂ := aux_sym_6333 ofRealHom
  have hs : ∀ A B : aux_sym_2832.AuxNs4330 r ℝ, aux_sym_267 (A - B) = aux_sym_267 A - aux_sym_267 B := fun A B => by ext; simp [aux_sym_267]
  simp only [aux_sym_6869, hs, aux_lem_7235, aux_sym_5952]
  rfl

theorem aux_sym_3679 (l1 : AuxNs382) (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) (𝔥 : Lie (g + r)) {T : aux_sym_3628 (g + r)} (h : aux_sym_2832.aux_sym_7570 𝔥 T) :
    aux_sym_267 (aux_sym_241 0 (aux_sym_822 (aux_sym_358 T)) (-(aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T))
      (-(aux_sym_9323 T).map im - (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T))) ∈ aux_sym_2832.aux_sym_13 𝔥 := by
  obtain ⟨a1, hp, a3⟩ := h
  have sp : aux_sym_267 (aux_sym_822 (aux_sym_358 T)) ∈ aux_sym_9520 g := aux_lem_22712 ofRealHom ((l1 g).1 (aux_sym_358 T) a1.2).2.1
  rw [(aux_sym_3185 g r T a1).2.2.1] at a3
  have aux_sym_8738 : matrixLinearMapDef_5 g r ℂ (aux_sym_267 (aux_sym_4028 T)) (aux_sym_267 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) = aux_sym_267 (aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)) :=
    (aux_eq_lem_8070 _ _).symm
  have aux_sym_7117 := aux_lem_7235 (aux_sym_822 (aux_sym_358 T)) (aux_sym_4028 T)
  generalize aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T = w at *
  generalize aux_sym_6869 (aux_sym_4028 T) w = β at *
  have aux_sym_6135 : linearMapDef_123 g r ℂ (I, aux_sym_267 (aux_sym_822 (aux_sym_358 T)), I • aux_sym_267 (aux_sym_4028 T) - aux_sym_267 w, (2 * I) • aux_sym_9323 T - (2 : ℂ)⁻¹ • aux_sym_267 β) ∈ aux_sym_2832.aux_sym_13 𝔥 := a3
  have hcj : ∀ c a b S, aux_sym_4629 (linearMapDef_123 g r ℂ (c, a, b, S)) = linearMapDef_123 g r ℂ (starRingEnd ℂ c, aux_sym_4629 a, aux_sym_4629 b, aux_sym_4629 S) :=
    (aux_decl_285 m1 𝔥 hp).conj
  have h_step_42392 : ∀ c a b S c' a' b' S', a ∈ aux_sym_9520 g → a' ∈ aux_sym_9520 g → ad (linearMapDef_123 g r ℂ (c, a, b, S)) (linearMapDef_123 g r ℂ (c', a', b', S')) =
      linearMapDef_123 g r ℂ (0, ad a a', a * b' - a' * b + c' • b - c • b', matrixLinearMapDef_5 g r ℂ b b' + (2 * c') • S - (2 * c) • S') :=
    (aux_decl_285 m1 𝔥 hp).aux_sym_1028
  have aux_sym_6438 : aux_sym_4629 _ ∈ aux_sym_2832.aux_sym_13 𝔥 := aux_le_lem_10356 𝔥 aux_sym_6135
  rw [hcj] at aux_sym_6438
  have R : linearMapDef_123 g r ℂ (0, aux_sym_267 (aux_sym_822 (aux_sym_358 T)), -aux_sym_267 w, -(2 : ℂ) • aux_sym_267 ((aux_sym_9323 T).map im) - (2 : ℂ)⁻¹ • aux_sym_267 β) ∈ aux_sym_2832.aux_sym_13 𝔥 := by
    convert (aux_sym_2832.aux_sym_13 𝔥).smul_mem (2 : ℂ)⁻¹ (add_mem aux_sym_6135 aux_sym_6438) using 1
    rw [← map_add, ← map_smul]
    refine congrArg _ (Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [aux_sym_267, aux_sym_4629] <;> ring
  have W : linearMapDef_123 g r ℂ (1, 0, aux_sym_267 (aux_sym_4028 T), aux_sym_9323 T + aux_sym_4629 (aux_sym_9323 T)) ∈ aux_sym_2832.aux_sym_13 𝔥 := by
    convert (aux_sym_2832.aux_sym_13 𝔥).smul_mem (-(2⁻¹ * I)) (sub_mem aux_sym_6135 aux_sym_6438) using 1
    rw [← map_sub, ← map_smul]
    refine congrArg _ (Prod.ext (by apply Complex.ext <;> simp; norm_num) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ext <;>
      apply Complex.ext <;> simp [aux_sym_267, aux_sym_4629] <;> ring
  have U := aux_lem_9387 𝔥 _ W _ R
  rw [h_step_42392 _ _ _ _ _ _ _ _ (zero_mem _) sp, map_neg, aux_sym_8738, ← aux_sym_7117] at U
  convert add_mem R ((aux_sym_2832.aux_sym_13 𝔥).smul_mem (4 : ℂ)⁻¹ U) using 1
  rw [← map_smul, ← map_add]
  refine (aux_eq_lem_12282 ofRealHom _ _ _ _).trans ?_
  show linearMapDef_123 g r ℂ (ofRealHom 0, aux_sym_267 (aux_sym_822 (aux_sym_358 T)), aux_sym_267 (-w), aux_sym_267 (-(aux_sym_9323 T).map im - (2 : ℝ)⁻¹ • β)) = _
  refine congrArg _ (Prod.ext (by simp) (Prod.ext (by simp [aux_eq_lem_170]) (Prod.ext ?_ ?_)))
  · ext
    simp [aux_sym_267]
  · ext
    simp [aux_sym_267]
    ring

theorem aux_sym_7869 (l1 : AuxNs382) (aux_sym_2187 : aux_sym_6390) (aux_sym_9088 : AuxNs5361) (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) (aux_sym_5558 : auxDef_2417) : auxDef_10196 := by
  refine fun g r => ⟨fun 𝔥 T₀ h₀ => ⟨aux_iff_lem_1018 l1 aux_sym_2187 aux_sym_9088 m1 aux_sym_3185 aux_sym_5558 𝔥 T₀ h₀, fun T Δ h => ?_, ?_, fun Δ => ?_⟩,
    fun c hc => ?_⟩
  · have a := shift _ (aux_lem_9387 𝔥) T Δ h
    have b := shift _ (aux_lem_9387 𝔥) (T + Δ) (-Δ) (by rw [aux_eq_lem_9090]; exact neg_mem h)
    rw [add_neg_cancel_right] at b
    exact ⟨a.1.antisymm b.1, a.2.antisymm b.2⟩
  · rw [(aux_eq_lem_8423 aux_sym_3185 h₀.1).2.1, Matrix.smul_mul, aux_eq_zero_lem_1882, smul_zero]
  · rw [(aux_eq_lem_8423 aux_sym_3185 h₀.1).2.1, Matrix.mul_assoc, (aux_eq_lem_8423 aux_sym_3185 h₀.1).1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows,
      Matrix.one_mul, Matrix.mul_one]
    module
  obtain ⟨C, hC⟩ := matrix_le_lem_43 g r (max 1 (1 / (c * c)))
  refine ⟨1 + g * (1 + g) + g + C, fun 𝔥 T hT h => ⟨_, (aux_sym_2832.aux_sym_13 𝔥).smul_mem (-I) (aux_sym_3679 l1 m1 aux_sym_3185 𝔥 h), fun i j => ?_⟩⟩
  obtain ⟨-, aux_sym_6691, -, aux_sym_9087, aux_sym_7089⟩ := hT.2.1
  obtain ⟨Z, aux_sym_7014, -, aux_sym_2634⟩ := aux_sym_9078.AuxNs20.aux_sym_1701.of_matrix_lem_149 ((aux_sym_358 T).map im) (c * c) (mul_pos hc hc) fun m => le_trans (by
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (aux_sym_6691 a) (sq_nonneg _)) hc.le) (aux_sym_9087 m)
  have k := hC ((aux_sym_358 T).map re) Z (aux_sym_4028 T) (fun a b => le_max_of_le_left ((aux_sym_7089 a b).trans (by norm_num)))
    (fun a b => le_max_of_le_right (aux_sym_2634 a b)) (fun a b => le_max_of_le_left (hT.2.2.1 a b)) i j
  rw [← inv_eq_right_inv aux_sym_7014, ← aux_eq_lem_7704 h.1] at k
  generalize aux_sym_241 0 (aux_sym_822 (aux_sym_358 T)) _ _ = E at k ⊢
  refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (le_trans (le_of_eq ?_) k))
  · have := (aux_lem_10968 hT).re
    have p : (0 : ℝ) ≤ 1 + g * (1 + g) + g := by positivity
    rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_267, this, p]
  · rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_267, aux_sym_209, add_comm]

end aux_sym_2832.aux_sym_2962
