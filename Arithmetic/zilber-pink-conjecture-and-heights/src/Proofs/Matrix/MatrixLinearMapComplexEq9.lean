import Proofs.Matrix.MatrixDetLinearMap29
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxNs31.aux_sym_1065
open Matrix Complex aux_sym_6671 aux_sym_6671.L
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_2941 aux_sym_822 aux_sym_5808 AuxNs382)
open aux_sym_2832 (aux_sym_241 aux_sym_6869 aux_sym_175 aux_sym_7739 aux_sym_7858 aux_sym_267 low aux_sym_10858 aux_sym_9323 aux_sym_358 aux_sym_4028 aux_sym_283 auxDef_11792 auxDef_12460 auxDef_13014 auxDef_11251 aux_sym_8656 AuxNs4330)
variable {n g r : ℕ}

section
variable {γ X : AuxNs196 g ℝ} (h : γ ∈ symplecticGroup (Fin g) ℝ)
include h
theorem aux_sym_7635 : γ * γ⁻¹ = 1 := mul_nonsing_inv _ (SymplecticGroup.symplectic_det h)
theorem aux_sym_4725 : γ⁻¹ * γ = 1 := nonsing_inv_mul _ (SymplecticGroup.symplectic_det h)
theorem aux_decl_336 {A B : AuxNs196 g ℝ} (e : A * γ = B * γ) : A = B := by rw [← mul_one A, ← aux_sym_7635 h, ← mul_assoc, e, mul_assoc, aux_sym_7635 h, mul_one]
theorem aux_sym_10170 : γᵀ * J (Fin g) ℝ = J (Fin g) ℝ * γ⁻¹ := aux_decl_336 h (by rw [SymplecticGroup.mem_iff'.1 h, mul_assoc, aux_sym_4725 h, mul_one])
theorem aux_sym_6436 : J (Fin g) ℝ * γ = γ⁻¹ᵀ * J (Fin g) ℝ := by
  conv_rhs => rw [← SymplecticGroup.mem_iff'.1 h, ← mul_assoc, ← mul_assoc, ← transpose_mul, aux_sym_7635 h, transpose_one, one_mul]
theorem aux_mem_lem_1544 : γ⁻¹ ∈ symplecticGroup (Fin g) ℝ := SymplecticGroup.mem_iff'.2 (by rw [← aux_sym_6436 h, mul_assoc, aux_sym_7635 h, mul_one])
theorem aux_lem_1263 (x : aux_sym_2941 X) : aux_sym_2941 (γ * X * γ⁻¹) := by
  rw [aux_sym_2941] at x ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) γ⁻¹ᵀ * x * γ⁻¹ + γ⁻¹ᵀ * Xᵀ * aux_sym_10170 h + aux_sym_6436 h * X * γ⁻¹
theorem aux_eq_lem_4350 (p q : aux_sym_8656 g r ℝ) : aux_sym_6869 (γ * p) (γ * q) = aux_sym_6869 p q := by
  have e : ∀ p q : aux_sym_8656 g r ℝ, (γ * p)ᵀ * J (Fin g) ℝ * (γ * q) = pᵀ * J (Fin g) ℝ * q := fun p q => by
    rw [transpose_mul, Matrix.mul_assoc pᵀ, aux_sym_10170 h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, aux_sym_4725 h, Matrix.one_mul,
      Matrix.mul_assoc]
  rw [aux_sym_6869, aux_sym_6869, e, e]
end
theorem aux_eq_lem_8601 {X : AuxNs196 g ℝ} (x : aux_sym_2941 X) (p q : aux_sym_8656 g r ℝ) : aux_sym_6869 p (X * q) = -(qᵀ * (J (Fin g) ℝ * X) * p) - pᵀ * (J (Fin g) ℝ * X) * q := by
  rw [aux_sym_6869, transpose_mul, Matrix.mul_assoc qᵀ, eq_neg_of_add_eq_zero_left x]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
theorem aux_eq_lem_6893 (p q : aux_sym_8656 g r ℝ) : aux_sym_6869 p (-q) = -aux_sym_6869 p q := by
  simp only [aux_sym_6869, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]; abel
theorem aux_sym_8325 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, aux_sym_822 τ * γ = γ * J (Fin g) ℝ := by
  obtain ⟨P', P, -, i', e, -⟩ := aux_lem_15494 h.2 (T := 1) (by simp)
  have i := mul_eq_one_comm.1 i'
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have t' := mul_eq_one_comm.1 t
  have x : (τ.map re)ᵀ = τ.map re := h.1.map re
  have y : (τ.map im)⁻¹ = P' * P'ᵀ := inv_eq_left_inv (by rw [e, mul_assoc, ← mul_assoc P'ᵀ, t', one_mul, i'])
  refine ⟨fromBlocks Pᵀ (τ.map re * P') 0 P', SymplecticGroup.mem_iff.2 ?_, ?_⟩
  · simp [J, fromBlocks_transpose, fromBlocks_multiply, mul_assoc, ← mul_assoc Pᵀ, i', t, x]
  · rw [aux_sym_822, y, e]
    simp [J, fromBlocks_multiply, mul_assoc, add_mul, t', i]

theorem complex_eq_lem_150 (c : ℝ) (a : AuxNs196 g ℝ) (v : aux_sym_8656 g r ℝ) (S : AuxNs4330 r ℝ) : aux_sym_267 (aux_sym_241 c a v S) = aux_sym_241 (c : ℂ) (aux_sym_267 a) (aux_sym_267 v) (aux_sym_267 S) := by
  have e : ∀ i j, ((J (Fin g) ℝ i j : ℝ) : ℂ) = J (Fin g) ℂ i j := by rintro (i | i) (j | j) <;> simp [J, one_apply, apply_ite ofReal]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (aux_sym_7858 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (aux_sym_7858 g r).surjective j <;>
    simp [aux_sym_267, aux_sym_241, aux_sym_7739, mul_apply, e, one_apply, apply_ite ofReal]
def auxDef_151 (X : AuxNs196 g ℝ) (v : aux_sym_8656 g r ℝ) (B : AuxNs4330 r ℝ) : AuxNs196 (g + r) ℝ := aux_sym_241 0 X (-(X * v)) (-((2 : ℝ) • B) - (2 : ℝ)⁻¹ • aux_sym_6869 v (X * v))
def aux_sym_8909 (v : aux_sym_8656 g r ℝ) (A : AuxNs4330 r ℝ) : AuxNs196 (g + r) ℝ := aux_sym_241 1 0 v ((2 : ℝ) • A)
def aux_sym_9032 (μ : aux_sym_3583 n ℂ) : aux_sym_3583 n ℝ := fun i => -2 * (μ i).im
def aux_sym_6817 (μ : aux_sym_3583 n ℂ) : aux_sym_3583 n ℝ := fun i => 2 * (μ i).re
theorem eq_of_complex_lem_742 (a : aux_sym_5046 n ℝ) (μ : aux_sym_3583 n ℂ) : aux_sym_9032 (a.map ofReal *ᵥ μ) = a *ᵥ aux_sym_9032 μ := by
  ext i; simp [aux_sym_9032, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem eq_of_complex_lem_739 (a : aux_sym_5046 n ℝ) (μ : aux_sym_3583 n ℂ) : aux_sym_6817 (a.map ofReal *ᵥ μ) = a *ᵥ aux_sym_6817 μ := by
  ext i; simp [aux_sym_6817, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
theorem aux_sym_8210 : aux_sym_2941 (0 : AuxNs196 g ℝ) := by simp [aux_sym_2941]

variable {ρ : aux_sym_3583 n ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ} {T : aux_sym_3628 (g + r)} {μ : aux_sym_3583 n ℂ} {p : AuxNs196 (g + r) ℝ} {a : aux_sym_5046 n ℝ}
theorem aux_iff_lem_1585 (aux_sym_1090 : auxDef_11792) (aux_sym_9823 : auxDef_11251) : aux_sym_6738 ρ T μ ↔ T ∈ aux_sym_10858 g r ∧ aux_sym_332 ρ ℝ (aux_sym_9032 μ) = auxDef_151 (aux_sym_822 (aux_sym_358 T)) (aux_sym_4028 T) ((aux_sym_9323 T).map im) ∧
    aux_sym_332 ρ ℝ (aux_sym_6817 μ) = aux_sym_8909 (aux_sym_4028 T) ((aux_sym_9323 T).map re) := and_congr_right fun h => by
  have k : ∀ x : aux_sym_3583 n ℝ, aux_sym_332 ρ ℂ (aux_sym_135 x) = aux_sym_267 (aux_sym_332 ρ ℝ x) := fun x => by
    ext; simp [aux_sym_332, aux_sym_267, aux_sym_135, Fintype.linearCombination_apply, Matrix.sum_apply]
  have e : (2 * I) • μ = aux_sym_135 (aux_sym_9032 μ) + I • aux_sym_135 (aux_sym_6817 μ) := funext fun i => Complex.ext (by simp [aux_sym_135, aux_sym_9032, aux_sym_6817]) (by simp [aux_sym_135, aux_sym_9032, aux_sym_6817])
  have f : aux_sym_2832.aux_sym_8744 T = aux_sym_267 (auxDef_151 (aux_sym_822 (aux_sym_358 T)) (aux_sym_4028 T) ((aux_sym_9323 T).map im)) + I • aux_sym_267 (aux_sym_8909 (aux_sym_4028 T) ((aux_sym_9323 T).map re)) := by
    rw [(aux_sym_9823 g r T h).2.2.1, auxDef_151, aux_sym_8909, complex_eq_lem_150, complex_eq_lem_150, ((aux_sym_1090 g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
    generalize aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T) = K
    generalize aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T = W
    congr 1
    · simp
    all_goals ext i j; refine Complex.ext ?_ ?_ <;> simp [aux_sym_267]
  rw [f, ← map_smul, e, map_add, map_smul, k, k, eq_comm]
  simp [← Matrix.ext_iff, aux_sym_267, Complex.ext_iff, forall_and]

theorem aux_sym_192 (l : AuxNs382) (aux_sym_1090 : auxDef_11792) (M2 : auxDef_12460) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251) {γ : AuxNs196 g ℝ} (s : γ ∈ symplecticGroup (Fin g) ℝ) {b : aux_sym_8656 g r ℝ}
    {c : AuxNs4330 r ℝ} (cs : c.IsSymm) (A : aux_sym_7833 ρ ℝ (aux_sym_175 γ b c) a) (h : aux_sym_6738 ρ T μ) {τ : aux_sym_3628 g} (t : τ ∈ aux_sym_5808 g) (e : aux_sym_822 τ = γ * aux_sym_822 (aux_sym_358 T) * γ⁻¹) :
    aux_sym_6738 ρ (aux_sym_283 τ (γ * aux_sym_4028 T + b) (aux_sym_9323 T + aux_sym_267 (c + (2 : ℝ)⁻¹ • aux_sym_6869 b (γ * aux_sym_4028 T)))) (a.map ofReal *ᵥ μ) := by
  obtain ⟨m, x, y⟩ := (aux_iff_lem_1585 aux_sym_1090 aux_sym_9823).1 h
  obtain ⟨m', p1, p2, aux_sym_838, -⟩ := (aux_sym_7414 g r).2.1 τ t (γ * aux_sym_4028 T + b) _ (((aux_sym_7414 g r).1 T m).2.1.add
    ((cs.add (((aux_sym_1090 g r).1 ℝ 0 0 0 0 0 b (γ * aux_sym_4028 T) 0 0).2.2.2.1.smul (2 : ℝ)⁻¹)).map ofReal))
  have k := (((M2 g r).1 ℝ).2.2 γ s b c).2.2
  have w : γ * (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T) = aux_sym_822 τ * (γ * aux_sym_4028 T) := by
    rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γ⁻¹, aux_sym_4725 s, Matrix.one_mul]
  refine (aux_iff_lem_1585 aux_sym_1090 aux_sym_9823).2 ⟨m', aux_decl_336 A.1 ?_, aux_decl_336 A.1 ?_⟩
  · erw [p1, p2, aux_sym_838]
    rw [eq_of_complex_lem_742, A.2.2, x, auxDef_151, k _ _ _ _ ((l g).1 (aux_sym_358 T) m.2).2.1, auxDef_151, ← e, ← aux_eq_lem_4350 s (aux_sym_4028 T), Matrix.mul_neg, w, aux_eq_lem_6893]
    congr 2
    · rw [Matrix.mul_add]; module
    · rw [show (aux_sym_9323 T + (c + (2 : ℝ)⁻¹ • aux_sym_6869 b (γ * aux_sym_4028 T)).map ofReal).map im = (aux_sym_9323 T).map im from by ext; simp [-ofReal_add]]
      simp only [aux_eq_lem_8601 ((l g).1 _ t).2.1]
      simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
      module
  · erw [p2, aux_sym_838]
    rw [eq_of_complex_lem_739, A.2.2, y, aux_sym_8909, k _ _ _ _ aux_sym_8210, aux_sym_8909]
    congr 2
    · simp
    · simp
    · rw [show (aux_sym_9323 T + (c + (2 : ℝ)⁻¹ • aux_sym_6869 b (γ * aux_sym_4028 T)).map ofReal).map re = (aux_sym_9323 T).map re + (c + (2 : ℝ)⁻¹ • aux_sym_6869 b (γ * aux_sym_4028 T)) from by
        ext; simp [-ofReal_add], show aux_sym_6869 b (γ * 0 * γ⁻¹ * b) = 0 by simp [aux_sym_6869]]
      module

theorem aux_lem_14926 (l : AuxNs382) (aux_sym_1090 : auxDef_11792) (M2 : auxDef_12460) (aux_sym_7414 : auxDef_13014) (aux_sym_9823 : auxDef_11251)
    (ce : ∀ g (X : AuxNs196 g ℝ), X * X = -1 → (-(J (Fin g) ℝ * X)).PosDef → ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = X) (aux_sym_10091 : aux_sym_8415) (aux_sym_8060 : auxDef_2992) : auxDef_13247 := by
  intro n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨inj, aux_sym_4391, aux_sym_1028, -, -, g2⟩ := aux_sym_10091 n g r 𝔲 D ρ P ℝ
  have aux_sym_3558 := (aux_sym_8060 n g r 𝔲 D ρ T₀ μ₀ P h₀).2
  have keep : ∀ p a, aux_sym_7833 ρ ℝ p a → ∀ μ ∈ aux_sym_94 D μ₀, a.map ofReal *ᵥ μ ∈ aux_sym_94 D μ₀ := fun p a A μ m => by
    obtain ⟨γ, s, b, c, cs, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
    obtain ⟨T, h⟩ := (aux_sym_3558 μ).1 m
    obtain ⟨aux_sym_1323, -, aux_sym_1492, -⟩ := (l g).1 (aux_sym_358 T) h.1.2
    obtain ⟨τ, t, e⟩ := ce g (γ * aux_sym_822 (aux_sym_358 T) * γ⁻¹) (by
      linear_combination (norm := noncomm_ring) γ * aux_sym_822 (aux_sym_358 T) * aux_sym_4725 s * aux_sym_822 (aux_sym_358 T) * γ⁻¹ + γ * aux_sym_1323 * γ⁻¹ - aux_sym_7635 s) (by
      have := aux_sym_1492.conjTranspose_mul_mul_same (B := γ⁻¹) (mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ (aux_sym_4725 s)))
      rwa [conjTranspose_eq_transpose_of_trivial, aux_sym_9078.aux_sym_9137, mul_neg, neg_mul, ← mul_assoc, ← aux_sym_6436 s, mul_assoc (J _ _), mul_assoc (J _ _)] at this)
    exact (aux_sym_3558 _).2 ⟨_, aux_sym_192 l aux_sym_1090 M2 aux_sym_7414 aux_sym_9823 s cs A h t e⟩
  have aux_sym_5807 : ∀ T μ, aux_sym_6738 ρ T μ → aux_sym_332 ρ ℝ (ad D.L ℝ (aux_sym_6817 μ) *ᵥ aux_sym_9032 μ) = aux_sym_241 0 0 0 ((4 : ℝ) • (aux_sym_9323 T).map im) := fun T μ h => by
    obtain ⟨m, x, y⟩ := (aux_iff_lem_1585 aux_sym_1090 aux_sym_9823).1 h
    rw [aux_sym_1028, x, y, auxDef_151, aux_sym_8909, ((aux_sym_1090 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 aux_sym_8210 ((l g).1 (aux_sym_358 T) m.2).2.1, aux_eq_lem_6893]
    congr 1
    · simp
    · simp
    · module
  refine ⟨fun p a A => ?_, fun T μ h e => ?_, fun a A T μ T' h h' => ?_⟩
  · have u : IsUnit a := mulVec_injective_iff_isUnit.1 fun x y e => inj (by
      rw [← one_mul (aux_sym_332 ρ ℝ x), ← aux_sym_4725 A.1, mul_assoc, ← A.2.2, show a *ᵥ x = a *ᵥ y from e, A.2.2, ← mul_assoc, aux_sym_4725 A.1, one_mul])
    have d := (isUnit_iff_isUnit_det a).1 u
    refine ⟨d.ne_zero, fun x => mulVec_injective (funext fun y => inj (aux_decl_336 A.1 ?_)), fun x m => inj (aux_decl_336 A.1 ?_),
      (Set.image_subset_iff.2 (keep p a A)).antisymm fun μ m => ⟨_, keep p⁻¹ a⁻¹ ⟨aux_mem_lem_1544 A.1, fun j => ?_, fun x => aux_decl_336 A.1 ?_⟩ μ m, ?_⟩⟩
    · rw [← mulVec_mulVec, ← mulVec_mulVec, A.2.2, aux_sym_1028, aux_sym_1028]
      linear_combination (norm := noncomm_ring) aux_sym_332 ρ ℝ (a *ᵥ y) * A.2.2 x + A.2.2 y * aux_sym_332 ρ ℝ x - aux_sym_332 ρ ℝ (a *ᵥ x) * A.2.2 y - A.2.2 x * aux_sym_332 ρ ℝ y
    · obtain ⟨S, e⟩ := (g2 x).1 m
      obtain ⟨γ, s, b, c, -, rfl⟩ := (((M2 g r).1 ℝ).1 p).1 ⟨A.1, A.2.1⟩
      rw [A.2.2, e, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ aux_sym_8210]
      simp [aux_sym_6869]
    · conv_lhs => rw [← A.2.1 j, mulVec_mulVec, aux_sym_4725 A.1, one_mulVec]
    · have := A.2.2 (a⁻¹ *ᵥ x)
      rw [mulVec_mulVec, mul_nonsing_inv a d, one_mulVec] at this
      rw [mul_assoc, aux_sym_4725 A.1, mul_one, mul_assoc, this, ← mul_assoc, aux_sym_4725 A.1, one_mul]
    · show ofRealHom.mapMatrix a *ᵥ ofRealHom.mapMatrix a⁻¹ *ᵥ μ = μ
      rw [mulVec_mulVec, ← map_mul, mul_nonsing_inv a d, map_one, one_mulVec]
  · obtain ⟨α, s, f⟩ := aux_sym_8325 (τ := aux_sym_358 T) h.1.2
    obtain ⟨β, s', f'⟩ := aux_sym_8325 (τ := aux_sym_358 T₀) h₀.1.2
    obtain ⟨γ, s, f⟩ : ∃ γ ∈ symplecticGroup (Fin g) ℝ, aux_sym_822 (aux_sym_358 T₀) = γ * aux_sym_822 (aux_sym_358 T) * γ⁻¹ :=
      have k := mul_mem s' (aux_mem_lem_1544 s)
      ⟨_, k, aux_decl_336 k (by
        rw [mul_assoc _ _ (β * α⁻¹), aux_sym_4725 k, mul_one, ← mul_assoc, f']
        exact aux_decl_336 s (by rw [mul_assoc, aux_sym_4725 s, mul_one, mul_assoc, f, mul_assoc, ← mul_assoc α⁻¹, aux_sym_4725 s, one_mul]))⟩
    have bs := fun p q : aux_sym_8656 g r ℝ => ((aux_sym_1090 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1
    obtain ⟨b, aux_sym_8738⟩ : ∃ b, γ * aux_sym_4028 T + b = aux_sym_4028 T₀ := ⟨_, add_sub_cancel _ _⟩
    obtain ⟨c, cs, aux_sym_4538⟩ : ∃ c : AuxNs4330 r ℝ, c.IsSymm ∧ aux_sym_9323 T + aux_sym_267 (c + (2 : ℝ)⁻¹ • aux_sym_6869 b (γ * aux_sym_4028 T)) = aux_sym_9323 T₀ :=
      ⟨(aux_sym_9323 T₀ - aux_sym_9323 T).map re - _, ((((aux_sym_7414 g r).1 _ h₀.1).2.1.sub ((aux_sym_7414 g r).1 _ h.1).2.1).map re).sub ((bs _ _).smul _), by
        rw [sub_add_cancel]
        exact Matrix.ext fun i j => Complex.ext (by simp [aux_sym_267]) (by simpa [aux_sym_267] using congrFun₂ e i j)⟩
    have k : ∀ x, ∃ y, aux_sym_332 ρ ℝ y * aux_sym_175 γ b c = aux_sym_175 γ b c * aux_sym_332 ρ ℝ x := fun x => by
      obtain ⟨t, X, v, S, a, a', q⟩ := (aux_sym_4391 _).1 ⟨x, rfl⟩
      rw [q, (((M2 g r).1 ℝ).2.2 γ s b c).2.2 _ _ _ _ a]
      exact ((aux_sym_4391 _).2 ⟨_, _, _, _, aux_lem_1263 s a, ((a'.add (bs _ _)).sub ((bs _ _).smul _)).add (cs.smul _), rfl⟩).imp fun _ z => by rw [z]
    choose y hy using fun i => k (Pi.single i 1)
    have q := (((M2 g r).1 ℝ).1 _).2 ⟨γ, s, b, c, cs, rfl⟩
    have A : aux_sym_7833 ρ ℝ (aux_sym_175 γ b c) (of y)ᵀ := ⟨q.1, q.2, fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      rw [show (of y)ᵀ *ᵥ x = ∑ i, x i • y i from by ext; simp [mulVec, dotProduct, mul_comm]]
      simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hy]⟩
    have := aux_sym_192 l aux_sym_1090 M2 aux_sym_7414 aux_sym_9823 s cs A h h₀.1.2 f
    erw [aux_sym_8738, aux_sym_4538, ((aux_sym_7414 g r).1 _ h₀.1).1] at this
    exact ⟨_, _, A, (aux_sym_10091 n g r 𝔲 D ρ P ℂ).1 (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (this.2.symm.trans h₀.2))⟩
  · have e := aux_sym_5807 _ _ h'
    rw [eq_of_complex_lem_742, eq_of_complex_lem_739, mulVec_mulVec, ← A.2.1, ← mulVec_mulVec, A.2.2.1 _ ((g2 _).2 ⟨_, aux_sym_5807 _ _ h⟩), aux_sym_5807 _ _ h] at e
    exact smul_right_injective _ four_ne_zero (((aux_sym_1090 g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.1.1 e).2.2.2.symm

end AuxNs1671.AuxNs31.aux_sym_1065
