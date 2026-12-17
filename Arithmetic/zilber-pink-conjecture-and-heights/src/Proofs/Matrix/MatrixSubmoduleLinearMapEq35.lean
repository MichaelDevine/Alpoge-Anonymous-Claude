import Proofs.Matrix.MatrixSubmoduleLinearMapEq38

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxNs1671.S
open Matrix Complex aux_sym_6671 aux_sym_6671.L Set
open aux_sym_2832 (aux_sym_267)
variable {n m k : ℕ} {D : aux_sym_2482 n} {y y₀ v : aux_sym_3583 n ℝ} {s u ξ ν μ : aux_sym_3583 n ℂ}

theorem aux_decl_946 {M N : aux_sym_5046 n ℝ} (h : ∀ u ∈ G D ℝ k, M *ᵥ u = N *ᵥ u) (q : u ∈ G D ℂ k) : aux_sym_267 M *ᵥ u = aux_sym_267 N *ᵥ u := by
  rw [eq_of_complex_lem_1115 u, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, eq_of_matrix_lem_338, eq_of_matrix_lem_338, eq_of_matrix_lem_338, eq_of_matrix_lem_338, h _ (mem_of_linear_map_complex_lem_5 _ q), h _ (mem_of_linear_map_complex_lem_5 _ q)]
theorem aux_lem_11381 (h : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ u = 0) : u = 0 := by rw [eq_of_complex_lem_1115 u, h, h, aux_eq_zero_lem_118]; simp
theorem complex_eq_lem_38 (q : u ∈ G D ℂ k) : ad D.L ℂ (m₀ D y) *ᵥ u = -I • ad D.L ℂ (aux_sym_135 y) *ᵥ u - ((2 : ℂ)⁻¹ * k) • u := by
  rw [m₀, aux_sym_6328, aux_sym_8511, aux_sym_8511, sub_mulVec, smul_mulVec, smul_mulVec, ← W, aux_iff_lem_718.1 q, smul_smul]
theorem aux_sym_8100 {x : aux_sym_3583 n ℂ} (h : x ∈ G D ℂ 0) (e : ad D.L ℂ x *ᵥ ξ = -ξ) : ad D.L ℂ x *ᵥ AuxNs49 D ℂ *ᵥ ξ = -(AuxNs49 D ℂ *ᵥ ξ) ∧
    ad D.L ℂ x *ᵥ aux_sym_918 D ℂ *ᵥ ξ = -(aux_sym_918 D ℂ *ᵥ ξ) := by
  have := aux_sym_2134 (D := D) x ξ
  simp only [e, aux_eq_zero_lem_1977 h, aux_eq_zero_lem_1359, zero_mulVec, add_zero, mulVec_neg] at this
  exact ⟨this.1.symm, this.2.1.symm⟩
theorem complex_eq_zero_lem_57 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ξ = -ξ) :
    ad D.L ℂ ξ * complexDef_523 (ad D.L ℂ μ) = 0 ∧ ad D.L ℂ ξ ^ 3 = 0 :=
  (aux_decl_171 c (by rw [← aux_eq_lem_5927, e, aux_eq_lem_14178])).imp_right And.right
theorem aux_sym_1954 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ν = ν) : complexDef_523 (ad D.L ℂ μ) * ad D.L ℂ ν = 0 := by
  have k := aux_eq_lem_5927 (L := D.L) μ ν
  rw [e] at k
  have := (aux_decl_171 (H := -ad D.L ℂ μ) (W := ad D.L ℂ ν) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.1
  rwa [complexDef_267, neg_mul_neg, neg_add_eq_sub] at this
theorem eq_of_complex_lem_1050 (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : aux_sym_10576 D.L (e2 D s * e2 D (aux_sym_135 v)) ∧
    e2 D s * e2 D (aux_sym_135 v) * (e2 D (-aux_sym_135 v) * e2 D (-s)) = 1 ∧ aux_sym_6220 D y v s = (e2 D s * e2 D (aux_sym_135 v)) *ᵥ m₀ D y :=
  have a := eq_of_complex_lem_516 (aux_lem_14463 hs)
  have b := eq_of_complex_lem_516 (aux_lem_14463 (AuxNs378 aux_sym_6589))
  ⟨a.1.mul b.1, by rw [mul_assoc, ← mul_assoc (e2 D (aux_sym_135 v)), b.2, one_mul, a.2], by rw [complex_eq_lem_252, complex_eq_lem_667 hs, mulVec_mulVec]⟩
section
variable (h : AuxNs94 D y)
include h
theorem complex_mem_lem_31 : m₀ D y ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (AuxNs378 (k := 0) h.1)) (Submodule.smul_mem _ _ aux_sym_6643)
theorem aux_sym_173 (q : u ∈ G D ℂ 1) : ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ (m₀ D y) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  have := aux_decl_946 (M := ad D.L ℝ y * ad D.L ℝ y) (N := (-4⁻¹ : ℝ) • 1) (fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two] at this
    rw [smul_mulVec, one_mulVec]; linear_combination (norm := module) (4⁻¹ : ℝ) • this) q
  rw [aux_lem_7235, complex_eq_lem_657, ← mulVec_mulVec, show aux_sym_267 ((-4⁻¹ : ℝ) • 1 : aux_sym_5046 n ℝ) = (-4⁻¹ : ℂ) • 1 by
    ext i j; by_cases e : i = j <;> simp [aux_sym_267, e], smul_mulVec, one_mulVec] at this
  rw [complex_eq_lem_38 (aux_sym_4026 (complex_mem_lem_31 h) q), complex_eq_lem_38 q, mulVec_sub, mulVec_smul, mulVec_smul, this]
  match_scalars <;> ring_nf
  rw [I_sq]; norm_num
theorem aux_decl_363 (q : u ∈ G D ℂ 2) : ad D.L ℂ (m₀ D y) *ᵥ u = -u := by rw [complex_eq_lem_38 q, aux_eq_lem_7754 (aux_sym_9502 h) _ q, complex_eq_zero_lem_59 h]; simp
theorem complex_eq_lem_536 : ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) = ad D.L ℂ (m₀ D y) := aux_eq_lem_4159 fun u => by
  have a := AuxNs378 (k := 0) h.1
  have := aux_decl_946 (M := ad D.L ℝ y * (ad D.L ℝ y * ad D.L ℝ y)) (N := ad D.L ℝ (-y)) (fun v m => by
    rw [← pow_three, (h.2.1 v m).1, aux_eq_lem_14178, neg_mulVec]) (aux_lem_419 u)
  rw [aux_lem_7235, aux_lem_7235, complex_eq_lem_657, complex_eq_lem_657, aux_eq_lem_11338, aux_eq_lem_14178, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [← aux_decl_456 (D := D) u]
  simp only [← mulVec_mulVec, mulVec_add, aux_sym_173 h (aux_sym_341 u), aux_decl_363 h (aux_sym_1112 u), mulVec_neg, neg_neg, complex_eq_lem_38 (aux_lem_419 u), complex_eq_lem_38 (aux_sym_4026 a (aux_lem_419 u)),
    complex_eq_lem_38 (aux_sym_4026 a (aux_sym_4026 a (aux_lem_419 u))), mulVec_smul, this, Nat.cast_zero, mul_zero, zero_smul, sub_zero]
  match_scalars <;> simp
theorem complex_eq_lem_412 (q : u ∈ G D ℂ 1) : complexDef_523 (ad D.L ℂ (m₀ D y)) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  rw [complexDef_523, smul_mulVec, sub_mulVec, ← mulVec_mulVec, aux_sym_173 h q]; module
theorem aux_sym_1548 (q : v ∈ G D ℝ 1) : ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ aux_sym_135 v) = v := by
  rw [complex_eq_lem_38 (AuxNs378 q), complex_eq_lem_673]; funext i; simp [aux_sym_135]
end
theorem aux_sym_1134 (h : μ ∈ aux_sym_8060 D) : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ := by
  obtain ⟨y, v, s, h, aux_sym_6589, hs, rfl⟩ := h
  obtain ⟨a, b, c⟩ := eq_of_complex_lem_1050 (y := y) aux_sym_6589 hs
  have b' := mul_eq_one_comm.1 b
  have := complex_eq_lem_536 h
  rw [← aux_sym_6220, c, a.aux_eq_lem_13733 b]
  generalize e2 D s * e2 D (aux_sym_135 v) = g, e2 D (-aux_sym_135 v) * e2 D (-s) = g', ad D.L ℂ (m₀ D y) = M at *
  linear_combination (norm := noncomm_ring) g * this * g' + g * M * b' * M * g' * g * M * g' + g * M * M * b' * M * g'
def aux_sym_1065 (D : aux_sym_2482 n) (μ₀ ξ μ : aux_sym_3583 n ℂ) : Prop := ad D.L ℂ μ *ᵥ (μ - (μ₀ + ξ)) = μ - (μ₀ + ξ)
theorem aux_sym_1065.map {μ₀ : aux_sym_3583 n ℂ} {g : aux_sym_5046 n ℂ} (t : aux_sym_1065 D μ₀ ξ μ) (a : aux_sym_10576 D.L g) : aux_sym_1065 D (g *ᵥ μ₀) (g *ᵥ ξ) (g *ᵥ μ) := by
  rw [aux_sym_1065, ← mulVec_add, ← mulVec_sub, ← a.aux_sym_1028, t]
section
variable (h₀ : AuxNs94 D y₀) (h : AuxNs94 D y) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (t : aux_sym_1065 D (m₀ D y₀) ξ (m₀ D y))
include h₀ h x0 e t
theorem AuxNs475 (q : u ∈ G D ℂ 1) : ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) ∈ G D ℂ 1 ∧
    ad D.L ℂ (m₀ D y₀) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = -(ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ)) ∧
    ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = ad D.L ℂ (m₀ D y) *ᵥ u := by
  have a := congrArg (· *ᵥ u) (complex_eq_zero_lem_57 (complex_eq_lem_536 h₀) e).1
  have b := congrArg (· *ᵥ u) (aux_sym_1954 (complex_eq_lem_536 h) t)
  have k := add_mem (complex_mem_lem_31 h₀) x0
  simp only [← mulVec_mulVec, complex_eq_lem_412 h₀ q, complex_eq_lem_412 h (aux_sym_4026 (sub_mem (complex_mem_lem_31 h) k) q), mulVec_neg, zero_mulVec, neg_eq_zero] at a b
  rw [aux_sym_6328, sub_mulVec, mulVec_sub, aux_sym_173 h q, sub_eq_zero] at b
  rw [aux_eq_lem_10312 u, mulVec_neg, mulVec_neg, ← b, neg_neg, neg_neg]
  exact ⟨neg_mem (aux_sym_4026 k q), by rw [aux_sym_5935, add_mulVec, mulVec_add, aux_sym_173 h₀ q, aux_sym_211 _ ξ, e, a, aux_eq_lem_14178, neg_mulVec]; abel, rfl⟩
theorem complex_aux_4 {χ : aux_sym_3583 n ℝ} (p₀ : aux_sym_7951 D y₀ χ) (p : aux_sym_7951 D y χ) (q : u ∈ G D ℂ 1) (f : ad D.L ℂ (m₀ D y₀) *ᵥ u = -u) :
    ad D.L ℂ (aux_sym_135 (((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ u))) *ᵥ (m₀ D y₀ + ξ) = u := by
  have aux_sym_6589 := mem_of_linear_map_complex_lem_5 ((-2 : ℝ) • reLm) (aux_sym_4026 (complex_mem_lem_31 h) q)
  have r := aux_sym_1548 h aux_sym_6589
  obtain ⟨a, b, c⟩ := AuxNs475 h₀ h x0 e t (AuxNs378 aux_sym_6589)
  rw [← c] at r
  generalize ad D.L ℂ (aux_sym_135 _) *ᵥ (m₀ D y₀ + ξ) = u' at a b r ⊢
  have d := sub_mem a q
  have d' := aux_sym_4026 (complex_mem_lem_31 h) d
  have z : ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = 0 := by
    have e1 := aux_sym_173 h d
    have e2 : reLm ∘ (ad D.L ℂ (m₀ D y) *ᵥ (u' - u)) = 0 := funext fun i => by
      simpa [mulVec_sub, sub_eq_zero] using congrFun r i
    generalize ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = x at *
    have aux_sym_7858 := aux_sym_1548 h (mem_of_linear_map_complex_lem_5 imLm d')
    rw [eq_of_complex_lem_1115 x, e2, aux_eq_zero_lem_118, zero_add] at e1 ⊢
    rw [mulVec_smul, ← smul_neg, smul_right_inj I_ne_zero] at e1
    rw [e1] at aux_sym_7858
    rw [show imLm ∘ x = 0 from funext fun i => by have := congrFun aux_sym_7858 i; simp [aux_sym_135] at this ⊢; linarith, aux_eq_zero_lem_118, smul_zero]
  have z' : ad D.L ℂ (m₀ D y₀) *ᵥ (u' - u) = -(u' - u) := by rw [mulVec_sub, b, f]; abel
  rw [complex_eq_lem_38 d] at z z'
  have aux_sym_619 : aux_sym_267 (ad D.L ℝ y₀ + ad D.L ℝ y) *ᵥ (u' - u) = 0 := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    rw [← aux_sym_5935, complex_eq_lem_657, show aux_sym_135 (y₀ + y) = aux_sym_135 y₀ + aux_sym_135 y from map_add (linearMapComplexDef_12 n) _ _, aux_sym_5935, add_mulVec]
    linear_combination (norm := module) z + z')
  refine sub_eq_zero.1 (aux_lem_11381 fun φ => by_contra fun c => (add_pos (p₀ _ (mem_of_linear_map_complex_lem_5 φ d) c) (p _ (mem_of_linear_map_complex_lem_5 φ d) c)).ne' ?_)
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, ← eq_of_matrix_linear_map_lem_6 φ (_ + _), aux_sym_619, show φ ∘ (0 : aux_sym_3583 n ℂ) = 0 from funext fun _ => φ.map_zero]
  simp
theorem aux_sym_1183 (aux_sym_6589 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (f : ad D.L ℂ (aux_sym_135 v) *ᵥ (m₀ D y₀ + ξ) = u) :
    aux_sym_1065 D (m₀ D y₀) (ξ + u + (s + (2 : ℂ)⁻¹ • ad D.L ℂ (aux_sym_135 v) *ᵥ u)) (aux_sym_6220 D y v s) := by
  obtain ⟨a, -, c⟩ := eq_of_complex_lem_1050 (y := y) aux_sym_6589 hs
  have q := f ▸ (AuxNs475 h₀ h x0 e t (AuxNs378 aux_sym_6589)).1
  have z : aux_sym_8248 D ℂ ξ = 0 := by rw [← neg_neg ξ, ← e, ← mulVec_neg, aux_eq_zero_lem_352]
  have := t.map a
  rw [aux_sym_1065, ← c, ← mulVec_add] at this
  rw [aux_sym_1065, show m₀ D y₀ + (ξ + u + _) = (e2 D s * e2 D (aux_sym_135 v)) *ᵥ (m₀ D y₀ + ξ) from ?_, this]
  simp only [complex_eq_lem_667 hs, ← mulVec_mulVec]
  simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, f, mulVec_add (ad D.L ℂ s), mulVec_smul, aux_sym_2068 hs q,
    aux_sym_6960 hs (aux_sym_2047 (AuxNs378 aux_sym_6589) q), aux_eq_lem_10312 s ξ, aux_eq_lem_10312 s (m₀ D y₀), aux_decl_363 h₀ hs, aux_eq_lem_7754 (aux_sym_9502 h) ξ hs, z]
  module
end
end AuxNs1671.S
