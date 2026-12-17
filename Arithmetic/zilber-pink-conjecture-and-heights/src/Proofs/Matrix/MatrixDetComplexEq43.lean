import Proofs.Matrix.MatrixDetSubalgebra2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.MatrixDetNs35
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 aux_sym_2281.B aux_sym_6671.N.MatrixDetNs5
variable {D : AuxStruct54}

theorem eq_of_complex_lem_417 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) {ξ : aux_sym_3583 D.n ℂ} (e : D.pm y *ᵥ ξ = ξ) :
    D.e2 ξ * D.pm y = D.pm y ∧ D.e2 ξ *ᵥ aux_sym_135 y = aux_sym_135 y + I • ξ := by
  have a : ad D.L ℂ ξ * D.pm y = 0 := complex_eq_zero_lem_38 (aux_sym_8728 h) e
  have b : ad D.L ℂ ξ *ᵥ aux_sym_135 y = I • ξ := by rw [aux_eq_lem_10312, aux_eq_lem_7965 (aux_sym_8728 h) e, neg_smul, neg_neg]
  constructor
  · rw [e2, add_mul, add_mul, one_mul, smul_mul_assoc, pow_two, mul_assoc, a, mul_zero, smul_zero, add_zero, add_zero]
  · rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, aux_sym_6513, smul_zero,
      smul_zero, add_zero]

variable (y₀ y₁ : aux_sym_3583 D.n ℝ)
def aux_sym_260 (g : aux_sym_5046 D.n ℂ) : aux_sym_5046 D.n ℂ := (aux_sym_9261 D.L ℂ)⁻¹ * gᵀ * aux_sym_9261 D.L ℂ
def M (g : aux_sym_5046 D.n ℂ) : aux_sym_5046 D.n ℂ := D.pm y₁ * aux_sym_260 g * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)
def Φ (g : aux_sym_5046 D.n ℂ) : aux_sym_3583 D.n ℂ := I • ((M y₀ y₁ g)⁻¹ *ᵥ ((D.pm y₁ * aux_sym_260 g) *ᵥ aux_sym_135 y₀))
theorem aux_sym_5736 : (aux_sym_9261 D.L ℂ)⁻¹ * aux_sym_9261 D.L ℂ = 1 := nonsing_inv_mul _ (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit
theorem aux_decl_69 : aux_sym_260 (1 : aux_sym_5046 D.n ℂ) = 1 := by rw [aux_sym_260, transpose_one, mul_one, aux_sym_5736]
theorem aux_sym_231 {g : aux_sym_5046 D.n ℂ} (a : AuxNs120 D g) : g * aux_sym_260 g = 1 := mul_eq_one_comm.1 (by
  rw [aux_sym_260, mul_assoc, mul_assoc, ← mul_assoc gᵀ, aux_eq_lem_10492 a, aux_sym_5736])
theorem ht (t : ℂ) (Z : aux_sym_3583 D.n ℂ) : aux_sym_260 (1 + t • ad D.L ℂ Z) = 1 - t • ad D.L ℂ Z := by
  rw [aux_sym_260, transpose_add, transpose_one, transpose_smul, mul_assoc, add_mul, one_mul, smul_mul_assoc,
    eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 Z), mul_add, mul_smul_comm, mul_neg, ← mul_assoc, aux_sym_5736, one_mul, smul_neg,
    sub_eq_add_neg]
theorem aux_sym_9766 (x : aux_sym_6047 D.n) : aux_sym_5904 (subalgebraComplexAnalyticDef_2 x) fun g : aux_sym_6047 D.n => D.pm y₁ * aux_sym_260 g :=
  (aux_sym_5904.const _).mul (((aux_sym_5904.const _).mul (aux_sym_5904.aux_sym_79 (A := fun g : aux_sym_6047 D.n => g) fun i j =>
    aux_sym_2281.IntegralMatrixNs.aux_sym_6188 (Φ := fun g : aux_sym_6047 D.n => g) analyticAt_id i j)).mul (aux_sym_5904.const _))
theorem aux_sym_2996 (x : aux_sym_6047 D.n) : aux_sym_5904 (subalgebraComplexAnalyticDef_2 x) fun g : aux_sym_6047 D.n => M y₀ y₁ g := ((aux_sym_9766 y₁ x).mul (aux_sym_5904.const _)).add (aux_sym_5904.const _)
variable {y₀ y₁}
theorem aux_sym_5446 {x : aux_sym_6047 D.n} (d : (M y₀ y₁ x).det ≠ 0) : aux_sym_5904 (subalgebraComplexAnalyticDef_2 x) fun g : aux_sym_6047 D.n => (M y₀ y₁ g)⁻¹ :=
  fun i j => aux_sym_2281.IntegralMatrixNs.analytic_of_det_lem (F := fun g : aux_sym_6047 D.n => M y₀ y₁ g) (aux_sym_2996 y₀ y₁ x) d i j
theorem aux_sym_1240 {x : aux_sym_6047 D.n} (d : (M y₀ y₁ x).det ≠ 0) : AnalyticAt ℂ (E := aux_sym_6047 D.n) (Φ y₀ y₁) x :=
  complex_analytic_iff_lem_4.1 (((aux_sym_5446 d).aux_sym_192 ((aux_sym_9766 y₁ x).aux_sym_192 (aux_sym_9621.const _))).smul I)

variable (h₀ : y₀ ∈ D.X)
include h₀
theorem aux_sym_1090 : M y₀ y₀ 1 = 1 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := aux_eq_lem_10830 (aux_sym_8728 h₀)
  rw [M, aux_decl_69]
  linear_combination (norm := noncomm_ring) s₀ + s₀
theorem complex_eq_zero_lem_35 (t : ℂ) (Z : aux_sym_3583 D.n ℂ) :
    Φ y₀ y₀ (1 + t • ad D.L ℂ Z) = 0 + t • (M y₀ y₀ (1 + t • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z := by
  have p : D.pm y₀ * ad D.L ℂ (aux_sym_135 y₀) = -I • D.pm y₀ := aux_eq_lem_11842 (aux_sym_8728 h₀)
  have p' : D.pm y₀ *ᵥ aux_sym_135 y₀ = 0 := aux_eq_zero_lem_293 (aux_sym_6513 _)
  have := I_mul_I
  rw [Φ, ht, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, aux_eq_lem_10312 Z, mulVec_sub, p', mulVec_smul, mulVec_neg,
    mulVec_mulVec Z, p, smul_mulVec, zero_sub, smul_neg, neg_neg, mulVec_smul, mulVec_smul]
  match_scalars
  grind
theorem aux_sym_10781 (Z : aux_sym_3583 D.n ℂ) : fderiv ℂ (E := aux_sym_6047 D.n) (Φ y₀ y₀) (1 : aux_sym_5046 D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z := by
  have d : (M y₀ y₀ 1).det ≠ 0 := by rw [aux_sym_1090 h₀, det_one]; exact one_ne_zero
  have l : ∀ A B : aux_sym_6047 D.n, (M y₀ y₀ A).det ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ => (M y₀ y₀ (A + t • B))⁻¹ *ᵥ D.pm y₀ *ᵥ Z) 0 := fun A B d =>
    DifferentiableAt.comp 0 (g := fun g : aux_sym_6047 D.n => (M y₀ y₀ g)⁻¹ *ᵥ D.pm y₀ *ᵥ Z) (f := fun t : ℂ => A + t • B) (by
      rw [zero_smul, add_zero]
      exact (complex_analytic_iff_lem_4.1 ((aux_sym_5446 d).aux_sym_192 (aux_sym_9621.const _))).differentiableAt) (by fun_prop)
  refine (aux_decl_204 (aux_sym_1240 d).differentiableAt (l (1 : aux_sym_5046 D.n ℂ) (ad D.L ℂ Z) d) fun t => complex_eq_zero_lem_35 h₀ t Z).trans ?_
  change (M y₀ y₀ (1 + (0 : ℂ) • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z = _
  rw [zero_smul, add_zero, aux_sym_1090 h₀, inv_one, one_mulVec]
theorem aux_sym_110 (h₁ : y₁ ∈ D.X) {g : aux_sym_5046 D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) :
    D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g ∧ D.pm y₁ *ᵥ aux_sym_260 g *ᵥ (aux_sym_135 y₀ + I • Φ y₀ y₁ g) = 0 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := aux_eq_lem_10830 (aux_sym_8728 h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := aux_eq_lem_10830 (aux_sym_8728 h₁)
  have e : M y₀ y₁ g *ᵥ Φ y₀ y₁ g = I • D.pm y₁ *ᵥ aux_sym_260 g *ᵥ aux_sym_135 y₀ := by
    rw [Φ, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, mulVec_mulVec]
  have c : M y₀ y₁ g * D.pm y₀ = D.pm y₁ * M y₀ y₁ g := by
    rw [M]
    linear_combination (norm := noncomm_ring) (D.pm y₁ * aux_sym_260 g - (1 - D.pm y₁)) * s₀ - s₁ * (aux_sym_260 g * D.pm y₀ - (1 - D.pm y₀))
  have a : D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d (by
    rw [mulVec_sub, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, s₁, sub_self]))
  refine ⟨a, ?_⟩
  rw [M, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y₀), a, one_mulVec, sub_self,
    mulVec_zero, add_zero] at e
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
theorem aux_sym_192 (aux_sym_1524 : auxDef_11238) (h₁ : y₁ ∈ D.X) {g : aux_sym_5046 D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) (a : AuxNs120 D g) {y : aux_sym_3583 D.n ℝ}
    (t : D.aux_sym_1065 (Φ y₀ y₁ g) y₀ y) : complexDef_122 D g y₁ y := by
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_110 h₀ h₁ d
  obtain ⟨m1, aux_sym_1112⟩ := eq_of_complex_lem_417 h₀ aux_sym_5336
  obtain ⟨-, n, -, c⟩ := (aux_sym_1524 D).2.2 y₀ h₀
  have b := aux_sym_2164 (aux_lem_273 a (aux_sym_231 a)) ((aux_sym_1524 D).1 _ (n _ aux_sym_5336))
  refine ((c _ _ b (aux_lem_20500 h₀ h₁ b (by rw [mul_assoc, mul_assoc, m1, ← mul_assoc]; exact d)
    (by rwa [← mulVec_mulVec, aux_sym_1112]))).2.1 g y a).2 ?_
  rw [← mul_assoc, aux_sym_231 a, one_mul]
  exact t

omit h₀
theorem aux_sym_1032 : auxDef_2633 := fun ch aux_sym_1524 D y₀ h₀ y₁ h₁ => by
  obtain ⟨-, -, d1, op⟩ := ((ch D).1 y₀ h₀).2 y₁ h₁
  have d : (M y₀ y₁ 1).det ≠ 0 := by rwa [M, aux_decl_69, mul_one]
  refine ⟨Φ y₀ y₁, aux_sym_1240 d, fun Z e => e ▸ aux_sym_10781 h₀ Z, fun O hO => ?_⟩
  have ev : ∀ᶠ g in 𝓝 (1 : aux_sym_5046 D.n ℂ), (M y₀ y₁ g).det ≠ 0 :=
    (aux_sym_2281.IntegralMatrixNs.det_lem_62 (F := fun g : aux_sym_6047 D.n => M y₀ y₁ g) (aux_sym_2996 y₀ y₁ (1 : aux_sym_5046 D.n ℂ))).continuousAt.eventually_ne d
  have e1 : Φ y₀ y₁ 1 = D.co y₀ y₁ := by rw [Φ, M, aux_decl_69, mul_one, co]
  have T : Tendsto (Φ y₀ y₁) (𝓝 1) (𝓝[{ξ | D.pm y₀ *ᵥ ξ = ξ}] D.co y₀ y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← e1]; exact (aux_sym_1240 d).continuousAt, ev.mono fun g d => (aux_sym_110 h₀ h₁ d).1⟩
  filter_upwards [ev, T (op _ (inter_mem hO self_mem_nhdsWithin))] with g d m a
  obtain ⟨y, ⟨o, hy⟩, e⟩ := m
  exact ⟨y, o, aux_sym_192 h₀ aux_sym_1524 h₁ d a (e ▸ (((ch D).1 y₀ h₀).2 y hy).2.1), e⟩

end aux_sym_6671.N.MatrixDetNs35
