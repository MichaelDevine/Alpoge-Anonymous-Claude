import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5691

theorem complex_exp_lem_28 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (m : ℕ) (x : X) :
    U.aux_decl_192 (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 m x =
      ENNReal.ofReal (Real.exp (-(((m : ℕ) : ℝ) • U.α) x)) := by
  have hpos : 0 < 1 + aux_sym_1914 (U.p x) := by
    have : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  simp only [aux_sym_2191.aux_decl_192, neg_zero, ENNReal.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul,
    aux_sym_2191.α]
  congr 1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

end AuxNs5691

theorem AuxNs5691 : auxDef_5902 := by
  intro l hP n X _ U hU
  obtain ⟨C, hC⟩ := hP n
  obtain ⟨E, c', hE⟩ := l.pointwise n X U Unit (fun _ => U.α) hU
    (fun _ => Submodule.subset_span (l.aux_sym_11016 n X U hU).2.2.2.2.2.2.1)
  refine ⟨n + 1 + c', fun x₀ hx₀ => ?_⟩
  have hg : 0 < aux_sym_273 (fun (_ : Unit) (_ : X) => (1 : ℂ)) x₀ := by
    simp [aux_sym_273, aux_sym_1914]
  obtain ⟨F, hF, hF0, aux_sym_2568, -⟩ := hC X U Unit (fun _ _ => 1) 0 hU
    (fun _ O _ _ => (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ => (1 : ℂ)) O))
    le_rfl x₀ hx₀ hg
  set φ : X → ℝ := ((n + 1 : ℕ) : ℝ) • U.α with hφ
  have h_step_14135 : F ∈ U.aux_decl_76 φ := by
    have hd : U.aux_decl_192 (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 (n + 1) =
        fun x => ENNReal.ofReal (Real.exp (-φ x)) :=
      funext (AuxNs5691.complex_exp_lem_28 U (n + 1))
    show F ∈ U.aux_decl_58 _
    rw [← hd]
    exact hF
  have h_step_22458 : φ ∈ Submodule.span ℝ (range fun (_ : Unit) => U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hh := hE φ h_step_22458 F h_step_14135
  set h : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * F x with h_step_41166
  set k : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ E)⁻¹ with hk
  have aux_sym_8036 : MvPolynomial.eval (U.p x₀) U.Δ ^ E ≠ 0 := pow_ne_zero _ (hU.2.1 x₀ hx₀)
  have h_step_26873 := (l.mass n X U hU).2.2.1 (φ + (c' : ℝ) • U.α)
  have hf : k • h ∈ U.aux_decl_379 (φ + (c' : ℝ) • U.α) := by
    rw [← h_step_26873]
    exact Submodule.smul_mem _ k (Submodule.subset_span hh)
  have hψ : (((n + 1 + c' : ℕ) : ℝ) • U.α) = φ + (c' : ℝ) • U.α := by
    funext x
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨k • h, hψ ▸ hf, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, h_step_41166, hF0, mul_one, hk]
    exact inv_mul_cancel₀ aux_sym_8036
  · intro x hx h_step_16173
    simp only [Pi.smul_apply, smul_eq_mul, h_step_41166, aux_sym_2568 x hx h_step_16173, mul_zero]

end aux_sym_5167.aux_sym_7962.AuxNs20
