import Mathlib
import Proofs.ArtinGalois.ArtinGaloisCoreNs6FinrankLogNorm
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G

namespace MatrixLinearNs404

theorem matrix_linear_ne_zero_of_matrix_det_lem_6 (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (diff_det_eq_of_matrix_lem_6 : 0 < g.det)
    (h1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂)
    (h2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂) : β ≠ 0 := by
  intro hb
  subst hb
  have e1 := LinearIndependent.pair_iff.mp L.indep (g 0 0 : ℝ) (g 0 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h1)
  have e2 := LinearIndependent.pair_iff.mp L.indep (g 1 0 : ℝ) (g 1 1 : ℝ)
    (by simp only [Complex.real_smul, Complex.ofReal_intCast]; linear_combination -h2)
  have a : g 0 0 = 0 := by exact_mod_cast e1.1
  have b : g 0 1 = 0 := by exact_mod_cast e1.2
  have c : g 1 0 = 0 := by exact_mod_cast e2.1
  have d : g 1 1 = 0 := by exact_mod_cast e2.2
  rw [Matrix.det_fin_two, a, b, c, d] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

end MatrixLinearNs404

theorem matrix_linear_eq_lem_2538 : PolynomialRingsNs360.G.ArtinGaloisCoreNs6.IsMatrixDetIffPred2 := by
  intro L β g hprim diff_det_eq_of_matrix_lem_6 h1 h2
  have hb := MatrixLinearNs404.matrix_linear_ne_zero_of_matrix_det_lem_6 L β g diff_det_eq_of_matrix_lem_6 h1 h2
  obtain ⟨γ, γ', hg⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_3622 g hprim diff_det_eq_of_matrix_lem_6
  have hγ := γ.2
  have hγ' := γ'.2
  rw [Matrix.det_fin_two] at hγ hγ'
  have entry : ∀ i j, g i j = ((γ' : Matrix (Fin 2) (Fin 2) ℤ) * PolynomialRingsNs360.J.matrix_linear_le_lem_12 g.det *
      (γ : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => by rw [← hg]
  have h_eq_hyp_1212 := entry 0 0
  have matrix_linear_mem_lem_996 := entry 0 1
  have prop_fld_1818 := entry 1 0
  have matrix_linear_eq_zero_lem_256 := entry 1 1
  simp only [PolynomialRingsNs360.J.matrix_linear_le_lem_12, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at h_eq_hyp_1212 matrix_linear_mem_lem_996 prop_fld_1818 matrix_linear_eq_zero_lem_256
  set p := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  set p' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s' := (γ' : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have CoreArithmeticNs3744 : -r' * g 0 0 + p' * g 1 0 = r := by
    rw [h_eq_hyp_1212, prop_fld_1818]; linear_combination r * hγ'
  have E2 : -r' * g 0 1 + p' * g 1 1 = s := by
    rw [matrix_linear_mem_lem_996, matrix_linear_eq_zero_lem_256]; linear_combination s * hγ'
  have h_eq_hyp_4986 : (-(r' : ℂ)) * (g 0 0 : ℂ) + (p' : ℂ) * (g 1 0 : ℂ) = (r : ℂ) := by exact_mod_cast CoreArithmeticNs3744
  have h_eq_hyp_5688 : (-(r' : ℂ)) * (g 0 1 : ℂ) + (p' : ℂ) * (g 1 1 : ℂ) = (s : ℂ) := by exact_mod_cast E2
  have h_step_hyp_3590 : (p : ℂ) * s - q * r = 1 := by exact_mod_cast hγ
  have h_mem_hyp_2684 : ∀ y ∈ L.lattice, β * y ∈ L.lattice := by
    intro y hy
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hy
    refine PeriodPair.mem_lattice.mpr ⟨m * g 0 0 + n * g 1 0, m * g 0 1 + n * g 1 1, ?_⟩
    push_cast
    linear_combination (-(m : ℂ)) * h1 - (n : ℂ) * h2
  refine ⟨((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β, fun z => ⟨fun hz => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨a * s - b * r, PeriodPair.mem_lattice.mpr ⟨(b * p - a * q) * (-r'), (b * p - a * q) * p', ?_⟩⟩
    apply mul_left_cancel₀ hb
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    rw [mul_sub, mul_left_comm, hw]
    push_cast
    linear_combination hab + ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) * h_step_hyp_3590
      - ((b : ℂ) * p - (a : ℂ) * q) * (r' : ℂ) * h1 + ((b : ℂ) * p - (a : ℂ) * q) * (p' : ℂ) * h2
      + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₁ * h_eq_hyp_4986 + ((b : ℂ) * p - (a : ℂ) * q) * L.ω₂ * h_eq_hyp_5688
  · have hm := h_mem_hyp_2684 _ hk
    have hw : β * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β) = (p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂ := by
      field_simp
    have h_le_hyp_5788 : β * ((k : ℂ) * (((p : ℂ) * L.ω₁ + (q : ℂ) * L.ω₂) / β)) ∈ L.lattice := by
      rw [mul_left_comm, hw]
      exact PeriodPair.mem_lattice.mpr ⟨k * p, k * q, by push_cast; ring⟩
    have := add_mem hm h_le_hyp_5788
    rwa [← mul_add, sub_add_cancel] at this

end PolynomialRingsNs360.G
