module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private lemma complex_analytic_iff_of_mvpoly_poly_lem_10 (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :
    P ∈ mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * matrixDef_362 M τ z (σ c)) P = 0 := by
  rw [mvpolyPolyIdealDef_146, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * matrixDef_362 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * matrixDef_362 M τ z (σ c)) P) z =
        eval (fun c => ε c * matrixDef_362 M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma polynomial_rings_iff_of_mvpoly_poly_lem_114 (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :
    P ∈ mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => matrixDef_362 M τ z c) P = 0 := by
  rw [complex_analytic_iff_of_mvpoly_poly_lem_10]
  simp only [one_mul, Equiv.refl_apply]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1240 (φ : ℂ →+* ℂ) (x : CoreArithmeticNs3768 g M → ℂ)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem polynomial_rings_eq_lem_1214 : IsMatrixLinearLePred14 := by
  intro hhom hprime h_step_hyp_28724 h_eq_hyp_1596 h_step_hyp_35634 g M hM hg hM2 h_dvd_hyp_202 h_step_hyp_26934 φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', h_step_hyp_34084, matrix_linear_exists_lem_288⟩ := h_step_hyp_26934 φ k hk hφ σ hσ τ hτ
  set ε : CoreArithmeticNs3768 g M → ℂ := IsSumLtPred22 M k
  have h_step_hyp_20718 : ∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ,
      (∀ z, eval (fun c => ε c * matrixDef_362 M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => matrixDef_362 M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', h_ne_zero_hyp_1034⟩ := matrix_linear_exists_lem_288 z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← h_ne_zero_hyp_1034] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => matrixDef_362 M τ z c) P) = 0 := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1240]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', h_step_hyp_34084, fun P => ⟨?_, h_step_hyp_20718 P⟩⟩
  set I := mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := mvpolyPolyIdealDef_146 ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have h_eq_hyp_4342 : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, polynomial_rings_iff_of_mvpoly_poly_lem_114]
      apply h_step_hyp_20718
      rw [h_eq_hyp_4342]
      exact (complex_analytic_iff_of_mvpoly_poly_lem_10 τ' σ ε Q).1 hQ
    rw [← h_eq_hyp_4342]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have h_step_hyp_17242 : J.IsPrime := hprime g M τ' σ ε hτ'
  have h_mvpoly_poly_eq_hyp_20 : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (CoreArithmeticNs3768 g M) φ) (I := I)
    exact this
  have hind := h_step_hyp_35634 (CoreArithmeticNs3768 g M) φ I (g + 1)
    (h_step_hyp_28724 g M τ (Equiv.refl _) (fun _ => 1) hg hM2 h_dvd_hyp_202 hτ (fun _ => one_ne_zero)).1
  have hnot := (h_step_hyp_28724 g M τ' σ ε hg hM2 h_dvd_hyp_202 hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    h_eq_hyp_1596 (CoreArithmeticNs3768 g M) J _ (g + 1) h_step_hyp_17242 h_mvpoly_poly_eq_hyp_20 hJI hind hnot
  intro hP
  have h_mem_hyp_3946 : P ∈ I := by
    rw [hI, polynomial_rings_iff_of_mvpoly_poly_lem_114]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ h_mem_hyp_3946
  exact (complex_analytic_iff_of_mvpoly_poly_lem_10 τ' σ ε _).1 hPJ

end Arithmetic2.AbelianHeights
