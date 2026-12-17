module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {g M : ℕ}

private lemma iff_of_mvpoly_matrix_lem (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) ℂ) :
    P ∈ mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * aux_sym_3667 M τ z (σ c)) P = 0 := by
  rw [mvpolyMatrixIdealDef_7, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * aux_sym_3667 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * aux_sym_3667 M τ z (σ c)) P) z =
        eval (fun c => ε c * aux_sym_3667 M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma ring_hom_complex_iff_of_mvpoly_lem_3 (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) ℂ) :
    P ∈ mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => aux_sym_3667 M τ z c) P = 0 := by
  rw [iff_of_mvpoly_matrix_lem]
  simp only [one_mul, Equiv.refl_apply]

private lemma eval_eq_of_mvpoly_ring_hom_lem_33 (φ : ℂ →+* ℂ) (x : aux_sym_10374 g M → ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem aux_lem_5771 : auxDef_1760 := by
  intro hhom hprime h_step_25375 h_step_9312 h_step_31437 g M hM hg hM2 h_step_42427 h_step_23817 φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', h_step_30039, aux_sym_2202⟩ := h_step_23817 φ k hk hφ σ hσ τ hτ
  set ε : aux_sym_10374 g M → ℂ := complexExpSumDef_5 M k
  have h_step_18332 : ∀ P : MvPolynomial (aux_sym_10374 g M) ℂ,
      (∀ z, eval (fun c => ε c * aux_sym_3667 M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => aux_sym_3667 M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', h_step_28515⟩ := aux_sym_2202 z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← h_step_28515] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => aux_sym_3667 M τ z c) P) = 0 := by
      rw [eval_eq_of_mvpoly_ring_hom_lem_33]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', h_step_30039, fun P => ⟨?_, h_step_18332 P⟩⟩
  set I := mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := mvpolyMatrixIdealDef_7 ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have h_step_24649 : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, ring_hom_complex_iff_of_mvpoly_lem_3]
      apply h_step_18332
      rw [h_step_24649]
      exact (iff_of_mvpoly_matrix_lem τ' σ ε Q).1 hQ
    rw [← h_step_24649]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have h_step_15218 : J.IsPrime := hprime g M τ' σ ε hτ'
  have h_step_20498 : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (aux_sym_10374 g M) φ) (I := I)
    exact this
  have hind := h_step_31437 (aux_sym_10374 g M) φ I (g + 1)
    (h_step_25375 g M τ (Equiv.refl _) (fun _ => 1) hg hM2 h_step_42427 hτ (fun _ => one_ne_zero)).1
  have hnot := (h_step_25375 g M τ' σ ε hg hM2 h_step_42427 hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    h_step_9312 (aux_sym_10374 g M) J _ (g + 1) h_step_15218 h_step_20498 hJI hind hnot
  intro hP
  have h_step_50880 : P ∈ I := by
    rw [hI, ring_hom_complex_iff_of_mvpoly_lem_3]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ h_step_50880
  exact (iff_of_mvpoly_matrix_lem τ' σ ε _).1 hPJ

end aux_sym_5167.aux_sym_6953
