import Proofs.MvPolynomial.MvpolyMatrixComplexLe14
import Proofs.MvPolynomial.MvpolyPolyMatrix181

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs475.AuxStruct153
open aux_sym_6671 Matrix Complex Filter Topology MvPolynomial

theorem aux_sym_7125 {r r' b : ℕ} {P : MvPolynomial (Fin r) ℂ} {Q : Fin r → MvPolynomial (Fin r') ℂ} (p : P.totalDegree ≤ b)
    (h : ∀ l, (Q l).totalDegree ≤ b) : (aeval Q P).totalDegree ≤ b * b := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (h l))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (((Finsupp.sum_fintype m (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree hm)).trans p)
theorem ev {r r' : ℕ} (P : MvPolynomial (Fin r) ℂ) (Q : Fin r → MvPolynomial (Fin r') ℂ) (x : V r') :
    eval x (aeval Q P) = eval (fun l => eval x (Q l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
theorem aux_decl_49 {r : ℕ} {f : ℂ → V r} {f' : V r} (h : ∀ i, HasDerivAt (f · i) (f' i) 0) (P : MvPolynomial (Fin r) ℂ) :
    HasDerivAt (fun u => eval (f u) P) (∑ i, f' i * eval (f 0) (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq => simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, apply_ite, add_comm,
      mul_comm, mul_left_comm]

theorem aux_lem_3530 (c2 : aux_sym_2962.auxDef_8715) : auxDef_6731 := by
  intro D M M' b r r' q O O' ψ ψ' G G' S₀ S₁ Q hb aux_sym_3308 aux_sym_4919 f dq h b' l
  obtain ⟨K⟩ := c2 D
  obtain ⟨Ω, aux_sym_9003, aux_sym_6212⟩ := f.aux_sym_1508
  obtain ⟨Γ, g1, g2⟩ := f.aux_sym_7426
  have aux_sym_8407 : 65536 ≤ b := hb
  have nb : (b + 2) * b ≤ b' := (aux_sym_8639 (by omega) le_rfl le_rfl).2.2.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans ((aux_sym_373 hb).trans l))
  have e : ∀ y ∈ O', ∀ P, eval (ψ' y) (aeval Q P) = eval (ψ y) P := fun y hy P => by
    rw [ev, ← funext (h y hy).2.2.1]
  have g : ∀ y ∈ O', aux_sym_9569 b (‖y‖ + ‖ψ y‖) ≤ aux_sym_9569 b' (‖y‖ + ‖ψ' y‖) := fun y hy => by
    have a := (h y hy).2.2.2
    have := norm_nonneg y
    have := norm_nonneg (ψ' y)
    have aux_sym_6691 : (65536 : ℝ) ≤ b := by exact_mod_cast aux_sym_8407
    refine le_trans ?_ (aux_le_lem_6531 (b := b) (by omega) (by nlinarith) nb (by positivity))
    rw [aux_sym_9569] at a
    rw [aux_sym_9569, pow_mul, pow_add]
    have aux_sym_7014 : (b : ℝ) ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    have aux_sym_619 : 1 + ‖y‖ ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    generalize (b : ℝ) * (1 + (‖y‖ + ‖ψ' y‖)) = Z at a aux_sym_7014 aux_sym_619
    have aux_sym_2634 : Z ≤ Z ^ b := le_self_pow₀ (by linarith) (by omega)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [sq, ← mul_assoc, mul_comm]
    exact mul_le_mul (by nlinarith) aux_sym_7014 (by linarith) (by nlinarith)
  refine ⟨⟨f.aux_sym_5811.1.trans (by nlinarith), fun y hy => f.aux_sym_5811.2 y (aux_sym_4919 hy)⟩, fun γ m u y hy => f.inv γ ((show D.aux_sym_5807 M' ≤ D.aux_sym_5807 M from
    Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 aux_sym_3308).trans (a.2 i j)⟩) m) u y (aux_sym_4919 hy), fun y hy => f.fl y (aux_sym_4919 hy),
    ⟨fun j => of fun i k => ∑ l, pderiv j (Q l) * aeval Q (Ω l i k), fun j i k => totalDegree_finsetSum_le
      (s := Finset.univ) (f := fun l => pderiv j (Q l) * aeval Q (Ω l i k)) fun l _ =>
      (totalDegree_mul _ _).trans ((add_le_add ((mvpoly_lem_181 _ _).trans (dq l)) (aux_sym_7125 (aux_sym_9003 l i k) dq)).trans (by nlinarith)),
      fun β e1 e2 i k => ?_⟩, ⟨Γ.map (aeval Q), fun i k => (aux_sym_7125 (g1 i k) dq).trans (by nlinarith), fun y hy =>
      (g2 y (aux_sym_4919 hy)).trans (Matrix.ext fun i k => (e y hy _).symm)⟩,
    fun y hy i k => ⟨(f.aux_sym_8744 y (aux_sym_4919 hy) i k).1.trans (g y hy), (f.aux_sym_8744 y (aux_sym_4919 hy) i k).2.trans (g y hy)⟩⟩
  have h0 := e1.self_of_nhds
  have d : ∀ j, DifferentiableAt ℂ (fun u => ψ' (β u) j) 0 := fun j =>
    (((aux_sym_2962.AuxNs2466.complex_analytic_iff_lem K (h _ h0).1).1 ((h _ h0).2.1 j)).differentiableAt.comp 0
      (aux_sym_5632 K (e1.mono fun u hu => (h _ hu).1) e2)).congr_of_eventuallyEq (e1.mono fun u hu => by
        show _ = ψ' (K.pt (K.cd (β u))) j; rw [(K.bij.2 _ (h _ hu).1).2.1])
  have c : ∀ l, deriv (fun u => ψ (β u) l) 0 = ∑ j, deriv (fun u => ψ' (β u) j) 0 * eval (ψ' (β 0)) (pderiv j (Q l)) := fun l =>
    (EventuallyEq.deriv_eq (e1.mono fun u hu => (h _ hu).2.2.1 l)).trans
      (aux_decl_49 (f := fun u => ψ' (β u)) (fun j => (d j).hasDerivAt) (Q l)).deriv
  rw [aux_sym_6212 β (e1.mono fun u hu => aux_sym_4919 hu) e2]
  refine congrArg (fun X : aux_sym_9930 q => (G (β 0) * X : aux_sym_3528 D.n q) i k) (Matrix.ext fun i k => ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, map_sum, map_mul, e _ h0, c, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end aux_sym_4729.AuxNs475.AuxStruct153
