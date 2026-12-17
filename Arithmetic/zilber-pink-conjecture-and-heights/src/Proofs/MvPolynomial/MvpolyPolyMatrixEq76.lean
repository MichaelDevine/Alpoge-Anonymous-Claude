import Proofs.Matrix.MatrixDetFinrank23
import Proofs.MvPolynomial.MvpolyMatrixDet247
import Proofs.MvPolynomial.MvpolyMatrixDetEq78

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs301
open aux_sym_6671 AuxNs4961 Matrix MvPolynomial aux_sym_6671.aux_sym_6966.Q aux_sym_6671.aux_sym_7188.T aux_sym_6671.Z.AuxNs34
open W (aux_sym_1830 AuxNs173 AuxNs21)

theorem aux_sym_450 {Y : Type} (X : Set Y) {r : ℕ} (θ : Y → Fin r → ℂ) (w : ℕ) : ∃ (r' : ℕ) (μ : Fin r' → Fin r →₀ ℕ), (∀ i, (μ i).degree = w) ∧
    LinearIndependent ℂ (fun i (y : X) => eval (θ y) (monomial (μ i) (1 : ℂ))) ∧ ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous w →
      ∃ x : Fin r' → ℂ, ∀ y ∈ X, eval (θ y) P = x ⬝ᵥ fun i => eval (θ y) (monomial (μ i) 1) := by
  haveI : Finite {μ : Fin r →₀ ℕ // μ.degree = w} := ((Finsupp.finite_of_degree_le w).subset fun _ (h : _ = w) => h.le).to_subtype
  obtain ⟨κ, a, ia, sp, li⟩ := exists_linearIndependent' ℂ fun (μ : {μ : Fin r →₀ ℕ // μ.degree = w}) (y : X) =>
    eval (θ y) (monomial μ.1 (1 : ℂ))
  haveI := Finite.of_injective a ia
  obtain ⟨r', ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨r', fun i => (a (e.symm i)).1, fun i => (a _).2, li.comp _ e.symm.injective, fun P h => ?_⟩
  rw [← e.symm.surjective.range_comp] at sp
  obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (sum_mem fun μ (m : μ ∈ P.support) =>
    Submodule.smul_mem _ (P.coeff μ) (x := fun y : X => eval (θ y) (monomial μ (1 : ℂ)))
      (Submodule.subset_span ⟨⟨μ, by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)⟩, rfl⟩)))
  refine ⟨x, fun y m => ?_⟩
  have := congrFun hx ⟨y, m⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this
  refine Eq.trans ?_ this.symm
  rw [eval_eq]
  exact Finset.sum_congr rfl fun μ _ => by rw [eval_monomial, one_mul, Finsupp.prod]
theorem aux_sym_10468 {Y κ : Type} {X : Set Y} {k : ℕ} {b : Y → κ → ℂ} {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous k) :
    W.Int X Set.univ k (fun y => eval (b y) Q) b := by
  refine ⟨Polynomial.X - Polynomial.C Q, Polynomial.monic_X_sub_C Q, fun m => ⟨?_, fun _ => trivial⟩,
    fun x _ => by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_self]⟩
  rw [Polynomial.natDegree_X_sub_C]
  rcases m with _ | _ | m
  exacts [by simpa using q.neg, by simpa using isHomogeneous_one _ _, by simpa [Polynomial.coeff_X] using isHomogeneous_zero _ _ _]

theorem aux_sym_9820 (aux_sym_1028 : aux_sym_7188.complexDef_243) (S : aux_sym_10109) : auxDef_7219 S := by
  rintro D n R R' aux_sym_8675 sz ⟨aux_sym_1252, k, aux_sym_3262, wt⟩ ⟨c₁, l1, aux_sym_4713⟩ ⟨c, lc, r, z, aux_sym_5344, aux_sym_3644⟩ lR hp
  have kl := det_le_lem_20 aux_sym_8675 sz
  have aux_sym_6736 : R ≤ R' := (aux_sym_151 le_rfl).trans lR
  have h_step_31719 : aux_sym_6058 R' := aux_sym_8675.trans aux_sym_6736
  refine ⟨c, aux_sym_151 (lc.trans aux_sym_6736), r, z, aux_sym_5344, fun w em => ?_⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (aux_sym_5284 D + 5) ^ c + k + (S.C D).r 3 + 3 := ⟨_, rfl⟩
  have h_step_52765 : Δ ≤ A 11 R := hΔ.trans_le (AuxNs4961.ad aux_sym_8675 (AuxNs4961.ad aux_sym_8675 (AuxNs4961.ad aux_sym_8675 (aux_sym_9569 aux_sym_8675 (AuxNs4961.ad aux_sym_8675 kl (aux_sym_2745 aux_sym_8675 (by decide))) (aux_sym_151 lc)) (aux_sym_151 aux_sym_3262)) (aux_sym_151 aux_sym_1252)) (aux_sym_2745 aux_sym_8675 (by decide)))
  obtain ⟨Ξ, s1, s2⟩ := aux_sym_3644 ((Δ + 2) ^ c₁)
  have h_step_4615 : (aux_sym_5284 D + (Δ + 2) ^ c₁ + 5) ^ c ≤ A 20 R := up (aux_sym_9569 aux_sym_8675 (AuxNs4961.ad aux_sym_8675 (AuxNs4961.ad aux_sym_8675 (up kl) (aux_sym_9569 aux_sym_8675 (AuxNs4961.ad aux_sym_8675 h_step_52765 (aux_sym_2745 aux_sym_8675 (by decide))) (aux_sym_151 l1)))
    (aux_sym_2745 aux_sym_8675 (by decide))) (aux_sym_151 lc))
  obtain ⟨-, -, -, aux_sym_6643, lw⟩ := em.pos
  obtain ⟨r', μ, m1, aux_sym_1112, aux_sym_9946⟩ := aux_sym_450 D.X ((S.C D).θ 3) w
  have aux_sym_3185 : ∀ i, (monomial (μ i) (1 : ℂ)).IsHomogeneous w := fun i => isHomogeneous_monomial _ (m1 i)
  have aux_sym_8362 : ∀ i, D.AuxStruct153 3 (k * w) fun y => eval ((S.C D).θ 3 y) (monomial (μ i) 1) := fun i => (wt.2 _ _).2 ⟨_, aux_sym_3185 i, fun _ _ => rfl⟩
  have aux_sym_10729 : (R' : ℝ) ≤ (w * R' : ℕ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left _ aux_sym_6643)
  obtain ⟨d, ρ, d0, hz, t⟩ := aux_sym_4713 D _ 3 w (z D 3) Δ le_rfl (by omega) (aux_lem_16158 em (by omega)) k w _ _ r' ((S.C D).θ 3) (z D 3)
    (fun y i => eval ((S.C D).θ 3 y) (monomial (μ i) 1)) Ξ (w * R' : ℕ) (Nat.cast_nonneg _) wt.1 aux_sym_6643 (by omega) s1 (aux_sym_7103.P.of_complex_lem_817 wt) em.aux_sym_4243 aux_sym_1112
    (fun f => (wt.2 _ _).trans ⟨fun ⟨P, a, b⟩ => (aux_sym_9946 P a).imp fun _ e y m => (b y m).trans (e y m), fun ⟨x, e⟩ =>
      ⟨∑ i, C (x i) * monomial (μ i) 1, IsHomogeneous.sum _ _ _ fun i _ => (aux_sym_3185 i).C_mul _, fun y m => by
        rw [e y m, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]⟩⟩)
    (fun i => ⟨aux_sym_10468 (aux_sym_3185 i), em.int 3 k _ three_pos (mul_comm k w ▸ aux_sym_8362 i)⟩) (aux_exists_lem_460 aux_sym_1028 em) (fun _ => aux_lem_28492 em) fun y m => by
      obtain ⟨n0, s, s0, p⟩ := hp y (aux_sym_6529.aux_sym_7990.aux_lem_29261 (s2 y m).1 h_step_4615)
      refine ⟨of_complex_lem_275 ⟨n0, s, s0, p⟩ aux_sym_10729, of_complex_lem_275 (s2 y m).2 ((Nat.cast_le.2 (h_step_4615.trans lR)).trans aux_sym_10729), fun o => ?_, s ^ w, pow_ne_zero _ s0,
        fun i => ?_⟩
      · obtain ⟨i, n1⟩ := Function.ne_iff.1 n0
        obtain ⟨x, e⟩ := aux_sym_9946 (X i ^ w) (isHomogeneous_X_pow i w)
        exact pow_ne_zero w n1 (by simpa using (e y (s1.1 m)).trans ((congrArg _ o).trans (dotProduct_zero x)))
      · rw [← aux_eq_lem_10476 (aux_sym_3185 i), eval_monomial, one_mul, Finsupp.prod]
        refine W.aux_sym_3091.mono (W.aux_sym_3091.aux_decl_100 _ _ _ fun j _ => W.aux_sym_3091.pow (p j) (μ i j)) (le_of_eq ?_)
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Nat.cast_mul, ← m1 i, Finsupp.degree_apply]
  have aux_sym_9724 : ρ ≠ 0 := by
    rintro rfl
    obtain ⟨i, n1⟩ := Function.ne_iff.1 (aux_lem_28492 em aux_sym_10665.P.aux_sym_4150)
    have := (of_complex_lem_918 (t.2 i) aux_sym_10665.P.aux_sym_4150).2 (.refl ℂ)
    rw [zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin ((S.C D).r 3) → ℂ) = 0 from rfl, norm_zero, zero_pow aux_sym_6643.ne', mul_zero] at this
    exact mul_ne_zero d0 (pow_ne_zero _ n1) (norm_le_zero_iff.1 this)
  obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq (ρ⁻¹ ^ w) wt.1
  have t2 := of_complex_lem_393 t (σ := fun _ => ρ⁻¹) (τ := fun _ => τ) fun _ => e.symm
  simp only [inv_smul_smul₀ aux_sym_9724] at t2
  have aux_sym_1247 : Δ ≤ R' := (up h_step_52765).trans lR
  have aux_sym_2187 : ((Δ : ℝ) + (w * R' : ℕ) + 2) ^ c₁ ≤ (A 9 R' : ℕ) := by
    exact_mod_cast up (k := 9) (aux_sym_9569 h_step_31719 (AuxNs4961.ad h_step_31719 (AuxNs4961.ad h_step_31719 (aux_sym_151 aux_sym_1247) (aux_sym_255 (j := 0) h_step_31719 (show w ≤ R' by omega) le_rfl)) (aux_sym_2745 h_step_31719 (by decide)))
      (aux_sym_151 (l1.trans aux_sym_6736)))
  exact ⟨τ, d, k, aux_sym_151 (aux_sym_3262.trans aux_sym_6736), ne_zero_pow wt.1.ne' (e.trans_ne (pow_ne_zero _ (inv_ne_zero aux_sym_9724))), d0, W.aux_sym_3091.mono hz aux_sym_2187, wt.1,
    aux_lem_26406 ⟨t2.2, t2.1⟩ aux_sym_2187⟩

end aux_sym_4729.AuxNs301
