import Proofs.MvPolynomial.MvpolyPolyMatrix166
import Proofs.NumberField.NumberFieldPlaceMvpoly148
set_option autoImplicit false
noncomputable section
namespace AuxNs893.H
open Matrix Complex aux_sym_9078 aux_sym_2832 Filter Topology
open MvPolynomial (aeval eval X)
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248)
open aux_sym_2832.aux_sym_7288 (complexDistDef_24 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_7288.aux_sym_2880

theorem aeval_eq_of_mvpoly_complex_lem_16 {μ κ : Type} [Fintype μ] [Fintype κ] (a : μ → ℂ) (x : κ → ℂ) (s : ℂ) {F : MvPolynomial (μ ⊕ κ) ℤ} {k : ℕ}
    (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) :
    aeval (Sum.elim a (s • x)) F = s ^ k * aeval (Sum.elim a x) F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, zero_add] at this
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem aux_lem_17125 {σ : Type} {P : MvPolynomial σ ℤ} {N : ℕ} (h : aux_sym_3096.aux_sym_4958 P N (2 ^ N)) :
    aux_sym_6415 N (MvPolynomial.map (Int.castRingHom ℚ) P) := ⟨2 ^ N * P, by rw [map_mul, map_pow, map_ofNat], fun t ρ h1 h2 => by
  rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ρ h1 h2) (by positivity)⟩

theorem mvpoly_complex_ne_zero_lem_37 (aux_sym_8362 : finrankComplexIInfDef) {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r} (D : AuxNs462 g r M 𝔲) {R : ℕ} (hR : aux_sym_6058 R) (hD : AuxNs2627 D R) {μ : ℕ}
    (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)) (c₀ : aux_sym_6554 r → aux_sym_6119 g M) (h_step_12787 : AuxNs2430 R 𝒢) :
    ∃ e : Fin D.n → aux_sym_6554 r → ℤ, (∀ i, aux_sym_8204 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a, (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : aux_sym_3628 (g + r)) (S : aux_sym_3628 r),
      Δ.IsSymm → aux_sym_358 Δ = 0 → S.IsSymm → complexDistDef_24 𝔲 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) T →
      (∀ f : MvPolynomial (Fin μ ⊕ aux_sym_3063 g r M ⊕ Fin D.n) ℤ, aux_sym_3096.aux_sym_4958 f (aux_sym_8248 2 R) (2 ^ aux_sym_8248 2 R) →
        aeval (Sum.elim a (aux_sym_10007 c₀ e T)) f = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → aux_sym_6554 r → ℤ), (∀ χ, aux_sym_8204 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_10007 c₀ e' (aux_sym_8474 T Δ S s) j = aux_sym_10007 c₀ e' T j := by
  classical
  rcases isEmpty_or_nonempty (Fin D.n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => h0.elim i, fun a T hT => absurd (Subsingleton.elim _ _) (D.model.ne T hT.1)⟩
  let b : Fin D.n → aux_sym_6554 r → ℕ := fun i o => ∑ c, D.α i (o, c)
  have dg : ∀ i, ∑ k, D.α i k ≤ R := fun i => Finsupp.degree_eq_sum (D.α i) ▸ hD.2.2.1 i
  have h_step_33566 : ∀ i o, b i o ≤ R := fun i o => le_trans (by
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := b i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) (dg i)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => ⟨?_, fun o => by have := h_step_33566 i o; have := h_step_33566 i₀ o; beta_reduce; omega⟩,
    fun a T hT aux_sym_8036 Δ S h1 h2 h3 hN h𝒢 Y e' aux_sym_7719 j => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [eq_of_matrix_lem_462, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have ac := aux_lem_11520 (M := M) hT.1 h1 h2 h3
  have aux_sym_3724 : ∀ p : aux_sym_3063 g r M, Differentiable ℂ fun s => aux_sym_2832.co M (aux_sym_8474 T Δ S s) p := fun ⟨o, c⟩ => by
    simp only [fun s => (ac s).2 o c]
    exact (complex_deriv_lem_195 hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  have h_step_23773 : ∀ (T : aux_sym_3628 (g + r)) i, D.θ T i = ∏ k, aux_sym_2832.co M T k ^ D.α i k := fun T i =>
    Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have aux_sym_1757 : ∀ F ∈ 𝒢, ∀ s, aeval (Sum.elim a (D.θ (aux_sym_8474 T Δ S s))) F = 0 := by
    intro F hF
    obtain ⟨p2, k, p1⟩ := h_step_12787 F hF
    let G : Fin μ ⊕ Fin D.n → MvPolynomial (Fin μ ⊕ aux_sym_3063 g r M ⊕ Fin D.n) ℤ :=
      Sum.elim (fun i => X (.inl i)) fun i => (∏ k, X (.inr (.inl k)) ^ D.α i k) * X (.inr (.inr i))
    have key : ∀ T : aux_sym_3628 (g + r), (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) →
        (aeval (Sum.elim a (aux_sym_10007 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (MvPolynomial.bind₁ G F) = 0 ↔
          aeval (Sum.elim a (D.θ T)) F = 0) := by
      intro T aux_sym_8036
      have n1 : ∀ i, ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i =>
        Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (aux_sym_8036 o)
      have a1 : (fun i => aeval (Sum.elim a (aux_sym_10007 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)) (G i)) =
          Sum.elim a ((∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i₀ o)⁻¹ • D.θ T) := by
        funext i
        rcases i with i | i
        · exact MvPolynomial.aeval_X _ _
        have aux_sym_6544 : ∏ k : aux_sym_3063 g r M, aux_sym_2832.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i o := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (aux_sym_2832.co M T (o, c₀ o))
        simp only [G, Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, aux_sym_10007, Sum.elim_inl,
          Sum.elim_inr, div_pow, zpow_sub₀ (aux_sym_8036 _), zpow_natCast, Finset.prod_div_distrib, h_step_23773, aux_sym_6544]
        rw [div_mul_div_cancel₀ (n1 i), div_eq_inv_mul]
      rw [MvPolynomial.aeval_bind₁, a1, aeval_eq_of_mvpoly_complex_lem_16 _ _ _ p1, mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero (n1 i₀)))]
    have sz : aux_sym_3096.aux_sym_4958 (MvPolynomial.bind₁ G F) (aux_sym_8248 2 R) (2 ^ aux_sym_8248 2 R) := fun t ρ r1 r2 => by
      rw [MvPolynomial.aeval_bind₁]
      refine (p2 _ (ρ ^ (R + 1)) (one_le_pow₀ r1) ?_).trans ?_
      · rintro (i | i)
        · simp only [G, Sum.elim_inl, MvPolynomial.aeval_X]
          exact (r2 _).trans (le_self_pow₀ r1 (Nat.succ_ne_zero _))
        · simp only [G, Sum.elim_inr, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have aux_sym_6612 := zero_le_one.trans r1
          rw [pow_succ]
          refine mul_le_mul (le_trans ?_ (pow_le_pow_right₀ r1 (dg i))) (r2 _) (norm_nonneg _) (pow_nonneg aux_sym_6612 _)
          rw [← Finset.prod_pow_eq_pow_sum]
          exact Finset.prod_le_prod₀ (fun k _ => pow_nonneg (norm_nonneg _) _) fun k _ =>
            pow_le_pow_left₀ (norm_nonneg _) (r2 _) _
      · rw [← pow_mul]
        exact mul_le_mul (pow_le_pow_right₀ one_le_two (aux_sym_3620.aux_le_lem_8309 2 R)) (pow_le_pow_right₀ r1
          (((aux_sym_3620.Le.aux_decl_256 le_rfl).add (aux_sym_3620.Le.aux_sym_373 (j := 0))).mul (aux_sym_3620.Le.aux_decl_256 le_rfl) hR))
          (pow_nonneg (zero_le_one.trans r1) _) (pow_nonneg zero_le_two _)
    have a2 : AnalyticOnNhd ℂ (fun s => aeval (Sum.elim a (D.θ (aux_sym_8474 T Δ S s))) F) Set.univ := fun s _ => by
      simp only [← MvPolynomial.aeval_map_algebraMap ℂ _ F]
      refine AnalyticAt.aeval_mvPolynomial ?_ _
      rintro (i | i)
      · exact analyticAt_const
      · simp only [h_step_23773, Sum.elim_inr]
        exact Finset.analyticAt_fun_prod _ fun k _ => ((aux_sym_3724 k).analyticAt s).fun_pow _
    refine congrFun (a2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0) ?_)
    filter_upwards [h𝒢 _ sz ((key T aux_sym_8036).2 (hT.2 F hF)), eventually_all.2 fun o =>
      (aux_sym_3724 (o, c₀ o)).continuous.continuousAt.eventually_ne (by rw [aux_eq_lem_8306]; exact aux_sym_8036 o)] with s s1 s2
    exact (key _ s2).1 s1
  have aux_sym_5811 : aux_sym_8435 (aux_sym_6188 (aux_sym_8474 T Δ S)) := fun p => Differentiable.differentiableOn (by
    simp only [aux_sym_6188, aux_sym_8474, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop)
  have := hN (aux_sym_8474 T Δ S) ⟨aux_sym_5811, fun t _ => (ac t).1⟩ (aux_eq_lem_8306 _ _ _) (fun t _ => ⟨(ac t).1, fun f hf => aux_sym_1757 f hf t⟩)
    fun j => (mvpoly_complex_ne_zero_of_poly_lem_4 fun i => .C (T (j i).1 (j i).2) + .X * .C (Δ (j i).1 (j i).2) +
      .X ^ 2 * .C (aux_sym_161 g S (j i).1 (j i).2)).imp fun P hP => ⟨hP.1, fun t _ => by
        rw [← hP.2 t]
        simp only [aux_sym_6188, aux_sym_8474, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]⟩
  rw [(((aux_sym_8362 g r).2.2 T hT.1).2.2.2.2.2 𝔲 D.symm).2.2.2] at this
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s hs
  obtain ⟨S', a1, a2⟩ := this s hs
  rw [a2, eq_of_complex_lem_620 D.symm hT.1 a1 c₀ aux_sym_7719]

theorem aux_lem_33103 (aux_sym_8362 : finrankComplexIInfDef) : mvpolyComplexEventuallyDef_3 := fun _ _ _ _ D _ hR hD _ 𝒢 c₀ h => (mvpoly_complex_ne_zero_lem_37 aux_sym_8362 D hR hD 𝒢 c₀ h).imp fun _ x =>
  ⟨x.1, fun a T hT n Δ S h1 h2 h3 hN H => x.2 a T hT n Δ S h1 h2 h3 hN fun f s z =>
    (H _ ⟨aux_lem_17125 s, (MvPolynomial.aeval_map_algebraMap ℚ _ f).trans z⟩).mono fun _ y =>
      (MvPolynomial.aeval_map_algebraMap ℚ _ f).symm.trans y⟩

end AuxNs893.H
