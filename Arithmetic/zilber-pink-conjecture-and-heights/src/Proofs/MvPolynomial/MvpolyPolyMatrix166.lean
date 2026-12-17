import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58
import Proofs.Derivation.DerivationMvpolyMatrix86
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2880
open Matrix Complex aux_sym_9078 Filter Topology
open MvPolynomial (aeval eval X)
variable {g r M : ℕ}

theorem aux_sym_4076 : auxDef_7909 := by
  classical
  intro r 𝔲 s hs
  let q : aux_sym_9930 r → 𝔲 →ₗ[ℚ] ℚ := fun μ =>
    ⟨⟨fun S => aux_sym_7848 S.1 μ, fun _ _ => by simp [aux_sym_7848, add_mulVec]⟩, fun _ _ => by simp [aux_sym_7848, smul_mulVec]⟩
  let L := LinearEquiv.ofBijective (LinearMap.pi fun m : s => q m.1) hs
  refine (Classical.skolem (p := fun μ (e : aux_sym_6554 r → ℤ) =>
    aux_sym_8204 𝔲 e ∧ (μ ∉ s → e (some μ) ≠ 0) ∧ ∀ μ' ∉ s, μ' ≠ μ → e (some μ') = 0)).1 fun μ => ?_
  obtain ⟨c, hc⟩ : ∃ c : s → ℚ, ∀ S : 𝔲, aux_sym_7848 S.1 μ = ∑ m, c m * aux_sym_7848 S.1 m.1 := by
    refine ⟨fun m => q μ (L.symm fun j => if m = j then 1 else 0), fun S => ?_⟩
    have := LinearMap.pi_apply_eq_sum_univ ((q μ).comp L.symm.toLinearMap) (L S)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, L.symm_apply_apply] at this
    exact this.trans (Finset.sum_congr rfl fun m _ => mul_comm _ _)
  obtain ⟨F, hF, z, hz⟩ := aux_sym_918.aux_lem_739 (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : aux_sym_9930 r → ℚ)
  have off : ∀ μ' ∉ s, (z μ' : ℚ) = F * (Pi.single μ 1 : aux_sym_9930 r → ℚ) μ' := fun μ' h => by
    rw [← hz, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_eq_zero fun (m : s) _ => Pi.single_eq_of_ne (fun e : μ' = m.1 => h (e ▸ m.2)) _, sub_zero]
  refine ⟨fun o => o.elim (-∑ m, z m) z, ⟨by simp, fun S hS => ?_⟩, fun h e => ?_, fun μ' h e => ?_⟩
  · have a1 : (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : aux_sym_9930 r → ℚ) ⬝ᵥ aux_sym_7848 S = 0 := by
      simp only [sub_dotProduct, sum_dotProduct, single_dotProduct, one_mul]
      exact sub_eq_zero.2 (hc ⟨S, hS⟩)
    generalize (Pi.single μ 1 - ∑ m : s, Pi.single m.1 (c m) : aux_sym_9930 r → ℚ) = a at hz a1
    rw [dotProduct] at a1
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add, ← hz, mul_assoc,
      ← Finset.mul_sum, a1]
  · have := off μ h
    rw [show z μ = 0 from e, Pi.single_eq_same, mul_one, Int.cast_zero] at this
    exact hF.ne' (Nat.cast_eq_zero.1 this.symm)
  · have := off μ' h
    rw [Pi.single_eq_of_ne e, mul_zero] at this
    exact Int.cast_eq_zero.1 this

theorem eq_of_matrix_lem_462 (S : Matrix (Fin r) (Fin r) ℚ) (o : aux_sym_6554 r) : aux_sym_317 o ⬝ᵥ S *ᵥ aux_sym_317 o = o.elim 0 (aux_sym_7848 S) := by
  cases o
  · exact zero_dotProduct _
  · rfl
theorem mvpoly_complex_ne_zero_of_poly_lem_4 (p : Fin 2 → Polynomial ℂ) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧ ∀ t, eval (fun i => (p i).eval t) P = 0 := by
  have : ¬ AlgebraicIndependent ℂ p := fun h => by
    have := h.cardinalMk_le_trdeg
    rw [Polynomial.trdeg_of_isDomain] at this
    simp at this
  rw [algebraicIndependent_iff] at this
  push Not at this
  obtain ⟨P, h1, h2⟩ := this
  refine ⟨P, h2, fun t => ?_⟩
  have := MvPolynomial.comp_aeval_apply p (Polynomial.aeval t) P
  rw [h1, map_zero] at this
  simpa [MvPolynomial.coe_aeval_eq_eval] using this.symm
theorem eq_of_complex_lem_620 {𝔲 : Sub r} (hs : ∀ S ∈ 𝔲, S.IsSymm) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S ∈ aux_sym_9204 ℂ 𝔲)
    (c₀ : aux_sym_6554 r → aux_sym_6119 g M) {Y : Type} {e : Y → aux_sym_6554 r → ℤ} (he : ∀ χ, aux_sym_8204 𝔲 (e χ)) : aux_sym_10007 c₀ e (T + aux_sym_161 g S) = aux_sym_10007 c₀ e T := by
  have a0 : S.IsSymm ∧ ∀ χ, ∑ o, (e χ o : ℂ) * aux_sym_154 S o = 0 := by
    induction hS using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨S, hS, rfl⟩ := h
      refine ⟨(hs S hS).map _, fun χ => ?_⟩
      have : ∀ o, aux_sym_154 (S.map (Rat.cast : ℚ → ℂ)) o = ((o.elim 0 (aux_sym_7848 S) : ℚ) : ℂ) / 2 := fun o => by
        rw [← eq_of_matrix_lem_462]; simp [aux_sym_154, aux_sym_5049, dotProduct, mulVec]
      simp only [this, ← mul_div_assoc, ← Finset.sum_div]
      rw [div_eq_zero_iff]
      exact .inl (by exact_mod_cast (he χ).2 S hS)
    | zero => exact ⟨isSymm_zero, by simp [aux_sym_154]⟩
    | add _ _ _ _ h h' =>
      refine ⟨h.1.add h'.1, fun χ => ?_⟩
      have := congrArg₂ (· + ·) (h.2 χ) (h'.2 χ)
      simpa only [aux_sym_154, add_mulVec, dotProduct_add, add_div, mul_add, Finset.sum_add_distrib, add_zero] using this
    | smul c _ _ h =>
      refine ⟨h.1.smul c, fun χ => ?_⟩
      have := congrArg (c * ·) (h.2 χ)
      simpa only [aux_sym_154, smul_mulVec, dotProduct_smul, smul_eq_mul, Finset.mul_sum, mul_zero, mul_div_assoc,
        mul_left_comm c] using this
  have a1 : ∀ p : aux_sym_3063 g r M, aux_sym_2832.co M (T + aux_sym_161 g S) p = aux_sym_2832.co M T p * ex (aux_sym_154 S p.1) := fun ⟨o, c⟩ => by
    rw [← aux_eq_lem_8494, (aux_lem_11520 hT isSymm_zero rfl a0.1 1).2, aux_sym_2649 hT.1, mul_assoc, ← AuxNs6879.aux_lem_32162]
    simp [aux_sym_2814, aux_decl_238, aux_sym_5578, aux_sym_154]
  funext j
  rcases j with p | χ
  · simp only [aux_sym_10007, Sum.elim_inl, a1]
    exact mul_div_mul_right _ _ (exp_ne_zero _)
  · simp only [aux_sym_10007, Sum.elim_inr, a1, mul_zpow, Finset.prod_mul_distrib, ex, ← exp_int_mul, ← exp_sum,
      mul_left_comm (e χ _ : ℂ), ← Finset.mul_sum, a0.2, mul_zero, exp_zero, mul_one]

theorem aux_sym_187 (aux_sym_8362 : finrankComplexIInfDef) : AuxNs3165 := by
  classical
  rintro g r M 𝔲 D E _ c₀ ⟨𝒯, h_step_12787, rfl⟩
  rcases isEmpty_or_nonempty (Fin D.n) with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨0, ∅, fun i => h0.elim i, fun T hT => absurd (Subsingleton.elim _ _) (D.model.ne T hT.1)⟩
  let b : Fin D.n → aux_sym_6554 r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, {f | ∀ T, (T ∈ aux_sym_10858 g r ∧ ∀ f ∈ 𝒯, f T = 0) → (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) →
    aeval (aux_sym_10007 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T) f = 0}, fun i => ?_,
    fun T hT aux_sym_8036 => ⟨fun f hf => hf T hT aux_sym_8036, fun Δ S h1 h2 h3 hN h𝒢 Y e' aux_sym_7719 j => ?_⟩⟩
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
  have aux_sym_1757 : ∀ f ∈ 𝒯, ∀ s, f (aux_sym_8474 T Δ S s) = 0 := by
    intro f hf
    obtain ⟨k, P, p1, p2, rfl⟩ := h_step_12787 hf
    obtain ⟨Q, rfl⟩ := (aux_iff_lem_10 (K := E.toSubfield)).1 p2
    have key : ∀ T : aux_sym_3628 (g + r), (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) →
        (aeval (aux_sym_10007 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T) (MvPolynomial.bind₁
          (fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i)) Q) = 0 ↔ eval (D.θ T) (Q.map E.toSubfield.subtype) = 0) := by
      intro T aux_sym_8036
      have a1 : D.θ T = (∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i₀ o) • fun i => aeval (aux_sym_10007 c₀ (fun i o => (b i o : ℤ) - b i₀ o) T)
          ((∏ k, X (.inl k) ^ D.α i k) * X (.inr i) : MvPolynomial (aux_sym_3063 g r M ⊕ Fin D.n) E.toSubfield) := funext fun i => by
        have n1 : ∀ i, ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i =>
          Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (aux_sym_8036 o)
        have aux_sym_6544 : ∏ k : aux_sym_3063 g r M, aux_sym_2832.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, aux_sym_2832.co M T (o, c₀ o) ^ b i o := by
          rw [Fintype.prod_prod_type]
          exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (aux_sym_2832.co M T (o, c₀ o))
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, MvPolynomial.aeval_X, aux_sym_10007, Sum.elim_inl,
          Sum.elim_inr, div_pow, zpow_sub₀ (aux_sym_8036 _), zpow_natCast, Finset.prod_div_distrib, h_step_23773, aux_sym_6544]
        rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
      rw [a1, aux_lem_5346 p1, MvPolynomial.aeval_bind₁, MvPolynomial.eval_map, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (aux_sym_8036 o)))]
      rfl
    have a2 : AnalyticOnNhd ℂ (fun s => eval (D.θ (aux_sym_8474 T Δ S s)) (Q.map E.toSubfield.subtype)) Set.univ := fun s _ =>
      AnalyticAt.aeval_mvPolynomial (fun i => by
        simp only [h_step_23773]
        exact Finset.analyticAt_fun_prod _ fun k _ => ((aux_sym_3724 k).analyticAt s).fun_pow _) _
    refine congrFun (a2.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := 0) ?_)
    filter_upwards [h𝒢 _ fun T' hT' hne' => (key T' hne').2 (hT'.2 _ hf), eventually_all.2 fun o =>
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

end aux_sym_2832.aux_sym_7288.aux_sym_2880
