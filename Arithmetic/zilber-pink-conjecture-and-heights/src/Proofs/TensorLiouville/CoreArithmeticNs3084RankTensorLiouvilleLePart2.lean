module

public import Proofs.CoreArithmetic.CoreArithmeticNs3084CoreArithmeticEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : CoreArithmeticNs760 C R) {ι μ : Type} [Fintype ι]
  [Fintype μ]

theorem tensor_liouville_le_lem_52 (b : R) (a : μ ⊕ ι → C) :
    r.IsCardExistsPred (fun _ : Unit => b) a ≤
      r.IsCardExistsPred (fun _ : Unit => b) (a ∘ .inl) + r.IsCardExistsPred (fun _ : Unit => b) (a ∘ .inr) := by
  have hb := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr)
    (fun _ _ => 1) (fun _ _ => 1) 0).1
  have hr := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b)
    (Sum.elim (a ∘ .inl) (a ∘ .inr)) (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1)
    (Matrix.of fun _ _ => 1) (by rintro _ (_ | _) _ <;> exact le_rfl)
  have hm : (Matrix.of fun _ _ => 1 : Matrix Unit (Unit ⊕ Unit) ℚ) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) =
      fun (_ : Unit) (_ : μ ⊕ ι) => (1 : ℚ) := by
    ext _ (_ | _) <;> simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]
  rw [hm, hb, Sum.elim_comp_inl_inr] at hr
  unfold CoreArithmeticNs760.IsCardExistsPred
  exact_mod_cast hr

theorem sum_le_of_inj_lem_22 (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.IsCardExistsPred (fun _ : Unit => b) a + ∑ m, r.mvpoly_poly_eq_lem b (a (e m)) ≤
      r.IsCardExistsPred (fun _ : Unit => b) (a ∘ e) + ∑ i, r.mvpoly_poly_eq_lem b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : r.IsCardExistsPred (fun _ : Unit => b) a = r.IsCardExistsPred (fun _ : Unit => b) (a ∘ E) :=
    congrArg NNReal.toReal (r.tensor_liouville_eq_of_matrix_lem (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _)).symm
  have hl (m : μ) : E (.inl m) = e m := by simp [E]
  have h1 := tensor_liouville_le_lem_52 r b (a ∘ E)
  have h2 := r.sum_le_of_matrix_lem_24 (fun _ : Unit => b) (a ∘ E ∘ Sum.inr) fun _ _ => 1
  have h3 : ∑ i, r.mvpoly_poly_eq_lem b (a i) = ∑ m, r.mvpoly_poly_eq_lem b (a (e m)) + ∑ j, r.mvpoly_poly_eq_lem b (a (E (.inr j))) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]; simp [E]
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  unfold CoreArithmeticNs760.IsCardExistsPred at *
  rw [hE]
  simp only [Function.comp_def, hl] at h1 h2 ⊢
  linarith
end rank

theorem exp_eq_lem_64 {C R : Type} {r : PolynomialRingsNs2058 C R} (hr : r.HasHasseSchmidtDerivationKernel) (b : Tag R) (c : C) (h : ℝ) :
    r.mvpoly_poly_eq_lem b ⟨c, h⟩ = Real.exp h * r.mvpoly_poly_eq_lem b ⟨c, 0⟩ := by
  have := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [CoreArithmeticNs760.mvpoly_poly_eq_lem, Function.comp_def, Tag.up] using this

def tensorLiouvilleDef_32 {A : Type} [Fintype A] (l : ℝ) (c : TensorLiouvilleTellNs A) (n : ℕ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 l (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 A)
    (fun i : Fin (n + 1) => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if p = i then TensorLiouvilleTellNs.polynomialRingsDef_20 A else c) fun _ _ => 1

def tensorLiouvilleDef_164 {A : Type} [Fintype A] (l : ℝ) (c : TensorLiouvilleTellNs A) (β : ℝ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 l (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 A) (fun o : Bool => if o then c.up β else TensorLiouvilleTellNs.polynomialRingsDef_20 A)
    fun _ _ => 1

def core_arithmetic_le_lem_12 {A P : Type} [Fintype A] [Fintype P] (c : TensorLiouvilleTellNs A) (f : P → Bool) : TensorLiouvilleTellNs (P → A) :=
  TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if f p then c else TensorLiouvilleTellNs.polynomialRingsDef_20 A

theorem sum_eq_lem_1850 {A P : Type} [Fintype A] [Fintype P] (c : TensorLiouvilleTellNs A) (f : P → Bool) (l β : ℝ) :
    (core_arithmetic_le_lem_12 c f).up (l * ∑ p, if f p then β else 0) =
      TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if f p then c.up (l * β) else TensorLiouvilleTellNs.polynomialRingsDef_20 A := by
  rw [mul_sum, core_arithmetic_le_lem_12, ← sum_eq_lem_976]
  congr 1; funext p
  cases f p <;> simp [TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.polynomialRingsDef_20]

theorem card_le_lem_1090 {A P : Type} [Fintype A] [Fintype P] (c : TensorLiouvilleTellNs A) (f : P → Bool) :
    (core_arithmetic_le_lem_12 c f).sum_mem_of_ideal_lem_10 ≤ Fintype.card P * c.sum_mem_of_ideal_lem_10 := by
  refine (TensorLiouvilleTellNs.sum_le_lem_396 _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10, TensorLiouvilleTellNs.polynomialRingsDef_20] using c.norm_le_lem_1004
  · exact le_rfl

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}

theorem tendsto_prod_eq_lem {ι : Type} [Fintype ι] [DecidableEq ι]
    (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hP : Tendsto (fun σ => (mvpoly_poly_eq_lem_28 l (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (mvpoly_poly_eq_lem_28 l (TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : ι => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) (core_arithmetic_le_lem_12 (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [core_arithmetic_le_lem_12, prod_eq_lem_190]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · refine tendsto_const_nhds.congr' (hA.mono fun σ h => ?_)
    have := h
    simp [tensor_liouville_eq_lem_458 F hl.le]
  · simpa using hP

theorem tendsto_exp_exists_lem (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).sum_mem_of_ideal_lem_10) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (mvpoly_poly_eq_lem_28 l (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (tensorLiouvilleDef_164 l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (tensorLiouvilleDef_32 l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤
        Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have hu : CombinatoricsGraphNs74 (𝒰 : Filter S) fun (f : Fin (n + 1) → Bool) σ => core_arithmetic_le_lem_12 (c σ) f := fun f =>
    squeeze_zero (fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _) (fun σ => card_le_lem_1090 (c σ) f)
      (by simpa using hc.const_mul (Fintype.card (Fin (n + 1)) : ℝ))
  have ht : CombinatoricsGraphNs74 (𝒰 : Filter S)
      fun (_ : Unit) σ => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ) :=
    fun _ => squeeze_zero (fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _)
      (fun _ => (TensorLiouvilleTellNs.sum_le_lem_396 _).trans (by simp [TensorLiouvilleTellNs.sum_mem_of_ideal_lem_10, TensorLiouvilleTellNs.polynomialRingsDef_20])) tendsto_const_nhds
  obtain ⟨r, hr, hs⟩ := tensor_liouville_prop_lem_150 F 𝒰 hl _ _ hu ht fun f _ =>
    ⟨_, (tendsto_prod_eq_lem F 𝒰 hA hl hP f).eventually_le_const (lt_add_one _)⟩
  set Q := Real.exp β * P
  obtain ⟨a, ha⟩ : ∃ a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool),
      ∀ f, a f = ⟨f, ∑ p, if f p then β else 0⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → Fin (n + 1) → Bool, ∀ i p, e i p = !decide (p = i) :=
    ⟨_, fun _ _ => rfl⟩
  have matrix_linear_le_lem_796 (f) : r.mvpoly_poly_eq_lem ⟨(), 0⟩ (a f) = ∏ p, if f p then Q else 1 := by
    have h := TensorLiouvilleNs54.mvpoly_poly_eq_lem (𝒜 := fun σ => Fin (n + 1) → 𝒜 σ) (r := r)
      (u := fun (f : Fin (n + 1) → Bool) σ => core_arithmetic_le_lem_12 (c σ) f)
      (t := fun (_ : Unit) σ => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) F hr f ()
    rw [ha, exp_eq_lem_64 hs, tendsto_nhds_unique h (tendsto_prod_eq_lem F 𝒰 hA hl hP f), Real.exp_sum,
      ← prod_mul_distrib]
    congr 1; funext p; cases f p <;> simp [Q]
  have hcol (i) : r.mvpoly_poly_eq_lem ⟨(), 0⟩ (a (e i)) = Q ^ n := by
    rw [matrix_linear_le_lem_796, Fin.prod_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
  have core_arithmetic_eq_lem_7230 : ∑ f, r.mvpoly_poly_eq_lem ⟨(), 0⟩ (a f) = (Q + 1) ^ (n + 1) := by
    simp only [matrix_linear_le_lem_796]
    rw [← Fintype.prod_sum fun (_ : Fin (n + 1)) (o : Bool) => if o then Q else 1]
    simp [add_comm]
  have hT' : T ^ (n + 1) ≤ r.IsCardExistsPred (fun _ : Unit => ⟨(), 0⟩) a := by
    have h := hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1
    simp only [ha, mul_zero, neg_zero, tensor_liouville_eq_lem_944, sum_eq_lem_1850] at h
    refine le_of_tendsto_of_tendsto' (hT.pow (n + 1)) h fun σ => ?_
    have := card_le_lem_536 F (P := Fin (n + 1)) l hl (TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)
    rw [Fintype.card_fin] at this
    exact this
  have hN := hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1
  simp only [mul_zero, neg_zero, tensor_liouville_eq_lem_944] at hN
  refine ⟨r.IsCardExistsPred (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, hN.congr fun σ => ?_, ?_⟩
  · simp only [tensorLiouvilleDef_32, core_arithmetic_le_lem_12, he, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]
  have hshift : r.IsCardExistsPred (fun _ : Unit => ⟨(), 0⟩) (a ∘ e) =
      Real.exp β ^ n * r.IsCardExistsPred (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩ := by
    have hae : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := funext fun i => by
      simp only [Function.comp, ha, Tag.up, zero_add, Tag.mk.injEq, true_and]
      rw [Fin.sum_univ_succAbove _ i]; simp [he, Fin.succAbove_ne]
    rw [hae, ← Real.exp_nat_mul]; exact hs.col _ _ _ _
  have mvpoly_poly_submodule_exists_lem_6 := sum_le_of_inj_lem_22 r ⟨(), 0⟩ a (e := e) fun i j h => by simpa [he] using congrFun h i
  rw [hshift, core_arithmetic_eq_lem_7230] at mvpoly_poly_submodule_exists_lem_6
  simp only [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at mvpoly_poly_submodule_exists_lem_6
  push_cast at mvpoly_poly_submodule_exists_lem_6
  linarith

theorem tensor_liouville_le_lem_70 {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P)
    (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  have hQ : 0 < E * P := mul_pos hE hP
  set Q := E * P with h_step_hyp_19510
  set u := ((n : ℝ) + 1) / Q
  have hu : u * Q = n + 1 := div_mul_cancel₀ _ hQ.ne'
  have hu1 : |u| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact (div_le_one hQ).2 hn
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    have := pow_add_mul_le_add_pow hQ.le (by linarith) (b := T - Q) (n + 1)
    simpa using this
  have matrix_linear_eq_lem_5150 : (1 + 1 / Q) ^ (n + 1) ≤ Real.exp u := by
    calc (1 + 1 / Q) ^ (n + 1) ≤ Real.exp (1 / Q) ^ (n + 1) := by
          gcongr; linarith [Real.add_one_le_exp (1 / Q)]
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; simp only [u]; push_cast; ring
  have mvpoly_poly_ideal_exists_lem_42 : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have e : (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
      rw [← mul_pow]; field_simp
    rw [e]; gcongr
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu1)).2]
  have e1 : Q ^ (n + 1) * (1 + u + u ^ 2) =
      Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [pow_succ]; linear_combination (Q ^ n * (1 + u)) * hu
  have e2 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q - u) := by
    rw [h_step_hyp_19510, mul_pow]; ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  rw [e2]
  nlinarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
