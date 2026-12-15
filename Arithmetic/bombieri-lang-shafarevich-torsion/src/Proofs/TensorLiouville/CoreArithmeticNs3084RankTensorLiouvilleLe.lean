module

public import Proofs.CoreArithmetic.CoreArithmeticNs3084CoreArithmeticEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : CoreArithmeticNs760 C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem tensor_liouville_le_lem_52 (b : R) (a : μ ⊕ ι → C) :
    r.IsCardExistsPred (fun _ : Unit => b) a ≤ r.IsCardExistsPred (fun _ : Unit => b) (a ∘ .inl) + r.IsCardExistsPred (fun _ : Unit => b) (a ∘ .inr) := by
  have diag := (r.block (fun _ : Unit => b) (fun _ : Unit => b) (a ∘ .inl) (a ∘ .inr) (fun _ _ => 1)
    (fun _ _ => 1) 0).1
  have row := r.row (Sum.elim (fun _ : Unit => b) fun _ : Unit => b) (fun _ : Unit => b) a
    (Matrix.fromBlocks (fun _ _ => 1) 0 0 fun _ _ => 1) (Matrix.of fun _ _ => 1)
    fun _ k _ => by cases k <;> exact le_rfl
  have prod : (Matrix.of fun (_ : Unit) (_ : Unit ⊕ Unit) => (1 : ℚ)) *
      Matrix.fromBlocks (fun (_ : Unit) (_ : μ) => (1 : ℚ)) 0 0 (fun (_ : Unit) (_ : ι) => 1) = fun _ _ => 1 := by
    ext k i
    cases i <;> simp [Matrix.mul_apply, Matrix.fromBlocks]
  rw [Sum.elim_comp_inl_inr] at diag
  rw [prod, diag] at row
  exact_mod_cast row

theorem sum_le_of_inj_lem_22 (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.IsCardExistsPred (fun _ : Unit => b) a + ∑ m, r.mvpoly_poly_eq_lem b (a (e m)) ≤
      r.IsCardExistsPred (fun _ : Unit => b) (a ∘ e) + ∑ i, r.mvpoly_poly_eq_lem b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.IsCardExistsPred (fun _ : Unit => b) (a ∘ E) = r.IsCardExistsPred (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.tensor_liouville_eq_of_matrix_lem (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := tensor_liouville_le_lem_52 r b (a ∘ E)
  have h3 := r.sum_le_of_matrix_lem_24 (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.mvpoly_poly_eq_lem b (a i) = ∑ m, r.mvpoly_poly_eq_lem b (a (e m)) + ∑ i, r.mvpoly_poly_eq_lem b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold CoreArithmeticNs760.IsCardExistsPred at h2 ⊢
  linarith
end rank

theorem exp_eq_lem_64 {C R : Type} {r : PolynomialRingsNs2058 C R} (hr : r.HasHasseSchmidtDerivationKernel) (b : Tag R) (c : C) (h : ℝ) :
    r.mvpoly_poly_eq_lem b ⟨c, h⟩ = Real.exp h * r.mvpoly_poly_eq_lem b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, CoreArithmeticNs760.mvpoly_poly_eq_lem] using key

def tensorLiouvilleDef_32 {A : Type} [Fintype A] (l : ℝ) (c : TensorLiouvilleTellNs A) (n : ℕ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 l (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 A)
    (fun i : Fin (n + 1) => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if p = i then TensorLiouvilleTellNs.polynomialRingsDef_20 A else c) fun _ _ => 1

def tensorLiouvilleDef_164 {A : Type} [Fintype A] (l : ℝ) (c : TensorLiouvilleTellNs A) (β : ℝ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 l (fun _ : Unit => TensorLiouvilleTellNs.polynomialRingsDef_20 A) (fun o : Bool => if o then c.up β else TensorLiouvilleTellNs.polynomialRingsDef_20 A) fun _ _ => 1

def core_arithmetic_le_lem_12 {A P : Type} [Fintype A] [Fintype P] (c : TensorLiouvilleTellNs A) (f : P → Bool) : TensorLiouvilleTellNs (P → A) :=
  TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if f p then c else TensorLiouvilleTellNs.polynomialRingsDef_20 A

theorem sum_eq_lem_1850 {A P : Type} [Fintype A] [Fintype P] (c : TensorLiouvilleTellNs A) (f : P → Bool) (l β : ℝ) :
    (core_arithmetic_le_lem_12 c f).up (l * ∑ p, if f p then β else 0) =
      TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => if f p then c.up (l * β) else TensorLiouvilleTellNs.polynomialRingsDef_20 A := by
  rw [core_arithmetic_le_lem_12, mul_sum, ← sum_eq_lem_976]
  congr 1
  funext p
  cases f p <;> simp [tensor_liouville_eq_lem_944]

theorem card_le_lem_1090 {A P : Type} [Fintype A] [Fintype P] (c : TensorLiouvilleTellNs A) (f : P → Bool) :
    (core_arithmetic_le_lem_12 c f).sum_mem_of_ideal_lem_10 ≤ Fintype.card P * c.sum_mem_of_ideal_lem_10 := by
  refine (TensorLiouvilleTellNs.sum_le_lem_396 _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [norm_eq_zero_lem_22] using c.norm_le_lem_1004
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}

theorem tendsto_prod_eq_lem {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (mvpoly_poly_eq_lem_28 l (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (mvpoly_poly_eq_lem_28 l (TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : ι => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ)) (core_arithmetic_le_lem_12 (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [core_arithmetic_le_lem_12, prod_eq_lem_190]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (tensor_liouville_eq_lem_458 F hl.le l).symm)
  · exact hP

theorem tendsto_exp_exists_lem (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).sum_mem_of_ideal_lem_10) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (mvpoly_poly_eq_lem_28 l (TensorLiouvilleTellNs.polynomialRingsDef_20 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (tensorLiouvilleDef_164 l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (tensorLiouvilleDef_32 l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have h_eq_hyp_5580 := tendsto_prod_eq_lem F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := tensor_liouville_prop_lem_150 F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => core_arithmetic_le_lem_12 (c σ) f)
    (fun (_ : Unit) σ => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : Fin (n + 1) => TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ))
    (fun f => squeeze_zero (fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _) (fun σ => card_le_lem_1090 _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _) (fun σ => TensorLiouvilleTellNs.sum_le_lem_396 _) (by simp [norm_eq_zero_lem_22]))
    fun f _ => ⟨_, (h_eq_hyp_5580 f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have matrix_linear_le_lem_796 (f) : r.mvpoly_poly_eq_lem ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [exp_eq_lem_64 hshift, tendsto_nhds_unique (hr.mvpoly_poly_eq_lem F f ()) (h_eq_hyp_5580 f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have core_arithmetic_eq_lem_7230 : ∑ f, r.mvpoly_poly_eq_lem ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [matrix_linear_le_lem_796]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.mvpoly_poly_eq_lem ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.mvpoly_poly_eq_lem ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [matrix_linear_le_lem_796, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have h_eq_hyp_6070 : T ^ (n + 1) ≤ r.IsCardExistsPred (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := card_le_lem_536 F (P := Fin (n + 1)) l hl (TensorLiouvilleTellNs.polynomialRingsDef_20 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else TensorLiouvilleTellNs.polynomialRingsDef_20 _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, tensor_liouville_eq_lem_944, a, sum_eq_lem_1850, tensorLiouvilleDef_164] using h
  refine ⟨r.IsCardExistsPred (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [tensor_liouville_eq_lem_944, tensorLiouvilleDef_32, core_arithmetic_le_lem_12, e]
  · have mvpoly_poly_ideal_exists_lem_42 : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := sum_le_of_inj_lem_22 r ⟨(), 0⟩ a he
    rw [core_arithmetic_eq_lem_7230, hsome, mvpoly_poly_ideal_exists_lem_42] at split
    rw [Real.exp_nat_mul] at hcol
    unfold CoreArithmeticNs760.IsCardExistsPred at split h_eq_hyp_6070 ⊢
    linarith

theorem tensor_liouville_le_lem_70 {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have h_ne_zero_hyp_604 : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one h_ne_zero_hyp_604).2 hn
  have h_step_hyp_36160 : u * Q = n + 1 := div_mul_cancel₀ _ h_ne_zero_hyp_604.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) h_ne_zero_hyp_604.le (by linarith) (n + 1)
  have upper : (Q + 1) ^ (n + 1) ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
    have h1 : 1 + 1 / Q ≤ Real.exp (1 / Q) := by linarith [Real.add_one_le_exp (1 / Q)]
    have h2 : Real.exp (1 / Q) ^ (n + 1) = Real.exp u := by
      rw [← Real.exp_nat_mul, hu]
      congr 1
      push_cast
      ring
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    calc (Q + 1) ^ (n + 1) = Q ^ (n + 1) * (1 + 1 / Q) ^ (n + 1) := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ Q ^ (n + 1) * Real.exp (1 / Q) ^ (n + 1) := by gcongr
      _ ≤ Q ^ (n + 1) * (1 + u + u ^ 2) := by
          rw [h2]
          gcongr
          linarith
  have expand : Q ^ (n + 1) * (1 + u + u ^ 2) = Q ^ (n + 1) + (n + 1) * Q ^ n + (n + 1) * Q ^ n * u := by
    rw [← h_step_hyp_36160]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have deriv_coeff_nat_deg_le_lem_6 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3084
