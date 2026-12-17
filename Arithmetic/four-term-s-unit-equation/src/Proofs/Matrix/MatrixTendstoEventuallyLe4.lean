module

public import Proofs.Topology.FilterExpFinsetEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5271

section rank
variable {C R : Type} [Preorder C] [Preorder R] (r : AuxNs1445 C R) {ι μ : Type} [Fintype ι] [Fintype μ]

theorem aux_le_lem_1367 (b : R) (a : μ ⊕ ι → C) :
    r.aux_sym_322 (fun _ : Unit => b) a ≤ r.aux_sym_322 (fun _ : Unit => b) (a ∘ .inl) + r.aux_sym_322 (fun _ : Unit => b) (a ∘ .inr) := by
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

theorem sum_le_lem_340 (b : R) (a : ι → C) {e : μ → ι} (he : Function.Injective e) :
    r.aux_sym_322 (fun _ : Unit => b) a + ∑ m, r.aux_sym_62 b (a (e m)) ≤
      r.aux_sym_322 (fun _ : Unit => b) (a ∘ e) + ∑ i, r.aux_sym_62 b (a i) := by
  classical
  let E : μ ⊕ ↥(Set.range e)ᶜ ≃ ι :=
    ((Equiv.ofInjective e he).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  have h1 : r.aux_sym_322 (fun _ : Unit => b) (a ∘ E) = r.aux_sym_322 (fun _ : Unit => b) a :=
    congrArg NNReal.toReal (r.aux_sym_89 (fun _ : Unit => b) a (fun _ _ => 1) E (Equiv.refl _))
  have h2 := aux_le_lem_1367 r b (a ∘ E)
  have h3 := r.sum_le_of_matrix_lem_15 (fun _ : Unit => b) ((a ∘ E) ∘ .inr) fun _ _ => 1
  have h4 : ∑ i, r.aux_sym_62 b (a i) = ∑ m, r.aux_sym_62 b (a (e m)) + ∑ i, r.aux_sym_62 b (((a ∘ E) ∘ .inr) i) := by
    rw [← E.sum_comp, Fintype.sum_sum_type]
    rfl
  have h5 : (a ∘ E) ∘ .inl = a ∘ e := rfl
  rw [Fintype.sum_unique] at h3
  rw [h1, h5] at h2
  unfold AuxNs1445.aux_sym_322 at h2 ⊢
  linarith
end rank

theorem exp_eq_lem_54 {C R : Type} {r : aux_sym_9784 C R} (hr : r.AuxNs4561) (b : Tag R) (c : C) (h : ℝ) :
    r.aux_sym_62 b ⟨c, h⟩ = Real.exp h * r.aux_sym_62 b ⟨c, 0⟩ := by
  have key := hr.col (fun _ : Unit => b) (fun _ : Unit => ⟨c, 0⟩) 1 h
  simpa [Function.comp_def, Tag.up, AuxNs1445.aux_sym_62] using key

def auxDef_1273 {A : Type} [Fintype A] (l : ℝ) (c : aux_sym_340 A) (n : ℕ) : aux_sym_10314 :=
  aux_sym_5631 l (fun _ : Unit => aux_sym_340.aux_decl_151 fun _ : Fin (n + 1) => aux_sym_340.aux_decl_189 A)
    (fun i : Fin (n + 1) => aux_sym_340.aux_decl_151 fun p => if p = i then aux_sym_340.aux_decl_189 A else c) fun _ _ => 1

def auxDef_11929 {A : Type} [Fintype A] (l : ℝ) (c : aux_sym_340 A) (β : ℝ) : aux_sym_10314 :=
  aux_sym_5631 l (fun _ : Unit => aux_sym_340.aux_decl_189 A) (fun o : Bool => if o then c.up β else aux_sym_340.aux_decl_189 A) fun _ _ => 1

def aux_sym_69 {A P : Type} [Fintype A] [Fintype P] (c : aux_sym_340 A) (f : P → Bool) : aux_sym_340 (P → A) :=
  aux_sym_340.aux_decl_151 fun p => if f p then c else aux_sym_340.aux_decl_189 A

theorem sum_lem_188 {A P : Type} [Fintype A] [Fintype P] (c : aux_sym_340 A) (f : P → Bool) (l β : ℝ) :
    (aux_sym_69 c f).up (l * ∑ p, if f p then β else 0) =
      aux_sym_340.aux_decl_151 fun p => if f p then c.up (l * β) else aux_sym_340.aux_decl_189 A := by
  rw [aux_sym_69, mul_sum, ← sum_eq_lem_340]
  congr 1
  funext p
  cases f p <;> simp [aux_lem_32589]

theorem card_le_lem_375 {A P : Type} [Fintype A] [Fintype P] (c : aux_sym_340 A) (f : P → Bool) :
    (aux_sym_69 c f).aux_sym_6549 ≤ Fintype.card P * c.aux_sym_6549 := by
  refine (aux_sym_340.sum_le_lem_115 _).trans ?_
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  cases f p
  · simpa [aux_eq_zero_lem_1255] using c.aux_le_lem_8747
  · simp

variable (F : Flat) {S : Type} (𝒰 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {l P : ℝ}
  {c : ∀ σ, aux_sym_340 (𝒜 σ)}

theorem tendsto_nhds_of_eventually_lem_18 {ι : Type} [Fintype ι] [DecidableEq ι] (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ))
    (hl : 0 < l) (hP : Tendsto (fun σ => (aux_sym_352 l (aux_sym_340.aux_decl_189 _) (c σ)).ex F l) 𝒰 (𝓝 P)) (f : ι → Bool) :
    Tendsto (fun σ => (aux_sym_352 l (aux_sym_340.aux_decl_151 fun _ : ι => aux_sym_340.aux_decl_189 (𝒜 σ)) (aux_sym_69 (c σ) f)).ex F l) 𝒰
      (𝓝 (∏ p, if f p then P else 1)) := by
  simp only [aux_sym_69, prod_eq_lem_54]
  refine tendsto_finsetProd _ fun p _ => ?_
  cases f p
  · exact tendsto_const_nhds.congr' (hA.mono fun σ hσ => (aux_eq_lem_7942 F hl.le l).symm)
  · exact hP

theorem aux_lem_4453 (hA : ∀ᶠ σ in (𝒰 : Filter S), Nonempty (𝒜 σ)) (hl : 0 < l)
    (hc : Tendsto (fun σ => (c σ).aux_sym_6549) 𝒰 (𝓝 0))
    (hP : Tendsto (fun σ => (aux_sym_352 l (aux_sym_340.aux_decl_189 _) (c σ)).ex F l) 𝒰 (𝓝 P)) {β T : ℝ}
    (hT : Tendsto (fun σ => (auxDef_11929 l (c σ) (l * β)).ex F l) 𝒰 (𝓝 T)) (n : ℕ) :
    ∃ N, Tendsto (fun σ => (auxDef_1273 l (c σ) n).ex F l) 𝒰 (𝓝 N) ∧
      T ^ (n + 1) + (n + 1) * (Real.exp β * P) ^ n ≤ Real.exp β ^ n * N + (Real.exp β * P + 1) ^ (n + 1) := by
  have h_step_32090 := tendsto_nhds_of_eventually_lem_18 F 𝒰 (ι := Fin (n + 1)) hA hl hP
  obtain ⟨r, hr, hshift⟩ := exists_of_eventually_filter_lem_4 F 𝒰 hl (fun (f : Fin (n + 1) → Bool) σ => aux_sym_69 (c σ) f)
    (fun (_ : Unit) σ => aux_sym_340.aux_decl_151 fun _ : Fin (n + 1) => aux_sym_340.aux_decl_189 (𝒜 σ))
    (fun f => squeeze_zero (fun _ => aux_sym_340.aux_le_lem_8747 _) (fun σ => card_le_lem_375 _ f) (by simpa using hc.const_mul _))
    (fun _ => squeeze_zero (fun _ => aux_sym_340.aux_le_lem_8747 _) (fun σ => aux_sym_340.sum_le_lem_115 _) (by simp [aux_eq_zero_lem_1255]))
    fun f _ => ⟨_, (h_step_32090 f).eventually_le_const (lt_add_one _)⟩
  let a : (Fin (n + 1) → Bool) → Tag (Fin (n + 1) → Bool) := fun f => ⟨f, ∑ p, if f p then β else 0⟩
  let e : Fin (n + 1) → Fin (n + 1) → Bool := fun i p => !decide (p = i)
  have he : Function.Injective e := fun i i' h => by simpa [e] using congrFun h i
  have aux_sym_3753 (f) : r.aux_sym_62 ⟨(), 0⟩ (a f) = ∏ p, if f p then Real.exp β * P else 1 := by
    rw [exp_eq_lem_54 hshift, tendsto_nhds_unique (hr.aux_sym_62 F f ()) (h_step_32090 f), Real.exp_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by cases f p <;> simp
  have aux_sym_3246 : ∑ f, r.aux_sym_62 ⟨(), 0⟩ (a f) = (Real.exp β * P + 1) ^ (n + 1) := by
    simp only [aux_sym_3753]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ (o : Bool) => if o then Real.exp β * P else 1]
    simp
  have hsome : ∑ i, r.aux_sym_62 ⟨(), 0⟩ (a (e i)) = (n + 1) * (Real.exp β * P) ^ n := by
    have h (i) : r.aux_sym_62 ⟨(), 0⟩ (a (e i)) = (Real.exp β * P) ^ n := by
      rw [aux_sym_3753, Fin.prod_univ_succAbove _ i]
      simp [e]
    simp [h]
  have h_step_34892 : T ^ (n + 1) ≤ r.aux_sym_322 (fun _ : Unit => ⟨(), 0⟩) a := by
    refine le_of_tendsto_of_tendsto' (hT.pow _) (hr (fun _ : Unit => ⟨(), 0⟩) a fun _ _ => 1) fun σ => ?_
    have h := card_le_lem_194 F (P := Fin (n + 1)) l hl (aux_sym_340.aux_decl_189 (𝒜 σ))
      fun o : Bool => if o then (c σ).up (l * β) else aux_sym_340.aux_decl_189 _
    simpa only [Fintype.card_fin, mul_zero, neg_zero, aux_lem_32589, a, sum_lem_188, auxDef_11929] using h
  refine ⟨r.aux_sym_322 (fun _ : Unit => ⟨(), 0⟩) fun i => ⟨e i, 0⟩, ?_, ?_⟩
  · refine (hr (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) fun _ _ => 1).congr fun σ => ?_
    simp [aux_lem_32589, auxDef_1273, aux_sym_69, e]
  · have aux_sym_10764 : a ∘ e = Tag.up (n * β) ∘ fun i => ⟨e i, 0⟩ := by
      funext i
      simp only [Function.comp, a, Tag.up, Fin.sum_univ_succAbove _ i]
      simp [e]
    have hcol := hshift.col (fun _ : Unit => ⟨(), 0⟩) (fun i => ⟨e i, 0⟩) (fun _ _ => 1) (n * β)
    have split := sum_le_lem_340 r ⟨(), 0⟩ a he
    rw [aux_sym_3246, hsome, aux_sym_10764] at split
    rw [Real.exp_nat_mul] at hcol
    unfold AuxNs1445.aux_sym_322 at split h_step_34892 ⊢
    linarith

theorem aux_le_lem_2227 {T N E P : ℝ} {n : ℕ} (hT : 0 ≤ T) (hE : 0 < E) (hP : 0 < P) (hn : n + 1 ≤ E * P)
    (h : T ^ (n + 1) + (n + 1) * (E * P) ^ n ≤ E ^ n * N + (E * P + 1) ^ (n + 1)) :
    (n + 1) * P ^ n * (T - E * P - (n + 1) / (E * P)) ≤ N := by
  set Q := E * P with hQ
  have h_step_17208 : 0 < Q := mul_pos hE hP
  set u := (n + 1 : ℝ) / Q with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one h_step_17208).2 hn
  have h_step_31892 : u * Q = n + 1 := div_mul_cancel₀ _ h_step_17208.ne'
  have lower : Q ^ (n + 1) + (n + 1) * Q ^ n * (T - Q) ≤ T ^ (n + 1) := by
    simpa using pow_add_mul_le_add_pow (b := T - Q) h_step_17208.le (by linarith) (n + 1)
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
    rw [← h_step_31892]
    ring
  refine le_of_mul_le_mul_left ?_ (pow_pos hE n)
  have aux_sym_5406 : E ^ n * ((n + 1) * P ^ n * (T - Q - u)) = (n + 1) * Q ^ n * (T - Q) - (n + 1) * Q ^ n * u := by
    rw [hQ, mul_pow]
    ring
  linarith

end aux_sym_4249.AuxNs65.AuxNs5271
