module
public import Proofs.Matrix.MatrixDetZmodEqZero4

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p} {ψ : matrixZmodDef_42 p}
variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p}
  {m : matrixZmodDef_42 p → Fin r → Fin r → aux_sym_540 p} {R : matrixZmodDef_42 p → ℍ → ℍ → ℂ}

open Classical in
noncomputable def auxDef_3303 (τ : ℍ) : ℕ := if aux_sym_10519 τ = 0 then 3 else if aux_sym_10519 τ = 1728 then 2 else 1

theorem aux_eq_lem_10522 {τ τ' : ℍ} (h : aux_sym_10519 τ = aux_sym_10519 τ') : auxDef_3303 τ = auxDef_3303 τ' := by
  unfold auxDef_3303; rw [h]

theorem complex_eq_lem_505 (hO : complexDef_539) (τ : ℍ) :
    analyticOrderAt (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ) (τ : ℂ) = auxDef_3303 τ := by
  rw [hO τ]; unfold auxDef_3303; split_ifs <;> simp

theorem complex_analytic_lem_122 (hO : complexDef_539) (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ) (τ : ℂ) := by
  have h := complex_eq_lem_505 hO τ
  have aux_sym_8036 : analyticOrderAt (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ) (τ : ℂ) ≠ 0 := by
    rw [h]; unfold auxDef_3303; split_ifs <;> simp
  exact (analyticOrderAt_ne_zero.mp aux_sym_8036).1

theorem AuxNs4997.complex_analytic_of_det_lem_2 (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (τ₁ τ₂ : ℍ) : AnalyticAt ℂ (fun z : ℂ => R ψ τ₁ (ofComplex z)) (τ₂ : ℂ) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h.pos.2.ne'
  have hb : ∀ i, AnalyticAt ℂ (fun z : ℂ => b i (ofComplex z)) (τ₂ : ℂ) := fun i =>
    (UpperHalfPlane.mdifferentiable_iff.mp (h.expansion i).1).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos)
  have key : (fun z : ℂ => R ψ τ₁ (ofComplex z)) = fun z : ℂ =>
      (n : ℂ)⁻¹ * ∑ i, ∑ i', ((m ψ i i' : ℂ) * b i τ₁) * b i' (ofComplex z) := by
    funext z
    rw [← h.tensor ψ τ₁ (ofComplex z) hψ, inv_mul_cancel_left₀ hn]
  rw [key]
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun i' _ => analyticAt_const.mul (hb i'))

theorem sum_prod_eq_of_complex_lem_2 {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z₀) :
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderAt (f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    have aux_sym_8200 : (fun z => ∏ i ∈ insert a s, f i z) = f a * fun z => ∏ i ∈ s, f i z := by
      funext z; simp [Finset.prod_insert ha]
    rw [aux_sym_8200, analyticOrderAt_mul (hf a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_prod _ fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem complex_analytic_eq_lem_23 (hO : complexDef_539) (τ₁ τ₂ : ℍ) {a b d : ℕ} (ha : 0 < a)
    (hd : 0 < d) :
    AnalyticAt ℂ (fun z : ℂ => aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
        (τ₂ : ℂ) ∧
      analyticOrderAt
          (fun z : ℂ => aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
          (τ₂ : ℂ) =
        ((if aux_sym_10519 (ofComplex ((a * (τ₂ : ℂ) + b) / d)) = aux_sym_10519 τ₁ then auxDef_3303 τ₁ else 0 : ℕ) :
          ℕ∞) := by
  set L : ℂ → ℂ := fun z => ((a : ℂ) * z + b) / d with hL
  have aux_sym_5150 : (a : ℂ) / d ≠ 0 := div_ne_zero (by exact_mod_cast ha.ne') (by exact_mod_cast hd.ne')
  have h_step_10156 : L τ₂ = (((a : ℝ) / d : ℝ) : ℂ) * τ₂ + (((b : ℝ) / d : ℝ) : ℂ) := by
    simp only [hL]; push_cast; field_simp
  have hw : 0 < (L τ₂).im := by
    rw [h_step_10156]; simp only [Complex.add_im, Complex.ofReal_im, add_zero,
      Complex.mul_im, Complex.ofReal_re, zero_mul]
    have : (0 : ℝ) < a / d := by positivity
    have := τ₂.im_pos
    simp only [UpperHalfPlane.coe_im] at *
    positivity
  set w₀ : ℍ := ⟨L τ₂, hw⟩ with h_step_39079
  have hw₀ : ofComplex (L τ₂) = w₀ := ofComplex_apply_of_im_pos hw
  set φ : ℂ → ℂ := fun w => aux_sym_10519 (ofComplex w) - aux_sym_10519 τ₁ with h_step_6776
  have hφ : AnalyticAt ℂ φ (L τ₂) := by
    have h1 := complex_analytic_lem_122 hO w₀
    have h2 : φ = fun w => (aux_sym_10519 (ofComplex w) - aux_sym_10519 w₀) + (aux_sym_10519 w₀ - aux_sym_10519 τ₁) := by
      funext w; simp only [φ]; ring
    rw [h2]; exact h1.add analyticAt_const
  have h_step_30822 : HasDerivAt L ((a : ℂ) * 1 / d) (τ₂ : ℂ) :=
    (((hasDerivAt_id (τ₂ : ℂ)).const_mul (a : ℂ)).add_const (b : ℂ)).div_const (d : ℂ)
  have h_step_20551 : AnalyticAt ℂ L (τ₂ : ℂ) := by fun_prop
  have aux_sym_398 : (fun z : ℂ => aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((a * ((ofComplex z : ℍ) : ℂ) + b) / d)))
      =ᶠ[𝓝 (τ₂ : ℂ)] -(φ ∘ L) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₂.im_pos] with z hz
    have hz' : 0 < z.im := hz
    simp [φ, hL, ofComplex_apply_of_im_pos hz']
  refine ⟨((hφ.comp h_step_20551).neg).congr aux_sym_398.symm, ?_⟩
  rw [analyticOrderAt_congr aux_sym_398, analyticOrderAt_neg,
    analyticOrderAt_comp_of_deriv_ne_zero h_step_20551 (by rw [h_step_30822.deriv]; simpa using aux_sym_5150)]
  split_ifs with hj
  · have h2 : φ = fun w => aux_sym_10519 (ofComplex w) - aux_sym_10519 w₀ := by
      funext w; simp only [φ]; rw [← hw₀, hj]
    rw [h2, complex_eq_lem_505 hO w₀, aux_eq_lem_10522 (hw₀ ▸ hj)]
  · refine analyticOrderAt_eq_zero.mpr (Or.inr ?_)
    simpa [φ, sub_eq_zero] using hj

theorem complex_finset_eq_lem_6 (hO : complexDef_539) (τ₁ τ₂ : ℍ) {C : ℂ} (hC : C ≠ 0)
    (e : ℕ × ℕ × ℕ → ℕ) :
    analyticOrderAt (fun z : ℂ => C * ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ finsetDef_423 k,
      (aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x)
        (τ₂ : ℂ) =
      ((∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ finsetDef_423 k, e x *
        (if aux_sym_10519 (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = aux_sym_10519 τ₁ then auxDef_3303 τ₁ else 0) :
          ℕ) : ℕ∞) := by
  have hpos : ∀ k ∈ Finset.Icc 1 m₀, ∀ x ∈ finsetDef_423 k, 0 < x.1 ∧ 0 < x.2.2 := by
    intro k hk x hx
    simp only [finsetDef_423, Finset.mem_filter] at hx
    have aux_sym_6640 := (Finset.mem_Icc.mp hk).1
    have h := hx.2.1
    refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.pos_of_ne_zero fun h0 => ?_⟩ <;>
      simp [h0] at h <;> omega
  have hfac := fun k hk x hx =>
    complex_analytic_eq_lem_23 hO τ₁ τ₂ (b := x.2.1) (hpos k hk x hx).1 (hpos k hk x hx).2
  have hinner : ∀ k ∈ Finset.Icc 1 m₀, AnalyticAt ℂ (fun z : ℂ => ∏ x ∈ finsetDef_423 k,
      (aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x)
        (τ₂ : ℂ) := fun k hk =>
    Finset.analyticAt_fun_prod _ fun x hx => (hfac k hk x hx).1.pow _
  have aux_sym_8200 : (fun z : ℂ => C * ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ finsetDef_423 k,
      (aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x) =
      (fun _ => C) * fun z : ℂ => ∏ k ∈ Finset.Icc 1 m₀, ∏ x ∈ finsetDef_423 k,
      (aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x := rfl
  rw [aux_sym_8200, analyticOrderAt_mul analyticAt_const (Finset.analyticAt_fun_prod _ hinner),
    sum_prod_eq_of_complex_lem_2 _ _ _ hinner]
  have aux_sym_9176 : analyticOrderAt (fun _ : ℂ => C) (τ₂ : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hC)
  rw [aux_sym_9176, zero_add, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [sum_prod_eq_of_complex_lem_2 (finsetDef_423 k) (fun x (z : ℂ) =>
      (aux_sym_10519 τ₁ - aux_sym_10519 (ofComplex ((x.1 * ((ofComplex z : ℍ) : ℂ) + x.2.1) / x.2.2))) ^ e x) _
      fun x hx => (hfac k hk x hx).1.pow _, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hp := analyticOrderAt_pow (hfac k hk x hx).1 (e x)
  rw [(hfac k hk x hx).2, nsmul_eq_mul] at hp
  rw [Nat.cast_mul]
  exact hp

theorem le_of_finset_sum_lem_6 {ι : Type*} (s : Finset ι) (o : ι → ℕ∞) (L : ι → ℕ) {i : ι}
    (hi : i ∈ s) (hL : ∀ j ∈ s, (L j : ℕ∞) ≤ o j)
    (hsum : ∑ j ∈ s, o j ≤ ((∑ j ∈ s, L j : ℕ) : ℕ∞)) : o i ≤ L i := by
  classical
  rw [← Finset.add_sum_erase s o hi, ← Finset.add_sum_erase s L hi, Nat.cast_add] at hsum
  have h2 : ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) ≤ ∑ j ∈ s.erase i, o j := by
    rw [Nat.cast_sum]; exact Finset.sum_le_sum fun j hj => hL j (Finset.mem_of_mem_erase hj)
  have h3 : o i + ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) ≤
      (L i : ℕ∞) + ((∑ j ∈ s.erase i, L j : ℕ) : ℕ∞) :=
    le_trans (by gcongr) hsum
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp h3

end AuxNs3019
