import Proofs.Valuation.ValuationPolyMatrixEq2
set_option autoImplicit false
set_option pp.maxSteps 9
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_1455
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
variable {T : aux_sym_6157} {m : T.aux_sym_6412} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : aux_sym_6119 m} {τ : aux_sym_2678 T}

theorem coeff_of_complex_lem_2 {σ : Type} (b : σ) (F : MvPowerSeries σ ℂ) (n : ℕ) : coeff (.single b 1) (F ^ (n + 1)) =
    (n + 1 : ℕ) * constantCoeff F ^ n * coeff (.single b 1) F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, aux_sym_7160, ih, map_pow]; push_cast; ring
theorem aux_sym_2067 (aux_sym_5325 : auxDef_9884) (aux_sym_9438 : ringHomComplexCoeffDef_4) (ptr : detComplexCoeffDef) : auxDef_7541 := by
  intro T m V p G s g Φ x I τ A π s' θ Θ σ aux_sym_1028 mp x1 dt o le aux_sym_6690 pi pb fx aux_sym_7502 aux_sym_8277 aux_sym_10903 hσ b
  obtain ⟨c, aux_sym_5026⟩ := aux_sym_1028.aux_sym_2728
  obtain ⟨lt, h_step_47251, h_step_31248⟩ := aux_lem_32747 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have aux_sym_5581 := (aux_sym_9438 T m V p G x I τ c).1 aux_sym_5026
  have aux_sym_8275 : ∀ i, m.z i ∈ T.aux_sym_35 m.Γ := fun i => (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = σ π / π := ⟨_, rfl⟩
  have h_step_7521 : ω ∈ V := (aux_lem_14276 V G.1.one_lt (by
    rw [← mul_pow_sub_one G.1.ne_zero, hω, div_pow, ← map_pow, pi, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), mul_one])).1
  have h_step_38172 : π ∈ aux_sym_4014 := mem_algebraicClosure_iff.2 (.of_pow (Nat.sub_pos_of_lt G.1.one_lt) (pi ▸ (isAlgebraic_nat p).neg))
  rw [← hω]
  refine aux_lem_338 V G.1 lt _ (fun b d => ⟨?_, mul_mem (inv_mem (natCast_mem _ p)) (sub_mem (aux_sym_5581 _ _) (mul_mem (aux_sym_5026 _) (aux_sym_5581 _ _)))⟩) dt _
    (fun d => sub_mem (sub_mem (aux_sym_7502 _ _) (mul_mem (c.1.1 _) (aux_sym_7502 _ _))) (ite_mem.2 ⟨fun _ => h_step_7521, fun _ => zero_mem _⟩)) fun S hS => ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.1.ne_zero
    have m0 := mp (I b.succ) (I 0) 0
    have m1 := mp (I b.succ) (I 0) (.single d.succ 1)
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, aux_sym_7160, coeff_of_complex_lem_2, c.2.2.1, aux_sym_1028.pb.1 x, aux_sym_1028.pb.2, x1,
      coeff_eq_lem_162 c _ 0, if_neg (Fin.succ_ne_zero d)] at m0 m1
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem m1 (mul_mem (pow_mem (c.1.1 (I b.succ)) n) (aux_sym_6690 _ (aux_sym_961 (le.trans inf_le_left)
      (aux_sym_5491 m V (I b.succ)).2) (.single d.succ 1)))) (mul_mem m0 ((aux_sym_1028.fr (I 0)).1 (.single d.succ 1))))
    simp only [Matrix.smul_apply, smul_eq_mul, aux_sym_3558, of_apply, aux_sym_5491]
    field_simp
    ring
  obtain ⟨y, ⟨a, ha, t, e⟩, ry, aux_sym_6827⟩ := ptr T m V p G s g Φ x I τ A π S aux_sym_1028 mp x1 dt o (le.trans inf_le_left) aux_sym_6690 pi hS
  obtain ⟨t', ht⟩ := hσ a ha
  rw [← e, T.aux_sym_1126, inv_smul_smul, T.aux_sym_1126] at ht
  obtain ⟨u, hu⟩ : ∃ u : T.R → ℂ, ∀ f, u f = (T.ev y f - T.ev x f) / π := ⟨_, fun _ => rfl⟩
  simp only [← hu] at aux_sym_6827
  have h_step_20920 : ∀ f ∈ T.aux_sym_35 A, aux_sym_4592 V (τ f) → u f ∈ V := fun f h i => sub_add_cancel (u f) _ ▸ add_mem (aux_lem_8408 (aux_sym_6827 f h i))
    (sum_mem fun d _ => mul_mem (i _) (hS d).1)
  have aux_sym_7014 : ∀ i, m.z i ∈ T.aux_sym_35 A := fun i a k => aux_sym_8275 i a (le k).1
  have aux_sym_619 : ∀ i, aux_sym_4592 V (τ (m.z i)) := fun i => aux_sym_6690 _ (aux_sym_961 (le.trans inf_le_left) (aux_sym_5491 m V i).2)
  have aux_sym_2634 : ∀ i, Θ (m.z i) ∈ T.aux_sym_35 A := fun i a k => aux_sym_10978 aux_sym_5325 pb (aux_sym_8275 i _ (le k).2)
  have aux_sym_6786 : ∀ i, V.valuation (σ (u (m.z i)) - u (m.z i)) < 1 := fun i => by
    simpa only [pow_one] using aux_sym_8277 _ (h_step_20920 _ (aux_sym_7014 i) (aux_sym_619 i)) (mem_algebraicClosure_iff.1 (hu _ ▸ div_mem (sub_mem (ry i) (aux_sym_5026 i)) h_step_38172))
  have sV : ∀ i, σ (u (m.z i)) ∈ V := fun i => sub_add_cancel (σ (u (m.z i))) _ ▸ add_mem (aux_lem_8408 (aux_sym_6786 i)) (h_step_20920 _ (aux_sym_7014 i) (aux_sym_619 i))
  have h_step_12309 := fun i => h_step_20920 _ (aux_sym_2634 i) (aux_sym_7502 i)
  have aux_sym_5336 : ∀ i, σ t.1 * (T.ev x (m.z i) + ω * π * σ (u (m.z i))) * s'.1 = t' * t.1 * (T.ev x (m.z i) + π * u (Θ (m.z i))) := fun i => by
    have a1 : T.ev (t • y) (m.z i) = _ := m.aux_sym_7014 i t y
    have a2 : T.ev (t • θ • y) (m.z i) = _ := m.aux_sym_7014 i t _
    have a3 : T.ev (s' • θ • y) (m.z i) = _ := m.aux_sym_7014 i s' _
    have := ht i
    rw [a1, a2, map_mul, pow_one] at this
    rw [hω, div_mul_cancel₀ _ h_step_47251, ← map_mul, hu, hu, mul_div_cancel₀ _ h_step_47251, mul_div_cancel₀ _ h_step_47251, map_sub, aux_sym_10903, pb x, fx,
      add_sub_cancel, add_sub_cancel, this, pb, a3]
    ring
  have aux_sym_5555 := aux_sym_5336 (I 0)
  have aux_sym_3657 := aux_sym_5336 (I b.succ)
  have e0 := aux_sym_6827 _ (aux_sym_7014 (I 0)) (aux_sym_619 _)
  have aux_sym_8738 := aux_sym_6827 _ (aux_sym_7014 (I b.succ)) (aux_sym_619 _)
  simp only [coeff_eq_lem_162 c, Fin.succ_ne_zero, Fin.succ_inj, if_false, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e0 aux_sym_8738
  have aux_sym_9279 := c.1.1 (I b.succ)
  refine Eq.trans_lt (congrArg _ ?_) (V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (aux_lem_2140 (aux_sym_6827 _ (aux_sym_2634 (I 0)) (aux_sym_7502 _)) aux_sym_9279) (aux_sym_6827 _ (aux_sym_2634 (I b.succ)) (aux_sym_7502 _))) (aux_lem_2140 (V.valuation.map_add_lt (aux_sym_6786 (I b.succ)) aux_sym_8738) h_step_7521))
    (aux_lem_2140 (V.valuation.map_add_lt (aux_sym_6786 (I 0)) e0) (mul_mem aux_sym_9279 h_step_7521))) (aux_lem_2140 h_step_31248 (mul_mem h_step_7521 (sub_mem
      (mul_mem (sV (I b.succ)) (h_step_12309 (I 0))) (mul_mem (sV (I 0)) (h_step_12309 (I b.succ)))))))
  simp only [dotProduct, aux_sym_3558, of_apply, sub_mul _ _ (S _), Finset.sum_sub_distrib, mul_assoc (T.ev x _), ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 t.ne_zero) s'.ne_zero) h_step_47251) ?_
  rw [x1] at aux_sym_5555
  linear_combination (T.ev x (m.z (I b.succ)) + π * u (Θ (m.z (I b.succ)))) * aux_sym_5555 - (1 + π * u (Θ (m.z (I 0)))) * aux_sym_3657

end aux_sym_6671.aux_sym_3000.aux_sym_1455
