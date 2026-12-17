module

public import Proofs.Measure.MeasurePrimeEventuallyLe3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

theorem aux_le_lem_4347 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R) (q l₁ l₂ : ℕ → ℕ)
def AuxNs462 (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev auxDef_4808 (v : Fin 3) (i : ℕ) : S.A.M.F := aux_sym_8806 S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.aux_sym_7793 i) v
variable {S q l₁ l₂} {c : ℝ}

theorem AuxNs462.aux_sym_8728 (h : S.AuxNs462 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.aux_decl_268 i ^ 3 := by
  filter_upwards [h.2, S.eventually_filter_le_lem_94] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem AuxNs462.delta (h : S.AuxNs462 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.aux_sym_7793 i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.aux_sym_7793 i ≤ 2 + 2 * c := by
  filter_upwards [h.aux_sym_8728, R.eventually_filter_le_lem_95] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem AuxNs462.aux_sym_798 (h : S.AuxNs462 q l₁ l₂ c) (v : Fin 3) : S.AuxNs1457 1 (S.auxDef_4808 q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 S.A.F (aux_sym_8321 (q i) (l₁ i) (l₂ i))) Unit ((S.auxDef_4808 q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.aux_sym_8728, S.tendsto_filter_lem.eventually_gt_atTop 0, R.eventually_filter_le_lem_81 c, R.eventually_filter_le_lem_81 (2 * S.c₀), R.eventually_filter_le_lem_81 1] with
    i ⟨aux_sym_4257, _, hl, _⟩ hc aux_sym_7933 aux_sym_6077 h_step_53828 t1
  obtain ⟨f, hD, w⟩ := aux_le_lem_7191 (ρ := R.aux_sym_7793 i) (l := S.lam i) S.hA (by exact_mod_cast aux_sym_7933.ne')
    (aux_lem_2400 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← aux_lem_31703] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact aux_lem_5621 _ _, hD.trans ?_⟩, w⟩
  have aux_sym_10648 : aux_sym_10020.aux_sym_2804 (aux_decl_311 S.A.toAuxStruct53 (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.aux_decl_268 i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 ?_
    rw [((log_eq_of_nnreal_lem_2 _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (aux_le_lem_5976 aux_sym_6077 t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.aux_decl_268 i ^ 2 + R.aux_decl_268 i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.aux_decl_268 i ^ 2 := by ring
    _ ≤ _ := aux_le_lem_5976 h_step_53828 t1 (by norm_num)

theorem AuxNs462.filter_dist_lem (h : S.AuxNs462 q l₁ l₂ c) : (fun i => dist (aux_decl_808 S.A (S.auxDef_4808 q l₁ l₂ · i))
    (nnrealDef_88 S.A.toAuxStruct53 (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendsto_filter_lem.const_div_atTop c
    have h₂ := S.tendsto_filter_lem.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendsto_filter_lem.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨aux_sym_4257, odd, hl, hq⟩ ⟨r, hδ⟩ aux_sym_7933 small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (aux_le_lem_4347 aux_sym_7933 (by linarith [h.1]) hq (dist_log_le_lem_7 S.hA aux_sym_4257 odd hl r hδ)).trans (by gcongr)

theorem AuxNs462.aux_sym_162 (h : S.AuxNs462 q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.aux_sym_7570 (y v)) {I : ℕ → Finset aux_sym_247}
    (hI : ∀ i, Disjoint (I i) (aux_sym_8321 (q i) (l₁ i) (l₂ i)))
    (aux_sym_10634 : ∀ i v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.aux_sym_122}
    (hw : ∀ v, S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (y v p.1)) (w v)) :
    S.aux_sym_7087 (fun p => zmodDef_288 S.A p.2 fun v => w v p ⊞₂ aux_decl_311 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => zmodDef_288 S.A p.2 (w · p) ⊞₂ nnrealDef_88 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => aux_lem_19364 (hy v)
  have aux_sym_2417 := fun v => (h.aux_sym_798 v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), aux_decl_808 S.A (fun v => y v i ⊞₂ S.auxDef_4808 q l₁ l₂ v i) =
      aux_decl_808 S.A (y · i) ⊞₂ aux_decl_808 S.A (S.auxDef_4808 q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 aux_sym_2417, eventually_all.2 fun v => (h.aux_sym_798 v).2] with i my aux_sym_2417 wf
    exact eq_of_finset_lem_87 (fun v => (my v).2.1) (fun v => (aux_sym_2417 v).2.1) (hI i) (aux_sym_10634 i) wf
  have h₁ := eventually_all.2 fun v => eventually_dist_le_of_filter_lem_2 (my v).aux_decl_426 (aux_sym_2417 v).aux_decl_426
  have h₂ := (eventually_filter_le_lem_24 le_rfl fun v => (my v).box (aux_sym_2417 v)).2
  obtain ⟨ty, h₄⟩ := eventually_filter_le_lem_24 one_le_two my
  have aux_sym_6746 := (eventually_filter_le_lem_24 one_le_two aux_sym_2417).1
  simp only [one_mul] at ty aux_sym_6746
  have h₃ := eventually_dist_le_of_filter_lem_2 ty aux_sym_6746
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.auxDef_6224 p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (aux_decl_808 S.A (S.auxDef_4808 q l₁ l₂ · p.1)) (nnrealDef_88 S.A.toAuxStruct53 (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.aux_lem_3818 _).add (h.filter_dist_lem.comp_tendsto R.tendsto_filter_lem_3))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendsto_filter_lem_3.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨aux_sym_4257, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← aux_eq_lem_14263]
  simp only [← aux_eq_lem_13001]
  exact (dist_sum_le_lem_26 p.2 add (fun v => (dist_log_le_lem_6 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end AuxStruct10

end aux_sym_4249.AuxNs1028
