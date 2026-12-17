module
public import Proofs.Measure.MeasureZmodPrimeLe85

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

theorem aux_le_lem_4347 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have e : √(9 / 2 * (c / l)) * l ^ 2 = √(9 / 2 * (c / l) * (l ^ 2) ^ 2) := by
    rw [Real.sqrt_mul' (9 / 2 * (c / l)) (by positivity : (0 : ℝ) ≤ (l ^ 2) ^ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ l ^ 2)]
  have key : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : 9 / 2 * (c / l) * (l ^ 2) ^ 2 = 9 / 2 * (l ^ 2 * (c * l)) := by field_simp
    rw [this]
    gcongr
  have sq : D ^ 2 ≤ (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 := by
    have : (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 =
        12 * δ * (√(9 / 2 * (c / l)) * l ^ 2) + 9 * δ ^ 2 := by field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 12 * δ)]
  calc D ≤ |D| := le_abs_self D
    _ ≤ _ := Real.abs_le_sqrt sq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R) (q l₁ l₂ : ℕ → ℕ)
def AuxNs462 (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev auxDef_4808 (v : Fin 3) (i : ℕ) : S.A.M.F := aux_sym_8806 S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.aux_sym_7793 i) v
variable {S q l₁ l₂} {c : ℝ}

theorem AuxNs462.aux_sym_8728 (h : S.AuxNs462 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.aux_decl_268 i ^ 3 := by
  filter_upwards [h.2, S.eventually_filter_le_lem_94] with i hi hb
  obtain ⟨-, -, -, hq⟩ := hi
  obtain ⟨-, hlt⟩ := hb
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  push_cast
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ (S.lam i : ℝ) ^ 2 * (c * S.lam i) := by gcongr
    _ = c * (S.lam i : ℝ) ^ 3 := by ring
    _ ≤ c * R.aux_decl_268 i ^ 3 := by
      have := h.1
      gcongr

theorem AuxNs462.delta (h : S.AuxNs462 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.aux_sym_7793 i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.aux_sym_7793 i ≤ 2 + 2 * c := by
  filter_upwards [h.aux_sym_8728, R.eventually_filter_le_lem_95] with i hc hb
  obtain ⟨h1, h3, -⟩ := hb
  have hr : (0 : ℝ) < R.aux_sym_7793 i := by exact_mod_cast h1
  refine ⟨by exact_mod_cast hr, ?_⟩
  have : ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) / R.aux_sym_7793 i ≤ c := by
    rw [div_le_iff₀ hr]
    exact hc.trans (mul_le_mul_of_nonneg_left h3 h.1)
  rw [mul_div_assoc]
  linarith

theorem AuxNs462.aux_sym_798 (h : S.AuxNs462 q l₁ l₂ c) (v : Fin 3) : S.AuxNs1457 1 (S.auxDef_4808 q l₁ l₂ v) ∧
    ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 S.A.F (aux_sym_8321 (q i) (l₁ i) (l₂ i))) Unit ((S.auxDef_4808 q l₁ l₂ v i).step
        a) := by
  have key : ∀ᶠ i in (R.U : Filter ℕ), (S.A.AuxNs1526 (S.auxDef_4808 q l₁ l₂ v i) ∧
      aux_sym_10033.AuxNs2652 (S.auxDef_4808 q l₁ l₂ v i) (1 * R.aux_sym_7793 i) ∧
      S.d.D (S.auxDef_4808 q l₁ l₂ v i) ≤ R.aux_decl_268 i ^ (22 + 1)) ∧
      ∀ a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 S.A.F (aux_sym_8321 (q i) (l₁ i) (l₂ i))) Unit ((S.auxDef_4808 q l₁ l₂ v
          i).step a) := by
    filter_upwards [h.2, h.aux_sym_8728, S.tendsto_filter_lem.eventually_ge_atTop 1, R.eventually_filter_le_lem_81 (S.c₀ * (c + 2)),
        R.eventually_filter_le_lem_81 1]
      with i hi h_step_32201 aux_sym_2961 h_step_34892 h1
    obtain ⟨hq, -, aux_sym_8036, -⟩ := hi
    have hl : ((S.lam i : ℕ) : ℝ≥0) ≠ 0 := by
      have : S.lam i ≠ 0 := fun e => by norm_num [e] at aux_sym_2961
      exact_mod_cast this
    obtain ⟨fin, hD, word⟩ := aux_le_lem_7191 (ρ := R.aux_sym_7793 i) S.hA hl (aux_lem_2400 (q := q i) (l₁ :=
        l₁ i) (l₂ := l₂ i) v)
    have aux_sym_2804 := ((log_eq_of_nnreal_lem_2 S.A.toAuxStruct53 (S.lam i) (q := q i) (l₁ := l₁ i) (l₂ :=
        l₂ i) (by omega) aux_sym_8036).2 v).1
    rw [aux_lem_31703] at aux_sym_2804
    simp only [AuxStruct10.auxDef_4808, aux_sym_8806, aux_lem_31703]
    refine ⟨⟨fin, by rw [one_mul]; exact aux_lem_5621 _ _, ?_⟩, word⟩
    set N := aux_sym_10020.aux_sym_2804 (aux_sym_5829 S.A.toAuxStruct53 (S.lam i) (auxDef_12153 (q i) (l₁ i) (l₂ i) v))
    have C0 := S.hA.nonneg
    have aux_sym_9222 : 1 ≤ R.aux_decl_268 i ^ 3 := one_le_pow₀ h1
    have hN : N + 1 ≤ (c + 2) * R.aux_decl_268 i ^ 3 := by nlinarith [sq_nonneg (N - 1 / 2), h.1, aux_sym_2804, h_step_32201,
        aux_sym_9222]
    calc _ ≤ S.c₀ * (N + 1) := hD
      _ ≤ S.c₀ * ((c + 2) * R.aux_decl_268 i ^ 3) := by gcongr
      _ = S.c₀ * (c + 2) * R.aux_decl_268 i ^ 3 := by ring
      _ ≤ R.aux_decl_268 i ^ (22 + 1) := aux_le_lem_5976 h_step_34892 h1 (by norm_num)
  exact ⟨key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩

theorem AuxNs462.filter_dist_lem (h : S.AuxNs462 q l₁ l₂ c) : (fun i => dist (aux_decl_808 S.A (S.auxDef_4808 q l₁ l₂ · i))
    (nnrealDef_88 S.A.toAuxStruct53 (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i :
        ℝ) := by
  set δ := 2 + 2 * c
  have t0 : Tendsto (fun i => (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp S.tendsto_filter_lem
  have lim : Tendsto (fun i => √(12 * δ * √(9 / 2 * (c / S.lam i)) + 9 * (δ /
      S.lam i) ^ 2)) (R.U : Filter ℕ) (𝓝 0) := by
    have := ((((t0.const_mul c).const_mul (9 / 2)).sqrt.const_mul (12 * δ)).add
      (((t0.const_mul δ).pow 2).const_mul 9)).sqrt
    simpa [div_eq_mul_inv] using this
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [h.delta, h.2, S.tendsto_filter_lem.eventually_gt_atTop 0,
      lim.eventually (eventually_le_nhds hε)]
    with i hd hi hl hφ
  obtain ⟨hq, ho, aux_sym_8036, hL⟩ := hi
  have d := dist_log_le_lem_7 S.hA hq ho aux_sym_8036 hd.1 hd.2
  have b := aux_le_lem_4347 (by exact_mod_cast hl) (by linarith [h.1] : (0 : ℝ) ≤
      δ) (by push_cast; exact hL) d
  push_cast at b
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact b.trans (mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg _))

theorem AuxNs462.aux_sym_162 (h : S.AuxNs462 q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.aux_sym_7570 (y v)) {I : ℕ →
    Finset aux_sym_247}
    (hI : ∀ i, Disjoint (I i) (aux_sym_8321 (q i) (l₁ i) (l₂ i)))
    (aux_sym_10634 : ∀ i v a, AuxStruct26.AuxNs457 (finsetDef_67 aux_sym_1917.AuxNs392 S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 →
             S.aux_sym_122}
    (hw : ∀ v, S.aux_sym_7087 (fun p => S.A.auxDef_6224 p.2 (y v p.1)) (w v)) :
    S.aux_sym_7087 (fun p => zmodDef_288 S.A p.2 fun v => w v p ⊞₂ aux_decl_311 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1)
        (l₂ p.1) v)
      fun p => zmodDef_288 S.A p.2 (w · p) ⊞₂ nnrealDef_88 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) :=
          by
  have my := fun v => aux_lem_19364 (hy v)
  have aux_sym_2417 := fun v => (h.aux_sym_798 v).1
  have hw' : ∀ v, (fun p => dist (S.A.auxDef_6224 p.2 (y v p.1)) (w v p)) =o[R.filterComapDef] fun p => (S.lam p.1 :
      ℝ) := hw
  have he := ((IsLittleO.sum fun v (_ : v ∈ Finset.univ) => hw' v).const_mul_left 2).add
    ((S.aux_lem_3818 (6 + 3 * (2 + 2 * c))).add (h.filter_dist_lem.comp_tendsto R.tendsto_filter_lem_3))
  have ty := eventually_filter_le_lem_24 (by norm_num) my
  have aux_sym_6746 := eventually_filter_le_lem_24 (by norm_num) aux_sym_2417
  have one : ∀ {z : ℕ → S.A.M.F}, (∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (z i) ∧ aux_sym_10033.AuxNs2652 (z i) (3 *
      (1 * R.aux_sym_7793 i)) ∧
      S.d.D (z i) ≤ R.aux_decl_268 i ^ 60) → ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (z i) ∧ aux_sym_10033.AuxNs2652 (z i) (3 *
          R.aux_sym_7793 i) ∧
      S.d.D (z i) ≤ R.aux_decl_268 i ^ 60 := fun hz => hz.mono fun _ hi => by rwa [one_mul] at hi
  have bound : ∀ᶠ p in R.filterComapDef, dist (zmodDef_288 S.A p.2 fun v => w v p ⊞₂ aux_decl_311 (S.A.res p.2) (S.lam p.1) (q
      p.1) (l₁ p.1) (l₂ p.1) v)
      (zmodDef_288 S.A p.2 (w · p) ⊞₂ nnrealDef_88 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) ≤
      2 * ∑ v, dist (S.A.auxDef_6224 p.2 (y v p.1)) (w v p) + ((6 + 3 * (2 + 2 * c)) +
        dist (aux_decl_808 S.A (S.auxDef_4808 q l₁ l₂ · p.1)) (nnrealDef_88 S.A.toAuxStruct53 (S.lam p.1) (q p.1) (l₁ p.1)
            (l₂ p.1))) := by
    filter_upwards [R.tendsto_filter_lem_3.eventually h.delta, R.tendsto_filter_lem_3.eventually h.2,
      R.tendsto_filter_lem_3.eventually (eventually_all.2 my),
          R.tendsto_filter_lem_3.eventually (eventually_all.2 fun v => (h.aux_sym_798 v).2),
      eventually_all.2 fun v => eventually_dist_le_of_filter_lem_2 (my v).aux_decl_426 (aux_sym_2417 v).aux_decl_426, ty.2,
      (eventually_filter_le_lem_24 (le_refl 2) fun v => (my v).box (aux_sym_2417 v)).2, eventually_dist_le_of_filter_lem_2 (one ty.1) (one aux_sym_6746.1)]
      with p hd hi hyi hfw h₁ h₄ h₂ h₃
    obtain ⟨hq, -, aux_sym_8036, -⟩ := hi
    have add := eq_of_finset_lem_87 (ρ := R.aux_sym_7793 p.1) (fun v => by simpa using (hyi v).2.1) (fun v => aux_lem_5621
        _ _) (hI p.1)
      (aux_sym_10634 p.1) hfw
    have := dist_sum_le_lem_26 p.2 (y := (y · p.1)) (f := (S.auxDef_4808 q l₁ l₂ · p.1))
      (u := nnrealDef_88 S.A.toAuxStruct53 (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (f' :=
          aux_decl_311 S.A.toAuxStruct53 (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (w := (w · p)) add
      (fun v => (dist_log_le_lem_6 (by omega) aux_sym_8036 hd.1 v).trans hd.2) h₁ h₂ h₃ h₄
    simpa only [aux_eq_lem_13001, aux_eq_lem_14263] using this
  exact IsBigO.trans_isLittleO (.of_bound' (bound.mono fun p hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
end AuxStruct10

end aux_sym_4249.AuxNs1028
