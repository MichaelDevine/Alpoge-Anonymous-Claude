import Proofs.ComplexAnalytic.FAckermannBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.F.CombinatoricsGraphNs112

noncomputable section

open Filter Topology Polynomial

def IsPolyDegSumLtPred (d : ℕ) (c : Fin d → ℂ) : ℂ[X] := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

theorem poly_deg_sum_lt_lem (d : ℕ) (c : Fin d → ℂ) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ d : ℂ[X]).degree := by
  rw [degree_X_pow]
  exact degree_sum_fin_lt c

theorem nat_deg_eq_lem_104 (d : ℕ) (c : Fin d → ℂ) : (IsPolyDegSumLtPred d c).Monic :=
  (monic_X_pow d).add_of_left (poly_deg_sum_lt_lem d c)

theorem deg_nat_deg_sum_eq_lem (d : ℕ) (c : Fin d → ℂ) : (IsPolyDegSumLtPred d c).natDegree = d := by
  unfold IsPolyDegSumLtPred
  rw [natDegree_add_eq_left_of_degree_lt (poly_deg_sum_lt_lem d c), natDegree_X_pow]

theorem combinatorics_graph_prop_of_sum_lem_4 (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    (IsPolyDegSumLtPred d c).eval z = z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) := by
  simp [IsPolyDegSumLtPred, eval_finsetSum]

def IsSumIffPred28 (d : ℕ) (c : Fin d → ℂ) : Finset ℂ := (IsPolyDegSumLtPred d c).roots.toFinset

theorem combinatorics_graph_eq_zero_of_sum_lem_6 (d : ℕ) (c : Fin d → ℂ) (z : ℂ) :
    z ∈ IsSumIffPred28 d c ↔ z ^ d + ∑ i : Fin d, c i * z ^ (i : ℕ) = 0 := by
  rw [IsSumIffPred28, Multiset.mem_toFinset, mem_roots (nat_deg_eq_lem_104 d c).ne_zero, IsRoot, combinatorics_graph_prop_of_sum_lem_4]

theorem card_norm_le_lem_42 (d : ℕ) (c : Fin d → ℂ) : (IsSumIffPred28 d c).card ≤ d :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg_nat_deg_sum_eq_lem d c).le)

theorem card_norm_le_lem_36 (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (s : Multiset ℂ) :
    (∀ a ∈ s, δ ≤ ‖z - a‖) → δ ^ Multiset.card s ≤ ‖(s.map fun a => z - a).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    calc δ ^ Multiset.card s * δ ≤ ‖(s.map fun a => z - a).prod‖ * ‖z - a‖ :=
          mul_le_mul h2 h1 hδ (norm_nonneg _)
      _ = ‖z - a‖ * ‖(s.map fun a => z - a).prod‖ := mul_comm _ _

theorem norm_exists_of_nat_deg_lem_4 (d : ℕ) (hd : 1 ≤ d) (c : Fin d → ℂ) (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ‖(IsPolyDegSumLtPred d c).eval z‖ ≤ δ ^ d) : ∃ ρ ∈ IsSumIffPred28 d c, ‖z - ρ‖ ≤ δ := by
  classical
  have hm := nat_deg_eq_lem_104 d c
  have hcard : Multiset.card (IsPolyDegSumLtPred d c).roots = (IsPolyDegSumLtPred d c).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have coeff_ne_zero_of_val_lem : (IsSumIffPred28 d c).Nonempty := by
    rw [IsSumIffPred28, Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero, deg_nat_deg_sum_eq_lem] at hcard
    omega
  obtain ⟨ρ, hρ, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image (IsSumIffPred28 d c) (fun a => ‖z - a‖) coeff_ne_zero_of_val_lem
  refine ⟨ρ, hρ, ?_⟩
  have mvpoly_poly_tot_deg_le_lem_206 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (IsPolyDegSumLtPred d c).eval z = ((IsPolyDegSumLtPred d c).roots.map fun a => z - a).prod := by
    conv_lhs => rw [← mvpoly_poly_tot_deg_le_lem_206]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have IsSumExistsPred28 := card_norm_le_lem_36 z ‖z - ρ‖ (norm_nonneg _) (IsPolyDegSumLtPred d c).roots
    (fun a ha => artin_galois_exists_of_submodule_matrix_lem a (Multiset.mem_toFinset.mpr ha))
  rw [hcard, deg_nat_deg_sum_eq_lem, ← matrix_linear_eq_of_mvpoly_poly_lem_12] at IsSumExistsPred28
  exact le_of_pow_le_pow_left₀ (by omega) hδ (IsSumExistsPred28.trans h)

def MatrixLinearNs812 (T : ℕ → ℝ) (ρ : ℕ → ℝ) : Prop := ∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ρ m ≤ T m ^ (-C)

theorem combinatorics_graph_le_lem_98 {T k C : ℝ} (hT : 0 < T) (hk : k ≤ T) : k * T ^ (-(C + 1)) ≤ T ^ (-C) := by
  calc k * T ^ (-(C + 1)) ≤ T * T ^ (-(C + 1)) :=
        mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hT.le _)
    _ = T ^ (-C) := by
        rw [show -C = 1 + -(C + 1) by ring, Real.rpow_add hT, Real.rpow_one]

theorem combinatorics_graph_eq_of_tendsto_lem {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {ρ : ℕ → ℝ} (hρ : MatrixLinearNs812 T ρ)
    (k : ℝ) (hk : 0 ≤ k) : MatrixLinearNs812 T (fun m => k * ρ m) := by
  intro C
  filter_upwards [hρ (C + 1), hT.eventually_ge_atTop (max k 1)] with m h1 h2
  have val_fld_2864 : 0 < T m := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h2)
  exact (mul_le_mul_of_nonneg_left h1 hk).trans (combinatorics_graph_le_lem_98 val_fld_2864 ((le_max_left _ _).trans h2))

theorem combinatorics_graph_eq_of_tendsto_lem_4 {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {ρ σ : ℕ → ℝ} (hρ : MatrixLinearNs812 T ρ) (hσ : MatrixLinearNs812 T σ) :
    MatrixLinearNs812 T (fun m => ρ m + σ m) := by
  intro C
  filter_upwards [hρ (C + 1), hσ (C + 1), hT.eventually_ge_atTop 2] with m h1 h2 h3
  have val_fld_2864 : 0 < T m := by linarith
  have := combinatorics_graph_le_lem_98 (C := C) val_fld_2864 h3
  linarith

theorem tendsto_sum_mem_lem_12 {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) : MatrixLinearNs812 T (fun _ => 0) := by
  intro C
  filter_upwards [hT.eventually_ge_atTop 0] with m h
  exact Real.rpow_nonneg h _

theorem sum_mem_of_tendsto_lem {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {ι : Type} (s : Finset ι)
    (ρ : ι → ℕ → ℝ) (h : ∀ i ∈ s, MatrixLinearNs812 T (ρ i)) : MatrixLinearNs812 T (fun m => ∑ i ∈ s, ρ i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_sum_mem_lem_12 hT
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact combinatorics_graph_eq_of_tendsto_lem_4 hT (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem combinatorics_graph_eq_of_tendsto_lem_2 {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {ρ : ℕ → ℝ} (hρ : MatrixLinearNs812 T ρ)
    (h0 : ∀ m, 0 ≤ ρ m) (a : ℝ) (ha : 0 < a) : MatrixLinearNs812 T (fun m => ρ m ^ a) := by
  intro C
  filter_upwards [hρ (C / a), hT.eventually_ge_atTop 0] with m h1 h2
  calc ρ m ^ a ≤ (T m ^ (-(C / a))) ^ a := Real.rpow_le_rpow (h0 m) h1 ha.le
    _ = T m ^ (-C) := by
        rw [← Real.rpow_mul h2]
        congr 1
        field_simp

theorem combinatorics_graph_eventually_of_tendsto_lem_2 {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ m in PolynomialRingsNs2228, T m ^ (-a) < ε :=
  ((tendsto_rpow_neg_atTop ha).comp hT).eventually (gt_mem_nhds hε)

theorem combinatorics_graph_prop_lem_198 {N ℓ s : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : IsCoreArithmeticPropPred16 T S s π A P) : IsComplexAnalyticPropPred2 A P :=
  ⟨h.1, fun j => ⟨(h.2.2 j).1, (h.2.2 j).2.1, (h.2.2 j).2.2.1⟩⟩

theorem combinatorics_graph_eq_zero_lem_586 {N : ℕ} (u : Fin N → ℂ) : IsCoreArithmeticLtPred56 N u = 0 := by
  funext i
  simp [IsCoreArithmeticLtPred56, i.isLt]

theorem combinatorics_graph_eq_lem_4278 {r p N : ℕ} (j : Fin N) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.2 j) 0 :=
  ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
    (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt 0

theorem sum_eventually_lem_4 (hF : IsSumEventuallyPred14) {N ℓ : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin N → π.W N → ℂ}
    (h : IsCoreArithmeticPropPred16 T S N π A P) :
    ∃ (d : Fin N → ℕ) (c : ∀ j, Fin (d j) → π.W N → ℂ), (∀ j i, AnalyticAt ℂ (c j i) 0) ∧
      ∀ᶠ w in 𝓝 (0 : π.W N), (∀ j, P j w = 0) → ∀ j,
        w.2.2 j ^ d j + ∑ i, c j i (w.1, w.2.1, 0) * w.2.2 j ^ (i : ℕ) = 0 := by
  choose d c hc matrix_linear_eq_of_mvpoly_poly_lem_12 using fun j : Fin N =>
    hF π.r π.p N N A P (combinatorics_graph_prop_lem_198 h) (fun w => w.2.2 j) (combinatorics_graph_eq_lem_4278 j)
  refine ⟨d, c, fun j i => (hc j i).1, ?_⟩
  filter_upwards [Filter.eventually_all.2 matrix_linear_eq_of_mvpoly_poly_lem_12,
    Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => (hc j i).2] with w h1 h2 hP j
  have e : ∀ i, c j i w = c j i (w.1, w.2.1, 0) := fun i => by
    have := h2 j i
    simp only [combinatorics_graph_eq_zero_lem_586, map_zero] at this
    exact this
  have := h1 j hP
  rw [Finset.sum_congr rfl (fun i _ => by rw [e i])] at this
  exact this

theorem combinatorics_graph_eq_zero_lem_468 {N ℓ s : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ}
    {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    (h : IsCoreArithmeticPropPred16 T S s π A P) : ArtinGaloisNs2186 S (fun m x => ∀ j, P j (π.arg m x) = 0) :=
  (Filter.eventually_all.2 fun j => (h.2.2 j).2.2.2).mono fun _ hm x hx j => (hm j x hx).1

theorem norm_lt_of_tendsto_lem {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) {S : ArtinGaloisNs56 N ℓ} {π : ConvexMeasureNs1122 ℓ}
    (hB : Base T S) (hA : ConvexMeasureNs1540 T π S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ‖π.arg m x‖ < ε := by
  obtain ⟨η, hη, hb⟩ := hB
  filter_upwards [Metric.tendsto_nhds.mp π.tendsto_eventually_lem_16 ε hε, hb, hA 1, combinatorics_graph_eventually_of_tendsto_lem_2 hT hη hε,
    combinatorics_graph_eventually_of_tendsto_lem_2 hT one_pos hε] with m h1 h2 h3 h4 h5 x hx
  rw [ConvexMeasureNs1122.arg, Prod.norm_def, Prod.norm_def]
  rw [dist_zero_right] at h1
  exact max_lt h1 (max_lt ((h3 x hx).trans_lt h5) ((h2 x hx).trans_lt h4))

theorem norm_le_lem_818 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) : ‖((a, b, (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))

theorem norm_le_lem_70 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) (t : γ) :
    ‖((a, (0 : β), (0 : γ)) : α × β × γ)‖ ≤ ‖(a, b, t)‖ := by
  simp only [Prod.norm_def, norm_zero]
  exact max_le_max le_rfl (max_le_max (norm_nonneg _) (norm_nonneg _))

theorem norm_eq_lem_420 {α β γ : Type} [NormedAddCommGroup α] [NormedAddCommGroup β]
    [NormedAddCommGroup γ] (a : α) (b : β) :
    dist ((a, (0 : β), (0 : γ)) : α × β × γ) (a, b, 0) = ‖b‖ := by
  rw [dist_eq_norm]
  simp [Prod.norm_def]

theorem IsArtinGaloisEqPred1888 (hF : IsSumEventuallyPred14) : IsTendstoEqZeroPred := by
  intro _ N ℓ T hT S π A P hℓ val_fld_6034 h_exists_hyp_322 h_step_hyp_20566
  subst hℓ
  obtain ⟨d, c, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := sum_eventually_lem_4 hF h_step_hyp_20566
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨η, hη, h_eq_hyp_6070⟩ := val_fld_6034
  have hK : ∀ᶠ m in PolynomialRingsNs2228, ((S m).card : ℝ) ≤ ∏ j, (d j : ℝ) := by
    filter_upwards [norm_lt_of_tendsto_lem hT h_exists_hyp_322 h_step_hyp_20566.2.1 hε, combinatorics_graph_eq_zero_lem_468 h_step_hyp_20566] with m h1 h2
    let R : Fin N → Finset ℂ := fun j => IsSumIffPred28 (d j) (fun i => c j i (π.lam m, π.nu_2 m 0, 0))
    have hmaps : ∀ x ∈ S m, x.1 ∈ Fintype.piFinset R := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro j
      have hx2 : x.2 = 0 := Subsingleton.elim _ _
      have := hball (y := π.arg m x) (by rw [dist_zero_right]; exact h1 x hx) (h2 x hx) j
      simp only [R, combinatorics_graph_eq_zero_of_sum_lem_6]
      simpa [ConvexMeasureNs1122.arg, hx2] using this
    have hinj : Set.InjOn Prod.fst (S m : Set (X N 0)) :=
      fun x _ y _ h => Prod.ext h (Subsingleton.elim _ _)
    have h3 : (S m).card ≤ ∏ j, d j := by
      refine (Finset.card_le_card_of_injOn Prod.fst (fun x hx => hmaps x hx) hinj).trans ?_
      rw [Fintype.card_piFinset]
      exact Finset.prod_le_prod' fun j _ => card_norm_le_lem_42 _ _
    exact_mod_cast h3
  have h_prod_eq_hyp_6 := ((tendsto_rpow_atTop hη).comp hT).eventually_gt_atTop (∏ j, (d j : ℝ))
  obtain ⟨m, h1, h2, h3⟩ := (h_eq_hyp_6070.and (hK.and h_prod_eq_hyp_6)).exists
  simp only [Function.comp] at h3
  linarith

theorem norm_le_of_sum_lem_46 (d : ℕ) (matrix_deriv_coeff_eq_lem IsCoreArithmeticLtPred24 : Fin d → ℂ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (coreArithmeticDef_2274 : z ^ d + ∑ i, matrix_deriv_coeff_eq_lem i * z ^ (i : ℕ) = 0) (L : ℝ) (hL : ∀ i, ‖IsCoreArithmeticLtPred24 i - matrix_deriv_coeff_eq_lem i‖ ≤ L) :
    ‖(IsPolyDegSumLtPred d IsCoreArithmeticLtPred24).eval z‖ ≤ d * L := by
  rw [combinatorics_graph_prop_of_sum_lem_4]
  have e1 : z ^ d + ∑ i, IsCoreArithmeticLtPred24 i * z ^ (i : ℕ) = ∑ i, (IsCoreArithmeticLtPred24 i - matrix_deriv_coeff_eq_lem i) * z ^ (i : ℕ) := by
    calc z ^ d + ∑ i, IsCoreArithmeticLtPred24 i * z ^ (i : ℕ)
        = (z ^ d + ∑ i, IsCoreArithmeticLtPred24 i * z ^ (i : ℕ)) - (z ^ d + ∑ i, matrix_deriv_coeff_eq_lem i * z ^ (i : ℕ)) := by
          rw [coreArithmeticDef_2274, sub_zero]
      _ = ∑ i, (IsCoreArithmeticLtPred24 i - matrix_deriv_coeff_eq_lem i) * z ^ (i : ℕ) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          simp [sub_mul]
  rw [e1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(IsCoreArithmeticLtPred24 i - matrix_deriv_coeff_eq_lem i) * z ^ (i : ℕ)‖ ≤ ∑ _i : Fin d, L := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        calc ‖IsCoreArithmeticLtPred24 i - matrix_deriv_coeff_eq_lem i‖ * ‖z‖ ^ (i : ℕ) ≤ L * 1 :=
              mul_le_mul (hL i) (pow_le_one₀ (norm_nonneg _) hz) (by positivity)
                ((norm_nonneg _).trans (hL i))
          _ = L := mul_one L
    _ = d * L := by simp


theorem combinatorics_graph_le_of_tendsto_lem {α : Type} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ℕ → Finset α)
    (f : ℕ → α → ℝ) (hf : ∀ m x, 0 ≤ f m x)
    (h : ∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, f m x ≤ T m ^ (-C)) :
    ∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ (∀ m, ∀ x ∈ S m, f m x ≤ e m) ∧ MatrixLinearNs812 T e := by
  classical
  refine ⟨fun m => if hS : (S m).Nonempty then (S m).sup' hS (f m) else 0, fun m => ?_,
    fun m x hx => ?_, fun C => ?_⟩
  · dsimp only
    split_ifs with hS
    · obtain ⟨x, hx⟩ := hS
      exact (hf m x).trans (Finset.le_sup' (f m) hx)
    · exact le_rfl
  · dsimp only
    rw [dif_pos ⟨x, hx⟩]
    exact Finset.le_sup' (f m) hx
  · filter_upwards [h C, hT.eventually_ge_atTop 0] with m hm h0
    split_ifs with hS
    · exact Finset.sup'_le hS _ fun x hx => hm x hx
    · exact Real.rpow_nonneg h0 _

theorem finrankExpDef {N : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) (d : Fin N → ℕ) (WittSubspaceNs754 : ℝ)
    (h_le_hyp_14688 : 0 ≤ WittSubspaceNs754) (e : ℕ → ℝ) (he0 : ∀ m, 0 ≤ e m) (h_step_hyp_10876 : MatrixLinearNs812 T e) :
    ∃ ρ : ℕ → ℝ, MatrixLinearNs812 T ρ ∧ (∀ m, 0 ≤ ρ m) ∧
      ∀ j m, 1 ≤ d j → ((d j : ℝ) * WittSubspaceNs754 * e m) ^ (1 / (d j : ℝ)) ≤ ρ m := by
  have hnn : ∀ (k : ℕ) m, 0 ≤ (k : ℝ) * WittSubspaceNs754 * e m := fun k m =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_14688) (he0 m)
  refine ⟨fun m => ∑ j, (((max (d j) 1 : ℕ) : ℝ) * WittSubspaceNs754 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)),
    ?_, fun m => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hnn _ m) _, fun j m hd => ?_⟩
  · refine sum_mem_of_tendsto_lem hT _ _ fun j _ => combinatorics_graph_eq_of_tendsto_lem_2 hT
      (combinatorics_graph_eq_of_tendsto_lem hT h_step_hyp_10876 _ (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_14688))
      (fun m => hnn _ m) _ (by positivity)
  · have h1 := Finset.single_le_sum
      (f := fun j => (((max (d j) 1 : ℕ) : ℝ) * WittSubspaceNs754 * e m) ^ (1 / ((max (d j) 1 : ℕ) : ℝ)))
      (fun j _ => Real.rpow_nonneg (hnn _ m) _) (Finset.mem_univ j)
    simp only [max_eq_left hd] at h1
    exact h1

theorem norm_le_of_card_lem_4 {N ℓ : ℕ} (S : Finset (X N ℓ)) (R : Fin N → Finset ℂ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (K0 : ℝ) (hcard : ((Fintype.piFinset R).card : ℝ) ≤ K0)
    (PP : ∀ x ∈ S, ∀ j, ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ) :
    ∃ F ⊆ S, (S.card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ := by
  classical
  let g : X N ℓ → Fin N → ℂ := fun x j =>
    if h : ∃ r ∈ R j, ‖x.1 j - r‖ ≤ ρ then h.choose else 0
  have hg : ∀ x ∈ S, ∀ j, g x j ∈ R j ∧ ‖x.1 j - g x j‖ ≤ ρ := fun x hx j => by
    simp only [g, dif_pos (PP x hx j)]
    exact (PP x hx j).choose_spec
  have hmaps : ∀ x ∈ S, g x ∈ Fintype.piFinset R := fun x hx => by
    rw [Fintype.mem_piFinset]; exact fun j => (hg x hx j).1
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨∅, Finset.empty_subset _, by simp [hS], 0, by simp⟩
  · obtain ⟨x0, hx0⟩ := hS
    have ht : (Fintype.piFinset R).Nonempty := ⟨g x0, hmaps x0 hx0⟩
    obtain ⟨sumDef_200, -, hy0⟩ := Finset.exists_max_image (Fintype.piFinset R)
      (fun y => (S.filter fun x => g x = y).card) ht
    refine ⟨S.filter fun x => g x = sumDef_200, Finset.filter_subset _ _, ?_, sumDef_200, ?_⟩
    · have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := S) (t := Fintype.piFinset R)
        (fun x hx => hmaps x hx)
      have hle : S.card ≤ (Fintype.piFinset R).card * (S.filter fun x => g x = sumDef_200).card := by
        rw [hsum]
        calc ∑ b ∈ Fintype.piFinset R, (S.filter fun x => g x = b).card
            ≤ ∑ _b ∈ Fintype.piFinset R, (S.filter fun x => g x = sumDef_200).card :=
              Finset.sum_le_sum hy0
          _ = (Fintype.piFinset R).card * (S.filter fun x => g x = sumDef_200).card := by simp
      have hle' : (S.card : ℝ) ≤
          ((Fintype.piFinset R).card : ℝ) * (S.filter fun x => g x = sumDef_200).card := by
        exact_mod_cast hle
      exact hle'.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [pi_norm_le_iff_of_nonneg hρ]
      intro j
      have := (hg x hx.1 j).2
      rw [hx.2] at this
      simpa using this

theorem polynomial_rings_eq_of_mvpoly_poly_lem_2 {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T PolynomialRingsNs2228 atTop) (S : ArtinGaloisNs56 N ℓ) (val_fld_6034 : ContainsSpecialLinear T S)
    (K0 : ℝ) (hK0 : 0 ≤ K0) (ρ : ℕ → ℝ) (h_step_hyp_58112 : MatrixLinearNs812 T ρ)
    (h_step_hyp_55074 : ∀ᶠ m in PolynomialRingsNs2228, ∃ F ⊆ S m, ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧
      ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m) :
    ∃ S' : ArtinGaloisNs56 N ℓ, ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧
      ∀ C : ℝ, ∀ᶠ m in PolynomialRingsNs2228, ∃ t0 : Fin N → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C) := by
  classical
  let CoreArithmeticNs3170 : ℕ → Finset (X N ℓ) → Prop := fun m F => F ⊆ S m ∧
    ((S m).card : ℝ) ≤ (K0 + 1) * F.card ∧ ∃ w : Fin N → ℂ, ∀ x ∈ F, ‖x.1 - w‖ ≤ ρ m
  have hG : ∀ᶠ m in PolynomialRingsNs2228, ∃ F, CoreArithmeticNs3170 m F :=
    h_step_hyp_55074.mono fun m ⟨F, h1, h2, h3⟩ => ⟨F, h1, h2, h3⟩
  let S' : ArtinGaloisNs56 N ℓ := fun m => if h : ∃ F, CoreArithmeticNs3170 m F then h.choose else ∅
  refine ⟨S', fun m => ?_, ?_, fun C => ?_⟩
  · simp only [S']
    split_ifs with h
    · exact h.choose_spec.1
    · exact Finset.empty_subset _
  · obtain ⟨η, hη, h_eq_hyp_6070⟩ := val_fld_6034
    refine ⟨η / 2, by positivity, ?_⟩
    filter_upwards [h_eq_hyp_6070, hG, hT.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (half_pos hη)).comp hT).eventually_ge_atTop (K0 + 1)] with m h1 h2 h3 h4
    simp only [Function.comp] at h4
    have hS' : S' m = h2.choose := dif_pos h2
    obtain ⟨-, hcard, -⟩ := h2.choose_spec
    rw [hS']
    have hsplit : T m ^ η = T m ^ (η / 2) * T m ^ (η / 2) := by
      rw [← Real.rpow_add h3]; ring_nf
    have hpos : 0 < K0 + 1 := by linarith
    have h5 : T m ^ (η / 2) * (K0 + 1) ≤ (h2.choose.card : ℝ) * (K0 + 1) := by
      calc T m ^ (η / 2) * (K0 + 1) ≤ T m ^ (η / 2) * T m ^ (η / 2) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h3.le _)
        _ = T m ^ η := hsplit.symm
        _ ≤ (S m).card := h1
        _ ≤ (K0 + 1) * h2.choose.card := hcard
        _ = (h2.choose.card : ℝ) * (K0 + 1) := mul_comm _ _
    exact le_of_mul_le_mul_right h5 hpos
  · filter_upwards [h_step_hyp_58112 C] with m hm
    by_cases h : ∃ F, CoreArithmeticNs3170 m F
    · obtain ⟨w, hw⟩ := h.choose_spec.2.2
      refine ⟨w, fun x hx => ?_⟩
      have hx' : x ∈ h.choose := by simpa only [S', dif_pos h] using hx
      exact (hw x hx').trans hm
    · refine ⟨0, fun x hx => ?_⟩
      simp [S', dif_neg h] at hx

theorem combinatorics_graph_eq_lem_1598 (hF : IsSumEventuallyPred14) : IsTendstoNormEventuallyPred4 := by
  classical
  intro _ N ℓ T hT S π A P val_fld_6034 h_exists_hyp_322 h_step_hyp_20566
  obtain ⟨d, c, hc, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := sum_eventually_lem_4 hF h_step_hyp_20566
  have hlip : ∀ j i, ∃ K : NNReal, ∃ U ∈ 𝓝 (0 : π.W N), LipschitzOnWith K (c j i) U :=
    fun j i => ((hc j i).contDiffAt (n := 1)).exists_lipschitzOnWith
  choose K U hU hL using hlip
  obtain ⟨ε0, hε0, hball⟩ := Metric.eventually_nhds_iff.mp
    (matrix_linear_eq_of_mvpoly_poly_lem_12.and (Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i => hU j i))
  obtain ⟨WittSubspaceNs754, h_le_hyp_14688, h_le_hyp_2772⟩ : ∃ WittSubspaceNs754 : ℝ, 0 ≤ WittSubspaceNs754 ∧ ∀ j i, (K j i : ℝ) ≤ WittSubspaceNs754 :=
    ⟨∑ j, ∑ i, (K j i : ℝ), by positivity, fun j i =>
      (Finset.single_le_sum (f := fun i => (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun j => ∑ i, (K j i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ j))⟩
  obtain ⟨e, he0, h_step_hyp_8486, h_step_hyp_10876⟩ := combinatorics_graph_le_of_tendsto_lem hT S (fun m x => ‖π.nu_2 m x.2‖)
    (fun _ _ => norm_nonneg _) h_step_hyp_20566.2.1
  obtain ⟨ρ, h_step_hyp_58112, h_lt_hyp_894, h_step_hyp_50710⟩ := finrankExpDef hT d WittSubspaceNs754 h_le_hyp_14688 e he0 h_step_hyp_10876
  let R : Fin N → ℕ → Finset ℂ := fun j m => IsSumIffPred28 (d j) (fun i => c j i (π.lam m, 0, 0))
  have key : ∀ m, ∀ x ∈ S m, ‖π.arg m x‖ < min ε0 1 → (∀ j, P j (π.arg m x) = 0) →
      ∀ j, ∃ r ∈ R j m, ‖x.1 j - r‖ ≤ ρ m := by
    intro m x hx hxa hP j
    have hnorm : ‖π.arg m x‖ = ‖((π.lam m, π.nu_2 m x.2, x.1) : π.W N)‖ := rfl
    have ha : dist (π.arg m x) 0 < ε0 := by
      rw [dist_zero_right]; exact hxa.trans_le (min_le_left _ _)
    have coreArithmeticDef_2274 := (hball ha).1 hP j
    simp only [ConvexMeasureNs1122.arg] at coreArithmeticDef_2274
    have hlt : ‖π.arg m x‖ < ε0 := hxa.trans_le (min_le_left _ _)
    have hn1 : ‖((π.lam m, π.nu_2 m x.2, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((norm_le_lem_818 _ _ _).trans_eq hnorm.symm) hlt
    have hn2 : ‖((π.lam m, 0, 0) : π.W N)‖ < ε0 :=
      lt_of_le_of_lt ((norm_le_lem_70 _ (π.nu_2 m x.2) x.1).trans_eq hnorm.symm) hlt
    have ha' : ∀ i, ((π.lam m, π.nu_2 m x.2, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, π.nu_2 m x.2, 0) : π.W N)) (by rw [dist_zero_right]; exact hn1)).2 j i
      exact h
    have hb : ∀ i, ((π.lam m, 0, 0) : π.W N) ∈ U j i := fun i => by
      have h := (hball (y := ((π.lam m, 0, 0) : π.W N)) (by rw [dist_zero_right]; exact hn2)).2 j i
      exact h
    have hz : ‖x.1 j‖ ≤ 1 := by
      have h1 : ‖x.1‖ ≤ ‖π.arg m x‖ := by
        rw [hnorm, Prod.norm_def, Prod.norm_def]
        exact (le_max_right _ _).trans (le_max_right _ _)
      exact (norm_le_pi_norm x.1 j).trans (h1.trans (hxa.le.trans (min_le_right _ _)))
    rcases Nat.eq_zero_or_pos (d j) with h0 | hd
    · exfalso
      have hs : ∑ i : Fin (d j), c j i (π.lam m, π.nu_2 m x.2, 0) * x.1 j ^ (i : ℕ) = 0 := by
        have : IsEmpty (Fin (d j)) := by rw [h0]; infer_instance
        exact Finset.sum_of_isEmpty _
      rw [hs, add_zero, h0, pow_zero] at coreArithmeticDef_2274
      exact one_ne_zero coreArithmeticDef_2274
    · have hest := norm_le_of_sum_lem_46 (d j) (fun i => c j i (π.lam m, π.nu_2 m x.2, 0))
        (fun i => c j i (π.lam m, 0, 0)) (x.1 j) hz coreArithmeticDef_2274 (WittSubspaceNs754 * e m) (fun i => by
          rw [← dist_eq_norm]
          refine ((hL j i).dist_le_mul _ (hb i) _ (ha' i)).trans ?_
          rw [norm_eq_lem_420]
          exact mul_le_mul (h_le_hyp_2772 j i) (h_step_hyp_8486 m x hx) (norm_nonneg _) h_le_hyp_14688)
      have prop_fld_1244 : 0 ≤ (d j : ℝ) * WittSubspaceNs754 * e m :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_14688) (he0 m)
      have hδ : (((d j : ℝ) * WittSubspaceNs754 * e m) ^ (1 / (d j : ℝ))) ^ (d j) = (d j : ℝ) * WittSubspaceNs754 * e m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul prop_fld_1244]
        have : (1 / (d j : ℝ)) * (d j : ℝ) = 1 := by
          have : (d j : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
          field_simp
        rw [this, Real.rpow_one]
      obtain ⟨r, hr, hdist⟩ := norm_exists_of_nat_deg_lem_4 (d j) hd _ (x.1 j) _
        (Real.rpow_nonneg prop_fld_1244 _) (by rw [hδ]; linarith [hest])
      exact ⟨r, hr, hdist.trans (h_step_hyp_50710 j m hd)⟩
  have hK0 : (0 : ℝ) ≤ ∏ j, (d j : ℝ) := by positivity
  refine polynomial_rings_eq_of_mvpoly_poly_lem_2 hT S val_fld_6034 _ hK0 ρ h_step_hyp_58112 ?_
  filter_upwards [norm_lt_of_tendsto_lem hT h_exists_hyp_322 h_step_hyp_20566.2.1 (lt_min hε0 one_pos), combinatorics_graph_eq_zero_lem_468 h_step_hyp_20566] with m h1 h2
  refine norm_le_of_card_lem_4 (S m) (fun j => R j m) (ρ m) (h_lt_hyp_894 m) _ ?_
    (fun x hx => key m x hx (h1 x hx) (h2 x hx))
  have : (Fintype.piFinset fun j => R j m).card ≤ ∏ j, d j := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod' fun j _ => card_norm_le_lem_42 _ _
  exact_mod_cast this

end

end TensorLiouvilleNs66.F.CombinatoricsGraphNs112
