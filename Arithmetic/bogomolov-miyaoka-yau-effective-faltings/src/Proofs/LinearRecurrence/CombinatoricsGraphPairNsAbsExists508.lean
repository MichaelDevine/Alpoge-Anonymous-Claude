import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves

open Set Filter Topology Metric Equiv Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.LinearRecurrenceNs140

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs

variable {k d n : ℕ}

private theorem abs_exists_lem_508 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs mvpoly_poly_supp_mem_lem_114 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, mvpoly_poly_supp_mem_lem_114⟩

private theorem combinatorics_graph_eq_lem_4584 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    coreArithmeticDef_36 (insert i P) = coreArithmeticDef_36 P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private theorem linear_recurrence_eq_lem_304 (sum_eq_lem_1714 : IsCombinatoricsGraphMemPred) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (D + 2) → Sym2 V} {g g' h h' : Order.CoreArithmeticNs212 (D + 2)} (hg : ∀ v, combinatoricsGraphDef_16 ε' v g' = combinatoricsGraphDef_16 ε v g)
    (hh : ∀ v, combinatoricsGraphDef_16 ε' v h' = combinatoricsGraphDef_16 ε v h) (v : V) : combinatoricsGraphDef_16 ε' v (g'⁻¹ * h') = combinatoricsGraphDef_16 ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (D + 2) → Sym2 V) w g h, combinatoricsGraphDef_16 e w (g * h) = combinatoricsGraphDef_16 e (combinatoricsGraphDef_16 e w g) h :=
    fun e w g h => (((sum_eq_lem_1714 D V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (D + 2) → Sym2 V) w, combinatoricsGraphDef_16 e w 1 = w := fun e w => (sum_eq_lem_1714 D V e w).2.1
  have inj : ∀ x y, combinatoricsGraphDef_16 ε x g = combinatoricsGraphDef_16 ε y g → x = y := by
    intro x y hxy
    have hx : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε x g) g⁻¹ = x := by rw [← mul, mul_inv_cancel, one]
    have hy : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε y g) g⁻¹ = y := by rw [← mul, mul_inv_cancel, one]
    rw [← hx, ← hy, hxy]
  have key : combinatoricsGraphDef_16 ε' v g'⁻¹ = combinatoricsGraphDef_16 ε v g⁻¹ := by
    apply inj
    have e1 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε' v g'⁻¹) g = v := by rw [← hg, ← mul, inv_mul_cancel, one]
    have e2 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g⁻¹) g = v := by rw [← mul, inv_mul_cancel, one]
    rw [e1, e2]
  rw [mul, mul, hh, key]

open Classical in
private theorem abs_eventually_lem_50 (cross : IsLinearRecurrenceEventuallyPred4) (edges : IsContAbsLtPred) (Q : LinearRecurrenceNs108 k d n)
    (u : ConvexMeasureNs1206 k (d + 2) n) {a b h : ℝ} (hadm : ConvexMeasureNs1540 u.1.1 a b h)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ p, (Q.R'.y (Q.all u) p).re ≠ a ∧ (Q.R'.y (Q.all u) p).re ≠ b ∧ (Q.R'.y (Q.all u) p).im ≠ h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, combinatoricsGraphDef_16 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u')
      (coreArithmeticDef_36 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})) =
      combinatoricsGraphDef_16 (Q.ε' u) v (coreArithmeticDef_36 {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}) := by
  have core_arithmetic_eq_lem_7230 : Continuous Q.all := (edges k d n Q).1
  have h_step_hyp_6826 := fun w => ((edges k d n Q).2 w).2.2
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P : Finset (Fin (d + n + 2)) := {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h}
    with hP
  have hoff : ∀ j, j ∉ P → Q.R'.y (Q.all u) j ∈ out := by
    intro j hj
    obtain ⟨ha, hb, hh⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 j
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo, not_and, not_lt] at hj
    simp only [hout, mem_union, mem_ofPred_eq]
    by_cases h1 : (Q.R'.y (Q.all u) j).re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < (Q.R'.y (Q.all u) j).re
    · exact Or.inl (Or.inr h2)
    have core_arithmetic_prop_lem_2620 : a < (Q.R'.y (Q.all u) j).re ∧ (Q.R'.y (Q.all u) j).re < b :=
      ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ha), lt_of_le_of_ne (not_lt.1 h2) hb⟩
    exact Or.inr (lt_of_le_of_ne (hj core_arithmetic_prop_lem_2620) (Ne.symm hh))
  have hbo : IsOpen {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_supp_eq_hyp_58 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have hdisj : ∀ T ∈ out, ¬(T.re ∈ Ioo a b ∧ T.im < h) := by
    intro T hT hT'
    simp only [hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have ht : ∀ p, Tendsto (fun w : ConvexMeasureNs1206 k (d + 2) n => Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)) (𝓝 u)
      (𝓝 (Q.R'.y (Q.all u) p)) := fun p => (Q.R'.sum_ne_zero_of_abs_lem (Q.all u) p).comp (core_arithmetic_eq_lem_7230.tendsto u)
  have CoreArithmeticNs3744 : ∀ᶠ w in 𝓝 u, ∀ p, (p ∈ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈
      {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h}) ∧
      (p ∉ P → Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : p ∈ P
      · have hp' : Q.R'.y (Q.all u) p ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} := by
          simpa [hP] using hp
        exact ((ht p).eventually_mem (hbo.mem_nhds hp')).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : p ∈ P
      · exact Eventually.of_forall fun _ h' => absurd hp h'
      · exact ((ht p).eventually_mem (h_supp_eq_hyp_58.mem_nhds (hoff p hp))).mono fun _ h' _ => h'
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re →
      (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) q)).re <
        (Q.R'.y (Q.all w) (Q.R'.π (Q.all u) (Q.all w) p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R'.y (Q.all u) q).re < (Q.R'.y (Q.all u) p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have hcont : Continuous fun w : ConvexMeasureNs1206 k (d + 2) n => w.1.1 := continuous_fst.comp continuous_subtype_val
  have PolynomialRingsNs606 := (hcont.tendsto u).eventually ((cross k (d + 2) Q.S u.1.1 a b h Q.pos hadm).2.2)
  filter_upwards [CoreArithmeticNs3744, E2, PolynomialRingsNs606] with w h1 h2 h3 v
  have hat : ({p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h} : Finset _) =
      P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding := by
    ext j
    rw [Finset.mem_map_equiv]
    have hj : j = Q.R'.π (Q.all u) (Q.all w) ((Q.R'.π (Q.all u) (Q.all w)).symm j) :=
      (Equiv.apply_symm_apply _ j).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_contra hp
      have h_step_hyp_29002 := (h1 _).2 hp
      rw [← hj] at h_step_hyp_29002
      exact hdisj _ h_step_hyp_29002 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Q.R'.K (Q.all u) (Q.all w) (coreArithmeticDef_36 P) =
      coreArithmeticDef_36 (P.map (Q.R'.π (Q.all u) (Q.all w)).toEmbedding) := by
    refine Q.R'.low _ _ P fun p hp q hq hqp => (Q.R'.sorted (Q.all w)).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_eq_hyp_3692 := (Q.R'.sorted (Q.all u)).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_eq_hyp_3692 with core_arithmetic_eq_of_has_deriv_lem_2 | ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩
    · exact core_arithmetic_eq_of_has_deriv_lem_2
    · exfalso
      apply hq
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
      exact ⟨core_arithmetic_eq_of_has_deriv_lem_2 ▸ hp.1, lt_trans core_arithmetic_eq_of_has_deriv_lem hp.2⟩
  calc combinatoricsGraphDef_16 (Q.ε' w) v (Q.R'.K (Q.all u) (Q.all w) (coreArithmeticDef_36 P))
      = combinatoricsGraphDef_16 (Q.ε' w) v (coreArithmeticDef_36 {p | (Q.R'.y (Q.all w) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all w) p).im < h}) := by
        rw [polynomial_rings_le_of_mvpoly_poly_lem_152, hat]
    _ = Q.S.M w.1.1 a b h v := (h_step_hyp_6826 w a b h v h3.1).symm
    _ = Q.S.M u.1.1 a b h v := by rw [h3.2]
    _ = combinatoricsGraphDef_16 (Q.ε' u) v (coreArithmeticDef_36 P) := h_step_hyp_6826 u a b h v hadm

private theorem linear_recurrence_eventually_lem_6 (sum_eq_lem_1714 : IsCombinatoricsGraphMemPred) (CombinatoricsGraphNs350 : CoreArithmeticStruct388) (cross : IsLinearRecurrenceEventuallyPred4) (edges : IsContAbsLtPred)
    (Q : LinearRecurrenceNs108 k d n) (u : ConvexMeasureNs1206 k (d + 2) n) (i : Fin (d + n + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, combinatoricsGraphDef_16 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) = combinatoricsGraphDef_16 (Q.ε' u) v (gen i) := by
  classical
  set y := Q.R'.y (Q.all u) with hy
  set Z : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range y with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : Z.Finite := (((CombinatoricsGraphNs350 k (d + 2) Q.pos).2.2 u.1.1).2.1).union (finite_range y)
  have h_step_hyp_43908 : ∀ j, y j ∈ Z := fun j => Or.inr ⟨j, rfl⟩
  have hinj : Function.Injective y := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  set c := (y i).re with hc
  set e := (y i).im with he
  obtain ⟨δ, hδ, val_fld_2332⟩ := abs_exists_lem_508 (IsConvexMeasureExistsPred82.image Complex.re) c
  obtain ⟨η, hη, h_step_hyp_27264⟩ := abs_exists_lem_508 (IsConvexMeasureExistsPred82.image Complex.im) e
  have hcol : ∀ T ∈ Z, T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra coeff_ne_zero_of_val_lem
    have h1 := val_fld_2332 T.re ⟨T, hT, rfl⟩ coeff_ne_zero_of_val_lem
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have artin_galois_le_lem_3434 : ∀ T ∈ Z, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra coeff_ne_zero_of_val_lem
    have := h_step_hyp_27264 T.im ⟨T, hT, rfl⟩ coeff_ne_zero_of_val_lem
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → ConvexMeasureNs1540 u.1.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh coeff_ne_zero_of_val_lem
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ (Or.inl hT) ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ (Or.inl hT) ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      exact coeff_ne_zero_of_val_lem (artin_galois_le_lem_3434 ⟨x, h⟩ (Or.inl hT) hh)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ h, |h - e| < η → h ≠ e → ∀ p, (y p).re ≠ c - δ / 2 ∧ (y p).re ≠ c + δ / 2 ∧ (y p).im ≠ h := by
    intro h hh coeff_ne_zero_of_val_lem p
    refine ⟨fun hp => ?_, fun hp => ?_, fun hp => coeff_ne_zero_of_val_lem ?_⟩
    · have := hcol _ (h_step_hyp_43908 p) (by rw [hp]; exact ⟨le_rfl, by linarith⟩)
      linarith
    · have := hcol _ (h_step_hyp_43908 p) (by rw [hp]; exact ⟨by linarith, le_rfl⟩)
      linarith
    · rw [← hp]
      exact artin_galois_le_lem_3434 _ (h_step_hyp_43908 p) (by rw [hp]; exact hh)
  have h0 : |e - η / 2 - e| < η := by
    rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith
  have h1 : |e + η / 2 - e| < η := by
    rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ j, (y j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (y j).re = c :=
    fun j hj => hcol _ (h_step_hyp_43908 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))), j < i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨core_arithmetic_eq_of_has_deriv_lem_2 j hj.1, by simp only; linarith [hj.2]⟩)
  have h_mem_hyp_2722 : ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) =
      insert i ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (y j).im = e
      · exact Or.inl (hinj (Complex.ext (core_arithmetic_eq_of_has_deriv_lem_2 j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra IsSumExistsPred28
        exact hji (artin_galois_le_lem_3434 _ (h_step_hyp_43908 j) (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩))
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (coreArithmeticDef_36 ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e - η / 2} : Finset (Fin (d + n + 2))))⁻¹ *
      coreArithmeticDef_36 ({p | (y p).re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ (y p).im < e + η / 2} : Finset (Fin (d + n + 2))) := by
    rw [h_mem_hyp_2722, combinatorics_graph_eq_lem_4584 hlt, inv_mul_cancel_left]
  have PolynomialRingsNs498 := abs_eventually_lem_50 cross edges Q u (hadm _ h0 (by linarith)) (supp_coeff_le_of_mvpoly_poly_lem_80 _ h0 (by linarith))
  have A1 := abs_eventually_lem_50 cross edges Q u (hadm _ h1 (by linarith)) (supp_coeff_le_of_mvpoly_poly_lem_80 _ h1 (by linarith))
  filter_upwards [PolynomialRingsNs498, A1] with w matrixLinearDef_936 g1 v
  rw [hgen, map_mul, map_inv]
  convert linear_recurrence_eq_lem_304 sum_eq_lem_1714 matrixLinearDef_936 g1 v using 4

private theorem linear_recurrence_ne_lem (sum_eq_lem_1714 : IsCombinatoricsGraphMemPred) {D : ℕ} (i : Fin (D + 2)) : gen i ≠ (1 : Order.CoreArithmeticNs212 (D + 2)) := by
  intro h
  have L := sum_eq_lem_1714 D (Fin 2) (fun _ => s(0, 1)) 0
  have h1 := (L.2.2.2.1 i).1
  rw [h, L.2.1] at h1
  simp [CoreArithmeticNs52.matrix_lt_lem] at h1

private theorem linear_recurrence_ne_lem_4 (sum_eq_lem_1714 : IsCombinatoricsGraphMemPred) {D : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε : Fin (D + 2) → Sym2 V} {q : Fin (D + 2)} {v w : V} (c : Order.CoreArithmeticNs212 (D + 2)) (hq : ε q = s(w, w))
    (hc : combinatoricsGraphDef_16 ε v c⁻¹ = w) : derivDef_8 ε v (c⁻¹ * gen q * c) ≠ 1 := by
  have h_step_hyp_32894 : ∀ x g h, combinatoricsGraphDef_16 ε x (g * h) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε x g) h ∧ derivDef_8 ε x (g * h) = derivDef_8 ε x g * derivDef_8 ε (combinatoricsGraphDef_16 ε x g) h :=
    fun x g h => ((sum_eq_lem_1714 D V ε x).2.2.2.2 g).1 h
  have hw := (sum_eq_lem_1714 D V ε w).2.2.2.1 q
  have h_diff_hyp_96 : combinatoricsGraphDef_16 ε w (gen q) = w := by rw [hw.1, hq]; simp [CoreArithmeticNs52.matrix_lt_lem]
  have hlq : derivDef_8 ε w (gen q) = gen q := by rw [hw.2, hq]; simp
  have matrix_linear_le_lem_796 : derivDef_8 ε v c⁻¹ * derivDef_8 ε w c = 1 := by
    have := (h_step_hyp_32894 v c⁻¹ c).2
    rw [inv_mul_cancel, (sum_eq_lem_1714 D V ε v).2.2.1, hc] at this
    exact this.symm
  have hinv : derivDef_8 ε w c = (derivDef_8 ε v c⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right matrix_linear_le_lem_796
  intro h
  rw [(h_step_hyp_32894 v _ c).2, (h_step_hyp_32894 v c⁻¹ (gen q)).2, (h_step_hyp_32894 v c⁻¹ (gen q)).1, hc, h_diff_hyp_96, hlq, hinv] at h
  apply linear_recurrence_ne_lem sum_eq_lem_1714 q
  have h' := congrArg (fun t => (derivDef_8 ε v c⁻¹)⁻¹ * t * derivDef_8 ε v c⁻¹) h
  simpa [mul_assoc] using h'

private theorem linear_recurrence_eventually_lem_2 (edges : IsContAbsLtPred) (Q : LinearRecurrenceNs108 k d n) (u : ConvexMeasureNs1206 k (d + 2) n)
    (i : Fin n) : ∀ᶠ u' in 𝓝 u, Q.R'.π (Q.all u) (Q.all u') (Q.m u i) = Q.m u' i := by
  have core_arithmetic_eq_lem_7230 : Continuous Q.all := (edges k d n Q).1
  have matrix_linear_exists_lem_288 : Continuous fun u' : ConvexMeasureNs1206 k (d + 2) n => (u'.1.2 i).1 :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)).fst
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun j j' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [e])
  have h_poly_mem_hyp_8 : ∀ q, q ≠ Q.m u i → ∀ᶠ u' in 𝓝 u,
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    intro q hq
    have t1 := (Q.R'.sum_ne_zero_of_abs_lem (Q.all u) q).comp (core_arithmetic_eq_lem_7230.tendsto u)
    have t2 := matrix_linear_exists_lem_288.tendsto u
    have coeff_ne_zero_of_val_lem : Q.R'.y (Q.all u) q ≠ (u.1.2 i).1 := by
      rw [← (Q.point u i).1]
      exact fun e => hq (hinj e)
    exact (t1.prodMk_nhds t2).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (show (_, _) ∈ {x : ℂ × ℂ | x.1 ≠ x.2} from coeff_ne_zero_of_val_lem))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ u' in 𝓝 u, ∀ q, q ≠ Q.m u i →
      Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q) ≠ (u'.1.2 i).1 := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : q = Q.m u i
    · exact Eventually.of_forall fun _ h => absurd hq h
    · exact (h_poly_mem_hyp_8 q hq).mono fun _ h _ => h
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with u' hu'
  by_contra coeff_ne_zero_of_val_lem
  have hq : (Q.R'.π (Q.all u) (Q.all u')).symm (Q.m u' i) ≠ Q.m u i := by
    intro e
    apply coeff_ne_zero_of_val_lem
    rw [← e, Equiv.apply_symm_apply]
  apply hu' _ hq
  rw [Equiv.apply_symm_apply]
  exact (Q.point u' i).1

private theorem abs_eventually_lem_16 (vertex : IsLinearRecurrenceEventuallyPred6) (edges : IsContAbsLtPred) (Q : LinearRecurrenceNs108 k d n)
    (u : ConvexMeasureNs1206 k (d + 2) n) (i : Fin n) (v : Fin k) (core_arithmetic_eq_lem_15176 : IsTendstoEqPred6 Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, ∀ v', IsTendstoEqPred6 Q.S u'.1.1 (u'.1.2 i) v' →
      combinatoricsGraphDef_16 (Q.ε' u') v' (coreArithmeticDef_36 {q | Q.R'.π (Q.all u) (Q.all u') (Q.m u i) < q ∧
        (Q.R'.π (Q.all u) (Q.all u'))⁻¹ q < Q.m u i}) = v := by
  have core_arithmetic_eq_lem_7230 : Continuous Q.all := (edges k d n Q).1
  set p := Q.m u i with hp
  set y := Q.R'.y (Q.all u) with hy
  set T := (u.1.2 i).1 with hT
  have hyp : y p = T := (Q.point u i).1
  have hinj : Function.Injective y := fun q q' e =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [hy] at e; simp only [e])
  have hV := (vertex k (d + 2) Q.S u.1.1 Q.pos (u.1.2 i) (u.2.2.1 i)).2 v core_arithmetic_eq_lem_15176
  have hright : ∀ᶠ b in 𝓝[>] T.re, ∀ q, T.re < (y q).re → b < (y q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T.re < (y q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b, ⟨h_step_hyp_40382, h_step_hyp_47926⟩, h_le_hyp_12414⟩ := ((hV.and hright).and self_mem_nhdsWithin).exists
  have h_le_hyp_12414 : T.re < b := h_le_hyp_12414
  have hf : Continuous fun u' : ConvexMeasureNs1206 k (d + 2) n => (u'.1.1, u'.1.2 i) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  have MvpolyPolyStruct214 := (hf.tendsto u).eventually h_step_hyp_40382
  have ht : ∀ q, Tendsto (fun u' : ConvexMeasureNs1206 k (d + 2) n => Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)) (𝓝 u)
      (𝓝 (y q)) := fun q => (Q.R'.sum_ne_zero_of_abs_lem (Q.all u) q).comp (core_arithmetic_eq_lem_7230.tendsto u)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ q, Tendsto (fun u' : ConvexMeasureNs1206 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re)
      (𝓝 u) (𝓝 (y q).re) := fun q => (Complex.continuous_re.tendsto _).comp (ht q)
  have core_arithmetic_eq_of_has_deriv_lem : ∀ q, Tendsto (fun u' : ConvexMeasureNs1206 k (d + 2) n => (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im)
      (𝓝 u) (𝓝 (y q).im) := fun q => (Complex.continuous_im.tendsto _).comp (ht q)
  have CoreArithmeticNs3744 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).re < (y q').re →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).re := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).re < (y q').re
    · exact ((core_arithmetic_eq_of_has_deriv_lem_2 q).eventually_lt (core_arithmetic_eq_of_has_deriv_lem_2 q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have E2 : ∀ᶠ u' in 𝓝 u, ∀ q q', (y q).im < (y q').im →
      (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).im <
        (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q')).im := by
    refine eventually_all.2 fun q => eventually_all.2 fun q' => ?_
    by_cases h : (y q).im < (y q').im
    · exact ((core_arithmetic_eq_of_has_deriv_lem q).eventually_lt (core_arithmetic_eq_of_has_deriv_lem q') h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have PolynomialRingsNs606 : ∀ᶠ u' in 𝓝 u, ∀ q, ((y q).re < b → (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re < b) ∧
      (b < (y q).re → b < (Q.R'.y (Q.all u') (Q.R'.π (Q.all u) (Q.all u') q)).re) := by
    refine eventually_all.2 fun q => Eventually.and ?_ ?_
    · by_cases h : (y q).re < b
      · exact ((core_arithmetic_eq_of_has_deriv_lem_2 q).eventually (eventually_lt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : b < (y q).re
      · exact ((core_arithmetic_eq_of_has_deriv_lem_2 q).eventually (eventually_gt_nhds h)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [linear_recurrence_eventually_lem_2 edges Q u i, CoreArithmeticNs3744, E2, PolynomialRingsNs606, MvpolyPolyStruct214] with u' h0 h1 h2 h3 hw v' hv'
  set π := Q.R'.π (Q.all u) (Q.all u') with hπ
  set y' := Q.R'.y (Q.all u') with hy'
  set T' := (u'.1.2 i).1 with hT'
  have hyp' : y' (π p) = T' := by rw [h0]; exact (Q.point u' i).1
  have hB := hw (u'.2.2.1 i) v' hv'
  have h_eventually_hyp_52 : ∀ᶠ b' in 𝓝[>] T'.re, ∀ q, T'.re < (y' q).re → b' < (y' q).re := by
    refine eventually_all.2 fun q => ?_
    by_cases hq : T'.re < (y' q).re
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hq)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨b', ⟨⟨hadm, hM⟩, h_step_hyp_22134⟩, h_lt_hyp_262⟩ := ((hB.and h_eventually_hyp_52).and self_mem_nhdsWithin).exists
  have h_lt_hyp_262 : T'.re < b' := h_lt_hyp_262
  have key := ((edges k d n Q).2 u').2.2 b' b T'.im v' hadm
  refine Eq.trans ?_ (key.symm.trans hM)
  congr 2
  ext q
  obtain ⟨q0, rfl⟩ := π.surjective q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Ioo]
  rw [show π⁻¹ (π q0) = q0 from by simp, ← hy']
  have h_iff_hyp_20 : ∀ a c, a < c ↔ toLex ((y a).re, (y a).im) < toLex ((y c).re, (y c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u)).lt_iff_lt).symm
  have h_iff_hyp_50 : ∀ a c, a < c ↔ toLex ((y' a).re, (y' a).im) < toLex ((y' c).re, (y' c).im) :=
    fun a c => ((Q.R'.sorted (Q.all u')).lt_iff_lt).symm
  rw [h_iff_hyp_50 (π p), h_iff_hyp_20 q0 p, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex, hyp', hyp]
  simp only
  have a1 := h1 q0 p
  have a2 := h1 p q0
  have a3 := h2 q0 p
  have polynomial_rings_le_lem_1128 := h2 p q0
  have polynomial_rings_le_lem_1056 := h3 q0
  rw [hyp', hyp] at a1 a2 a3 polynomial_rings_le_lem_1128
  rcases lt_trichotomy (y q0).re T.re with hr | hr | hr
  · have := a1 hr
    constructor
    · rintro ⟨h | h, _⟩ <;> [linarith; linarith [h.1]]
    · rintro ⟨⟨hb1, _⟩, _⟩
      linarith
  · rcases lt_trichotomy (y q0).im T.im with hi | hi | hi
    · have hA := a3 hi
      have h_log_hyp_526 := polynomial_rings_le_lem_1056.1 (by linarith)
      constructor
      · rintro ⟨h | h, _⟩
        · exact ⟨⟨h_step_hyp_22134 _ h, h_log_hyp_526⟩, hA⟩
        · linarith [h.2]
      · rintro ⟨⟨hb1, _⟩, _⟩
        exact ⟨Or.inl (by linarith), Or.inr ⟨hr, hi⟩⟩
    · have e : q0 = p := hinj (by rw [hyp]; exact Complex.ext hr hi)
      subst e
      constructor
      · rintro ⟨_, h | h⟩
        · simp [hyp] at h
        · simp [hyp] at h
      · rintro ⟨⟨hb1, _⟩, _⟩
        rw [hyp'] at hb1
        linarith
    · have hA := polynomial_rings_le_lem_1128 hi
      constructor
      · rintro ⟨_, h | h⟩
        · linarith
        · linarith [h.2]
      · rintro ⟨_, h⟩
        linarith
  · have hA := polynomial_rings_le_lem_1056.2 (h_step_hyp_47926 q0 hr)
    constructor
    · rintro ⟨_, h | h⟩
      · linarith
      · linarith [h.1]
    · rintro ⟨⟨_, hb2⟩, _⟩
      linarith

private theorem linear_recurrence_eventually_lem_10 (sum_eq_lem_1714 : IsCombinatoricsGraphMemPred) (vertex : IsLinearRecurrenceEventuallyPred6) (edges : IsContAbsLtPred)
    (Q : LinearRecurrenceNs108 k d n) (u : ConvexMeasureNs1206 k (d + 2) n) (i : Fin n) (v : Fin k) (core_arithmetic_eq_lem_15176 : IsTendstoEqPred6 Q.S u.1.1 (u.1.2 i) v) :
    ∀ᶠ u' in 𝓝 u, derivDef_8 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen (Q.m u i))) ≠ 1 := by
  filter_upwards [linear_recurrence_eventually_lem_2 edges Q u i, abs_eventually_lem_16 vertex edges Q u i v core_arithmetic_eq_lem_15176]
    with u' hπ hab
  obtain ⟨v', hv', he⟩ := (Q.point u' i).2
  rw [Q.R'.lift (Q.all u) (Q.all u') (Q.m u i)]
  refine linear_recurrence_ne_lem_4 sum_eq_lem_1714 _ (w := v') (by rw [hπ]; exact he) ?_
  have L := sum_eq_lem_1714 (d + n) (Fin k) (Q.ε' u') v'
  rw [← hab v' hv', ← ((L.2.2.2.2 _).1 _).1, mul_inv_cancel, L.2.1]

private theorem combinatorics_graph_eventually_lem_24 (core_arithmetic_eq_lem_7248 : Curves) (core_arithmetic_eq_lem_20266 : CoreArithmeticNs2042.CoreArithmeticStruct280) (vertex : IsLinearRecurrenceEventuallyPred6)
    (edges : IsContAbsLtPred) (Q : LinearRecurrenceNs108 k d n) (u : ConvexMeasureNs1206 k (d + 2) n) :
    ∀ᶠ u' in 𝓝 u, CoreArithmeticNs3616 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u') := by
  have sum_eq_lem_1714 := core_arithmetic_eq_lem_7248.core_arithmetic_eq_lem_6780.sum_eq_lem_1714
  have h_step_hyp_33272 : ∀ᶠ u' in 𝓝 u, ∀ i v, combinatoricsGraphDef_16 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen i)) =
      combinatoricsGraphDef_16 (Q.ε' u) v (gen i) :=
    eventually_all.2 fun i => linear_recurrence_eventually_lem_6 sum_eq_lem_1714 core_arithmetic_eq_lem_7248.val_fld_6602 core_arithmetic_eq_lem_7248.val_fld_4648 edges Q u i
  have h_eq_hyp_1346 : ∀ᶠ u' in 𝓝 u, ∀ p, (Q.ε' u p).IsDiag → ∀ v ∈ Q.ε' u p,
      derivDef_8 (Q.ε' u') v (Q.R'.K (Q.all u) (Q.all u') (gen p)) ≠ 1 := by
    refine eventually_all.2 fun p => ?_
    by_cases hp : p ∈ range (Q.m u)
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨v0, abs_sum_le_lem_246, he⟩ := (Q.point u i).2
      filter_upwards [linear_recurrence_eventually_lem_10 sum_eq_lem_1714 vertex edges Q u i v0 abs_sum_le_lem_246] with u' hu' _ v core_arithmetic_eq_lem_15176
      rw [he, Sym2.mem_iff, or_self] at core_arithmetic_eq_lem_15176
      rw [core_arithmetic_eq_lem_15176]
      exact hu'
    · refine Eventually.of_forall fun _ hd => absurd ((Q.cover u p).1 fun hj => ?_) hp
      obtain ⟨i, rfl⟩ := hj
      rw [((Q.extend u).1 i).1] at hd
      exact ((Q.extend u).1 i).2 hd
  filter_upwards [h_step_hyp_33272, h_eq_hyp_1346] with u' h1 h2
  refine core_arithmetic_eq_lem_20266.val_fld_3460 (d + n) (Fin k) (Q.ε' u) _ _ (Q.ε' u') (Q.R'.lift _ _) (fun v i => ?_) h2
  rw [h1 i v, ((sum_eq_lem_1714 (d + n) (Fin k) (Q.ε' u) v).2.2.2.1 i).1]

private theorem linear_recurrence_prop_of_cont_lem (carry : IsPrimeEqPred8) (Q : LinearRecurrenceNs108 k d n)
    (sum_ne_zero_of_abs_lem : ∀ u, ∀ᶠ u' in 𝓝 u, CoreArithmeticNs3616 (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u'))
    (x : ℝ → ConvexMeasureNs1206 k (d + 2) n) (φ : MulAut (Order.CoreArithmeticNs212 (d + n + 2))) (hx : Continuous x)
    (hφ : ComplexAnalyticNs154 Q.R'.K (Q.all ∘ x) φ) : CoreArithmeticNs3616 φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi))) := by
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, hf2⟩ := hφ
  have L := carry (d + n) (Fin k)
  have mvpoly_poly_val_iff_lem_2 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R'.K (Q.all (x θ)) (Q.all (x θ')) * f θ ∧
      CoreArithmeticNs3616 (Q.R'.K (Q.all (x θ)) (Q.all (x θ'))) (Q.ε' (x θ)) (Q.ε' (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (sum_ne_zero_of_abs_lem (x θ)))
  set A := {θ : ℝ | CoreArithmeticNs3616 (f θ) (Q.ε' (x 0)) (Q.ε' (x θ))} with hA
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [mvpoly_poly_val_iff_lem_2 θ] with θ' ⟨h1, h2⟩
    show CoreArithmeticNs3616 _ _ _
    rw [h1]
    exact ((L _).2.1 _ _ hθ).2.1 _ _ h2
  have hclosed : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ => by
    filter_upwards [mvpoly_poly_val_iff_lem_2 θ] with θ' ⟨h1, h2⟩ h_step_hyp_27092
    apply hθ
    have h3 := ((L _).2.1 _ _ h2).1
    have h4 := ((L _).2.1 _ _ h_step_hyp_27092).2.1 _ _ h3
    show CoreArithmeticNs3616 _ _ _
    rwa [h1, inv_mul_cancel_left] at h4)
  have h0 : (0 : ℝ) ∈ A := by
    show CoreArithmeticNs3616 _ _ _
    rw [core_arithmetic_eq_zero_lem_46]
    exact (L _).1
  have h2π : 2 * Real.pi ∈ A := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩).symm ▸ mem_univ _
  rw [← hf2]
  exact h2π

theorem linear_recurrence_eq_lem_898 : IsCoreArithmeticEqPred948 := by
  intro core_arithmetic_eq_lem_7248 core_arithmetic_eq_lem_20266 vertex edges k d n Q
  have sum_ne_zero_of_abs_lem := fun u => combinatorics_graph_eventually_lem_24 core_arithmetic_eq_lem_7248 core_arithmetic_eq_lem_20266 vertex edges Q u
  exact ⟨sum_ne_zero_of_abs_lem, linear_recurrence_prop_of_cont_lem core_arithmetic_eq_lem_7248.core_arithmetic_eq_lem_6780.carry Q sum_ne_zero_of_abs_lem⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
