import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Equiv

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

private theorem abs_exists_lem_508 {S : Set ℝ} (hS : S.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hS.subset (sdiff_subset (t := {c}))).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs mvpoly_poly_supp_mem_lem_114 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, mvpoly_poly_supp_mem_lem_114⟩

private theorem combinatorics_graph_eq_lem_4584 {d : ℕ} {P : Finset (Fin d)} {i : Fin d} (hP : ∀ j ∈ P, j < i) :
    coreArithmeticDef_36 (insert i P) = coreArithmeticDef_36 P * gen i := by
  have key : ∀ l : List (Fin d), l.Pairwise (· < ·) → i ∈ l →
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
  rw [key _ (List.pairwise_lt_finRange d) (List.mem_finRange i)]
  simp

private theorem linear_recurrence_eq_lem_304 (sum_eq_lem_1714 : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    {ε ε' : Fin (d + 2) → Sym2 V} {g g' h h' : Order.CoreArithmeticNs212 (d + 2)} (hg : ∀ v, combinatoricsGraphDef_16 ε' v g' = combinatoricsGraphDef_16 ε v g)
    (hh : ∀ v, combinatoricsGraphDef_16 ε' v h' = combinatoricsGraphDef_16 ε v h) (v : V) : combinatoricsGraphDef_16 ε' v (g'⁻¹ * h') = combinatoricsGraphDef_16 ε v (g⁻¹ * h) := by
  have mul : ∀ (e : Fin (d + 2) → Sym2 V) w g h, combinatoricsGraphDef_16 e w (g * h) = combinatoricsGraphDef_16 e (combinatoricsGraphDef_16 e w g) h :=
    fun e w g h => (((sum_eq_lem_1714 d V e w).2.2.2.2 g).1 h).1
  have one : ∀ (e : Fin (d + 2) → Sym2 V) w, combinatoricsGraphDef_16 e w 1 = w := fun e w => (sum_eq_lem_1714 d V e w).2.1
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

private theorem abs_eventually_lem_50 (cross : IsLinearRecurrenceEventuallyPred4) {k d : ℕ} (Q : ArtinGaloisNs206 k (d + 2))
    (u : CoreArithmeticNs3170 k (d + 2)) {a b h : ℝ} (hadm : ConvexMeasureNs1540 u.1 a b h) :
    ∀ᶠ u' in 𝓝 u, ∀ v, combinatoricsGraphDef_16 (Q.ε u') v (Q.R.K u.poly_deriv_ne_zero_lem u'.poly_deriv_ne_zero_lem
      (coreArithmeticDef_36 (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))) =
      combinatoricsGraphDef_16 (Q.ε u) v (coreArithmeticDef_36 (Q.R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  set box : Set ℂ := {T | T.re ∈ Ioo a b ∧ T.im < h} with prod_prop_lem
  set out : Set ℂ := {T | T.re < a} ∪ {T | b < T.re} ∪ {T | h < T.im} with hout
  set P := Q.R.at u box with hP
  have h_step_hyp_6100 : ∀ (w : CoreArithmeticNs3170 k (d + 2)) j, j ∈ Q.R.at w box ↔ Q.R.y w.poly_deriv_ne_zero_lem j ∈ box := by
    intro w j
    simp [ArtinGaloisNs14.at]
  have h_step_hyp_23802 : ∀ j, ¬(u.1.F (Q.R.y u.poly_deriv_ne_zero_lem j)).Separable := (Q.edges u).2.1
  have hoff : ∀ j, Q.R.y u.poly_deriv_ne_zero_lem j ∉ box → Q.R.y u.poly_deriv_ne_zero_lem j ∈ out := by
    intro j hj
    set T := Q.R.y u.poly_deriv_ne_zero_lem j with hT
    have h_step_hyp_35408 : T.re ≠ a := by
      intro he
      apply h_step_hyp_23802 j
      have hr : (u.1.F ⟨a, T.im⟩).Separable := (hadm.2.1 T.im).1
      rwa [show (⟨a, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    have h_le_hyp_12414 : T.re ≠ b := by
      intro he
      apply h_step_hyp_23802 j
      have hr : (u.1.F ⟨b, T.im⟩).Separable := (hadm.2.1 T.im).2
      rwa [show (⟨b, T.im⟩ : ℂ) = T from Complex.ext he.symm rfl] at hr
    simp only [prod_prop_lem, hout, mem_ofPred_eq, mem_union, mem_Ioo, not_and, not_lt] at hj ⊢
    by_cases h1 : T.re < a
    · exact Or.inl (Or.inl h1)
    by_cases h2 : b < T.re
    · exact Or.inl (Or.inr h2)
    have core_arithmetic_prop_lem_2620 : a < T.re ∧ T.re < b := ⟨lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h_step_hyp_35408),
      lt_of_le_of_ne (not_lt.1 h2) h_le_hyp_12414⟩
    have h_eq_hyp_1070 : T.im ≠ h := by
      intro he
      apply h_step_hyp_23802 j
      have hr : (u.1.F ⟨T.re, h⟩).Separable := hadm.2.2 T.re ⟨core_arithmetic_prop_lem_2620.1.le, core_arithmetic_prop_lem_2620.2.le⟩
      rwa [show (⟨T.re, h⟩ : ℂ) = T from Complex.ext rfl he.symm] at hr
    exact Or.inr (lt_of_le_of_ne (hj core_arithmetic_prop_lem_2620) (Ne.symm h_eq_hyp_1070))
  have hdisj : ∀ T ∈ out, T ∉ box := by
    intro T hT hT'
    simp only [prod_prop_lem, hout, mem_ofPred_eq, mem_union, mem_Ioo] at hT hT'
    rcases hT with (hT | hT) | hT <;> linarith [hT'.1.1, hT'.1.2, hT'.2]
  have hbo : IsOpen box :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_lt Complex.continuous_im continuous_const)
  have h_supp_eq_hyp_58 : IsOpen out :=
    ((isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_lt continuous_const Complex.continuous_re)).union
      (isOpen_lt continuous_const Complex.continuous_im)
  have h_step_hyp_37360 : Continuous fun w : CoreArithmeticNs3170 k (d + 2) => w.poly_deriv_ne_zero_lem :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ p, Tendsto (fun w : CoreArithmeticNs3170 k (d + 2) => Q.R.y w.poly_deriv_ne_zero_lem (Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem p)) (𝓝 u)
      (𝓝 (Q.R.y u.poly_deriv_ne_zero_lem p)) := fun p => (Q.R.sum_ne_zero_of_abs_lem u.poly_deriv_ne_zero_lem p).comp (h_step_hyp_37360.tendsto u)
  have CoreArithmeticNs3744 : ∀ᶠ w in 𝓝 u, ∀ p, (Q.R.y u.poly_deriv_ne_zero_lem p ∈ box → Q.R.y w.poly_deriv_ne_zero_lem (Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem p) ∈ box) ∧
      (Q.R.y u.poly_deriv_ne_zero_lem p ∈ out → Q.R.y w.poly_deriv_ne_zero_lem (Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem p) ∈ out) := by
    refine eventually_all.2 fun p => Eventually.and ?_ ?_
    · by_cases hp : Q.R.y u.poly_deriv_ne_zero_lem p ∈ box
      · exact ((ht p).eventually_mem (hbo.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : Q.R.y u.poly_deriv_ne_zero_lem p ∈ out
      · exact ((ht p).eventually_mem (h_supp_eq_hyp_58.mem_nhds hp)).mono fun _ h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' hp
  have E2 : ∀ᶠ w in 𝓝 u, ∀ p q, (Q.R.y u.poly_deriv_ne_zero_lem q).re < (Q.R.y u.poly_deriv_ne_zero_lem p).re →
      (Q.R.y w.poly_deriv_ne_zero_lem (Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem q)).re < (Q.R.y w.poly_deriv_ne_zero_lem (Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem p)).re := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : (Q.R.y u.poly_deriv_ne_zero_lem q).re < (Q.R.y u.poly_deriv_ne_zero_lem p).re
    · exact (((Complex.continuous_re.tendsto _).comp (ht q)).eventually_lt
        ((Complex.continuous_re.tendsto _).comp (ht p)) hpq).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => absurd h' hpq
  have PolynomialRingsNs606 := (continuous_subtype_val.tendsto u).eventually
    ((cross k (d + 2) Q.S u.1 a b h Q.pos hadm).2.2)
  filter_upwards [CoreArithmeticNs3744, E2, PolynomialRingsNs606] with w h1 h2 h3 v
  have hat : Q.R.at w box = P.map (Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem).toEmbedding := by
    ext j
    rw [h_step_hyp_6100, Finset.mem_map_equiv, hP, h_step_hyp_6100]
    have hj : j = Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem ((Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem).symm j) := (Equiv.apply_symm_apply _ j).symm
    constructor
    · intro hw
      by_contra hp
      have h_step_hyp_29002 := (h1 _).2 (hoff _ hp)
      rw [← hj] at h_step_hyp_29002
      exact hdisj _ h_step_hyp_29002 hw
    · intro hp
      have := (h1 _).1 hp
      rwa [← hj] at this
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Q.R.K u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem (coreArithmeticDef_36 P) =
      coreArithmeticDef_36 (P.map (Q.R.π u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem).toEmbedding) := by
    refine Q.R.low _ _ P fun p hp q hq hqp => (Q.R.sorted w.poly_deriv_ne_zero_lem).lt_iff_lt.1 ?_
    refine Prod.Lex.toLex_lt_toLex.2 (Or.inl (h2 p q ?_))
    have h_eq_hyp_3692 := (Q.R.sorted u.poly_deriv_ne_zero_lem).lt_iff_lt.2 hqp
    rcases Prod.Lex.toLex_lt_toLex.1 h_eq_hyp_3692 with core_arithmetic_eq_of_has_deriv_lem_2 | ⟨core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem⟩
    · exact core_arithmetic_eq_of_has_deriv_lem_2
    · exfalso
      apply hq
      rw [hP, h_step_hyp_6100] at hp ⊢
      simp only [prod_prop_lem, mem_ofPred_eq] at hp ⊢
      simp only at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
      exact ⟨core_arithmetic_eq_of_has_deriv_lem_2 ▸ hp.1, lt_trans core_arithmetic_eq_of_has_deriv_lem hp.2⟩
  calc combinatoricsGraphDef_16 (Q.ε w) v (Q.R.K u.poly_deriv_ne_zero_lem w.poly_deriv_ne_zero_lem (coreArithmeticDef_36 P))
      = combinatoricsGraphDef_16 (Q.ε w) v (coreArithmeticDef_36 (Q.R.at w box)) := by rw [polynomial_rings_le_of_mvpoly_poly_lem_152, hat]
    _ = Q.S.M w.1 a b h v := ((Q.edges w).2.2 a b h v h3.1).symm
    _ = Q.S.M u.1 a b h v := by rw [h3.2]
    _ = combinatoricsGraphDef_16 (Q.ε u) v (coreArithmeticDef_36 P) := (Q.edges u).2.2 a b h v hadm

private theorem linear_recurrence_eventually_lem_6 (path : CoreArithmeticStruct504) (CombinatoricsGraphNs350 : CoreArithmeticStruct388) (cross : IsLinearRecurrenceEventuallyPred4)
    {k d : ℕ} (Q : ArtinGaloisNs206 k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)) (i : Fin (d + 2)) :
    ∀ᶠ u' in 𝓝 u, ∀ v, combinatoricsGraphDef_16 (Q.ε u') v (Q.R.K u.poly_deriv_ne_zero_lem u'.poly_deriv_ne_zero_lem (gen i)) = combinatoricsGraphDef_16 (Q.ε u) v (gen i) := by
  have IsConvexMeasureExistsPred82 : {T : ℂ | ¬(u.1.F T).Separable}.Finite := ((CombinatoricsGraphNs350 k (d + 2) Q.pos).2.2 u.1).2.1
  have h_step_hyp_43908 : ∀ j, ¬(u.1.F (Q.R.y u.poly_deriv_ne_zero_lem j)).Separable := (Q.edges u).2.1
  have hinj : Function.Injective (Q.R.y u.poly_deriv_ne_zero_lem) := fun j j' e =>
    (Q.R.sorted u.poly_deriv_ne_zero_lem).injective (by simp only [e])
  have mem : ∀ (O : Set ℂ) j, j ∈ Q.R.at u O ↔ Q.R.y u.poly_deriv_ne_zero_lem j ∈ O := by
    intro O j
    simp [ArtinGaloisNs14.at]
  set c := (Q.R.y u.poly_deriv_ne_zero_lem i).re with hc
  set e := (Q.R.y u.poly_deriv_ne_zero_lem i).im with he
  obtain ⟨δ, hδ, val_fld_2332⟩ := abs_exists_lem_508 (IsConvexMeasureExistsPred82.image Complex.re) c
  obtain ⟨η, hη, h_step_hyp_27264⟩ := abs_exists_lem_508 (IsConvexMeasureExistsPred82.image Complex.im) e
  have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc (c - δ / 2) (c + δ / 2) → T.re = c := by
    intro T hT hab
    by_contra coeff_ne_zero_of_val_lem
    have h1 := val_fld_2332 T.re ⟨T, hT, rfl⟩ coeff_ne_zero_of_val_lem
    have h2 : |T.re - c| ≤ δ / 2 := abs_sub_le_iff.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
    linarith
  have hadm : ∀ h, |h - e| < η → h ≠ e → ConvexMeasureNs1540 u.1 (c - δ / 2) (c + δ / 2) h := by
    intro h hh coeff_ne_zero_of_val_lem
    refine ⟨by linarith, fun t => ⟨?_, ?_⟩, fun x _ => ?_⟩
    · by_contra hT
      have := hcol ⟨c - δ / 2, t⟩ hT ⟨le_rfl, by linarith⟩
      simp only at this
      linarith
    · by_contra hT
      have := hcol ⟨c + δ / 2, t⟩ hT ⟨by linarith, le_rfl⟩
      simp only at this
      linarith
    · by_contra hT
      have := h_step_hyp_27264 h ⟨⟨x, h⟩, hT, rfl⟩ coeff_ne_zero_of_val_lem
      linarith
  have PolynomialRingsNs498 := hadm (e - η / 2) (by rw [show e - η / 2 - e = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have A1 := hadm (e + η / 2) (by rw [show e + η / 2 - e = η / 2 by ring, abs_of_pos (by linarith)]; linarith)
    (by linarith)
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ j, (Q.R.y u.poly_deriv_ne_zero_lem j).re ∈ Ioo (c - δ / 2) (c + δ / 2) → (Q.R.y u.poly_deriv_ne_zero_lem j).re = c :=
    fun j hj => hcol _ (h_step_hyp_43908 j) (Ioo_subset_Icc_self hj)
  have hlt : ∀ j ∈ Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}, j < i := by
    intro j hj
    rw [mem] at hj
    apply (Q.R.sorted u.poly_deriv_ne_zero_lem).lt_iff_lt.1
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨core_arithmetic_eq_of_has_deriv_lem_2 j hj.1, by simp only; linarith [hj.2]⟩)
  have h_mem_hyp_2722 : Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2} =
      insert i (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}) := by
    ext j
    rw [Finset.mem_insert, mem, mem]
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hj, hj1⟩
      by_cases hji : (Q.R.y u.poly_deriv_ne_zero_lem j).im = e
      · exact Or.inl (hinj (Complex.ext (core_arithmetic_eq_of_has_deriv_lem_2 j hj) hji))
      · refine Or.inr ⟨hj, ?_⟩
        by_contra IsSumExistsPred28
        have h1 := h_step_hyp_27264 _ ⟨_, h_step_hyp_43908 j, rfl⟩ hji
        have h2 : |(Q.R.y u.poly_deriv_ne_zero_lem j).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
        linarith
    · rintro (rfl | ⟨hj, hj0⟩)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · exact ⟨hj, by linarith⟩
  have hgen : gen i = (coreArithmeticDef_36 (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e - η / 2}))⁻¹ *
      coreArithmeticDef_36 (Q.R.at u {T | T.re ∈ Ioo (c - δ / 2) (c + δ / 2) ∧ T.im < e + η / 2}) := by
    rw [h_mem_hyp_2722, combinatorics_graph_eq_lem_4584 hlt, inv_mul_cancel_left]
  filter_upwards [abs_eventually_lem_50 cross Q u PolynomialRingsNs498, abs_eventually_lem_50 cross Q u A1] with w h0 h1 v
  rw [hgen, map_mul, map_inv]
  exact linear_recurrence_eq_lem_304 path.sum_eq_lem_1714 h0 h1 v

private theorem combinatorics_graph_eventually_lem_24 (path : CoreArithmeticStruct504) (CombinatoricsGraphNs350 : CoreArithmeticStruct388) (cross : IsLinearRecurrenceEventuallyPred4)
    {k d : ℕ} (Q : ArtinGaloisNs206 k (d + 2)) (u : CoreArithmeticNs3170 k (d + 2)) :
    ∀ᶠ u' in 𝓝 u, CoreArithmeticNs3616 (Q.R.K u.poly_deriv_ne_zero_lem u'.poly_deriv_ne_zero_lem) (Q.ε u) (Q.ε u') := by
  have core_arithmetic_eq_lem_7230 : ∀ᶠ u' in 𝓝 u, ∀ i v, combinatoricsGraphDef_16 (Q.ε u') v (Q.R.K u.poly_deriv_ne_zero_lem u'.poly_deriv_ne_zero_lem (gen i)) =
      combinatoricsGraphDef_16 (Q.ε u) v (gen i) := eventually_all.2 fun i => linear_recurrence_eventually_lem_6 path CombinatoricsGraphNs350 cross Q u i
  filter_upwards [core_arithmetic_eq_lem_7230] with u' hu'
  refine path.lift d (Fin k) (Q.ε u) _ _ _ (Q.R.lift _ _) (Q.edges u).1.1 fun v i => ?_
  rw [hu' i v, ((path.sum_eq_lem_1714 d (Fin k) (Q.ε u) v).2.2.2.1 i).1]

private theorem linear_recurrence_prop_of_cont_lem (carry : IsPrimeEqPred8) {k d : ℕ} (Q : ArtinGaloisNs206 k (d + 2))
    (sum_ne_zero_of_abs_lem : ∀ u, ∀ᶠ u' in 𝓝 u, CoreArithmeticNs3616 (Q.R.K u.poly_deriv_ne_zero_lem u'.poly_deriv_ne_zero_lem) (Q.ε u) (Q.ε u'))
    (x : ℝ → CoreArithmeticNs3170 k (d + 2)) (φ : MulAut (Order.CoreArithmeticNs212 (d + 2))) (hx : Continuous x)
    (hφ : ComplexAnalyticNs154 Q.R.K (fun θ => (x θ).poly_deriv_ne_zero_lem) φ) : CoreArithmeticNs3616 φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi))) := by
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, hf2⟩ := hφ
  have L := carry d (Fin k)
  have mvpoly_poly_val_iff_lem_2 : ∀ θ, ∀ᶠ θ' in 𝓝 θ, f θ' = Q.R.K (x θ).poly_deriv_ne_zero_lem (x θ').poly_deriv_ne_zero_lem * f θ ∧
      CoreArithmeticNs3616 (Q.R.K (x θ).poly_deriv_ne_zero_lem (x θ').poly_deriv_ne_zero_lem) (Q.ε (x θ)) (Q.ε (x θ')) := fun θ =>
    (hf θ).and ((hx.tendsto θ).eventually (sum_ne_zero_of_abs_lem (x θ)))
  set A := {θ : ℝ | CoreArithmeticNs3616 (f θ) (Q.ε (x 0)) (Q.ε (x θ))} with hA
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

theorem linear_recurrence_eq_lem_82 : IsCoreArithmeticEqPred1208 := by
  intro path CombinatoricsGraphNs350 cross k d Q
  exact ⟨combinatorics_graph_eventually_lem_24 path CombinatoricsGraphNs350 cross Q,
    linear_recurrence_prop_of_cont_lem path.carry Q (combinatorics_graph_eventually_lem_24 path CombinatoricsGraphNs350 cross Q)⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
