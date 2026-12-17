import Proofs.Finset.FinsetMod29
import Proofs.Metric.DistNnrealFinset8
import Proofs.General.AuxEqLemmas37
import Proofs.Measure.MeasureFilterDist14
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasurableMeasureIntegrableEq11
import Proofs.Measure.MeasureIntegralTendstoEq3
import Proofs.Finset.FinsetMod13
import Proofs.General.Nnreal25

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs114
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem finset_mem_lem_23 {ι : Type} (W : Finset ι) (q : ι → Finset aux_sym_247 → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset aux_sym_247, ∀ i ∈ W, q i N := by
  classical
  choose! J aux_sym_5952 using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (aux_sym_5952 i hi)⟩

private theorem sqrt_le_lem_61 {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem dist_eq_lem_152 {A : aux_sym_279} (g : aux_sym_4202) (y : A.M.F) :
    aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ^ 2 = 4 * aux_sym_2804 y.aux_sym_2728 ^ 2 - dist y (g • y) ^ 2 := by
  have h_step_42243 : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have h_step_14260 : aux_sym_2804 (g • y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := AuxNs549.aux_eq_lem_4066 g y
  have h_step_47938 : (g • y).aux_sym_181 = y.aux_sym_181 := AuxStruct53.aux_eq_lem_14757 A.toAuxStruct53 g y
  have aux_sym_903 := aux_sym_10020.aux_eq_lem_15214 y.aux_sym_2728 (g • y).aux_sym_2728
  have hdist := aux_sym_10020.dist_lem y.aux_sym_2728 (g • y).aux_sym_2728
  have h_step_46732 : dist y (g • y) ^ 2 = dist y.aux_sym_2728 (g • y).aux_sym_2728 ^ 2 := by
    rw [aux_sym_6440.dist_eq_lem_100 h_step_42243 y (g • y), h_step_47938]
    ring
  rw [← aux_sym_4781.AuxNs356.aux_eq_lem_5768]
  rw [h_step_14260] at aux_sym_903 hdist
  linarith

theorem aux_lem_22349 (hR : AuxNs6801.auxDef_5394) : sqrtFinsetCardDef := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, h_step_55877, -⟩ := hR
  intro A d n S I y e m h_step_16022 ⟨B₁, hB₁, h_step_42453⟩ he h_step_4520
  have h_step_44622 : ∀ g : aux_sym_4202, S.AuxNs4488 (g • y) := fun g => by
    obtain ⟨aux_sym_7634, hInt, hD⟩ := h_step_16022
    obtain ⟨h₁, h₂, h₃⟩ := h_step_55877 d y S.aux_sym_1745 g aux_sym_7634 hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have aux_sym_6778 : 0 ≤ S.auxDef_9810 := Real.sqrt_nonneg _
  have h_step_23599 (P : Nat.Primes) (k : aux_sym_4202) : A.auxDef_6224 P (k • y) = k • A.auxDef_6224 P y := A.aux_lem_31005 P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.auxDef_1307) :
      ((B ∪ B').card : ℝ) ≤ m + S.auxDef_1307 := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := finset_mem_lem_23 S.aux_sym_5528 (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : aux_sym_1797 → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) ∧
        Indep E (aux_sym_1256.aux_sym_9859 I) ∧ (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • w = w) ∧ dist (A.auxDef_6224 P y) w ≤ e)
    (fun P J J' aux_sym_5952 hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right aux_sym_5952)), hw⟩)
    (fun P hP => by
      by_cases h_step_55255 : P ∈ B₁
      · exact ⟨∅, fun h => (h h_step_55255).elim⟩
      obtain ⟨Γ, E, w, h_step_23585, hfix, hdist⟩ := h_step_42453 P hP h_step_55255
      obtain ⟨J, aux_sym_5952⟩ := h_step_23585.1
      exact ⟨J, fun _ => ⟨Γ, E, w, aux_sym_5952.mono (Finset.coe_subset.2 Finset.subset_union_right), h_step_23585,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', h_step_9502⟩ := aux_sym_1256.finset_exists_lem_3 K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have h_step_5758 : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have h_step_55464 {Γ : Type} {E : aux_sym_1797 → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset aux_sym_247) : Set aux_sym_247))
      (h_step_23585 : Indep E (aux_sym_1256.aux_sym_9859 I)) :=
    aux_lem_3848 E I K K' g h_step_5758 hKK' (by rwa [hIK]) h_step_9502 h_step_23585
  obtain ⟨g', N', hNN', h_step_54295, aux_sym_4717⟩ := aux_lem_16879 y h_step_16022.1 (I ∪ N₀)
  obtain ⟨B₃, h_step_1611, h₃⟩ := hT S y (g' • y) h_step_16022 (h_step_44622 g')
  obtain ⟨P, h_step_42658, h_step_55255⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.aux_sym_5528) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.aux_sym_5528.card := by
      linarith [hcard B₁ B₃ hB₁ h_step_1611, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans h_step_1611]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at h_step_55255
  obtain ⟨Γ, E, w, h_step_29946, h_step_23585, hfix, hdist⟩ := hN₀ P h_step_42658 h_step_55255.1
  obtain ⟨-, -, h_step_39269, -⟩ := h₃ P h_step_42658 h_step_55255.2
  rw [h_step_23599 P g'] at h_step_39269
  have heq := aux_lem_6849 E w g g' hfix (h_step_55464 h_step_29946 h_step_23585).1
    (aux_sym_1256.of_finset_lem_76 (aux_sym_4717 E h_step_29946) h_step_29946 hNN'.symm)
  have hlip : dist (A.auxDef_6224 P y) (g • A.auxDef_6224 P y) ≤ dist y (g • y) := by
    simpa [h_step_23599] using (A.aux_lem_20003 P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.auxDef_6224 P y) (g • A.auxDef_6224 P y) (g • w)
  have a₂ := dist_triangle4 (A.auxDef_6224 P y) w (g' • w) (g' • A.auxDef_6224 P y)
  have b₁ := dist_smul g (A.auxDef_6224 P y) w
  have b₂ := dist_smul g' w (A.auxDef_6224 P y)
  have b₃ := dist_comm w (A.auxDef_6224 P y)
  have h_step_54248 : Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 := mul_nonneg (Real.sqrt_nonneg _) (aux_sym_10020.aux_sym_6881 _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [h_step_54295, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 + (4 * e + S.auxDef_9810) :=
    sqrt_le_lem_61 (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) (by linarith)
      (dist_eq_lem_152 g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) h_step_16022 (h_step_44622 g)
  refine ⟨g, ⟨K ∪ K', h_step_5758, (aux_sym_1256.AuxNs4454.renaming h_step_9502).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ h_step_16276 => ?_⟩
  rw [Finset.mem_union, not_or] at h_step_16276
  obtain ⟨Γ, E, w, h_step_29946, h_step_23585, hfix, hdist⟩ := hN₀ Q hQ h_step_16276.1
  obtain ⟨-, aux_sym_903, -, -⟩ := h₂ Q hQ h_step_16276.2
  rw [h_step_23599 Q g] at aux_sym_903
  refine ⟨Γ × Γ, aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E, w ⊞₂ g • w, (h_step_55464 h_step_29946 h_step_23585).2, fun h hh => ?_, ?_⟩
  · have h_step_5022 : aux_decl_574 h (aux_decl_574 g E) = aux_decl_574 g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have h_step_41195 : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change aux_decl_574 g⁻¹ (aux_decl_574 h (aux_decl_574 g E)) = E
        rw [h_step_5022]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (AuxStruct53.aux_eq_lem_10995 (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw h_step_41195)
  · have := aux_sym_10020.dist_lem_19 (A.auxDef_6224 Q y) (g • A.auxDef_6224 Q y) w (g • w)
    have := dist_smul g (A.auxDef_6224 Q y) w
    linarith [dist_triangle (A.auxDef_6224 Q (y ⊞₂ g • y)) (A.auxDef_6224 Q y ⊞₂ g • A.auxDef_6224 Q y) (w ⊞₂ g • w)]

end aux_sym_4781.AuxNs114
