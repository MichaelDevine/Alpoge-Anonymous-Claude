import Proofs.General.AuxLemmas1392
import Proofs.Measure.MeasureFilterDist14
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasurableMeasureIntegrableEq11
import Proofs.Measure.MeasureIntegralTendstoEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs96

theorem aux_eq_lem_808 {L : Type*} [aux_sym_7861 L] (u v : aux_sym_6440 L) : u.aux_sym_2728 ⊞₂ v.aux_sym_2728 = (u ⊞₂ v).aux_sym_2728 := by
  rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494, aux_sym_6440.aux_eq_lem_14433, aux_sym_10020.aux_sym_7494,
    aux_sym_6440.aux_eq_lem_752, aux_sym_6440.aux_eq_lem_2289, neg_add_rev]

theorem of_finset_lem_222 {Γ : Type} {E : aux_sym_1797 → Γ} {J J' : Finset aux_sym_247} (h : DependsOn E (J : Set aux_sym_247))
    (aux_sym_5952 : J ⊆ J') :
    DependsOn E (J' : Set aux_sym_247) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (aux_sym_5952 (Finset.mem_coe.1 hi)))

theorem AuxNs334 {ι : Type} (W : Finset ι) (q : ι → Finset aux_sym_247 → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset aux_sym_247, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, aux_sym_5952⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right aux_sym_5952
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem sqrt_le_lem_47 {X r D δ : ℝ} (h_step_54353 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have h_step_27763 : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) h_step_27763 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ h_step_54353 hB two_ne_zero).1 hsq

theorem aux_eq_lem_15828 {A : aux_sym_279} (g : aux_sym_4202) (y : A.M.F) :
    aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ^ 2 = 4 * aux_sym_2804 y.aux_sym_2728 ^ 2 - dist y (g • y) ^ 2 := by
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  have hnm : aux_sym_2804 (g • y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := AuxNs549.aux_eq_lem_4066 g y
  have h_step_47938 : (g • y).aux_sym_181 = y.aux_sym_181 := AuxStruct53.aux_eq_lem_14757 A.toAuxStruct53 g y
  have e1 := aux_sym_10020.aux_eq_lem_15214 y.aux_sym_2728 (g • y).aux_sym_2728
  have e2 := aux_sym_10020.dist_lem y.aux_sym_2728 (g • y).aux_sym_2728
  have aux_sym_7858 : dist y (g • y) ^ 2 = dist y.aux_sym_2728 (g • y).aux_sym_2728 ^ 2 := by
    rw [aux_sym_6440.dist_eq_lem_100 hm y (g • y), h_step_47938]; ring
  rw [← aux_eq_lem_808]
  rw [hnm] at e1 e2
  linarith

theorem aux_sym_10821 (hR : auxDef_8072) (hX : finsetDef_385) (hD : distDef_14) (hF : distFinsetDef_5) : finsetCardDef_14 := by
  classical
  have hT : AuxNs228 := hR.2.2.2.1
  have h_step_53199 : auxDef_14129 := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m h_step_16022 h_step_19722 he h_step_4520
  obtain ⟨aux_sym_7634, h_step_23094, h_step_12033⟩ := id h_step_16022
  have h_step_55877 : ∀ g : aux_sym_4202, S.AuxNs1402 (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := h_step_53199 d y S.aux_sym_4644 g aux_sym_7634 h_step_23094
    exact (show A.AuxNs1526 (g • y) ∧ aux_sym_10033.AuxNs2652 (g • y) S.aux_sym_4644 ∧ d.D (g • y) ≤
        S.aux_sym_9049 from ⟨a, b, c.le.trans h_step_12033⟩)
  have aux_sym_6778 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
  have h_step_27897 : ∀ (P : Nat.Primes) (k : aux_sym_4202), A.auxDef_6224 P (k • y) = k • A.auxDef_6224 P y :=
      fun P k => A.aux_lem_31005 P k y
  obtain ⟨aux_sym_10729, hB1, h1⟩ := h_step_19722
  obtain ⟨N₀, hN₀⟩ := AuxNs334 S.W (fun P J => P ∉ aux_sym_10729 → ∃ (Γ : Type) (E : aux_sym_1797 → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set aux_sym_247) ∧ Indep E (aux_sym_1256.aux_sym_9859 I) ∧ (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • w = w) ∧
      dist (A.auxDef_6224 P y) w ≤ e)
    (fun P J J' aux_sym_5952 hq hP => by
      obtain ⟨Γ, E, w, hE, h_step_12352⟩ := hq hP
      exact ⟨Γ, E, w, of_finset_lem_222 hE aux_sym_5952, h_step_12352⟩)
    (fun P hP => by
      by_cases h_step_55255 : P ∈ aux_sym_10729
      · exact ⟨∅, fun h => absurd h_step_55255 h⟩
      · obtain ⟨Γ, E, w, h_step_23585, hfix, hdist⟩ := h1 P hP h_step_55255
        obtain ⟨J, aux_sym_5952⟩ := h_step_23585.1
        exact ⟨J, fun _ => ⟨Γ, E, w, aux_sym_5952, h_step_23585, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ aux_sym_10729 → ∃ (Γ : Type) (E : aux_sym_1797 → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset aux_sym_247) : Set aux_sym_247) ∧ Indep E (aux_sym_1256.aux_sym_9859 I) ∧
      (∀ h : aux_sym_4202, aux_decl_574 h E = E → h • w = w) ∧ dist (A.auxDef_6224 P y) w ≤ e := fun P hP h_step_55255 => by
    obtain ⟨Γ, E, w, hE, h_step_12352⟩ := hN₀ P hP h_step_55255
    exact ⟨Γ, E, w, of_finset_lem_222 hE Finset.subset_union_right, h_step_12352⟩
  obtain ⟨g, K', hK', h_step_9502⟩ := aux_sym_1256.finset_exists_lem_3 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have aux_sym_1538 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have aux_sym_5488 : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have h_step_14298 : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have aux_sym_5603 : auxDef_12172 I g := by
    unfold auxDef_12172; exact ⟨(I ∪ N₀) \ I ∪ K', aux_sym_1538, (aux_sym_1256.AuxNs4454.renaming h_step_9502).1⟩
  obtain ⟨g', N', hNN', h_step_54295, aux_sym_4717⟩ := hF y aux_sym_7634 (I ∪ N₀)
  obtain ⟨aux_sym_1455, aux_sym_8842, h3⟩ := hT S y (g' • y) h_step_16022 (h_step_55877 g')
  obtain ⟨P, h_step_42658, h_step_55255⟩ : ∃ P ∈ S.W, P ∉ aux_sym_10729 ∪ aux_sym_1455 := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ aux_sym_10729 ∪ aux_sym_1455 from fun P hP => hno P hP)
    have aux_sym_514 := Finset.card_union_le aux_sym_10729 aux_sym_1455
    have hc : (S.W.card : ℝ) ≤ aux_sym_10729.card + aux_sym_1455.card := by exact_mod_cast hc1.trans aux_sym_514
    have h0 : (0 : ℝ) ≤ aux_sym_1455.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at h_step_55255
  obtain ⟨Γ, E, w, h_step_29946, h_step_23585, hfix, hdist⟩ := hN P h_step_42658 h_step_55255.1
  obtain ⟨-, -, h_step_37123, -⟩ := h3 P h_step_42658 h_step_55255.2
  rw [h_step_27897 P g'] at h_step_37123
  have h_step_22154 := hX E I ((I ∪ N₀) \ I) K' g aux_sym_1538 aux_sym_5488 (of_finset_lem_222 h_step_29946 h_step_14298) h_step_9502 h_step_23585
  have h_step_29347 : Indep (aux_decl_574 g' E) E := aux_sym_1256.of_finset_lem_76 (aux_sym_4717 E h_step_29946) h_step_29946 hNN'.symm
  have heq := hD E w g g' hfix h_step_22154.1 h_step_29347
  have hlip : dist (A.auxDef_6224 P y) (A.auxDef_6224 P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.aux_lem_20003 P).dist_le_mul y (g • y)
  rw [h_step_27897 P g] at hlip
  have a1 := dist_triangle4 w (A.auxDef_6224 P y) (g • A.auxDef_6224 P y) (g • w)
  have a2 := dist_triangle4 (A.auxDef_6224 P y) w (g' • w) (g' • A.auxDef_6224 P y)
  have aux_sym_8407 := _root_.dist_smul g (A.auxDef_6224 P y) w
  have aux_sym_6691 := _root_.dist_smul g' w (A.auxDef_6224 P y)
  have aux_sym_5404 := dist_comm w (A.auxDef_6224 P y)
  have hd' : Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 := mul_nonneg (Real.sqrt_nonneg _) (aux_sym_10020.aux_sym_6881 _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [h_step_54295, mul_pow, hs]
  have hchain : Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 - (4 * e + S.aux_sym_79) ≤ dist y (g • y) := by linarith
  have hnorm : aux_sym_2804 (y ⊞₂ g • y).aux_sym_2728 ≤ Real.sqrt 2 * aux_sym_2804 y.aux_sym_2728 + (4 * e + S.aux_sym_79) :=
    sqrt_le_lem_47 (aux_sym_10020.aux_sym_6881 _) (aux_sym_10020.aux_sym_6881 _) (by linarith) dist_nonneg
        (aux_eq_lem_15828 g y) hchain
  obtain ⟨aux_sym_7296, aux_sym_4104, h2⟩ := hT S y (g • y) h_step_16022 (h_step_55877 g)
  refine ⟨g, aux_sym_5603, hnorm, ?_⟩
  unfold auxDef_200 AuxNs1460.AuxNs6603
  refine ⟨aux_sym_10729 ∪ aux_sym_7296, ?_, fun Q hQ h_step_16276 => ?_⟩
  · have hc := Finset.card_union_le aux_sym_10729 aux_sym_7296
    have hc' : ((aux_sym_10729 ∪ aux_sym_7296).card : ℝ) ≤ aux_sym_10729.card + aux_sym_7296.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at h_step_16276
    obtain ⟨Γ, E, w, h_step_29946, h_step_23585, hfix, hdist⟩ := hN Q hQ h_step_16276.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ h_step_16276.2
    rw [h_step_27897 Q g] at h2b
    have h_step_22154 := hX E I ((I ∪ N₀) \ I) K' g aux_sym_1538 aux_sym_5488 (of_finset_lem_222 h_step_29946 h_step_14298) h_step_9502 h_step_23585
    refine ⟨Γ × Γ, aux_sym_1256.aux_sym_352 (aux_decl_574 g E) E, w ⊞₂ g • w, h_step_22154.2, fun h hh => ?_, ?_⟩
    · have hA : aux_decl_574 h (aux_decl_574 g E) = aux_decl_574 g E := congrArg (fun F : aux_sym_1797 → Γ × Γ => fun ω => (F ω).1) hh
      have hB : aux_decl_574 h E = E := congrArg (fun F : aux_sym_1797 → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_step_41195 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show aux_decl_574 g⁻¹ (aux_decl_574 h (aux_decl_574 g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := AuxStruct53.aux_eq_lem_10995 (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_step_41195]
    · have aux_sym_903 := aux_sym_10020.dist_lem_19 (A.auxDef_6224 Q y) (g • A.auxDef_6224 Q y) w (g • w)
      have aux_sym_8407 := _root_.dist_smul g (A.auxDef_6224 Q y) w
      have aux_sym_9805 := dist_triangle (A.auxDef_6224 Q (y ⊞₂ g • y)) (A.auxDef_6224 Q y ⊞₂ g • A.auxDef_6224 Q y) (w ⊞₂ g • w)
      linarith

theorem aux_lem_26773 : auxDef_11803 := fun _ _ hR hX hD hF => aux_sym_10821 hR hX hD hF

end aux_sym_5167.E.AuxNs96.aux_sym_8188.AuxNs284
