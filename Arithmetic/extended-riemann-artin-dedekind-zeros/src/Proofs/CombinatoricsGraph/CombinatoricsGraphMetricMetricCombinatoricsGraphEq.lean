module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphMetricCombinatoricsGraphNs628

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinDedekindLSeries.PolynomialRingsNs52.CombinatoricsGraphMetricNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

section Metric

variable {X : Type} [MetricSpace X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X]

theorem combinatorics_graph_eq_lem_5928 (c : convexMeasureDef_312) (u : X) : dist (c⁻¹ • u) u = dist (c • u) u := by
  calc dist (c⁻¹ • u) u = dist (c • c⁻¹ • u) (c • u) := (dist_smul c (c⁻¹ • u) u).symm
    _ = dist u (c • u) := by rw [smul_inv_smul]
    _ = dist (c • u) u := dist_comm _ _

theorem combinatorics_graph_le_lem_1836 (ς b : convexMeasureDef_312) {u : X} (hb : b • u = u) : dist ((ς * b * ς⁻¹) • u) u ≤ 2 * dist (ς • u) u := by
  have e1 : dist ((ς * b * ς⁻¹) • u) (ς • u) = dist (ς⁻¹ • u) u := by
    rw [mul_smul, mul_smul, dist_smul]
    calc dist (b • ς⁻¹ • u) u = dist (b • ς⁻¹ • u) (b • u) := by rw [hb]
      _ = dist (ς⁻¹ • u) u := dist_smul b (ς⁻¹ • u) u
  calc dist ((ς * b * ς⁻¹) • u) u ≤ dist ((ς * b * ς⁻¹) • u) (ς • u) + dist (ς • u) u := dist_triangle _ _ _
    _ = 2 * dist (ς • u) u := by rw [e1, combinatorics_graph_eq_lem_5928]; ring

theorem combinatorics_graph_le_lem_456 (π c : convexMeasureDef_312) {u : X} (hπ : π • u = u) :
    dist ((π⁻¹ * c⁻¹ * π * c) • u) u ≤ 2 * dist (c • u) u := by
  have hπ' : π⁻¹ • u = u := by rw [inv_smul_eq_iff, hπ]
  simp only [mul_smul]
  have e1 : dist (π⁻¹ • c⁻¹ • π • c • u) u = dist (c⁻¹ • π • c • u) u := by
    have e := dist_smul π⁻¹ (c⁻¹ • π • c • u) u
    rwa [hπ'] at e
  have e2 : dist (c⁻¹ • π • c • u) (c⁻¹ • u) = dist (c • u) u := by
    rw [dist_smul]
    have e := dist_smul π (c • u) u
    rwa [hπ] at e
  rw [e1]
  calc dist (c⁻¹ • π • c • u) u ≤ dist (c⁻¹ • π • c • u) (c⁻¹ • u) + dist (c⁻¹ • u) u := dist_triangle _ _ _
    _ = 2 * dist (c • u) u := by rw [e2, combinatorics_graph_eq_lem_5928]; ring

end Metric

section CoreArithmeticNs822

def top (F : Finset CombinatoricsGraphNs16) : ℕ := F.sup (fun m : CombinatoricsGraphNs16 => m.2) + 1

theorem combinatorics_graph_eq_lem_4450 {F : Finset CombinatoricsGraphNs16} {n : CombinatoricsGraphNs16} (h : top F ≤ n.2) : n ∉ F := fun hn => by
  have := Finset.le_sup (f := fun m : CombinatoricsGraphNs16 => m.2) hn
  unfold top at h
  exact Nat.not_succ_le_self _ (h.trans this)

variable {G : Type} [AddCommGroup G] [Fintype G]

def combinatoricsGraphDef_234 (F : Finset CombinatoricsGraphNs16) (s : ℕ) (α : G) : CombinatoricsGraphNs16 := (s, top F + (Fintype.equivFin G α : ℕ))

def combinatoricsGraphDef_526 (G : Type) [Fintype G] (F : Finset CombinatoricsGraphNs16) (s : ℕ) : Finset CombinatoricsGraphNs16 :=
  Finset.univ.image fun α : G => ((s, top F + (Fintype.equivFin G α : ℕ)) : CombinatoricsGraphNs16)

def convexMeasureDef_462 (F : Finset CombinatoricsGraphNs16) (n : CombinatoricsGraphNs16) : G :=
  (Fintype.equivFin G).symm ⟨(n.2 - top F) % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩

theorem combinatorics_graph_mem_lem_68 (F : Finset CombinatoricsGraphNs16) (s : ℕ) (α : G) : convexMeasureDef_462 F (combinatoricsGraphDef_234 F s α) = α := by
  unfold convexMeasureDef_462 combinatoricsGraphDef_234
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Fintype.equivFin G α).2])

omit [AddCommGroup G] in
theorem combinatorics_graph_mem_lem_398 (F : Finset CombinatoricsGraphNs16) (s : ℕ) (α : G) : combinatoricsGraphDef_234 F s α ∈ combinatoricsGraphDef_526 G F s :=
  Finset.mem_image_of_mem _ (Finset.mem_univ α)

omit [AddCommGroup G] in
theorem combinatorics_graph_exists_lem_372 (F : Finset CombinatoricsGraphNs16) (s : ℕ) (α : G) : combinatoricsGraphDef_234 F s α ∉ F :=
  combinatorics_graph_eq_lem_4450 (by simp [combinatoricsGraphDef_234])

omit [AddCommGroup G] in
theorem combinatorics_graph_eq_lem_122 {F : Finset CombinatoricsGraphNs16} {s : ℕ} {n : CombinatoricsGraphNs16} (h : n ∈ combinatoricsGraphDef_526 G F s) : ∃ α : G, combinatoricsGraphDef_234 F s α = n := by
  obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 h
  exact ⟨α, rfl⟩

omit [AddCommGroup G] in
theorem combinatorics_graph_eq_lem_2014 {F : Finset CombinatoricsGraphNs16} {s : ℕ} {n : CombinatoricsGraphNs16} (h : n ∈ combinatoricsGraphDef_526 G F s) : n ∉ F := by
  obtain ⟨α, rfl⟩ := combinatorics_graph_eq_lem_122 h
  exact combinatorics_graph_exists_lem_372 F s α

omit [AddCommGroup G] in
theorem combinatorics_graph_eq_lem_4816 {F : Finset CombinatoricsGraphNs16} {s : ℕ} {n : CombinatoricsGraphNs16} (h : n ∈ combinatoricsGraphDef_526 G F s) : ConvexMeasureTypeclass.size n = s + 2 := by
  obtain ⟨α, rfl⟩ := combinatorics_graph_eq_lem_122 h
  rfl

end CoreArithmeticNs822

section CoreArithmeticNs502

variable {G : Type} [AddCommGroup G] [Fintype G] {Q : Type} [Group Q] [Fintype Q]
  (F : Finset CombinatoricsGraphNs16) (s : ℕ) (hs : s + 2 = Fintype.card Q) (hf : G → Q)

def combinatoricsGraphDef_240 (n : CombinatoricsGraphNs16) (hn : ConvexMeasureTypeclass.size n = s + 2) : Fin (ConvexMeasureTypeclass.size n) ≃ Q :=
  (finCongr (hn.trans hs)).trans (Fintype.equivFin Q).symm

def combinatoricsGraphDef_338 (ω : towerBound) (α : G) : Q := combinatoricsGraphDef_240 s hs (combinatoricsGraphDef_234 F s α) rfl (ω (combinatoricsGraphDef_234 F s α))

def combinatoricsGraphDef_66 (x : G) (n : CombinatoricsGraphNs16) : Equiv.Perm (Fin (ConvexMeasureTypeclass.size n)) :=
  if h : n ∈ combinatoricsGraphDef_526 G F s then (combinatoricsGraphDef_240 s hs n (combinatorics_graph_eq_lem_4816 h)).symm.permCongr (Equiv.mulRight (hf (x - convexMeasureDef_462 F n)))
  else 1

theorem combinatorics_graph_eq_lem_2694 (x : G) {n : CombinatoricsGraphNs16} (h : n ∉ combinatoricsGraphDef_526 G F s) : combinatoricsGraphDef_66 F s hs hf x n = 1 := dif_neg h

def wittSubspaceDef_454 (a : towerBound → G) (ha : ∀ ω ω', (∀ n ∉ combinatoricsGraphDef_526 G F s, ω n = ω' n) → a ω = a ω') : Equiv.Perm towerBound :=
  mvpolyPolyDef_574 (combinatoricsGraphDef_526 G F s) (fun ω => combinatoricsGraphDef_66 F s hs hf (a ω)) (fun _ _ hn => combinatorics_graph_eq_lem_2694 F s hs hf _ hn)
    (fun ω ω' h => congrArg (combinatoricsGraphDef_66 F s hs hf) (ha ω ω' h))

variable {a : towerBound → G} {ha : ∀ ω ω', (∀ n ∉ combinatoricsGraphDef_526 G F s, ω n = ω' n) → a ω = a ω'}

theorem matrix_linear_eq_lem_2866 (ω : towerBound) (n : CombinatoricsGraphNs16) : wittSubspaceDef_454 F s hs hf a ha ω n = combinatoricsGraphDef_66 F s hs hf (a ω) n (ω n) := rfl

theorem combinatorics_graph_eq_lem_172 (ω : towerBound) (n : CombinatoricsGraphNs16) :
    (wittSubspaceDef_454 F s hs hf a ha).symm ω n = (combinatoricsGraphDef_66 F s hs hf (a ω) n).symm (ω n) := rfl

theorem combinatorics_graph_eq_lem_6384 (ω : towerBound) {n : CombinatoricsGraphNs16} (h : n ∉ combinatoricsGraphDef_526 G F s) : wittSubspaceDef_454 F s hs hf a ha ω n = ω n :=
  combinatorics_graph_eq_lem_2462 ω h

theorem combinatorics_graph_eq_lem_5886 (ω : towerBound) (α : G) :
    combinatoricsGraphDef_338 F s hs (wittSubspaceDef_454 F s hs hf a ha ω) α = combinatoricsGraphDef_338 F s hs ω α * hf (a ω - α) := by
  simp only [combinatoricsGraphDef_338, matrix_linear_eq_lem_2866, combinatoricsGraphDef_66, dif_pos (combinatorics_graph_mem_lem_398 F s α), Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_mulRight, combinatorics_graph_mem_lem_68]

theorem inj_disjoint_eq_lem_2 {ω ω' : towerBound} (h : ∀ n ∈ combinatoricsGraphDef_526 G F s, ω n = ω' n) : combinatoricsGraphDef_338 (G := G) F s hs ω = combinatoricsGraphDef_338 F s hs ω' := by
  funext α
  unfold combinatoricsGraphDef_338
  rw [h _ (combinatorics_graph_mem_lem_398 F s α)]

end CoreArithmeticNs502

section Core

variable {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]

theorem matrix_linear_eq_of_inj_coeff_lem {I J I' : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I J) (h_step_hyp_432 : Disjoint I I') (h_disjoint_hyp_46 : Disjoint J I')
    {T : towerBound → Γ} (hT : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is T) {A : towerBound → G} (h_dvd_hyp_154 : DependsOn A (J : Set CombinatoricsGraphNs16)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : convexMeasureDef_312} (h_le_hyp_12106 : Renaming ς.1 (I ∪ J))
    (h_step_hyp_48530 : convex_measure_eq_lem_1760 ς A = fun ω => A ω + ι (T ω)) {g : convexMeasureDef_312} (hg : CombinatoricsGraphNs628 g I I') :
    ∃ π b : convexMeasureDef_312, (∃ S : Finset CombinatoricsGraphNs16, Renaming π.1 S ∧ Disjoint I S) ∧
      (∃ S : Finset CombinatoricsGraphNs16, Renaming b.1 S ∧ Disjoint I S) ∧ g = π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹) := by
  classical
  by_cases hQ : Fintype.card (Equiv.Perm (CombinatoricsGraphStruct6 I')) ≤ 1
  · have hsub : Subsingleton (Equiv.Perm (CombinatoricsGraphStruct6 I')) := Fintype.card_le_one_iff_subsingleton.1 hQ
    have hg1 : g = 1 := by
      refine Subtype.ext (Equiv.ext fun ω => ?_)
      rw [hg.disjoint_exists_lem_56, Subsingleton.elim (IsCombinatoricsGraphLtPred14 hg ω) 1]
      exact combinatorics_graph_lt_lem_502 I' ω
    refine ⟨1, 1, ⟨∅, Renaming.mvpoly_poly_eq_lem _, Finset.disjoint_empty_right _⟩,
      ⟨∅, Renaming.mvpoly_poly_eq_lem _, Finset.disjoint_empty_right _⟩, ?_⟩
    rw [hg1]
    group
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s + 2 = Fintype.card (Equiv.Perm (CombinatoricsGraphStruct6 I')) :=
    ⟨Fintype.card (Equiv.Perm (CombinatoricsGraphStruct6 I')) - 2, by omega⟩
  set F : Finset CombinatoricsGraphNs16 := I ∪ J ∪ I'
  set K : Finset CombinatoricsGraphNs16 := combinatoricsGraphDef_526 G F s
  have hKI : ∀ n ∈ K, n ∉ I := fun n hn h => combinatorics_graph_eq_lem_2014 hn (by simp [F, h])
  have h_step_hyp_28052 : ∀ n ∈ K, n ∉ J := fun n hn h => combinatorics_graph_eq_lem_2014 hn (by simp [F, h])
  have h_mem_hyp_1480 : ∀ n ∈ K, n ∉ I' := fun n hn h => combinatorics_graph_eq_lem_2014 hn (by simp [F, h])
  have h_step_hyp_51326 : DependsOn T (I : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 hT
  have det_exists_lem_30 : Setoid.ker T = coreArithmeticDef_826 I := CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 hT
  let hf : G → Equiv.Perm (CombinatoricsGraphStruct6 I') := fun x => if h : ∃ ω, ι (T ω) = x then IsCombinatoricsGraphLtPred14 hg h.choose else 1
  have matrix_linear_eq_lem_8898 : ∀ ω, hf (ι (T ω)) = IsCombinatoricsGraphLtPred14 hg ω := by
    intro ω
    have hex : ∃ ω', ι (T ω') = ι (T ω) := ⟨ω, rfl⟩
    simp only [hf, dif_pos hex]
    apply hg.core_arithmetic_eq_lem_13856
    have e : T hex.choose = T ω := hι hex.choose_spec
    have matrix_eq_lem_224 : (coreArithmeticDef_826 I) hex.choose ω := by
      rw [← det_exists_lem_30]
      exact e
    exact combinatorics_graph_iff_lem_488.1 matrix_eq_lem_224
  have h_ne_zero_hyp_1368 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → A ω = A ω' := fun ω ω' h =>
    h_dvd_hyp_154 fun i hi => h i fun hk => h_step_hyp_28052 i hk hi
  let a₁ : towerBound → G := fun ω => A ω + ι (T ω)
  have hA1 : ∀ ω ω', (∀ n ∉ K, ω n = ω' n) → a₁ ω = a₁ ω' := fun ω ω' h => by
    simp only [a₁]
    rw [h_ne_zero_hyp_1368 ω ω' h, h_step_hyp_51326 fun i hi => h i fun hk => hKI i hk hi]
  let β := wittSubspaceDef_454 F s hs hf A h_ne_zero_hyp_1368
  let β' := wittSubspaceDef_454 F s hs hf a₁ hA1
  let Φ : towerBound → Equiv.Perm (CombinatoricsGraphStruct6 I') := fun ω => combinatoricsGraphDef_338 F s hs ω (A ω)
  have hΦ : ∀ ω ω', (∀ n ∉ I', ω n = ω' n) → Φ ω = Φ ω' := fun ω ω' h => by
    simp only [Φ]
    rw [inj_disjoint_eq_lem_2 F s hs fun n hn => h n (h_mem_hyp_1480 n hn), h_dvd_hyp_154 fun i hi => h i fun hk => Finset.disjoint_left.1 h_disjoint_hyp_46 hi hk]
  let π := mvpolyPolyDef_18 I' Φ hΦ
  have h_prod_mem_hyp_30 : Renaming β (J ∪ K) :=
    combinatorics_graph_prop_lem_638 Finset.subset_union_right fun ω ω' h =>
      congrArg (combinatoricsGraphDef_66 F s hs hf) (h_dvd_hyp_154 fun i hi => h i (Finset.mem_union_left _ hi))
  have h_mem_hyp_4190 : Renaming π (J ∪ K ∪ I') := by
    refine combinatorics_graph_prop_lem_890 Finset.subset_union_right fun ω ω' h => ?_
    simp only [Φ]
    rw [inj_disjoint_eq_lem_2 F s hs fun n hn => h n (Finset.mem_union_left _ (Finset.mem_union_right _ hn)),
      h_dvd_hyp_154 fun i hi => h i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))]
  let b : convexMeasureDef_312 := ⟨β, J ∪ K, h_prod_mem_hyp_30⟩
  let h_step_hyp_57962 : convexMeasureDef_312 := ⟨π, J ∪ K ∪ I', h_mem_hyp_4190⟩
  have h_disjoint_hyp_32 : Disjoint I (J ∪ K) := Finset.disjoint_union_right.2 ⟨hIJ, Finset.disjoint_left.2 fun n hn hk => hKI n hk hn⟩
  have hconj : (ς * b * ς⁻¹).1 = β' := by
    refine Equiv.ext fun ω => funext fun n => ?_
    show ς.1 (β (ς.1.symm ω)) n = β' ω n
    have hoff : ∀ (x : towerBound) (k : CombinatoricsGraphNs16), k ∉ I ∪ J → ς.1 x k = x k := fun x k hk => combinatorics_graph_iff_lem_384.1 (h_le_hyp_12106.1 x) k hk
    have h_step_hyp_20590 : ∀ (x : towerBound) (k : CombinatoricsGraphNs16), k ∉ I ∪ J → ς.1.symm x k = x k := fun x k hk =>
      combinatorics_graph_iff_lem_384.1 (h_le_hyp_12106.core_arithmetic_eq_lem_90.1 x) k hk
    by_cases hn : n ∈ I ∪ J
    · have h_ne_zero_hyp_1976 : n ∉ K := fun hk => by
        rcases Finset.mem_union.1 hn with h | h
        · exact hKI n hk h
        · exact h_step_hyp_28052 n hk h
      have e1 : ∀ k ∈ I ∪ J, β (ς.1.symm ω) k = ς.1.symm ω k := fun k hk => by
        apply combinatorics_graph_eq_lem_6384
        intro hk'
        rcases Finset.mem_union.1 hk with h | h
        · exact hKI k hk' h
        · exact h_step_hyp_28052 k hk' h
      rw [combinatorics_graph_iff_lem_488.1 (h_le_hyp_12106.2 _ _ (combinatorics_graph_iff_lem_488.2 e1)) n hn, Equiv.apply_symm_apply, combinatorics_graph_eq_lem_6384 _ _ _ _ _ h_ne_zero_hyp_1976]
    · have hA' : A (ς.1.symm ω) = a₁ ω := congrFun h_step_hyp_48530 ω
      rw [hoff _ n hn, matrix_linear_eq_lem_2866, matrix_linear_eq_lem_2866, hA', h_step_hyp_20590 ω n hn]
  have h_step_hyp_38392 : ∀ ω, π.symm (β'.symm (π (β' ω))) = g.1 ω := by
    intro ω
    have h1 : ∀ n ∉ K, β' ω n = ω n := fun n hn => combinatorics_graph_eq_lem_6384 _ _ _ _ ω hn
    have h_step_hyp_56554 : A (β' ω) = A ω := h_ne_zero_hyp_1368 _ _ h1
    have val_fld_5822 : T (β' ω) = T ω := h_step_hyp_51326 fun i hi => h1 i fun hk => hKI i hk hi
    have hx1 : IsPrimeLePred116 I' (β' ω) = IsPrimeLePred116 I' ω := funext fun m => h1 m.1 fun hk => h_mem_hyp_1480 m.1 hk m.2
    have val_fld_4958 : combinatoricsGraphDef_338 F s hs (β' ω) (A ω) = combinatoricsGraphDef_338 F s hs ω (A ω) * IsCombinatoricsGraphLtPred14 hg ω := by
      rw [combinatorics_graph_eq_lem_5886]
      simp only [a₁, add_sub_cancel_left, matrix_linear_eq_lem_8898]
    have h2 : π (β' ω) = core_arithmetic_exists_of_log_surj_lem I' (β' ω) ((combinatoricsGraphDef_338 F s hs ω (A ω) * IsCombinatoricsGraphLtPred14 hg ω) (IsPrimeLePred116 I' ω)) := by
      show core_arithmetic_exists_of_log_surj_lem I' (β' ω) (combinatoricsGraphDef_338 F s hs (β' ω) (A (β' ω)) (IsPrimeLePred116 I' (β' ω))) = _
      rw [h_step_hyp_56554, val_fld_4958, hx1]
    have h3 : β'.symm (π (β' ω)) = core_arithmetic_exists_of_log_surj_lem I' ω ((combinatoricsGraphDef_338 F s hs ω (A ω) * IsCombinatoricsGraphLtPred14 hg ω) (IsPrimeLePred116 I' ω)) := by
      have ha : a₁ (π (β' ω)) = a₁ ω := by
        rw [← hA1 _ _ h1]
        simp only [a₁]
        rw [h2, h_dvd_hyp_154 fun i hi => combinatorics_graph_mem_lem_198 _ _ fun h => Finset.disjoint_left.1 h_disjoint_hyp_46 hi h,
          h_step_hyp_51326 fun i hi => combinatorics_graph_mem_lem_198 _ _ fun h => Finset.disjoint_left.1 h_step_hyp_432 hi h]
      funext n
      rw [combinatorics_graph_eq_lem_172, ha]
      by_cases h_step_hyp_56662 : n ∈ I'
      · have h_ne_zero_hyp_1976 : n ∉ K := fun hk => h_mem_hyp_1480 n hk h_step_hyp_56662
        rw [combinatorics_graph_eq_lem_2694 F s hs hf _ h_ne_zero_hyp_1976, h2, combinatorics_graph_eq_lem_1800 _ _ h_step_hyp_56662, combinatorics_graph_eq_lem_1800 _ _ h_step_hyp_56662]
        rfl
      · rw [h2, combinatorics_graph_mem_lem_198 _ _ h_step_hyp_56662, combinatorics_graph_mem_lem_198 _ _ h_step_hyp_56662, matrix_linear_eq_lem_2866, Equiv.symm_apply_apply]
    rw [h3, hg.disjoint_exists_lem_56]
    show core_arithmetic_exists_of_log_surj_lem I' (core_arithmetic_exists_of_log_surj_lem I' ω _) ((combinatoricsGraphDef_338 F s hs (core_arithmetic_exists_of_log_surj_lem I' ω _) (A (core_arithmetic_exists_of_log_surj_lem I' ω _))).symm (IsPrimeLePred116 I' (core_arithmetic_exists_of_log_surj_lem I' ω _))) = _
    rw [inj_disjoint_eq_lem_2 F s hs (fun n hn => combinatorics_graph_mem_lem_198 _ _ fun h => h_mem_hyp_1480 n hn h),
      h_dvd_hyp_154 fun i hi => combinatorics_graph_mem_lem_198 _ _ fun h => Finset.disjoint_left.1 h_disjoint_hyp_46 hi h, combinatorics_graph_eq_lem_5580, combinatorics_graph_lt_lem_558,
      Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  refine ⟨h_step_hyp_57962, b, ⟨J ∪ K ∪ I', h_mem_hyp_4190, Finset.disjoint_union_right.2 ⟨h_disjoint_hyp_32, h_step_hyp_432⟩⟩, ⟨J ∪ K, h_prod_mem_hyp_30, h_disjoint_hyp_32⟩, ?_⟩
  generalize hc : ς * b * ς⁻¹ = c at hconj
  refine Subtype.ext (Equiv.ext fun ω => ?_)
  show g.1 ω = π.symm (c.1.symm (π (c.1 ω)))
  rw [hconj]
  exact (h_step_hyp_38392 ω).symm

theorem combinatorics_graph_prop_of_inj_disjoint_lem {X : Type} [MetricSpace X] [MulAction convexMeasureDef_312 X] [IsIsometricSMul convexMeasureDef_312 X]
    {I J I' : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I J) (h_step_hyp_432 : Disjoint I I') (h_disjoint_hyp_46 : Disjoint J I')
    {T : towerBound → Γ} (hT : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is T) {A : towerBound → G} (h_dvd_hyp_154 : DependsOn A (J : Set CombinatoricsGraphNs16)) {ι : Γ → G}
    (hι : Function.Injective ι) {ς : convexMeasureDef_312} (h_le_hyp_12106 : Renaming ς.1 (I ∪ J))
    (h_step_hyp_48530 : convex_measure_eq_lem_1760 ς A = fun ω => A ω + ι (T ω)) {u : X} (hu : ConvexMeasureConeNs26 I u) {δ : ℝ} (hδ : dist (ς • u) u ≤ δ)
    {g : convexMeasureDef_312} (hg : CombinatoricsGraphNs628 g I I') : dist (g • u) u ≤ 4 * δ := by
  obtain ⟨π, b, ⟨S, hS, hIS⟩, ⟨S', hS', h_step_hyp_472⟩, rfl⟩ := matrix_linear_eq_of_inj_coeff_lem hIJ h_step_hyp_432 h_disjoint_hyp_46 hT h_dvd_hyp_154 hι h_le_hyp_12106 h_step_hyp_48530 hg
  have hπ : π • u = u := hu π S hS hIS
  have hb : b • u = u := hu b S' hS' h_step_hyp_472
  calc dist ((π⁻¹ * (ς * b * ς⁻¹)⁻¹ * π * (ς * b * ς⁻¹)) • u) u ≤ 2 * dist ((ς * b * ς⁻¹) • u) u :=
        combinatorics_graph_le_lem_456 π _ hπ
    _ ≤ 2 * (2 * dist (ς • u) u) := by gcongr; exact combinatorics_graph_le_lem_1836 ς b hb
    _ ≤ 4 * δ := by linarith

end Core

end ArtinDedekindLSeries.PolynomialRingsNs52.CombinatoricsGraphMetricNs
