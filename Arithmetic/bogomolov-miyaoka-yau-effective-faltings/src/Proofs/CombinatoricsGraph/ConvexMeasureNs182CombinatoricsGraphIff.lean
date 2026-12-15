module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182

variable {Γ Δ : Type}

theorem combinatorics_graph_iff_lem_488 {I : Finset CombinatoricsGraphNs16} {ω ω' : towerBound} : coreArithmeticDef_826 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem combinatorics_graph_iff_lem_384 {I : Finset CombinatoricsGraphNs16} {ω ω' : towerBound} : IsTensorLiouvilleLtPred I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem combinatorics_graph_iff_lem_340 {g : Equiv.Perm towerBound} {I : Finset CombinatoricsGraphNs16} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, combinatorics_graph_iff_lem_488, combinatorics_graph_iff_lem_384]

theorem witt_subspace_eq_lem_1874 (g h : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (g * h) Z = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h Z) := rfl

theorem combinatorics_graph_eq_lem_4530 (Z : towerBound → Γ) : convex_measure_eq_lem_1760 1 Z = Z := rfl

theorem core_arithmetic_eq_lem_12090 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z := by
  rw [← witt_subspace_eq_lem_1874, inv_mul_cancel, combinatorics_graph_eq_lem_4530]

theorem combinatorics_graph_eq_lem_3612 (g : convexMeasureDef_312) (Z : towerBound → Γ) (Z' : towerBound → Δ) : convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 Z Z') = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g Z') := rfl

theorem combinatorics_graph_eq_lem_6082 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z') {g : convexMeasureDef_312} (hg : convex_measure_eq_lem_1760 g Z' = Z') :
    convex_measure_eq_lem_1760 g Z = Z := funext fun ω => IsConvexMeasureExistsPred82 _ _ (congrFun hg ω)

theorem combinatorics_graph_eq_lem_6060 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) :=
  fun _ _ h => IsConvexMeasureExistsPred82 fun n hn => congrFun h ⟨n, hn⟩

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem combinatorics_graph_prop_lem_972 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z') {I : Set CombinatoricsGraphNs16} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => IsConvexMeasureExistsPred82 _ _ (h e)

theorem convex_measure_prop_lem_56 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I I' : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16))
    (h' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) : DependsOn (mvpoly_poly_eq_lem_28 Z Z') ((I ∪ I' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem combinatorics_graph_eq_of_disjoint_lem_40 {g h : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := combinatorics_graph_iff_lem_340.1 hg
  obtain ⟨h₁, h₂⟩ := combinatorics_graph_iff_lem_340.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def IsDisjointIffPred (Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16) (g : convexMeasureDef_312) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem disjoint_iff_lem {I : Finset CombinatoricsGraphNs16} {g : convexMeasureDef_312} :
    IsDisjointIffPred (coreArithmeticDef_826 I) (IsTensorLiouvilleLtPred I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [IsDisjointIffPred, combinatorics_graph_iff_lem_488, combinatorics_graph_iff_lem_384]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2
    obtain ⟨g₁, g₂⟩ := combinatorics_graph_iff_lem_340.1 matrix_eq_zero_lem_168
    refine ⟨J \ I, combinatorics_graph_iff_lem_340.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨h_mem_hyp_1250, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : towerBound := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n h_mem_hyp_1250
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := combinatorics_graph_iff_lem_340.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem combinatorics_graph_iff_lem_306 {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (k g : convexMeasureDef_312) :
    IsDisjointIffPred (Y.move k.1) (Y'.move k.1) g ↔ IsDisjointIffPred Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem combinatorics_graph_prop_lem_1588 {σ g : convexMeasureDef_312} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = convexMeasureDef_264 τ) {I' I'' : Finset CombinatoricsGraphNs16}
    (hI : ∀ n, n ∈ I'' ↔ convexMeasureDef_94 τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := combinatorics_graph_iff_lem_340.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (convexMeasureDef_264 τ ω) (convexMeasureDef_94 τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine combinatorics_graph_iff_lem_340.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((convexMeasureDef_264 τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : convexMeasureDef_94 τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem disjoint_exists_lem_34 {σ g : convexMeasureDef_312} {J J' : Finset CombinatoricsGraphNs16} (hσ : CombinatoricsGraphNs702 σ J J') {I' : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (convexMeasureDef_94 τ) ↔ convexMeasureDef_94 τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, combinatorics_graph_prop_lem_1588 hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn matrix_eq_zero_lem_168 => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ matrix_eq_zero_lem_168
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have matrix_eq_zero_lem_168 := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n matrix_eq_zero_lem_168.1 matrix_eq_zero_lem_168.2 ▸ (mem n).1 hn'

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
