module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart44
@[expose] public section
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
variable {Γ Δ : Type}
theorem combinatorics_graph_iff_lem_488 {I : Finset CombinatoricsGraphNs16} {ω ω' : towerBound} : coreArithmeticDef_826 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [coreArithmeticDef_826, Setoid.ker_def, funext_iff, Subtype.forall]
theorem combinatorics_graph_iff_lem_384 {I : Finset CombinatoricsGraphNs16} {ω ω' : towerBound} : IsTensorLiouvilleLtPred I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [IsTensorLiouvilleLtPred, Setoid.ker_def, funext_iff, Subtype.forall]
theorem combinatorics_graph_iff_lem_340 {g : Equiv.Perm towerBound} {I : Finset CombinatoricsGraphNs16} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, combinatorics_graph_iff_lem_384, combinatorics_graph_iff_lem_488]
theorem witt_subspace_eq_lem_1874 (g h : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (g * h) Z = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h Z) := rfl
theorem combinatorics_graph_eq_lem_4530 (Z : towerBound → Γ) : convex_measure_eq_lem_1760 1 Z = Z := rfl
theorem core_arithmetic_eq_lem_12090 (g : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Z) = Z :=
  funext fun _ => by simp [convex_measure_eq_lem_1760, Equiv.Perm.inv_def]
theorem combinatorics_graph_eq_lem_3612 (g : convexMeasureDef_312) (Z : towerBound → Γ) (Z' : towerBound → Δ) :
    convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 Z Z') = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g Z) (convex_measure_eq_lem_1760 g Z') := rfl
theorem combinatorics_graph_eq_lem_6082 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z') {g : convexMeasureDef_312}
    (hg : convex_measure_eq_lem_1760 g Z' = Z') : convex_measure_eq_lem_1760 g Z = Z := funext fun _ => IsConvexMeasureExistsPred82 _ _ (congrFun hg _)
theorem combinatorics_graph_eq_lem_6060 {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (IsConvexMeasureExistsPred82 : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) := fun _ _ hω => IsConvexMeasureExistsPred82 fun n hn => congrFun hω ⟨n, hn⟩
theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ h => funext fun n => h n n.2
theorem combinatorics_graph_prop_lem_972 {Z : towerBound → Γ} {Z' : towerBound → Δ} (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z Z') {I : Set CombinatoricsGraphNs16}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω => IsConvexMeasureExistsPred82 _ _ (h hω)
theorem convex_measure_prop_lem_56 {Z : towerBound → Γ} {Z' : towerBound → Δ} {I I' : Finset CombinatoricsGraphNs16}
    (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) (h' : DependsOn Z' (I' : Set CombinatoricsGraphNs16)) :
    DependsOn (mvpoly_poly_eq_lem_28 Z Z') ((I ∪ I' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun _ _ hω => Prod.ext (h fun n hn => hω n (by simp [hn])) (h' fun n hn => hω n (by simp [hn]))
theorem combinatorics_graph_eq_of_disjoint_lem_40 {g h : convexMeasureDef_312} {I I' : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I)
    (hh : Renaming h.1 I') (hd : Disjoint I I') : g * h = h * g := by
  rw [combinatorics_graph_iff_lem_340] at hg hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  by_cases hn : n ∈ I
  · rw [hh.1 _ n (Finset.disjoint_left.1 hd hn)]
    exact hg.2 _ _ (fun m hm => hh.1 ω m (Finset.disjoint_left.1 hd hm)) n hn
  by_cases hn' : n ∈ I'
  · rw [hg.1 _ n hn]
    exact hh.2 _ _ (fun m hm => (hg.1 ω m (Finset.disjoint_right.1 hd hm)).symm) n hn'
  rw [hg.1 _ n hn, hh.1 _ n hn', hh.1 _ n hn', hg.1 _ n hn]
def IsDisjointIffPred (Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16) (g : convexMeasureDef_312) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')
theorem disjoint_iff_lem {I : Finset CombinatoricsGraphNs16} {g : convexMeasureDef_312} :
    IsDisjointIffPred (coreArithmeticDef_826 I) (IsTensorLiouvilleLtPred I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [IsDisjointIffPred, combinatorics_graph_iff_lem_488, combinatorics_graph_iff_lem_384]
  refine ⟨fun ⟨hfix, hoff⟩ => ?_, fun ⟨I', hg, hI⟩ => ?_⟩
  · obtain ⟨J, matrix_eq_zero_lem_168⟩ := g.2; rw [combinatorics_graph_iff_lem_340] at matrix_eq_zero_lem_168
    refine ⟨J \ I, combinatorics_graph_iff_lem_340.2 ⟨fun ω n hn => ?_, fun ω ω' h n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hnI : n ∈ I
      exacts [hfix ω n hnI, matrix_eq_zero_lem_168.1 ω n fun h_mem_hyp_1250 => hn (Finset.mem_sdiff.2 ⟨h_mem_hyp_1250, hnI⟩)]
    obtain ⟨h_mem_hyp_1250, hnI⟩ := Finset.mem_sdiff.1 hn
    let ν : towerBound := fun m => if m ∈ I then ω m else ω' m
    rw [← matrix_eq_zero_lem_168.2 ν ω (fun m hm => ?_) n h_mem_hyp_1250]
    · exact hoff ν ω' (fun m hm => by simp [ν, hm]) n hnI
    simp only [ν]; split_ifs with h_ne_zero_hyp_884
    exacts [rfl, (h m (Finset.mem_sdiff.2 ⟨hm, h_ne_zero_hyp_884⟩)).symm]
  rw [combinatorics_graph_iff_lem_340] at hg
  refine ⟨fun ω n hn => hg.1 ω n (Finset.disjoint_left.1 hI hn), fun ω ω' h n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact hg.2 ω ω' (fun m hm => h m (Finset.disjoint_right.1 hI hm)) n hn'
  simpa [hg.1 ω n hn', hg.1 ω' n hn'] using h n hn
private theorem combinatorics_graph_iff_lem_26 {Y : ConvexMeasureNs106 CombinatoricsGraphNs16} {k : Equiv.Perm towerBound} {a b : towerBound} :
    Y.move k a b ↔ Y (k.symm a) (k.symm b) := Iff.rfl
theorem combinatorics_graph_iff_lem_306 {Y Y' : ConvexMeasureNs106 CombinatoricsGraphNs16} (k g : convexMeasureDef_312) :
    IsDisjointIffPred (Y.move k.1) (Y'.move k.1) g ↔ IsDisjointIffPred Y Y' (k⁻¹ * g * k) := by
  simp only [IsDisjointIffPred, combinatorics_graph_iff_lem_26, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1 ω), fun ω ω' h => by
      simpa using h2 (k.1 ω) (k.1 ω') (by simpa using h)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1⁻¹ ω), fun ω ω' h => by simpa using h2 _ _ h⟩⟩
theorem combinatorics_graph_prop_lem_1588 {σ g : convexMeasureDef_312} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = convexMeasureDef_264 τ) {I' I'' : Finset CombinatoricsGraphNs16}
    (hI : ∀ n, n ∈ I'' ↔ convexMeasureDef_94 τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [combinatorics_graph_iff_lem_340] at hg ⊢
  have hc : ∀ (ω : towerBound) n, (σ⁻¹ * g * σ).1 ω n = g.1 (convexMeasureDef_264 τ ω) (convexMeasureDef_94 τ n) := fun ω n => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : towerBound) n, convexMeasureDef_264 τ ω (convexMeasureDef_94 τ n) = ω n := fun ω n =>
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun ω n hn => by rw [hc, hg.1 _ _ fun h' => hn ((hI n).2 h'), hb], fun ω ω' h n hn => ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm => ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, convexMeasureDef_94 τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
theorem disjoint_exists_lem_34 {σ g : convexMeasureDef_312} {J J' : Finset CombinatoricsGraphNs16} (hσ : CombinatoricsGraphNs702 σ J J') {I' : Finset CombinatoricsGraphNs16}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, matrix_eq_zero_lem_168, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (convexMeasureDef_94 τ) ↔ convexMeasureDef_94 τ n ∈ I' := fun n =>
    ⟨fun hn => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn; rwa [hinv],
      fun hn => Finset.mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, combinatorics_graph_prop_lem_1588 hστ hI hg, fun hd => Finset.disjoint_left.2 fun n hn h_mem_hyp_1250 =>
      Finset.disjoint_left.1 hd ((hI n).1 hn) (matrix_eq_zero_lem_168 ▸ Finset.mem_image_of_mem _ h_mem_hyp_1250),
    fun A hA hAI => Finset.disjoint_left.2 fun n hnA hn => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hnA)
  exact Finset.disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs182
