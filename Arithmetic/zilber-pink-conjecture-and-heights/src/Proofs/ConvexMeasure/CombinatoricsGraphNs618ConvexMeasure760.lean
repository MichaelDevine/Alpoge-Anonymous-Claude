module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs1738
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

theorem convex_measure_prop_lem_760 {ν : Type} {G : ν → Type} {X : ∀ γ, towerBound → G γ} (hX : Loc fun o γ => X γ o)
    {Γ : Type} {Z : towerBound → Γ} (S : Finset ν) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z (fun o (γ : S) => X γ o)) : Loc Z := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hX
  exact ⟨J, fun ω ω' h => IsConvexMeasureExistsPred82 ω ω' (funext fun γ => congrFun (matrix_eq_zero_lem_168 h) γ.1)⟩

theorem convex_measure_prop_lem_630 [DecidableEq CombinatoricsGraphNs16] {ν : Type} {G : ν → Type} {X : ∀ γ, towerBound → G γ} (g : convexMeasureDef_312)
    (I : ν → Finset CombinatoricsGraphNs16) (hI : ∀ γ, DependsOn (convex_measure_eq_lem_1760 g (X γ)) (I γ : Set CombinatoricsGraphNs16)) {Γ : Type} {Z : towerBound → Γ}
    (S : Finset ν) (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z (fun o (γ : S) => X γ o)) :
    DependsOn (convex_measure_eq_lem_1760 g Z) ((S.biUnion I : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  intro ω ω' h
  apply IsConvexMeasureExistsPred82
  funext γ
  apply hI γ.1
  intro n hn
  exact h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem disjoint_prop_lem [DecidableEq CombinatoricsGraphNs16] {ν : Type} {I : ν → Finset CombinatoricsGraphNs16}
    (hIp : Pairwise fun a b => Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]
  intro γ hγ
  rw [Finset.disjoint_biUnion_right]
  intro δ hδ
  exact hIp fun e => Finset.disjoint_left.mp hS hγ (e ▸ hδ)

theorem convex_measure_prop_of_disjoint_lem_20 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, towerBound → G γ} (hX : MatrixLinearNs1134 fun o γ => X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, towerBound → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β => Disjoint (S α) (S β))
    (IsConvexMeasureExistsPred82 : ∀ α, IsConvexMeasureEqPred184 (Z α) (fun o (γ : S α) => X γ o)) : CombinatoricsGraphNs454 Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (convex_measure_iff_lem_316.mp hX).2.disjoint_exists_lem_48
  have hloc : ∀ α, Loc (Z α) := fun α => convex_measure_prop_lem_760 hX.1 (S α) (IsConvexMeasureExistsPred82 α)
  have hg : CombinatoricsGraphNs454 fun α => convex_measure_eq_lem_1760 g (Z α) :=
    CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_26 (I := fun α => (S α).biUnion I)
      (fun α => convex_measure_prop_lem_630 g I hI (S α) (IsConvexMeasureExistsPred82 α))
      (fun a b hab => disjoint_prop_lem hIp (hS hab))
  have ht : Loc (fun o α => Z α o) := by
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := hX.1
    exact ⟨J, fun ω ω' h => funext fun α => IsConvexMeasureExistsPred82 α _ _ (funext fun γ => congrFun (matrix_eq_zero_lem_168 h) γ.1)⟩
  refine ⟨hloc, fun c => ?_⟩
  have e1 := CombinatoricsGraphNs104.convex_measure_eq_lem_6550 ht g c
  have h1 : (fun ω => ∀ α, Z α ω = c α) = fun ω => (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  have h2 : (fun ω => ∀ α, convex_measure_eq_lem_1760 g (Z α) ω = c α) = fun ω => convex_measure_eq_lem_1760 g (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  rw [h1, ← e1, ← h2, hg.2 c]
  exact Finset.prod_congr rfl fun α _ => CombinatoricsGraphNs104.convex_measure_eq_lem_6550 (hloc α) g (c α)

theorem convex_measure_prop_of_disjoint_lem_16 {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, towerBound → G γ} (hX : MatrixLinearNs1134 fun o γ => X γ o) {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (IsConvexMeasureExistsPred82 : IsConvexMeasureEqPred184 Z (fun o (γ : S) => X γ o))
    (hZ' : IsConvexMeasureEqPred184 Z' (fun o (γ : S') => X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (convex_measure_iff_lem_316.mp hX).2.disjoint_exists_lem_48
  have h := (convex_measure_prop_of_disjoint_lem_2 (convex_measure_prop_lem_630 g I hI S IsConvexMeasureExistsPred82) (convex_measure_prop_lem_630 g I hI S' hZ')
    (disjoint_prop_lem hIp hS)).convex_measure_eq_lem_1760 g⁻¹
  have hinv : ∀ {T : Type} (Y : towerBound → T), convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g Y) = Y := fun Y => by
    funext ω
    show Y (g.1.symm ((g⁻¹).1.symm ω)) = Y ω
    congr 1
    simp [Equiv.Perm.inv_def]
  rwa [hinv, hinv] at h

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ConvexMeasureNs1738
