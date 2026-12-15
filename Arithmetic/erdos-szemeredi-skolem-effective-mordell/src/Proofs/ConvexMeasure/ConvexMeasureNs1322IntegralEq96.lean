module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticMem
public import Proofs.ConvexMeasure.ConvexMeasureNs1322ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1322ConvexMeasureNs12

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem integral_eq_lem_96 {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : FilteredRingGrading L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    integralDef_30 deg z = ∫ a, IsSumLePred38 (fun D => deg (F D)) f a := by
  have e : IsSumLePred38 (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [IsSumLePred38, step, top]
  have int := integrable_eq_lem_200 (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact integral_le_of_integrable_lem_8 int

section CoreArithmeticNs2422
variable {x y : FilteredRingGrading L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def card_le_lem_4 (x y : FilteredRingGrading L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem convex_measure_le_lem_544 {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ card_le_lem_4 x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem convex_measure_eq_lem_7432 (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    card_le_lem_4 x y β γ (D ∪ E) = card_le_lem_4 x y β γ D ⊔ card_le_lem_4 x y β γ E := Finset.sup_union

theorem convex_measure_eq_lem_956 (hx : WittSubspaceNs138 x β) (hy : WittSubspaceNs138 y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    card_le_lem_4 x y β γ (D ∩ E) = card_le_lem_4 x y β γ D ⊓ card_le_lem_4 x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((convex_measure_eq_lem_4058 (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => convex_measure_le_lem_544 (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem convex_measure_eq_lem_5678 (hx : WittSubspaceNs138 x β) (hy : WittSubspaceNs138 y γ) : card_le_lem_4 x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using convex_measure_le_lem_544 (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem convex_measure_le_lem_2160 (hx : WittSubspaceNs138 x β) (hy : WittSubspaceNs138 y γ) (a : ℝ) :
    x.step a = card_le_lem_4 x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (convex_measure_le_lem_544 (p := (i, 0)) (by simpa using hi))

theorem convex_measure_le_lem_1180 (hx : WittSubspaceNs138 x β) (hy : WittSubspaceNs138 y γ) (a : ℝ) :
    y.step a = card_le_lem_4 x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (convex_measure_le_lem_544 (p := (0, j)) (by simpa using hj))

theorem convex_measure_le_lem_1598 (fin : (range x.step).Finite) (hx : WittSubspaceNs138 x β) (hy : WittSubspaceNs138 y γ) (c : ℝ) :
    (core_arithmetic_prop_lem_8 x y).step c = card_le_lem_4 x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [convex_measure_eq_lem_4260 fin, hx.convex_measure_eq_lem_5872]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ convex_measure_le_lem_544 (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem convex_measure_mem_lem_314 {S : Sublattice L} (hx : WittSubspaceNs138 x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : card_le_lem_4 x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.IsWittSubspaceLePred2
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end CoreArithmeticNs2422

theorem convex_measure_le_lem_2508 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : FilteredRingGrading L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integralDef_30 deg x + integralDef_30 deg y ≤ integralDef_30 deg (core_arithmetic_prop_lem_8 x y) := by
  obtain ⟨n, β, hβ⟩ := tensor_liouville_exists_lem_56 hx
  obtain ⟨m, γ, hγ⟩ := tensor_liouville_exists_lem_56 hy
  have bot : deg (card_le_lem_4 x y β γ ∅) = 0 := h0
  rw [integral_eq_lem_96 bot (convex_measure_eq_lem_5678 hβ hγ) (convex_measure_le_lem_2160 hβ hγ), integral_eq_lem_96 bot (convex_measure_eq_lem_5678 hβ hγ) (convex_measure_le_lem_1180 hβ hγ),
    integral_eq_lem_96 bot (convex_measure_eq_lem_5678 hβ hγ) (convex_measure_le_lem_1598 hx hβ hγ)]
  refine integral_le_of_mono_lem bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [convex_measure_eq_lem_7432, convex_measure_eq_lem_956 hβ hγ hD hE]
    exact sup _ (convex_measure_mem_lem_314 hβ hxS hyS D) _ (convex_measure_mem_lem_314 hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
