module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogCardSum

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1740
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

def IsZmodZmodLtPred16 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) (X : towerBound → ZMod r) (F : towerBound → Γ) : towerBound → Γ :=
  fun ω => if (X ω).val < s * u then ψ ((X ω).val % s) else F ω

theorem convex_measure_eq_of_zmod_lem_516 {r : ℕ} {Γ : Type} {s u : ℕ} {ψ : ℕ → Γ} {X : towerBound → ZMod r} {F : towerBound → Γ} {ω : towerBound}
    (h : (X ω).val < s * u) : IsZmodZmodLtPred16 s u ψ X F ω = ψ ((X ω).val % s) := by
  simp [IsZmodZmodLtPred16, h]

theorem convex_measure_prop_of_zmod_lem_118 {r : ℕ} {Γ : Type} (s u : ℕ) (ψ : ℕ → Γ) {X : towerBound → ZMod r} {F : towerBound → Γ}
    {I J : Finset CombinatoricsGraphNs16} (hX : DependsOn X (I : Set CombinatoricsGraphNs16)) (hF : DependsOn F (J : Set CombinatoricsGraphNs16)) :
    DependsOn (IsZmodZmodLtPred16 s u ψ X F) ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
  intro x y h
  have hx : X x = X y := hX fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
  have hf : F x = F y := hF fun i hi => h i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
  simp only [IsZmodZmodLtPred16, hx, hf]

theorem convex_measure_prop_of_card_zmod_lem_50 {r s u : ℕ} [NeZero r] {Γ : Type} [Fintype Γ] (hs : Fintype.card Γ = s)
    (artin_galois_eq_lem_9628 : s * u ≤ r) {ψ : ℕ → Γ} (hψ : ∀ c, ∃ v, v < s ∧ ψ v = c ∧ ∀ v', v' < s → ψ v' = c → v' = v)
    {X : towerBound → ZMod r} {F : towerBound → Γ} (hX : MatrixLinearNs1134 X) (hF : MatrixLinearNs1134 F) (h_eq_hyp_9686 : Indep X F) :
    MatrixLinearNs1134 (IsZmodZmodLtPred16 s u ψ X F) := by
  have hloc : Loc (mvpoly_poly_eq_lem_28 X F) := hX.1.mvpoly_poly_eq_lem_28 hF.1
  have hs0 : 0 < s := by
    obtain ⟨v, core_arithmetic_eq_lem_15176, _⟩ := hψ (F (fun _ => 0))
    omega
  refine ⟨hloc.convex_measure_eq_lem_7476 fun ω ω' h => ?_, fun c => ?_⟩
  · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [IsZmodZmodLtPred16, h.1, h.2]
  obtain ⟨v₀, hv₀, h_step_hyp_59792, huniq⟩ := hψ c
  have hB : Loc fun ω => s * u ≤ (X ω).val ∧ F ω = c :=
    hloc.convex_measure_eq_lem_7476 fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; simp only [h.1, h.2]
  have hsplit : card_abs_prod_le_lem (fun ω => IsZmodZmodLtPred16 s u ψ X F ω = c) =
      card_abs_prod_le_lem (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) +
        card_abs_prod_le_lem (fun ω => s * u ≤ (X ω).val ∧ F ω = c) := by
    rw [← convex_measure_eq_lem_6558 hB fun ω h h' => by omega]
    apply convex_measure_eq_zero_lem_322
    intro ω
    simp only [IsZmodZmodLtPred16]
    split_ifs with h
    · constructor
      · intro e
        exact Or.inl ⟨h, huniq _ (Nat.mod_lt _ hs0) e⟩
      · rintro (⟨_, e⟩ | ⟨h', _⟩)
        · rw [e, h_step_hyp_59792]
        · omega
    · constructor
      · intro e
        exact Or.inr ⟨by omega, e⟩
      · rintro (⟨h', _⟩ | ⟨_, e⟩)
        · exact absurd h' h
        · exact e
  have h1 : card_abs_prod_le_lem (fun ω => (X ω).val < s * u ∧ (X ω).val % s = v₀) = u / r := by
    rw [core_arithmetic_mem_of_zmod_lem_6 hX (fun v => v < s * u ∧ v % s = v₀)]
    congr 2
    rw [show (Finset.range r).filter (fun v => v < s * u ∧ v % s = v₀) =
        (Finset.range (s * u)).filter (fun v => v % s = v₀) by ext v; simp; omega]
    exact card_eq_lem_650 hv₀
  have h2 : card_abs_prod_le_lem (fun ω => s * u ≤ (X ω).val ∧ F ω = c) = ((r - s * u : ℕ) : ℝ) / r * (1 / s) := by
    rw [convex_measure_eq_lem_6808 h_eq_hyp_9686 (fun x => s * u ≤ x.val) (· = c), convex_measure_le_of_zmod_lem_120 hX artin_galois_eq_lem_9628, hF.2 c, hs]
  rw [hsplit, h1, h2, hs, Nat.cast_sub artin_galois_eq_lem_9628]
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs0.ne'
  field_simp
  push_cast
  ring

end AnalyticZeroFree.ConvexMeasureNs1740
