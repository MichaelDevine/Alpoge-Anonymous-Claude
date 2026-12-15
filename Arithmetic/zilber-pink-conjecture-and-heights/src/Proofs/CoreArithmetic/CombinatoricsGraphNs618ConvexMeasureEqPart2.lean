module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProdPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem convex_measure_eq_lem_1394 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, CoreArithmeticNs118 (f α)) :
    CoreArithmeticNs118 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {a : ∀ α, Γ α // (fun α => f α (a α)) = c} ≃ ∀ α, {b : Γ α // f α b = c α} :=
    (Equiv.subtypeEquivRight fun a => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun α b => f α b = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

theorem zmod_eq_lem_70 {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) :
    CoreArithmeticNs118 (fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) := by
  intro c
  have h_step_hyp_61992 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · exact absurd (by rw [hq, h, zero_mul]) (NeZero.ne q)
    · exact h
  have h_exp_le_hyp_16 : c.val < v := ZMod.val_lt c
  have hlt : ∀ k < Ω, c.val * Ω + k < q := fun k hk => by
    rw [hq]; nlinarith
  have e : {a : ZMod q // (((a.val / Ω : ℕ)) : ZMod v) = c} ≃ Fin Ω :=
    { toFun := fun a => ⟨a.1.val % Ω, Nat.mod_lt _ h_step_hyp_61992⟩
      invFun := fun k => ⟨((c.val * Ω + k.val : ℕ) : ZMod q), by
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_div_right _ _ h_step_hyp_61992,
          Nat.div_eq_of_lt k.2, zero_add, ZMod.natCast_zmod_val]⟩
      left_inv := fun a => by
        obtain ⟨a, ha⟩ := a
        apply Subtype.ext
        have hav : a.val / Ω < v := by
          rw [Nat.div_lt_iff_lt_mul h_step_hyp_61992, mul_comm, ← hq]; exact ZMod.val_lt a
        have hc : c.val = a.val / Ω := by
          rw [← ha, ZMod.val_natCast_of_lt hav]
        show ((c.val * Ω + a.val % Ω : ℕ) : ZMod q) = a
        rw [hc, Nat.div_add_mod', ZMod.natCast_zmod_val]
      right_inv := fun k => by
        apply Fin.ext
        show (((c.val * Ω + k.val : ℕ) : ZMod q)).val % Ω = k.val
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt k.2] }
  rw [Nat.card_congr e, Nat.card_fin, ZMod.card, ZMod.card, hq]

theorem core_arithmetic_eq_lem_23552 {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, towerBound → Γ α} (h : CombinatoricsGraphNs454 Z)
    (f : ∀ α, Γ α → Δ α) : CombinatoricsGraphNs454 fun α => f α ∘ Z α := by
  obtain ⟨g, I, hd, hI⟩ := h.disjoint_exists_lem_48
  have hloc : ∀ α, Loc (f α ∘ Z α) := fun α => (h.1 α).comp (f α)
  have h1 : CombinatoricsGraphNs454 fun α => convex_measure_eq_lem_1760 g (f α ∘ Z α) := by
    refine convex_measure_prop_of_disjoint_lem_26 (I := I) (fun α => ?_) hd
    intro x y hxy
    exact congrArg (f α) (hI α hxy)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : Loc fun ω => ∀ α, (f α ∘ Z α) ω = c α :=
    (Loc.coreArithmeticDef_34 hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, convex_measure_eq_lem_1760 g (f α ∘ Z α) ω = c α) = convex_measure_eq_lem_1760 g (fun ω => ∀ α, (f α ∘ Z α) ω = c α) from rfl,
    convex_measure_eq_lem_3330 g matrix_linear_eq_of_mvpoly_poly_lem_12] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => convex_measure_eq_lem_1760 g (f α ∘ Z α) ω = c α) = convex_measure_eq_lem_1760 g (fun ω => (f α ∘ Z α) ω = c α) from rfl]
  exact convex_measure_eq_lem_3330 g (show Loc fun ω => (f α ∘ Z α) ω = c α from (hloc α).comp (fun y => y = c α))

end AnalyticZeroFree
