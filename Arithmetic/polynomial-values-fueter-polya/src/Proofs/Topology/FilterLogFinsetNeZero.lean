module

public import Proofs.Convex.ConvexFilterFinsetNeZero2
import Proofs.Convex.ConvexFilterLog

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem aux_sym_229 (F : Flat) [Nonempty V] {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → AuxNs119) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → AuxNs119), Function.Surjective node →
      s + (∑ b, aux_sym_8658 (aux_sym_278 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (aux_sym_2072 (T.sumDef_5 node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.aux_sym_9569 ν).aux_decl_17 u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (aux_sym_2072 ((T.aux_sym_9569 ν).aux_decl_17 u θ) y) := by
  rcases (aux_sym_7701 y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, aux_sym_8036, aux_sym_1515⟩ := aux_ne_zero_lem_605 F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, aux_sym_8036, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) aux_sym_1515⟩
    linarith [AuxNs129.le_of_log_card_lem F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, aux_eq_lem_11216]
    exact dist_le_lem_373 (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have h_step_46102 : ∀ b : B, aux_sym_278 id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.aux_sym_10984 _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [h_step_46102, aux_eq_zero_lem_1794, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, aux_sym_8036⟩ := AuxNs129.aux_ne_zero_lem_258 (AuxNs129.aux_sym_9249 h0 1)
  exact ⟨1, one_pos, u, θ, hθ, aux_sym_8036, le_trans (by simp only [Nat.cast_one]; linarith) (F.aux_sym_189 _)⟩

end aux_sym_4249.AuxNs65
