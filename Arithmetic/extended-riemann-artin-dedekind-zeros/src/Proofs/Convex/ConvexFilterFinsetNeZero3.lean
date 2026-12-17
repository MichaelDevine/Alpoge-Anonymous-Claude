module

public import Proofs.Convex.ConvexEventuallyFilter4
public import Proofs.Topology.FilterLogFinsetLe5
import Proofs.Convex.ConvexEventuallyFilter3
import Proofs.Topology.FilterLogFinsetNeZero4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem sum_ne_zero_of_convex_lem_2 (F : Flat) {T : AuxStruct302 B Z W V X} {y : V → AuxNs119} (h0 : T ≠ 0)
    (hy : 0 < Flat.aux_sym_9435 y) {D : AuxNs6751 B} {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀) (hγ : 0 < γ₀)
    (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤
        AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_3301 t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : AuxNs5457 D (Fin N → Z) (Fin N → W), t.aux_sym_1333 (T.aux_sym_9569 N) ≠ 0 ∧
      (∀ i, κ * N * D.sumDef_127 i ≤ t.aux_decl_754 i) ∧
      ∑ b, t.aux_decl_60 b + N * (e₀ - ε') ≤
        F.val (aux_sym_2072 (t.aux_sym_1333 (T.aux_sym_9569 N)) (D.auxDef_5393 y)) := by
  obtain ⟨n, hn, t, hact, aux_sym_8119, aux_sym_1515⟩ := AuxNs2354.sum_ne_zero_of_convex_lem F (T := T.aux_sym_9569 q)
    (AuxNs1410.aux_sym_9249 h0 q) hy hD hγ hR (κ := q * κ) (e₀ := q * e₀)
    (mul_nonneg q.cast_nonneg hκ) (fun t ψ hA => by
      rw [ψ.pow]
      simp only [AuxNs2354.auxDef_8751]
      linarith [mul_le_mul_of_nonneg_left
        ((h (fun j => t j) fun j => (t j).2).trans (aux_le_lem_9703 F hA)) q.cast_nonneg])
    (mul_pos (Nat.cast_pos.2 hq) hε')
  obtain ⟨t', h_step_47806, h_step_36525, hres⟩ := AuxNs2354.aux_eq_lem_8561 t
    ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z)))
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    fun z w x => AuxNs2354.aux_eq_lem_2992 T n q z w x
  refine ⟨n * q, Nat.mul_pos hn hq, dvd_mul_left q n, t', AuxNs451.aux_sym_356 hres hact,
    fun i => by rw [h_step_36525]; push_cast; linarith [aux_sym_8119 i], ?_⟩
  simp only [h_step_47806]
  push_cast
  linarith [F.toAuxStruct18.aux_sym_81 hres (D.auxDef_5393 y)]

end aux_sym_4249.AuxNs65
