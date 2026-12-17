module

public import Proofs.Convex.ConvexEventuallyFilter
public import Proofs.Topology.FilterLogFinsetLe2
import Proofs.Convex.ConvexFilterDist2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem sum_ne_zero_of_convex_lem_2 (F : Flat) {T : AuxStruct302 B Z W V X} {y : V → AuxNs119} (h0 : T ≠ 0) (hy : 0 < Flat.aux_sym_9435 y)
    {D : AuxNs6751 B} {ε γ₀ : ℝ} (hD : D.aux_sym_8606 ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.aux_sym_31 b ⊆ aux_decl_649 y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (aux_sym_8658 (D.aux_sym_31 b) - aux_sym_8658 (D.aux_sym_3301 t b)) ≤ AuxNs3026 F T y fun b => convexHull ℝ (D.aux_sym_3301 t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : AuxNs5457 D (Fin N → Z) (Fin N → W), t.aux_sym_1333 (T.aux_sym_9569 N) ≠ 0 ∧
      (∀ i, κ * N * D.sumDef_127 i ≤ t.aux_decl_754 i) ∧
      ∑ b, t.aux_decl_60 b + N * (e₀ - ε') ≤ F.val (aux_sym_2072 (t.aux_sym_1333 (T.aux_sym_9569 N)) (D.auxDef_5393 y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, aux_sym_8036, hs, aux_sym_6589⟩ := AuxNs2354.sum_ne_zero_of_convex_lem F (AuxNs2354.aux_ne_zero_lem_229 h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (aux_le_lem_9703 F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := AuxNs2354.aux_eq_lem_8561 t (S := (T.aux_sym_9569 q).aux_sym_9569 n) (T := T.aux_sym_9569 (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (AuxNs2354.aux_eq_lem_2992 T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.aux_sym_356 aux_sym_8036, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (aux_sym_6589.trans (F.toAuxStruct18.aux_sym_81 hres _))
    simp only [h1]
    push_cast
    ring

end aux_sym_4249.AuxNs65
