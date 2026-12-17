import Proofs.Polynomial.PolyMatrixSubmodule6
import Proofs.Calculus.ComplexDerivEventuallyLt
set_option autoImplicit false
namespace aux_sym_7646.aux_sym_8701
open Filter Topology
theorem aux_lem_24595 : complexDerivNormDef_5 → algHomComplexListDef → linearMapComplexDef_35 → linearMapComplexDerivDef → linearMapComplexDef_4 := by
  intro aux_sym_1335 aux_sym_2780 fd aux_sym_6347 B _ _ _ A _ _ _ n O N θ θ' m s hs v w
  have L := fun t (ht : t ∈ O) => (aux_sym_2780 A n (N t)).2.2.1 (m.aux_sym_8744 t ht)
  have W := fun t (ht : t ∈ O) u => (L t ht).2.2.2.2.2.2.1 _ (m.wt t ht u).1
  choose G _ g1 g2 using fun k => aux_sym_6347 B A O (fun t => aux_sym_4638 n k (N t)) θ θ' m.isOpen (fun t ht => aux_sym_5345.aux_sym_5926 (L t ht).1 le_rfl) (fd B A n O N θ θ' m k) s hs
  have d : ∀ k u, fderiv ℂ (G (k + 1)) s u = θ s u * aux_sym_297 n k (N s) := fun k u => (g1 (k + 1) u).trans (aux_sym_5345.aux_sym_7739 (L s hs).1 (W s hs u).1 (W s hs u).2.1 k)
  have c : ∀ k, ContDiffAt ℂ 2 (G k) s := fun k => by
    obtain ⟨U, h, o, b⟩ := eventually_nhds_iff.1 (g2 k)
    exact ((aux_sym_1335 B A (G k) U o fun t ht => (h t ht).1.differentiableWithinAt).contDiffAt (o.mem_nhds b)).of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
  have q : ∀ k u u', θ s u * aux_sym_297 n (k + 1) (N s) * (θ s u' * aux_sym_297 n k (N s)) = θ s u * θ s u' * aux_sym_297 n k (N s) := fun k u u' => by
    rw [mul_assoc, ← mul_assoc (aux_sym_297 n (k + 1) (N s)), (W s hs u').2.1 k, mul_assoc, (L s hs).1, if_pos rfl, mul_assoc]
  have e : ∀ k, θ s v * θ s w * aux_sym_297 n k (N s) = θ s w * θ s v * aux_sym_297 n k (N s) := fun k => by
    rw [← q, ← q, ← d, ← d, ← d, ← d]
    refine aux_sym_5345.sym (c _) (g2 _).self_of_nhds.1 ?_ v w
    filter_upwards [m.isOpen.mem_nhds hs, g2 (k + 1), g2 (k + 1 + 1)] with t ht a b u
    have x : aux_sym_4638 n (k + 1 + 1) (N t) * fderiv ℂ (G (k + 1)) t u = fderiv ℂ (G (k + 1)) t u :=
      aux_sym_5345.aux_sym_3818 (L t ht).1 (W t ht u).1 (W t ht u).2.1 (k + 1) a.2.2.1 (a.2.2.2.2.2 u)
    exact (congrArg (G (k + 1 + 1) t * ·) x).symm.trans (((mul_assoc _ _ _).symm.trans (congrArg (· * _) b.2.1)).trans x)
  have o : ∑ j ∈ Finset.range (n + 1), aux_sym_297 n j (N s) = 1 := (L s hs).2.2.1
  show θ s v * θ s w = θ s w * θ s v
  rw [← mul_one (θ s v * θ s w), ← mul_one (θ s w * θ s v), ← o, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => e k
end aux_sym_7646.aux_sym_8701
