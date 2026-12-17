import Proofs.MvPolynomial.MvpolyMatrixSubmoduleMem4
import Proofs.Matrix.MatrixLinearMapFilterMem
import Proofs.Convex.ConvexMvpolyIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_9815
open aux_sym_9078 aux_sym_2832.C Filter Topology MvPolynomial Matrix
open aux_sym_9078.F (aux_sym_4243 aux_sym_138)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs1671.AuxNs2628 (aux_sym_8621 aux_sym_84 aux_sym_205 aux_sym_364 aux_mem_lem_138)
theorem aux_lem_5752 (a : AuxNs1671.AuxStruct182) : AuxNs1671.auxDef_9456 := fun g => AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (a.b.fld_134 g) (aux_sym_5928 a.l a.b g)) fun M _ ⟨⟨c, 𝒯, hg⟩, aux_sym_3836⟩ r 𝔩 T n => by
  have b := a.b.aux_sym_9596 g r M c 𝒯 hg
  obtain ⟨⟨h_step_53088, aux_sym_1403⟩, -⟩ := a.b.aux_sym_4840 g r M c 𝒯 hg
  obtain ⟨s, aux_sym_3836⟩ := aux_sym_3836 r 𝔩 T n
  have hW : aux_sym_179 𝔩 T ⊆ aux_sym_10858 g r := fun _ h => h.1
  have : Countable (aux_sym_5458 (g + r)) := have : Countable (AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
  obtain ⟨K, aux_sym_1123, r1⟩ := aux_sym_8621 a.G a.k aux_sym_1403 hW (m := aux_sym_5355 𝔩 T) (fun δ : {δ : aux_sym_5458 (g + r) // aux_sym_5787 𝔩 (aux_sym_47 δ.1 s) ∧ aux_sym_5355 𝔩 (aux_sym_47 δ.1 s) = aux_sym_5355 𝔩 T} =>
    aux_sym_179 𝔩 (aux_sym_47 δ.1.1 s)) (fun δ => let ⟨D, Φ, _, h⟩ := a.l.fld_1393 g r 𝔩 _ δ.2.1; ⟨_, δ.2.2.le, D, Φ, h.op.2.2.2.2.ge, aux_sym_5950 a.b h⟩)
      fun z h => let ⟨δ, d, γ, u, e⟩ := aux_sym_3836 z h.1 h.2; ⟨⟨δ, d⟩, _, e, aux_lem_7253 (((b.mem γ).1 u).2 z h.1)⟩
  obtain ⟨D, Φ, _, h⟩ := a.l.fld_1393 g r 𝔩 T n
  obtain ⟨v, f, -⟩ := aux_sym_84 a.G a.k aux_sym_1403 hW h.op.1 h.op.2.1 h.op.2.2.1 h.op.2.2.2.2 (aux_sym_5950 a.b h) (aux_sym_8220 a.b b h) (fun x m c h0 cl => by
    obtain ⟨K, K1, K2, ev⟩ := aux_sym_1588 a.G a.l b n (fun s k => AuxNs1671.aux_sym_1764.aux_eq_lem_1194 a s k n) m h0
    obtain ⟨q, hq, q0, e⟩ := aux_sym_205 K2 (fun x u => aux_lem_29386 b (K1 u).1) (fun c => (continuous_lem_204 a.b.hB1 M c).mono fun x u => (K1 u).1) ev cl
    obtain ⟨γ, u, y, hy, rfl⟩ := (K1 hq).2
    have p := ((b.mem γ).1 u).2 y hy.1
    exact ⟨y, hy, AuxNs1671.AuxNs2628.aux_lem_28525 (AuxNs1671.AuxNs2628.aux_lem_28682 p q0) h0 ((funext fun i => (C.aux_lem_30461 p c i).symm).trans e)⟩) K aux_sym_1123 r1
  refine (congrArg (F.aux_sym_223 (aux_sym_10858 g r) (aux_sym_4243 (co M))) (Set.Subset.antisymm (fun x m => ?_) ?_)).mp v.1
  · obtain ⟨y, hy, p⟩ := f x m
    obtain ⟨γ, u, e⟩ := b.sep y hy.1 x m.1 p
    exact ⟨γ, u, y, hy, e⟩
  rintro _ ⟨γ, u, y, hy, rfl⟩
  exact aux_mem_lem_138 ⟨hy.1, fun _ _ e => e y hy⟩ (aux_sym_9938 a.G a.l (aux_sym_9218 a.l u) hy.1) (((b.mem γ).1 u).2 y hy.1)
end aux_sym_2832.aux_sym_9815
