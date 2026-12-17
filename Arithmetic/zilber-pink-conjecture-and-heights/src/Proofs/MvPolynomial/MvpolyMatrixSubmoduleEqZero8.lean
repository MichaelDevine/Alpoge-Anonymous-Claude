import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolyMatrixFilter3

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace aux_sym_2832.aux_sym_9815
open aux_sym_9078 aux_sym_2832.C Filter Topology MvPolynomial Matrix
open aux_sym_9078.F (aux_sym_4243 aux_sym_138)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} (G : AuxStruct184) (l : aux_sym_3875) (f : aux_sym_10213) {𝒯 : Finset (Finset (aux_sym_6119 g M))} (b : DetComplexDerivStruct g r M 𝒯) {𝔩 : Lie (g + r)} {T : aux_sym_3628 (g + r)}
include l f in
theorem _root_.AuxNs5269.aux_sym_5928 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (g : ℕ) : AuxNs893.AuxNs873 aux_sym_6518 g fun M => ∀ r (𝔩 : Lie (g + r)) T, aux_sym_5787 𝔩 T → ∃ s, ∀ z ∈ aux_sym_10858 g r,
    (∀ f ∈ aux_sym_4243 (co M), (∀ y ∈ aux_sym_179 𝔩 T, f y = 0) → f z = 0) → ∃ δ : aux_sym_5458 (g + r), (aux_sym_5787 𝔩 (aux_sym_47 δ.1 s) ∧ aux_sym_5355 𝔩 (aux_sym_47 δ.1 s) = aux_sym_5355 𝔩 T) ∧
      ∃ γ ∈ aux_sym_5353 g r M, aux_sym_47 γ.1 z ∈ aux_sym_179 𝔩 (aux_sym_47 δ.1 s) := AuxNs893.AuxNs873.mono (lb.pair g) fun M _ pr r 𝔩 T n => by
  obtain ⟨𝔭, p, q⟩ := (l.fld_1691 g r).2.1
  have m := (q T n.1).1.aux_lem_23197 l n
  have le : 𝔩 ≤ 𝔭 ⊓ 𝔩.normalizer := le_inf (fun A u => (p A).2 (n.2.1 A u)) 𝔩.le_normalizer
  have ub : aux_decl_215 g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, u, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 u]
    simp)
  obtain ⟨𝔮, 𝔲, -, sl, -⟩ := l.aux_sym_9614 g r _ 𝔩 ⊥ T m le inf_le_right ub
  obtain ⟨s, s1, s2, -⟩ := sl.ex T m
  obtain ⟨𝒬, aux_sym_1323, aux_sym_1492⟩ := (pr r _ 𝔩 𝔮 𝔲 T s sl m s1 s2).2
  refine ⟨s, fun z hz h => ?_⟩
  obtain ⟨γ, u, δ, -, c1, c2, aux_sym_10146⟩ := (aux_sym_1492 z hz s s2.1).1 fun P hP => (aux_sym_1323 P hP).2.elim fun k hk =>
    h _ (aux_sym_347 (co M) (co M s) hk) fun y hy => (aux_sym_1492 y hy.1 s s2.1).2 ⟨1, one_mem _, 1, one_mem _, by
      rw [aux_sym_324, aux_sym_324]
      exact ⟨m.aux_lem_26489.1 (aux_subset_lem_45 le T hy), s2, ((l.fld_256 g r 𝔩 T n).2.1 y hy).2.1.ge s1⟩⟩ P hP
  have t := (l.fld_256 g r 𝔩 _ ((((l.fld_1691 g r).2.2 _ c1.1).2.2.2.1 𝔩 n.2.1).2 ((c1.aux_le_lem_7911 l).trans inf_le_right))).2.1 _ aux_sym_10146
  have e := (l.fld_1646 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub c1 aux_sym_10146 c2).2.1
  rw [s2.aux_eq_lem_13396 l c2, m.aux_eq_lem_13396 l c1, ← (l.fld_1646 g r _ 𝔩 𝔮 ⊥ 𝔲 _ _ sl ub m s1 s2).2.1] at e
  exact ⟨δ, ⟨t.1, t.2.2.trans (add_left_cancel e)⟩, γ, u, t.2.1.ge (aux_mem_lem_1481 𝔩 c1.1)⟩
end aux_sym_2832.aux_sym_9815
end
noncomputable section
namespace aux_sym_2832.aux_sym_9815
open aux_sym_9078 aux_sym_2832.C Filter Topology MvPolynomial Matrix
open aux_sym_9078.F (aux_sym_4243 aux_sym_138)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open AuxNs1671.AuxNs2628 (aux_sym_8621 aux_sym_84 aux_sym_205 aux_sym_364 aux_mem_lem_138)
theorem _root_.AuxNs5269.aux_lem_5752 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxNs1671.AuxStruct182) : AuxNs5269.auxDef_9456 aux_sym_6518 := fun g => AuxNs893.AuxNs873.mono (AuxNs893.AuxNs873.aux_decl_400 (lb.good g) (AuxNs5269.aux_sym_5928 a.l a.b lb g)) fun M _ ⟨⟨c, 𝒯, hg⟩, aux_sym_3836⟩ r 𝔩 T n => by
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
end
