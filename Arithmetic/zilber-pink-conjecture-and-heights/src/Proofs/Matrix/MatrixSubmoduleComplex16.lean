import Proofs.Matrix.MatrixSubgroupComplex9
import Proofs.MvPolynomial.MvpolyMatrixSubfield7
import Proofs.Matrix.MatrixSubgroupContinuousEq

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.aux_sym_7689
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218 AuxNs1671.AuxNs2628 Matrix
open aux_sym_9078.F (aux_sym_4243)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : AuxNs6218 g} {κ : Type} [Fintype κ] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ}

theorem aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 (⊥ : aux_sym_2832.Sub r) := fun S h => by rw [(Submodule.mem_bot ℚ).1 h]; exact isSymm_zero
variable (a : AuxStruct182) (y : AuxStruct44) (t : auxDef_6380) (l1 : finrankDef_40) (h : aux_sym_8736 B r M θ)
include a y t l1 h
theorem aux_lem_10918 : aux_sym_9078.F.auxDef_10868 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_10315 M ⊥) := by
  obtain ⟨𝒯, aux_sym_1403⟩ := h.mod
  have aux_sym_9946 := h.aux_sym_5807.2.1
  have aux_sym_8367 : ∀ S, aux_sym_10315 M ⊥ S → aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x n).1
  clear h
  refine ⟨aux_sym_8367, fun W w => ?_⟩
  have aux_sym_4220 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.fld_1691 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, aux_sym_8799⟩, aux_sym_3⟩ := (a.G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1.wf {S | aux_sym_10315 M ⊥ S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (aux_sym_4220 h₁).1).1.aux_sym_9307 a.l, AuxNs1671.L.aux_lem_4089 (aux_sym_4220 h₁), fun _ _ _ _ => trivial, fun _ _ => aux_sym_6671.L.aux_lem_29828⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 ⊥ aux_sym_4960 x₁ (aux_sym_4220 h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => aux_mem_lem_2483 ⟨(p2 _ (aux_sym_4220 h₁).1).2.1.ge (aux_sym_4220 h).1, AuxNs1671.L.aux_lem_4089 (aux_sym_4220 h), aux_sym_6671.L.aux_lem_29828⟩⟩ fun S h => (aux_sym_8367 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, aux_sym_8799⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_step_45506⟩
  have : Countable (aux_sym_5046 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (aux_sym_5527 B.D.n) := Units.val_injective.countable
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (aux_sym_9078.aux_sym_6975 (g + r) → aux_sym_9078.aux_sym_6975 (g + r) → ℤ))
  have : Countable (aux_sym_9078.aux_sym_5458 (g + r)) := Subtype.countable
  have aux_sym_8729 := (((l1 g r B).2 l x).2 n).2.1
  have aux_sym_5471 := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : aux_sym_2832.aux_sym_5353 g r M × B.D.aux_sym_5807 M, (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z).Nonempty →
      aux_sym_10315 M ⊥ (AuxNs6218.aux_sym_1032 M (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, aux_sym_10153⟩ := aux_le_lem_4742 a y t aux_sym_9946 p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := AuxNs1671.L.aux_sym_8084 a a1 aux_sym_8407
    exact ⟨_, v, c1, le_inf u (aux_sym_10153 _ u'), by rw [c2, a2, aux_sym_6691, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := aux_sym_6671.aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_1403 w ((Set.to_countable
    {p : aux_sym_2832.aux_sym_5353 g r M × B.D.aux_sym_5807 M | (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z).Nonempty}).image
      fun p => AuxNs6218.aux_sym_1032 M (aux_sym_179 l x ∩ aux_sym_192 p.1.1 p.2.1 '' aux_sym_179 k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (aux_sym_8367 _ (key p hp)).1) fun v aux_sym_6589 => by
    obtain ⟨p, hp, o, o'⟩ := aux_mem_lem_1600 a aux_sym_8729 (aux_sym_8799 aux_sym_6589)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := aux_lem_19605 a aux_sym_5471 (aux_subset_lem_64 (Set.singleton_subset_iff.2 (h_step_45506 aux_sym_6589)) o)
    have m : p ∈ aux_sym_179 l x ∩ aux_sym_192 γ δ '' aux_sym_179 k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, aux_subset_lem_64 (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (aux_sym_3 ⟨key p hp, c⟩ (aux_subset_lem_64 Set.inter_subset_left)) ((aux_subset_lem_64 ?_).trans (aux_lem_19605 a aux_sym_5471))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
omit y in
theorem top : aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (B.X r) := by
  obtain ⟨𝔭, -, q⟩ := (a.l.fld_1691 g r).2.1
  obtain ⟨τ, hτ⟩ := (a.G.f.fld_267 g).2.2.2
  have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.fld_558 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have A : ∀ p ∈ B.X r, aux_sym_7570 (𝔭, ⊤) p := fun p u => ⟨(q p.1 u.1).1, AuxNs1671.L.aux_lem_4089 u, fun _ _ _ _ => trivial, aux_sym_6671.L.aux_lem_29828⟩
  obtain ⟨n, e⟩ := ((l1 g r B).2 _ _).1 (A _ m)
  have s := (h.alg _ _ n).1
  obtain ⟨T, -, c⟩ := s.1
  rwa [Set.Subset.antisymm (fun _ u => (c.le u).1) fun p u => aux_mem_lem_2483 (M := M) ((e p).2 (A p u))] at s
omit y in
theorem aux_lem_4504 : aux_sym_9078.F.auxDef_10868 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1043 M ⊥) := by
  obtain ⟨𝒯, aux_sym_1403⟩ := h.mod
  obtain ⟨L1, L2⟩ := l1 g r B
  have aux_sym_8367 : ∀ S, aux_sym_1043 M ⊥ S → aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) S := by
    rintro _ ⟨l, x, n, -, rfl⟩
    exact (h.alg l x ((L2 _ _).1 n).1).1
  refine ⟨aux_sym_8367, fun W w => ?_⟩
  have aux_sym_4220 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  have h_step_34343 : ∀ p ∈ W, aux_sym_1043 M ⊥ (aux_sym_251 M ⊥ p) := fun p m => ⟨_, p, (L1 ⊥ aux_sym_4960 p (aux_sym_4220 m)).1, le_sup_right, rfl⟩
  have cs : ∀ (E : Type) [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E] [Countable E], Countable (Submodule ℚ E) := fun E _ _ _ _ =>
    Function.Surjective.countable (f := fun s : Finset E => Submodule.span ℚ (s : Set E)) IsNoetherian.noetherian
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℚ) := inferInstanceAs (Countable (aux_sym_9078.aux_sym_6975 (g + r) → aux_sym_9078.aux_sym_6975 (g + r) → ℚ))
  have := cs (aux_sym_9078.AuxNs196 (g + r) ℚ)
  have : Countable (aux_sym_9078.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := cs (aux_sym_3583 B.E.n ℚ)
  have : Countable (B.L r) := inferInstanceAs (Countable (aux_sym_9078.Lie (g + r) × Submodule ℚ (aux_sym_3583 B.E.n ℚ)))
  obtain ⟨_, ⟨p, m, rfl⟩, c⟩ := aux_sym_6671.aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_1403 w (𝒞 := aux_sym_251 M ⊥ '' W) ((Set.countable_range
    fun l : B.L r => AuxNs6218.aux_sym_1032 M {z | aux_sym_7570 l z}).mono (Set.forall_mem_image.2 fun p m =>
      Set.mem_range.2 ⟨aux_sym_2974 ⊥ p, congrArg (AuxNs6218.aux_sym_1032 M) (Set.ext ((L2 _ _).1 (L1 ⊥ aux_sym_4960 p (aux_sym_4220 m)).1).2).symm⟩)) (Set.forall_mem_image.2 fun p m => (aux_sym_8367 _ (h_step_34343 p m)).1)
    fun p m => ⟨_, ⟨p, m, rfl⟩, aux_mem_lem_2483 ((L2 _ _).2 ((L2 _ _).1 (L1 ⊥ aux_sym_4960 p (aux_sym_4220 m)).1).1).1⟩
  refine ⟨_, ⟨h_step_34343 p m, c⟩, ?_⟩
  rintro _ ⟨⟨l, q, k, u, rfl⟩, s⟩
  obtain ⟨l', i, j⟩ := AuxNs6376.aux_le_lem_7532 a t l1 h.aux_sym_5807.2.1 k (s m)
  exact AuxNs6376.aux_lem_19605 a ((L2 _ _).2 ((L2 _ _).1 k).1).2.1 ((AuxNs6376.aux_subset_lem_45 (aux_le_lem_6824 a i.1 (j ⊥ u)) p).trans i.2)
end AuxNs5875.aux_sym_7689
