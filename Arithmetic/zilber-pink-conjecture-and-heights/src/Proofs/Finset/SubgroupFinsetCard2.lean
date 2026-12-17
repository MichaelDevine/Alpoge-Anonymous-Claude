import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Finset.SubgroupFinsetCard3
import Proofs.Matrix.MatrixSubmoduleSubgroupSubset
import Proofs.Finset.ExpFinsetCardEq2
set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.aux_sym_6119
open aux_sym_6671 Set aux_sym_3620

@[reducible] def aux_sym_9440 (n : ℕ) : MulAction (aux_sym_5527 n) (aux_sym_3583 n ℝ) where
  smul := aux_sym_47
  one_smul := AuxStruct23.aux_sym_324
  mul_smul := AuxStruct23.aux_sym_10662
attribute [local instance] aux_sym_9440
variable {D : AuxStruct54} {Γ N : Subgroup (aux_sym_5527 D.n)} {i R : ℕ}
theorem aux_sym_4329 (h : AuxNs73 D.L D.y₀ Γ i) : AuxNs326 D.L D.y₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (lv : F.aux_sym_3085) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : aux_sym_7322)
include lv aux_sym_4243
theorem aux_decl_224 (h : AuxNs73 D.L D.y₀ Γ i) : aux_sym_223 D.L D.y₀ Γ = aux_sym_9078.F.aux_sym_223 D.X (AuxStruct23.aux_sym_3597 D Γ) :=
  funext fun W => propext (aux_sym_4243 D Γ (fun γ g => AuxStruct23.aux_mem_lem_1826 lv (h.1 γ g)) W)
theorem aux_decl_130 (h : AuxNs73 D.L D.y₀ Γ i) {V} (c : aux_sym_223 D.L D.y₀ Γ V) : aux_sym_1032 Γ V ⊆ V := by
  rw [aux_decl_224 lv aux_sym_4243 h] at c
  obtain ⟨T, t, rfl⟩ := c
  rintro _ ⟨γ, g, y, ⟨a, b⟩, rfl⟩
  exact ⟨(h.1 γ g).2.subset ⟨y, a, rfl⟩, fun f m => (t m).elim fun k z => (z.2.1 γ g y a).trans (mul_eq_zero_of_right _ (b f m))⟩
include aux_sym_1793
theorem aux_sym_1771 (h : AuxNs73 D.L D.y₀ Γ i) : aux_sym_9729 (aux_sym_223 D.L D.y₀ Γ) (AuxNs200 D.L D.y₀ Γ) := by
  have aux_sym_5653 : ∀ {δ V}, AuxNs200 D.L D.y₀ Γ δ V → aux_sym_223 D.L D.y₀ Γ V := fun ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ => And.right, e⟩
  refine ⟨aux_sym_5653, ?_, fun l ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ z => ⟨z.1.trans l, z.2⟩, e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := (aux_sym_1793 D Γ (aux_sym_4329 h)).1.wf (range fun δ : ℕ => {J ∈ aux_sym_94 D.L D.y₀ | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, AuxNs2025 D.L D.y₀ Γ k f},
    ∀ B, AuxNs564 D.L D.y₀ J B → f B = 0}) (range_nonempty _) (by
      rintro _ ⟨δ, rfl⟩
      rw [← aux_decl_224 lv aux_sym_4243 h]
      exact aux_sym_5653 (δ := δ) ⟨_, fun _ => And.right, rfl⟩)
  refine ⟨δ, _, fun _ => And.right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := t f b
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, b.2.imp fun _ z => ⟨z.1.trans (le_max_left _ _), z.2⟩⟩⟩) a).2 f
    ⟨b, k, le_max_right _ _, z⟩
theorem aux_sym_626 (aux_sym_10648 : subgroupDef_37) (h : AuxNs73 D.L D.y₀ N i) (h' : AuxNs73 D.L D.y₀ Γ R) (l : N ≤ Γ) (n : ∀ γ ∈ D.aux_sym_5807 1, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) :
    ∃ T : Finset (aux_sym_5527 D.n), T.card ≤ i ∧ aux_sym_3604 Γ T (i ^ 2) (aux_sym_223 D.L D.y₀ N) (aux_sym_223 D.L D.y₀ Γ) (AuxNs5216 D.L D.y₀ N) (AuxNs5216 D.L D.y₀ Γ)
      (AuxNs200 D.L D.y₀ N) (AuxNs200 D.L D.y₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.aux_sym_5807 1 := fun γ g => AuxStruct23.aux_mem_lem_1826 lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := aux_sym_1793 D N (aux_sym_4329 h)
  rw [← aux_decl_224 lv aux_sym_4243 h] at a b c
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, aux_sym_1771 lv aux_sym_4243 aux_sym_1793 h, aux_sym_1771 lv aux_sym_4243 aux_sym_1793 h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => aux_sym_10648 D N Γ i _ _ h l le (fun γ g => n γ (le g)) k, aux_decl_130 lv aux_sym_4243 h', AuxStruct23.aux_lem_31090 l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => aux_eq_lem_17 (aux_decl_130 lv aux_sym_4243 h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, aux_sym_8753, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := AuxStruct23.aux_eq_lem_7843 lv (le g) u1
    exact ⟨U', v1, v2 ▸ aux_sym_8753.image _, (AuxStruct23.aux_eq_lem_16542 n (le g) _).trans (congrArg _ v2)⟩
end aux_sym_4729.B.aux_sym_6119
namespace aux_sym_4729.B
open aux_sym_6671 aux_sym_3620 aux_sym_6119

theorem aux_lem_1664 (lv : F.aux_sym_3085) (aux_sym_4243 : AuxStruct23.auxDef_12162) : auxDef_6569 := fun aux_sym_1793 aux_sym_10648 D Λ Γ R C aux_sym_7269 a b aux_sym_1403 h => by
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', h_step_20771, h_step_41731⟩ := a.2
  obtain ⟨N, U, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := aux_sym_216 (H := D.aux_sym_5807 1) (fun γ g => t2 γ (AuxStruct23.aux_decl_416 lv g)) fun γ g => h_step_41731 γ (AuxStruct23.aux_decl_416 lv g)
  have i : AuxNs73 D.L D.y₀ N (R * R).factorial :=
    ⟨fun γ g => b.1 γ (n1 g), U, aux_sym_9071.trans (Nat.factorial_le (Nat.mul_le_mul t1 h_step_20771)), fun γ g => aux_sym_9878 γ (AuxStruct23.aux_mem_lem_1826 lv g)⟩
  obtain ⟨P, -, p⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 aux_sym_10648 i b n1 aux_sym_1186
  obtain ⟨Q, aux_sym_1323, q⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 aux_sym_10648 i a aux_sym_6544 aux_sym_1186
  let := aux_sym_9440 D.n
  refine (p.up (pow_pos (Nat.factorial_pos _) 2) (q.aux_decl_44 h)).mono p.c' fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.aux_decl_256 (Nat.le_add_left _ _)).mul (Le.aux_decl_256 (Nat.le_add_left _ _))).aux_lem_357
  exact aux_sym_10407 (aux_sym_7269.mono (Nat.le_add_left _ _)) ((f.pow Le.aux_sym_373).mul ((Le.pow Le.aux_sym_373 (Le.aux_sym_224 aux_sym_1323 f)).mul ((Le.aux_sym_224 aux_sym_1323 f).mul (Le.aux_decl_256 ((aux_sym_1403
    (aux_sym_10407 (aux_sym_7269.mono (Nat.le_add_left _ _)) ((f.pow Le.aux_sym_373).mul (Le.aux_decl_256 (Nat.le_add_right _ _))))).trans (Nat.le_add_right _ _))))))
end aux_sym_4729.B
