import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom25
import Proofs.Finset.SubgroupFinsetCard2
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq19

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148.AuxNs2388
open aux_sym_6671 U.AuxStruct4 B.aux_sym_6119 Pointwise

theorem aux_sym_8472 : auxDef_5913 := fun n L J _ J' m M R r θ ζ a => by
  have h := aux_eq_lem_2490 L m
  have h2 := aux_eq_lem_1704 L m
  obtain ⟨θ', p, q⟩ : ∃ θ', mvpolySubgroupComplexDef_9 L (aux_sym_94 L J') (aux_sym_3558 L J') (aux_sym_5807 L J') θ' M R ζ ∧
      complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') θ' = complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) θ := by
    rw [h, h2, aux_eq_lem_1778 h]
    exact ⟨θ, (iff_of_complex_lem_59 L).1 a, rfl⟩
  replace q : aux_decl_194 L J' θ' = aux_decl_194 L J θ := q
  refine ⟨θ', (iff_of_complex_lem_59 L).2 p, fun C k c ⟨b, e⟩ => ⟨fun Γ i V v r' Θ δ D e K e0 f z ⟨⟨w, l, o⟩, s, t⟩ u => ?_, ?_⟩⟩
  · obtain ⟨aux_sym_2771, p', q'⟩ : ∃ aux_sym_2771 : Fin r' → (Fin n → Fin (aux_sym_3558 L J') → ℂ) → ℂ,
        (∀ i, matrixDetSubgroupDef_2 L (aux_sym_94 L J') (aux_sym_3558 L J') (Γ ⊓ aux_sym_5807 L J' M) w (aux_sym_2771 i)) ∧
          complexDef_326 L (aux_sym_94 L J') (aux_sym_3558 L J') aux_sym_2771 = complexDef_326 L (aux_sym_94 L J) (aux_sym_3558 L J) Θ := by
      rw [h, h2, aux_eq_lem_1778 h]
      exact ⟨Θ, fun i => (iff_of_subgroup_complex_lem_3 L).1 (o i), rfl⟩
    replace q' : aux_decl_194 L J' aux_sym_2771 = aux_decl_194 L J Θ := q'
    have := b Γ (by unfold AuxNs73; rwa [aux_eq_lem_16285 h]) V (by rwa [aux_eq_lem_12987 h h2]) r' aux_sym_2771 δ D e K e0 f z
      ⟨⟨w, l, fun i => (iff_of_subgroup_complex_lem_3 L).2 (p' i)⟩, by rwa [q', h, aux_eq_lem_1778 h], by rwa [q, q', h]⟩ (by unfold mvpolyComplexCoeffDef_13; rwa [q', h])
    unfold AuxNs1384 mvpolyComplexCoeffDef_13 at this ⊢
    rwa [q, h, aux_eq_lem_7677 h h2, aux_eq_lem_8114 h h2, aux_eq_lem_11447 h, aux_eq_lem_14548 h] at this
  · unfold auxDef_1373 mvpolyComplexOptionDef_6 AuxNs326 at e ⊢
    rwa [q, h, aux_eq_lem_1778 h, aux_eq_lem_16285 h, aux_eq_lem_7677 h h2, aux_eq_lem_8114 h h2, aux_eq_lem_11447 h, aux_eq_lem_14548 h] at e

theorem shift {G A : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
    {K K' K'' : ℕ → Set A → Prop} (p : aux_sym_3604 Γ T j C C' S S' K K') (q : aux_sym_3604 Λ T' j' C C'' S S'' K K'') (l : Γ ≤ Λ) {Y Z : Set A}
    (y : B.aux_sym_6119.aux_sym_5898 C' Y) (z : S' Z) (h : Y ⊆ aux_sym_6407 Λ Z) : ∃ Z', S' Z' ∧ Y ⊆ Z' ∧ aux_sym_78 C' Z' = aux_sym_78 C' Z := by
  obtain ⟨Z, s, rfl⟩ := (p.sp _).1 z
  obtain ⟨Y, y', rfl⟩ := p.aux_sym_158 y
  obtain ⟨t, m, e⟩ := q.aux_sym_10991 y' (q.aux_sym_6198 s).1 ((aux_subset_lem_210.trans h).trans (by
    rintro _ ⟨μ, a, _, ⟨γ, b, x, c, rfl⟩, rfl⟩
    exact ⟨μ * γ, mul_mem a (l b), x, c, (mul_smul _ _ _).symm⟩))
  have s' := (q.aux_sym_6198 s).2 t (q.t t m)
  exact ⟨_, (p.sp _).2 ⟨_, s', rfl⟩, aux_subset_lem_170 e, by
    rw [p.aux_lem_19808 (q.aux_sym_6198 s').1, p.aux_lem_19808 (q.aux_sym_6198 s).1, ← q.aux_lem_19808 (q.aux_sym_6198 s').1, ← q.aux_lem_19808 (q.aux_sym_6198 s).1, aux_sym_2610 (q.t t m)]⟩

theorem aux_sym_158 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_4243 : AuxStruct23.auxDef_12162) (aux_sym_1793 : B.aux_sym_7322) (aux_sym_10648 : B.subgroupDef_37) (n1 : aux_sym_9078.F.aux_sym_10678) : auxDef_10406 := fun D M Γ _ ar S V W o l => by
  let := aux_sym_9440 D.n
  obtain ⟨n, -⟩ := aux_sym_1793 D Γ ar
  obtain ⟨-, -, -, aux_sym_6544, aux_sym_1186⟩ := n1 _ _ _ n
  obtain ⟨T, t1, t2⟩ := ar.2
  have v : Γ ≤ D.aux_sym_5807 1 := fun γ g => AuxStruct23.aux_mem_lem_1826 lv (ar.1 γ g)
  have aux_sym_9222 : ∀ γ, auxDef_4889 D.L D.y₀ γ → ∃ t ∈ t1.toFinset, t⁻¹ * γ ∈ Γ := fun γ g => (t2 γ g).imp fun _ k => ⟨t1.mem_toFinset.2 k.1, k.2⟩
  obtain ⟨N, U, m1, -, aux_sym_9946, -, aux_sym_8362⟩ := aux_sym_216 (H := D.aux_sym_5807 1) (fun γ g => aux_sym_9222 γ (AuxStruct23.aux_decl_416 lv g)) fun γ g => aux_sym_9222 γ (AuxStruct23.aux_decl_416 lv g)
  have i : AuxNs73 D.L D.y₀ N U.card := ⟨fun γ g => ar.1 γ (m1 g), U, le_rfl, fun γ g => aux_sym_8362 γ (AuxStruct23.aux_mem_lem_1826 lv g)⟩
  obtain ⟨P, -, p⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 aux_sym_10648 i ⟨ar.1, _, le_rfl, aux_sym_9222⟩ m1 aux_sym_9946
  obtain ⟨Q, -, q⟩ := aux_sym_626 lv aux_sym_4243 aux_sym_1793 aux_sym_10648 i (Γ := D.aux_sym_5807 1) ⟨fun γ g => AuxStruct23.aux_decl_416 lv g, U, le_rfl, fun γ g =>
    (aux_sym_8362 γ (AuxStruct23.aux_mem_lem_1826 lv g)).imp fun _ k => ⟨k.1, v (m1 k.2)⟩⟩ (m1.trans v) aux_sym_9946
  refine ⟨⟨o.1, Set.subset_inter o.2.1 (l.1.2.trans aux_subset_lem_210)⟩, fun Y ⟨a, b⟩ c => by_contra fun d => ?_⟩
  have := o.2.2 Y a ⟨c, d⟩ (b.trans Set.inter_subset_left)
  obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := shift p q v a l.1.1 ((b.trans Set.inter_subset_right).trans fun _ ⟨γ, g, k⟩ =>
    ⟨γ, AuxStruct23.aux_mem_lem_1826 lv (((lv D M).1 γ).1 g).1, k⟩)
  have e : auxDef_14139 D.L D.y₀ Γ = aux_sym_9078.F.auxDef_14139 D.X (AuxStruct23.aux_sym_3597 D Γ) := by
    unfold auxDef_14139; rw [show aux_sym_223 D.L D.y₀ Γ = _ from funext fun W => propext (aux_sym_4243 D Γ v W)]; rfl
  have e' : dim D.L D.y₀ Γ = aux_sym_9078.F.dim D.X (AuxStruct23.aux_sym_3597 D Γ) := by unfold dim aux_decl_20; rw [e]; rfl
  have p := (aux_sym_1186 W (e ▸ o.1)).2 Y (e ▸ a) ⟨c, d⟩
  have q := Nat.sInf_le (s := {m | ∃ S, AuxNs5216 D.L D.y₀ Γ S ∧ Y ⊆ S ∧ dim D.L D.y₀ Γ S = m}) (m := dim D.L D.y₀ Γ S)
    ⟨Z, aux_sym_7014, aux_sym_619, congrArg sSup aux_sym_2634⟩
  obtain ⟨S', r1, r2, r⟩ := Nat.sInf_mem (s := {m | ∃ S, AuxNs5216 D.L D.y₀ Γ S ∧ W ⊆ S ∧ dim D.L D.y₀ Γ S = m}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := aux_sym_6544 _ _ (l.2 ⟨r1, r2⟩)
  rw [← e'] at p this
  unfold aux_sym_3781 at *
  omega
end aux_sym_4729.AuxNs6148.AuxNs2388
