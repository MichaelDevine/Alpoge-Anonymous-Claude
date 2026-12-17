import Proofs.MvPolynomial.MvpolyMatrixSubmodule58
import Proofs.General.AuxLemmas1452
import Proofs.MvPolynomial.MvpolyMatrixSubmodule55

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q.SubgroupFinsetNs
open Set Pointwise aux_sym_4729.B.aux_sym_6119
section
variable {G A : Type} [Group G] [MulAction G A] {Λ Γ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
  {K K' K'' : ℕ → Set A → Prop} {V W y : Set A}
theorem aux_iff_lem_1594 (q : aux_sym_3604 Λ T j C C' S S' K K') (v : C' V) (a : aux_sym_5898 C y) : AuxNs231 C' S' V (aux_sym_6407 Λ y) ↔ AuxNs231 C S V y :=
  ⟨fun o => ⟨a, aux_subset_lem_210.trans o.2.1, fun _ b c d => q.aux_lem_29336 a ▸ q.aux_lem_29336 b ▸ o.2.2 _ (q.sbo b) (q.aux_sym_117 b a.1 c) ((aux_subset_lem_170 d).trans (q.inv v))⟩,
    fun o => ⟨q.sbo a, (aux_subset_lem_170 o.2.1).trans (q.inv v), fun Y c d e => by
      obtain ⟨u, u1, rfl⟩ := q.aux_sym_158 c
      obtain ⟨t, m, l⟩ := q.aux_sym_10991 a u1.1 (aux_subset_lem_210.trans d.1)
      have s := q.aux_lem_3552 (q.t t m) u1
      rw [← aux_sym_2610 (W := u) (q.t t m)] at d e ⊢
      rw [q.aux_lem_29336 a, q.aux_lem_29336 s]
      exact o.2.2 _ s ⟨l, fun z => d.2 (aux_subset_lem_170 z)⟩ (aux_subset_lem_210.trans e)⟩⟩
theorem aux_sym_105 (q : aux_sym_3604 Γ T j C C' S S' K K') (q' : aux_sym_3604 Λ T' j' C C'' S S'' K K'') (l : Λ ≤ Γ) (v : C' V) :
    C'' V ∧ ∀ W, AuxNs231 C' S' V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, AuxNs231 C'' S'' V W₀) ∧ W = Set.sUnion 𝒲 := by
  have m : ∀ Y : Set A, aux_sym_6407 Λ Y ⊆ aux_sym_6407 Γ Y := fun _ _ ⟨γ, g, z⟩ => ⟨γ, l g, z⟩
  have v' : C'' V := ((m V).trans (q.inv v)).antisymm aux_subset_lem_210 ▸ q'.co (q.aux_sym_135 v)
  refine ⟨v', fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := q.aux_sym_158 o.1
  refine ⟨(fun γ => aux_sym_6407 Λ (γ • y)) '' (Γ : Set G), ?_, Subset.antisymm ?_ (sUnion_subset ?_)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (aux_iff_lem_1594 q' v' (q.aux_lem_3552 g a)).2 ((aux_iff_lem_1594 q v (q.aux_lem_3552 g a)).1 ((aux_sym_2610 (W := y) g).symm ▸ o))
  · rintro _ ⟨γ, g, x, b, rfl⟩
    exact ⟨_, ⟨γ, g, rfl⟩, aux_subset_lem_210 (smul_mem_smul_set b)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (m _).trans_eq (aux_sym_2610 g)
end
open aux_sym_6671 AuxNs1671 AuxNs1671.MvpolyMatrixNs15 AuxNs5875.aux_sym_305
open AuxNs383.aux_sym_5238 (aux_subset_lem_65 aux_eq_lem_2910 aux_eq_lem_3999 aux_subset_lem_38 aux_eq_lem_5853)

theorem aux_eq_lem_10628 (aut : AuxNs1671.auxDef_11238) (sp : auxDef_14252) (aux_sym_7769 : auxDef_14271) {n : ℕ} {D : aux_sym_2482 n} {μ₀} (p : μ₀ ∈ AuxNs1671.aux_sym_8060 D) {Λ Γ V} (l : Λ ≤ Γ)
    (a : AuxNs1671.AuxNs326 D μ₀ Λ) (b : AuxNs1671.AuxNs326 D μ₀ Γ) (v : aux_sym_2832.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Γ) V) :
    aux_sym_2832.aux_sym_223 (AuxNs1671.aux_sym_94 D μ₀) (AuxNs1671.aux_sym_4531 D μ₀ Λ) V ∧ ∀ W, aux_sym_4123 D μ₀ Γ V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, aux_sym_4123 D μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲 := by
  have c : AuxNs30.AuxStruct232 D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => AuxNs5249.aux_lem_5061 aut p, fun _ _ _ => AuxNs5249.det_complex_ne_zero_lem_3 aut p⟩
  have i : ∀ {Γ}, AuxNs1671.AuxNs326 D μ₀ Γ → ∃ i, AuxNs73 D μ₀ Γ i := fun ⟨x, T, f, t⟩ =>
    ⟨_, x, f.toFinset, le_rfl, fun γ g => (t γ g).imp fun _ z => ⟨f.mem_toFinset.2 z.1, z.2⟩⟩
  obtain ⟨N, n1, aux_sym_6544, aux_sym_1186⟩ := (aut _ D μ₀ p).2.2 Γ Λ b a
  obtain ⟨_, i0⟩ := i aux_sym_6544
  obtain ⟨_, aux_sym_7635⟩ := i b
  obtain ⟨_, aux_sym_4725⟩ := i a
  obtain ⟨P, -, u⟩ := aux_sym_626 c aux_sym_1186 aut sp aux_sym_7769 p i0 aux_sym_7635 (n1.trans inf_le_left)
  obtain ⟨Q, -, q⟩ := aux_sym_626 c aux_sym_1186 aut sp aux_sym_7769 p i0 aux_sym_4725 (n1.trans inf_le_right)
  let := aux_sym_9440 n
  exact aux_sym_105 u q l v

theorem opt (a : AuxStruct182) (aux_sym_3798 : auxDef_4049) (aux_sym_10261 : auxDef_369) (l1 : finrankDef_40) (emb : auxDef_6233) (h_step_21256 : AuxNs3028) (aux_sym_3015 : auxDef_6503) (aut : AuxNs1671.auxDef_11238) (aux_sym_6886 : auxDef_8653) (grp : auxDef_14198)
    (aux_sym_1796 : auxDef_8021) (aux_sym_1389 : auxDef_11117) (aux_sym_6591 : auxDef_14252) (mod : auxDef_4306) (alg : auxDef_11638) (aux_sym_10135 : finrankSubfieldComplexDef) : auxDef_11480 := fun n D μ₀ p Λ' Γ V le a'' a' v => by
  have c := AuxNs30.aux_sym_822 aux_sym_3015 aut p
  have n1 := a.G.f.fld_1254
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := aux_sym_3462 a aux_sym_3798 aux_sym_10261 l1 emb h_step_21256 aux_sym_6886 grp aux_sym_1796 aux_sym_1389 mod alg aux_sym_10135 p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := AuxStruct23.AuxNs334 aut aux_sym_6886 p a₀ b (l.trans inf_le_right) nm
  have c₁' := AuxStruct23.AuxNs334 aut aux_sym_6886 p a' b (l.trans inf_le_left) nm
  have c₀ := AuxStruct23.AuxNs334 (D := D.aux_decl_417) aut aux_sym_6886 p a₀ b (l.trans inf_le_right) nm
  have h_step_49064 := AuxStruct23.AuxNs334 (D := D.aux_decl_417) aut aux_sym_6886 p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.aux_sym_3806 n₁.wf n₁.bdd
  have h_step_41578 := c₀.aux_sym_3806 n₀.wf n₀.bdd
  have st := c.aux_lem_15976 a'
  have op : ∀ W, aux_sym_4123 D μ₀ Γ V W → aux_sym_4123 D.aux_decl_417 μ₀ Γ V W := fun W o => aux_lem_6894 (X := AuxNs1671.aux_sym_94 D μ₀) (𝓕 := AuxNs1671.aux_sym_4531 D.aux_decl_417 μ₀ Γ)
    (𝓖 := AuxNs1671.aux_sym_4531 D μ₀ Γ) (aux_sym_5458 := AuxNs1671.AuxNs5216 D.aux_decl_417 μ₀ Γ) (AuxNs4330 := AuxNs1671.AuxNs5216 D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => aux_decl_809 c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := aux_eq_lem_5853 c₁'.cl n1 o₁ c₁'.act c₁'.aux_sym_6762 w
      have aux_sym_3129 := aux_decl_809 c b y
      exact ⟨(aux_eq_lem_2910 h_step_49064.cl n1 h_step_41578 h_step_49064.act h_step_49064.aux_sym_6762 aux_sym_3129).trans ((aux_eq_lem_2910 c₀.cl n1 h_step_41578 c₀.act c₀.aux_sym_6762 aux_sym_3129).symm.trans
        ((du _ (c₁.aux_sym_60 y).1 (c₀.aux_sym_60 aux_sym_3129)).trans (congrArg (· + k) ((aux_eq_lem_2910 c₁.cl n1 o₁ c₁.act c₁.aux_sym_6762 y).trans
          (aux_eq_lem_2910 c₁'.cl n1 o₁ c₁'.act c₁'.aux_sym_6762 y).symm)))), h_step_41578.bdd.mono ((aux_eq_lem_3999 h_step_49064.cl n1 h_step_41578 h_step_49064.act h_step_49064.aux_sym_6762
            (AuxNs383.aux_sym_5238.aux_eq_lem_3367 h_step_49064.act (aux_subset_lem_65 y.1)).subset).subset.trans (aux_subset_lem_38 (aux_subset_lem_65 w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, aux_sym_5862.ge (mem_connectedComponentIn p)⟩, by
      rw [aux_sym_5862, ((st (AuxNs1671.aux_sym_94 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨aux_lem_26030 aut p s, aux_sym_6591 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => aux_lem_14341 aut p a' s (AuxStruct23.aux_lem_728 ((st W).1 w.1).2) m (aux_subset_lem_65 w.1 m) l) v o
  have h := aux_eq_lem_10628 aut aux_sym_6591 (aux_lem_28627 a.b.fld_2600 aux_sym_10261 emb grp aux_sym_1389 aut aux_sym_6886) (D := D.aux_decl_417) p le a'' a' ((st V).1 v).1
  exact ⟨h.1, fun W o => h.2 W (op W o)⟩

end AuxNs5875.Q.SubgroupFinsetNs
