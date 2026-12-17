import Proofs.Matrix.MatrixSubmoduleLinearMapEq59
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.MvPolynomial.MvpolyMatrixRingHomIff4

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.AuxStruct23
open Matrix aux_sym_6671 Set aux_sym_2832.aux_sym_220
open AuxNs6218 hiding up
open aux_sym_9078.F (aux_sym_4243)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_sym_5807 {P Q : ℕ → Prop} (h : aux_sym_9078.AuxNs1460 P) (k : aux_sym_9078.AuxNs1460 Q) : aux_sym_9078.AuxNs1460 fun M => P M ∧ Q M :=
  let ⟨a, a0, h⟩ := h; let ⟨b, aux_sym_3389, k⟩ := k
  ⟨a * b, mul_pos a0 aux_sym_3389, fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), k M m (dvd_of_mul_left_dvd d)⟩⟩
theorem aux_sym_212 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6544 : aux_sym_9078.F.AuxNs197) (aux_sym_7971 : aux_sym_9078.F.subgroupComplexDef_8) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (tr : aux_sym_2832.auxDef_13267) (mu : aux_sym_2832.auxDef_8166) : auxDef_537 := by
  rintro - - l1 aux_sym_6643 emb h_step_21256 aut aux_sym_6886 grp aux_sym_1796 aux_sym_1389 aux_sym_6591 aux_sym_660 mod alg ⟨S, zp⟩ n D μ₀ Γ p a
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := aux_sym_5807 (aux_sym_5807 (aux_sym_5807 (aux_sym_6643 g) (grp n D μ₀ p g r B 𝔲 e)) (aux_sym_5807 (aux_sym_1796 g) (aux_sym_1389 g)))
    (aux_sym_5807 (aux_sym_5807 (aux_sym_5807 (aux_sym_660 S g) (mod g)) (aux_sym_5807 (alg g) (zp g))) (mu g))
  have aux_sym_9946 := dvd_mul_right 3 M
  obtain ⟨⟨⟨aux_sym_6643, Γ₀, gp⟩, aux_sym_1796, aux_sym_1389⟩, ⟨⟨aux_sym_660, mod⟩, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.aux_sym_4960.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) aux_sym_9946).1
  have gen := (aux_sym_6643 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs).2
  replace aux_sym_1796 := aux_sym_1796 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace aux_sym_1389 := aux_sym_1389 r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨_, -, aux_sym_660⟩ := aux_sym_660 r 𝔲 𝒟 aux_sym_9946 B
  obtain ⟨⟨𝒯, aux_sym_5355⟩, par⟩ := mod r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 aux_sym_9946 B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 aux_sym_9946 B
  beta_reduce at aux_sym_1796 aux_sym_1389 alg zp
  generalize aux_sym_2838 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen aux_sym_1796 aux_sym_1389 aux_sym_660 aux_sym_5355 par alg zp
  clear aux_sym_6643 mod mu bs h
  obtain ⟨l1, aux_sym_1247⟩ := l1 g r B
  replace l1 := l1 𝔲 e.aux_sym_4960.1
  obtain ⟨d1, d2, d3, aux_sym_5663⟩ := h_step_21256 n D μ₀ p g r B 𝔲 e
  have no := (aux_sym_6806 _ _ _ _ _ aux_sym_5355).1
  have m : ∀ μ ∈ aux_sym_94 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have aux_sym_9551 : ∀ μ ∈ aux_sym_94 D μ₀, ∀ μ' ∈ aux_sym_94 D μ₀, aux_sym_9078.aux_sym_5591 (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have aux_sym_8599 : ∀ 𝓕, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) 𝓕 (aux_sym_94 D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((aux_sym_6886 _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4243 fun μ => θ (e.σ μ)) W → aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) W := fun W c =>
    ((aux_sym_6886 _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨aux_sym_1796 W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (aux_sym_8599 _)).le ⟨x, aux_sym_840 c u, q⟩
      (aux_lem_14402 c (aux_sym_840 c u) v ((aux_sym_9551 _ (aux_sym_840 c u) _ v).2 q)).2 u) fun x u => ⟨x, u, aux_sym_1001 x⟩⟩
  have ul : ∀ {W Z}, W ⊆ aux_sym_94 D μ₀ → aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (aux_lem_14402 c (m x (s u)) t q).2 (h x u)
  have aux_sym_2578 : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  have aux_sym_5034 : ∀ U, AuxNs2662 D U → ∀ μ ∈ aux_sym_108 D μ₀ U, up (B.X r) θ e.σ (aux_sym_108 D μ₀ U) = aux_sym_1032 (3 * M) (aux_sym_179 (e.aux_sym_6587 U) (e.σ μ)) := fun U u μ v => by
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := d3 U u.1 μ v
    have c := (aux_sym_660.sub _ ⟨_, _, aux_sym_5336, aux_sym_5555 u.2, rfl⟩).1.1
    refine Subset.antisymm (ul (fun _ x => x.1) c fun x t => aux_mem_lem_2483 (aux_sym_3657.ge ⟨x, t, rfl⟩)) fun T t => ?_
    obtain ⟨γ, b, δ, b', _, z, q⟩ := id t
    obtain ⟨x, y, rfl⟩ := aux_sym_3657.le z
    exact ⟨aux_sym_840 c t, x, y, (par _ (m x y.1) _ (aux_sym_840 c t)).2 ⟨γ, b, δ, b', _, ((aux_sym_1247 _ _).2 (l1 _ (m x y.1)).2.1).1, q⟩⟩
  have sU : ∀ U, AuxNs2662 D U → (aux_sym_108 D μ₀ U).Nonempty → aux_sym_1043 (3 * M) 𝔲 (up (B.X r) θ e.σ (aux_sym_108 D μ₀ U)) := fun U u ⟨μ, v⟩ =>
    ⟨_, _, (d3 U u.1 μ v).1, (d3 U u.1 μ v).2.1 u.2, aux_sym_5034 U u μ v⟩
  have aux_sym_5862 : aux_sym_108 D μ₀ ⊤ = aux_sym_94 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => aux_sym_6671.L.aux_sym_4674.2 fun _ => trivial
  have h_step_34083 : AuxNs2662 D ⊤ := ⟨fun _ _ _ _ => trivial, le_top⟩
  have m0 : μ₀ ∈ aux_sym_108 D μ₀ ⊤ := aux_sym_5862.ge (mem_connectedComponentIn p)
  have sY := aux_sym_5862 ▸ sU ⊤ h_step_34083 ⟨_, m0⟩
  have aux_sym_10152 := fun {W} c => aux_lem_20289 (aux_sym_660.sub _ sY).1.1 (aux_sym_1389 W c)
  have mu := fun {W} c {x} => aux_lem_25174 m (aux_sym_1389 W c) (p := x)
  have aux_sym_1904 : ∀ W, aux_sym_9078.F.aux_sym_223 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ₀) W → {x ∈ aux_sym_94 D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨aux_sym_840 c h, (mu c (aux_sym_840 c h)).2 h⟩⟩
  have := @aux_sym_4293
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (aux_sym_9078.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (aux_sym_9078.AuxNs196 (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (aux_sym_9078.AuxNs196 (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  obtain ⟨aux_sym_1323, -, aux_sym_4257, aux_sym_9620⟩ := tr _ _ _ (aux_sym_4531 D μ₀ Γ₀) (AuxNs5216 D μ₀ Γ₀) _ _ _ (up (B.X r) θ e.σ) no
    (AuxNs383.aux_sym_5238.aux_sym_218 (aux_sym_1043 := aux_sym_1043 (3 * M) 𝔲) (fun V v 𝒵 => gen V 𝒵 v) ((countable_range fun l : B.L r => aux_sym_1032 (3 * M) {z | aux_sym_7570 l z}).mono (by
      rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((aux_sym_1247 l x).1 h).2).symm⟩)) (fun S h => (aux_sym_660.sub S h).1) fun x u => ⟨_, aux_sym_660.least x u⟩)
    ⟨⊤, h_step_34083.1, le_top, ⟨_, m0⟩, by rw [aux_sym_5862, hl _ (aux_sym_8599 _)]⟩
    (fun W W₁ => by ext T; simp only [aux_sym_2832.aux_sym_220.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [aux_sym_2832.aux_sym_220.up]) ⟨fun W c => ⟨aux_sym_10152 c, aux_sym_2578 (aux_sym_840 c)⟩, fun W c W₁ c₁ e => by rw [← aux_sym_1904 W c, e, aux_sym_1904 W₁ c₁],
      fun W' c => ⟨_, cl _ (aux_decl_44 m c.1), aux_eq_lem_127 m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (aux_decl_44 m (no.union _ _ (aux_sym_10152 c) (aux_sym_10152 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [aux_sym_1904 W c, aux_sym_1904 W₁ c₁] at this)
    (by simpa using cl _ (aux_decl_44 m no.empty)) fun Z => ⟨fun h => ⟨(aux_sym_6591 _ D μ₀ p Γ₀ Z gp.1 h).1, by
      have c := aux_sym_840 (aux_sym_6591 _ D μ₀ p Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      have s := sU U ⟨u, u'⟩ t
      rwa [Subset.antisymm (ul c (aux_sym_660.sub _ s).1.1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (aux_sym_9551 _ q.1.1 _ (c v)).2 q.2⟩)
        (aux_sym_2578 fun x v => ⟨x, v, aux_sym_1001 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (aux_sym_108 D μ₀ U)) ''
        {U | AuxNs2662 D U ∧ (aux_sym_108 D μ₀ U).Nonempty ∧ aux_sym_108 D μ₀ U ⊆ Z}) (aux_sym_660.sub _ s).1 ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (aux_sym_660.sub _ (sU U u.1 u.2.1)).1.1) fun T ⟨t, x, v, q⟩ => by
          have w := l1 _ (m x (aux_sym_840 c v))
          obtain ⟨U, u, u', k⟩ := aux_sym_5663 _ x (aux_sym_840 c v) w.1 le_sup_right
          have i := k.ge ⟨aux_sym_840 c v, (((aux_sym_1247 _ _).1 w.1).2 _).2 w.1⟩
          exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, i⟩, fun y z => (mu c z.1).1 ((aux_sym_660.least _ (m x (aux_sym_840 c v))).2 ⟨s, (mu c (aux_sym_840 c v)).2 v⟩
            (aux_mem_lem_2483 (k.le z).2))⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t, Subset.antisymm (fun x v => (q ((mu c (aux_sym_840 c v)).2 v)).2.imp fun y z => ⟨z.1, (aux_sym_9551 _ z.1.1 _ (aux_sym_840 c v)).1 z.2⟩)
        fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine fin aut aux_sym_6886 p n1 aux_sym_6544 aux_sym_7971 aux_sym_6591 gp.1 a aux_sym_1323 (fun V v 𝒵 aux_sym_7014 aux_sym_619 u => ?_) (aux_sym_9620 fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨aux_sym_10152 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (aux_sym_840 v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (aux_decl_44 m y)) (cl _ (aux_decl_44 m y')) fun x t => (s ((mu v.1 (aux_sym_840 v.1 t)).2 t)).imp
        (And.intro (aux_sym_840 v.1 t)) (And.intro (aux_sym_840 v.1 t))).imp (fun h => ul (aux_sym_840 v.1) y fun x t => (h t).2)
        fun h => ul (aux_sym_840 v.1) y' fun x t => (h t).2⟩ (aux_sym_7014.image _) (forall_mem_image.2 fun Z z => aux_sym_10152 (aux_sym_619 Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (aux_sym_619 Z z) (aux_sym_840 v.1 t)).1 (q ((mu v.1 (aux_sym_840 v.1 t)).2 t))⟩
  · have := (alg _ _ ((aux_sym_1247 _ _).1 (d3 ⊤ h_step_34083.1 _ m0).1).1 ((d3 ⊤ h_step_34083.1 _ m0).2.1 le_top)).2
    rw [← aux_sym_5034 ⊤ h_step_34083 _ m0, aux_sym_5862, d1, d2] at this
    rw [aux_sym_4257, ← this, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ (aux_sym_660.sub _ sY).1).1
theorem aux_lem_22570 (a : AuxStruct182) : auxDef_537 := aux_sym_212 a.G.f.fld_1254 a.G.f.fld_476 a.G.f.fld_2446 a.G.f.fld_1818 a.k.fld_2122 a.b.fld_2600

end AuxNs1671.AuxStruct23
