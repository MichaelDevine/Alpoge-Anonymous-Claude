import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem7
import Proofs.General.Subgroup6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open Matrix Set aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279
open AuxNs383.aux_sym_5238 (aux_subset_lem_65)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} (v : aux_sym_6649) (ar : AuxNs326 D.L D.y₀ Γ)
include v ar

theorem aux_lem_5617 (aux_sym_10648 : AuxNs6120) (aux_sym_7769 : auxDef_4049) (ms : auxDef_2683) {S : aux_sym_10109} (aux_sym_822 : aux_sym_7375 S) : auxDef_6096 D.L D.y₀ Γ := fun c s d x i => by
  classical
  have a := aux_sym_5190 v ar
  obtain ⟨u, p, q⟩ := aux_sym_7086 v aux_sym_7769 a.g1 c
  obtain ⟨t, r⟩ := aux_exists_lem_106 v aux_sym_7769 a.g1 c i
  obtain ⟨E, e, h⟩ := aux_decl_266 D D
  obtain ⟨Δ, g, b⟩ := aux_exists_lem_158 h v ar ar
  obtain ⟨m, ga⟩ := aux_sym_7594 v aux_sym_10648 b (aux_lem_27109 v h g p) ms aux_sym_822 (s ∪ t)
  replace b := aux_sym_5190 v b
  have up : ∀ {s' : Finset ℂ} {d' y}, c.AuxNs6552 s' d' y → s' ⊆ s ∪ t → d' ≤ d + 1 → aux_sym_8668 (s ∪ t : Finset ℂ) (d + 1) (u y) := fun w l l' =>
    (aux_lem_8405 (p.ne _ w.1) ((q _ _ _).1 w).2).imp fun _ o => ⟨o.1.trans l', fun σ f => o.2 σ fun z k => f z (l k)⟩
  have cp := fun T (k : AuxNs5216 E.L E.y₀ Δ T) => (v.n1 _ _ _ a.n).2.1 _ (aux_lem_25102 h v g a b ((b.snd v).1 T k).1 i)
  refine ⟨_, ((((aux_lem_15576 E.n (((d + 1) * (d + 1) + 2) ^ m)).image fun U => aux_sym_1032 Δ (aux_sym_108 E.L E.y₀ U)).inter_of_left
    {T | AuxNs5216 E.L E.y₀ Δ T}).biUnion fun T k => (cp T k.2).1).image fun Y => Classical.epsilon (· ∈ Y), fun y j w => ?_⟩
  have z := (aux_iff_lem_1557 h x y).2 ⟨i, w.1⟩
  obtain ⟨γ, o, k⟩ := ga _ _ z ((funext (eq_of_complex_lem_867 u u)).symm ▸ aux_lem_9933 (up r Finset.subset_union_right le_add_self)
    (up w Finset.subset_union_left le_self_add))
  have z' := L.aux_lem_32166 (aux_sym_9938 v.lv (b.g1 o) z)
  have l := b.aux_sym_218 v z
  have l' := b.aux_sym_218 v z'.1
  have f := (l'.2 ⟨l.1.1, b.aux_decl_130 ((b.snd v).1 _ l.1.1).1 o l.1.2⟩).antisymm (l.2 ⟨l'.1.1,
    (congrArg (· ∈ _) (aux_sym_3653 γ _)).mp (b.aux_decl_130 ((b.snd v).1 _ l'.1.1).1 (inv_mem o) l'.1.2)⟩)
  obtain ⟨Y, aux_sym_2778, y2⟩ := (cp _ l.1.1).2.le l.1.2
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := aux_sym_110 h v g a b l.1.1 aux_sym_2778.1.1 aux_sym_2778.1.2 y2
  have aux_sym_5336 : E.sd (aux_sym_5035 e x y) = _ := (b.aux_sym_4565 _ _ (L.aux_lem_4423 (L.aux_lem_32166 z))).2.symm.trans
    ((congrArg _ g2).trans ((b.aux_sym_4565 _ _ (L.aux_lem_4423 g1)).2.trans (aux_eq_lem_15062 h g1)))
  have aux_sym_5555 := aux_le_lem_1606 h i w.1 j
  have aux_sym_3657 : D.sd x ≤ _ := aux_le_lem_9829 (aux_le_lem_7911 (aux_lem_18702 h g1))
  have aux_sym_9236 := (aux_lem_33095 v.n1 a.n aux_sym_8244).trans (a.aux_sym_4565 _ _ (aux_eq_lem_11792 h g1).1).2.le
  obtain ⟨β, aux_sym_8407, _, rfl, aux_sym_6691⟩ := (aux_sym_3261 v.n1 a.n (a.aux_sym_283 w.1).1 aux_sym_2778.1.1 (a.aux_subset_lem_149 aux_sym_2778.1.1.1 (singleton_subset_iff.2 y2))
    (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) aux_sym_2778.1.1.2.1)
  exact ⟨β, aux_sym_8407, Y, mem_biUnion ⟨⟨_, k, (congrArg (aux_sym_1032 Δ) (aux_lem_13982 z').2).trans f⟩, l.1.1⟩ aux_sym_2778, aux_sym_6691⟩
theorem aux_sym_9519 (h : auxDef_122 D.L D.y₀ Γ) : auxDef_3745 D.L D.y₀ Γ := fun δ => (h.2 δ).imp fun C c V u => by
  have a := aux_sym_5190 v ar
  replace c := (c V u).1
  unfold auxDef_1201 aux_sym_3781 at c
  unfold dim aux_decl_20 auxDef_14139 at c ⊢
  rw [a.e] at c ⊢
  change {W | aux_sym_9078.F.auxDef_1201 D.X (aux_sym_3597 D Γ) (AuxNs5216 D.L D.y₀ Γ) V W}.encard ≤ C at c
  refine ⟨c.trans' (encard_le_encard fun Q q => ⟨(a.snd v).1 Q q.1.1, q.1.2, fun W w l l' => ?_⟩), fun S w
    (d : aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) V = 1) s => ⟨_, (encard_image_le (fun Y => Classical.epsilon (· ∈ Y)) _).trans c,
      fun T t (l : aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) T + 2 ≤ aux_sym_9078.F.dim D.X (aux_sym_3597 D Γ) S) J j => ?_⟩⟩
  · obtain ⟨T, t⟩ := (a.snd v).2 W w
    have := aux_le_lem_2222 (X := D.X) (𝓕 := aux_sym_3597 D Γ) q.1.1 subset_rfl
    have : ¬ _ ≤ _ := fun z => l.2 (q.2 ⟨aux_sym_3261 v.n1 a.n w ((a.snd v).1 T t.1.1) t.1.2 z ▸ t.1.1, l'⟩ l.1)
    rw [aux_lem_29336 v.n1 a.n t]
    omega
  · obtain ⟨p1, p2⟩ := a.aux_sym_283 (aux_subset_lem_65 w.1 j.1)
    obtain ⟨γ, g, _, rfl, z⟩ := Classical.epsilon_spec (p := (· ∈ aux_sym_1032 Γ {J})) p1.2.1
    refine ⟨γ, g, _, ⟨p1, a.aux_subset_lem_149 w.1 (singleton_subset_iff.2 j.1), fun W i k k' => ?_⟩, z⟩
    have := ((v.n1 _ _ _ a.n).2.2.2.2 _ p1).2 W i k
    have := aux_le_lem_2222 (X := D.X) (𝓕 := aux_sym_3597 D Γ) t (a.aux_subset_lem_149 ((a.snd v).1 T t).1 (singleton_subset_iff.2 j.2))
    rw [aux_sym_3261 v.n1 a.n i w k' (by omega), aux_lem_29336 v.n1 a.n s]
    omega

end aux_sym_6671.AuxNs165
