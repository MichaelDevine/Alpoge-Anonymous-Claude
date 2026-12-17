import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 AuxNs6218 aux_sym_9078.F AuxNs576
open aux_sym_2832 (AuxNs1460.mono AuxNs1460.aux_decl_400)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

instance {G : ℕ} : Countable (aux_sym_9078.aux_sym_5458 G) := have : Countable (aux_sym_9078.AuxNs196 G ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Subtype.countable
instance {n : ℕ} : Countable (aux_sym_5527 n) := have : Countable (aux_sym_5046 n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ)); Units.val_injective.countable
theorem aux_decl_55 (a₀ : AuxStruct182) (lv : F.aux_sym_3085) (aux_sym_8424 : auxDef_6380) (l1 : finrankDef_40) {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲) (h3 : 3 ∣ M)
    {𝓕 : Set (B.P r → ℂ)} (al : ∀ l x, aux_sym_5787 l x → aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1 → aux_sym_223 (B.X r) 𝓕 (aux_sym_1032 M (aux_sym_179 l x))) (em : aux_sym_223 (B.X r) 𝓕 ∅)
    (aux_sym_5928 : ∀ W (𝒞 : Set (Set (B.P r))), auxDef_14139 (B.X r) 𝓕 W → 𝒞.Countable → (∀ Z ∈ 𝒞, aux_sym_223 (B.X r) 𝓕 Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z)
    {l : B.L r} {x p : B.P r} {W : Set (B.P r)} (n1 : aux_sym_5787 l x) (aux_sym_6544 : aux_sym_2832.aux_decl_215 g 𝔲 ≤ l.1) (hp : p ∈ B.X r) (s0 : auxDef_14139 (B.X r) 𝓕 W)
    (aux_sym_5994 : p ∈ W) (aux_sym_3055 : W ⊆ aux_sym_1032 M (aux_sym_179 l x)) (aux_sym_2416 : W ⊆ aux_sym_251 M 𝔲 p) : ∃ b ∈ aux_sym_179 l x, b ∈ aux_sym_1032 M {p} ∧ aux_sym_5355 (aux_sym_2974 𝔲 b) b = aux_sym_5355 (aux_sym_2974 𝔲 p) p ∧
      aux_sym_5787 (l ⊓ aux_sym_2974 𝔲 b) b ∧ W ⊆ aux_sym_1032 M (aux_sym_179 (l ⊓ aux_sym_2974 𝔲 b) b) := by
  have L := (l1 g r B).2
  have ad := fun x hx => ((l1 g r B).1 𝔲 aux_sym_4960 x hx).1
  have lx := (L l x).2 n1
  have nm := fun b hb => ((L _ b).1 (ad b hb)).1
  have mm := fun γ u δ v => aux_eq_lem_825 (γ := γ) (δ := δ) aux_sym_8424 l1 aux_sym_4960 (aux_sym_2832.aux_sym_9218 (M := M) a₀.l u) (aux_sym_10111 lv _ h3 v) hp
  have aux_sym_2433 : ∀ γ ∈ aux_sym_2832.aux_sym_5353 g r M, ∀ δ ∈ B.D.aux_sym_5807 M, ∀ b ∈ aux_sym_179 l x ∩ aux_sym_192 γ δ '' aux_sym_179 (aux_sym_2974 𝔲 p) p,
      aux_sym_5787 l b ∧ aux_sym_7570 (aux_sym_2974 𝔲 (aux_sym_192 γ δ p)) b ∧ aux_sym_179 l x ∩ aux_sym_192 γ δ '' aux_sym_179 (aux_sym_2974 𝔲 p) p = aux_sym_179 l b ∩ aux_sym_179 (aux_sym_2974 𝔲 (aux_sym_192 γ δ p)) b ∧
        aux_sym_5355 (aux_sym_2974 𝔲 (aux_sym_192 γ δ p)) b = aux_sym_5355 (aux_sym_2974 𝔲 p) p := by
    intro γ u δ v b hb
    obtain ⟨t1, t2, aux_sym_9222⟩ := mm γ u δ v
    rw [t2] at hb ⊢
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := (L _ _).1 (ad _ t1)
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := lx.2.2.1 b hb.1
    obtain ⟨-, c2, aux_sym_10146, -⟩ := ((L _ _).2 aux_sym_5336).2.2.1 b hb.2
    exact ⟨aux_sym_8407, (aux_sym_5555 b).1 hb.2, by rw [aux_sym_6691, c2], aux_sym_10146.trans aux_sym_9222⟩
  obtain ⟨_, ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩, aux_sym_5944⟩ := aux_sym_5928 _
    ((fun q : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n => aux_sym_1032 M (aux_sym_179 l x ∩ aux_sym_192 q.1 q.2 '' aux_sym_179 (aux_sym_2974 𝔲 p) p)) ''
      {q | q.1 ∈ aux_sym_2832.aux_sym_5353 g r M ∧ q.2 ∈ B.D.aux_sym_5807 M}) s0 ((Set.to_countable _).image _) (by
      rintro _ ⟨⟨γ, δ⟩, ⟨u, v⟩, rfl⟩
      rcases (aux_sym_179 l x ∩ aux_sym_192 γ δ '' aux_sym_179 (aux_sym_2974 𝔲 p) p).eq_empty_or_nonempty with e0 | ⟨b, hb⟩
      · have : aux_sym_1032 M (aux_sym_179 l x ∩ aux_sym_192 γ δ '' aux_sym_179 (aux_sym_2974 𝔲 p) p) = ∅ := by
          rw [e0]; exact Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, _, z, _⟩ => z
        show aux_sym_223 _ _ (aux_sym_1032 M (aux_sym_179 l x ∩ aux_sym_192 γ δ '' aux_sym_179 (aux_sym_2974 𝔲 p) p))
        rw [this]; exact em
      · obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := aux_sym_2433 γ u δ v b hb
        obtain ⟨aux_sym_9087, aux_sym_7089, -⟩ := ((L l b).2 aux_sym_8407).2.2.2 _ ((L _ b).1 aux_sym_6691).1
        have := al _ b aux_sym_9087 (le_inf aux_sym_6544 le_sup_right)
        rwa [aux_sym_7089, ← aux_sym_5404] at this) (by
      intro w hw
      obtain ⟨γ₁, a1, δ₁, a2, b₁, a3, e1⟩ := aux_sym_3055 hw
      obtain ⟨γ₂, aux_sym_6438, δ₂, aux_sym_6135, b₂, aux_sym_1912, e2⟩ := aux_sym_2416 hw
      refine ⟨_, ⟨(γ₁⁻¹ * γ₂, δ₁⁻¹ * δ₂), ⟨mul_mem (inv_mem a1) aux_sym_6438, mul_mem (inv_mem a2) aux_sym_6135⟩, rfl⟩, γ₁, a1, δ₁, a2, b₁, ⟨a3, b₂, aux_sym_1912, ?_⟩, e1⟩
      have aux_sym_7635 := aux_sym_2832.aux_sym_9218 a₀.l a1
      rw [aux_lem_29333 a₀ (aux_sym_2832.aux_sym_9218 a₀.l aux_sym_6438) (aux_sym_2832.aux_lem_7420 a₀.l aux_sym_7635) _ _ (((L _ p).2 (nm p hp)).2.1 aux_sym_1912),
        show aux_sym_192 γ₂ δ₂ b₂ = aux_sym_192 γ₁ δ₁ b₁ from e2.symm.trans e1, aux_lem_25809 a₀ aux_sym_7635 _ (lx.2.1 a3)])
  obtain ⟨b, hb, aux_sym_6407, -⟩ := aux_mem_lem_1600 a₀ (fun _ z => lx.2.1 z.1) (aux_sym_5944 aux_sym_5994)
  obtain ⟨γ', u', δ', v', p₀, aux_sym_2, aux_sym_8738⟩ := id aux_sym_6407
  rw [show p₀ = p from aux_sym_2] at aux_sym_8738
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_2433 γ u δ v b hb
  have aux_sym_768 := lx.2.1 hb.1
  have aux_sym_7089 : aux_sym_5355 (aux_sym_2974 𝔲 b) b = aux_sym_5355 (aux_sym_2974 𝔲 p) p := by rw [aux_sym_8738]; exact (mm γ' u' δ' v').2.2
  have aux_sym_4226 := (((L _ b).2 ((L _ b).1 aux_sym_6691).1).2.2.2 _ (nm b aux_sym_768)).2.2.2.2 (by rw [inf_eq_right.2 (aux_le_lem_6824 a₀ aux_sym_6691 le_sup_right)]; omega)
  obtain ⟨aux_sym_3940, h_step_40029, -⟩ := ((L l b).2 aux_sym_8407).2.2.2 _ (nm b aux_sym_768)
  exact ⟨b, hb.1, aux_sym_6407, aux_sym_7089, aux_sym_3940, aux_sym_5944.trans (aux_subset_lem_64 (by rw [h_step_40029]; exact aux_sym_5404.le.trans (Set.inter_subset_inter_right _ aux_sym_4226)))⟩

theorem aux_lem_4642 (a₀ : AuxStruct182) (lv : F.aux_sym_3085) : auxDef_7260 := by
  intro aux_sym_8424 l1 aux_sym_6281 al aux_sym_6643 ge sl S g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (al g) (aux_sym_6643 g)) (AuxNs1460.aux_decl_400 (ge g) (sl S g))) ?_
  rintro M M0 ⟨⟨al, aux_sym_6643⟩, ge, sl⟩ h3 f a V aux_sym_3048 sV
  have bs := fun D => ((S.C D).base M M0 h3).1
  replace al := fun b : aux_sym_6119 g M => al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
  have L := (l1 g a.r a.B).2
  have ad := fun (b : aux_sym_6119 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_step_36735 : ∀ (b : aux_sym_6119 g M), ∀ x ∈ b.B.X b.r, (f b).aux_sym_251.sd x + Module.finrank ℚ b.𝔲 = aux_sym_5355 (aux_sym_2974 b.𝔲 x) x := fun b x hx =>
    (al b _ x (((l1 g b.r b.B).2 _ x).1 (ad b x hx)).1 le_sup_right).2
  obtain ⟨𝒰, u1, aux_sym_8753⟩ := ge a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _) V sV
  have := (u1.inter_of_left {l | ∃ x, aux_sym_5787 l x ∧ aux_sym_2832.aux_decl_215 g a.𝔲 ≤ l.1}).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(𝒰 ∩ {l | ∃ x, aux_sym_5787 l x ∧ aux_sym_2832.aux_decl_215 g a.𝔲 ≤ l.1})
  choose x₀ n₀ u₀ using fun i => (e.symm i).2.2
  choose 𝔮 h_step_15204 aux_sym_2540 aux_sym_993 t E' e' h s1 s2 R aux_sym_7098 aux_sym_9858 using fun i => sl h3 f a _ _ (n₀ i) (u₀ i)
  refine ⟨_, _, R, fun p aux_sym_1632 z0 => ?_⟩
  have no := aux_sym_3806 a₀.G (f a).aux_sym_251
  have VX : V ⊆ a.B.X a.r := by obtain ⟨T, -, rfl⟩ := aux_sym_3048; exact fun _ h => h.1
  have hp := VX aux_sym_1632
  have s0 := aux_lem_22222 (S := (f a).aux_sym_251) (K := aux_sym_4014) a₀.G hp
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_le_lem_9893 a₀.G.f.fld_1254 no (aux_sym_10315 M a.𝔲) s0 (aux_sym_2832.aux_lem_18486 aux_sym_3048 aux_sym_1632)
  obtain ⟨l, m1, x, n1, aux_sym_6544, aux_sym_1186⟩ := aux_sym_8753 W aux_sym_2416
  obtain ⟨i, hi⟩ := e.symm.surjective ⟨l, m1, x, n1, aux_sym_6544⟩
  have hl : (e.symm i).1 = l := by rw [hi]
  have s1 := s1 i; have s2 := s2 i; have aux_sym_7098 := aux_sym_7098 i; have aux_sym_9858 := aux_sym_9858 i
  rw [hl] at s1 s2 aux_sym_7098 aux_sym_9858
  have lx := (L l x).2 n1
  obtain ⟨b, hb, -, aux_sym_7089, aux_sym_3940, h_step_40029⟩ := aux_decl_55 a₀ lv aux_sym_8424 l1 a.𝒟.symm h3 (fun l x u v => (al a l x u v).1.1) no.empty
    (aux_sym_6643 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ (bs _)).2 n1 aux_sym_6544 hp s0 (aux_sym_2832.mem_of_complex_lem_189 _ _ hp) (aux_sym_3055.trans aux_sym_1186.1.2)
    (aux_sym_2832.aux_lem_18486 (aux_lem_6701 (S := (f a).aux_sym_251) a₀.G hp) ((f a).spec.least p hp).1.2)
  have aux_sym_8407 := (lx.2.2.1 b hb).1
  have ul : aux_sym_2832.aux_decl_215 g a.𝔲 ≤ (l ⊓ aux_sym_2974 a.𝔲 b).1 := le_inf aux_sym_6544 le_sup_right
  have d1 := aux_le_lem_1790 (X := a.B.X a.r) (𝓕 := aux_sym_4243 (a.θ S)) (aux_sym_1043 := aux_sym_10315 M a.𝔲) ⟨_, b, aux_sym_3940, ul, rfl⟩ h_step_40029
  have d2 := aux_eq_lem_8918 a₀.G.f.fld_1254 no aux_sym_1186
  obtain ⟨aux_sym_1323, aux_sym_1492, p', aux_sym_4257⟩ := s2 b aux_sym_8407
  have aux_sym_861 : p' ∈ (a.B.up (h i)).X a.r := ⟨aux_sym_4257.2.1.1, aux_sym_4257.2.2.2.1.1⟩
  have rel : ∀ w ∈ W, (R i).R w p' := fun w hw => by
    obtain ⟨z, aux_sym_7014, aux_sym_619, -⟩ := aux_mem_lem_1600 a₀ lx.2.1 (aux_sym_1186.1.2 hw)
    exact (aux_sym_9858 w (VX (aux_sym_2416.2.1 hw)) p' aux_sym_861).2 ⟨z, aux_sym_619, p', aux_mem_lem_2483 rfl, aux_sym_4257.move l1 ((lx.2.2.1 b hb).2.1.ge aux_sym_7014)⟩
  obtain ⟨w, aux_sym_2778, y2⟩ := aux_eq_zero_lem_808 a₀.G a₀.k (f a).aux_sym_251 hp
  have h_step_28263 := aux_sym_2832.aux_le_lem_6591 a₀.k.hRK ((f a).model.ne _ aux_sym_2778.1) ((f ⟨_, _, aux_sym_993 i, a.B.up (h i)⟩).model.ne _ aux_sym_861) ((R i).mem _ _ (rel w (aux_sym_3055 aux_sym_2778))).2.2.1
  have aux_sym_9215 : (f a).aux_sym_251.aux_sym_3558 ((f a).aux_sym_251.aux_decl_322 aux_sym_4014 p) = (f a).aux_sym_251.aux_sym_7125 p := aux_eq_lem_6353 a₀.G a₀.k hp
  have h_step_20990 : (f a).aux_sym_251.aux_sym_3558 ((f a).aux_sym_251.aux_decl_322 aux_sym_4014 p) ≤ (f a).aux_sym_251.aux_sym_3558 W := mono a₀.G aux_sym_3055
  refine ⟨i, p', W, aux_sym_2416.1, aux_sym_3055 (aux_sym_2832.mem_of_complex_lem_189 _ _ hp), aux_sym_2416.2.1, rel, Nat.le_zero.1 (h_step_28263.trans y2.le), lt_of_lt_of_le z0 (aux_sym_9215.ge.trans h_step_20990), ?_⟩
  have h_step_31393 := (aux_sym_6281 g a.r a.B _ _ (h i) l _ _ a.𝔲 _ _ b p' s1 aux_sym_6544 aux_sym_1323 aux_sym_4257).1
  have h_step_34923 := h_step_36735 ⟨_, _, aux_sym_993 i, a.B.up (h i)⟩ p' aux_sym_861
  have h_step_15348 := h_step_36735 a p hp
  have h_step_10621 : (f a).aux_sym_251.aux_sym_3558 (aux_sym_1032 M (aux_sym_179 l x)) + Module.finrank ℚ a.𝔲 = aux_sym_5355 l x := (al a l x n1 aux_sym_6544).2
  have h_step_24162 : (f a).aux_sym_251.aux_sym_3558 (aux_sym_1032 M (aux_sym_179 (l ⊓ aux_sym_2974 a.𝔲 b) b)) + Module.finrank ℚ a.𝔲 = aux_sym_5355 (l ⊓ aux_sym_2974 a.𝔲 b) b := (al a _ b aux_sym_3940 ul).2
  have h_step_53064 := (s2 x n1).2.1
  have h_step_6074 : ((f a).aux_sym_251.aux_sym_3558 (aux_sym_1032 M (aux_sym_179 l x)) : ℤ) - (f a).aux_sym_251.aux_sym_3558 W ≤
      (f a).aux_sym_251.aux_sym_3558 (aux_sym_1032 M (aux_sym_179 (l ⊓ aux_sym_2974 a.𝔲 b) b)) - (f a).aux_sym_251.aux_sym_3558 ((f a).aux_sym_251.aux_decl_322 aux_sym_4014 p) := (d2.ge.trans aux_sym_9490).trans d1
  exact (by omega : ∀ s' la t s w z z' o u u₁ m m' m₀ m₁ k k' : ℕ, o = t → m₁ + k = k' + u₁ → s' + u₁ = m₁ → s + u = m' → z + u = m →
    z' + u = k → m = m₀ → (z : ℤ) - w ≤ z' - o → la + u = m₀ → k' = m' → s' + la + t ≤ s + w) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aux_sym_9215 h_step_31393 h_step_34923 h_step_15348 h_step_10621 h_step_24162 h_step_53064 h_step_6074 aux_sym_7098 aux_sym_7089
end AuxNs1671
