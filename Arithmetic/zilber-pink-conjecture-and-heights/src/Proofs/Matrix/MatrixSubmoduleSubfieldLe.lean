import Proofs.Matrix.MatrixLinearMapComplex22
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq22
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly143
import Proofs.General.AuxLemmas1497
import Proofs.Norm.NormLe3
import Proofs.Matrix.MatrixDetTraceDefs5

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.H.AuxNs3513
open Matrix aux_sym_6671 aux_sym_4729.K aux_sym_4729.K.P
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_sym_8270 aux_sym_7604 aux_sym_2788 AuxNs3439 complexDef_366 auxDef_12410 AuxNs165)
open aux_sym_9078 (aux_sym_5591 aux_sym_9136)
open aux_sym_9078.F (aux_sym_4243 dim)

theorem aux_sym_62 {P κ ι : Type} [Fintype κ] [Countable ι] {X W : Set P} {θ : P → κ → ℂ} {𝒯} (p2 : aux_sym_9078.F.aux_sym_3199) (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953)
    (m : aux_sym_9078.F.AuxNs400 X θ 𝒯) (w : aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) W) (C : ι → Set P) {d : ℕ}
    (h : ∀ p ∈ W, ∃ i, p ∈ C i ∧ aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) (C i) ∧ dim X (aux_sym_4243 θ) (C i) ≤ d) : ∃ i, W ⊆ C i ∧ dim X (aux_sym_4243 θ) (C i) ≤ d := by
  choose! s hs using fun i (c : aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) (C i)) => ((aux_sym_3657 _ _ X θ).1 _ c).1
  obtain ⟨p, a, b⟩ := (p2 _ _ X θ 𝒯 m).1 W (⋃ i, (Subfield.closure (s i : Set ℂ) : Set ℂ)) w (Set.countable_iUnion fun i =>
    Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))))
  obtain ⟨i, c, d, e⟩ := h p a
  obtain ⟨T, t, o⟩ := hs i d
  refine ⟨i, fun z y => o.ge ⟨(b y).1, fun f u => (b y).2 f ?_ ((o.le c).2 f u)⟩, e⟩
  obtain ⟨k, Q, h1, h2, h3⟩ := t u
  exact ⟨k, Q, h1, fun m => Set.mem_iUnion.2 ⟨i, h2 m⟩, h3⟩
theorem aux_sym_8744 {F S} (N : AuxNs3439 F S) {D E : AuxStruct54} {M R : ℕ} (d : aux_sym_2788 D R) (d' : aux_sym_2788 E R) (l : aux_sym_4729.AuxNs34 M R) (c : Fin D.n → Fin E.n)
    (h : ∀ x y : aux_sym_3583 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (c a)) = ad D.L ℚ (fun a => x (c a)) *ᵥ fun a => y (c a))
    (m : ∀ z ∈ E.X, (fun a => z (c a)) ∈ D.X) : aux_sym_7604 (F R) (complexDef_366 E.X ((S.C E).θ 3) fun z => (S.C D).θ M fun a => z (c a)) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if c a = k then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ z, α *ᵥ z = fun a => z (c a) := fun z => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ z, aux_sym_4062 α *ᵥ z + 0 = fun a => z (c a) := fun z => funext fun a => by
    simp [e, aux_sym_4062, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have p : 1 ≤ R := le_trans (by decide) d.1
  have := N.aux_sym_8744 E D α 0 3 M R d' d ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩ l (fun a k => by
      rw [e]; split_ifs
      exacts [aux_sym_4729.AuxNs924.aux_lem_17504 (c := 1) (Int.ofNat_le.2 p) p, aux_sym_4729.AuxNs924.aux_sym_738 p]) (fun _ => aux_sym_4729.AuxNs924.aux_sym_738 p)
    ⟨fun x => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, h], ⟨by simp [ad],
      Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => by
        rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨fun _ _ _ z => by rw [(Submodule.mem_bot ℚ).1 z, mulVec_zero]; exact zero_mem _,
          zero_mem _⟩ : D.aux_decl_364 0 ≤ ⊥) u), mulVec_zero]⟩, fun z u => k' z ▸ m z u⟩
  simpa only [k'] using this
theorem lift {s : aux_sym_4729.K.Sc} {β : Type} [AuxNs165 ℂ β] {C : β → Prop} (h : aux_sym_7604 (s.aux_sym_326 4) C) (c : aux_sym_4729.aux_decl_368 ℂ β ≤ s.aux_sym_326 9) (α : Type) [AuxNs165 ℂ α] (f : α → β)
    (j : ℕ) [aux_sym_3623 ℂ s f j] : aux_sym_7622 auxDef_12410 s (fun _ a => C (f a)) (max 9 j + 1) := aux_sym_7622.comp (S := fun _ => C) ⟨c, aux_lem_13039 h s.up⟩ α f j
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem aux_decl_194 {s : aux_sym_4729.K.Sc} [aux_sym_5171 auxDef_12410 s] {κ aux_sym_6518 μ ν ν' : Type} [Fintype κ] [Fintype aux_sym_6518] [Fintype μ] [Fintype ν] [Fintype ν']
    [aux_sym_2733 s (Fintype.card κ) 4] [aux_sym_2733 s (Fintype.card aux_sym_6518) 4] [aux_sym_2733 s (Fintype.card μ) 4] [aux_sym_2733 s (Fintype.card ν) 4] [aux_sym_2733 s (Fintype.card ν') 4]
    {C : (κ → ℂ) → Prop} {Q : (ν → ℂ) → Prop} {G₁ : (ν → ℂ) × (ν' → ℂ) → Prop} {G₂ : (ν → ℂ) × (μ → ℂ) → Prop}
    {G : (aux_sym_6518 → ℂ) × (ν' → ℂ) → Prop} (ι : aux_sym_6518 → κ) (c : aux_sym_7604 (s.aux_sym_326 4) C) (q : aux_sym_7604 (s.aux_sym_326 4) Q) (g₁ : aux_sym_7604 (s.aux_sym_326 4) G₁) (g₂ : aux_sym_7604 (s.aux_sym_326 4) G₂)
    (g : aux_sym_7604 (s.aux_sym_326 4) G) : aux_sym_7604 (s.aux_sym_326 40) fun z : κ × μ → ℂ =>
      ∃ u v w b, C u ∧ Q w ∧ G₁ (w, b) ∧ G₂ (w, v) ∧ G (u ∘ ι, b) ∧ ∀ i, z i = u i.1 * v i.2 := by
  have c := lift c (aux_sym_5 s _ _)
  have q := lift q (aux_sym_5 s _ _)
  have g₁ := lift g₁ (aux_sym_5 s _ _)
  have g₂ := lift g₂ (aux_sym_5 s _ _)
  have g := lift g (aux_sym_5 s _ _)
  exact aux_sym_10488 s 40

open AuxNs1671 AuxNs1671.AuxNs6218 aux_sym_6671.aux_sym_2902.AuxStruct26
theorem aux_sym_1875 (a : AuxStruct182) (xs : AuxStruct44) (lp : aux_sym_2902.aux_sym_7822) : auxDef_11307 := by
  rintro cmp con aux_sym_10224 aux_sym_6127 aux_sym_7999 F S aux_sym_6713 N aux_sym_9535 aux_sym_4473 tgt g M lv ⟨r, 𝔲, 𝒟, B⟩ - R ⟨⟨aux_sym_8806, -⟩, aux_sym_6198⟩ l x ad sz
  dsimp only at aux_sym_8806 aux_sym_6198 l x ad sz ⊢
  have aux_sym_9946 : 3 ∣ M := lv.aux_lem_104 three_pos (le_trans (by omega) (aux_sym_3620.aux_le_lem_6896 8 _))
  have aux_sym_6506 : M ≤ R := (aux_sym_3620.aux_le_lem_6896 95 M).trans aux_sym_8806.1
  have aux_sym_533 : g ≤ R := le_self_add.trans aux_sym_8806.2
  have aux_sym_3872 : aux_sym_4729.AuxNs34 M R := ⟨lv.1, aux_sym_9946, aux_sym_6506⟩
  have aux_sym_3389 := ((S.C B.D).base M lv.1 aux_sym_9946).1
  have aux_sym_5404 := ((S.C B.E).base 3 three_pos dvd_rfl).1
  have lm := aux_sym_10224 g M (lv.mono (by omega) le_rfl) r B _ _ _ aux_sym_3389
  obtain ⟨U, aux_sym_8046, aux_sym_7998, aux_sym_9054, H⟩ := tgt g r B R l x aux_sym_6198 aux_sym_8806.2 ad sz
  obtain ⟨G, aux_sym_3888, hG⟩ := aux_sym_4473 g B.aux_sym_9779 B.ρ B.π B.aux_sym_10830 M R lv aux_sym_8806.1 aux_sym_533 aux_sym_6198.2.1 aux_sym_6198.2.2.2
  obtain ⟨𝒯, aux_sym_1403⟩ := lm.mod
  have n1 := a.G.f.fld_1254 _ _ _ (a.G.f.fld_1818 _ _ _ _ _ aux_sym_1403).1
  have aux_sym_10648 : ∀ {k}, aux_sym_7570 k x → aux_sym_5787 k x := fun h => ⟨(((a.l.fld_1691 g r).2.2 _ h.1.1).2.2.1 _ h.1).1, aux_sym_6671.L.aux_lem_4423 h.2⟩
  have aux_sym_3954 : aux_sym_2902.aux_sym_995 B.E 3 (aux_sym_6671.aux_sym_1032 (B.E.aux_sym_5807 3) (B.E.aux_sym_179 U (B.aux_decl_311 x))) := (xs.aux_sym_1389 _ _ _ _ _ three_pos dvd_rfl aux_sym_5404 _).1
    (xs.alg _ _ _ _ _ three_pos dvd_rfl aux_sym_5404 U _ (aux_sym_6671.L.aux_lem_4423 aux_sym_8046.2)).1.1
  have aux_sym_7779 : ∀ {P : Type} {X W : Set P} {𝓕}, aux_sym_9078.F.aux_sym_223 X 𝓕 W → W ⊆ X := fun ⟨_, _, e⟩ => e ▸ Set.sep_subset _ _
  have πX : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, B.π (aux_sym_2832.aux_sym_358 T) ∈ B.aux_sym_9779.X := fun T h => B.aux_sym_10830.2.2.2.2.1.1 h.2
  have aux_sym_6232 : ∀ z ∈ B.X r, B.aux_decl_311 z ∈ B.E.X := fun z h => (B.aux_sym_10405.2.1 _ _).2 ⟨πX _ h.1, h.2⟩
  have h_step_53111 : aux_sym_179 l x ⊆ B.X r := fun z h => ⟨h.1.1, ((B.aux_sym_10405.2.1 _ _).1 h.2.1).2⟩
  have aux_sym_7635 : ∀ z ∈ B.X r, z ∈ AuxNs6218.aux_sym_1032 M (aux_sym_179 (l.1, ⊤) x) ↔ z.1 ∈ aux_sym_9078.aux_sym_1032 (aux_sym_2832.aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 l.1 x.1) := fun z h =>
    ⟨fun ⟨γ, u, _, _, w, v, e⟩ => ⟨γ, u, w.1, v.1, congrArg Prod.fst e⟩, fun ⟨γ, u, T, v, e⟩ =>
      ⟨γ, u, 1, one_mem _, (T, z.2), ⟨v, aux_sym_6232 (T, z.2) ⟨v.1, h.2⟩, aux_sym_6671.L.aux_lem_29828⟩, Prod.ext e (aux_eq_lem_12840 _).symm⟩⟩
  have aux_sym_2906 := n1.1 _ _ (lm.alg (l.1, ⊤) x (aux_sym_10648 ⟨ad.1, ad.2.1, fun _ _ _ _ => trivial, aux_sym_6671.L.aux_lem_29828⟩)).1.1
    ((((aux_sym_7999 g M lv r 𝔲 𝒟 aux_sym_9946 B _ _ _ aux_sym_3389).2.1 ⊤).1 _).1 (aux_sym_6127 g M lv r 𝔲 𝒟 aux_sym_9946 B _ _ _ aux_sym_3389 _ aux_sym_3954)).1
  have aux_sym_7132 := lm.alg l x (aux_sym_10648 ad)
  have cn : ∀ T ∈ aux_sym_2832.aux_sym_10858 g r, ∀ t : ℂ, t ≠ 0 → aux_sym_5591 (aux_sym_9136 M (aux_sym_2832.aux_sym_358 T)) ((t • aux_sym_2832.co M T) ∘ fun c => (none, c)) := fun T h t t0 =>
    ⟨t, t0, funext fun c => congrArg (t * ·) (((a.b.hB1 g r).1 T h).2.2.2 M (none, c)).2⟩
  let s := aux_sym_6872 aux_sym_6713 aux_sym_6198.1.1
  have u0 : R ≤ F R := s.up (i := 0) (j := 1)
  have u1 : F R ≤ s.aux_sym_326 4 := s.up (i := 1)
  have := AuxNs366.aux_lem_10622.aux_sym_6872 aux_sym_6713 aux_sym_6198.1.1
  have : aux_sym_4729.K.aux_sym_2733 s g 0 := ⟨aux_sym_533⟩
  have : aux_sym_4729.K.aux_sym_2733 s r 0 := ⟨le_add_self.trans aux_sym_8806.2⟩
  have : aux_sym_4729.K.aux_sym_2733 s M 0 := ⟨aux_sym_6506⟩
  have aux_sym_5336 : aux_sym_4729.K.aux_sym_2733 s (Fintype.card (aux_sym_2832.aux_sym_3063 g r M)) 4 := ⟨aux_sym_5 s _ _⟩
  have aux_sym_5555 : aux_sym_4729.K.aux_sym_2733 s (Fintype.card (aux_sym_9078.aux_sym_6119 g M)) 4 := ⟨aux_sym_5 s _ _⟩
  have aux_sym_3657 := fun D M' (d : aux_sym_2788 D R) (v : aux_sym_4729.AuxNs34 M' R) =>
    (⟨(Fintype.card_fin _).trans_le ((N.nm D M' R d v).r.trans u1)⟩ : aux_sym_4729.K.aux_sym_2733 s (Fintype.card (Fin ((S.C D).r M'))) 4)
  have := aux_sym_3657 _ _ aux_sym_6198.1 aux_sym_3872
  have := aux_sym_3657 _ _ aux_sym_6198.2.1 aux_sym_3872
  have := aux_sym_3657 _ 3 aux_sym_6198.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) aux_sym_6198.1.1⟩
  have g1 := aux_sym_8744 N aux_sym_6198.2.1 aux_sym_6198.2.2.1 aux_sym_3872 (fun i => B.e (.inl i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 B.e x
    obtain ⟨y, y', rfl⟩ := aux_eq_lem_12433 B.e y
    simp only [B.aux_sym_10405.1, aux_eq_lem_9546, aux_eq_lem_9479]) fun z m => by
      obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 B.e z
      simpa only [aux_eq_lem_9479] using ((B.aux_sym_10405.2.1 _ _).1 m).1
  have g2 := aux_sym_8744 N aux_sym_6198.1 aux_sym_6198.2.2.1 aux_sym_3872 (fun i => B.e (.inr i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 B.e x
    obtain ⟨y, y', rfl⟩ := aux_eq_lem_12433 B.e y
    simp only [B.aux_sym_10405.1, aux_eq_lem_9546, aux_eq_lem_11551]) fun z m => by
      obtain ⟨x, x', rfl⟩ := aux_eq_lem_12433 B.e z
      simpa only [aux_eq_lem_11551] using ((B.aux_sym_10405.2.1 _ _).1 m).2
  have aux_sym_5730 := aux_decl_194 (s := s) (fun c => (none, c)) (aux_lem_13039 (con g M lv r R aux_sym_8806 _ _ ad.1 sz.1) (aux_sym_4136 aux_sym_6713 (n := 4) (by omega) R))
    (aux_lem_13039 (aux_sym_9535 B.E (F R) ⟨s.aux_sym_8675 1, ⟨aux_sym_6198.2.2.1.2.1.1.trans u0, fun i j k => (aux_sym_6198.2.2.1.2.1.2 i j k).trans (Int.ofNat_le.2 u0)⟩,
      fun j => aux_sym_4729.AuxNs924.aux_sym_8505 (aux_sym_6198.2.2.1.2.2 j) u0⟩ U _ aux_sym_8046.2 aux_sym_9054) (s.up (i := 2))) (aux_lem_13039 g1 u1) (aux_lem_13039 g2 u1) (aux_lem_13039 aux_sym_3888 u1)
  refine aux_lem_13039 (cmp _ _ _ _ 𝒯 (s.aux_sym_326 40) _ _ aux_sym_1403 (s.aux_sym_8675 40) (aux_sym_5 s _ _) aux_sym_2906 ⟨⟨aux_sym_7132.1, fun z h => ?_⟩, fun W ⟨w, h_step_25286⟩ aux_sym_2275 => ?_⟩
    ((congrArg (aux_sym_7604 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr aux_sym_5730)) ((aux_sym_6713.le _).trans ((s.aux_decl_289 40).ge.trans (s.up (j := 99))))
  · have aux_sym_10236 := aux_sym_7779 aux_sym_7132.1.1 h
    obtain ⟨γ, u, δ, v, w, m, e⟩ := h
    exact aux_sym_2832.N.aux_lem_14402 aux_sym_2906 ⟨aux_mem_lem_2483 ⟨m.1, m.2.1, aux_sym_6671.L.aux_lem_29828⟩, h_step_53111 m, 1, one_mem _, _, (aux_sym_7998.ge m).2, (aux_eq_lem_12840 _).symm⟩ aux_sym_10236
      ((lm.sep w (h_step_53111 m) z aux_sym_10236).2 ⟨γ, u, δ, v, w, rfl, e⟩)
  · have : Countable (aux_sym_9078.AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (aux_sym_9078.aux_sym_5458 (g + r)) := Subtype.countable
    have : Countable (aux_sym_5046 B.E.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (aux_sym_5527 B.E.n) := Units.val_injective.countable
    obtain ⟨i, aux_sym_1733, le⟩ := aux_sym_62 a.G.f.fld_1557 a.G.f.fld_560 aux_sym_1403 w (fun i : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.E.n => AuxNs6218.aux_sym_1032 M {w ∈ B.X r |
        w.1 ∈ aux_sym_9078.aux_sym_47 i.1.1 '' aux_sym_2832.aux_sym_179 l.1 x.1 ∧ B.aux_decl_311 w ∈ aux_sym_47 i.2 '' B.E.aux_sym_179 U (B.aux_decl_311 x)}) (d := aux_sym_5355 l x) fun p h => by
      obtain ⟨aux_sym_2778, aux_sym_861, η, hη, y, hy, e⟩ := h_step_25286 h
      obtain ⟨γ, hγ, T, hT, e'⟩ := (aux_sym_7635 p aux_sym_861).1 aux_sym_2778
      obtain ⟨k, aux_sym_2375, le, aux_sym_8840⟩ := H γ (aux_sym_2832.aux_sym_9218 a.l hγ) η hη p aux_sym_861 ⟨T, hT, e'.symm⟩ ⟨y, hy, e.symm⟩
      have := lm.alg k p aux_sym_2375
      rw [aux_sym_8840] at this
      exact ⟨(γ, η), aux_mem_lem_2483 ⟨aux_sym_861, ⟨T, hT, e'.symm⟩, y, hy, e.symm⟩, this.1.1, this.2.trans_le le⟩
    by_contra nn
    exact ((n1.2.2.2.2 _ aux_sym_7132.1).2 W w ⟨aux_sym_2275, nn⟩).not_ge ((n1.2.2.2.1 _ _ aux_sym_1733).trans (le.trans aux_sym_7132.2.ge))
  · rintro ⟨p, ⟨aux_sym_2778, aux_sym_861, aux_sym_4196⟩, t, t0, rfl⟩
    exact ⟨t • aux_sym_2832.co M p.1, (S.C B.D).θ M p.2, (S.C B.E).θ 3 (B.aux_decl_311 p), (S.C B.aux_sym_9779).θ M (B.π (aux_sym_2832.aux_sym_358 p.1)),
      ⟨p.1, (aux_sym_7635 p aux_sym_861).1 aux_sym_2778, t, t0, rfl⟩, ⟨_, aux_sym_4196, 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨B.aux_decl_311 p, aux_sym_6232 p aux_sym_861, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, aux_decl_311, aux_eq_lem_9479]⟩,
      ⟨B.aux_decl_311 p, aux_sym_6232 p aux_sym_861, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, aux_decl_311, aux_eq_lem_11551]⟩,
      (hG _ aux_sym_861.1.2 _ (πX _ aux_sym_861.1) _ _ (cn _ aux_sym_861.1 t t0) ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 ⟨1, one_mem _, _, rfl, (aux_eq_lem_12840 _).symm⟩,
      fun i => (mul_assoc _ _ _).symm⟩
  rintro ⟨_, v, w, b, ⟨T, hT, t, t0, rfl⟩, ⟨y, aux_sym_4196, t', t1, p0⟩, ⟨aux_sym_2778, m1, s1, s1', n1, h_step_19918, e1⟩, ⟨y2, aux_sym_1112, s2, s2', aux_sym_6544, h_step_44002, e2⟩, hg, hz⟩
  have h_step_53004 : T ∈ aux_sym_2832.aux_sym_10858 g r := let ⟨_, u, _, v, e⟩ := hT; e ▸ aux_sym_2832.aux_sym_9938 a.G a.l (aux_sym_2832.aux_sym_9218 a.l u) v.1
  obtain ⟨y, y', rfl⟩ := aux_eq_lem_12433 B.e y
  obtain ⟨l1, aux_sym_1247, -⟩ := lp _ _ _ _ B.aux_sym_10405
  have k : ∀ z ∈ B.E.X, ∀ c : ℂ, c ≠ 0 → w = c • (S.C B.E).θ 3 z →
      ∃ α ∈ B.aux_sym_9779.aux_sym_5807 3, ∃ β ∈ B.D.aux_sym_5807 3, z = aux_sym_2902.aux_sym_297 B.e (aux_sym_47 α y) (aux_sym_47 β y') := fun z m c c0 e => by
    obtain ⟨η, u, rfl⟩ := (aux_sym_5404.sep _ (aux_sym_7779 aux_sym_3954.1 aux_sym_4196) z m).1 ⟨c⁻¹ * t', mul_ne_zero (inv_ne_zero c0) t1, by
      rw [mul_smul, eq_inv_smul_iff₀ c0, ← e, p0]⟩
    obtain ⟨α, u1, β, aux_sym_8753, e⟩ := (l1 3 η dvd_rfl).1 u
    exact ⟨α, u1, β, aux_sym_8753, aux_sym_2493 e⟩
  obtain ⟨α, a1, _, -, rfl⟩ := k aux_sym_2778 m1 s1 n1 (congrArg Prod.fst e1 :)
  obtain ⟨_, -, β, a2, rfl⟩ := k y2 aux_sym_1112 s2 aux_sym_6544 (congrArg Prod.fst e2 :)
  simp only [aux_eq_lem_9479, aux_eq_lem_11551, Prod.mk.injEq] at e1 e2
  obtain ⟨c, a3, _, rfl, aux_sym_7858⟩ := (hG _ h_step_53004.2 _ ((B.aux_sym_10405.2.1 _ _).1 m1).1 _ _ (cn T h_step_53004 t t0) ⟨s1', h_step_19918, e1.2⟩).1 hg
  obtain ⟨η, aux_sym_755⟩ := aux_sym_1247 (c⁻¹ * α) β
  have aux_sym_861 : (T, aux_sym_47 β y') ∈ B.X r := ⟨h_step_53004, ((B.aux_sym_10405.2.1 _ _).1 aux_sym_1112).2⟩
  refine ⟨_, ⟨(aux_sym_7635 _ aux_sym_861).2 hT, aux_sym_861, aux_sym_3954.2.le ⟨η, (l1 3 η dvd_rfl).2 ⟨_, mul_mem (inv_mem (aux_sym_10111 xs.lv _ aux_sym_9946 a3)) a1, β, a2, aux_sym_755⟩, _, aux_sym_4196, ?_⟩⟩,
    t * s2', mul_ne_zero t0 h_step_44002, funext fun i => ?_⟩
  · rw [aux_sym_2493 aux_sym_755, aux_eq_lem_1825, aux_sym_7858, ← aux_eq_lem_1825, inv_mul_cancel, aux_eq_lem_12840]; rfl
  · simp only [hz, e2.2, aux_sym_2838, Pi.smul_apply, smul_eq_mul]; ring

end AuxNs5875.H.AuxNs3513
