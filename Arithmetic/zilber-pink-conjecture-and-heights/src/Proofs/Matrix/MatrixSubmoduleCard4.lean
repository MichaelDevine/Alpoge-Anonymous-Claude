import Proofs.Matrix.MatrixTraceSubmoduleEq24
import Proofs.Polynomial.PolyRingHomComplexExists
import Proofs.Matrix.MatrixSubgroupContinuousEq
import Proofs.NumberField.NumberFieldMvpolyPoly137

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem aux_sym_2832.aux_sym_6390.aux_lem_18102 (l : aux_sym_2832.aux_sym_3875) {g r R : ℕ} (hB : aux_sym_3620.aux_sym_6058 R) (hg : g ≤ R) (hr : r ≤ R) {𝔭 : aux_sym_9078.Lie (g + r)} (h : ∀ A, A ∈ 𝔭 ↔ aux_sym_2832.auxDef_2505 A)
    {N : ℕ} (n : aux_sym_3620.E 9 R ≤ N) : aux_sym_2832.aux_sym_1601 𝔭 N := by
  obtain ⟨f, pf, hf⟩ := exists_of_submodule_lem l.aux_sym_1008 _ (aux_lem_5208 hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) h
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  exact aux_lem_23249 (of_matrix_lem_315 this (le_trans (aux_sym_3620.up (aux_sym_3620.aux_sym_302 hB (pf.val aux_sym_3620.Le.aux_sym_373).mono)) n))
namespace AuxNs5875.AuxNs5273
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6376 AuxNs1671.AuxNs6218 Matrix
open aux_sym_9078 (aux_sym_5591)
open aux_sym_4729 (aux_sym_6058 AuxStruct114 aux_sym_7604 aux_sym_2788 aux_sym_8270)
variable {F : ℕ → ℕ} {S : aux_sym_10109}
theorem aux_lem_18196 {D : AuxStruct54} {R R' : ℕ} (h : aux_sym_2788 D R) (l : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => aux_sym_4729.AuxNs924.aux_sym_8505 (h.2.2 j) l⟩
theorem aux_lem_1605 (x : AuxStruct44) {D : AuxStruct54} (C : D.AuxNs171) {M : ℕ} (m0 : 0 < M) (aux_sym_9946 : 3 ∣ M) {y} (u : y ∈ D.X) {γ} (h : γ ∈ D.aux_sym_5807 M) :
    aux_sym_5591 (C.θ M y) (C.θ M (aux_sym_47 γ y)) :=
  ((C.base M m0 aux_sym_9946).1.sep y u _ ((((x.lv D M).1 γ).1 h).1.2.le ⟨y, u, rfl⟩)).2 ⟨γ, h, rfl⟩
theorem aux_lem_20582 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (aux_sym_1573 : aux_sym_2832.auxDef_13305 8) (fa : ∀ g M, AuxNs893.AuxNs34 8 g M → ∀ i : aux_sym_6119 g M, Nonempty (aux_sym_4940 S i)) (aux_sym_8744 : AuxStruct114 F)
    (nm : aux_sym_4729.AuxNs3439 F S) (pd : auxDef_566 F) (ht : complexDef_620 F S) : auxDef_7493 F^[42] S := by
  rintro g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨aux_sym_8806, h_step_31792, aux_sym_8567, aux_sym_4639, h_step_24769⟩
  obtain ⟨b, hg, hr, hM⟩ := AuxNs893.aux_sym_9622.aux_sym_7269 lv aux_sym_8806.1
  have m0 := lv.1
  have aux_sym_9946 := aux_sym_862 lv
  have l1 := (aux_lt_lem_777 aux_sym_8744 R).le
  have aux_sym_1247 := (aux_lt_lem_777 aux_sym_8744 (F R)).le
  obtain ⟨_, _, go⟩ := aux_sym_1573 g M lv
  have aux_sym_9404 := a.b.aux_sym_9596 g r M _ _ go
  obtain ⟨E', e', h', h_step_24099⟩ := pd _ _ R aux_sym_8567 aux_sym_4639
  obtain ⟨U, u1, aux_sym_8753, aux_sym_10939⟩ := aux_decl_431 B.aux_sym_10405 h'
  obtain ⟨α, a1, a2, a3⟩ := matrix_eq_lem_103 B.aux_sym_10405
  obtain ⟨𝔭, hp, hp'⟩ := (a.l.fld_1691 g r).2.1
  obtain ⟨f'⟩ := fa g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩
  obtain ⟨τ, hτ⟩ := (a.G.f.fld_267 g).2.2.2
  obtain ⟨o, m⟩ : ∃ o, o ∈ B.X r := ⟨(_, B.D.y₀), ((a.l.fld_558 g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have i0 : ∀ p : B.P r, (B.up h').aux_decl_311 (p.1, B.aux_decl_311 p) ∈ aux_sym_4713 U := fun p => (aux_sym_10939 _ _ _).2 rfl
  have aux_sym_7635 : ∀ p ∈ B.X r, (B.up h').aux_decl_311 (p.1, B.aux_decl_311 p) ∈ E'.X := fun p u => aux_lem_4089 (B := B.up h') (p := (p.1, B.aux_decl_311 p)) ⟨u.1, aux_lem_4089 u⟩
  have W : ∀ z, z ∈ aux_sym_179 (B := B.up h') (𝔭, U) (o.1, B.aux_decl_311 o) ↔ ∃ p ∈ B.X r, z = (p.1, B.aux_decl_311 p) := by
    refine fun ⟨T, z⟩ => ⟨fun ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ => ?_, ?_⟩
    · obtain ⟨c, d, rfl⟩ := aux_sym_2902.AuxStruct26.aux_eq_lem_12433 (e := B.e) z
      obtain rfl : B.π (aux_sym_2832.aux_sym_358 T) = c := (aux_sym_10939 _ _ d).1 ((Submodule.sub_mem_iff_left _ (i0 o)).1 aux_sym_3657)
      exact ⟨(T, d), ⟨aux_sym_5336.1, ((B.aux_sym_10405.2.1 _ _).1 ((h'.2.1 _ _).1 aux_sym_5555).2).2⟩, rfl⟩
    · rintro ⟨p, u, k⟩
      rw [k]
      exact ⟨(hp' _ m.1).2.1.ge u.1, aux_sym_7635 p u, sub_mem (i0 p) (i0 o)⟩
  have H := ht g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩ f' (F R) ⟨⟨⟨aux_sym_8806.1.1.trans l1, aux_sym_8806.1.2.trans l1⟩, aux_sym_8806.2.1.trans l1, fun i => (aux_sym_8806.2.2.1 i).trans l1,
    aux_sym_2832.aux_sym_6390.of_matrix_lem_315 aux_sym_8806.2.2.2 l1⟩, aux_lem_18196 aux_sym_4639 l1, aux_lem_18196 aux_sym_8567 l1, h_step_24099, fun i j k => aux_sym_4729.AuxNs924.aux_sym_8505 (h_step_24769 i j k) l1⟩ (𝔭, U) (o.1, B.aux_decl_311 o)
    ⟨(hp' _ m.1).1, aux_sym_7635 o m, u1, i0 o⟩ ⟨aux_sym_2832.aux_sym_6390.aux_lem_18102 a.l b hg hr hp (aux_le_lem_461 aux_sym_8744 (m := 0) b le_rfl), 2, le_trans (by decide) (b.trans l1), aux_sym_8753⟩
  have h_step_51333 : aux_sym_4729.AuxNs34 M R := ⟨m0, aux_sym_9946, hM⟩
  have v3 : aux_sym_4729.AuxNs34 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩
  have z0 : ∀ n, aux_sym_4729.auxDef_6426 ℝ R (0 : aux_sym_3583 n ℝ) := fun _ _ => aux_sym_4729.AuxNs924.aux_sym_738 (le_trans (by decide) b)
  have G := nm.aux_sym_8744 _ _ α 0 M M R aux_sym_4639 h_step_31792 h_step_51333 h_step_51333 (a2 R b) (z0 _) a1
  have G' := nm.aux_sym_8744 _ _ 1 0 M 3 R aux_sym_4639 aux_sym_4639 h_step_51333 v3 (fun i j => by rw [one_apply]; exact aux_lem_1590 b _) (z0 _)
    (aux_lem_8853 (fun x => by simp) fun y u => (aux_sym_5071 y).symm ▸ u)
  have c : ∀ {D N}, aux_sym_2788 D R → aux_sym_4729.AuxNs34 N R → Fintype.card (Fin ((S.C D).r N)) ≤ F (F R) := fun s v =>
    (Fintype.card_fin _).trans_le ((nm.nm _ _ R s v).r.trans aux_sym_1247)
  have K := complex_prod_eq_of_card_lem aux_sym_8744 (b.trans (l1.trans aux_sym_1247)) ((AuxNs893.R.card_le_lem_140 b hg hr hM).trans ((aux_le_lem_461 aux_sym_8744 (m := 0) b le_rfl).trans aux_sym_1247))
    ((Fintype.card_fin _).trans_le (aux_sym_8806.2.1.trans (l1.trans aux_sym_1247))) (c h_step_31792 h_step_51333) (c aux_sym_4639 v3) (c aux_sym_4639 h_step_51333) 𝒟.α
    (fun i k => (Finsupp.le_degree k _).trans ((aux_sym_8806.2.2.1 i).trans (l1.trans aux_sym_1247))) H (aux_sym_4729.K.P.aux_lem_13039 G aux_sym_1247) (aux_sym_4729.K.P.aux_lem_13039 G' aux_sym_1247)
  refine (congrArg (aux_sym_7604 _) (funext fun z => propext ⟨?_, ?_⟩)).mp K
  · rintro ⟨u, v, w, ⟨_, ⟨γ, g1, δ, g2, q, k, rfl⟩, pa⟩, ⟨y₁, m1, s, s', s0, s1, e1⟩, ⟨y₂, aux_sym_1112, t, t', t0, t1, e2⟩, e⟩
    obtain ⟨p, n, rfl⟩ := (W q).1 k
    obtain ⟨j, hj⟩ := (aux_sym_9404.off p.1 n.1).2 none
    have bs := ((S.C B.E).base M m0 aux_sym_9946).1
    obtain ⟨p1, p2⟩ := aux_lem_17904 (x := u) (x' := v) (Function.ne_iff.2 ⟨_, hj⟩) (bs.model.ne _ (aux_lem_4089 n))
      (aux_lem_7253 (aux_lem_29024 (aux_lem_31065 (((aux_sym_9404.mem γ).1 g1).2 _ n.1) (aux_lem_1605 x (S.C B.E) m0 aux_sym_9946 (aux_lem_4089 n) g2)) pa))
    obtain ⟨δ₁, d1, rfl⟩ := (bs.sep _ (aux_lem_4089 n) _ m1).1 (aux_lem_7253 (aux_lem_29024 ⟨s, s0, congrArg Prod.fst e1⟩ p2))
    obtain ⟨δ₂, d2, rfl⟩ := (bs.sep _ (aux_lem_4089 n) _ aux_sym_1112).1 (aux_lem_7253 (aux_lem_29024 ⟨t, t0, congrArg Prod.fst e2⟩ p2))
    obtain ⟨β, -, β', d3, aux_sym_5663⟩ := ((y.lp _ _ _ _ B.aux_sym_10405).1 M δ₁ aux_sym_9946).1 d1
    obtain ⟨N, hN⟩ := aux_eq_lem_16590 𝒟
    replace e1 : w = s' • (S.C B.D).θ M (aux_sym_4062 α *ᵥ aux_sym_47 δ₁ (aux_sym_2902.aux_sym_297 B.e _ _) + 0) := congrArg Prod.snd e1
    replace e2 : z.2 = t' • (S.C B.E).θ 3 (aux_sym_4062 1 *ᵥ _ + 0) := congrArg Prod.snd e2
    rw [aux_sym_2902.AuxStruct26.aux_sym_2493 aux_sym_5663, a3] at e1
    rw [aux_sym_5071] at e2
    refine ⟨p, n, ?_, aux_lem_29024 (aux_lem_1605 x _ three_pos dvd_rfl (aux_lem_4089 n) (aux_sym_2902.aux_sym_10111 aux_sym_9946 d2)) ⟨t', t1, e2⟩⟩
    rw [show z.1 = aux_sym_5630 (aux_sym_2832.aux_sym_176 𝒟.α u) w from funext e]
    exact aux_lem_31065 (aux_lem_7989 hN (aux_lem_7253 p1)) (aux_lem_29024 (aux_lem_1605 x _ m0 aux_sym_9946 n.2 d3) ⟨s', s1, e1⟩)
  · rintro ⟨p, n, ⟨s, s0, e1⟩, t, t0, e2⟩
    refine ⟨aux_sym_2832.co M p.1, (S.C B.E).θ M (B.aux_decl_311 p), s • (S.C B.D).θ M p.2, ⟨_, AuxNs6376.aux_mem_lem_2483 ((W _).2 ⟨p, n, rfl⟩), 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨_, aux_lem_4089 n, 1, s, one_ne_zero, s0, Prod.ext (one_smul _ _).symm (congrArg (s • (S.C B.D).θ M ·) (a3 _ _).symm)⟩,
      ⟨_, aux_lem_4089 n, 1, t, one_ne_zero, t0, Prod.ext (one_smul _ _).symm (e2.trans (congrArg (t • (S.C B.E).θ 3 ·) (aux_sym_5071 _).symm))⟩,
      fun i => (congrFun e1 i).trans (mul_left_comm _ _ _)⟩
theorem aux_sym_8784 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (l1 : finrankDef_40) (aux_sym_1573 : aux_sym_2832.auxDef_13305 8) (al : AuxNs5269.auxDef_11638 8)
    (fa : ∀ S, auxDef_37 S → ∀ g M, AuxNs893.AuxNs34 8 g M → ∀ i : aux_sym_6119 g M, Nonempty (aux_sym_4940 S i)) :
    aux_sym_10509 (fun F S => auxDef_566 F ∧ complexDef_620 F S) fun F S => auxDef_7493 F S ∧ auxDef_14276 F S := fun F S p h => by
  have aux_sym_8744 := p.aux_sym_8744.toAuxStruct114
  have L := aux_lem_20582 a x y aux_sym_1573 (fa S p.aux_sym_6827) aux_sym_8744 p.nm h.1 h.2
  refine ⟨fun g M lv i f R k => aux_sym_4729.K.P.aux_lem_13039 (L g M lv i f R k) (aux_le_lem_8743 aux_sym_8744 (n := 99) (by norm_num) R), fun g M lv i => ?_⟩
  replace lv : AuxNs893.AuxNs34 8 g M := lv.mono (Nat.le_succ 8) le_rfl
  obtain ⟨f⟩ := fa S p.aux_sym_6827 g M lv i
  obtain ⟨f, hf⟩ := aux_exists_lem_549 aux_sym_8744 p.nm a y y.conj l1 aux_sym_4729.K.AuxNs366.aux_sym_4696 aux_sym_1573 al lv f
  refine ⟨f, fun R k => ?_⟩
  obtain ⟨b, -, -, hM⟩ := AuxNs893.aux_sym_9622.aux_sym_7269 lv k.1.1
  have l := (aux_lt_lem_777 aux_sym_8744 R).le
  have c : Fintype.card f.aux_sym_251.κ ≤ F^[2] R := by
    refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin, Fintype.card_fin]))) (le_trans (aux_sym_4729.AuxNs4961.aux_sym_255 (j := 0) (b.trans l)
      (k.1.2.1.trans l) (p.nm.nm _ M R k.2.1 ⟨lv.1, aux_sym_862 lv, hM⟩).r) ((aux_le_lem_6523 (by decide) _).trans (aux_sym_8744.le _)))
  have u := aux_le_lem_8743 aux_sym_8744 (m := 2) (n := 99) (by norm_num) R
  refine ⟨c.trans u, aux_lem_27089 (hf R k) u, fun T _ => T.card_le_univ.trans (c.trans u), aux_sym_4729.K.P.aux_lem_13039 ?_ (aux_le_lem_8743 aux_sym_8744 (m := 9 + 42) (n := 99) (by norm_num) R)⟩
  rw [Function.iterate_add_apply]
  refine (congrArg (aux_sym_7604 _) (funext fun z => propext ⟨fun ⟨_, q, n, e, _⟩ => ⟨q, n, e⟩, fun ⟨q, n, e⟩ => ⟨_, q, n, e, 1, one_ne_zero, rfl⟩⟩)).mp
    (exists_of_complex_card_lem aux_sym_8744 (b.trans (aux_le_lem_8743 aux_sym_8744 (m := 0) (by norm_num) R)) (c.trans (aux_le_lem_8743 aux_sym_8744 (by norm_num) R)) ((Fintype.card_fin _).trans_le
      ((p.nm.nm _ 3 R k.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).r.trans (aux_le_lem_8743 aux_sym_8744 (m := 1) (by norm_num) R))) (L g M lv i f R k))
theorem aux_lem_25964 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) (l1 : finrankDef_40) (aux_sym_1573 : aux_sym_2832.auxDef_13305 8) (al : AuxNs5269.auxDef_11638 8)
    (fa : ∀ S, auxDef_37 S → ∀ g M, AuxNs893.AuxNs34 8 g M → ∀ i : aux_sym_6119 g M, Nonempty (aux_sym_4940 S i)) (pd : ∀ F, AuxStruct114 F → auxDef_566 F) : auxDef_1808 :=
  fun F S p h => aux_sym_8784 a x y l1 aux_sym_1573 al fa F S p ⟨pd F p.aux_sym_8744.toAuxStruct114, h⟩
end AuxNs5875.AuxNs5273
