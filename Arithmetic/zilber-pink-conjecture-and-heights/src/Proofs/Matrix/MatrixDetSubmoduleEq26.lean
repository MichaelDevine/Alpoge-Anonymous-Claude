import Proofs.Matrix.MatrixSubgroupComplex18

set_option autoImplicit false
namespace AuxNs383.Top
open Matrix AuxNs383.AuxNs4960 Set
open aux_sym_9078 hiding aux_sym_223 auxDef_14139 aux_decl_20 dim aux_sym_3781 auxDef_1201 auxDef_7149 auxDef_13087 aux_sym_4531 AuxNs5216 AuxNs2025 aux_sym_8435
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → aux_sym_3628 g → aux_sym_3628 g} {j : G → aux_sym_3628 g → ℂ} {w : ℕ}

open AuxNs383.aux_sym_5538

theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := by
  simpa [aux_sym_345] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem aux_eq_lem_2299 (hL2 : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  rw [(hL2 g).1, show aux_sym_345 ((1 : aux_sym_5458 g) : AuxNs196 g ℤ) = 1 by simp [aux_sym_345]]
  exact ((hL2 g).2.2.1 τ).1

theorem aux_sym_9938 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).1

theorem aux_eq_lem_2185 (hL2 : AuxNs459) (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  obtain ⟨hq, aux_sym_2720, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, aux_sym_2869]
  exact ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ (aux_sym_2720 δ).1

theorem aux_eq_lem_9749 (hL2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (-γ.1) τ = aux_sym_47 γ.1 τ := by
  obtain ⟨hq, aux_sym_2720, h1, hα⟩ := hL2 g
  have hm : (-1 : AuxNs196 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : aux_sym_345 (-γ.1) = -1 * aux_sym_345 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (aux_sym_2720 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem aux_eq_lem_227 (γ : AuxNs196 g ℤ) (τ : aux_sym_3628 g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

theorem aux_sym_3653 (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 (γ⁻¹).1 (aux_sym_47 γ.1 τ) = τ := by
  rw [← aux_eq_lem_2185 aux_sym_1247 _ _ h, inv_mul_cancel, aux_eq_lem_2299 aux_sym_1247]

structure aux_sym_4831 : Prop where
  l1 : AuxNs382
  aux_sym_1247 : AuxNs459
  aux_sym_3490 : aux_sym_1764
  aux_sym_9088 : AuxNs5361
  aux_sym_6849 : aux_sym_11004
  a2 : aux_sym_10
  aux_sym_3939 : compactDef_3
  alg : auxDef_11124
  t0 : auxDef_4846
  n1 : F.aux_sym_10678
  aux_sym_6544 : F.AuxNs197
  q : F.subgroupComplexDef_8
  zp : ∀ g, AuxNs1460 fun M => ∃ 𝒯, AuxNs5727 g M 𝒯 ∧ F.AuxStruct322 (aux_sym_5808 g) (complexDef_327 M) ∧
    F.auxDef_10868 (aux_sym_5808 g) (complexDef_327 M) (aux_sym_9078.AuxNs5216 (aux_sym_472 g M)) ∧ aux_sym_9078.auxDef_7149 (complexDef_327 M) (aux_sym_472 g M)

theorem aux_sym_4392 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (del : AuxNs2791) (d : aux_sym_2482 𝔥 a j w) :
    AuxNs1460 fun M => ∀ 𝒯, AuxNs5727 g M 𝒯 → ∃ G₀, AuxStruct23 𝔥 a j w G₀ M 𝒯 := by
  obtain ⟨τ₀, h₀⟩ := d.ne
  obtain ⟨M₀, m0, hd⟩ := del g 𝔥 τ₀ (aux_decl_282 l1 d h₀)
  obtain ⟨G₀, N, n1, aux_sym_6544, aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := d.arith
  refine ⟨M₀ * N, Nat.mul_pos m0 aux_sym_1186, fun M _ hM 𝒯 l => ⟨G₀, d, l, n1, aux_sym_6544, aux_sym_9071, fun δ hδ τ h h' => ?_⟩⟩
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := l
  obtain ⟨t, t1, t2⟩ : ∃ t : aux_sym_5458 g, AuxNs1940 (2 * M) t.1 1 ∧ ∀ σ ∈ aux_sym_5808 g, aux_sym_47 t.1 σ = aux_sym_47 δ.1 σ ∧
      (den t.1 σ).det ^ 2 = (den δ.1 σ).det ^ 2 := by
    rcases hB.aux_sym_6874 δ hδ with u | u
    · exact ⟨δ, u, fun _ _ => ⟨rfl, rfl⟩⟩
    refine ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun p q => ?_, fun σ v => ⟨aux_eq_lem_9749 aux_sym_1247 δ v, ?_⟩⟩
    · have e : (-δ.1 - 1) p q = -((δ.1 - -1) p q) := by
        simp only [Matrix.sub_apply, Matrix.neg_apply]
        ring
      exact e.symm ▸ dvd_neg.2 (u p q)
    · show (den (-δ.1) σ).det ^ 2 = _
      rw [aux_eq_lem_227, det_neg, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have aux_sym_3308 : ∀ n : ℕ, n ∣ M₀ * N → AuxNs1940 n t.1 1 := fun n u p q =>
    (Int.natCast_dvd_natCast.2 ((u.trans hM).mul_left 2)).trans (t1 p q)
  obtain ⟨γ, u, v⟩ := aux_sym_9878 t (aux_sym_3308 N (dvd_mul_left _ _)) (hd t (aux_sym_3308 M₀ (dvd_mul_right _ _)) τ h ((t2 τ h.1).1.symm ▸ h'))
  exact ⟨γ, u, fun σ x => ⟨(v σ x).1.trans (t2 σ x.1).1, by
    rw [(v σ x).2, ← pow_mul, mul_comm w, pow_mul, (t2 σ x.1).2, ← pow_mul]⟩⟩

theorem eq_of_subgroup_lem_17 (d : aux_sym_2482 𝔥 a j w) {Λ : Subgroup G} (aux_sym_4494 : Λ.FiniteIndex) {W : Set (aux_sym_3628 g)} (h : W ⊆ aux_sym_108 𝔥)
    (hW : ∀ s ∈ Λ, ∀ τ ∈ W, a s τ ∈ W) (Γ : Subgroup G) : {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite := by
  refine (finite_range fun q : G ⧸ Λ => a q.out '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  refine ⟨(γ : G ⧸ Λ), ?_⟩
  simp only [hs]
  exact Subset.antisymm (fun _ ⟨τ, u, e⟩ => ⟨_, hW s s.2 τ u, (aux_lem_16729 d γ s (h u)).symm.trans e⟩) fun _ ⟨τ, u, e⟩ =>
    ⟨_, hW _ (Λ.inv_mem s.2) τ u, (aux_lem_16729 d _ _ (h u)).symm.trans (by rw [mul_inv_cancel_right, e])⟩

theorem aux_eq_lem_3367 (d : aux_sym_2482 𝔥 a j w) (Γ : Subgroup G) {W : Set (aux_sym_3628 g)} (h : W ⊆ aux_sym_108 𝔥) :
    aux_decl_279 a ⊤ (aux_decl_279 a Γ W) = aux_decl_279 a ⊤ W :=
  Subset.antisymm (fun _ ⟨γ, _, _, ⟨δ, _, τ, u, e⟩, e'⟩ => ⟨γ * δ, trivial, τ, u, by rw [aux_lem_16729 d _ _ (h u), ← e, e']⟩)
    fun _ ⟨γ, _, τ, u, e⟩ => ⟨γ, trivial, τ, ⟨1, Γ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩

theorem aux_lem_11839 {𝔨 h_step_22272 : Lie g} (h : 𝔨 ≤ h_step_22272) : aux_sym_108 𝔨 ⊆ aux_sym_108 h_step_22272 := fun _ ⟨u, Y, v, x⟩ =>
  ⟨u, Y, Submodule.span_mono (image_mono h) v, x⟩

theorem aux_lem_29753 (o : aux_sym_4831) : auxDef_6280 := by
  intro del aux_sym_772 aux_sym_2804 cl dom res g 𝔥 G _ a j w d τ hτ Y hY
  have aux_sym_1247 := o.aux_sym_1247
  obtain ⟨M, m0, hM⟩ := (o.zp g).aux_decl_400 (aux_sym_4392 o.l1 aux_sym_1247 del d)
  obtain ⟨⟨𝒯, l, hN, hS, hO⟩, hs⟩ := hM M m0 dvd_rfl
  obtain ⟨G₀, st⟩ := hs 𝒯 l
  obtain ⟨-, aux_sym_9307, -, -, mv, inv, -⟩ := o.a2 g M 𝒯 l
  obtain ⟨aux_sym_10648, aux_sym_1682, -⟩ := (o.aux_sym_9088 g τ).2.1 𝔥 (aux_decl_282 o.l1 d hτ)
  obtain ⟨Λ, aux_sym_4494, hΛ, -⟩ := aux_sym_772 g 𝔥 G a j w G₀ M 𝒯 st
  replace cl := cl g 𝔥 G a j w G₀ M 𝒯 st
  have alg := (o.alg g M 𝒯 l).1
  have aux_sym_4919 : ∀ E : Set (aux_sym_3628 g), E ⊆ aux_sym_1032 (aux_sym_472 g M) E := fun E x u => ⟨1, one_mem _, x, u, (aux_eq_lem_2299 aux_sym_1247 x).symm⟩
  have om : ∀ E ⊆ aux_sym_108 𝔥, aux_sym_1032 (aux_sym_472 g M) E ⊆ aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥) := fun E h _ ⟨s, u, x, v, e⟩ => ⟨s, u, x, h v, e⟩
  have h_step_2333 : aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥) ⊆ aux_sym_5808 g := fun _ ⟨s, _, x, v, e⟩ => e ▸ aux_sym_9938 aux_sym_1247 s v.1
  obtain ⟨r1, r2, aux_sym_1252, aux_sym_8663, aux_sym_1726⟩ := res _ (aux_sym_5808 g) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔥)) (aux_sym_108 𝔥) (complexDef_327 M) _ hN hS
    ⟨𝔥, d.ne, rfl⟩ (aux_sym_4919 _) fun Z Z' z z' u v x hx => by
      obtain ⟨s, s1, y, aux_sym_2778, rfl⟩ := u hx
      exact (inv Z' z').subset ⟨s, s1, y, v ⟨(inv Z z).subset ⟨s⁻¹, inv_mem s1, _, hx, (aux_sym_3653 aux_sym_1247 s aux_sym_2778.1).symm⟩, aux_sym_2778⟩, rfl⟩
  have ci : ∀ W, aux_sym_223 (aux_sym_108 𝔥) (complexDef_327 M) W ↔ ∃ Z, aux_sym_9078.aux_sym_223 (complexDef_327 M) Z ∧ W = Z ∩ aux_sym_108 𝔥 := fun W =>
    ⟨fun ⟨T, t, e⟩ => ⟨_, ⟨T, t, rfl⟩, e.trans (Set.ext fun x => ⟨fun u => ⟨⟨u.1.1, u.2⟩, u.1⟩, fun u => ⟨u.2, u.1.2⟩⟩)⟩,
      fun ⟨Z, ⟨T, t, e⟩, e'⟩ => ⟨T, t, e'.trans (Set.ext fun x => ⟨fun u => ⟨u.2, (e.subset u.1).2⟩,
        fun u => ⟨e.superset ⟨u.1.1, u.2⟩, u.1⟩⟩)⟩⟩
  have aux_sym_4418 : ∀ γ δ, aux_sym_96 𝔥 a j w γ δ → ∀ Z ⊆ aux_sym_5808 g, a γ '' (Z ∩ aux_sym_108 𝔥) = aux_sym_47 δ.1 '' Z ∩ aux_sym_108 𝔥 := fun γ δ r Z z =>
    Subset.antisymm (fun _ ⟨x, u, e⟩ => ⟨⟨x, u.1, (r x u.2).1.symm.trans e⟩, e ▸ aux_sym_2764 d γ u.2⟩) fun y ⟨⟨x, u, e⟩, v⟩ => by
      have m := aux_sym_2764 d γ⁻¹ v
      have e' : a γ⁻¹ y = x := by
        rw [← aux_sym_3653 aux_sym_1247 δ m.1, ← (r _ m).1, aux_eq_lem_10896 d γ v, ← e, aux_sym_3653 aux_sym_1247 δ (z u)]
      exact ⟨_, ⟨e'.symm ▸ u, m⟩, aux_eq_lem_10896 d γ v⟩
  have key : ∀ E ⊆ aux_sym_108 𝔥, aux_decl_279 a G₀ (aux_sym_1032 (aux_sym_472 g M) E ∩ aux_sym_108 𝔥) = aux_decl_279 a G₀ E := fun E h =>
    Subset.antisymm (fun _ ⟨γ, u, _, ⟨⟨s, s1, x, v, e⟩, m⟩, e'⟩ => by
      obtain ⟨γ', aux_sym_2778, y2⟩ := st.sep s s1 x (h v) (e ▸ m)
      exact ⟨γ * γ', mul_mem u aux_sym_2778, x, v, by rw [aux_lem_16729 d _ _ (h v), (y2 x (h v)).1, ← e, e']⟩)
      fun _ ⟨γ, u, x, v, e⟩ => ⟨γ, u, x, ⟨aux_sym_4919 E v, h v⟩, e⟩
  have ac := fun (Γ : Subgroup G) x hx => And.intro (d.mul x hx).1 fun γ (_ : γ ∈ Γ) =>
    And.intro (aux_sym_2764 d γ hx) fun δ (_ : δ ∈ Γ) => aux_lem_16729 d δ γ hx
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := o.q _ G a G₀ (aux_sym_108 𝔥) (complexDef_327 M) (aux_sym_4531 𝔥 a j w G₀) _ (AuxNs5216 𝔥 a G₀) r1 (ac _)
    (fun W h => by
      obtain ⟨Z, z, rfl⟩ := (ci W).1 h
      refine ⟨eq_of_subgroup_lem_17 d aux_sym_4494 inter_subset_right (fun s u x v => ⟨?_, aux_sym_2764 d s v.2⟩) _, fun γ u => ?_⟩
      · obtain ⟨δ, aux_sym_2778, y2⟩ := hΛ s u
        exact (inv Z z).subset ⟨δ, aux_sym_2778, x, v.1, y2 x v.2⟩
      · obtain ⟨δ, r⟩ := st.rep γ u
        exact (ci _).2 ⟨_, mv δ Z z, aux_sym_4418 γ δ r Z (aux_iff_lem_658.1 z).1⟩)
    (cl G₀ le_rfl) (by
      rintro _ ⟨T, t1, t2, rfl⟩ γ u
      obtain ⟨δ, r⟩ := st.rep γ u
      refine ⟨_, (o.t0 g M 𝒯 l).2.1 T t1 δ, ?_, aux_sym_4418 γ δ r T (t2.trans h_step_2333)⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨s, s1, y, aux_sym_2778, rfl⟩ := t2 hx
      exact ⟨_, aux_sym_9307.conj_mem s s1 δ, _, aux_sym_2764 d γ aux_sym_2778, by
        rw [(r y aux_sym_2778).1, ← aux_eq_lem_2185 aux_sym_1247 _ _ aux_sym_2778.1, ← aux_eq_lem_2185 aux_sym_1247 _ _ aux_sym_2778.1, inv_mul_cancel_right]⟩)
    (fun S' => ⟨fun ⟨𝔨, aux_sym_5336, aux_sym_5555, e⟩ => ⟨_, ⟨aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 𝔨), ⟨𝔨, aux_sym_5555, rfl⟩, om _ (aux_lem_11839 aux_sym_5336), rfl⟩,
      e.trans (key _ (aux_lem_11839 aux_sym_5336)).symm⟩, by
      rintro ⟨_, ⟨T, t1, t2, rfl⟩, rfl⟩
      obtain ⟨𝔨, x, aux_sym_5336, rfl⟩ := ((o.t0 g M 𝒯 l).1 T).1 t1
      obtain ⟨s, s1, s2⟩ := ((o.aux_sym_3939 g 𝔥 τ aux_sym_10648).2 (aux_sym_472 g M)).2 𝔨 x ((o.aux_sym_9088 g x).2.1 𝔨 aux_sym_5336).1 (aux_sym_1682 ▸ (aux_sym_4919 _).trans t2)
      obtain ⟨c1, -, c2⟩ := o.aux_sym_6849 g _ ((aux_sym_1247 g).2.1 s⁻¹).1
      obtain ⟨h_step_22272, c⟩ := c1 𝔨
      obtain ⟨-, -, aux_sym_8407, aux_sym_6691, -⟩ := (c2 𝔨 h_step_22272 c).2.2 x aux_sym_5336.1
      obtain ⟨-, aux_sym_5404, -, aux_sym_9087, -⟩ := (o.aux_sym_9088 g _).2.1 h_step_22272 (aux_sym_8407 aux_sym_5336)
      rw [← aux_sym_5404, ← funext ((aux_sym_1247 g).1 (s⁻¹).1)] at aux_sym_6691
      rw [← aux_sym_1682] at s2
      have aux_sym_7089 : aux_sym_108 h_step_22272 ⊆ aux_sym_108 𝔥 := fun y u => by
        obtain ⟨z, aux_sym_7014, rfl⟩ := aux_sym_6691.superset u
        obtain ⟨z', aux_sym_619, rfl⟩ := s2 aux_sym_7014
        rwa [aux_sym_3653 aux_sym_1247 s aux_sym_619.1]
      have aux_sym_4226 : aux_sym_108 (h_step_22272 ⊓ 𝔥) = aux_sym_108 h_step_22272 := (aux_lem_11839 inf_le_left).antisymm fun y u => by
        obtain ⟨m1, aux_sym_1112⟩ := (o.aux_sym_3490 g).2.2.2.2 y u.1
        exact aux_lem_11839 (le_inf (aux_sym_1112 _ ((aux_sym_9087 y).1 u).2.2) (aux_sym_1112 _ (aux_decl_282 o.l1 d (aux_sym_7089 u)).2.2))
          ((((o.aux_sym_9088 g y).2.1 _ m1).2.2.2.1 y).2 m1)
      have aux_sym_3940 : aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔨 x) = aux_sym_1032 (aux_sym_472 g M) (aux_sym_108 h_step_22272) := Subset.antisymm
        (fun _ ⟨t, t1, y, aux_sym_2778, e⟩ => ⟨t * s, mul_mem t1 s1, _, aux_sym_6691.subset ⟨y, aux_sym_2778, rfl⟩, by
          rw [← aux_eq_lem_2185 aux_sym_1247 _ _ aux_sym_2778.1, mul_inv_cancel_right, e]⟩) fun _ ⟨t, t1, y, aux_sym_2778, e⟩ => by
          obtain ⟨z, aux_sym_7014, rfl⟩ := aux_sym_6691.superset aux_sym_2778
          exact ⟨t * s⁻¹, mul_mem t1 (inv_mem s1), z, aux_sym_7014, e.trans (aux_eq_lem_2185 aux_sym_1247 _ _ aux_sym_7014.1).symm⟩
      exact ⟨h_step_22272 ⊓ 𝔥, inf_le_right, aux_sym_4226.symm ▸ ⟨_, (aux_sym_9087 _).2 (aux_sym_8407 aux_sym_5336)⟩, by rw [aux_sym_4226, aux_sym_3940]; exact key _ aux_sym_7089⟩⟩) aux_sym_8663
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := o.q _ G a ⊤ (aux_sym_108 𝔥) (aux_sym_4531 𝔥 a j w G₀) (aux_sym_4531 𝔥 a j w ⊤) _ (AuxNs5216 𝔥 a ⊤) p1 (ac _)
    (fun W h => by
      obtain ⟨h1, h2⟩ := aux_iff_lem_658.1 h
      refine ⟨eq_of_subgroup_lem_17 d st.fin h1 ((aux_lem_24490 d h1).1 ((cl G₀ le_rfl W).1 h).2) _, fun γ _ => aux_iff_lem_658.2
        ⟨fun _ ⟨x, u, e⟩ => e ▸ aux_sym_2764 d γ (h1 u), fun x u n => ?_⟩⟩
      obtain ⟨f, f1, f2, aux_sym_2616⟩ := h2 _ (aux_sym_2764 d γ⁻¹ u) fun v => n ⟨_, v, aux_eq_lem_10896 d γ u⟩
      obtain ⟨f', v1, v2⟩ := (aux_sym_2804 g 𝔥 G a j w d G₀ f f1).1 st.aux_sym_9307 γ⁻¹
      refine ⟨f', v1, mt (v2 x u).1 f2, ?_⟩
      rintro _ ⟨y, aux_sym_2778, rfl⟩
      rw [v2 _ (aux_sym_2764 d γ (h1 aux_sym_2778)), aux_lem_19507 d γ (h1 aux_sym_2778)]
      exact aux_sym_2616 y aux_sym_2778)
    (fun W => (cl ⊤ le_top W).trans (and_congr_left fun e => ⟨fun h => (cl G₀ le_rfl W).2 ⟨h,
      (aux_lem_24490 d (aux_iff_lem_658.1 h).1).2 fun γ _ => (aux_lem_24490 d (aux_iff_lem_658.1 h).1).1 e γ trivial⟩,
        fun h => ((cl G₀ le_rfl W).1 h).1⟩))
    (by
      rintro _ ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩ γ -
      obtain ⟨h_step_22272, aux_sym_8407, aux_sym_6691⟩ := dom g 𝔥 G a j w d γ 𝔨 aux_sym_5336
      refine ⟨h_step_22272, aux_sym_8407, aux_sym_6691 ▸ aux_sym_5555.image _, ?_⟩
      rw [← aux_sym_6691]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
        exact ⟨_, st.aux_sym_9307.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by
          rw [← aux_lem_16729 d _ _ (aux_lem_11839 aux_sym_5336 u), ← aux_lem_16729 d _ _ (aux_lem_11839 aux_sym_5336 u), inv_mul_cancel_right]⟩
      · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, st.aux_sym_9307.conj_mem' s s1 γ, x, u, rfl⟩, by
          rw [← aux_lem_16729 d _ _ (aux_lem_11839 aux_sym_5336 u), ← aux_lem_16729 d _ _ (aux_lem_11839 aux_sym_5336 u), ← mul_assoc, mul_inv_cancel_left]⟩)
    (fun S' => ⟨fun ⟨𝔨, aux_sym_5336, aux_sym_5555, e⟩ => ⟨_, ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩, e.trans (aux_eq_lem_3367 d G₀ (aux_lem_11839 aux_sym_5336)).symm⟩, by
      rintro ⟨_, ⟨𝔨, aux_sym_5336, aux_sym_5555, rfl⟩, rfl⟩
      exact ⟨𝔨, aux_sym_5336, aux_sym_5555, aux_eq_lem_3367 d G₀ (aux_lem_11839 aux_sym_5336)⟩⟩) aux_sym_2364
  have hu : ∀ W, aux_decl_443 (fun p q => ∃ γ, q = a γ p) W = aux_decl_279 a ⊤ W := fun W => Set.ext fun _ =>
    ⟨fun ⟨x, u, γ, e⟩ => ⟨γ, trivial, x, u, e⟩, fun ⟨γ, _, x, u, e⟩ => ⟨x, u, γ, e⟩⟩
  have op := aux_sym_4065 (aux_sym_7726 (aux_sym_1726 hO))
  refine ⟨⟨fun x hx => ?_, fun W h => (hu W).trans ((cl ⊤ le_top W).1 h).2, aux_sym_9620.1, ?_, aux_sym_9620.2⟩, op, o.aux_sym_6544 _ _ _ _ aux_sym_1323 aux_sym_9620 op⟩
  · obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (o.aux_sym_9088 g x).2.2.2 hx.1
    have b := (alg ⊥ x aux_sym_8407).1
    have s := singleton_subset_iff.2 hx
    rw [aux_sym_6691] at b
    rw [hu, ← aux_eq_lem_3367 d G₀ s, ← key _ s]
    exact aux_sym_1492 _ (p2 _ (r2 _ b (om _ s)))
  · obtain ⟨aux_sym_8407, aux_sym_6691⟩ := alg 𝔥 τ aux_sym_10648
    rw [← aux_sym_1682] at aux_sym_8407 aux_sym_6691
    have b := ((o.n1 _ _ _ hN).2.2.2.2 _ aux_sym_8407).1
    obtain rfl := (((o.l1 g).1 τ hτ.1).2.2.2.2 Y).1 hY
    rw [show F.dim (aux_sym_5808 g) (complexDef_327 M) _ = _ from aux_sym_6691] at b
    rw [show aux_decl_20 _ _ _ = _ from (aux_sym_4257.trans aux_sym_838).trans aux_sym_1252]
    exact b

end AuxNs383.Top
