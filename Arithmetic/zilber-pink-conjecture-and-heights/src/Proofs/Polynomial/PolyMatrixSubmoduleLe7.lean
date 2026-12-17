import Proofs.Polynomial.PolyMatrixSubmodule15
import Proofs.Matrix.MatrixLinearMapPrime

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A.K
open Matrix aux_sym_6671.L Module Polynomial
open aux_sym_6671.aux_sym_2639 (aux_sym_6650 wt aux_decl_371 aux_sym_9307 AuxNs3201 aux_sym_2728 AuxNs85 auxDef_7431 linearMapDef_126)
open Algebra (adjoin)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] [CharZero K] {A M N : aux_sym_5046 n K} {V W I h_step_11544 : aux_sym_6650 n K} {a b c s h u v w x y z : aux_sym_3583 n K}
  {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L)
theorem lift (G : ℤ → aux_sym_6650 n K) {l : ℤ} (e : ∀ k, l ≤ k → G k ≤ ⊥) (f : ∀ k, ∀ v ∈ G k, ad L K h *ᵥ v - (k : K) • v ∈ G (k + 1)) (k : ℤ) :
    G k ≤ aux_sym_11009 L h (k ≤ ·) := by
  obtain t | t := le_total l k
  · exact (e k t).trans bot_le
  induction k, t using Int.le_induction_down with
  | base => exact (e l le_rfl).trans bot_le
  | pred k _ ih =>
    intro v m
    obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_lem_12049 ((aux_sym_11009 L h (k - 1 ≤ ·)).map (aux_sym_8534 L h - ((k - 1 : ℤ) : K) • .id)) (fun i t w g =>
      ⟨((i : K) - (k - 1 : ℤ))⁻¹ • w, Submodule.smul_mem _ _ (aux_mem_lem_1143 (by omega) g), by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show aux_sym_8534 L h w = _ from g, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))]⟩)
      (ih (by simpa only [sub_add_cancel] using f _ v m))
    replace aux_sym_2416 : ad L K h *ᵥ w - ((k - 1 : ℤ) : K) • w = _ := aux_sym_2416
    rw [← sub_add_cancel v w]
    exact add_mem (aux_mem_lem_1143 le_rfl (by rw [mulVec_sub]; linear_combination (norm := module) -aux_sym_2416)) aux_sym_3055
omit [CharZero K] in
theorem aux_sym_302 {k : ℤ} (m : v ∈ aux_sym_11009 L h (k ≤ ·)) : ad L K h *ᵥ v - (k : K) • v ∈ aux_sym_11009 L h (k + 1 ≤ ·) :=
  aux_lem_12049 ((aux_sym_11009 L h (k + 1 ≤ ·)).comap (aux_sym_8534 L h - (k : K) • LinearMap.id (R := K) (M := aux_sym_3583 n K))) (fun i t w g => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show aux_sym_8534 L h w = _ from g, ← sub_smul]
    obtain rfl | t := t.eq_or_lt
    exacts [by rw [sub_self, zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (aux_mem_lem_1143 t g)]) m
variable (L h) in
theorem aux_sym_1104 : ∃ π ∈ adjoin K {ad L K h}, (∀ x ∈ aux_sym_11009 L h (0 ≤ ·), ad L K h *ᵥ π *ᵥ x = 0 ∧ x - π *ᵥ x ∈ aux_sym_11009 L h (· > 0)) ∧
    ∀ x y, ad L K h *ᵥ y = 0 → x - y ∈ aux_sym_11009 L h (· > 0) → π *ᵥ x = y := by
  obtain ⟨π, p1, p2⟩ := aux_sym_3763 L h (· = 0)
  refine ⟨π, p1, fun x m => ⟨aux_eq_zero_lem_160 (fun _ => And.right) (p2 _ x m).1, aux_lem_11039 (fun i t => by omega) (p2 _ x m).2⟩, fun x y e m => ?_⟩
  rw [← sub_add_cancel x y, mulVec_add, show π *ᵥ (x - y) = 0 from aux_lem_12049 ⊥ (fun i t => by omega) (p2 _ _ m).1, zero_add]
  exact (sub_eq_zero.1 (aux_lem_12049 ⊥ (fun i t => by omega) (p2 (· = 0) y (aux_lem_21308 rfl e)).2)).symm
include aux_sym_5952
theorem aux_eq_zero_lem_650 (i : AuxNs176 L I) (d : aux_sym_235 (ad L K a)) (aux_sym_9440 : a ∈ I) (f : aux_decl_371 L h = ⊤) (m : a ∈ aux_sym_11009 L h (0 ≤ ·)) : ∃ h' ∈ I, aux_decl_371 L h' = ⊤ ∧
    ad L K h' *ᵥ a = 0 ∧ ∀ k, aux_sym_11009 L h (k ≤ ·) ⊓ I ≤ aux_sym_11009 L h' (k ≤ ·) := by
  obtain ⟨M, m1, aux_sym_1112⟩ := d.aux_sym_9828
  have u : M *ᵥ ad L K a *ᵥ h ∈ aux_sym_11009 L h (1 ≤ ·) := aux_sym_472 m1 (fun v => aux_mem_lem_2776 (fun i j s t => by omega) m) _ (by
    rw [aux_eq_lem_10312]; simpa using aux_sym_302 m)
  obtain ⟨h', h1, h2⟩ := aux_eq_zero_lem_742 aux_sym_5952 i (h - M *ᵥ ad L K a *ᵥ h)
  have e : ∀ w ∈ I, ad L K h' *ᵥ w = ad L K (h - M *ᵥ ad L K a *ᵥ h) *ᵥ w := fun w t => by
    rw [eq_comm, ← sub_eq_zero, ← sub_mulVec, ← aux_sym_6328, (h2 w t).2]
  obtain ⟨l, g⟩ := aux_lem_21075 (ad L K h).mulVecLin
  have k := lift (L := L) (h := h') (fun k => aux_sym_11009 L h (k ≤ ·) ⊓ I) (l := l) (fun k t => inf_le_left.trans
    (iSup₂_le fun j s => (g j (by omega)).le)) fun k v t => ⟨by
      rw [e v t.2, aux_sym_6328, sub_mulVec, sub_right_comm]
      exact sub_mem (aux_sym_302 t.1) (aux_mem_lem_2776 (fun i j s t => by omega) u t.1), sub_mem (i _ v t.2) (I.smul_mem _ t.2)⟩
  refine ⟨h', h1, Submodule.eq_top_iff'.2 fun v => aux_lem_1662.2 ?_, (e a aux_sym_9440).trans (aux_eq_zero_lem_1820 (aux_sym_1112 h).1), k⟩
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_eq_zero_lem_742 aux_sym_5952 i v
  rw [← sub_add_cancel v w]
  exact add_mem (aux_lem_21308 trivial (aux_eq_zero_lem_1820 (aux_sym_2416 h' h1).2)) (aux_lem_11039 (fun _ _ => trivial) (k (-l) ⟨aux_lem_12049 _ (fun j _ x s =>
    (le_or_gt (-l : ℤ) j).elim (fun t => aux_mem_lem_1143 t s) fun t => (g j (by omega)).le.trans bot_le (End.mem_eigenspace_iff.2 s))
    (aux_mem_lem_1527 f w), aux_sym_3055⟩))
omit aux_sym_5952
theorem aux_sym_10719 : auxDef_7431 := by
  rintro n L K _ _ _ I ⟨J, aux_sym_5952⟩ hI h_step_11544 lt a aux_sym_9440 s - sp aux_sym_4537
  have i := aux_iff_lem_1809.1 hI.prop.2
  have d := aux_lem_7463 sp
  have aux_sym_10535 := aux_lem_26208 aux_sym_5952 i d lt.le aux_sym_9440 aux_sym_4537 (s a aux_sym_9440)
  have ta : ∀ t ∈ aux_sym_3296 L I a, ad L K a *ᵥ t = 0 := fun s m => aux_eq_zero_lem_1820 (aux_eq_zero_lem_175 aux_sym_5952 m.2 (aux_sym_6513 a))
  have aux_sym_8407 : ∀ x ∈ h_step_11544 ⊔ aux_sym_3296 L I a, ∀ y ∈ h_step_11544 ⊔ aux_sym_3296 L I a, ad L K x *ᵥ y ∈ h_step_11544 := fun x e' y f' => by
    obtain ⟨x, e, t, g, rfl⟩ := Submodule.mem_sup.1 e'
    obtain ⟨y, f, u, k, rfl⟩ := Submodule.mem_sup.1 f'
    rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_eq_zero_lem_175 aux_sym_5952 g.2 (ta u k), add_zero, aux_eq_lem_10312 x u]
    exact add_mem (add_mem (s x e y f) (neg_mem (aux_sym_472 k.2 (s a aux_sym_9440) x e))) (aux_sym_472 g.2 (s a aux_sym_9440) y f)
  have l1 : h_step_11544 ≤ h_step_11544 ⊔ aux_sym_3296 L I a := le_sup_left
  have aux_sym_1247 : aux_sym_3296 L I a ≤ h_step_11544 ⊔ aux_sym_3296 L I a := le_sup_right
  have aux_sym_2187 : h_step_11544 ⊔ aux_sym_3296 L I a ≤ I := sup_le lt.le inf_le_left
  have aux_sym_3490 : h_step_11544 ⊔ aux_sym_3296 L I a = h_step_11544 ⊔ Submodule.span K (aux_sym_2728 L I a) := congrArg _ (Submodule.span_eq (aux_sym_3296 L I a)).symm
  generalize h_step_11544 ⊔ aux_sym_3296 L I a = H at aux_sym_10535 aux_sym_8407 l1 aux_sym_1247 aux_sym_2187 aux_sym_3490
  have aux_sym_6691 := fun x e y f => l1 (aux_sym_8407 x e y f)
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := K) aux_sym_5952
  replace aux_sym_9003 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, aux_sym_5781 L x z = 0 := aux_sym_9003
  have aux_sym_10648 : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ∀ x ∈ H ⊓ o H, ad L K w *ᵥ x ∈ H ⊓ o H := fun w e x f =>
    ⟨e x f.1, (aux_sym_9003 _ _).2 fun y g => neg_eq_zero.1 ((aux_eq_lem_1869 w y x).symm.trans ((aux_sym_9003 _ x).1 f.2 _ (e y g)))⟩
  obtain ⟨M, m1, aux_sym_1112⟩ := d.aux_sym_9828
  have aux_sym_442 := fun x e => aux_sym_472 m1 (aux_sym_6691 a (l1 aux_sym_9440)) x e
  have aux_sym_1372 := fun x e => aux_sym_472 m1 (aux_sym_10648 a (aux_sym_6691 a (l1 aux_sym_9440))) x e
  have nz : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ad L K a *ᵥ w = 0 → ∀ x ∈ H ⊓ o H ⊓ LinearMap.ker (aux_sym_8534 L a),
      ad L K w *ᵥ x ∈ H ⊓ o H ⊓ LinearMap.ker (aux_sym_8534 L a) := fun w e f x g => ⟨aux_sym_10648 w e x g.1, show ad L K a *ᵥ ad L K w *ᵥ x = 0 by
    rw [aux_sym_211, f, show ad L K a *ᵥ x = 0 from g.2, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]⟩
  obtain ⟨h₀, h1, h2, h3⟩ := aux_lem_27292 aux_sym_5952 (V := H ⊓ o H) (fun x e => aux_sym_10648 x (aux_sym_6691 x e.1)) fun z e => aux_lem_23781 aux_sym_5952 (aux_sym_6691 z e.1) fun w f => by
    have aux_sym_7481 : ad L K a *ᵥ w ∈ H := by rw [aux_eq_lem_10312]; exact neg_mem (f a (l1 aux_sym_9440))
    have z0 := sub_mem e (aux_sym_1372 _ (aux_sym_10648 a (aux_sym_6691 a (l1 aux_sym_9440)) z e))
    have := aux_sym_2886 (V := H ⊓ o H ⊓ LinearMap.ker (aux_sym_8534 L a)) (fun x g => nz x (aux_sym_6691 x g.1.1) g.2) (fun x g => by
      obtain ⟨t, t1, t2, aux_sym_9222⟩ := aux_sym_10535 x g.1.1 g.2
      rwa [aux_eq_zero_lem_1994 aux_sym_5952 i d t1 fun u k => by simpa [aux_eq_lem_6943 t, (aux_sym_9003 _ x).1 g.1.2 u (aux_sym_1247 k)] using aux_sym_9222 u (aux_sym_1247 k), sub_zero] at t2)
      (nz _ (fun x g => by rw [aux_sym_6328, sub_mulVec]; exact sub_mem (f x g) (aux_sym_6691 _ (aux_sym_442 _ aux_sym_7481) x g)) (aux_sym_1112 w).1) ⟨z0, (aux_sym_1112 z).1⟩
    rw [map_sub (aux_sym_5781 L), LinearMap.sub_apply, (aux_sym_9003 _ _).1 z0.2 _ (aux_sym_442 _ aux_sym_7481), sub_zero, map_sub, (aux_sym_1112 z).2, sub_eq_add_neg, ← aux_eq_lem_1869,
      (aux_sym_9003 _ _).1 (aux_sym_1372 z e).2 _ aux_sym_7481, add_zero] at this
    exact this
  obtain ⟨h, g1, g2, aux_sym_8244, aux_sym_10718⟩ := aux_eq_zero_lem_650 aux_sym_5952 i d (lt.le aux_sym_9440) h1 (h3 a (aux_sym_10648 a (aux_sym_6691 a (l1 aux_sym_9440))))
  have hg : ∀ x ∈ H, x ∈ aux_sym_11009 L h (0 ≤ ·) := fun x e => aux_sym_10718 0 ⟨h3 x (aux_sym_10648 x (aux_sym_6691 x e)), aux_sym_2187 e⟩
  have aux_sym_5923 : ∀ x ∈ H ⊓ o H, x ∈ aux_sym_11009 L h (· > 0) := fun x e => aux_sym_10718 1 ⟨h2 e, aux_sym_2187 e.1⟩
  obtain ⟨π, p1, p2, aux_sym_838⟩ := aux_sym_1104 L h
  have aux_sym_2364 := fun x e => p2 x (hg x e)
  have aux_sym_7726 : ∀ x ∈ H, π *ᵥ x ∈ aux_sym_11009 L h (0 ≤ ·) := fun x e => aux_lem_21308 le_rfl (aux_sym_2364 x e).1
  have aux_sym_5344 : ∀ t ∈ aux_sym_3296 L I a, ad L K h *ᵥ t = 0 := fun t e => aux_eq_zero_lem_1820 (aux_eq_zero_lem_175 aux_sym_5952 e.2 (aux_eq_zero_lem_1820 aux_sym_8244))
  refine ⟨h, H.map π.mulVecLin, ⟨g1, g2, ?_, fun e => lt.not_ge fun x f => (aux_sym_6212 h_step_11544).le ((aux_sym_9003 _ x).2 fun z g => ?_), ?_⟩,
    ⟨fun x e => Submodule.mem_sup.2 ⟨_, ⟨x, l1 e, rfl⟩, _, (aux_sym_2364 x (l1 e)).2, add_sub_cancel _ _⟩, ?_⟩, ?_, sp,
    fun b => ⟨fun e => ⟨⟨b, aux_sym_1247 e, aux_sym_838 b b (aux_sym_5344 b e) (by rw [sub_self]; exact zero_mem _)⟩, ta b e⟩, ?_⟩,
    fun t e => aux_mem_lem_1210 aux_sym_5952 (d.aux_decl_157 e.2) fun u f g => Submodule.subset_span ⟨⟨aux_sym_2251 aux_sym_5952 i e.1 f, aux_mem_lem_1535 e.2 f⟩, g⟩⟩
  · rintro _ ⟨x, e, rfl⟩
    exact ⟨aux_sym_472 p1 (i h) x (aux_sym_2187 e), End.mem_eigenspace_iff.2 ((aux_sym_2364 x e).1.trans (by simp))⟩
  · have ih : ∀ y ∈ I, y ∈ H := fun y k₀ => by
      obtain ⟨y, k, rfl⟩ := e.ge k₀
      obtain ⟨w, k', t⟩ := e.ge (aux_sym_2187 k)
      rwa [mulVecLin_apply, aux_sym_838 y y (by rw [← t]; exact (aux_sym_2364 w k').1) (by rw [sub_self]; exact zero_mem _)]
    obtain ⟨u, u1, aux_sym_8753⟩ := aux_eq_zero_lem_742 aux_sym_5952 i z
    obtain rfl := aux_eq_zero_lem_487 aux_sym_5952 i u1 fun y k => aux_eq_zero_lem_1820 (aux_eq_zero_lem_1495 aux_sym_5952 i _ (i y u u1) fun w t => by
      have := (aux_sym_8753 _ (i y w t)).1
      rwa [map_sub, LinearMap.sub_apply, aux_eq_lem_6943, (aux_sym_9003 _ z).1 g _ (aux_sym_8407 y (ih y k) w (ih w t)), zero_sub, ← aux_eq_lem_1869] at this)
    simpa using (aux_sym_8753 x f).1
  · rintro _ ⟨x, e, rfl⟩ _ ⟨y, f, rfl⟩
    refine ⟨_, aux_sym_6691 x e y f, aux_sym_838 _ (ad L K (π *ᵥ x) *ᵥ π *ᵥ y) (by
      rw [aux_sym_211, (aux_sym_2364 x e).1, (aux_sym_2364 y f).1, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]) ?_⟩
    rw [← sub_add_sub_cancel _ (ad L K (π *ᵥ x) *ᵥ y), ← sub_mulVec, ← aux_sym_6328, ← mulVec_sub]
    exact add_mem (aux_mem_lem_2776 (fun i j s t => by omega) (aux_sym_2364 x e).2 (hg y f)) (aux_mem_lem_2776 (fun i j s t => by omega) (aux_sym_7726 x e) (aux_sym_2364 y f).2)
  · rintro _ ⟨x, e, rfl⟩
    exact Submodule.mem_sup.2 ⟨x, aux_sym_3490.le e, _, neg_mem (aux_sym_2364 x e).2, by rw [neg_sub, add_sub_cancel]; rfl⟩
  · rintro _ ⟨x, e, rfl⟩ f
    refine aux_sym_838 x 0 (mulVec_zero _) (by
      rw [sub_zero]
      refine aux_sym_5923 x ⟨e, (aux_sym_9003 _ x).2 fun y g => ?_⟩
      rw [← sub_add_cancel x (π *ᵥ x), map_add, aux_eq_zero_lem_1517 (fun i j s t => by omega) (hg y g) (aux_sym_2364 x e).2, ← sub_add_cancel y (π *ᵥ y),
        map_add, LinearMap.add_apply, aux_eq_zero_lem_1517 (fun i j s t => by omega) (aux_sym_2364 y g).2 (aux_sym_7726 x e), zero_add, zero_add, aux_eq_lem_6943]
      exact f _ ⟨y, g, rfl⟩)
  · rintro ⟨⟨x, e, rfl⟩, f : ad L K a *ᵥ π *ᵥ x = 0⟩
    have x0 := sub_mem e (aux_sym_442 _ (aux_sym_6691 a (l1 aux_sym_9440) x e))
    obtain ⟨t, t1, -, aux_sym_9222⟩ := aux_sym_10535 _ x0 (aux_sym_1112 x).1
    have aux_sym_4870 := fun v => aux_mem_lem_2776 (r := (· > 0)) (q := (· > 0)) (y := v) (fun i j s t => by omega) (hg a (l1 aux_sym_9440))
    have := aux_sym_472 m1 aux_sym_4870 _ (aux_sym_4870 _ (aux_sym_2364 x e).2)
    rw [mulVec_sub (ad L K a), f, sub_zero] at this
    rwa [mulVecLin_apply, aux_sym_838 x t (aux_sym_5344 t t1) (by
      rw [← sub_add_cancel (x - t) (M *ᵥ ad L K a *ᵥ x), sub_right_comm]
      exact add_mem (aux_sym_5923 _ ⟨sub_mem x0 (aux_sym_1247 t1), (aux_sym_9003 _ _).2 aux_sym_9222⟩) this)]

theorem aux_sym_6153 : aux_sym_2639.linearMapDef_39 := by
  rintro n L K _ _ _ I ⟨J, aux_sym_5952⟩ - h_step_11544 a aux_sym_9440 h V ⟨⟨-, -, v1, -, s⟩, ⟨le, -⟩, nd, sp, tor, -⟩ b m'
  obtain ⟨b, m, u, u1, rfl⟩ := Submodule.mem_sup.1 (le m')
  have s0 : AuxNs2139 L (b + u) b := aux_lem_15732 (aux_mem_lem_1143 le_rfl (End.mem_eigenspace_iff.1 (v1 m).2)) (by rwa [add_sub_cancel_left])
  have aux_sym_7835 := s a ((tor a).1 ⟨aux_sym_9440, Algebra.self_mem_adjoin_singleton K _⟩).1
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := aux_decl_305 aux_sym_5952 (aux_lem_7463 sp)
  obtain ⟨c, c1, c2, aux_sym_10146⟩ := aux_mem_lem_1789 aux_sym_5952 b
  obtain ⟨t', r1, r2, aux_sym_1252⟩ := aux_decl_305 aux_sym_5952 c2
  have aux_sym_3836 := aux_sym_472 c1 (s b m)
  have aux_sym_3044 := aux_eq_zero_lem_175 aux_sym_5952 c1 (aux_sym_6513 b)
  have c0 := aux_eq_zero_lem_175 aux_sym_5952 r1 (aux_sym_6513 c)
  obtain ⟨w, aux_sym_3055, aux_sym_2416⟩ := aux_decl_456 s nd aux_sym_3836
  have aux_sym_1545 : IsNilpotent (ad L K (c - w)) := aux_lem_23781 aux_sym_5952 (N := V) (fun x e => by rw [(aux_sym_2416 x e).2]; exact zero_mem _) fun z e => by
    obtain ⟨y, aux_sym_2778, y2⟩ := aux_decl_456 s nd e
    have := aux_eq_zero_lem_2174 (x := z - y) (by rw [mulVec_sub, (y2 b m).2, aux_eq_zero_lem_1820 (aux_eq_zero_lem_175 aux_sym_5952 c1 (aux_eq_zero_lem_1820 (y2 b m).2)), sub_self]) aux_sym_10146
    rw [map_sub, (y2 b m).1, zero_sub, neg_eq_zero] at this
    show aux_sym_5781 L z (c - w) = 0
    rw [← sub_add_cancel z y, map_add, LinearMap.add_apply, aux_eq_lem_6943 y, (aux_sym_2416 y aux_sym_2778).1, map_sub, this, (y2 w aux_sym_3055).1, sub_self, add_zero]
  obtain ⟨o, aux_sym_9003, aux_sym_6212⟩ := submodule_iff_lem_6 (K := K) aux_sym_5952
  replace aux_sym_9003 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, aux_sym_5781 L x z = 0 := aux_sym_9003
  obtain ⟨π, -, p2, -⟩ := aux_sym_1104 L t'
  obtain ⟨x, ⟨x1, aux_sym_9368⟩, y, ⟨-, y2⟩, rfl⟩ := Submodule.mem_sup.1 ((aux_sym_6212 (V ⊓ aux_sym_11009 L t (0 ≤ ·) ⊔ V ⊓ aux_sym_11009 L t' (· > 0))).le ((aux_sym_9003 _ w).2
    fun z e => by
      obtain ⟨v, f, g⟩ := eq_zero_of_submodule_lem_9 V nd z
      replace g : ∀ x ∈ V, aux_sym_5781 L z x = aux_sym_5781 L v x := fun x k => by rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact g x k
      have k := fun x k k' => (g x k).symm.trans ((aux_eq_lem_6943 z x).trans ((aux_sym_9003 _ z).1 e x k'))
      have n1 := aux_lem_9418 (aux_sym_1099 t2 nd (aux_sym_472 t1 aux_sym_7835) f fun x i j => k x i (Submodule.mem_sup_left ⟨i, aux_lem_11039 (fun i j => by omega) j⟩))
      obtain ⟨aux_sym_1323, aux_sym_1492⟩ := p2 v (aux_sym_1099 r2 nd (aux_sym_472 r1 aux_sym_3836) f fun x i j =>
        k x i (Submodule.mem_sup_right ⟨i, aux_lem_11039 (fun i j => by omega) j⟩))
      have := (aux_sym_2416 v f).1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      rw [g w aux_sym_3055, aux_eq_lem_6943, ← this, ← sub_add_cancel v (π *ᵥ v), map_add, aux_eq_zero_lem_1517 (p := (· = 0)) (fun i j s t => by omega) (aux_lem_21308 rfl c0) aux_sym_1492,
        aux_eq_zero_lem_2174 (aux_sym_1252 _ aux_sym_1323) (aux_iff_lem_516.2 ((aux_lem_15732 (aux_lem_21308 le_rfl aux_sym_1323) aux_sym_1492).ad.symm.trans (aux_iff_lem_516.1 n1))), add_zero]))
  obtain ⟨π, p1, p2, -⟩ := aux_sym_1104 L t
  exact ⟨π *ᵥ x, (tor _).2 ⟨aux_sym_472 p1 (aux_sym_472 t1 aux_sym_7835) x x1, aux_sym_9222 _ (p2 x aux_sym_9368).1⟩, s0.trans ((aux_lem_22203 aux_sym_5952 aux_sym_3044 aux_sym_10146).trans
    ((aux_lem_15732 (y := c - y) (aux_lem_21308 le_rfl c0) (by rw [sub_sub_cancel_left]; exact neg_mem y2)).symm.trans ((aux_lem_22203 aux_sym_5952 (aux_eq_zero_lem_1820 (by
      rw [← sub_add_cancel (c - y) x, aux_sym_5935, add_mulVec, aux_sym_6513, sub_sub, add_comm y, (aux_sym_2416 x x1).2, add_zero]))
      (by rwa [sub_sub, add_comm y])).trans (aux_lem_15732 (aux_lem_21308 le_rfl (p2 x aux_sym_9368).1) (p2 x aux_sym_9368).2))))⟩

end aux_sym_6671.LT.A.K
