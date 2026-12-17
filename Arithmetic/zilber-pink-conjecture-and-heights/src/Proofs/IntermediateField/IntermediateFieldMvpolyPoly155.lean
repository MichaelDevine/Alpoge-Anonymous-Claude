import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.MvPolynomial.MvpolyPolyMatrixEq100

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_7103.AuxStruct4
open Matrix Complex MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.H.IntermediateFieldMvpolyNs44 aux_sym_6671.H.AuxNs991 aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P AuxNs4961
open aux_sym_6671.aux_sym_7103 hiding aux_sym_1701
open aux_sym_6671.aux_sym_7103.aux_sym_8971 (aux_decl_152 aux_sym_236 aux_eq_lem_12854 aux_sym_140)
open aux_sym_4729.H (Le)
open aux_sym_9078.aux_sym_3096 (aux_sym_1037)
open scoped IntermediateField

theorem aux_lem_17075 {K : Type} [CommRing K] {R R' : ℕ} {z : K} (h : aux_sym_4729.aux_sym_1701 R z) (e : R ≤ R') : aux_sym_4729.aux_sym_1701 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans e, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 e), a.2.2.2⟩
theorem of_complex_lem_486 {α : Type} [AuxNs165 ℂ α] {R R' : ℕ} {S : α → Prop} (e : R ≤ R') (h : aux_sym_7604 R S) : aux_sym_7604 R' S := fun w a w' a' q =>
  h w a w' a' fun P Q p p' => q P Q ⟨p.1.trans e, fun m => aux_lem_17075 (p.2 m) e⟩ ⟨p'.1.trans e, fun m => aux_lem_17075 (p'.2 m) e⟩
theorem aux_lem_5000 {D : AuxStruct54} {R R' : ℕ} (h : aux_sym_2788 D R) (e : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => aux_lem_17075 (h.2.2 i) e⟩
theorem aux_lem_24995 {D : AuxStruct54} {R R' : ℕ} {y : aux_sym_3583 D.n ℝ} (h : aux_sym_6445.aux_sym_1951 D R y) (e : R ≤ R') : aux_sym_6445.aux_sym_1951 D R' y := ⟨h.1, fun i => aux_lem_17075 (h.2 i) e⟩
theorem aux_le_lem_2716 {R R' : ℕ} (e : R ≤ R') : aux_sym_9700 R ≤ aux_sym_9700 R' := IntermediateField.adjoin.mono _ _ _ fun _ h => aux_lem_17075 h e
theorem aux_lem_28785 {n : ℕ} {K K' : AuxStruct297} {q : ℕ} {α g : aux_sym_5046 n ℚ} (h : aux_sym_235 K q α g) (e : K ≤ K') : aux_sym_235 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem aux_le_lem_411 {F : ℕ → ℕ} (g : AuxStruct114 F) (i : ℕ) : ∀ x, aux_sym_4729.A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← aux_eq_lem_6854]; exact (g.le _).trans (g.mono (h x))
theorem aux_mono_lem_141 (j : ℕ) : Monotone (aux_sym_4729.A j) := (ack_mono_right 6).iterate j
theorem aux_le_lem_9475 {F : ℕ → ℕ} (g : AuxStruct114 F) (R a : ℕ) (h : a ≤ aux_sym_4729.A 325 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R)))) : a ≤ aux_sym_8270 F R := by
  have aux_sym_3428 : id ≤ F := fun x => (aux_sym_151 le_rfl).trans (g.le x)
  have h1 : aux_sym_4729.A 80 (aux_sym_4729.A 60 R) ≤ F^[16] R :=
    (aux_eq_lem_6854 (j := 80) (k := 60) (R := R)).trans_le ((aux_le_lem_8047 (by decide : 80 + 60 ≤ 9 * 16)).trans (aux_le_lem_411 g 16 R))
  have h2 : F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R)) ≤ F^[17] R := (g.mono h1).trans_eq (Function.iterate_succ_apply' F 16 R).symm
  calc a ≤ aux_sym_4729.A 325 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := h
    _ ≤ aux_sym_4729.A (9 * 37) (F^[17] R) := (aux_le_lem_8047 (by decide)).trans (aux_mono_lem_141 _ h2)
    _ ≤ F^[37] (F^[17] R) := aux_le_lem_411 g 37 _
    _ = F^[54] R := (Function.iterate_add_apply F 37 17 R).symm
    _ ≤ F^[99] R := Function.monotone_iterate_of_id_le aux_sym_3428 (by decide : 54 ≤ 99) R
theorem aux_le_lem_6479 {Z c1 q n : ℕ} (aux_sym_8426 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (3 * q ^ 3) ^ n ≤ Z ^ ((3 * c1 + 2) * n) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  have : 4 ≤ Z ^ 2 := by nlinarith
  calc 3 * q ^ 3 ≤ Z ^ 2 * (Z ^ c1) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 3)
    _ = Z ^ (3 * c1 + 2) := by ring
theorem aux_le_lem_5743 {Z c1 q c0 : ℕ} (aux_sym_8426 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (q + 2) ^ c0 ≤ Z ^ ((c1 + 2) * c0) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c0
  have h1 : 1 ≤ Z ^ c1 := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ Z ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left (Z ^ c1) h4
  calc q + 2 ≤ Z ^ c1 * Z ^ 2 := by linarith
    _ = Z ^ (c1 + 2) := (pow_add ..).symm

theorem aux_lem_30337 (kf : aux_sym_4729.aux_sym_7103.aux_sym_2803) (core : aux_sym_4729.aux_sym_7103.auxDef_11668) (aux_sym_1110 : aux_sym_4729.aux_sym_7103.auxDef_768) (aux_sym_10449 : aux_sym_4729.aux_sym_7103.auxDef_8201) (aux_sym_8430 : aux_sym_4729.aux_sym_7103.auxDef_13383)
    (lv : aux_sym_6671.F.aux_sym_3085) (cn : aux_sym_6671.aux_sym_10665.auxDef_10560) (m0 : aux_sym_6671.aux_sym_2902.aux_sym_67) (pc : aux_sym_6671.aux_sym_2902.aux_sym_5976) (hk : aux_sym_6671.aux_sym_2902.aux_sym_7685) (cos : aux_sym_6671.aux_sym_7103.auxDef_12415) (aux_sym_8784 : aux_sym_6671.aux_sym_7103.auxDef_7493)
    (aux_sym_5829 : aux_sym_6671.aux_sym_7103.auxDef_13169) (aux_sym_2756 : aux_sym_6671.aux_sym_7103.aux_sym_10922) (sep : aux_sym_6671.aux_sym_7103.auxDef_13919) : aux_sym_4729.aux_sym_7103.aux_sym_5618 := by
  intro F aux_sym_10862 D C R ⟨sd, gen, h_step_49582, aux_sym_7769, c, k, z, y, w, sz, aux_sym_7043, cm, aux_sym_10818⟩
  have B : aux_sym_6058 R := sd.1
  obtain ⟨-, -, -, ζ, h_step_18035, h_step_42228, h_step_6212⟩ := kf R B
  have aux_sym_9820 : aux_sym_2361 C ζ := ⟨h_step_42228, by rw [h_step_6212]; exact IntermediateField.subset_adjoin ℚ _ h_step_49582⟩
  have G := aux_sym_10449 D C c k w R z ζ aux_sym_7043 aux_sym_9820 h_step_6212.ge
  obtain ⟨N₀, hN, Δ, aux_sym_3759, core⟩ := core D R y cm.1.1 sd gen cm.2
  have e1 : R ≤ aux_sym_4729.A 60 R := aux_sym_151 le_rfl
  obtain ⟨α, ⟨q₀, hq₀, h_step_18498, dα⟩, h_step_40578, h_step_37985, c1, hc1, aux_sym_1110⟩ := aux_sym_1110 D (aux_sym_4729.A 60 R) y N₀ (aux_lem_5000 sd e1) (aux_lem_24995 cm e1) aux_sym_3759 hN
  have e2 : aux_sym_4729.A 80 (aux_sym_4729.A 60 R) ≤ F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R)) := (aux_sym_151 le_rfl).trans (aux_sym_10862.le _)
  have aux_sym_3783 : R ≤ F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R)) := (aux_sym_151 (aux_sym_151 le_rfl)).trans e2
  have ke : aux_sym_9700 (aux_sym_4729.A 60 R) ≤ aux_sym_9700 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := aux_le_lem_2716 ((aux_sym_151 le_rfl).trans e2)
  have aux_sym_4731 : aux_sym_1383 C c k (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) ζ z y α :=
    ⟨⟨aux_lem_5000 sd aux_sym_3783, aux_lem_24995 cm aux_sym_3783, fun i j => aux_lem_17075 (h_step_40578 i j) e2, sz.trans aux_sym_3783⟩,
      ⟨G, aux_sym_7043.1, fun I => (aux_sym_7043.2 I).imp fun _ h => ⟨h.1, fun ν => aux_lem_17075 (h.2.1 ν) aux_sym_3783, h.2.2⟩⟩, h_step_37985,
      aux_sym_10818 _ (aux_sym_151 (aux_sym_151 le_rfl)) q₀ hq₀ α h_step_18498 dα h_step_40578⟩
  obtain ⟨c0, hc0, aux_sym_8430⟩ := aux_sym_8430 D C c k w _ ζ z y α aux_sym_4731 (of_complex_lem_486 aux_sym_3783 aux_sym_7769)
  have aux_sym_6110 : aux_sym_6058 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := (aux_lem_5000 sd aux_sym_3783).1
  have aux_sym_5336 : c1 ≤ aux_sym_4729.A 320 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := aux_sym_151 (hc1.trans e2)
  have aux_sym_3546 : D.n ≤ aux_sym_4729.A 320 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := aux_sym_151 (sd.2.1.1.trans aux_sym_3783)
  have t1 : 3 * c1 + 2 ≤ aux_sym_4729.A 322 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := ad aux_sym_6110 (aux_sym_255 aux_sym_6110 (aux_sym_2745 aux_sym_6110 (by decide)) aux_sym_5336) (aux_sym_2745 aux_sym_6110 (by decide))
  have t2 : D.n ^ 2 ≤ aux_sym_4729.A 321 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := aux_sym_9569 aux_sym_6110 aux_sym_3546 (aux_sym_2745 aux_sym_6110 (by decide))
  have aux_sym_9222 : (3 * c1 + 2) * D.n ^ 2 ≤ aux_sym_4729.A 323 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := aux_sym_255 aux_sym_6110 t1 (up t2)
  have aux_sym_8421 : (c1 + 2) * c0 ≤ aux_sym_4729.A 322 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) := aux_sym_255 aux_sym_6110 (ad aux_sym_6110 aux_sym_5336 (aux_sym_2745 aux_sym_6110 (by decide))) (up hc0)
  have aux_sym_9739 : (3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1 ≤ aux_sym_4729.A 325 (F (aux_sym_4729.A 80 (aux_sym_4729.A 60 R))) :=
    ad aux_sym_6110 (ad aux_sym_6110 aux_sym_9222 (up aux_sym_8421)) (up aux_sym_5336)
  have aux_sym_2016 : Fintype.card (aux_sym_6119 C c) = C.r 3 ^ (c.N + 1) * ((c.N + 1) * C.r 3) := by simp [aux_sym_6119]
  have m1 : Fintype.card (aux_sym_6119 C c) ≤ aux_sym_4729.A 3 R := by
    have r1 : C.r 3 ≤ aux_sym_4729.A 1 R := aux_sym_151 (by omega)
    have n1 : c.N + 1 ≤ aux_sym_4729.A 1 R := ad B (aux_sym_151 (by omega)) (aux_sym_2745 B (by decide))
    rw [aux_sym_2016]; exact aux_sym_255 B (aux_sym_9569 B r1 n1) (up (aux_sym_255 B n1 r1))
  refine ⟨ζ, aux_lem_17075 h_step_18035 (aux_le_lem_9475 aux_sym_10862 R _ ((aux_mono_lem_141 1 aux_sym_3783).trans (aux_le_lem_8047 (by decide)))), aux_sym_9820, Fintype.card (aux_sym_6119 C c),
    aux_le_lem_9475 aux_sym_10862 R _ (m1.trans ((aux_mono_lem_141 3 aux_sym_3783).trans (aux_le_lem_8047 (by decide)))), _, aux_le_lem_9475 aux_sym_10862 R _ aux_sym_9739, fun Z N aux_sym_8426 n0 h_step_54634 => ?_⟩
  obtain ⟨l, q, O, lp, aux_sym_5249, aux_sym_9989, lq, q0, h_step_43129, aux_sym_2124, aux_sym_8466, fl⟩ := aux_sym_1110 Z N aux_sym_8426 n0 h_step_54634
  obtain ⟨r, p, aux_sym_6612, p1, p2, aux_sym_838⟩ := aux_sym_8430 q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  have aux_sym_10725 : 1 ≤ Z := by omega
  have aux_sym_8407 : (3 * q ^ 3) ^ D.n ^ 2 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (aux_le_lem_6479 aux_sym_8426 h_step_43129).trans (Nat.pow_le_pow_right aux_sym_10725 ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have aux_sym_6691 : (q + 2) ^ c0 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (aux_le_lem_5743 aux_sym_8426 h_step_43129).trans (Nat.pow_le_pow_right aux_sym_10725 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have aux_sym_5404 : l ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (Nat.le_of_dvd q0 lq).trans (h_step_43129.trans (Nat.pow_le_pow_right aux_sym_10725 (Nat.le_add_left c1 _)))
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have aux_sym_6746 : ∀ γ ∈ D.aux_sym_5807 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (aux_sym_47 γ x) i = D.aux_sym_9256 (aux_sym_364 D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have aux_sym_5343 : ∀ α, D.AuxNs199 D α → ∀ γ ∈ D.aux_sym_5807 3, ∀ a, ∀ x ∈ D.X, r * (z * aux_sym_1749 C c k α a (aux_sym_47 γ x)) =
      (D.aux_sym_9256 (aux_sym_364 D γ) x ^ k) ^ j * (r * (z * aux_sym_1749 C c k (α * aux_sym_5088 γ) a x)) := fun α i γ g a x b => by
    have := (aux_sym_8275 cn (aut γ g) b).1
    rw [((aux_sym_2756 D C c k w α i a).2 γ g x b).2, aux_sym_10665.aux_sym_120, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (aux_sym_5046 D.n ℚ), ∀ α, α ∈ 𝒜 ↔ aux_sym_4596 D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (aux_sym_1037 (C.θ 3 x)) (r * (z * aux_sym_1749 C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_step_18072 : ∀ α ∈ 𝒜, ∀ γ ∈ D.aux_sym_5807 3, α * aux_sym_5088 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (aux_sym_9938 (aut γ g) b)
    rw [aux_sym_5343 α ((h𝒜 α).1 h).1.1.1 γ g a x b, aux_decl_152 p2 (aux_sym_6746 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (aux_sym_8275 cn (aut γ g) b).1))⟩
  refine ⟨l, lp, aux_sym_5249, aux_sym_5404, aux_sym_9989, aux_sym_5829 D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * aux_sym_1749 C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, aux_sym_8407⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (aux_sym_10006 D).smul_mem ((aux_sym_10006 D).smul_mem
      (aux_sym_2756 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_step_18072 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, AuxNs6496.aux_lem_9130 p1 aux_sym_6691, fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((aux_sym_2756 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [aux_sym_5343 α ((h𝒜 α).1 h).1.1.1 γ g _ x b, aux_sym_6746 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (aux_eq_lem_15107 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, aux_sym_3262, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, aux_sym_4593, aux_sym_1850⟩, -, -, aux_sym_9054⟩ := m0 D (aux_sym_2902.auxDef_13783 C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨aux_sym_8784 D C σ _ _ u _ _ v α β q mk mk' aux_sym_3262 i d, fun a t b => ?_⟩, ⟨_, _, v, mk', aux_sym_3262⟩, fun i a => ?_⟩
    · have aux_sym_7414 := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (aux_sym_2902.auxDef_13783 C).tot (3 * M) _ _ _ u' aux_sym_7414 (dvd_mul_right _ _) aux_sym_4593 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((aux_sym_9054 _ _ _ aux_sym_7414 (dvd_mul_right _ _) ((aux_sym_1850 _ aux_sym_7414 _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (aux_sym_1037 (C.θ 3 t')) = aux_sym_1037 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (aeval_eq_of_ring_hom_lem_2 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, aux_decl_152 p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, aux_decl_152 p2 (t := C.θ 3 x) (t' := aux_sym_9078.F.aux_sym_138 (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [aux_sym_6612.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := aux_sym_236 lp aux_sym_2124
  have aux_sym_7392 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v aux_sym_8466 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) aux_sym_7392)) (fun a i j => (lt _).2 (aux_sym_7392.trans (b a i j)))
    (fun a h i => (lt _).2 (aux_sym_7392.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, ⟨g2, aux_sym_10916⟩, aux_sym_8244⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_step_18072 g ((h𝒜 g).2 ⟨g1, aux_sym_838 g g1 ⟨g2, aux_lem_28785 aux_sym_10916 ke⟩⟩) _ (inv_mem δ.2))
  have aux_sym_5578 : ∀ γ, (aux_sym_364 D γ).map σ = aux_sym_364 D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [aux_eq_lem_12854 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, aux_sym_5578, aux_sym_5578]
  exact aux_sym_140 ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs aux_sym_8244 i j

end aux_sym_4729.aux_sym_7103.AuxStruct4
