import Proofs.MvPolynomial.MvpolyMatrixComplex83
import Proofs.MvPolynomial.MvpolyMatrixDetLe47
import Proofs.MvPolynomial.MvpolyMatrixComplexNeZero5
import Proofs.MvPolynomial.MvpolyMatrixComplex89
import Proofs.MvPolynomial.MvpolyMatrixComplex96

set_option autoImplicit false
set_option synthInstance.maxSize 9999
namespace aux_sym_4729.aux_sym_6445.AuxNs3854
open aux_sym_6671 aux_sym_4729.K Matrix MvPolynomial Filter Topology aux_sym_7188.K
open W (aux_decl_190 aux_sym_816)
open AuxNs2714 (hom)
variable {D : AuxStruct54} {κ : Type} {M w r Z Δ d₀ : ℕ} {β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ} {cd : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D) → ℂ} {y₀ : aux_sym_3583 D.n ℝ}
  {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} {𝒞 : aux_sym_3583 D.n ℝ → Prop}
open AuxNs2714 (aux_sym_4091 aux_sym_9982 aux_sym_6207 hb aux_sym_4819)
open aux_sym_10278.J (aux_lem_6526 aux_sym_5190)
structure aux_sym_10496 : Prop where
  (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (aux_sym_10261 : auxDef_369) (it : AuxStruct23.AuxNs2474) (ho : AuxStruct23.complexContinuousNormDef_2) (aux_sym_1028 : aux_sym_7188.complexDef_243) (ja : aux_sym_7188.auxDef_6107)
  (pr : aux_sym_10278.compactDef_4) (id : aux_sym_2962.auxDef_4442) (dg : complexNormDef_24) (li : eventuallyNhdsDef_10)
variable {F : ℕ → ℕ}
theorem aux_lem_2863 (aux_sym_7414 : 3 ∣ M) (h : AuxStruct23.aux_sym_7418 D M η w) : aux_sym_9049 D w η := ⟨h.1, fun j f a =>
  let ⟨_, p1, p2⟩ := (h.2 j f).1 (aux_lem_14267 a aux_sym_7414); (hb p1).imp fun _ c y m => (congrArg norm (p2 y m)).trans_le (c _)⟩
theorem aux_sym_78 (g : AuxStruct114 F) {R : ℕ} (z : aux_sym_6058 R) : ∃ L : ℕ → ℕ, Monotone L ∧ L 0 = R ∧ (∀ i, L (i + 1) = F (L i)) ∧ (∀ i, aux_sym_6058 (L i)) ∧
    (∀ i k, k ≤ 9 → A k (L i) ≤ L (i + 1)) ∧ ∀ i, L i = F^[i] R :=
  ⟨fun i => F^[i] R, fun _ _ h => aux_lem_14776 g h R, rfl, fun i => Function.iterate_succ_apply' F i R, fun i => le_trans z (aux_lem_14776 g i.zero_le R),
    fun i _ h => ((aux_le_lem_6523 h _).trans (g.le _)).trans_eq (Function.iterate_succ_apply' F i R).symm, fun _ => rfl⟩
theorem aux_decl_53 {e N K : ℕ} (z : aux_sym_6058 Z) (a : e ≤ Z) (b : w ≤ Z) (c : r ≤ Z) (d : N ≤ Z) (k : K ≤ Z) : w * (N.factorial ^ 2 * K) ≤ A 1 Z ∧
    e + 1 + 1 ≤ A 1 Z ∧ (e + 1) * (N * (w * (e + 1) + 1) ^ e + 1) ≤ A 1 Z ∧ w * (e + 1) + 1 ≤ A 1 Z ∧ r ^ (e + 1) ≤ A 1 Z ∧
      (r + r) * (w * N) + (w * K + w * K) ≤ A 1 Z ∧ w * K + (N + r ^ K) ≤ A 1 Z :=
  have : aux_sym_2733 (aux_sym_4813 z) e 0 := ⟨a⟩
  have : aux_sym_2733 (aux_sym_4813 z) w 0 := ⟨b⟩
  have : aux_sym_2733 (aux_sym_4813 z) r 0 := ⟨c⟩
  have : aux_sym_2733 (aux_sym_4813 z) N 0 := ⟨d⟩
  have : aux_sym_2733 (aux_sym_4813 z) K 0 := ⟨k⟩
  ⟨aux_le_lem_3231 z _, aux_le_lem_3231 z _, aux_le_lem_3231 z _, aux_le_lem_3231 z _, aux_le_lem_3231 z _, aux_le_lem_3231 z _, aux_le_lem_3231 z _⟩
theorem aux_sym_3870 (H : aux_sym_10496) (aux_sym_2268 : AuxNs3181 (A 20)) (g : AuxStruct114 F) : complexDef_385 F := fun D R q hs B b M w r η β m l u v hβ => by
  obtain ⟨L, aux_sym_1403, aux_sym_7933, aux_sym_2767, aux_sym_8675, la, li⟩ := aux_sym_78 g (le_trans q.sd.1 b)
  have lb : ∀ i, B ≤ L i := fun i => aux_sym_7933.ge.trans (aux_sym_1403 i.zero_le)
  have sd := fun i => aux_sym_9924 q.sd (b.trans (lb i))
  have aux_sym_3055 := fun i => (le_of_add_le_left l).trans (lb i)
  have r1 := fun i => (le_of_add_le_right l).trans (lb i)
  have e1 : ∀ i, aux_decl_190 D ≤ L i := fun i => ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (sd i).2.1.1
  obtain ⟨cd, c⟩ := ex H.aux_sym_1028 hβ
  obtain ⟨y₀, c₀⟩ : ∃ y, aux_sym_1951 D (L 2) y := by_contra fun n => one_ne_zero (aux_sym_4091 H.lv g q b m (Nat.zero_le _) (aux_lem_17543 1)
    (fun y c => absurd ⟨y, by rwa [aux_sym_2767, aux_sym_2767, aux_sym_7933]⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨α, a1, -, aux_sym_10648⟩ := aux_sym_2268 D _ y₀ (sd 2) c₀
  replace a1 : AuxNs4330 (L 5) α := aux_sym_4876 a1 (by rw [li 5, li 2]; exact (aux_sym_4136 g (n := 3) (by omega) _).trans_eq (Function.iterate_add_apply F 3 2 B).symm)
  obtain ⟨δ, h⟩ := aux_decl_212 c H.ja aux_sym_10648.1.1 (fun i k => aux_lem_460 (a1 i k)) (Nat.factorial_pos _)
  have q0 := mul_pos (Nat.pow_pos (n := 2) (L 5).factorial_pos) (aux_lem_7358 (D := D))
  have m1 : AuxNs34 (M * _) (L 6) := ⟨mul_pos m.1 q0, m.2.1.mul_right _, (aux_decl_53 (aux_sym_8675 5) (e1 5) (m.2.2.trans (lb 5)) (r1 5) le_rfl
    ((aux_le_lem_670 (sd 4)).trans (la 4 1 (by omega)))).1.trans (la 5 1 (by omega))⟩
  generalize (L 5).factorial ^ 2 * _ = q₀ at h q0 m1
  obtain ⟨_, r', η', ⟨a, rfl⟩, l', u', v'⟩ := hs _ (b.trans (lb 6)) _ w m1 u.2.1 (aux_sym_3055 6)
  rw [← aux_sym_2767] at l'
  have a0 : 0 < a := Nat.pos_of_mul_pos_left u'.2.1
  have a7 : a ≤ L 7 := (Nat.le_mul_of_pos_left a u.2.1).trans (le_of_add_le_left l')
  obtain ⟨-, s1, s2, aux_sym_7098, aux_sym_9858, -⟩ := aux_decl_53 (aux_sym_8675 8) (e1 8) (aux_sym_3055 8) (r1 8) le_rfl le_rfl
  have aux_sym_5791 := la 8 1 (by omega)
  have aux_sym_3644 : ∀ k ≤ A 1 (L 9), ∀ f, D.AuxStruct153 (M * q₀) k f → (∀ y, aux_sym_1951 D (L 11) y → f y = 0) → ∀ y ∈ D.X, f y = 0 := fun k p f a => by
    rw [aux_sym_2767, aux_sym_2767]
    exact aux_sym_4091 H.lv g q (b.trans (lb 9)) (aux_lem_32283 m1 (aux_sym_1403 (by omega))) (p.trans ((la 9 1 (by omega)).trans_eq (aux_sym_2767 9))) a
  have im := fun y => aux_sym_8220 (y := y) c H.aux_sym_10261 m.1 m.2.1 u.2
  have d1 := aux_lem_2863 m.2.1 u.2
  have t : ∀ f : aux_sym_3583 D.n ℝ → Fin r → ℂ, (∀ i, D.AuxStruct153 (M * q₀) w (f · i)) → aux_sym_9049 D w f → (∀ y, aux_sym_1951 D (L 11) y → aux_sym_1633 (L 13) (f y)) →
      aux_sym_3715 D (aux_sym_1701 (L 15)) 1 η' fun y i => f y i ^ a := fun f x y z => (aux_sym_6207 H.lv H.aux_sym_10261 H.it H.ho (𝒞 := aux_sym_1951 D (L 11)) m1.1 (aux_sym_8675 14)
    ⟨(le_of_add_le_right l').trans (aux_sym_1403 (by omega)), le_trans (by decide) (aux_sym_8675 14), (Fintype.card_fin r).trans_le (r1 14)⟩ u'.2
    (fun i => by rw [mul_one, mul_comm w]; exact aux_sym_7250 (x i) a) (by rw [mul_one]; exact of_complex_lem_427 y a0)
    (fun k p => aux_sym_3644 k ((p.trans (by rw [mul_one]; exact Nat.le_add_left _ _)).trans
      (aux_decl_53 (aux_sym_8675 9) (e1 9) (aux_sym_3055 9) (r1 9) le_rfl (a7.trans (aux_sym_1403 (by omega)))).2.2.2.2.2.1))
    fun x p => ⟨p.1.1, (v' _ (aux_sym_1403 (by omega)) x p).mono ((aux_sym_2767 11).ge.trans (aux_sym_1403 (by omega))),
      (aux_lem_15515 (aux_sym_8675 13) (a7.trans (aux_sym_1403 (by omega))) (z x p)).mono (la 13 1 (by omega))⟩).mono fun _ p => aux_lem_7231 p (la 14 4 (by omega))
  obtain ⟨k, aux_sym_5270, aux_sym_7230⟩ := aux_sym_9001 (aux_sym_8675 15) a0 ⟨a7.trans (aux_sym_1403 (by omega)), (le_of_add_le_right l').trans (aux_sym_1403 (by omega))⟩
    (t η (fun i => aux_lem_14267 (aux_lem_5866 u.2 i) (dvd_mul_right _ _)) d1 fun y p => (v _ (lb 11) y p).mono ((aux_sym_2767 11).ge.trans (aux_sym_1403 (by omega))))
    (t (fun y i => δ y ^ w * η (aux_sym_816 α y) i) (fun i => h.aux_sym_4243 M w _ (aux_lem_5866 u.2 i)) (of_norm_lem_27 c H.ja aux_sym_10648.1.1 h u.2.1 (fun i => (aux_lem_5866 u.2 i).1.1) im
      fun M j f p a => (H.dg D w _ η d1).2 _ _ j f (aux_sym_5190 H.lv p) (aux_lem_6526 a)) fun y p => aux_sym_4819 ((v _ (lb 12) _ ((aux_lem_10304 H.aux_sym_10256 H.aux_sym_6849 H.aux_sym_1033 (sd 11)
        aux_sym_10648.1.1 (aux_sym_4876 a1 (aux_sym_1403 (by omega))) p).mono (la 11 1 (by omega)))).mono (aux_sym_2767 12).ge) (pow_ne_zero w (h.ne.1 y p.1.1).1))
  obtain ⟨I₀, n₀⟩ := im y₀ c₀.1.1
  have h_step_13204 := aux_sym_5791.trans (aux_sym_1403 (show 9 ≤ 16 by omega))
  refine (aux_sym_216 (𝒞 := aux_sym_1951 D (L 11)) (Δ := L 8) c H.id H.pr (aux_sym_8675 16) m.1 m.2.1 u.2 h q0 aux_sym_5270 (c₀.mono (aux_sym_1403 (by omega))) aux_sym_10648.2.2.1
    (fun f a => H.li D α f a y₀ c₀.1.1 aux_sym_10648) I₀ n₀ rfl rfl ⟨s1.trans h_step_13204, s2.trans h_step_13204, aux_sym_3055 16⟩ ⟨r1 16, aux_sym_7098.trans h_step_13204, aux_sym_9858.trans h_step_13204⟩
    (fun k n f x y => aux_sym_2767 7 ▸ q.dim _ (b.trans (lb 7)) _ k n f (aux_lem_5725 (aux_sym_5190 H.lv m1.1) ((aux_sym_9982 g (sd 6) m1).trans (aux_sym_2767 6).ge)) (fun i => aux_lem_6526 (x i)) y)
    (fun k p => aux_sym_3644 k (p.trans (aux_decl_53 (aux_sym_8675 9) (e1 9) (aux_sym_3055 9) (r1 9) (s2.trans aux_sym_5791) (aux_sym_7098.trans aux_sym_5791)).2.2.2.2.2.1)) fun y p => ⟨p.1.1,
      (aux_sym_7230 y p.1.1 ((v' _ (aux_sym_1403 (by omega)) y p).mono ((aux_sym_2767 11).ge.trans (aux_sym_1403 (by omega))))).imp fun _ x =>
        ⟨x.1, fun i => aux_lem_7231 (x.2.1 i) (la 15 3 (by omega)), fun i => aux_lem_7231 (x.2.2 i) (la 15 3 (by omega))⟩⟩).mono fun _ p => aux_lem_7231 p ?_
  exact ((aux_eq_lem_9196 2 9 _).ge.trans ((aux_lem_23026 2 (la 16 9 le_rfl)).trans (la 17 2 (by omega)))).trans ((aux_sym_1403 (show 18 ≤ 99 by omega)).trans_eq (li 99))
theorem aux_lem_12469 (aux_sym_10261 : auxDef_369) (aux_sym_1028 : aux_sym_7188.complexDef_243) (pr : aux_sym_10278.compactDef_4) (aux_sym_8370 : complexFinsetDef_15) (g : AuxStruct114 F) (wr : complexDef_385 F) : auxDef_13555 F := fun D R q hs B b M m lv m0 aux_sym_8287 => by
  obtain ⟨w, r, η, aux_sym_4542, l, u, v⟩ := hs B b M m lv m0 aux_sym_8287
  obtain ⟨β, hβ⟩ := (aux_sym_1028 D).1
  obtain ⟨cd, c⟩ := ex aux_sym_1028 hβ
  have aux_sym_6110 := aux_sym_10656 g B
  obtain ⟨t, Q, t0, e⟩ := wr D R q hs _ (b.trans aux_sym_6110) M w r η β (aux_lem_32283 lv aux_sym_6110) l u (v.mono le_rfl aux_sym_6110) hβ
  obtain ⟨n, n1, ι, s, θ, s0, bs, hθ⟩ := complex_norm_ne_zero_of_mvpoly_lem aux_sym_8370 lv.1 lv.2.1 u.2 (Nat.succ_pos _) (Q := Q) (fun I => ⟨(e I).1, fun s =>
    aux_lem_26616 (pr D M w r η β I lv.1 lv.2.1 (aux_lem_5866 u.2) hβ).2.1 (s * t⁻¹) fun y p => by
      rw [show W.aux_decl_357 D β _ y ^ w = _ from (e I).2.2 y p, mul_assoc, inv_mul_cancel_left₀ t0]⟩) fun y p =>
    (aux_sym_8220 c aux_sym_10261 lv.1 lv.2.1 u.2 p).imp fun I x => right_ne_zero_of_mul (((e I).2.2 y p).symm.trans_ne (pow_ne_zero w x))
  have z : aux_sym_6058 (F B) := le_trans (le_trans q.sd.1 b) aux_sym_6110
  have e1 : aux_decl_190 D ≤ F B := ((Nat.div_le_self _ _).trans (rank_le_width _)).trans (aux_sym_9924 q.sd (b.trans aux_sym_6110)).2.1.1
  obtain ⟨-, -, -, aux_sym_7098, aux_sym_9858, -⟩ := aux_decl_53 z e1 (le_of_add_le_left l) (le_of_add_le_right l) le_rfl le_rfl
  have a1 := aux_sym_6445.aux_le_lem_2368 1 (F B)
  have nn : ∀ x, F^[102] x ≤ aux_sym_8270 (aux_sym_8270 F) x := fun x => (aux_lem_14776 g (by norm_num) x).trans_eq (congrFun (aux_lem_14892 F 2) x).symm
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at n1
  refine ⟨_, n, θ, aux_sym_4542.mul_right _, ((Nat.add_le_add_left n1 _).trans (aux_decl_53 (le_trans z a1) (e1.trans a1) ((le_of_add_le_left l).trans a1)
    ((le_of_add_le_right l).trans a1) aux_sym_9858 aux_sym_7098).2.2.2.2.2.2).trans (((aux_eq_lem_9196 1 1 _).trans_le ((aux_le_lem_6523 (by omega) _).trans (g.le _))).trans
      ((aux_lem_14776 g (j := 2) (by omega) B).trans (nn B))), bs, fun B' b' y p => ⟨bs.1.1.elim fun _ x => x.1.model.ne y p.1.1, ?_⟩⟩
  obtain ⟨L, aux_sym_1403, -, aux_sym_2767, aux_sym_8675, la, li⟩ := aux_sym_78 g (le_trans (le_trans q.sd.1 b) b')
  obtain ⟨-, σ, h_step_6593, σ1⟩ := v B' b' y p
  have aux_sym_5336 : F B ≤ L 1 := (g.mono b').trans_eq (li 1).symm
  have aux_sym_7167 := (aux_sym_7098.trans ((aux_lem_23026 1 aux_sym_5336).trans (la 1 1 (by omega)))).trans (aux_sym_1403 (show 2 ≤ 100 by omega))
  have r1 := fun i (x : 1 ≤ i) => (Fintype.card_fin r).trans_le (((le_of_add_le_right l).trans aux_sym_5336).trans (aux_sym_1403 x))
  have : ∀ a : _ ⊕ (Fin (w * (aux_decl_190 D + 1) + 1) → Fin r), (a.elim Q fun I => ∏ l, X (I l)).IsHomogeneous (w * (aux_decl_190 D + 1) + 1) ∧
      AuxNs30 (L 101) (a.elim Q fun I => ∏ l, X (I l)) := Sum.rec (fun I => ⟨(e I).1, (e I).1.totalDegree_le.trans (aux_sym_7167.trans (aux_sym_1403 (by omega))),
    fun μ => aux_lem_7231 ((e I).2.1 μ) (((aux_mono_lem_10 g 100 b').trans_eq (li 100).symm).trans (aux_sym_1403 (by omega)))⟩) fun I => ⟨mvpoly_complex_lem_37 I, AuxNs924.aux_sym_2248
        (AuxNs924.prod_mem_lem_28 (r1 100 (by omega)) (by simpa using aux_sym_7167) fun l _ => AuxNs924.aux_sym_10128 (le_trans (by decide) (aux_sym_8675 100)) _)
          ((((aux_sym_4813 (aux_sym_8675 100)).aux_sym_212 0 8).trans (aux_le_lem_1210 _ 1)).trans (la 100 1 (by omega)))⟩
  refine ⟨σ ^ (w * (aux_decl_190 D + 1) + 1) * s⁻¹, mul_ne_zero (pow_ne_zero _ h_step_6593) (inv_ne_zero s0), fun i => ?_⟩
  rw [hθ, mul_assoc, inv_mul_cancel_left₀ s0, ← hom (this _).1]
  exact aux_lem_7231 (of_complex_lem_731 (aux_sym_8675 101) (r1 101 (by omega)) (this _).2 fun i => aux_lem_7231 (σ1 i) ((li 1).ge.trans (aux_sym_1403 (by omega))))
    (((la 101 1 (by omega)).trans_eq (li 102)).trans (nn B'))
end aux_sym_4729.aux_sym_6445.AuxNs3854
