import Proofs.IntermediateField.IntermediateFieldMvpolyPoly167

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace aux_sym_4729.G
open aux_sym_6671 aux_sym_6671.AuxStruct23 aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 Matrix Set aux_sym_4729.U.aux_sym_3755 aux_sym_4729.K
open aux_sym_3620 (AuxNs6792)
open aux_sym_9078.F (AuxNs39)
variable {D E : AuxStruct54} {M R R' d δ : ℕ} {K : IntermediateField ℚ ℂ}

theorem aux_sym_8597 (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (lv : F.aux_sym_3085) {S : aux_sym_10109} (N : AuxNs3439 aux_sym_849 S) {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : auxDef_688 e) (sd : aux_sym_2788 D R)
    (aux_sym_3644 : aux_sym_2788 E R) (l : AuxNs34 M R) (c : Countable K.toSubfield) (k : ∀ z, aux_sym_1701 (aux_sym_849 R) z → z ∈ K) {x y} (z : aux_sym_5035 e x y ∈ E.X)
    (u : AuxNs6792 D.X ((S.C D).θ M) K δ (aux_sym_1032 (D.aux_sym_5807 M) {x})) (w : AuxNs6792 D.X ((S.C D).θ M) K δ (aux_sym_1032 (D.aux_sym_5807 M) {y})) :
    AuxNs6792 E.X ((S.C E).θ M) K 1 (aux_sym_1032 (E.aux_sym_5807 M) {aux_sym_5035 e x y}) := by
  have B := ((S.C E).base M l.1 l.2.1).1
  obtain ⟨α, a1, a2, a3⟩ := aux_eq_lem_11999 (D := D) (fun i => e (.inl i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := aux_sym_1815 e s
    obtain ⟨a', b', rfl⟩ := aux_sym_1815 e t
    rw [aux_eq_lem_15649 h, aux_eq_lem_4363, aux_eq_lem_4363, aux_eq_lem_4363]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := aux_sym_1815 e s
    exact (aux_eq_lem_4363 a b).symm ▸ ((aux_iff_lem_1557 h a b).1 m).1) sd.1
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_lem_11999 (D := D) (fun i => e (.inr i)) (fun s t => by
    obtain ⟨a, b, rfl⟩ := aux_sym_1815 e s
    obtain ⟨a', b', rfl⟩ := aux_sym_1815 e t
    rw [aux_eq_lem_15649 h, aux_eq_lem_14707, aux_eq_lem_14707, aux_eq_lem_14707]) (fun s m => by
    obtain ⟨a, b, rfl⟩ := aux_sym_1815 e s
    exact (aux_eq_lem_14707 a b).symm ▸ ((aux_iff_lem_1557 h a b).1 m).2) sd.1
  refine of_ring_hom_subfield_lem_2 dq c (of_complex_lem_606 lv B z) fun σ f p m => ?_
  obtain ⟨γ, g, _, rfl, rfl⟩ := id m
  obtain ⟨p, ⟨-, p1, p2⟩, -, -, aux_sym_838⟩ := exists_of_ring_hom_complex_lem_9 (N.aux_sym_8744 E D α 0 M M R aux_sym_3644 sd l l a1 (fun _ => aux_lem_1807 sd.1 (mul_zero (0 : ℝ))) a2)
    (fun t o => f t (k t o)) (aux_sym_9938 lv g z)
  obtain ⟨q, ⟨-, aux_sym_1323, aux_sym_1492⟩, -, -, aux_sym_4257⟩ := exists_of_ring_hom_complex_lem_9 (N.aux_sym_8744 E D β 0 M M R aux_sym_3644 sd l l aux_sym_8407 (fun _ => aux_lem_1807 sd.1 (mul_zero (0 : ℝ))) aux_sym_6691)
    (fun t o => f t (k t o)) (aux_sym_9938 lv g z)
  obtain ⟨η, i, rfl⟩ := (B.sep q aux_sym_1323 p p1).1 (aux_lem_29024 (aux_lem_7253 aux_sym_1492) p2)
  obtain ⟨γ₁, g1, γ₂, g2, rfl⟩ := (aux_iff_lem_81 h lv l.2.1 γ).1 g
  obtain ⟨η₁, -, η₂, aux_sym_4725, rfl⟩ := (aux_iff_lem_81 h lv l.2.1 η).1 i
  obtain ⟨a, b, rfl⟩ := aux_sym_1815 e q
  simp only [a3, aux_sym_5404, aux_eq_lem_1239, aux_eq_lem_4363, aux_eq_lem_14707] at p1 aux_sym_838 aux_sym_4257
  obtain ⟨s, s1, _, rfl, s2⟩ := mem_of_ring_hom_complex_lem_5 u f ⟨_, g1, _, rfl, rfl⟩ ((aux_iff_lem_1557 h _ _).1 p1).1 aux_sym_838
  obtain ⟨t, t1, _, rfl, t2⟩ := mem_of_ring_hom_complex_lem_5 w f ⟨_, g2, _, rfl, rfl⟩ ((aux_iff_lem_1557 h _ _).1 aux_sym_1323).2 aux_sym_4257
  exact ⟨_, m, ⟨_, (aux_iff_lem_81 h lv l.2.1 _).2 ⟨s, s1, η₂ * t, mul_mem aux_sym_4725 t1, rfl⟩, _, rfl, by
    rw [aux_eq_lem_1239, aux_eq_lem_1239, s2, aux_sym_10662, t2]⟩, p2⟩
theorem of_complex_lem_343 {n r : ℕ} {L : MatrixSumStruct n} {J} {θ : Fin r → aux_sym_2504 L J → ℂ} {ζ} (h : AuxNs400 L J θ M R ζ) (l : R ≤ R') : AuxNs400 L J θ M R' ζ :=
  have k : ∀ {κ : Type} {P : MvPolynomial κ ℤ}, aux_sym_1601 R P → aux_sym_1601 R' P := fun p => ⟨p.1.trans l, fun m => (p.2 m).trans (Int.ofNat_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ a => ⟨a.1, a.2.1.trans l, a.2.2⟩, h.ne, h.sep, h.alg.imp fun _ a => ⟨a.1, k a.2.1, a.2.2⟩,
    h.eqn.imp fun _ a => a.imp fun _ a => ⟨fun P p => k (a.1 P p), a.2⟩⟩
theorem aux_le_lem_10362 {F : ℕ → ℕ} (g : AuxStruct114 F) (h : ∀ R, aux_sym_6058 R → F R ≤ ack 18 R) (s : ℕ) (b : aux_sym_6058 (s + 65536)) : (aux_sym_6872 g b).aux_sym_326 99 ≤ aux_sym_10288 s := by
  have k : ∀ j, (aux_sym_6872 g b).aux_sym_326 j ≤ ack 19 (s + 65536 + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((aux_sym_6872 g b).aux_decl_289 j).trans_le ((h _ ((aux_sym_6872 g b).aux_sym_8675 j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
  refine (k 99).trans ((ack_mono_right 19 ?_).trans_eq (ack_succ_succ 19 (s + 8)).symm)
  refine le_trans ?_ ((ack_le_ack (show 3 ≤ 19 by omega) (add_add_one_le_ack 20 (s + 7))).trans_eq (ack_succ_succ 19 (s + 7)).symm)
  have := Nat.lt_two_pow_self (n := s)
  rw [ack_three, show 20 + (s + 7) + 1 + 3 = s + 31 by omega, pow_add]
  omega

theorem aux_sym_9352 (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_10622 : auxDef_4396) (aux_sym_6886 : auxDef_11677) (fa : auxDef_9268) (fr : auxDef_12162)
    (ho : complexContinuousNormDef_2) (al : auxDef_9491) (fl : auxDef_9620) (ms : auxDef_2683) (aux_sym_4045 : auxDef_6583) (mv : G.auxDef_5913) {F : ℕ → ℕ} (g1 : aux_decl_957 F) (g2 : ∀ R, aux_sym_6058 R → F R ≤ ack 18 R)
    (aux_sym_5355 : auxDef_11663 aux_sym_849) (aux_sym_3129 : aux_sym_3415 F) (aux_sym_3409 : aux_sym_6369 F) (aux_sym_2765 : auxDef_13442 F) : AuxNs92 := fun n L J M s m aux_sym_10448 M0 aux_sym_7414 aux_sym_7035 => by
  have g := g1.toAuxStruct114
  have b : aux_sym_6058 (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (aux_sym_6872 g b).aux_sym_326 i := fun i => le_self_add.trans ((aux_sym_6872 g b).up (Nat.zero_le i))
  have aux_sym_8008 : ∀ i, aux_sym_270 L ((aux_sym_6872 g b).aux_sym_326 i) := fun i => ⟨aux_sym_10448.1.trans (o i), fun a j k => (aux_sym_10448.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', aux_sym_7167, aux_sym_4350⟩ := aux_sym_3129 n L _ b (aux_sym_8008 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : AuxStruct54, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ aux_sym_7167⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : aux_sym_2788 D ((aux_sym_6872 g b).aux_sym_326 1) := ⟨(aux_sym_6872 g b).aux_sym_8675 1, aux_sym_8008 1, aux_sym_4350⟩
  obtain ⟨E, e, h, aux_sym_3644⟩ := aux_exists_lem_74 sd
  replace sd := aux_lem_30134 sd ((aux_sym_6872 g b).up (j := 2))
  replace aux_sym_3644 := aux_lem_30134 aux_sym_3644 (aux_sym_5 (aux_sym_6872 g b) _ 2)
  have l : AuxNs34 M ((aux_sym_6872 g b).aux_sym_326 2) := ⟨M0, aux_sym_7414, aux_sym_7035.trans (o 2)⟩
  obtain ⟨S, N, aux_sym_6833⟩ := aux_exists_lem_475 aux_sym_5355
  obtain ⟨a, a1, r, θ, ζ, z, aux_sym_1403, aux_sym_8248⟩ := aux_sym_2765 D _ M _ sd (aux_sym_6833 D) l
  obtain ⟨c, k, x1, aux_sym_9368, aux_sym_9616⟩ := aux_sym_3409 D _ M _ sd (aux_sym_6833 D) l
  obtain ⟨c', k', aux_sym_2778, y2, h_step_28263⟩ := aux_sym_3409 E _ M _ aux_sym_3644 (aux_sym_6833 E) l
  have aux_sym_4428 := aux_le_lem_10362 g g2 s b
  have up : aux_sym_849 ((aux_sym_6872 g b).aux_sym_326 2) ≤ (aux_sym_6872 g b).aux_sym_326 3 := (g1.aux_sym_1305 _).trans ((aux_sym_6872 g b).aux_decl_289 2).ge
  refine ⟨r, (mv _ _ J m _ aux_sym_7167 M _ r θ ζ _ (of_complex_lem_343 aux_sym_1403 (((aux_sym_6872 g b).aux_decl_289 2).ge.trans ((aux_sym_6872 g b).up.trans aux_sym_4428)))
    fun d K f t p v => ?_).imp fun _ w => ⟨ζ, w⟩⟩
  have := aux_lem_28011 g b
  have : aux_sym_2733 (aux_sym_6872 g b) a 3 := ⟨a1.trans ((aux_sym_6872 g b).aux_decl_289 2).ge⟩
  have : aux_sym_2733 (aux_sym_6872 g b) (A 1 ((aux_sym_6872 g b).aux_sym_326 3)) 4 := ⟨aux_sym_4865 g b 3 1 le_rfl⟩
  have aux_sym_6807 : A 9 ((aux_sym_6872 g b).aux_sym_326 2) ≤ (aux_sym_6872 g b).aux_sym_326 30 := aux_sym_4865 g b 2 28 le_rfl
  have d0 := (aux_lem_4984 f).2
  have y : 3 ≤ aux_sym_10288 s * d := le_trans (by decide) ((((aux_sym_6872 g b).aux_sym_8675 99).trans aux_sym_4428).trans (Nat.le_mul_of_pos_right _ d0))
  have aux_sym_1771 := fun p (v : Over D.L D.y₀ θ K p) => (aux_sym_8248 K t 1 _).1 (of_complex_lem_707 lv fa ho aux_sym_1403 v)
  have mt : ∀ p ∈ D.X, aux_sym_6948 D.L D.y₀ (D.aux_decl_364 p) p := fun p u => ⟨⟨(L.aux_lem_32166 u).2.1, u, (L.aux_lem_32166 u).2.2⟩, fun _ w => sInf_le ⟨w.1, w.2.2⟩⟩
  refine ⟨?_, fun U φ i j w => ?_⟩
  · obtain ⟨γ, i, j⟩ := aux_lem_25898 n1 aux_sym_6806 lv aux_sym_10622 aux_sym_6886 fr al ms l sd ((S.C D).base M M0 aux_sym_7414).1 x1 f
      (IntermediateField.adjoin_simple_le_iff.2 t z) (aux_sym_1771 p v)
    replace j := aux_sym_5562.mono j ((aux_sym_6826 y ((Nat.pow_le_pow_left (Nat.mul_le_mul_right d ((aux_sym_9616 _).trans ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428))) k).trans
      (Nat.pow_le_pow_right (by omega) (aux_sym_9368.trans (aux_sym_5 (aux_sym_6872 g b) _ 30)))) aux_sym_6807).trans
        (Nat.pow_le_pow_right (by omega) ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428)))
    refine ⟨γ, i, {t | aux_sym_7755 t ∈ D.aux_decl_364 (aux_sym_47 γ p) ∧ ∀ i, |t i| ≤ ((aux_sym_10288 s * d) ^ aux_sym_10288 s : ℕ)}, fun t u i => by exact_mod_cast u.2 i,
      (congrArg (aux_sym_6948 D.L D.y₀ · _) (le_antisymm (Submodule.span_le.2 (forall_mem_image.2 fun _ => And.left))
        (aux_sym_5562.aux_sym_294 j fun t u w => Submodule.subset_span ⟨t, ⟨u, w⟩, rfl⟩))).mpr (mt _ (aux_sym_9938 lv i v.1))⟩
  · obtain rfl := i.unique (mt p v.1)
    obtain ⟨K', f1, f2, aux_sym_2616⟩ := aux_le_lem_6190 fl ((aux_sym_6872 g b).aux_sym_8675 3) f
    have aux_sym_1403 : ∀ {V}, AuxNs6792 D.X ((S.C D).θ M) K (a * 1) V → AuxNs6792 D.X ((S.C D).θ M) K' (a * 1) V := fun u =>
      u.imp fun _ u => ⟨fun P q => ⟨(u.1 P q).1, fun m => f2 ((u.1 P q).2 m)⟩, u.2⟩
    have q := (aux_iff_lem_1557 h _ _).2 ⟨v.1, w.1⟩
    obtain ⟨γ, i, u⟩ := aux_lem_25898 n1 aux_sym_6806 lv aux_sym_10622 aux_sym_6886 fr al ms l aux_sym_3644 ((S.C E).base M M0 aux_sym_7414).1 aux_sym_2778 f1 (aux_sym_2616 _ (aux_lem_27089 (N.nm E M _ aux_sym_3644 l).ζ up))
      (aux_sym_8597 dq lv N h sd aux_sym_3644 l (aux_lem_4984 f1).1 (fun t o => aux_sym_2616 t (aux_lem_27089 o up)) q (aux_sym_1403 (aux_sym_1771 p v)) (aux_sym_1403 (aux_sym_1771 _ w)))
    obtain ⟨α, -, β, -, rfl⟩ := (aux_iff_lem_81 h lv aux_sym_7414 γ).1 i
    refine (den lv aux_sym_6849 aux_sym_4045 h aux_sym_3644 j q i u).imp fun T t => ⟨t.1, t.2.1.trans ((aux_sym_6826 y (aux_sym_6826 y ((Nat.pow_le_pow_left ?_ k').trans
      (Nat.pow_le_pow_right (by omega) (y2.trans (aux_sym_5 (aux_sym_6872 g b) _ 30)))) aux_sym_6807) aux_sym_6807).trans
        (Nat.pow_le_pow_right (by omega) ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428))), t.2.2⟩
    rw [mul_comm d, ← mul_assoc]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul_right _ (h_step_28263 1)).trans ((aux_sym_5 (aux_sym_6872 g b) _ 99).trans aux_sym_4428))
theorem top (n1 : aux_sym_9078.F.aux_sym_10678) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (lv : F.aux_sym_3085) (aux_sym_6849 : F.aux_sym_11004) (aux_sym_10622 : auxDef_4396) (aux_sym_6886 : auxDef_11677) (fa : auxDef_9268) (fr : auxDef_12162)
    (ho : complexContinuousNormDef_2) (al : auxDef_9491) (fl : auxDef_9620) : auxDef_6280 := fun aux_sym_8947 aux_sym_7649 ms aux_sym_4045 mv _ ok =>
  aux_sym_9352 n1 aux_sym_6806 dq lv aux_sym_6849 aux_sym_10622 aux_sym_6886 fa fr ho al fl ms aux_sym_4045 mv ok.aux_sym_8744.1 ok.aux_sym_8744.2 ok.aux_sym_5355 ok.aux_sym_3129 (aux_sym_3409 aux_sym_8947 aux_sym_7649 ok)

end aux_sym_4729.G
