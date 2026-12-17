import Proofs.MvPolynomial.MvpolyMatrixComplex102

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs3530
open Matrix aux_sym_6671 aux_sym_6671.AuxStruct54 AuxNs475 Filter

theorem aux_decl_495 {c t : ℕ} (B : aux_sym_6058 t) (l : c ≤ t) (k : ℕ) : (fun t => A 10 (t + c))^[k] t ≤ A (11 * k) t := by
  induction k with
  | zero => exact le_rfl
  | succ k h =>
    rw [Function.iterate_succ_apply']
    exact (aux_lem_23026 10 (AuxNs4961.ad B h (AuxNs4961.aux_sym_151 l))).trans_eq (AuxNs4961.aux_eq_lem_6854.trans (congrArg (A · t) (by ring)))
theorem aux_le_lem_6640 {c t : ℕ} (B : aux_sym_6058 t) (l : c ≤ t) : aux_sym_17 (aux_sym_8270 fun t => A 10 (t + c)) t ≤ ack 7 (ack 7 (A 1 t)) := by
  have h : aux_sym_8270 _ t ≤ _ := aux_decl_495 B l 99
  unfold aux_sym_17
  generalize aux_sym_8270 (fun t => A 10 (t + c)) t = y at h ⊢
  rw [aux_sym_8270, ← Function.iterate_mul]
  refine (aux_decl_495 B l _).trans ((J.aux_le_lem_4610 6 _ _).trans (J.aux_decl_43 7 ?_))
  rw [← mul_assoc]
  exact (AuxNs4961.ad B (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) h)).trans ((J.aux_le_lem_4610 6 _ _).trans
    (J.aux_decl_43 7 (AuxNs4961.ad (j := 0) B le_rfl (AuxNs4961.aux_sym_2745 B (by decide)))))

theorem aux_lem_11168 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (F S) : auxDef_11279 F S := fun aux_sym_5862 li ac g aux_sym_6833 ge aux_sym_9570 re D C M R sd c l => by
  obtain rfl : C = S.C D := c.2.trans (aux_sym_6833 D).2.symm
  obtain ⟨K, ζ, z, b₀, aux_sym_3389, i⟩ := aux_sym_9570 D M R sd l
  have r := J.aux_le_lem_12 g.toAuxStruct114
  have B : aux_sym_6058 (F R) := sd.1.trans (r R)
  have n1 : D.n ≤ F R := sd.2.1.1.trans (r R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (AuxNs4961.aux_le_lem_8047 h).trans (g.le x)
  have aux_sym_6272 : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (g.aux_sym_1305 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have aux_sym_8407 : F R ≤ b := hb ▸ AuxNs4961.aux_sym_151 le_rfl
  have aux_sym_6691 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have aux_sym_5404 : F b ≤ aux_sym_8270 F R := (g.mono aux_sym_6691).trans (J.aux_lem_28344 g.toAuxStruct114 (a := 3) (by decide) R)
  have B' : aux_sym_6058 b := B.trans aux_sym_8407
  have p0 : (0 : ℝ) < F R := Nat.cast_pos.2 (J.aux_sym_233 g.toAuxStruct114 R)
  have aux_sym_6682 : aux_sym_2788 D b := have e := (r R).trans aux_sym_8407
    ⟨B', ⟨n1.trans aux_sym_8407, fun i j k => (sd.2.1.2 i j k).trans (Nat.cast_le.2 e)⟩, fun j =>
      let ⟨P, u, v, w, x⟩ := sd.2.2 j; ⟨P, u, v.trans e, fun i => (w i).trans (Nat.cast_le.2 e), x⟩⟩
  obtain ⟨PP, p1, p2⟩ := finset_card_iff_lem_4 D.n b
  refine ⟨J.aux_sym_233 (J.aux_lem_10807 g.toAuxStruct114) R, PP, 1 / b, p1.trans (((AuxNs4961.aux_sym_9569 B' (AuxNs4961.ad B' (AuxNs4961.aux_sym_255 (j := 0) B' (AuxNs4961.aux_sym_2745 B' (by decide)) le_rfl)
    (AuxNs4961.aux_sym_2745 B' (by decide))) (AuxNs4961.aux_sym_255 B' (AuxNs4961.aux_sym_151 (n1.trans aux_sym_8407)) (AuxNs4961.aux_sym_151 (n1.trans aux_sym_8407)))).trans (fa _ (by decide))).trans aux_sym_5404),
    fun y m => ?_, fun P m => ⟨fun U y N u v w => ?_, of_complex_lem_370 (aux_sym_5862 D M _ _ _ l.1 l.2.1 ((S.C D).base M l.1 l.2.1).1 1 ![ζ] _ b
      (li 1 _ _ B (le_trans (by decide) B) fun i => by rwa [Subsingleton.elim i 0]) (ge D R b sd aux_sym_8407).1
      (ac D _ K M 1 _ _ b i (hb ▸ aux_lem_23026 3 aux_sym_3389)) P ((p2 P).1 m)) (aux_le_lem_9750 ?_)⟩⟩
  · obtain ⟨γ, a, P, u, v⟩ := (re D R sd).1 y m
    obtain ⟨t, t1, t2, aux_sym_9222⟩ := ((re D R sd).2.2 M l.1 l.2.2).2 γ (aux_sym_2902.aux_sym_10111 (one_dvd _) a)
    exact ⟨_, aux_sym_9222, _, (p2 _).2 (aux_lem_1353 (aux_lem_3792 (aux_lem_33152 t1) u) (hb ▸ AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 n1) (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_151 le_rfl) (AuxNs4961.aux_sym_151 le_rfl)))),
      aux_sym_122.aux_sym_10662 t⁻¹ γ y ▸ aux_lem_9548 (aux_sym_4729.F.AuxNs1994.aux_lem_5077 (((lv D 1).1 _).1 (inv_mem t2)).1 v) (one_div_le_one_div_of_le p0 (Nat.cast_le.2 aux_sym_8407))⟩
  · obtain ⟨q, k⟩ := ((aux_sym_10256 D U y v).2.1 N).1 w
    exact ⟨q, fun i j => le_trans (by exact_mod_cast (re D b aux_sym_6682).2.1 U y N q ⟨P, (p2 P).1 m, u⟩ v k i j)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_5404) (sq_nonneg _)), k.2⟩
  · exact (aux_le_lem_6640 B' aux_sym_8407).trans ((aux_sym_6272 _).trans ((g.mono ((aux_sym_6272 _).trans (g.mono ((fa _ (by decide)).trans (g.mono aux_sym_6691))))).trans
      (J.aux_lem_28344 g.toAuxStruct114 (a := 5) (by decide) R)))

theorem aux_lem_27347 : auxDef_9119 := fun aux_sym_5862 li ac ge i0 re aux_sym_2767 D C M M0 aux_sym_7414 => by
  obtain ⟨K, s, ζ, b₀, i⟩ := i0 D C M M0 aux_sym_7414
  obtain ⟨F, f⟩ := li s ζ
  obtain ⟨c, PP, c0, r⟩ := re D M M0
  obtain ⟨K', g⟩ := ge D
  have z : ∀ x : ℤ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  have y : ∀ x : ℝ, ∀ᶠ b : ℕ in atTop, x ≤ b := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨b, ⟨aux_sym_8407, -⟩, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := (g.and ((eventually_ge_atTop (A 3 b₀)).and ((y (1 / c)).and
    (PP.eventually_all.2 fun P _ => show ∀ᶠ b in atTop, aux_sym_4990 b P from
      eventually_all.2 fun i => eventually_all.2 fun j => (z _).and (z _))))).exists
  have p : (0 : ℝ) < b := (one_div_pos.2 c0).trans_le aux_sym_5404
  choose E e using fun P => aux_sym_2767 D P _ (one_div_pos.2 p)
  refine eventually_atTop.1 (((eventually_gt_atTop 0).and ((eventually_ge_atTop PP.card).and ((eventually_ge_atTop (aux_sym_17 (aux_sym_8270 F) b)).and
    (PP.eventually_all.2 fun P _ => y (E P))))).mono fun a ⟨a1, a2, a3, aux_sym_6438⟩ => ⟨a1, PP, 1 / b, a2, fun x m => ?_, fun P m =>
      ⟨fun U x N u v w => (e P U x N u v w).imp fun q k => ⟨fun i j => (k.1 i j).trans
        (mul_le_mul_of_nonneg_right (aux_sym_6438 P m) (sq_nonneg _)), k.2⟩,
      of_complex_lem_370 (aux_sym_5862 D M _ _ _ M0 aux_sym_7414 (C.base M M0 aux_sym_7414).1 s ζ F b f aux_sym_8407 (ac D C K M s ζ _ b i aux_sym_6691) P (aux_sym_9087 P m)) (aux_le_lem_9750 a3)⟩⟩)
  obtain ⟨γ, u, P, v, w⟩ := r x m
  exact ⟨γ, u, P, v, aux_lem_9548 w ((one_div_le p c0).2 aux_sym_5404)⟩

end aux_sym_4729.AuxNs3530
