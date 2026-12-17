import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe68
import Proofs.General.AuxLemmas1689

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H aux_sym_6671.Z.AuxNs34 MvPolynomial
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8 aux_sym_138)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
theorem aux_le_lem_5663 {F : ℕ → ℕ} (g : AuxStruct114 F) (R : ℕ) : aux_sym_17 (aux_sym_8270 F) (F R) ≤ aux_sym_17 (aux_sym_8270 (aux_sym_8270 F)) R := by
  have g1 := N.aux_lem_10807 g
  have a : F R ≤ aux_sym_8270 F R := aux_lem_14776 g (j := 1) (by omega) R
  have b : aux_sym_8270 F (F R) < aux_sym_8270 (aux_sym_8270 F) R := ((lt_ack_right 6 _).trans_le ((Function.iterate_one (ack 6) ▸ aux_le_lem_302 g1 (j := 1) (by omega) _ :
    ack 6 (aux_sym_8270 F (F R)) ≤ _).trans (g1.mono (g1.mono a)))).trans_le (aux_lem_14776 g1 (j := 3) (by omega) R)
  exact ((g1.mono.iterate _ a).trans (aux_lem_14776 g1 (j := aux_sym_8270 F (F R) + 1) (b.trans_le (Nat.le_mul_of_pos_left _ (by omega))) R)).trans_eq
    (congrFun (Function.iterate_mul (aux_sym_8270 F) 99 _) R)
attribute [local irreducible] A
theorem aux_lem_2726 (aux_sym_5807 : AuxNs4880) (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) (f1 : aux_sym_2859.aux_sym_5369) (r2 : numberFieldPrimeComplexDef) (ga : AuxNs6879) (aux_sym_9054 : AuxNs5875.intermediateFieldNumberFieldFinrankDef_14) (aux_sym_8571 : auxDef_13442) (aux_sym_7987 : complexDef_104)
    (aux_sym_4680 : auxDef_6252) (aux_sym_7902 : auxDef_7525) (aux_sym_4440 : auxDef_9806) (aux_sym_5449 : complexDef_655) (plus : auxDef_6612) (aux_sym_2405 : auxDef_11346) (aux_sym_5789 : auxDef_9714) {D : AuxStruct54} {C : D.AuxNs171} {c F R} (g : AuxStruct114 F)
    (aux_sym_4897 : aux_decl_639 C c F R) {y} {k : AuxStruct297} [NumberField k] {ξ} {r : ℝ} (aux_sym_3843 : AuxNs1671.complexDef_542 C y k ξ) (hr : aux_sym_2832.aux_sym_7288.aux_sym_7418 k (aux_sym_9380 C y) r) :
    aux_sym_2832.aux_sym_7288.ht ξ ≤ aux_sym_17 (aux_sym_8270 F) R * (finrankLogDef_3 k + r + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  obtain ⟨hi, hξ⟩ := aux_sym_3843
  obtain ⟨h_step_33566, sz, -⟩ := aux_sym_4897.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((aux_sym_5404 C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, aux_sym_8863, ind⟩ := aux_sym_8571 _ (aux_sym_138 (C.θ 3) c₁ y) F^[60] (F^[9] R) (aux_lem_12693 h_step_33566 (aux_lem_14776 g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (aux_le_lem_302 g (by omega) n).trans (aux_lem_14776 (j := 1) g (by omega) n)
  have aux_sym_2847 : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := aux_le_lem_744 g (hi'.trans (Nat.pow_le_pow_right two_pos aux_sym_2847))
  have h_step_12746 : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (aux_lem_14776 g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin h_step_12746
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact aux_lem_14776 g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact aux_sym_5572 g t j Y h) (up h')
  have aux_sym_3415 : Y = G 0 := hG 0
  have h_step_5113 : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [aux_sym_3415] at pre h_step_12746
  have aux_sym_8754 : ∀ j, R ≤ G j := fun j => (aux_lem_14776 g (Nat.zero_le 9) R).trans (h_step_12746.trans (up j.zero_le))
  have bG := fun j => aux_lem_12693 h_step_33566 (aux_sym_8754 j)
  have cr := fun j => aux_sym_2847.trans (aux_sym_8754 j)
  obtain ⟨_, _, _, l1, -⟩ := aux_sym_4897.fin 1 one_pos
  have aux_sym_7769 := aux_lem_16257 (aux_sym_2405 D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((aux_sym_341 le_rfl (Nat.zero_le R) le_rfl).1.trans (aux_le_lem_302 g (by omega) R))).trans
    ((aux_lem_14776 (j := 2) g (by omega) R).trans h_step_12746))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := aux_sym_7769 _ _ _ _ (aux_sym_7902 s _ η I _ (bG 1) (cr 1) pre _ aux_sym_8863 (aux_lem_27666 ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (aux_sym_5404 C).model.aux_sym_4076 p₀ hp₀
  have aux_sym_10075 := T.card_le_univ.trans aux_sym_2847
  obtain ⟨τ, h_step_31902, h_step_21510⟩ := aux_sym_4440 s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((aux_sym_341 (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.aux_decl_130 aux_sym_7987 (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨of_mvpoly_lem_194 (mvpoly_complex_mem_of_finset_lem_6 (bG 0) (cr 0) id (aux_sym_10075.trans (aux_sym_8754 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using aux_ne_zero_lem_353 t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.AuxNs366.aux_sym_7063 _ _ _ (bG 1) (cr 1) aux_sym_7769).2.2 τ (fun z a => h_step_31902 z (aux_mem_lem_1340 a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have h_step_39350 : ∏ j ∈ T, aux_sym_138 (C.θ 3) c₁ p' j = τ (∏ j ∈ T, aux_sym_138 (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := card_le_of_complex_norm_lem_2 hT n' (h_step_39350.trans_ne ((map_ne_zero τ).2 (aux_ne_zero_lem_353 t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact h_step_21510 (.inl j)) (by
    rw [h_step_39350, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using h_step_21510 (.inr ()))
  obtain ⟨γ, hγ, aux_sym_10448⟩ := (aux_sym_4897.con p' hp').2
  have pr := aux_lem_1605 (aux_sym_5404 C) hγ hp'
  have e1 : mvpolyIdealComplexDef_8 aux_sym_4014 (aux_sym_138 (C.θ 3) c₁ (aux_sym_47 γ p')) = mvpolyIdealComplexDef_8 aux_sym_4014 (aux_sym_138 (C.θ 3) c₁ p₀) := by
    rw [show aux_sym_138 (C.θ 3) c₁ (aux_sym_47 γ p') = aux_sym_138 (C.θ 3) c₁ p' from funext (aux_lem_26092 pr c₁), e', eq_of_ring_hom_complex_lem_102 τ h_step_31902]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((aux_sym_341 (aux_sym_9569 (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((aux_sym_10075.trans (aux_sym_8754 2)).trans (aux_le_lem_2368 1 _))
    (by omega))) ((aux_sym_8754 2).trans ((aux_le_lem_2368 1 _).trans (aux_le_lem_2368 1 _))) le_rfl).2.1.trans_eq (by rw [aux_eq_lem_9196, aux_eq_lem_9196])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, aux_sym_5109, p0, h_step_47590⟩ := plus D C c F R g aux_sym_4897 _ (aux_sym_3705 hγ hp') c₁ s (G 3) I ((aux_lem_28682 pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left aux_sym_10448 (by positivity))))
    (pre.aux_decl_157 e1).aux_decl_33
  replace aux_sym_5109 := aux_sym_5109.mono h_step_12746
  replace pre := pre.aux_decl_157 (e2.trans e1)
  obtain ⟨L, aux_sym_2105⟩ := aux_sym_5109.lv
  have h_step_3313 := fun x => aux_sym_6671.Z.aux_sym_360.aux_eq_lem_5447 (c₀ := c₀) aux_sym_2105 c₁ x
  have aux_sym_8859 : (aux_sym_36 C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = aux_sym_138 (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (h_step_3313 p)
  have pm : AuxStruct28 (G 2) (aux_sym_36 C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [AuxStruct28, aux_sym_8859]
    exact ⟨pre.1, fun j => (aux_sym_7987 s _ _ I _ (bG 1) (cr 1) pre _ (aux_lem_11134 ((aux_sym_2405 D C _ _ _ _ (bG 0) aux_sym_5109 c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := aux_sym_5109.sz.1
  have aux_sym_3979 : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (aux_sym_341 (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (aux_sym_6671.Z.aux_sym_360.aux_decl_259 L C).model.aux_sym_4076 p hp
  obtain ⟨y', aux_sym_2778, y2, h_step_28263⟩ := pm.ext aux_sym_7987 (bG 2) (aux_sym_3979.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨of_mvpoly_lem_194 (mvpoly_complex_mem_of_finset_lem_6 (bG 1) aux_sym_3979 _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact aux_ne_zero_lem_353 t1 p0⟩) aux_sym_4680 (K.P.aux_sym_105 (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := aux_sym_138 (C.θ 3) c₁ y) (by rw [h_step_3313, aux_sym_3093, e2.trans e1]; exact aux_sym_8863) (aux_lem_27666 ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (aux_sym_5807 D C M _ 𝒜 c₀ L p hp p0).1 y' aux_sym_2778 ⟨T', hT', by simpa only [map_prod, eval_X] using h_step_28263 ()⟩
  have aux_sym_9215 := (h_step_3313 x).symm.trans y2
  obtain ⟨k', _, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := AuxNs1671.R.aux_sym_8053.aux_lem_32752 wt f1 r2 ga K.AuxNs366.aux_sym_4696 aux_sym_5789 aux_sym_9054 (bG 20) (aux_sym_5109.mono (up (by omega))) hi hr hx (aux_sym_4935 n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun aux_sym_9215 c₁).symm.trans (by rw [aux_sym_138, u, div_zero])))) (congrFun aux_sym_9215))
  obtain ⟨h, Ξ, m, l, e, B, b, h_step_47590⟩ := h_step_47590
  have key := aux_sym_5449 s _ _ _ _ (bG 13) (aux_sym_3979.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, aux_sym_5336 c₀ j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (h_step_3313 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (aux_sym_341 (aux_sym_8754 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq h_step_5113), h_step_47590⟩ aux_sym_2778 (complex_iff_of_intermediate_field_lem.2 (by
        rw [← y2] at ind; exact aux_lem_27666 ind (st 8 13 (by omega) (by omega)))) fun z a => aux_sym_5555 z (aux_lem_7231 a (st 7 13 (by omega) le_rfl))
  have n1 : Fintype.card (Fin (C.r 3)) ^ 2 * (A 70 (G 13) * A 32 (G 20)) ≤ aux_sym_17 (aux_sym_8270 F) R := ((AuxNs4961.aux_sym_255 (j := 1) (bG 24)
    (AuxNs4961.aux_sym_9569 (j := 0) (bG 24) (AuxNs4961.aux_sym_151 (cr 24)) (AuxNs4961.aux_sym_2745 (bG 24) (by decide))) (AuxNs4961.aux_sym_255 (j := 0) (bG 24)
      (AuxNs4961.aux_sym_151 (st 8 13 (by omega) (by omega))) (AuxNs4961.aux_sym_151 (st 4 20 (by omega) le_rfl)))).trans (st 1 24 (by omega) le_rfl)).trans fin
  refine (((h0.1 _ (aux_sym_138 (C.θ 3) c₁ y)).2.2.2 k ξ (fun z => div_ne_zero n₁ n₁ (congrFun z c₁))
    fun i => (hξ i).trans (div_div_div_cancel_right₀ n₁ _ _).symm).2.trans (mul_le_mul_of_nonneg_left (((congrArg complexDef_631 y2).ge.trans key).trans
      (mul_le_mul_of_nonneg_left aux_sym_3657 (Nat.cast_nonneg _))) (sq_nonneg _))).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 n1) (add_nonneg (add_nonneg (aux_sym_6671.Z.aux_sym_1601.le_of_number_field_lem_77 k) (AuxNs1671.R.aux_sym_8053.aux_le_lem_9073 hr)) (sq_nonneg _))))
  push_cast
  ring
theorem aux_lem_27832 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) (o : AuxNs366.AuxStruct3) : AuxNs5875.auxDef_5894 := fun aux_sym_9054 F S g _ aux_sym_4897 D R sd y k _ ξ t p w => by
  obtain ⟨c, h⟩ := aux_sym_4897 D R sd
  have aux_sym_407 := K.AuxNs3201.aux_sym_407 K.AuxNs366.aux_sym_8293 K.AuxNs366.aux_sym_4696 K.AuxNs366.aux_sym_8548 K.AuxNs366.aux_lem_10622 K.AuxNs366.aux_lem_6471
  have aux_sym_5807 := AuxNs34.aux_sym_5807 o.cn o.aux_sym_1771 o.a2 aux_sym_6671.Z.A.aux_lem_14740 (AuxNs34.aux_sym_7594 o.hk o.pc)
  have sp := AuxNs6209.aux_sym_4680 o.p1 o.p2
  have eq := MvpolyPolyNs57.aux_sym_7987 o.p1 o.p2 o.aux_sym_838
  have aux_sym_5721 := AuxNs2539.aux_sym_1820 aux_sym_407 o.f1 o.a2 o.p1 o.aux_sym_838
  exact (aux_lem_2726 aux_sym_5807 o.h0 wt o.g1 aux_sym_6671.Z.A.aux_lem_2220 (AuxNs34.aux_sym_7594 o.hk o.pc) aux_sym_9054 (AuxNs6209.aux_lem_23040 o.aux_sym_1524) eq sp (MvpolyPolyNs57.aux_sym_7902 o.p1 o.p2 o.aux_sym_838 sp) (AuxNs2539.aux_sym_4440 o.a2 o.p1 o.p2)
    (AuxNs2199.aux_lem_22971 o.h0 o.f1 o.p1 o.aux_sym_838 o.aux_sym_9137 AuxNs2714.aux_sym_1982 eq sp (AuxNs2740.aux_lem_7609 o.aux_sym_1524 o.a2 o.f1 o.p1)
      (AuxNs2607.aux_sym_5995 o.f1 (AuxNs1202.aux_sym_4955 aux_sym_5721 aux_sym_407 K.AuxNs366.aux_sym_8293 K.AuxNs366.aux_lem_10622) aux_sym_5721) AuxNs2539.aux_lem_90 (AuxNs2539.aux_sym_6499 o.p1 o.aux_sym_838))
    (aux_sym_360.aux_decl_306 o.aux_sym_5355 o.cn (aux_sym_9554.aux_sym_525 (aux_sym_6671.Z.AuxNs366.aux_lem_9457 o.cn o.aux_sym_1771 o.aux_sym_6249) o.cn) (AuxNs34.aux_sym_7063 o.aux_sym_5355 o.ci) (MvpolyPolyNs42.aux_sym_5929 o.t1 L.aux_lem_6194 L.aux_lem_11768 o.aux_sym_3953 o.aux_sym_866 o.aux_sym_3354)
      aux_sym_5807 AuxNs3024.pow AuxNs3024.aux_lem_26603 AuxNs3024.aux_lem_2995 (AuxNs5188.aux_lem_15109 o.cn) AuxNs2087.aux_lem_23780) AuxNs3119.aux_sym_2405 (AuxNs3119.aux_sym_5789 (AuxNs34.aux_sym_2410 o.cn o.aux_sym_1771 aux_sym_6671.Z.A.den aux_sym_6671.Z.A.aux_sym_8639))
    g.toAuxStruct114 h p w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_5663 g.toAuxStruct114 R))
      (add_nonneg (add_nonneg (aux_sym_6671.Z.aux_sym_1601.le_of_number_field_lem_77 k) (AuxNs1671.R.aux_sym_8053.aux_le_lem_9073 w)) (sq_nonneg _)))
end aux_sym_4729.Z
