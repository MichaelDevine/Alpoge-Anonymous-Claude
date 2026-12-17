import Proofs.IntermediateField.IntermediateFieldMvpolyRingHomLe5
import Proofs.NumberField.NumberFieldMvpolyMatrixLe49
import Proofs.MvPolynomial.MvpolyMatrixDetLe40

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.Z
open aux_sym_6671 aux_sym_6671.Z aux_sym_6671.H aux_sym_6671.Z.AuxNs34 MvPolynomial
open aux_sym_9078.F (aux_sym_4014 mvpolyIdealComplexDef_8 aux_sym_138)
open aux_sym_2832.aux_sym_7288 (complexDef_631 finrankLogDef_3)
open Module (finrank)
theorem mvpoly_complex_mem_of_finset_lem_6 {κ ι : Type} [Fintype κ] {R : ℕ} (b : aux_sym_6058 R) (n : Fintype.card κ ≤ R) (e : ι → κ) {T : Finset ι} (c : T.card ≤ R) :
    AuxNs30 (A 1 R) (∏ j ∈ T, X (e j) : MvPolynomial κ ℂ) := of_mvpoly_lem_194 (AuxNs924.prod_mem_lem_28 n c fun _ _ => AuxNs924.aux_sym_10128 (K.P.aux_sym_105 b) _) (AuxNs924.aux_le_lem_5047 b)
theorem aux_ne_zero_lem_353 {κ α : Type} {θ : α → κ → ℂ} {p c} {T : Finset κ} (t : ∏ j ∈ T, θ p j ≠ 0) (n : θ p c ≠ 0) : ∏ j ∈ T, aux_sym_138 θ c p j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j m => div_ne_zero (Finset.prod_ne_zero_iff.1 t j m) n
theorem card_le_of_complex_norm_lem_2 {D : AuxStruct54} {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 T p c} {B : ℝ} (m : T ∈ 𝒯) (n : θ p c ≠ 0)
    (t : ∏ j ∈ T, aux_sym_138 θ c p j ≠ 0) (h : ∀ j, ‖aux_sym_138 θ c p j‖ ≤ B) (h' : ‖(∏ j ∈ T, aux_sym_138 θ c p j)⁻¹‖ ≤ B) :
    1 ≤ B ^ (T.card + 1) * complexNormFinsetDef_15 D θ 𝒯 p := by
  have n0 := norm_pos_iff.2 n
  have n1 := n0.trans_le (norm_le_pi_norm _ c)
  have aux_sym_9577 := (norm_nonneg _).trans h'
  have a : ‖θ p‖ ≤ B * ‖θ p c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (div_le_iff₀ n0).1 ((norm_div _ _).ge.trans (h j))
  have b : ‖∏ j ∈ T, aux_sym_138 θ c p j‖ ≤ B ^ T.card * ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖ := by
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [aux_sym_138, norm_div, ← mul_div_assoc, div_le_div_iff₀ n0 n1]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg (θ p j))]
  rw [← norm_one (α := ℂ), ← inv_mul_cancel₀ t, norm_mul, pow_succ', mul_assoc]
  exact mul_le_mul h' (b.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun T => ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖)
    (fun _ _ => by positivity) m) (by positivity))) (norm_nonneg _) aux_sym_9577
theorem aux_decl_348 {h l r : ℝ} {a b c d : ℕ} (aux_sym_6612 : 0 ≤ r) (h1 : h ≤ a * l) (h2 : l ≤ (d + 2) ^ b * (r + 1)) (e : a + b + 1 ≤ c) :
    h * d ≤ (d + 2) ^ c * (r + 1) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have a1 : (a : ℝ) ≤ (d + 2) ^ a := by exact_mod_cast (Nat.lt_pow_self (by omega)).le
  have := mul_le_mul ((h1.trans (mul_le_mul_of_nonneg_left h2 a.cast_nonneg)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
    (show (d : ℝ) ≤ d + 2 by linarith) d0 (by positivity)
  exact (this.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by positivity))
theorem aux_sym_341 {x y z G : ℕ} (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + 1 ≤ A 1 G ∧ x * y ≤ A 1 G ∧ x + (y + 1) * (z * z) ≤ A 1 G :=
  ⟨aux_sym_1134 (by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]), aux_sym_1134 (by nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]),
    aux_sym_1134 (by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul b (Nat.mul_le_mul c c)])⟩
theorem aux_le_lem_744 {F : ℕ → ℕ} (g : AuxStruct114 F) {R i : ℕ} (h : i ≤ 2 ^ R) : F^[25] ((F^[60])^[i] (F^[9] R)) ≤ aux_sym_17 (aux_sym_8270 F) R := by
  have : 2 ^ R ≤ aux_sym_8270 F R := (aux_sym_9569 (by omega) (by omega)).trans ((aux_le_lem_302 g (by omega) R).trans (aux_lem_14776 (j := 1) g (by omega) R))
  have := @Nat.one_le_two_pow R
  rw [aux_sym_17, ← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact (aux_lem_14776 g (by omega) R).trans_eq (congrFun (Function.iterate_mul F 99 _) R)
attribute [local irreducible] A
theorem aux_decl_53 (aux_sym_5807 : AuxNs4880) (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (aux_sym_2616 : aux_sym_2859.aux_sym_10335) : auxDef_5894 := by
  intro aux_sym_8571 aux_sym_7987 aux_sym_4680 aux_sym_7902 aux_sym_4440 aux_sym_5449 plus aux_sym_2405 aux_sym_2989 D C c F R g aux_sym_4897
  classical
  refine ⟨_, le_rfl, fun y k _ r hi hr => ?_⟩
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
  obtain ⟨k', _, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_sym_2989 D C _ M a 𝒜 (bG 20) (aux_sym_5109.mono (up (by omega))) y k r hi hr x hx (aux_sym_4935 n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun aux_sym_9215 c₁).symm.trans (by rw [aux_sym_138, u, div_zero])))) (congrFun aux_sym_9215)) c₀
  have aux_sym_6612 : 0 ≤ r := by simpa using hr ∅ (by simp)
  obtain ⟨h, Ξ, m, l, e, B, b, h_step_47590⟩ := h_step_47590
  have key := aux_sym_5449 s _ _ _ _ (bG 13) (aux_sym_3979.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, aux_sym_5336 j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (h_step_3313 p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (aux_sym_341 (aux_sym_8754 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq h_step_5113), h_step_47590⟩ aux_sym_2778 (complex_iff_of_intermediate_field_lem.2 (by
        rw [← y2] at ind; exact aux_lem_27666 ind (st 8 13 (by omega) (by omega)))) fun z a => aux_sym_5555 z (aux_lem_7231 a (st 7 13 (by omega) le_rfl))
  exact aux_sym_6671.Z.aux_sym_1601.aux_lem_484 h0 aux_sym_2616 hi n₁ (by positivity) (aux_decl_348 aux_sym_6612 ((congrArg complexDef_631 y2).ge.trans key) aux_sym_3657
    (((aux_sym_341 (st 8 13 (l := 24) (by omega) (by omega)) (st 4 20 (by omega) le_rfl) le_rfl).1.trans (st 1 24 (by omega) le_rfl)).trans fin))
end aux_sym_4729.Z
