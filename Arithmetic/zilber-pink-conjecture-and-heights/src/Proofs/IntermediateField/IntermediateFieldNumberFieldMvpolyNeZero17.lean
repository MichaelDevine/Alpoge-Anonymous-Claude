import Proofs.MvPolynomial.MvpolyPolyIdeal53
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe32

set_option autoImplicit false
noncomputable section
namespace AuxNs893.K
open MvPolynomial Finset aux_sym_9078.aux_sym_3096
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le)
open aux_sym_8266 (aux_decl_372)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht)

theorem aux_lem_23796 {α β : Type} [Fintype α] [Fintype β] {R : ℕ} (hR : aux_sym_6058 R) (hα : Fintype.card α ≤ R)
    (hβ : Fintype.card β ≤ R) {a : α → ℂ} {b : β → ℂ} {j : β} (h : ∀ (L : Type) [Field L] [Algebra ℂ L] (y : β → L),
      aux_sym_4578 R (Sum.elim a b) (Sum.elim (fun i => algebraMap ℂ L (a i)) y) → y j = algebraMap ℂ L (b j)) :
    ∃ f : MvPolynomial (Option α) ℤ, aux_sym_4958 f (E 2 R) (2 ^ E 2 R) ∧ aeval (fun o => o.elim (b j) a) f = 0 ∧
      ∃ k, aeval a ((optionEquivLeft ℤ α f).coeff k) ≠ 0 := by
  by_contra! c
  have aux_sym_6612 : 65536 ≤ R := hR
  obtain ⟨L, _, _, x, y, h1, h2⟩ := aux_sym_10533 hR (a := fun o : Option α => o.elim (b j) a) (by simp; omega) hβ b
    (q' := RingHom.ker (aeval fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i)))
    ⟨RingHom.ker_isPrime _, fun P u => by
      have := comp_aeval_apply (fun o : Option α => o.elim Polynomial.X fun i => Polynomial.C (a i))
        (Polynomial.aeval (b j)) P
      rw [RingHom.mem_ker.1 u, map_zero] at this
      exact (congrArg (aeval · P) (_root_.funext fun o => by cases o <;> simp)).trans this.symm, fun f u v => by
      refine (aeval_map_algebraMap ℂ _ f).trans ?_
      rw [aeval_of_mvpoly_option_lem_5, Polynomial.eval₂_eq_sum_range]
      exact sum_eq_zero fun k _ => mul_eq_zero_of_left ((comp_aeval_apply a (Polynomial.C : ℂ →+* _).toIntAlgHom _).symm.trans
        (by rw [c f u v k, map_zero])) _⟩
  have x1 : ∀ o v, x o = algebraMap ℂ L v ↔ o.elim Polynomial.X (fun i => Polynomial.C (a i)) = Polynomial.C v :=
    fun o v => by
      have := h2 (X o - C v)
      rwa [RingHom.mem_ker, map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, sub_eq_zero, sub_eq_zero] at this
  have aux_sym_9368 := h1.2 (X (.inl none) - X (.inr j)) (((aux_sym_4958.X _).aux_sym_60 (aux_sym_4958.X _)).mono (by omega) (by
    rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega))) (by simp)
  rw [map_sub, aeval_X, aeval_X, sub_eq_zero] at aux_sym_9368
  refine Polynomial.X_ne_C _ ((x1 none _).1 (aux_sym_9368.trans (h L y ?_)))
  convert h1.comp le_rfl (Sum.map some id) using 1
  · exact _root_.funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  · exact _root_.funext (Sum.rec (fun i => ((x1 (some i) _).2 rfl).symm) fun _ => rfl)

open IntermediateField in
theorem aux_le_lem_9591 {k : Type} [Field k] [Algebra k ℂ] {D : ℕ} (s : Finset ℂ) (h : ∀ x ∈ s, IsIntegral k x ∧
    (minpoly k x).natDegree ≤ D) : Module.finrank k (adjoin k (s : Set ℂ)) ≤ D ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot, card_empty, pow_zero]
  | insert x s hx ih =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem hx, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h x (mem_insert_self _ _)).1).trans_le
      (h x (mem_insert_self _ _)).2) (ih fun y v => h y (mem_insert_of_mem v)))

theorem aux_sym_8026 {k : AuxStruct297} [NumberField k] {ι : Type} [Fintype ι] (y : ι → k) : ht y = ∑ i, aux_decl_372 (y i) := by
  simp only [ht, aux_sym_8266.G.aux_lem_28578 k, ← mul_sum]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

theorem aux_lem_11135 {k : AuxStruct297} [NumberField k] {α : Type} [Fintype α] {Y T : ℕ} (y : α → k) {u : ℂ}
    {f : MvPolynomial (Option α) ℤ} (hα : Fintype.card α ≤ Y) (h1 : aux_sym_4958 f Y (2 ^ Y))
    (h2 : aeval (fun o : Option α => o.elim u fun i => (y i : ℂ)) f = 0)
    (h3 : ∃ n, aeval (fun i => (y i : ℂ)) ((optionEquivLeft ℤ α f).coeff n) ≠ 0)
    (hT : ((Y + 1) ^ 2 + 1) ^ Y * 2 ^ (Y + 1) ^ 2 ≤ T) :
    (IsIntegral k u ∧ (minpoly k u).natDegree ≤ Y) ∧ aux_decl_372 u ≤ T * (T * (ht y + 1) + 1) := by
  obtain ⟨m1, aux_sym_1112⟩ := aux_decl_4 h1 hα
  rw [aeval_of_mvpoly_option_lem_5] at h2
  have aux_sym_3055 : Y + 1 ≤ (Y + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  generalize optionEquivLeft ℤ α f = m, (Y + 1) ^ 2 = W at *
  have aux_sym_2416 : W ≤ T := (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans hT
  have e : ∀ c : MvPolynomial α ℤ, algebraMap k ℂ (aeval y c) = aeval (fun i => (y i : ℂ)) c := fun c =>
    comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom c
  obtain ⟨p, p1, p2, aux_sym_838⟩ : ∃ p : Polynomial k, p.natDegree ≤ Y ∧ (∀ n, p.coeff n = aeval y (m.coeff n)) ∧
      Polynomial.aeval u p = 0 := ⟨m.map (aeval y : _ →ₐ[ℤ] k).toRingHom, Polynomial.natDegree_map_le.trans m1,
    fun n => Polynomial.coeff_map _ n, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← h2]
      exact congrArg (Polynomial.eval₂ · u m) (RingHom.ext e)⟩
  have p0 : p ≠ 0 := fun v => h3.elim fun n w => w (by rw [← e, ← p2, v, Polynomial.coeff_zero, map_zero])
  refine ⟨⟨IsAlgebraic.isIntegral ⟨p, p0, aux_sym_838⟩, (Polynomial.natDegree_le_of_dvd (minpoly.dvd k u aux_sym_838) p0).trans p1⟩, ?_⟩
  obtain ⟨g1, g2, -⟩ := AuxNs4326.aux_sym_2948.aux_lem_6704 k
  have h0 : 0 ≤ ht y := by rw [aux_sym_8026]; exact sum_nonneg fun _ _ => (g1 _ 0).1
  have f2 : (p.map (algebraMap k ℂ)).natDegree + 1 ≤ T := by rw [Polynomial.natDegree_map]; omega
  have aux_sym_2616 : ∀ n, aux_decl_372 ((p.map (algebraMap k ℂ)).coeff n) ≤ T * (ht y + 1) := fun n => by
    obtain ⟨c1, c2⟩ := aux_sym_2249.aux_decl_233 _ _ _ _ (aux_sym_1112 n)
    rw [Polynomial.coeff_map, aux_sym_8266.G.aux_lem_33105 _ _ (algebraMap k ℂ), p2, mul_add_one]
    refine (g2 _ y _).trans (add_le_add (mul_le_mul (Nat.cast_le.2 (c1.trans aux_sym_2416)) (aux_sym_8026 y).ge (h0.trans_eq (aux_sym_8026 y))
      (Nat.cast_nonneg _)) (Nat.cast_le.2 ((sum_le_card_nsmul _ _ (2 ^ W) fun μ _ => ?_).trans ((Nat.mul_le_mul_right _
        ((aux_decl_429 c1).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hα))).trans hT))))
    have := c2 μ
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  rw [mul_add_one]
  refine (aux_sym_2662.AuxNs5951.aux_lem_27697 _ (Polynomial.map_ne_zero p0) (fun n => by
    rw [Polynomial.coeff_map]; exact (Algebra.IsAlgebraic.isAlgebraic _).algebraMap) u
    ((Polynomial.eval_map_algebraMap _ _).trans aux_sym_838)).trans (add_le_add ((sum_le_card_nsmul _ _ _ fun n _ => aux_sym_2616 n).trans ?_)
      ((Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (by omega))))
  rw [card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 f2) (by positivity)

theorem aux_sym_369 : auxDef_388 := by
  rintro α β γ _ _ _ R hR hα hβ hγ a b e d H ⟨k, _, y, aux_sym_2778, y2, h_step_28263⟩ h
  classical
  obtain rfl : (fun i => (y i : ℂ)) = a := _root_.funext y2
  have r2 := aux_sym_3620.aux_le_lem_6896 2 R
  have aux_sym_1252 := aux_sym_3620.aux_le_lem_6896 3 R
  have a2 := fun j => Le.aux_decl_256 (j := j) (le_refl (E 2 R))
  have a3 := fun j => Le.aux_decl_256 (j := j) (le_refl (E 3 R))
  have w : Le 3 (E 2 R) ((E 2 R + 1) ^ 2) := ((a2 0).add Le.aux_sym_373).pow Le.aux_sym_373
  have n1 := aux_sym_3620.aux_sym_302 hR (((w.add (b := 1) Le.aux_sym_373).pow (a2 _)).mul (Le.pow (a := 2) Le.aux_sym_373 (w.mono (k := 4)))).mono
  have aux_sym_6544 : E 2 R ^ R ≤ E 4 R := aux_sym_3620.up (aux_sym_3620.aux_sym_302 hR ((a2 0).pow (Le.aux_decl_256 r2)).mono)
  have aux_sym_1186 : 3 * E 3 R ^ 3 ≤ E 4 R := aux_sym_3620.aux_sym_302 hR (Le.mul Le.aux_sym_373 ((a3 0).pow Le.aux_sym_373)).mono
  have aux_sym_6612 : 65536 ≤ R := hR
  have key := fun j => (aux_lem_23796 hR hα hβ (j := e j) fun L _ _ z v => by
    have := h _ ((aux_lem_2414 (RingHom.ker_isPrime _) fun _ => Iff.rfl).2 v) (fun i => by simp [RingHom.mem_ker]) j
    rwa [RingHom.mem_ker, map_sub, aeval_X, aeval_C, sub_eq_zero] at this).elim fun f v =>
      aux_lem_11135 y (hα.trans r2) v.1 v.2.1 v.2.2 n1
  clear a2 a3 w n1 h
  change ∀ j, _ ∧ _ ≤ (E 3 R : ℝ) * (E 3 R * _ + 1) at key
  generalize E 2 R = Y, E 3 R = T, E 4 R = Z at *
  have aux_sym_5336 : ∀ x ∈ univ.image fun j => b (e j), IsIntegral k x ∧ (minpoly k x).natDegree ≤ Y := fun x v => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 v
    exact (key j).1
  have aux_sym_5555 := aux_le_lem_9591 _ aux_sym_5336
  have := IntermediateField.finiteDimensional_adjoin fun x v => (aux_sym_5336 x (mem_coe.1 v)).1
  have aux_sym_3657 := fun j => IntermediateField.subset_adjoin k _ (mem_coe.2 (mem_image_of_mem (fun j => b (e j)) (mem_univ j)))
  replace aux_sym_5555 := aux_sym_5555.trans ((Nat.pow_le_pow_right (by omega) (card_image_le.trans hγ)).trans aux_sym_6544)
  generalize IntermediateField.adjoin k ((univ.image fun j => b (e j) : Finset ℂ) : Set ℂ) = K at this aux_sym_5555 aux_sym_3657
  have aux_sym_2375 : NumberField K := NumberField.of_module_finite k K
  have aux_sym_1319 : NumberField (K.restrictScalars ℚ) := aux_sym_2375
  have aux_sym_9236 : Module.finrank ℚ K ≤ Z * d :=
    (Module.finrank_mul_finrank ℚ k K).ge.trans ((Nat.mul_le_mul aux_sym_2778 aux_sym_5555).trans_eq (mul_comm _ _))
  refine ⟨K.restrictScalars ℚ, aux_sym_1319, Sum.elim (fun i => ⟨y i, K.algebraMap_mem (y i)⟩) fun j => ⟨_, aux_sym_3657 j⟩, aux_sym_9236,
    Sum.rec (fun _ => rfl) fun _ => rfl, ?_⟩
  have hb := aux_sym_8266.G.aux_lem_33105 _ _ (algebraMap (K.restrictScalars ℚ) ℂ)
  have h0 : 0 ≤ ht y := by rw [aux_sym_8026]; exact sum_nonneg fun _ _ => ((AuxNs4326.aux_sym_2948.aux_lem_6704 k).1 _ 0).1
  rw [aux_sym_8026, Fintype.sum_sum_type]
  refine (add_le_add ((sum_congr rfl fun i _ => (hb _).symm.trans (aux_sym_8266.G.aux_lem_33105 _ _ (algebraMap k ℂ) (y i))).trans
    (aux_sym_8026 y).symm).le (sum_le_card_nsmul _ _ _ fun j _ => (hb _).ge.trans (key j).2)).trans ?_
  have t1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 (by omega)
  have t2 : ((univ : Finset γ).card : ℝ) ≤ T := Nat.cast_le.2 (hγ.trans aux_sym_1252)
  have aux_sym_9222 : 3 * (T : ℝ) ^ 3 ≤ Z := by exact_mod_cast aux_sym_1186
  have aux_sym_8421 : 1 ≤ (T : ℝ) ^ 3 := one_le_pow₀ t1
  have aux_sym_9739 : 1 ≤ T * (H + 1) := one_le_mul_of_one_le_of_one_le t1 (by linarith)
  rw [nsmul_eq_mul]
  calc _ ≤ T ^ 3 * (H + 1) + T * (T * (T * (H + 1) + T * (H + 1))) := by
        gcongr
        nlinarith
    _ = 3 * T ^ 3 * (H + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right aux_sym_9222 (by linarith)

end AuxNs893.K
