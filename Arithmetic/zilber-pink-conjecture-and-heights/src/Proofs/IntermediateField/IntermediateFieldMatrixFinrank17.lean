import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly162
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixLe12
import Proofs.Matrix.MatrixTraceSubmoduleEq14
import Proofs.Matrix.MatrixTraceRingHom4
import Proofs.MvPolynomial.MvpolyPolyMatrix217

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.Top.AuxNs5526
open Module Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6501

theorem aux_sym_5060 (fib : auxDef_11671) (aux_sym_1033 : F.auxDef_6035) (pd : AuxNs217) (lp : aux_sym_7822) (aux_sym_2096 : auxDef_9101) (sp : auxDef_11408) (aux_sym_4565 : auxDef_5371) (S : aux_sym_10109) : E.finrankDef_56 S := by
  intro D D' α h
  have l : D'.aux_decl_364 0 ≤ ⊥ := sInf_le ⟨(aux_sym_122.aux_lem_18342 (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  obtain ⟨c, hc⟩ := AuxNs2773.aux_sym_1464 (z := 0) fib aux_sym_1033 pd lp aux_sym_2096 sp aux_sym_4565 (S.C D) (S.C D') h.1 ⟨by rw [aux_eq_zero_lem_1359, Matrix.zero_mul],
    aux_iff_lem_443.2 (l.trans bot_le)⟩ fun y hy => by rw [add_zero]; exact h.2 y hy
  refine ⟨c + 1, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, aux_sym_10146, -, s, s0, aux_sym_10046⟩ := hc y k η a b
  rw [add_zero] at aux_sym_10146 aux_sym_10046
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), aux_sym_10146, by positivity, s, s0, fun i => ⟨(aux_sym_10046 i).1, (aux_sym_10046 i).2.1,
    fun σ => ((aux_sym_10046 i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩

variable {D D₁ : AuxStruct54} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}
theorem aux_eq_lem_7006 (t : D.AuxNs458 U y) (k : ∀ w ∈ aux_sym_4713 U, ad D.L ℝ y *ᵥ w = 0) : U = ⊥ :=
  le_bot_iff.1 (t.2 ⊥ (aux_sym_122.aux_lem_18342 t.1.1).2.1 fun w hw => by
    have := aux_eq_lem_12914 t.1.1 hw.2
    rw [k w hw.1, mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _)

theorem aux_decl_323 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (sp : auxDef_11408) (h : Minimal (fun V => D.AuxNs458 V y ∧ V ≠ ⊥) U) {V : aux_sym_5898 D.n}
    (le : V ≤ U) (id : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : V = ⊥ ∨ V = U := by
  have t := h.1.1
  have ir := mem_of_submodule_lem_51 (L := D.L) (W := aux_sym_4713 V) fun x a v b => aux_sym_7515 (id x a v b)
  have n : D.aux_sym_5787 V y := ⟨t.1.1, fun x a => id x (le a), fun v b => by
    obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D U y t.1).2.2.1
    have := aux_iff_lem_1689.1 a2 _ (aux_sym_7515 (le b))
    rw [aux_eq_lem_10312, neg_eq_zero, aux_sym_6328, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (aux_sym_7515 b)⟩
  obtain ⟨V₀, a1, a2, a3⟩ := (aux_sym_5655 D V y).1 n
  by_cases e : V₀ = ⊥
  swap
  · exact .inr (le.antisymm ((h.2 ⟨a2, e⟩ (a1.trans le)).trans a1))
  subst e
  have m := ((aux_sym_5791 D V y n).2.1 ⊥ a2.1 a3.ge).1
  have z : aux_sym_4713 V ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := finrank_eq_lem_40 a2.1
    rw [show aux_sym_4713 (⊥ : aux_sym_5898 D.n) ⊓ D.pp y = ⊥ from le_bot_iff.1 fun w a => aux_sym_8411.aux_lem_2528 a.1, finrank_bot] at this
    rw [finrank_eq_lem_40 n]
    omega)
  have k : ∀ v ∈ aux_sym_4713 V, ad D.L ℝ y *ᵥ v = 0 := fun v a => z.le ⟨aux_sym_10238 n.2.2 v a, v, rfl⟩
  have c : U ≤ D.aux_sym_5619 V := t.2 _ (aux_sym_10256 D V y n).2.2.2.1.2.1 fun w a => aux_iff_lem_1689.2 fun v b => by
    have j := aux_sym_211 (L := D.L) y v (ad D.L ℝ y *ᵥ w)
    rw [aux_eq_lem_12914 t.1.1 a.2, k v b, aux_eq_zero_lem_1359, zero_mulVec, zero_add, aux_eq_lem_10312 v, mulVec_neg, k _ (ir _ (aux_sym_10238 t.1.2.2 w a.1) v b),
      mulVec_neg, neg_inj] at j
    exact j.symm
  refine .inl (le_bot_iff.1 fun v a => ?_)
  have := aux_eq_zero_lem_700 sp t.1 ((aux_sym_5655 D U y).2 t).2.1 (aux_sym_7515 (le a)) (aux_sym_7515 (aux_iff_lem_1823.2 fun x b => by
    rw [aux_eq_lem_10312, aux_iff_lem_1823.1 (c b) v a, neg_zero]))
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)

theorem aux_sym_4293 : {x | ∃ β : aux_sym_9930 D.n D₁.n ℚ, β.rank = D₁.n ∧ aux_sym_3505 D₁ D ⊤ β x y}.Countable := by
  have : Countable (aux_sym_9930 D.n D₁.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D₁.n → ℚ))
  rw [Set.setOf_exists]
  refine Set.countable_iUnion fun β => Set.Subsingleton.countable fun x a x' b => ?_
  have r := β.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℚ (LinearMap.range β.mulVecLin) = _ from a.1, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at r
  refine sub_eq_zero.1 (aux_eq_zero_lem_300 D₁.mem (ext_iff_mulVec.2 fun v => (aux_sym_10238 (W := ⊥) (fun z _ => ?_) v aux_lem_29828).trans
    (zero_mulVec v).symm))
  rw [aux_sym_6328, sub_mulVec, Submodule.mem_bot, sub_eq_zero]
  exact matrix_injective_lem_10 r ((a.2.2.2 z trivial).2.symm.trans (b.2.2.2 z trivial).2)

theorem aux_lem_290 (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (m0 : aux_sym_67) (k : K) (aux_sym_1771 : aux_sym_9258) (aux_sym_2096 : auxDef_9101) {T₁ : AuxNs3698 D₁} {T : AuxNs3698 D} (p : Pair T₁ T)
    {φ : aux_sym_9930 D.n D₁.n ℤ} {y₁ σ u u₁} (aux_sym_1168 : aux_sym_3505 D₁ D ⊤ (aux_sym_3395 φ) y₁ y) (m₁ : T₁.AuxNs1714 σ y₁ y₁ u₁) (m : T.AuxNs1714 σ y y u) (N : ℕ)
    (hN : 0 < N) : aux_sym_2711 N (u N * φ) (φ * u₁ N) := fun i j => by
  obtain ⟨E, e, P, aux_sym_9551, aux_sym_6129, co⟩ := p
  obtain ⟨G, aux_sym_8744⟩ := (aux_sym_2096 D₁ D E e aux_sym_9551).1 ⊤ (aux_sym_3395 φ)
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := of_ring_hom_complex_lem_28 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 co ((aux_sym_6129 σ _ _ fun N => aux_sym_3452 e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
    fun _ _ => aux_sym_6933⟩) ((((aux_sym_2096 D₁ D E e aux_sym_9551).2.2 _ _ G aux_sym_8744).2.2 _ _).2 aux_sym_1168) N hN (aux_sym_297 e (Pi.single j 1) (φ *ᵥ Pi.single j 1))
    ((aux_sym_8744 _).2 ⟨aux_sym_7755 (Pi.single j 1), trivial, by
      rw [← aux_eq_lem_11509]
      exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [aux_sym_297, aux_sym_7755]⟩)
  obtain ⟨x, -, hx⟩ := (aux_sym_8744 _).1 aux_sym_8407
  obtain rfl : aux_sym_7755 (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [aux_sym_297])
  have c : b (e (.inr i)) = (φ *ᵥ fun i => b (e (.inl i))) i := Int.cast_injective (α := ℚ) ((congrFun hx _).trans (by
    rw [← aux_eq_lem_11509]; simp [aux_sym_297, aux_sym_7755]))
  have d1 : (N : ℤ) ∣ (u N * φ) i j - b (e (.inr i)) := by
    simpa [aux_sym_3452, aux_sym_297, mulVec, dotProduct, ← e.sum_comp, mul_apply, Pi.single_apply] using aux_sym_6691 (e (.inr i))
  have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j - b (e (.inl l)) := fun l => by
    simpa [aux_sym_3452, aux_sym_297, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using aux_sym_6691 (e (.inl l))
  have d3 := dvd_sub d1 (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (φ i l))
  simp only [mul_sub, Finset.sum_sub_distrib, c, mulVec, dotProduct, sub_sub_sub_cancel_right] at d3
  exact d3

theorem aux_lem_3378 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_2616 : aux_sym_10335) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (sp : auxDef_11408) (m0 : aux_sym_67) (k : K) (aux_sym_3262 : auxDef_13884)
    (aux_sym_1771 : aux_sym_9258) (pc : aux_sym_5976) (aux_sym_2096 : auxDef_9101) (aux_sym_8744 : finrankDef_25) (aux_sym_8421 : aux_sym_3388) (S : aux_sym_10109) : E.matrixDef_130 S := by
  intro D U y h
  have t := h.1.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := aux_lem_28615 aux_sym_10256 sp t.1 ((aux_sym_5655 D U y).2 t).2.1
  have iq := linear_map_eq_of_matrix_lem_2 inj
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have aux_sym_1028 : ∀ x x', aux_sym_3395 φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (aux_sym_3395 φ *ᵥ x) *ᵥ aux_sym_3395 φ *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, aux_eq_lem_1586 hom, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ y *ᵥ aux_sym_4062 (aux_sym_3395 φ) *ᵥ v = aux_sym_4062 (aux_sym_3395 φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [aux_sym_6328, Matrix.sub_mul, sub_eq_zero, ← aux_eq_lem_1586 hom] at z
    rw [aux_eq_lem_14906, mulVec_mulVec, z, mulVec_mulVec]
  have aux_sym_3 := Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 iq)
  have aux_sym_1384 := aux_eq_lem_6078 la
  have aux_sym_1168 : aux_sym_3505 D₁ D ⊤ (aux_sym_3395 φ) D₁.y₀ y := by
    refine ⟨⟨⟨x0, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => aux_sym_1028 x x', by
      rw [← eq_of_matrix_lem_481, e]⟩⟩
    refine (aux_sym_3 ((aux_sym_1384.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (Submodule.map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, aux_sym_1028 x x'⟩
    · obtain ⟨c, d⟩ := c
      rw [aux_sym_1384, aux_lem_7492] at c
      obtain ⟨v, -, rfl⟩ := c
      rw [← neg_mem_iff, ← aux_eq_lem_12914 t.1.1 d, mulVecLin_apply, e, e, aux_lem_7492]
      exact ⟨_, b ⟨aux_lem_29828, _, rfl⟩, rfl⟩
  refine ⟨D₁, φ, ⟨fun a => h.1.2 (aux_eq_lem_7006 t fun w c => ?_), fun V a => ?_⟩, ⟨(LinearMap.finrank_range_of_inj
    (f := φ.mulVecLin) inj).trans (finrank_fin_fun ℤ), hom⟩, la, z, fun k₀ hk => ?_⟩
  · rw [aux_sym_1384, aux_lem_7492] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [mulVecLin_apply, e, a, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero]
  · refine (aux_decl_323 aux_sym_10256 aux_sym_5791 aux_sym_5655 sp h (V := V.map (aux_sym_3395 φ).mulVecLin) ((Submodule.map_mono le_top).trans aux_sym_1384.ge) ?_).imp
      (fun b => aux_sym_3 (b.trans (Submodule.map_bot _).symm)) fun b => aux_sym_3 (b.trans aux_sym_1384)
    rintro x c _ ⟨v, d, rfl⟩
    obtain ⟨x, -, rfl⟩ := aux_sym_1384.le c
    exact ⟨_, a x v d, aux_sym_1028 x v⟩
  generalize S.C D₁ = C₁, S.C D = C at hk ⊢
  have hζ := (C₁.base 3 three_pos dvd_rfl).2
  have aux_sym_3939 := hk.2.1
  have al : ∀ i j, IsAlgebraic ℚ (C₁.θ 3 D₁.y₀ i / C₁.θ 3 D₁.y₀ j) := fun i j => iff_of_complex_lem_70.1 (aux_sym_1647 ((aux_sym_1524 _ aux_lem_22399).2.1 _
      (((aux_sym_4293 (y := y)).image fun x => C₁.θ 3 x i / C₁.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (aux_sym_8421 D C k₀ y hk).2.1 σ fun a b => s a (iff_of_complex_lem_70.2
      (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, b⟩ : k₀))))
    obtain ⟨a1, a2⟩ := C₁.ex 3 σ three_pos dvd_rfl (s _ (iff_of_complex_lem_70.2 hζ))
    obtain ⟨x, u₁, m₁, c⟩ := a1 _ x0
    obtain ⟨U', β, aux_sym_8407, -, aux_sym_6691, ⟨d, A, B, d0, aux_sym_5404, aux_sym_9087, aux_sym_7089⟩, -⟩ := aux_sym_8744 D₁ D (auxDef_13783 C₁) (auxDef_13783 C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) aux_sym_1168 m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (aux_sym_6691.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (auxDef_13783 C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (auxDef_13783 C) σ y y u m).1
    refine ⟨x, ⟨β, ((aux_sym_3262 D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, aux_sym_5404, aux_sym_9087, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 iq)).trans (finrank_fin_fun ℚ)), aux_sym_8407⟩,
      (aux_lem_26092 (a2 _ _ _ m₁ c).2.2 i j).trans (map_div₀ σ _ _).symm⟩
    have := aux_sym_7089 N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this))))
  let s : Set ℂ := insert (C₁.ζ 3) (Set.range fun p : _ × _ => C₁.θ 3 D₁.y₀ p.1 / C₁.θ 3 D₁.y₀ p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k₀ ⊔ IntermediateField.adjoin ℚ s := fun x a =>
    le_sup_right (a := k₀) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨k₀ ⊔ IntermediateField.adjoin ℚ s, le_sup_left, ⟨x0, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩,
    fun σ u u₁ _ m m₁ => aux_lem_290 aux_sym_2616 aux_sym_10256 m0 k aux_sym_1771 aux_sym_2096 (pc _ _ C₁ C) aux_sym_1168 m₁ m⟩

end aux_sym_6671.Top.AuxNs5526
