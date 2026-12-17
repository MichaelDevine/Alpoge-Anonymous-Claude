import Proofs.Matrix.MatrixTraceSubmoduleEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_7320.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem aux_decl_297 {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem aux_sym_5619 (h1 : AuxNs382) (h3 : aux_sym_6390) (h4 : aux_sym_1764) (d1 : auxDef_7556) (aux_sym_619 : aux_sym_2859.aux_sym_8426) (aux_sym_4651 : aux_sym_2197) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → AuxNs143 c τ → aux_sym_5787 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), aux_sym_5787 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, aux_sym_2941 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ aux_sym_4713 𝔷) ∧ AuxNs313 (aux_sym_212 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := aux_sym_4651 g c hc
  obtain ⟨b, Z⟩ := aux_sym_619 (aux_sym_6975 g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, aux_sym_7098, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, aux_sym_7014, aux_sym_2634⟩ := aux_sym_7098 (aux_sym_212 𝔫)
  have n' : aux_sym_5787 (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (aux_eq_lem_7561 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (aux_lem_33201 hA.1), (aux_sym_2634 _).2 fun B hB => by
      have k := (aux_sym_2634 _).1 (aux_lem_33201 hA.2)
      linear_combination (norm := noncomm_ring) aux_sym_822 τ * k B hB - k B hB * aux_sym_822 τ -
        aux_lem_21089 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, aux_sym_8407, aux_sym_6691⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * aux_sym_345 _ + aux_sym_345 _ * A = 0
      rw [← zero_sub, aux_eq_lem_11200, aux_sym_9508, show aux_sym_345 (0 : AuxNs196 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, aux_sym_2941]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (aux_sym_7014 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have aux_sym_9368 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((aux_sym_7014 B).1 hB.2 A hA).symm, fun Y aux_sym_2778 y2 => (aux_eq_lem_7561 h4 _ _).ge
    ⟨(s2 Y).2 aux_sym_2778, (aux_sym_2634 Y).2 y2⟩, aux_sym_8407, aux_sym_6691.trans (up aux_sym_9368 (by positivity) (up aux_sym_9368 (by positivity)
      (up aux_sym_9368 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem aux_le_lem_3912 (h3 : aux_sym_6390) (h5 : aux_sym_3740) {𝔩 h_step_24355 : Lie g} {τ τ' N v} (h : aux_sym_5787 𝔩 τ) (h' : aux_sym_5787 h_step_24355 τ')
    (p : AuxNs244 𝔩 N v) (p' : AuxNs244 h_step_24355 N v) : 𝔩 ≤ h_step_24355 := fun A hA => (((h3 g).2.2 h_step_24355).2.1 A).1
  (((aux_sym_4713 h_step_24355).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (aux_lem_33201 hA) ▸ ((h5 g h_step_24355 τ' h').2.2.2.2.2 N v p').1 _))

theorem aux_mem_lem_2099 {γ : aux_sym_5458 g} {𝔩 h_step_24355 : Lie g} (h : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) {Y} (hY : Y ∈ aux_sym_4713 𝔩) :
    matrixDef_73 γ.1 * Y * matrixDef_73 γ⁻¹.1 ∈ aux_sym_4713 h_step_24355 :=
  aux_lem_31391 (P := (aux_sym_4713 h_step_24355).comap (LinearMap.mulRight ℝ (matrixDef_73 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_73 γ.1)))
    (fun A hA => by
      have := aux_lem_33201 ((h A).1 hA)
      rwa [← aux_eq_lem_16242, aux_eq_lem_4133, aux_eq_lem_4133, aux_eq_lem_6066, aux_eq_lem_6066] at this) hY

theorem aux_lem_10769 (h2 : AuxNs459) {γ : aux_sym_5458 g} {𝔩 h_step_24355 : Lie g} (h : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) {t τ} (hτ : τ ∈ aux_sym_5808 g)
    (p : AuxNs2409 𝔩 t τ) : AuxNs2409 h_step_24355 (γ.1 * t * γ⁻¹.1) (aux_sym_47 γ.1 τ) := by
  have aux_sym_7635 : aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = 1 := by rw [← aux_sym_2869, aux_lem_84, aux_eq_lem_9282]
  have aux_sym_4725 := mul_eq_one_comm.1 aux_sym_7635
  have aux_sym_5959 := aux_eq_lem_446 γ
  simp only [aux_sym_8668, ← aux_eq_lem_16242] at h
  rw [AuxNs2409, aux_sym_2869, aux_sym_2869, aux_eq_lem_16387 h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = aux_sym_345 γ.1 * A * aux_sym_345 γ⁻¹.1 := ⟨aux_sym_345 γ⁻¹.1 * A' * aux_sym_345 γ.1, by
    rw [mul_assoc, mul_assoc, aux_sym_4725, mul_one, ← mul_assoc, aux_sym_4725, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, aux_sym_7635, one_mul, show ∀ x, x * aux_sym_345 γ⁻¹.1 * aux_sym_345 γ.1 = x from fun x => by
      rw [mul_assoc, aux_sym_7635, mul_one]] using congrArg (fun x => aux_sym_345 γ⁻¹.1 * x * aux_sym_345 γ.1) e)
  rw [aux_eq_lem_4133, aux_eq_lem_4133, aux_eq_lem_6066, aux_eq_lem_6066]
  linear_combination (norm := noncomm_ring) matrixDef_73 γ.1 * (this + aux_sym_822 τ * aux_sym_5959 * toR A - toR A * aux_sym_5959 * aux_sym_822 τ) *
    matrixDef_73 γ⁻¹.1

theorem aux_sym_90 (h1 : AuxNs382) (h5 : aux_sym_3740) (h_step_42554 : AuxNs5713) {𝔫 𝔷 : Lie g} {τ D v} (h : AuxNs458 𝔫 τ) (hz : aux_sym_5787 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, aux_sym_2941 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ aux_sym_4713 𝔷) (p : AuxNs244 𝔷 D v) :
    (D : ℝ) • aux_sym_822 τ - aux_sym_387 (matrixDef_73 v) (aux_sym_822 τ) ∈ aux_sym_4713 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ : (∀ Y, aux_sym_387 (matrixDef_73 v) Y ∈ aux_sym_4713 𝔷) ∧ (∀ Y ∈ aux_sym_4713 𝔷, aux_sym_387 (matrixDef_73 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (aux_sym_387 (matrixDef_73 v) Y * Z).trace = (Y * aux_sym_387 (matrixDef_73 v) Z).trace) ∧ _ := q D v p
  have m := hm (aux_sym_822 τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := aux_lem_26271 h.1.2.1 a1
    rw [aux_sym_2941, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (aux_lem_33201 hB)).1
  have k : ∀ Z ∈ aux_sym_4713 𝔷, (A * Z).trace = 0 := fun Z aux_sym_5944 => trace_eq_zero_lem_17 (fun B hB => by
    rw [trace_mul_comm]
    refine trace_eq_zero_lem_17 (fun C hC => ?_) a1
    rw [← aux_eq_lem_4133, trace_eq_lem_32, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((h_step_42554 g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← trace_eq_lem_36, hc a ha B hB, sub_self, zero_mul, trace_zero]) aux_sym_5944
  have := q0 _ (sub_mem (aux_sym_1323 (aux_sym_822 τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z aux_sym_5944 => by
    rw [sub_mul, trace_sub, aux_sym_4257, aux_sym_1492 Z aux_sym_5944, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z aux_sym_5944, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem aux_sym_9222 (h1 : AuxNs382) (h2 : AuxNs459) (h3 : aux_sym_6390) (h4 : aux_sym_1764) (h5 : aux_sym_3740) (h_step_256 : aux_sym_10759) (h_step_42554 : AuxNs5713) (h12 : aux_sym_11004)
    (aux_sym_9858 : aux_sym_448) (aux_sym_4813 : aux_sym_7618) (aux_sym_2767 : auxDef_1901) (d1 : auxDef_7556) (aux_sym_619 : aux_sym_2859.aux_sym_8426) (aux_sym_4651 : aux_sym_2197) (ta : auxDef_8364) (tb : auxDef_8974) : aux_sym_6445 :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := aux_sym_5619 (g := g) h1 h3 h4 d1 aux_sym_619 aux_sym_4651 hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨aux_sym_2246, H2⟩ := aux_sym_2767 g c hc
  obtain ⟨c', hc', w⟩ := aux_sym_9858 g c hc
  obtain ⟨aux_sym_6164, aux_sym_5587⟩ := aux_sym_4813 (aux_sym_6975 g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 aux_sym_2246) (max aux_sym_6164 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((aux_sym_6975 g × aux_sym_6975 g) × aux_sym_6975 g × aux_sym_6975 g ⊕ (aux_sym_6975 g × aux_sym_6975 g) × aux_sym_6975 g × aux_sym_6975 g ⊕ aux_sym_6975 g × aux_sym_6975 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, aux_sym_7370⟩ := aux_decl_297 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : aux_sym_3628 g) =>
    ∃ 𝔩, aux_sym_5787 𝔩 p ∧ AuxNs244 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      AuxNs2409 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • aux_sym_822 p - aux_sym_387 (matrixDef_73 (of fun i j => d (some (.inl (i, j))))) (aux_sym_822 τ) ∈ aux_sym_4713 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ ⟨h_step_24355, aux_sym_1323, aux_sym_1492, aux_sym_4257, -, aux_sym_4065⟩
    obtain rfl := le_antisymm (aux_le_lem_3912 h3 h5 p1 aux_sym_1323 p2 aux_sym_1492) (aux_le_lem_3912 h3 h5 aux_sym_1323 p1 aux_sym_1492 p2)
    refine tb g 𝔩 _ q p aux_sym_1323 ⟨p1.1, ((aux_sym_4713 𝔩).smul_mem_iff aux_sym_2364).1 ?_⟩ aux_sym_4257 aux_sym_838
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem aux_sym_7726 aux_sym_4065)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have aux_sym_2679 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_3415 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, aux_sym_7014, aux_sym_2634, aux_sym_6603, h_step_14060, h_step_36088⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, aux_sym_2167⟩ := ((h5 g 𝔷 τ aux_sym_7014).2.2.2.1 D).1 h_step_14060
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, aux_sym_4629⟩ := a1 𝔫
  obtain ⟨-, a3, aux_sym_6438⟩ := a2 _ _ aux_sym_4629
  have n' := (aux_sym_6438 τ' hw.1).1 ((h_step_256 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', aux_sym_8407, aux_sym_6691⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := aux_lem_10769 h2 aux_sym_4629 hw.1 p
  refine aux_sym_7370 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, aux_sym_6691⟩, p', by simpa using h_step_14060.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := h_step_36088.trans (pow_le_pow_right₀ x1 a.le_succ)
    have aux_sym_7858 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans aux_sym_7858)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 aux_sym_7014 aux_sym_2634 hw r' aux_sym_2167 j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← aux_eq_lem_597, ← aux_lem_29827, aux_eq_lem_10370] at this
    · exact fin (aux_sym_8407 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ aux_sym_2679 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := aux_lem_26271 n'.2.1 (aux_lem_33201 p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [aux_eq_lem_6066] at s s'
      have e : (matrixDef_73 (γ.1 * t * γ⁻¹.1))ᵀ * aux_sym_9137 (aux_sym_47 γ.1 τ') =
          -(aux_sym_9137 (aux_sym_47 γ.1 τ') * matrixDef_73 (γ.1 * t * γ⁻¹.1)) := by
        rw [aux_sym_9137]
        linear_combination (norm := noncomm_ring) -(s * aux_sym_822 (aux_sym_47 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (aux_sym_5587 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans aux_sym_7858))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (aux_sym_9137 _), nonsing_inv_mul_cancel_left _ _ u,
          ← aux_eq_lem_13430, trace_neg, ← aux_eq_lem_6066, trace_eq_lem_32, trace_eq_lem_29, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, aux_lem_84, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, aux_lem_84, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (aux_sym_9137 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - aux_sym_387 (matrixDef_73 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [aux_eq_lem_13430, aux_lem_29827, show matrixDef_73 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (matrixDef_73 γ.1)
      (matrixDef_73 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, aux_eq_lem_597, transpose_transpose,
      aux_eq_lem_16387 h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine aux_mem_lem_2099 aux_sym_4629 ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (aux_sym_90 h1 h5 h_step_42554 h aux_sym_7014 aux_sym_2634 aux_sym_6603 aux_sym_2167)

theorem aux_le_lem_10470 (h4 : aux_sym_1764) (h_step_256 : aux_sym_10759) (h_step_11541 : AuxNs5361) (aux_sym_619 : aux_sym_2859.aux_sym_8426) (aux_sym_4651 : aux_sym_2197) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, AuxNs143 c τ₁ → aux_sym_5787 𝔫 τ → 𝔫 ≤ aux_decl_364 τ → τ₁ ∈ aux_sym_179 𝔫 τ → AuxNs313 (aux_sym_212 𝔫) X →
      AuxStruct232 τ₁ N₁ → ∃ N, AuxStruct232 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := aux_sym_4651 g c hc
  obtain ⟨b, Z⟩ := aux_sym_619 (aux_sym_6975 g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((h_step_256 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : aux_sym_7570 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [aux_sym_2941, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (aux_sym_822 τ₁) (aux_sym_822 τ) ▸ sub_mem
      (aux_sym_7129 (h_step_24355 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((aux_eq_lem_7561 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (aux_sym_7129 (h_step_24355 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have aux_sym_2679 : (0 : ℝ) ≤ X := X.cast_nonneg
  have aux_sym_3759 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have aux_sym_9368 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans aux_sym_9368
  have aux_sym_6377 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have aux_sym_1403 : ∀ {U : Set (AuxNs196 g ℚ)} {y : ℝ} {e a a' : ℕ}, aux_sym_2859.aux_sym_270 U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → aux_sym_2859.aux_sym_270 U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => aux_sym_1403 (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) aux_sym_2679
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := aux_sym_1403 ((H 𝔨 τ₁ ((h_step_11541 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') aux_sym_3759
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have aux_sym_7098 := aux_sym_1403 ((Z _ (aux_sym_6377 _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (aux_sym_6377 _)
    (up aux_sym_9368 (aux_sym_6377 _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have aux_sym_9858 := aux_sym_1403 ((Z _ (aux_sym_6377 _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert aux_sym_7098 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (aux_sym_6377 _) (up aux_sym_9368 (aux_sym_6377 _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := (H 𝔥 τ ((h_step_11541 g τ).2.1 𝔥 ad).1).2 _ (aux_sym_6377 _)
    ((Z _ (aux_sym_6377 _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) aux_sym_9858).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, aux_sym_8407⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (aux_sym_822 τ₁) (aux_sym_822 τ) ▸ add_mem
      (aux_sym_7129 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ aux_sym_6691.trans (up aux_sym_9368 (aux_sym_6377 _) le_rfl κ)

theorem aux_sym_7625 (aux_sym_3555 : auxDef_12687) (h2 : AuxNs459) (h4 : aux_sym_1764) (h_step_256 : aux_sym_10759) (h_step_11541 : AuxNs5361) (h12 : aux_sym_11004) (aux_sym_619 : aux_sym_2859.aux_sym_8426) (aux_sym_10718 : aux_sym_2249)
    (aux_sym_4651 : aux_sym_2197) : aux_sym_9099 := fun g => by
  obtain ⟨c, hc, R⟩ := aux_sym_3555 g
  obtain ⟨κ, H⟩ := aux_le_lem_10470 (g := g) h4 h_step_256 h_step_11541 aux_sym_619 aux_sym_4651 hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, aux_sym_4629⟩ := a1 𝔫
  obtain ⟨-, a3, aux_sym_6438⟩ := a2 _ _ aux_sym_4629
  obtain ⟨aux_sym_6135, -, -, aux_sym_1912, -⟩ := aux_sym_6438 τ n.1
  have u : IsUnit (aux_sym_345 γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, aux_sym_8407, aux_sym_6691⟩ := H 𝔩 _ _ X N₁ r (aux_sym_6135 n) (fun A hA => by
    have e : aux_sym_345 γ.1 * ((aux_sym_345 γ.1)⁻¹ * (A * aux_sym_345 γ.1)) * (aux_sym_345 γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((aux_sym_4629 _).2 (e.symm ▸ hA)))) (aux_sym_1912.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((aux_sym_10718 g γ τ₁).1 N₁ x)
  have := (aux_sym_10718 g γ⁻¹ _).1 N aux_sym_8407
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← aux_sym_2869, aux_lem_84, aux_eq_lem_9282,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, aux_sym_6691⟩

end aux_sym_9078.aux_sym_7320.T
