import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly165
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
open NumberField
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m₀ : ℕ}

theorem aux_eq_lem_3676 {n l : ℕ} {A B : aux_sym_5046 n ℤ} (h : aux_sym_2711 l A B) : aux_sym_3555 l A = aux_sym_3555 l B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Int.cast_sub _ _).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)))
theorem aux_eq_lem_5339 {n l : ℕ} (A B : aux_sym_5046 n ℤ) : aux_sym_3555 l (A * B) = aux_sym_3555 l A * aux_sym_3555 l B := Matrix.map_mul (f := Int.castRingHom _)
theorem aux_sym_4593 (aux_sym_6922 : auxDef_5028) (fr : auxDef_595) (z : aux_sym_2361 C ζ) (aux_sym_1814 : auxDef_2716 C) : ∃ c : ℕ, ∀ (I : AuxStruct7 C m) x S X U N v σ₁ u₁, aux_sym_6738 I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → auxDef_4041 D U (x false) → D.AuxNs244 U N v → C.AuxNs1714 σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : aux_sym_899 C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → AuxNs3849 O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      aux_sym_10006 I Λ (aux_sym_3555 l v) v' X x S O true := by
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  refine ⟨c, fun I x S X U N v σ₁ u₁ hat his t alg aux_sym_5150 hpr m1 l Y Λ aux_sym_7933 aux_sym_10151 => ?_⟩
  obtain ⟨M, M0, aux_sym_1090, fr⟩ := fr l Y Λ aux_sym_10151
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, aux_sym_3555 l (u₁ l) * aux_sym_3555 l v * aux_sym_3555 l (u' l), M0, aux_sym_1090, fun O σ h_step_51333 hO aux_sym_8025 e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hat.2 true
  obtain ⟨u, mk⟩ := aux_sym_6922 D C ζ z σ I.c₀ _ a1 _ aux_sym_8407 a2 e fun c => by rw [← a3, ← aux_sym_5404, f]
  obtain ⟨g', r, h⟩ := Λ.aux_sym_7594 σ _ _ u e mk
  obtain ⟨T, q, A, -, aux_sym_2105, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr _ aux_sym_8407 _ O aux_sym_6691 h_step_51333 (fun c => aux_sym_5404 c ▸ hO _) ⟨T, q, by
      simp only [← aux_sym_5404]
      exact aux_sym_9078.aux_sym_10572.aux_eq_lem_13081 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, aux_sym_2105 t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := mem_of_complex_lem_142 (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (aux_sym_8025 _ (aux_lem_12568 alg b) (aux_iff_lem_131.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have aux_sym_7635 := aux_eq_lem_3676 (i l aux_sym_7933)
  have aux_sym_4725 := aux_eq_lem_3676 (aux_sym_1814 _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') aux_sym_5150 hpr l aux_sym_7933)
  simp only [aux_eq_lem_5339] at aux_sym_7635 aux_sym_4725
  rw [r, mul_assoc, mul_assoc, ← aux_sym_4725, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (aux_sym_7635.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem option_le_of_number_field_lem (hH : aux_sym_9078.aux_sym_6091.finrankDef_7) {k : Type} [Field k] [NumberField k] {y : Fin m → k} {H : ℝ} (h : ∀ i, Height.logHeight₁ (y i) ≤ H) :
    (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) ≤ m * H := by
  simpa using (hH k k _ y).2.2.trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i)
theorem prod_of_finset_lem_4 {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Fin r → k} {H : ℝ} (h : ∀ c, Height.logHeight₁ (u c) ≤ H)
    (H0 : 0 ≤ H) (T : Finset (Fin r)) : Height.logHeight₁ (∏ c ∈ T, u c) ≤ r * H := by
  have := (Height.logHeight₁_prod_le T u).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => h c)
  rw [nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simpa using T.card_le_univ)) H0)
theorem log_sum_le_of_prime_lem_3 {c : ℕ} (c0 : 0 < c) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ∣ c) : ∑ p ∈ s, Real.log p ≤ c :=
  (log_sum_le_lem_75 s c0 h).trans (log_le_lem_728 c0 Nat.lt_two_pow_self.le)

def aux_sym_4884 (ζ : ℂ) {r : ℕ} (u : Fin r → ℂ) (T : Finset (Fin r)) {k : AuxStruct297} (φ : k →+* ℂ) (c₁ : Fin r) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), O.valuation (p : ℂ) < 1 ∧ AuxNs3849 O σ ∧ σ ζ = ζ ∧ (∀ a : k, σ a = φ a) ∧
    σ (u c₁) ≠ u c₁ ∧ O.valuation (∏ c ∈ T, u c) = 1 ∧ (∀ c, u c ∈ O) ∧ ∀ c, O.valuation (u c - σ (u c)) ≤ O.valuation (u c₁ - σ (u c₁))
theorem aux_sym_7200 (aux_sym_6922 : auxDef_5028) (fr : auxDef_595) (aux_sym_5952 : aux_sym_9078.aux_sym_6091.complexDef_83) (hH : aux_sym_9078.aux_sym_6091.finrankDef_7) (z : aux_sym_2361 C ζ) (aux_sym_1814 : auxDef_2716 C) (e : aux_sym_6957 (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : AuxNs677 a ζ) : ∃ c : ℕ, ∀ y (k k₁ : AuxStruct297) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.AuxStruct101 k y →
    C.AuxNs211 k y η → k ≤ k₁ → ζ ∈ k₁ → auxDef_4041 D U y → D.AuxNs244 U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, aux_sym_4884 ζ (aux_sym_138 (C.θ 3) c₀ y) T φ c₁ p) → aux_sym_995 C ζ m₀ m c B η y v s := by
  obtain ⟨c, aux_sym_4593⟩ := aux_sym_4593 (m := m) (m₀ := m₀) aux_sym_6922 fr z aux_sym_1814
  refine ⟨c, fun y k k₁ _ η U N v c₀ T φ c₁ s B aux_sym_7472 hs le aux_sym_10749 aux_sym_5150 hpr n0 hT hB ⟨p₁, hp₁⟩ hQ => ?_⟩
  obtain ⟨-, O₁, τ, -, -, f1, f2, aux_sym_2616, aux_sym_9157, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (aux_sym_1011 z f1)).1 y aux_sym_7472.1
  obtain ⟨n1, r1⟩ := IntermediateFieldMvpolyNs44.iff_of_ring_hom_complex_lem_2 z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := number_field_finrank_le_lem_31 k₁ φ
  have h_step_11073 : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have h_step_52644 : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have h_step_15322 : ∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ k₁ := fun c => le (aux_sym_7472.2.2.2 c c₀)
  obtain ⟨u, u1, aux_sym_8753⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = aux_sym_138 (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (aux_sym_138 (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, h_step_52644 _ (h_step_15322 c)⟩ ⟨_, h_step_11073 _ (h_step_15322 c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_step_49825, h_step_46051, aux_sym_7049, h_step_37281, -, -, aux_sym_3246⟩ := aux_sym_313 e c₀ true (u false c₁ - u true c₁) ⟨ζ, h_step_11073 _ aux_sym_10749⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => aux_sym_2616 (by rw [← aux_sym_8753, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) := by simp [aux_sym_8753]
  have p0 : ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at aux_sym_9157
  have hat : aux_sym_6738 (auxDef_4425 e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_step_49825], Bool.forall_bool.2
    ⟨⟨aux_sym_7472.1, n0, fun c => by simp only [aux_sym_7049, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [aux_sym_7049, aux_sym_8753, r1]; rfl⟩⟩
  have his : ∀ X, Is (auxDef_4425 e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [h_step_46051, aux_sym_7049, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, aux_sym_7049, aux_sym_7049]⟩, fun c => by rw [yz, aux_sym_7049, aux_sym_7049, h_step_37281, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have aux_sym_5940 := hs.1
  obtain ⟨t, aux_sym_4982, t0, t1, t2⟩ := aux_lem_484 hs n0
  obtain ⟨H, h_step_6656, h_step_43708⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg aux_sym_5940])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 aux_sym_5940
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (aux_lem_17594 _ (h_step_11073 _ (le aux_sym_4982)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (aux_lem_17594 _ (h_step_52644 _ (le aux_sym_4982))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [aux_sym_8753, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp aux_sym_8025 g1 g2 _ un mem aux_sym_4537 using hQ
  have aux_sym_8244 : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← aux_sym_8244 p h b c]; exact aux_sym_8025 p h b (aux_sym_9078.aux_sym_6397.of_complex_lem_325 _ c) d
  have aux_sym_10634 : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have aux_sym_3558 := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (h_step_15322 c) (mem p h c)).le
    refine aux_sym_3246 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, aux_sym_8753] using aux_sym_3558 c₁) (aux_sym_9078.aux_sym_6397.aux_lem_19358 _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [aux_sym_8753] using sub_mem (mem p h c) (aux_sym_3558 c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => h_step_15322 c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, aux_sym_8753, aux_sym_8244 p h _ (h_step_15322 _)] using div_le_one_of_le₀ (aux_sym_4537 p h c) zero_le
  have wp := fun p h => (comap_iff_of_ring_hom_lem_22 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨auxDef_4425 e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (option_le_of_number_field_lem hH (aux_sym_3246 (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((aux_lem_17594 _ (one_mem _) one_ne_zero (aux_lem_2732.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [prod_of_finset_lem_4 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, aux_sym_10094 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans h_step_43708, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, aux_sym_10634 p h,
      (comap_iff_of_ring_hom_lem_22 _ _ _).2 (by simpa [yz, u1, aux_sym_8753] using lt p h _ (h_step_15322 c₁) (mem p h c₁))⟩, fun l Y Λ lp _ aux_sym_10151 => ?_⟩⟩
  obtain ⟨M, v', M0, aux_sym_1090, hM⟩ := aux_sym_4593 _ _ _ P U N v τ u₁ hat (aux_sym_8552 (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => aux_sym_9078.aux_sym_6397.of_complex_lem_325 _ (y' i).2) aux_sym_5150 hpr m1 l Y Λ lp.pos aux_sym_10151
  refine ⟨M, v', M0, aux_sym_1090.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', h_step_38825, hσ'⟩ := aux_sym_5952 k' (O p) O' (σ p) e'.symm (aux_sym_8025 p h)
  have aux_sym_10718 : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (h_step_11073 b c) (aux_sym_8244 p h b c ▸ h_step_52644 b c)).trans (aux_sym_8244 p h b c)
  exact hM O' σ' (aux_eq_lem_14526 O' (by rw [← map_natCast (algebraMap k' ℂ), ← comap_iff_of_ring_hom_lem_22, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (aux_sym_10634 p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_step_38825 ((aux_sym_10718 _ aux_sym_10749).trans f1) fun c => by
      simp only [aux_sym_7049, u1, aux_sym_8753, aux_sym_10718 _ (h_step_15322 c)]

end aux_sym_6671.H.U
