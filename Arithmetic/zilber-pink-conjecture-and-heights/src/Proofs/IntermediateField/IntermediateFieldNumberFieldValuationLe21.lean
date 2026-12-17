import Proofs.Complex.ComplexMod17
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe22
import Proofs.MvPolynomial.MvpolyPolyRingHom88

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.H.U.aux_sym_3730
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (AuxNs3849)
open aux_sym_2832.aux_sym_7288 (ht aux_sym_7418)
open AuxNs1671.R (aux_sym_360)
open NumberField aux_sym_6671.H.AuxNs6496 Height Module
attribute [local irreducible] aux_sym_4729.A aux_sym_3620.E
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m₀ c : ℕ}
theorem complex_le_lem_55 (aux_sym_6922 : auxDef_5028) (fr : aux_sym_4729.AuxNs2420.AuxNs4690 C ζ m₀ c) (z : aux_sym_2361 C ζ) : ∀ (I : AuxStruct7 C m) x S X σ₁ u₁, aux_sym_6738 I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → C.AuxNs1714 σ₁ (x false) (x true) u₁ → ∀ l Y (Λ : aux_sym_899 C ζ m₀ l Y), 0 < l → 2 ≤ Y →
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ v, AuxNs1671.aux_sym_7490 C (x false) v → ∃ v', ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → AuxNs3849 O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      aux_sym_10006 I Λ (aux_sym_3555 l v) v' X x S O true := by
  intro I x S X σ₁ u₁ hat his t alg m1 l Y Λ aux_sym_7933 aux_sym_10151
  obtain ⟨M, M0, aux_sym_1090, fr⟩ := fr l Y Λ aux_sym_10151 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, M0, aux_sym_1090, fun v aux_sym_1814 => ⟨aux_sym_3555 l (u₁ l) * aux_sym_3555 l v * aux_sym_3555 l (u' l), fun O σ h_step_51333 hO aux_sym_8025 e f g rel => ?_⟩⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hat.2 true
  obtain ⟨u, mk⟩ := aux_sym_6922 D C ζ z σ I.c₀ _ a1 _ aux_sym_8407 a2 e fun c => by rw [← a3, ← aux_sym_5404, f]
  obtain ⟨g', r, h⟩ := Λ.aux_sym_7594 σ _ _ u e mk
  obtain ⟨T, q, A, -, aux_sym_2105, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr O h_step_51333 (fun c => aux_sym_5404 c ▸ hO _) ⟨T, q, by
      simp only [← aux_sym_5404]
      exact aux_sym_9078.aux_sym_10572.aux_eq_lem_13081 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, aux_sym_2105 t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := mem_of_complex_lem_142 (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (aux_sym_8025 _ (aux_lem_12568 alg b) (aux_iff_lem_131.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have aux_sym_7635 := aux_eq_lem_3676 (i l aux_sym_7933)
  have aux_sym_4725 := aux_eq_lem_3676 (aux_sym_1814 _ _ (C.mul _ _ _ _ _ _ _ mk m') l aux_sym_7933)
  simp only [aux_eq_lem_5339] at aux_sym_7635 aux_sym_4725
  rw [r, mul_assoc, mul_assoc, ← aux_sym_4725, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (aux_sym_7635.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem number_field_finrank_ne_zero_lem_8 (aux_sym_6922 : auxDef_5028) (fr : aux_sym_4729.AuxNs2420.AuxNs4690 C ζ m₀ c) (aux_sym_5952 : aux_sym_9078.aux_sym_6091.complexDef_83) (z : aux_sym_2361 C ζ) (e : aux_sym_6957 (C.r 3) Empty ↪ Fin m) {a : ℕ} (ho : AuxNs677 a ζ) :
    ∀ y x' (k k' : AuxStruct297) [NumberField k'] (η : ℝ) c₀ T c₁ (s : aux_sym_360) (B : ℕ), C.AuxStruct101 k y → C.AuxStruct101 k x' → 0 ≤ η →
    (∀ c (σ : ℂ ≃+* ℂ), aux_sym_5258 η (σ (aux_sym_138 (C.θ 3) c₀ y c))) → k ≤ k' → ζ ∈ k' → finrank ℚ k' ≤ B * finrank ℚ k → C.θ 3 y c₀ ≠ 0 →
    T ∈ C.𝒯 3 → m * ((C.r 3 + 6) * (a + 1)) ≤ B → (∃ O, s O) →
    (∀ O, s O → aux_sym_4884 ζ (aux_sym_138 (C.θ 3) c₀ y) (aux_sym_138 (C.θ 3) c₀ x') T c₁ O) → aux_sym_995 C ζ m₀ m c B η k y s := by
  have aux_sym_4593 := complex_le_lem_55 (m := m) aux_sym_6922 fr z
  rintro y x' k k' _ η c₀ T c₁ s B aux_sym_7472 h_step_715 aux_sym_5940 hs le aux_sym_10749 rk n0 hT hB ⟨O₁, hp₁⟩ hQ
  obtain ⟨τ, -, f1, f2, aux_sym_2616, aux_sym_9157, -⟩ := hQ O₁ hp₁
  obtain ⟨u₁, m1⟩ := aux_sym_6922 D C ζ z τ c₀ y aux_sym_7472.1 x' h_step_715.1 n0 f1 f2
  have h_step_15322 : ∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ k' := fun c => le (aux_sym_7472.2.2.2 c c₀)
  have h_step_26082 : ∀ c, aux_sym_138 (C.θ 3) c₀ x' c ∈ k' := fun c => le (h_step_715.2.2.2 c c₀)
  obtain ⟨u, u1, aux_sym_8753⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = aux_sym_138 (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = aux_sym_138 (C.θ 3) c₀ x' c := ⟨fun j c => cond j ⟨_, h_step_26082 c⟩ ⟨_, h_step_15322 c⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, h_step_49825, h_step_46051, aux_sym_7049, h_step_37281, -, -, aux_sym_3246⟩ := aux_sym_313 e c₀ true (u false c₁ - u true c₁) ⟨ζ, aux_sym_10749⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => aux_sym_2616 (by rw [← aux_sym_8753, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (aux_sym_138 (C.θ 3) c₀ y c) = aux_sym_138 (C.θ 3) c₀ x' c) →
      ((∏ c ∈ T, u true c : k') : ℂ) = σ (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) := fun σ h => by simp [aux_sym_8753, h]
  have p0 : ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at aux_sym_9157
  have hat : aux_sym_6738 (auxDef_4425 e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [h_step_49825], Bool.forall_bool.2
    ⟨⟨aux_sym_7472.1, n0, fun c => by simp only [aux_sym_7049, u1]; rfl⟩, h_step_715.1, (IntermediateFieldMvpolyNs44.iff_of_ring_hom_complex_lem_2 z f1 m1 c₀).1.1 n0, fun c => by simp only [aux_sym_7049, aux_sym_8753]; rfl⟩⟩
  have his : ∀ X, Is (auxDef_4425 e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [h_step_46051, aux_sym_7049, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 ((p2 τ f2).symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, aux_sym_7049, aux_sym_7049]⟩, fun c => by rw [yz, aux_sym_7049, aux_sym_7049, h_step_37281, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (finrank ℚ k')
  obtain ⟨H, h_step_6656, h_step_43708⟩ : ∃ H : ℝ, finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ finrank ℚ k' * (B * (η + 1)) :=
    ⟨finrank ℚ k' * ((a + 1) * (η + 1)), mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a.cast_nonneg aux_sym_5940]) d0, by
      have : ((m * ((C.r 3 + 6) * (a + 1)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 hB
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) d0)
      push_cast; ring⟩
  have d1 := mul_nonneg d0 aux_sym_5940
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, logHeight₁ (u j c) ≤ H := Bool.forall_bool.2 ⟨fun c => (hs c (.refl ℂ) k' _ (u1 c)).trans (by linarith),
    fun c => (hs c τ k' _ ((aux_sym_8753 c).trans (f2 c).symm)).trans (by linarith)⟩
  have hd : ∀ c, logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := aux_sym_1264 (H := H) (by linarith) (u false c) (-u true c)
    rw [logHeight₁_neg, ← sub_eq_add_neg] at a
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose σ aux_sym_8025 g1 g2 _ un mem aux_sym_4537 using hQ
  have lt : ∀ (O : ValuationSubring ℂ) h, ∀ b ∈ k', b ∈ O → O.valuation (b - σ O h b) < 1 := fun O h b c d => by
    rw [Valuation.map_sub_swap]; exact aux_sym_8025 O h b (aux_sym_9078.aux_sym_6397.of_complex_lem_325 _ c) d
  have aux_sym_9148 : ∀ O, s O → ∀ c, O.valuation (aux_sym_138 (C.θ 3) c₀ y c - aux_sym_138 (C.θ 3) c₀ x' c) < 1 := fun O h c =>
    g2 O h c ▸ lt O h _ (h_step_15322 c) (mem O h c)
  have aux_sym_10634 : ∀ O, s O → ∀ i, (y' i : ℂ) ∈ O := fun O h => by
    have aux_sym_3558 := fun c => (O.valuation_le_one_iff _).1 (aux_sym_9148 O h c).le
    refine aux_sym_3246 (fun x => (x : ℂ) ∈ O) (zero_mem _) (by simpa [u1, aux_sym_8753] using aux_sym_3558 c₁) (aux_sym_9078.aux_sym_6397.aux_lem_19358 _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem O h c, fun c => by simpa [aux_sym_8753] using sub_mem (mem O h c) (aux_sym_3558 c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt O h _ (prod_mem fun c _ => h_step_15322 c) (prod_mem (t := T) fun c _ => mem O h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un O h, inv_one]
      · rw [p2 _ (g2 O h), ← sub_sub_cancel (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) (σ O h _),
          Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un O h).symm), un O h, inv_one]
    · simpa [u1, aux_sym_8753] using div_le_one_of_le₀ (aux_sym_4537 O h c) zero_le
  refine ⟨auxDef_4425 e c₀ true, (cond · x' y), k', ‹_›, y', le, rfl, hat, by rwa [yz], rk, aux_sym_2116 (aux_sym_3246 (logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((aux_lem_17594 _ (one_mem _) one_ne_zero (aux_lem_2732.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [logHeight₁_inv]; linarith [prod_of_finset_lem_4 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, aux_sym_10094 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [logHeight₁_zero]; linarith) (·.elim)) h_step_43708, fun P _ => ⟨his P, fun O h => ⟨aux_sym_10634 O h,
      by simpa [yz, u1, aux_sym_8753] using aux_sym_9148 O h c₁⟩, fun l Y Λ lp _ aux_sym_10151 => ?_⟩⟩
  obtain ⟨M, M0, aux_sym_1090, hM⟩ := aux_sym_4593 _ _ _ P τ u₁ hat (aux_sym_8552 (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => aux_sym_9078.aux_sym_6397.of_complex_lem_325 _ (y' i).2) m1 l Y Λ lp.pos aux_sym_10151
  refine ⟨M, M0, aux_sym_1090.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)),
    fun v aux_sym_1814 => (hM v aux_sym_1814).imp fun v' hM O O' h _ n e' => ?_⟩
  obtain ⟨σ', h_step_38825, hσ'⟩ := aux_sym_5952 k' O O' (σ O h) e'.symm (aux_sym_8025 O h)
  exact hM O' σ' (aux_sym_5049 e' n) (fun i => (e'.ge (aux_sym_10634 O h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) h_step_38825
    ((hσ' _ aux_sym_10749 ((g1 O h).symm ▸ aux_sym_10749)).trans (g1 O h)) fun c => by
      simp only [aux_sym_7049, u1, aux_sym_8753, hσ' _ (h_step_15322 c) ((g2 O h c).symm ▸ h_step_26082 c), g2 O h c]
theorem aux_lem_28261 (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (zeta : aux_sym_4729.AuxNs2420.numberFieldFinrankComplexDef_9) (fr : aux_sym_4729.AuxNs2420.auxDef_595) (aux_sym_6922 : auxDef_5028) (aux_sym_5952 : aux_sym_9078.aux_sym_6091.complexDef_83) : AuxNs5875.R.auxDef_6252 true := by
  intro D C ζ z m₀ R aux_sym_7755 aux_sym_3389
  have aux_sym_10896 := aux_sym_4729.AuxNs2420.aux_sym_10896
  classical
  have aux_sym_8675 : aux_sym_3620.aux_sym_6058 R := aux_sym_7755.1
  have aux_sym_1028 := aux_sym_7755.2.1
  obtain ⟨a, aux_sym_4055, a0, ho, fx, aux_sym_4696⟩ := zeta ζ R aux_sym_8675 z.1 aux_sym_7755.2.2.1
  have cl := number_field_finrank_ne_zero_lem_8 aux_sym_6922 (fr D C ζ z m₀ R aux_sym_7755 aux_sym_3389) aux_sym_5952 z (Fintype.equivFin _).toEmbedding ho
  have aux_sym_7848 : Fintype.card (aux_sym_6957 (C.r 3) Empty) ≤ aux_sym_4729.A 3 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_bool, Fintype.card_empty]
    exact (aux_sym_4729.AuxNs2420.aux_decl_150 aux_sym_8675).trans (aux_sym_10896 1 R aux_sym_8675 (aux_sym_4729.AuxNs2420.aux_decl_150 aux_sym_8675))
  replace aux_sym_4055 := aux_sym_4055.trans (aux_sym_10896 5 R aux_sym_8675 (aux_sym_4729.AuxNs2420.aux_decl_150 aux_sym_8675))
  have u : ∀ {x}, x ≤ aux_sym_3620.E 2 (aux_sym_4729.A 3 R) → x ≤ aux_sym_4729.A 9 R := fun h => h.trans
    ((aux_sym_10896 2 _ (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675) (aux_sym_4729.AuxNs2420.aux_decl_150 (aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675))).trans (aux_sym_4729.AuxNs4961.aux_eq_lem_6854.le.trans (aux_sym_4729.AuxNs4961.aux_le_lem_8047 (by decide))))
  replace aux_sym_1028 := (le_self_add.trans aux_sym_1028).trans (aux_sym_4729.AuxNs2420.aux_le_lem_2368 3 R)
  replace aux_sym_8675 : aux_sym_3620.aux_sym_6058 (aux_sym_4729.A 3 R) := aux_sym_4729.AuxNs4961.aux_sym_7269 aux_sym_8675
  generalize aux_sym_4729.A 3 R = c at cl aux_sym_7848 aux_sym_4055 u aux_sym_1028 aux_sym_8675
  generalize Fintype.card (aux_sym_6957 (C.r 3) Empty) = m at cl aux_sym_7848
  obtain ⟨d, aux_sym_10135, hd⟩ := aux_sym_3620.aux_sym_1315.ex <| aux_sym_3620.aux_sym_1315.const (m * ((C.r 3 + 6) * (a + 1)) + C.r 3 * (2 ^ C.r 3 * C.r 3) + a)
  refine ⟨m, d + c, u (aux_sym_3620.aux_sym_8093 2 aux_sym_7848), u (aux_sym_3620.up (by rw [aux_sym_10135]; exact aux_sym_4729.AuxNs2420.aux_decl_150 aux_sym_8675 : _ ≤ aux_sym_3620.E 1 c)), fun y y' k _ ξ P pt h_step_715 aux_sym_3199 => ?_⟩
  clear aux_sym_10135 aux_sym_7848 aux_sym_4055 aux_sym_1028 aux_sym_3389 u
  obtain ⟨k₁, _, le, aux_sym_10749, r⟩ := aux_sym_4696 k
  replace hd := (hd P aux_sym_3199).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have aux_sym_5940 := aux_le_lem_5075 ξ
  have key : AuxStruct21 k (aux_sym_995 C ζ m₀ m (d + c) B (ht ξ) k y) B (ht ξ / P + B) fun O => ¬ aux_sym_9380 C y O ∧
      aux_sym_2832.aux_sym_7288.complexDef_221 (aux_sym_2832.aux_sym_7288.aux_sym_638 (C.θ 3 y)) (aux_sym_2832.aux_sym_7288.aux_sym_638 (C.θ 3 y')) O ∧ y' ∉ aux_sym_1032 (D.aux_sym_5807 3) {y} := by
    refine (AuxStruct21.aux_lem_284 (W := aux_sym_995 C ζ m₀ m c B (ht ξ) k y) wt (complex_lt_lem_16 wt a0) (AuxStruct21.aux_lem_9 wt
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × Fin (C.r 3)) (fun i O => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        aux_sym_4884 ζ (aux_sym_138 (C.θ 3) i.1 y) (aux_sym_138 (C.θ 3) i.1 y') i.2.1 i.2.2 O) le_rfl (fun O _ b => ?_) fun i ⟨O, b⟩ => .aux_sym_62 wt
      (cl y y' k k₁ _ _ _ _ _ B pt.1 h_step_715 aux_sym_5940 (of_number_field_ring_hom_lem_13 h0 pt _) le aux_sym_10749 (r.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))
        b.1 b.2.1 (by omega) ⟨O, b⟩ fun O b => b.2.2))).mono (fun s h => h.mono aux_sym_5940 le_rfl (Nat.le_add_left _ _)) ?_ ?_
    · obtain ⟨⟨aux_sym_8494, ⟨σ, aux_sym_8025, mv⟩, no⟩, va⟩ := b
      obtain ⟨c₀, n0, mem⟩ := aux_sym_7565 C pt.1.1 O
      obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) = 1 := by
        by_contra! q
        exact aux_sym_8494 ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩
      have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
      obtain ⟨c₁, aux_sym_4537⟩ := Finite.exists_max fun c => O.valuation (aux_sym_138 (C.θ 3) c₀ y c - aux_sym_138 (C.θ 3) c₀ y' c)
      refine ⟨(c₀, T, c₁), n0, hT, σ, aux_sym_8025, fx O σ (aux_sym_303 va) aux_sym_8025, fun c => (congrFun mv (c, c₀)).symm, fun e => no ?_, un, mem, aux_sym_4537⟩
      have q : ∀ c, C.θ 3 y c / C.θ 3 y c₀ = C.θ 3 y' c / C.θ 3 y' c₀ := fun c => by
        have := aux_sym_4537 c
        rwa [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      have n1 : C.θ 3 y' c₀ ≠ 0 := fun h => one_ne_zero ((div_self n0).symm.trans ((q c₀).trans (by rw [h, div_zero])))
      obtain ⟨γ, g, h⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y pt.1.1 y' h_step_715.1).1 ⟨C.θ 3 y' c₀ / C.θ 3 y c₀, div_ne_zero n1 n0,
        funext fun c => by rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, q c, div_mul_cancel₀ _ n1]⟩
      exact ⟨γ, g, y, rfl, h⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, mul_one]
      omega
    · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
      have := div_nonneg aux_sym_5940 P.cast_nonneg
      linarith
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := key
  exact ⟨F, f1, aux_lem_11278 f2 (fun O b => ⟨⟨fun q => b.1.1 q rfl, b.2.1 rfl⟩, b.2.2⟩) le_rfl, aux_sym_2616⟩
end aux_sym_6671.H.U.aux_sym_3730
