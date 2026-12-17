import Proofs.MvPolynomial.MvpolyPolyRingHomLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe31

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
open NumberField aux_sym_6671.H.AuxNs6496 Classical
open aux_sym_4729.AuxNs2420 (aux_sym_10453 aux_sym_360 AuxNs4690 aux_decl_150 aux_sym_1136 aux_lem_9651 aux_lem_19612 eval_eq_zero_of_card_lem aux_le_lem_2368 aux_eq_lem_6854)
open aux_sym_3620 (aux_le_lem_6896 aux_eq_lem_9873 aux_le_lem_7464 aux_le_lem_9176)
attribute [local irreducible] aux_sym_3620.E
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m₀ : ℕ}

section
variable (loc : aux_sym_4729.AuxNs2420.aux_sym_672) (hB : aux_sym_9078.aux_sym_6091.auxDef_10264) (hH : aux_sym_9078.aux_sym_6091.finrankDef_7) (z : aux_sym_2361 C ζ) (aux_sym_1814 : auxDef_2716 C) (G : aux_sym_1905 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (aux_sym_3759 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ aux_decl_700 G.x) (aux_sym_6682 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ p₀))
  (E : aux_sym_6957 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m) {X : ℕ} (hX : aux_sym_3620.aux_sym_6058 X)
  (sz : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card < X) (fr : AuxNs4690 C ζ m₀ X)
include loc hB hH z aux_sym_1814 aux_sym_3759 e0 hΨ aux_sym_6682 x0 n₀ hj E hX sz fr
theorem number_field_finrank_ne_zero_lem_3 {c : ℕ} (aux_sym_4538 : c = aux_sym_3620.E 9 X) (t : Fin G.n → G.K) (aux_sym_10448 : ∀ ψ ∈ Ψ, aux_sym_10453 t (N * ψ) X) : ∀ a, AuxNs1472 Ψ N e a t → ∀ y (k : AuxStruct297) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : aux_sym_4464 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → auxDef_4041 D U y → D.AuxNs244 U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : AuxStruct297) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, aux_sym_6486 (C.𝒯 3) (aux_sym_138 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → AuxStruct21 (aux_sym_995 C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  intro a tow y k _ η U N₀ v s pt g d A A' B hy aux_sym_5940 aux_sym_5150 hpr n0 hp h0 hb hd aux_sym_2105 hc ⟨p₁, h₁⟩ hQ
  have hL := loc D C ζ z m₀ G.n N e G.M X G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 aux_sym_1814 aux_sym_3759 e0 G.pos n₀
    (tow.1.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) (fun o => ⟨aux_sym_6682 o, by rw [map_mul, map_natCast, hj]⟩)
    hX sz fr aux_sym_10448
  rw [← aux_sym_4538] at hL
  clear aux_sym_4538 sz
  rw [add_mul _ 1 A, one_mul] at hc
  choose! pp O π vp h_step_51333 h_step_31248 mem aux_sym_8494 ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (aux_sym_138 (C.θ 3) c₀ y) := fun o => by
    rw [aux_lem_585 pt (natCast_mem _ _) (G.aux_sym_6480 o), aux_eq_lem_4, hp]
  obtain ⟨T, hT, aux_sym_8380⟩ := (C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 y hy
  replace aux_sym_8380 : ∀ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 aux_sym_8380 c h) n0
  have h_step_29186 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (aux_sym_6682 _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (aux_sym_8380 c h) ((vb (some c)).symm.trans (by rw [q, aux_sym_290]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, aux_sym_7370⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p ∈ s, (O p).valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ S := by
    have k : ∀ p ∈ s, (O p).valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) = (O p).valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
      fun p h => by
      rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun c b => by rw [← ord p h _ (h_step_29186 c b), vb, map_mul, h_step_51333 p h, one_mul]; rfl
    obtain ⟨c, b, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun q => ((aux_sym_8494 p₁ h₁ T hT).trans_lt (h_step_31248 p₁ h₁)).ne
      ((k p₁ h₁).trans ((congrArg _ q).trans (pow_zero _)))
    exact ⟨_, (Finset.sum_le_card_nsmul _ _ _ fun c b => (h0 _ (h_step_29186 c b)).2.le).trans
      (Nat.mul_le_mul_right _ (T.card_le_univ.trans_eq (Fintype.card_fin _))), ⟨_, h_step_29186 c b, q⟩, k⟩
  have i₁ := fun {ψ} (h : ψ ∈ Ψ) => Finset.mem_insert_of_mem (b := 0) h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (val pt ψ₁) (Nat.pos_of_ne_zero a₁)
  obtain ⟨k', _, le, aux_sym_8840, rk⟩ := number_field_poly_le_of_mvpoly_lem k (Polynomial.monic_X_pow_sub_C (MvPolynomial.X ()) a₁) (u := fun _ => val pt ψ₁)
    (fun _ => (hb _ (.inl (i₁ q₁))).1) (a := fun _ : Unit => w) fun _ => by simp [aux_sym_1037, hw]
  rw [Polynomial.natDegree_X_pow_sub_C, Fintype.card_unit, pow_one] at rk
  replace rk := (rk.trans (Nat.mul_le_mul_left _ (h0 _ q₁).2.le)).trans hd
  lift w to k' using aux_sym_8840 ()
  have aux_sym_6643 : w ≠ 0 := by rintro rfl; exact (h0 _ q₁).1 (hw.symm.trans (zero_pow a₁))
  have aux_sym_3482 : ∀ p ∈ s, (O p).valuation (π p) = (O p).valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have h_step_44968 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have aux_sym_3610 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c := fun T => by simp [h_step_44968]
  obtain ⟨H, aux_sym_2954⟩ : ∃ H : ℝ, H = (d * g : ℕ) * (η + 1) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [aux_sym_2954]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → Height.logHeight₁ (f b) ≤ H := fun b h =>
    ((hb b h).2 k' le _ (hf b h)).trans (by rw [aux_sym_2954, Nat.cast_mul, mul_assoc]; gcongr)
  have hz : Height.logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), Height.logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (Height.zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_step_2415 : ∀ {i j : ℕ}, i ≤ j → Height.logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [Height.logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := prod_of_finset_lem_4 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine AuxStruct21.aux_lem_284 (aux_sym_4211 k' w A') (by positivity) le_rfl (fun s h => aux_lem_12693 hB aux_sym_2105 (aux_sym_2954 ▸ hz) aux_sym_6643 s fun p b => (h p b).2) fun s' _ h => .aux_sym_62 ?_
  obtain ⟨y', yz, h_step_49825, h_step_46051, aux_sym_7049, -, h_step_43982, h_step_11774, aux_sym_3246⟩ := aux_sym_313 E c₀ false w (f (G.ξ none)) (fun _ => w ^ S / ∏ c ∈ T, f (G.ξ (some c)))
    (fun _ c => f (G.ξ (some c))) (fun _ => 0) (fun T => if T ∈ C.𝒯 3 then (∏ c ∈ T, f (G.ξ (some c))) / w else 0)
    (Sum.elim (fun ψ => f ψ.1) fun i => f (t i) / w ^ a (t i))
  have hat : aux_sym_6738 (auxDef_4425 E c₀ false) ζ (fun _ => y) fun i => y' i := ⟨by simp only [h_step_49825, h_step_44968]; rfl, fun j => ⟨hy, n0, fun c => by
    simp only [aux_sym_7049, h_step_44968]; rfl⟩⟩
  obtain ⟨σ, aux_sym_7479⟩ : ∃ σ : G.K → Fin m, ∀ ψ ∈ insert 0 Ψ, y' (σ ψ) = f ψ :=
    ⟨fun ψ => if h : _ then E (.inr (.inr (.inr (.inr (.inr (.inl ⟨ψ, h⟩)))))) else E (.inl true), fun ψ h => by simp only [dif_pos h, h_step_11774]; rfl⟩
  have r1 := mul_nonneg (C.r 3).cast_nonneg H0
  have r2 := mul_nonneg A.cast_nonneg H0
  have aux_sym_1252 := mul_nonneg (C.r 3 * A).cast_nonneg H0
  refine ⟨auxDef_4425 E c₀ false, fun _ => y, k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz], by omega,
    (option_le_of_number_field_lem hH (aux_sym_3246 (Height.logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [Height.logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (aux_sym_10094 _ _).trans (by linarith [h_step_2415 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [Height.logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(aux_sym_10094 _ _).trans (by linarith [hP T]), by rw [Height.logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (aux_sym_10094 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_step_2415 (h0 _ (tow.2.1 i)).2.le])⟩))).trans ?_, fun P aux_sym_4503 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [aux_sym_7049, yz, h_step_43982, if_pos h, mul_div_cancel₀ _ aux_sym_6643]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' U N₀ P v s' _ tow rfl nofun hat (by omega) (by rwa [yz])
      aux_sym_5150 hpr (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [aux_sym_7479 _ (i₁ (tow.2.1 i)), yz, h_step_11774, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ aux_sym_6643)]) fun p b => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * (d * g)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    rw [aux_sym_2954]; push_cast; ring
  · simp only [h_step_46051, aux_sym_7049, yz]
    exact div_mul_cancel₀ _ fun q => Finset.prod_ne_zero_iff.2 aux_sym_8380 ((aux_sym_3610 T).symm.trans (congrArg Subtype.val q))
  · have := aux_sym_10227 pt (fun ψ : ↥(insert 0 Ψ) => aux_mem_lem_2043 (hΨ _ ψ.2)) F
    rw [q, aux_sym_290] at this
    rw [map_zero, this]
    exact (MvPolynomial.comp_aeval_apply _ (algebraMap k' ℂ).toIntAlgHom F).trans
      (congrArg (aeval · F) (funext fun ψ => (congrArg Subtype.val (aux_sym_7479 _ ψ.2)).trans (hf _ (.inl ψ.2))))
  · rw [aux_sym_7479 _ (aux_sym_6682 o), hf _ (.inl (aux_sym_6682 o)), vb]
    cases o <;> simp [h_step_49825, aux_sym_7049, h_step_44968]
  obtain ⟨b, nb⟩ := h p b
  have wp := (comap_iff_of_ring_hom_lem_22 (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p b)
  have aux_sym_3055 := (aux_sym_3482 p b).ge.trans_lt (h_step_31248 p b)
  have aux_sym_4658 : ∀ ψ ∈ Ψ, (O p).valuation (f ψ) = (O p).valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, aux_sym_3482 p b]
  obtain ⟨ϖ, -, h_step_35678, aux_sym_4537, aux_sym_9748⟩ := aux_sym_4795 _ (Nat.cast_ne_zero.2 (pp p b).ne_zero) wp
  obtain ⟨i, hi⟩ := aux_sym_9748 w (((O p).valuation_le_one_iff _).1 aux_sym_3055.le) aux_sym_6643
  refine ⟨pp p b, wp, aux_sym_3246 (fun x => (x : ℂ) ∈ O p) (zero_mem _) (((O p).valuation_le_one_iff _).1 aux_sym_3055.le)
    (h_step_44968 none ▸ aux_sym_9078.aux_sym_6397.aux_lem_19358 _ z.1) (fun _ => ?_) (fun _ c => h_step_44968 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [aux_sym_7479 _ (i₁ q), yz, ← map_pow, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, map_pow, map_pow]; exact aux_sym_4658 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((comap_iff_of_ring_hom_lem_22 _ _ _).2 aux_sym_3055).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb ⟨aux_sym_6643, pp p b, _, ϖ, wp, h_step_35678,
      hi.trans_le (pow_le_pow_right_of_le_one' h_step_35678.le (by omega))⟩, h_step_35678, aux_sym_4537, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
  · rw [IntermediateField.coe_div, aux_sym_3610, IntermediateField.coe_pow, map_div₀, map_pow, aux_sym_7370 p b, aux_sym_3482 p b]
    exact div_le_one_of_le₀ le_rfl zero_le
  · split_ifs with q
    · rw [IntermediateField.coe_div, aux_sym_3610, map_div₀]
      exact div_le_one_of_le₀ ((aux_sym_8494 p b T q).trans_eq (aux_sym_3482 p b)) zero_le
    · simp
  · rcases Finset.mem_insert.1 ψ.2 with q | q
    · rw [Sum.elim_inl, hf _ (.inl ψ.2), q, aux_sym_290, map_zero]; exact zero_le
    · exact (aux_sym_4658 _ q).trans_le (pow_le_one' aux_sym_3055.le _)
  · rw [Sum.elim_inr, IntermediateField.coe_div, IntermediateField.coe_pow, map_div₀, map_pow, aux_sym_4658 _ (tow.2.1 i)]
    exact div_le_one_of_le₀ le_rfl zero_le

theorem ring_hom_complex_ne_zero_lem_7 (aux_sym_10622 : aux_sym_4729.AuxNs2420.numberFieldFinrankComplexDef_9) (al : aux_sym_4729.aux_sym_1701 X ζ) (aux_sym_1718 : m ≤ X) (h_step_35557 : ∀ ψ ∈ insert 0 Ψ, aux_sym_10453 G.ξ ψ X)
    (tow : ∀ a, ∃ t : Fin G.n → G.K, AuxNs1472 Ψ N e a t ∧ ∀ ψ ∈ Ψ, aux_sym_10453 t (N * ψ) X) : ∃ c ≤ aux_sym_3620.E 12 X, ∀ y (k : AuxStruct297) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : aux_sym_4464 G.x →+* ℂ),
    C.AuxStruct101 k y → C.AuxNs211 k y η → auxDef_4041 D U y → D.AuxNs244 U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) < 1) →
    AuxStruct21 (aux_sym_995 C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  obtain ⟨c₁, e₁⟩ : ∃ c₁, c₁ = aux_sym_3620.E 9 X := ⟨_, rfl⟩
  have aux_sym_446 := number_field_finrank_ne_zero_lem_3 loc hB hH z aux_sym_1814 G aux_sym_3759 e0 hΨ aux_sym_6682 x0 n₀ hj E hX sz fr e₁
  obtain ⟨a, a1, a0, ho, -, aux_sym_4696⟩ := aux_sym_10622 ζ X hX z.1 al
  have aux_sym_4746 := G.pos
  obtain ⟨F, cF, hF⟩ : ∃ F : Finset G.K, Fintype.card F ≤ X ∧ ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, (Fintype.card_coe _).trans_le ((Finset.card_union_le _ _).trans ((add_le_add
      (Finset.card_insert_le _ _) Finset.card_image_le).trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))),
      fun b => by rw [Finset.mem_union]; simp⟩
  have aux_sym_3981 : ∀ b : F, b.1 ∈ aux_sym_4464 G.x ∧ aux_sym_10453 G.ξ b.1 X := fun b => ((hF _).1 b.2).elim (fun h => ⟨aux_mem_lem_2043 (hΨ _ h), h_step_35557 _ h⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.aux_sym_6480 o, aux_lem_9651 hX o⟩
  obtain ⟨M, M0, aux_sym_1090, hM⟩ : ∃ M : ℕ, 0 < M ∧ M ≤ 1 ∧ ∀ b : F, aux_sym_10453 G.ξ (M * b.1) X :=
    ⟨1, one_pos, le_rfl, fun b => by rw [Nat.cast_one, one_mul]; exact (aux_sym_3981 b).2⟩
  obtain ⟨q, hq, aux_sym_638⟩ := eval_eq_zero_of_card_lem hX cF hM
  have aux_sym_6754 : aux_sym_3620.E 1 X ≤ c₁ := e₁ ▸ aux_le_lem_9176 (by omega) X
  generalize aux_sym_3620.E 1 X = Y at hq aux_sym_6754
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨c, aux_sym_8599, hc⟩ : ∃ c, c + c₁ ≤ aux_sym_3620.E 12 X ∧ ∀ P, 2 ≤ P → (fun d => (fun A => m * ((C.r 3 + 1) * (A + 1) * (d * A * g)) + d * A +
      (C.r 3 + 1) * A + aux_sym_1756 (A ^ Ψ.card) (d * A * g) P + (A ^ Ψ.card + (c₁ + (M * G.M + 1)))) (aux_sym_1756 Ψ.card (d * g) P))
        (P * a * Y ^ Fintype.card F) ≤ P ^ c := by
    have aux_sym_8729 : X ≤ c₁ := e₁ ▸ aux_le_lem_6896 9 X
    have h₁ := hX.mono aux_sym_8729
    replace a1 : a ≤ c₁ := a1.trans (e₁ ▸ aux_le_lem_9176 (by omega) X)
    have aux_sym_3055 : Y ^ Fintype.card F ≤ aux_sym_3620.E 1 c₁ := aux_decl_150 h₁
    have aux_sym_2416 : g ≤ aux_sym_3620.E 1 c₁ := by rw [hg]; exact aux_decl_150 h₁
    have aux_sym_9490 : c₁ + (M * G.M + 1) ≤ aux_sym_3620.E 1 c₁ := aux_decl_150 h₁
    have hW := h₁.E 1
    have aux_sym_4648 := (aux_le_lem_6896 1 c₁).trans (aux_le_lem_6896 1 _)
    have h_step_39768 : aux_sym_3620.E 1 (aux_sym_3620.E 1 c₁) + c₁ ≤ aux_sym_3620.E 12 X := le_trans (aux_decl_150 (hW.E 1)) (by rw [e₁, aux_eq_lem_9873, aux_eq_lem_9873, aux_eq_lem_9873])
    generalize aux_sym_3620.E 1 c₁ = W at aux_sym_3055 aux_sym_2416 aux_sym_9490 h_step_39768 hW
    have aux_sym_6267 := aux_sym_1136 hW
    have pd := ((aux_sym_360.aux_decl_6 (X := W)).mul (.const a)).mul (.const (Y ^ Fintype.card F))
    have aux_sym_6909 := fun {j j' n d} (n' : aux_sym_360 j W n) (d' : aux_sym_360 j' W d) => show aux_sym_360 _ W (fun P => aux_sym_1756 (n P) (d P) P) from
      (((aux_sym_360.const 2).mul .aux_decl_6).mul (n'.mul d')).add (.const 1)
    have aux_sym_2443 := aux_sym_6909 (.const Ψ.card) (pd.mul (.const g))
    have pr := aux_sym_360.const (X := W) (C.r 3 + 1)
    exact ⟨_, h_step_39768, ((((((aux_sym_360.const m).mul ((pr.mul (aux_sym_2443.add (.const 1))).mul ((pd.mul aux_sym_2443).mul (.const g)))).add (pd.mul aux_sym_2443)).add
      (pr.mul aux_sym_2443)).add (aux_sym_6909 (aux_sym_2443.pow Ψ.card) ((pd.mul aux_sym_2443).mul (.const g)))).add ((aux_sym_2443.pow Ψ.card).add
        (.const (c₁ + (M * G.M + 1))))).ex hW⟩
  refine ⟨c + c₁, aux_sym_8599, fun y k η U N₀ v P s pt aux_sym_7472 hs aux_sym_5150 hpr aux_sym_3199 hk n0 hp h0 hQ => ?_⟩
  clear aux_sym_8599 e₁ sz
  replace hc := (hc P aux_sym_3199).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := aux_sym_7472.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have aux_sym_5940 := hs.1
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace aux_sym_638 : ∀ b : F, q.eval₂ (aux_sym_1037 fun o : Option _ => o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := AuxNs991.aux_lem_18375 pt G.aux_sym_6480 (mul_mem (natCast_mem _ M) (aux_sym_3981 b).1) (aux_sym_638 b)
    rwa [funext hp, aux_lem_585 pt (natCast_mem _ M) (aux_sym_3981 b).1, aux_eq_lem_4] at this
  obtain ⟨k₀, _, l₀, aux_sym_10749, r₀⟩ := aux_sym_4696 k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := number_field_poly_le_of_mvpoly_lem k₀ hq.1 (Option.forall.2 ⟨aux_sym_10749, fun c => l₀ (aux_sym_7472.2.2.2 c c₀)⟩) aux_sym_638
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, aux_sym_4982, t0, t1, t2⟩ := aux_lem_484 hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : AuxStruct297) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ aux_sym_2850] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, aux_sym_8753⟩ := aux_sym_5102 hq (aux_sym_5940.trans l) t0 (aux_sym_638 ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have aux_sym_10939 : AuxNs677 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) aux_sym_5940, mul_nonneg M.cast_nonneg aux_sym_5940]
    exact ⟨i, fun k' _ le x e => aux_lem_17594 x (mul_mem (pow_mem (le (l₁ (l₀ aux_sym_4982))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) aux_sym_2850)
      ((u1.mul aux_sym_10939).mono u4) (by rw [e, mul_assoc]; exact aux_sym_8753.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have aux_sym_1305 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have aux_sym_8407 := aux_sym_8482 (n := Ψ.card) (d := d * g) aux_sym_5940 aux_sym_3199 (A := aux_sym_1756 _ _ P) rfl
  have aux_sym_2105 : 0 < aux_sym_1756 Ψ.card (d * g) P := Nat.succ_pos _
  generalize aux_sym_1756 Ψ.card (d * g) P = A at hc aux_sym_8407 aux_sym_2105
  have aux_sym_6691 := aux_sym_8482 (n := A ^ Ψ.card) (d := d * A * g) aux_sym_5940 aux_sym_3199 (A := aux_sym_1756 _ _ P) rfl
  have A1 : 0 < aux_sym_1756 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize aux_sym_1756 (A ^ Ψ.card) (d * A * g) P = A' at hc aux_sym_6691 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (AuxStruct21.aux_lem_284 (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => log_sum_le_of_prime_lem_3 (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    AuxStruct21.aux_lem_284 (fun p => ∃ ψ, aux_sym_4211 k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (AuxNs334 (fun ψ => aux_sym_4211 k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => aux_lem_12693 hB aux_sym_2105
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (aux_sym_1305 ψ)).trans (by simpa using aux_sym_8407)) fun s₂ _ h₂ => (AuxStruct21.card_of_finset_lem_3 (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => aux_sym_6486 (C.𝒯 3) (aux_sym_138 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using aux_sym_6691)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, aux_sym_8494⟩ := hQ p b
    have wp := (comap_iff_of_ring_hom_lem_22 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_step_31248, aux_sym_4537, aux_sym_9748⟩ := aux_sym_4795 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => aux_sym_9748 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (aux_iff_lem_131.1 (aux_iff_lem_1957.2 ⟨q, hq.1, aux_sym_638 ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨aux_sym_9078.aux_sym_6397.aux_lem_19358 O z.1, mem⟩))
      rwa [map_mul, aux_eq_lem_14526 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (aux_sym_1305 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, aux_sym_1305 ψ, pp, _, π, wp, h_step_31248, (hj ψ).trans_le (pow_le_pow_right_of_le_one' h_step_31248.le c)⟩⟩,
      pp, O, π, vp, aux_eq_lem_14526 O vp pp fun h => nd (h.mul_left _), (comap_iff_of_ring_hom_lem_22 _ O π).1 h_step_31248, mem, fun T h => (comap_lem_5 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (aux_sym_7472.2.2.2 c c₀))⟩ π).1 (aux_sym_4537 _ ((comap_iff_of_ring_hom_lem_22 _ O _).2 (aux_sym_8494 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, aux_sym_8248, aux_sym_10448⟩ := tow (ex a)
    exact (aux_sym_446 t aux_sym_10448 _ aux_sym_8248 y k₁ η U N₀ v s pt g _ A A' B aux_sym_7472.1 aux_sym_5940 aux_sym_5150 hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono aux_sym_5940 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.aux_sym_4729.AuxNs2420.aux_sym_8575 : aux_sym_4729.AuxNs2420.auxDef_12165 := by
  intro aux_sym_10896 _ _ aux_sym_10411 mono aux_sym_10622 free loc hB hH D C ζ z m₀ R aux_sym_7755 aux_sym_6506 aux_sym_1814
  have fr := free D C ζ z m₀ R aux_sym_7755 aux_sym_6506
  have aux_sym_6736 := aux_le_lem_2368 3 R
  have aux_sym_3867 : aux_sym_4729.A 3 (aux_sym_4729.A 3 R) ≤ aux_sym_4729.A 9 R := (aux_le_lem_2368 3 _).trans_eq (by rw [aux_eq_lem_6854, aux_eq_lem_6854])
  generalize aux_sym_4729.A 3 R = R₁ at fr aux_sym_6736 aux_sym_3867
  have h₁ : aux_sym_3620.aux_sym_6058 R₁ := le_trans aux_sym_7755.1 aux_sym_6736
  have rR := aux_sym_7755.2.1.trans aux_sym_6736
  obtain ⟨Y, aux_sym_7699⟩ : ∃ Y, Y = aux_sym_3620.E (20 * R₁ + 20) (aux_sym_3620.E ((20 * R₁ + 20 + R₁ + 9) * (R₁ + 1)) R₁) := ⟨_, rfl⟩
  have h_step_28950 : R₁ ≤ Y := aux_sym_7699 ▸ (aux_le_lem_6896 _ _).trans (aux_le_lem_6896 _ _)
  have hY := h₁.mono h_step_28950
  have top : aux_sym_3620.E 15 Y ≤ aux_sym_4729.A 9 R := le_trans (by rw [aux_sym_7699, aux_eq_lem_9873, aux_eq_lem_9873]; exact aux_sym_10896 _ R₁ h₁ (aux_decl_150 h₁)) aux_sym_3867
  obtain ⟨m, em⟩ : ∃ m, m = aux_sym_3620.E 1 Y := ⟨_, rfl⟩
  have h_step_51329 : Y ≤ m := em ▸ aux_le_lem_6896 1 Y
  have hm := hY.mono h_step_51329
  obtain ⟨c, aux_sym_4538⟩ : ∃ c, c = aux_sym_3620.E 12 m := ⟨_, rfl⟩
  have aux_sym_9701 : m ≤ c := aux_sym_4538 ▸ aux_le_lem_6896 12 m
  obtain ⟨d, aux_sym_7769, hd⟩ : ∃ d, d + c ≤ aux_sym_4729.A 9 R ∧ ∀ P, 2 ≤ P → (C.r 3 + 1) * ((C.r 3 + 1) * P) ^ c ≤ P ^ d := by
    have := aux_le_lem_6896 1 c
    exact ⟨aux_sym_3620.E 1 c, le_trans (aux_decl_150 ((hm.mono aux_sym_9701).E 1)) (le_trans (by rw [aux_sym_4538, em, aux_eq_lem_9873, aux_eq_lem_9873, aux_eq_lem_9873]) top),
      ((aux_sym_360.const (X := c) (C.r 3 + 1)).mul (((aux_sym_360.const (C.r 3 + 1)).mul .aux_decl_6).pow c)).ex (hm.mono aux_sym_9701)⟩
  refine ⟨m, d + c, by omega, aux_sym_7769, fun y k η U N₀ P v 𝒬 aux_sym_7472 hs aux_sym_5150 hpr aux_sym_3199 hk hQ => ?_⟩
  replace hd := (hd P aux_sym_3199).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have aux_sym_5940 := hs.1
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  refine (AuxStruct21.card_of_finset_lem_3 (W := aux_sym_995 C ζ m₀ m (d + c) B η y v) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ p => C.θ 3 y c₀ ≠ 0 ∧ p.Prime ∧ ∃ O : ValuationSubring ℂ,
      O.valuation (p : ℂ) < 1 ∧ (∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun p b => ?_) fun c₀ s ⟨p, b⟩ g => ?_).mono (fun _ => id) (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨pp, O, vp, aux_sym_8494, -⟩ := hQ p b
    obtain ⟨c₀, a1, a2, a3⟩ := aux_sym_8494.2 nofun
    exact ⟨c₀, a2, pp, O, vp, a1, a3⟩
  · obtain ⟨G, pt, X, h_step_14187, aux_sym_10361, nR, q⟩ := aux_sym_10411 _ (fun o : Option _ => o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) (20 * R₁ + 20) R₁ h₁
      (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨p₀, x0, n₀, hj⟩ := aux_sym_4729.AuxNs2420.aux_lem_20585 aux_sym_7755 (aux_sym_6736.trans h_step_14187) q Function.injective_id aux_sym_7472.1 (g p b).1 fun _ => rfl
    obtain ⟨Ψ, N, e, sub, aux_sym_3759, e0, aux_sym_10678, h_step_44587, c1, hΨ, tow⟩ := mono G.n G.K G.x ((Finset.univ.image fun o => G.M * G.ξ o).erase 0) X _
      (h₁.mono h_step_14187) q.le.1 (aux_le_lem_9176 (show 20 * G.n + 20 ≤ 20 * R₁ + 20 by omega) X) G.bas.1 (Finset.card_erase_le.trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]; omega))) fun φ h => by
      obtain ⟨a, h⟩ := Finset.mem_erase.1 h
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 h
      exact ⟨a, q.int o⟩
    have l1 : aux_sym_3620.E (20 * R₁ + 20) X ≤ Y := aux_sym_7699 ▸ aux_le_lem_7464 _ aux_sym_10361
    have aux_sym_7933 := (aux_le_lem_6896 _ X).trans l1
    have aux_sym_1090 := q.le.2
    have ci := Finset.card_insert_le 0 Ψ
    have s1 : C.r 3 + m₀ + G.n + N + e + G.M + Ψ.card + 1 ≤ aux_sym_3620.E 1 Y := aux_decl_150 hY
    have s2 : 2 + (2 + (2 * C.r 3 + (C.r 3 + (2 ^ C.r 3 + (Ψ.card + 1 + G.n))))) ≤ aux_sym_3620.E 1 Y := aux_decl_150 hY
    rw [← em] at s1 s2
    obtain ⟨c', l, hcc⟩ := ring_hom_complex_ne_zero_lem_7 (m := m) loc hB hH z aux_sym_1814 G aux_sym_3759 e0 ((Finset.forall_mem_insert _ _ _).2 ⟨zero_mem _, fun ψ h => (hΨ ψ h).2.aux_decl_318⟩)
      (fun o => Finset.mem_insert.2 (or_iff_not_imp_left.2 fun a => sub (Finset.mem_erase.2
        ⟨a, Finset.mem_image_of_mem _ (Finset.mem_univ o)⟩))) x0 n₀ hj (Function.Embedding.nonempty_of_card_le (by
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset, Fintype.card_coe]
          omega)).some hm s1 (fr.mono (h_step_28950.trans h_step_51329)) aux_sym_10622 (aux_sym_4729.AuxNs2420.aux_sym_8505 aux_sym_7755.2.2.1 (by omega)) le_rfl
      ((Finset.forall_mem_insert _ _ _).2 ⟨aux_lem_19612 hm, fun ψ h => em ▸ ((hΨ ψ h).2.mono l1).aux_sym_79 hY (by rw [Fintype.card_fin]; omega)
        fun i => (q.aux_sym_5331 i).mono aux_sym_7933⟩) fun a => (tow a).imp fun t h => ⟨h.1, fun ψ u => (h.2 ψ u).mono (l1.trans h_step_51329)⟩
    rw [← aux_sym_4538] at l
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc y k η U N₀ v _ s pt aux_sym_7472 hs aux_sym_5150 hpr (aux_sym_3199.trans PP) (hk.trans PP) (g p b).1 q.ev
      (fun ψ h u => (hΨ ψ h).1 (q.aux_sym_10411 ψ (hΨ ψ h).2 u)) fun p b => (g p b).2).mono (fun _ h => h.mono aux_sym_5940 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg aux_sym_5940 P0.le]

end aux_sym_6671.H.U
