import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval eval monomial)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (auxDef_9977 AuxNs3849 aux_sym_68)
open scoped IntermediateField
open NumberField aux_sym_6671.H.AuxNs6496 Classical
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m₀ : ℕ}

theorem aux_lem_12693 (hB : aux_sym_9078.aux_sym_6091.auxDef_10264) {k : AuxStruct297} [NumberField k] {x : k} {A : ℕ} {H : ℝ} (aux_sym_2105 : 0 < A) (h : Height.logHeight₁ x ≤ H)
    (x0 : x ≠ 0) (s : Finset ℕ) (hs : ∀ p ∈ s, aux_sym_4211 k x A p) : ∑ p ∈ s, Real.log p ≤ H / A :=
  (le_div_iff₀' (Nat.cast_pos.2 aux_sym_2105)).2 ((hB k x A s x0 fun p b => (hs p b).2).trans h)
def aux_sym_6486 {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), O.valuation (p : ℂ) < 1 ∧ O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
variable (loc : AuxNs488) (hB : aux_sym_9078.aux_sym_6091.auxDef_10264) (hH : aux_sym_9078.aux_sym_6091.finrankDef_7) (z : aux_sym_2361 C ζ) (aux_sym_1814 : auxDef_2716 C) (G : aux_sym_1905 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (aux_sym_3759 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ aux_decl_700 G.x) (aux_sym_6682 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ p₀))
  (E : aux_sym_6957 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z aux_sym_1814 aux_sym_3759 e0 hΨ aux_sym_6682 x0 n₀ hj E
theorem aux_sym_5657 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, AuxNs1472 Ψ N e a t → ∀ y (k : AuxStruct297) [NumberField k] (η : ℝ) U N₀ v (s : Finset ℕ)
    (pt : aux_sym_4464 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → auxDef_4041 D U y → D.AuxNs244 U N₀ v → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : AuxStruct297) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1))) → Module.finrank ℚ k * A ≤ d → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * (d * g)) + d + (C.r 3 + 1) * A + A' + c ≤ B → s.Nonempty →
    (∀ p ∈ s, aux_sym_6486 (C.𝒯 3) (aux_sym_138 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → AuxStruct21 (aux_sym_995 C ζ m₀ m c B η y v) 1 ((d * g : ℕ) * (η + 1) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 aux_sym_1814 aux_sym_3759 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨aux_sym_6682 o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k _ η U N₀ v s pt g d A A' B hy aux_sym_5940 aux_sym_5150 hpr n0 hp h0 hb hd aux_sym_2105 hc ⟨p₁, h₁⟩ hQ => ?_⟩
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

end aux_sym_6671.H.U
