import Proofs.NumberField.NumberFieldMvpolyPoly140

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.H.U.aux_sym_3730
open Matrix Complex aux_sym_9078.aux_sym_3096 aux_sym_9078.aux_sym_6091.aux_sym_5345
open MvPolynomial (aeval)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_9078.aux_sym_6091 (AuxNs3849)
open aux_sym_2832.aux_sym_7288 (ht aux_sym_7418)
open AuxNs1671.R (aux_sym_360)
open NumberField aux_sym_6671.H.AuxNs6496 Height Module Classical
variable {D : AuxStruct54} {C : D.AuxNs171} {ζ : ℂ} {m m₀ : ℕ}

theorem of_alg_hom_complex_lem_17 {k : AuxStruct297} {x π : k} {A : ℕ} {O : ValuationSubring ℂ} (a : (O.comap (algebraMap k ℂ)).valuation π < 1)
    (b : (O.comap (algebraMap k ℂ)).valuation x ≤ (O.comap (algebraMap k ℂ)).valuation π ^ A) : aux_sym_9861 k x A O :=
  ⟨π, (comap_iff_of_ring_hom_lem_22 _ _ _).1 a, by rwa [← map_pow, comap_lem_5, map_pow, map_pow] at b⟩
def aux_sym_6486 {K : Type} {r : ℕ} (𝒯 : Finset (Finset (Fin r))) (u : Fin r → ℂ) (M : ℕ) (Ψ : Finset K) (f : K → ℂ) (a : K → ℕ) : aux_sym_360 := fun O =>
  ∃ π : ℂ, O.valuation (M : ℂ) = 1 ∧ O.valuation π < 1 ∧ (∀ c, u c ∈ O) ∧
    (∀ T ∈ 𝒯, O.valuation (∏ c ∈ T, u c) ≤ O.valuation π) ∧ ∀ ψ ∈ Ψ, O.valuation (f ψ) = O.valuation π ^ a ψ
section
variable (loc : AuxNs1671.R.AuxNs488) (wt : aux_sym_2832.aux_sym_7288.aux_sym_10314) (z : aux_sym_2361 C ζ) (G : aux_sym_1905 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (aux_sym_3759 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ aux_decl_700 G.x) (aux_sym_6682 : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ p₀))
  (E : aux_sym_6957 (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc wt z aux_sym_3759 e0 hΨ aux_sym_6682 x0 n₀ hj E
theorem aux_sym_5657 (t : Fin G.n → G.K) : ∃ c : ℕ, ∀ a, AuxNs1472 Ψ N e a t → ∀ y (k₀ k : AuxStruct297) [NumberField k₀] [NumberField k] (η : ℝ) (s : aux_sym_360)
    (pt : aux_sym_4464 G.x →+* ℂ) (g d A A' B : ℕ), y ∈ D.X → 0 ≤ η → k₀ ≤ k → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0 ∧ a ψ < A) →
    (∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k ∧ ∀ (k' : AuxStruct297) [NumberField k'], k ≤ k' → ∀ x : k', x = val pt b →
      logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1))) → finrank ℚ k * A ≤ d * finrank ℚ k₀ → 0 < A' →
    m * ((C.r 3 + 1) * (A + 1) * g) + d + (C.r 3 + 1) * A + A' + c ≤ B → (∃ O, s O) →
    (∀ p, s p → aux_sym_6486 (C.𝒯 3) (aux_sym_138 (C.θ 3) c₀ y) G.M Ψ (val pt) a p) → AuxStruct21 k₀ (aux_sym_995 C ζ m₀ m c B η k₀ y) 1 (d * (g * (η + 1)) / A' + 0) s := by
  by_cases ht : AlgebraicIndependent ℚ t
  swap
  · exact ⟨0, fun a h => absurd h.1 ht⟩
  obtain ⟨c, hL⟩ := loc D C ζ z m₀ G.n N e G.M G.K G.j Ψ t (fun o => G.M * G.ξ o) c₀ p₀ x0 aux_sym_3759 e0 G.pos n₀
    (ht.isTranscendenceBasis_of_trdeg_le_of_finite G.bas.cardinalMk_eq_trdeg.ge) fun o => ⟨aux_sym_6682 o, by rw [map_mul, map_natCast, hj]⟩
  refine ⟨c, fun a tow y k₀ k _ _ η s pt g d A A' B hy aux_sym_5940 l₀ n0 hp h0 hb hd aux_sym_2105 hc ⟨p₁, h₁⟩ hQ => ?_⟩
  rw [add_mul _ 1 A, one_mul] at hc
  choose! π h_step_51333 h_step_31248 mem aux_sym_8494 ord using hQ
  have vb : ∀ o, val pt (G.M * G.ξ o) = G.M * o.elim ζ (aux_sym_138 (C.θ 3) c₀ y) := fun o => by
    rw [aux_lem_585 pt (natCast_mem _ _) (G.aux_sym_6480 o), aux_eq_lem_4, hp]
  obtain ⟨T, hT, aux_sym_8380⟩ := (C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 y hy
  replace aux_sym_8380 : ∀ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c ≠ 0 := fun c h => div_ne_zero (Finset.prod_ne_zero_iff.1 aux_sym_8380 c h) n0
  have h_step_29186 : ∀ c ∈ T, G.M * G.ξ (some c) ∈ Ψ := fun c h => (Finset.mem_insert.1 (aux_sym_6682 _)).resolve_left fun q =>
    mul_ne_zero (Nat.cast_ne_zero.2 G.pos.ne') (aux_sym_8380 c h) ((vb (some c)).symm.trans (by rw [q, aux_sym_290]))
  obtain ⟨S, S1, ⟨ψ₁, q₁, a₁⟩, aux_sym_7370⟩ : ∃ S ≤ C.r 3 * A, (∃ ψ ∈ Ψ, a ψ ≠ 0) ∧
      ∀ p, s p → p.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) = p.valuation (π p) ^ S := by
    have k : ∀ p, s p → p.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) = p.valuation (π p) ^ ∑ c ∈ T, a (G.M * G.ξ (some c)) :=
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
  have aux_sym_3482 : ∀ p, s p → p.valuation (π p) = p.valuation w := fun p h =>
    (pow_left_inj₀ zero_le zero_le a₁).1 (by rw [← ord p h _ q₁, ← hw, map_pow])
  obtain ⟨f, hf⟩ : ∃ f : G.K → k', ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → (f b : ℂ) = val pt b :=
    ⟨fun b => if h : _ then ⟨_, le (hb b h).1⟩ else 0, fun b h => by simp only [dif_pos h]⟩
  have h_step_44968 : ∀ o, (f (G.ξ o) : ℂ) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y) := fun o => (hf _ (.inr ⟨o, rfl⟩)).trans (hp o)
  have aux_sym_3610 : ∀ T : Finset _, ((∏ c ∈ T, f (G.ξ (some c)) : k') : ℂ) = ∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c := fun T => by simp [h_step_44968]
  obtain ⟨H, aux_sym_2954⟩ : ∃ H : ℝ, H = finrank ℚ k' * (g * (η + 1)) := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [aux_sym_2954]; positivity
  have hh : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → logHeight₁ (f b) ≤ H := fun b h =>
    aux_sym_2954 ▸ (hb b h).2 k' le _ (hf b h)
  have hz : logHeight₁ w ≤ H := by
    have := hh _ (.inl (i₁ q₁))
    rw [show f ψ₁ = w ^ a ψ₁ from Subtype.ext ((hf _ (.inl (i₁ q₁))).trans hw.symm), logHeight₁_pow] at this
    exact (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero a₁))).trans this
  have h_step_2415 : ∀ {i j : ℕ}, i ≤ j → logHeight₁ (w ^ i) ≤ j * H := fun h => by
    rw [logHeight₁_pow]; exact mul_le_mul (Nat.cast_le.2 h) hz (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hP := prod_of_finset_lem_4 (fun c => hh _ (.inr ⟨some c, rfl⟩)) H0
  refine AuxStruct21.aux_lem_284 wt (aux_sym_7269 wt (l₀.trans le) rk aux_sym_2105 aux_sym_6643 (aux_sym_2954 ▸ hz)) (.aux_sym_62 wt ?_)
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
  refine ⟨auxDef_4425 E c₀ false, fun _ => y, k', ‹_›, y', l₀.trans le, rfl, hat, by rwa [yz], rk.trans (Nat.mul_le_mul_right _ (by omega)),
    aux_sym_2116 (aux_sym_3246 (logHeight₁ · ≤ (C.r 3 * A : ℕ) * H + C.r 3 * H + A * H + H) (by rw [logHeight₁_zero]; linarith)
      (by linarith) (by linarith [hh _ (.inr ⟨none, rfl⟩)]) (fun _ => (aux_sym_10094 _ _).trans (by linarith [h_step_2415 S1, hP T]))
      (fun _ c => by linarith [hh _ (.inr ⟨some c, rfl⟩)]) (fun _ => by rw [logHeight₁_zero]; linarith) (fun T => by
        split_ifs
        exacts [(aux_sym_10094 _ _).trans (by linarith [hP T]), by rw [logHeight₁_zero]; linarith]) (Sum.forall.2
      ⟨fun ψ => (hh _ (.inl ψ.2)).trans (by linarith), fun i => (aux_sym_10094 _ _).trans (by
        linarith [hh _ (.inl (i₁ (tow.2.1 i))), h_step_2415 (h0 _ (tow.2.1 i)).2.le])⟩)) ?_, fun P aux_sym_4503 => ⟨⟨⟨T, hT, S, by omega,
      nofun, fun j => ?_⟩, nofun, fun _ T h => by simp only [aux_sym_7049, yz, h_step_43982, if_pos h, mul_div_cancel₀ _ aux_sym_6643]⟩,
    hL a m _ σ (fun i => E (.inr (.inr (.inr (.inr (.inr (.inr i))))))) _ k' y' P _ tow rfl nofun hat (by omega) (by rwa [yz])
      (fun F q => (algebraMap k' ℂ).injective ?_) (fun o => Subtype.ext ?_)
      (fun i => by rw [aux_sym_7479 _ (i₁ (tow.2.1 i)), yz, h_step_11774, Sum.elim_inr, mul_div_cancel₀ _ (pow_ne_zero _ aux_sym_6643)]) fun p ⟨b, nb⟩ => ?_⟩⟩
  · have : ((m * ((C.r 3 + 1) * (A + 1) * g) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) aux_sym_295.le)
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
  have aux_sym_3055 := (aux_sym_3482 p b).ge.trans_lt (h_step_31248 p b)
  have aux_sym_4658 : ∀ ψ ∈ Ψ, p.valuation (f ψ) = p.valuation w ^ a ψ := fun ψ q => by rw [hf _ (.inl (i₁ q)), ord p b _ q, aux_sym_3482 p b]
  obtain ⟨ϖ, -, h_step_35678, aux_sym_4537, aux_sym_9748⟩ := aux_sym_4795 _ aux_sym_6643 ((comap_iff_of_ring_hom_lem_22 (algebraMap k' ℂ) p w).2 aux_sym_3055)
  obtain ⟨i, hi⟩ := aux_sym_9748 w ((p.valuation_le_one_iff _).1 aux_sym_3055.le) aux_sym_6643
  refine ⟨aux_sym_3246 (fun x => (x : ℂ) ∈ p) (zero_mem _) ((p.valuation_le_one_iff _).1 aux_sym_3055.le)
    (h_step_44968 none ▸ aux_sym_9078.aux_sym_6397.aux_lem_19358 _ z.1) (fun _ => ?_) (fun _ c => h_step_44968 (some c) ▸ mem p b c) (fun _ => zero_mem _) (fun T => ?_)
    (Sum.forall.2 ⟨fun ψ => ?_, fun i => ?_⟩), fun ψ q => ⟨by have := (h0 ψ q).2; omega, by
      rw [aux_sym_7479 _ (i₁ q), yz, ← map_pow, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, map_pow, map_pow]; exact aux_sym_4658 ψ q⟩, ϖ, i,
    Nat.pos_of_ne_zero fun q => ((comap_iff_of_ring_hom_lem_22 _ _ _).2 aux_sym_3055).ne (by rw [hi, q, pow_zero]), not_lt.1 fun q => nb (of_alg_hom_complex_lem_17 h_step_35678
      (hi.trans_le (pow_le_pow_right_of_le_one' h_step_35678.le (by omega)))), h_step_35678, aux_sym_4537, by rwa [yz]⟩ <;> rw [← ValuationSubring.valuation_le_one_iff]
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

theorem aux_sym_7970 (tow : ∀ a, ∃ t : Fin G.n → G.K, AuxNs1472 Ψ N e a t) : ∃ c : ℕ, ∀ y (k : AuxStruct297) [NumberField k] η (P : ℕ) (s : aux_sym_360) (pt : aux_sym_4464 G.x →+* ℂ),
    C.AuxStruct101 k y → 0 ≤ η → (∀ c, aux_sym_5258 η (aux_sym_138 (C.θ 3) c₀ y c)) → 2 ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ O, s O → (∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) < 1) →
    AuxStruct21 k (aux_sym_995 C ζ m₀ m c (P ^ c) η k y) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl aux_sym_446 using aux_sym_5657 (m₀ := m₀) loc wt z G aux_sym_3759 e0 hΨ aux_sym_6682 x0 n₀ hj E
  obtain ⟨a, a0, ho, -, aux_sym_4696⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have aux_sym_10624 : ∀ i, G.x i ∈ aux_sym_4464 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.aux_sym_5331 i
    have := mul_mem (aux_mem_lem_207 G.ξ (G.M : ℚ)⁻¹) (h ▸ aux_sym_8037 (aux_sym_4464 G.ξ) (aux_sym_1568 _) f : (G.M : G.K) * G.x i ∈ aux_sym_4464 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have aux_sym_3981 : ∀ b : F, b.1 ∈ aux_sym_4464 G.x ∧ b.1 ∈ aux_sym_4464 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨aux_mem_lem_2043 (hΨ _ h), aux_le_lem_10005 aux_sym_10624 (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.aux_sym_6480 o, aux_sym_1568 _ o⟩
  obtain ⟨M, M0, hM⟩ := lt_of_subring_finset_lem (ι := F) Finset.univ (aux_decl_700 G.ξ) fun b => aux_lt_lem_1052 (aux_sym_3981 b).2
  obtain ⟨q, Y, hq, aux_sym_638⟩ := aux_lem_12302 fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g₁, hg₁⟩ := aux_sym_1417 hq.1
  obtain ⟨g, hg⟩ : ∃ g, g = g₁ * (a + 1) + M := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a * Y ^ Fintype.card F := ⟨_, rfl⟩
  have pd := aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const d
  have aux_sym_6909 : ∀ {n d}, aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800 n → aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800 d → aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800 fun P => aux_sym_1756 (n P) (d P) P := fun n d =>
    (((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const 2).mul .aux_decl_6).mul (n.mul d)).add (.const 1)
  have aux_sym_2443 := aux_sym_6909 (.const Ψ.card) (pd.mul (.const g))
  have pr := aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const m).mul ((pr.mul (aux_sym_2443.add (.const 1))).mul (.const g))).add (pd.mul aux_sym_2443)).add
    (pr.mul aux_sym_2443)).add (aux_sym_6909 (aux_sym_2443.pow Ψ.card) ((pd.mul aux_sym_2443).mul (.const g)))).add ((aux_sym_2443.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k _ η P s pt aux_sym_7472 aux_sym_5940 hs aux_sym_3199 n0 hp h0 hQ => ?_⟩
  replace hc := (hc P aux_sym_3199).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have aux_sym_2850 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace aux_sym_638 : ∀ b : F, q.eval₂ (aux_sym_1037 fun o : Option _ => o.elim ζ (aux_sym_138 (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := AuxNs991.aux_lem_18375 pt G.aux_sym_6480 (mul_mem (natCast_mem _ M) (aux_sym_3981 b).1) (aux_sym_638 b)
    rwa [funext hp, aux_lem_585 pt (natCast_mem _ M) (aux_sym_3981 b).1, aux_eq_lem_4] at this
  obtain ⟨k₀, _, l₀, aux_sym_10749, r₀⟩ := aux_sym_4696 k
  have h_step_15322 : ∀ o : Option _, o.elim ζ (aux_sym_138 (C.θ 3) c₀ y) ∈ k₀ := Option.forall.2 ⟨aux_sym_10749, fun c => l₀ (aux_sym_7472.2.2.2 c c₀)⟩
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := number_field_poly_le_of_mvpoly_lem k₀ hq.1 h_step_15322 aux_sym_638
  replace r₁ : finrank ℚ k₁ ≤ d * finrank ℚ k :=
    (r₁.trans (Nat.mul_le_mul r₀ (Nat.pow_le_pow_left hq.2.1 _))).trans_eq (by rw [hd]; ring)
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : AuxStruct297) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → logHeight₁ x ≤ finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ aux_sym_2850] at i
    have aux_sym_10939 : AuxNs677 M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    refine ⟨i, fun k' _ le x e => ?_⟩
    have d0 := (aux_sym_295 (k := k')).le
    have d1 := mul_nonneg d0 aux_sym_5940
    have d2 := mul_nonneg d0 a.cast_nonneg
    have d3 := mul_nonneg d2 aux_sym_5940
    have u1 := hg₁ k' (fun o => ⟨_, le (l₁ (h_step_15322 o))⟩) (M * x) (finrank ℚ k' * ((a + 1) * (η + 1))) (by linarith) (Option.forall.2
      ⟨(aux_lem_17594 _ (one_mem _) one_ne_zero (aux_lem_2732.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith),
        fun c => (hs c k' _ rfl).trans (by linarith)⟩) ((map_eq_zero _).1 ((eval_eq_of_mvpoly_poly_lem (algebraMap k' ℂ)).symm.trans (by
          rw [map_mul, map_natCast, show algebraMap k' ℂ x = val pt b from e]; exact aux_sym_638 ⟨b, (hF b).2 h⟩)))
    have aux_sym_8753 := aux_lem_17594 (M : k') (one_mem _) one_ne_zero (aux_lem_2732.mono M.cast_nonneg) (by simpa using aux_sym_10939)
    have u4 := aux_sym_10094 (M * x) M
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')] at u4
    rw [hg]; push_cast
    linarith [mul_nonneg d1 M.cast_nonneg]
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have aux_sym_1305 : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have aux_sym_8407 := aux_sym_8482 (n := Ψ.card) (d := d * g) aux_sym_5940 aux_sym_3199 (A := aux_sym_1756 _ _ P) rfl
  have aux_sym_2105 : 0 < aux_sym_1756 Ψ.card (d * g) P := Nat.succ_pos _
  generalize aux_sym_1756 Ψ.card (d * g) P = A at hc aux_sym_8407 aux_sym_2105
  have aux_sym_6691 := aux_sym_8482 (n := A ^ Ψ.card) (d := d * A * g) aux_sym_5940 aux_sym_3199 (A := aux_sym_1756 _ _ P) rfl
  have A1 : 0 < aux_sym_1756 (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize aux_sym_1756 (A ^ Ψ.card) (d * A * g) P = A' at hc aux_sym_6691 A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (AuxStruct21.aux_lem_284 wt (complex_lt_lem_16 wt (Nat.mul_pos M0 G.pos)) (AuxStruct21.aux_lem_284 wt (R := fun O => ∃ ψ, aux_sym_9861 k₁ (f ψ) A O) (b := (η / P + 1) / 2)
    (b' := (η / P + 1) / 2) (n := B) (aux_lem_11278 ((wt k).1 Ψ Finset.univ (fun ψ => aux_sym_9861 k₁ (f ψ) A) (fun _ => d * (g * (η + 1)) / A) _
      (fun ψ _ => aux_sym_7269 wt (l₀.trans l₁) r₁ aux_sym_2105 (aux_sym_1305 ψ) ((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)))
      fun O _ h => h.imp fun ψ b => ⟨Finset.mem_univ ψ, b⟩) (fun _ => id) (by simpa [mul_assoc] using aux_sym_8407))
    ((AuxStruct21.aux_lem_9 wt (ι := Ψ → Fin A) (n := 1) (b := (d * A : ℕ) * (g * (η + 1)) / A' + 0)
      (fun a => aux_sym_6486 (C.𝒯 3) (aux_sym_138 (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun O ⟨p, pp, vp⟩ ⟨⟨b, nd⟩, nb⟩ => ?_)
      fun a ne => ?_).mono (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa [mul_assoc] using aux_sym_6691)))).mono
    (fun _ => id) le_rfl ?_
  rotate_right
  · obtain ⟨mem, aux_sym_8494⟩ := hQ O b
    have wp := (comap_iff_of_ring_hom_lem_22 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, h_step_31248, aux_sym_4537, aux_sym_9748⟩ := aux_sym_4795 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => aux_sym_9748 (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (aux_iff_lem_131.1 (aux_iff_lem_1957.2 ⟨q, hq.1, aux_sym_638 ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨aux_sym_9078.aux_sym_6397.aux_lem_19358 O z.1, mem⟩))
      rwa [map_mul, AuxNs991.aux_lem_24080 (dvd_mul_right _ _) (aux_sym_303 nd), one_mul, O.valuation_le_one_iff, ← hf] at this) (aux_sym_1305 ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, of_alg_hom_complex_lem_17 h_step_31248 ((hj ψ).trans_le (pow_le_pow_right_of_le_one' h_step_31248.le c))⟩⟩,
      π, AuxNs991.aux_lem_24080 (dvd_mul_left _ _) (aux_sym_303 nd), (comap_iff_of_ring_hom_lem_22 _ O π).1 h_step_31248, mem, fun T h => (comap_lem_5 _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (aux_sym_7472.2.2.2 c c₀))⟩ π).1 (aux_sym_4537 _ ((comap_iff_of_ring_hom_lem_22 _ O _).2 (aux_sym_8494 T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, aux_sym_9078.aux_sym_6397.comap_iff_of_ring_hom_lem, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, aux_sym_8248⟩ := tow (ex a)
    have := hc₁ t aux_sym_8248.2.1
    exact (aux_sym_446 t _ aux_sym_8248 y k k₁ η _ pt g _ A A' B aux_sym_7472.1 aux_sym_5940 (l₀.trans l₁) n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb ((Nat.mul_le_mul_right A r₁).trans_eq (mul_right_comm _ _ _)) A1 (by omega) ne fun _ => id).mono (fun _ h => h.mono aux_sym_5940 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

theorem _root_.AuxNs1671.R.aux_sym_8575 (aux_sym_9531 : auxDef_4192) (eqn : mvpolyFinsetOptionDef_7) (mono : finsetDef_258) : AuxNs1671.R.auxDef_12165 := by
  intro wt hh loc D C ζ z m₀
  choose Ψ N e h aux_sym_3759 e0 hΨ aux_sym_6682 tow h0 nz using aux_sym_10990 mono (κ := Option (Fin (C.r 3)))
  choose ℒ fin gen aux_sym_5928 using fun c₀ => aux_sym_6499 aux_sym_9531 z.1 none
    {s | ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ s = fun o : Option _ => o.elim ζ (aux_sym_138 (C.θ 3) c₀ x)} (by rintro _ ⟨_, _, _, rfl⟩; rfl) h h0
  have off : ∀ c₀, ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → aux_sym_10349 C (aux_sym_138 (C.θ 3) c₀ x) := fun c₀ x a b =>
    ((C.base 3 three_pos dvd_rfl).1.model.aux_sym_4076 x a).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      div_ne_zero (Finset.prod_ne_zero_iff.1 t.2 c d) b⟩
  let ι := {i : Fin (C.r 3) × aux_sym_1905 (Option (Fin (C.r 3))) | i.2 ∈ ℒ i.1 ∧ aux_sym_10349 C fun c => i.2.j (i.2.ξ (some c))}
  have : Finite ι := ((Set.finite_univ.prod (Set.finite_iUnion fin)).subset fun i a => ⟨trivial, Set.mem_iUnion.2 ⟨_, a.1⟩⟩).to_subtype
  choose p₀ x0 n₀ hj using fun i : ι => show ∃ p ∈ D.X, C.θ 3 p i.1.1 ≠ 0 ∧ ∀ o, i.1.2.j (i.1.2.ξ o) = o.elim ζ (aux_sym_138 (C.θ 3) i.1.1 p) by
    obtain ⟨⟨c₀, G⟩, a, b⟩ := i
    obtain ⟨𝓔, q⟩ := eqn D C ζ z c₀
    obtain ⟨g1, g2⟩ := gen c₀ G a
    obtain ⟨p, p1, p2, aux_sym_838⟩ := (q _ b).1 fun f c => by
      have := congrArg G.j.toIntAlgHom (g2 f (by rintro _ ⟨x, d, d', rfl⟩; exact (q _ (off _ x d d')).2 ⟨x, d, d', rfl⟩ f c))
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      rw [← this]
      exact congrArg (aeval · f) (funext fun o => by cases o; exacts [g1.symm, rfl])
    exact ⟨p, p1, p2, Option.forall.2 ⟨g1, fun c => (congrFun aux_sym_838 c).symm⟩⟩
  obtain ⟨m, hm⟩ := Finite.bddAbove_range fun i : ι => Fintype.card (aux_sym_6957 (C.r 3) (↥(insert 0 (Ψ i.1.2)) ⊕ Fin i.1.2.n))
  choose cc hcc using fun i : ι => aux_sym_7970 (m := m) (m₀ := m₀) loc wt z i.1.2 (aux_sym_3759 _) (e0 _) (hΨ _) (aux_sym_6682 _) (x0 i) (n₀ i) (hj i)
    (Function.Embedding.nonempty_of_card_le ((hm ⟨i, rfl⟩).trans_eq (Fintype.card_fin m).symm)).some (tow _)
  obtain ⟨c, hc⟩ := Finite.bddAbove_range cc
  obtain ⟨d, hd⟩ := (aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const (C.r 3 + 1)).mul (((aux_sym_9078.aux_sym_6091.aux_sym_5345.aux_sym_5800.const (C.r 3 + 1)).mul .aux_decl_6).pow c)
  refine ⟨m, d + c, fun y y' k _ ξ P aux_sym_3843 _ aux_sym_3199 => ?_⟩
  have aux_sym_7472 := aux_sym_3843.1
  have hs := fun c₀ c => of_number_field_ring_hom_lem_13 hh aux_sym_3843 c₀ c (.refl ℂ)
  replace hd := (hd P aux_sym_3199).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have aux_sym_5940 := aux_le_lem_5075 ξ
  generalize ht ξ = η at hs aux_sym_5940 ⊢
  have PP : P ≤ (C.r 3 + 1) * P := Nat.le_mul_of_pos_left P (Nat.succ_pos _)
  rw [add_mul _ 1 (_ ^ c), one_mul] at hd
  suffices key : AuxStruct21 k (aux_sym_995 C ζ m₀ m (d + c) B η k y) B (η / P + B) (aux_sym_9380 C y) from
    let ⟨F, f1, f2, aux_sym_2616⟩ := key; ⟨F, f1, aux_lem_11278 f2 (fun O b => ⟨b.1.2 nofun, b.2.2⟩) le_rfl, aux_sym_2616⟩
  refine (AuxStruct21.aux_lem_9 wt (W := aux_sym_995 C ζ m₀ m (d + c) B η k y) (n := ((C.r 3 + 1) * P) ^ c)
    (b := η / ((C.r 3 + 1) * P : ℕ) + (((C.r 3 + 1) * P) ^ c : ℕ)) (fun c₀ O => C.θ 3 y c₀ ≠ 0 ∧
      (∀ c, aux_sym_138 (C.θ 3) c₀ y c ∈ O) ∧ ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, aux_sym_138 (C.θ 3) c₀ y c) < 1)
    (by positivity) (fun O _ ⟨c₀, a1, a2, a3⟩ => ⟨c₀, a2, a1, a3⟩) fun c₀ ⟨_, n0, _⟩ => ?_).mono (fun _ => id)
    (by rw [Fintype.card_fin]; omega) ?_
  · obtain ⟨G, a1, a2, pt, a3⟩ := aux_sym_5928 c₀ _ ⟨y, aux_sym_7472.1, n0, rfl⟩
    have o : aux_sym_10349 C fun c => G.j (G.ξ (some c)) := (off c₀ y aux_sym_7472.1 n0).imp fun T t => ⟨t.1, Finset.prod_ne_zero_iff.2 fun c d =>
      (map_ne_zero G.j).2 fun q => Finset.prod_ne_zero_iff.1 t.2 c d ((a3 (some c)).symm.trans (by rw [q, aux_sym_290]))⟩
    have l := hc ⟨⟨(c₀, G), a1, o⟩, rfl⟩
    have l' := Nat.pow_le_pow_right (show 0 < (C.r 3 + 1) * P by omega) l
    exact (hcc ⟨(c₀, G), a1, o⟩ y k η _ _ pt aux_sym_7472 aux_sym_5940 (hs c₀) (aux_sym_3199.trans PP) n0 a3
      (nz G pt (by rwa [funext a3])) fun p b => b.2).mono (fun _ h => h.mono aux_sym_5940 (by omega) (by omega)) l'
      (add_le_add le_rfl (Nat.cast_le.2 l'))
  · have a : ((C.r 3 * ((C.r 3 + 1) * P) ^ c : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
    rw [Fintype.card_fin, mul_add, ← Nat.cast_mul]
    refine add_le_add ?_ a
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) P0]
    push_cast
    nlinarith [mul_nonneg aux_sym_5940 P0.le]

end aux_sym_6671.H.U.aux_sym_3730
