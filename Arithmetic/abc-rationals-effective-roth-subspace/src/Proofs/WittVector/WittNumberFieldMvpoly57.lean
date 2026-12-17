import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.WittVector.WittNumberFieldPlaceLe2
import Proofs.NumberField.NumberFieldPlaceMvpolyLt5

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 aux_sym_5167.V aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_5167.V.aux_sym_309 aux_sym_5167.V.aux_sym_309.AuxNs5257 aux_sym_5167.V.aux_sym_309.WittNumberFieldNs3
open aux_sym_5167.V.aux_sym_7037
open Fintype (card)

private theorem of_number_field_lem_45 {σ F : Type} [Field F] [NumberField F] {κ : ℕ} {R R' : ℝ}
    {y : σ → 𝓞 F} (h : aux_sym_5681.aux_sym_309.numberFieldMvpolyCoeffDef_4 κ R y) (hR : R ≤ R') :
        aux_sym_5681.aux_sym_309.numberFieldMvpolyCoeffDef_4 κ R' y := by
  obtain ⟨H, h0, hh, hc, he⟩ := h
  exact ⟨H, h0, hh, fun a => (hc a).trans hR, he⟩

set_option maxHeartbeats 700000 in
theorem witt_number_field_ne_zero_of_mvpoly_lem_2 (aux_sym_4647 : aux_sym_5681.aux_sym_309.numberFieldPlaceFinrankDef_87) {G : ℕ → ℕ}
    (hG : ∀ b, b < G b) (wide : numberFieldMvpolyRingHomDef_5 G) (algebra : AuxNs508.mvpolyMatrixDetDef_20 G)
    (short : AuxNs508.numberFieldMatrixDetDef_23 G)
    (bound : AuxNs508.numberFieldMvpolyCoeffDef_5 G) {γ α β σ : Type} [Fintype α] [Fintype β]
    [Finite σ] [DecidableEq σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {n k d a a' κ E g aux_sym_10149 W₀ aux_sym_4373 T A K₁ k' : ℕ} {Γ : ℕ → ℕ} {r r₁ ρ : ℝ}
    [Fintype (AuxNs508.AuxNs986.auxDef_3300 σ κ)] (hn : 0 < n) (hg1 : 1 ≤ g)
    (h_step_52434 : a + E ≤ g) (hκ : κ ≤ g)
    (hden : aux_sym_388 g den) (hnum : ∀ l, aux_sym_388 g (num l)) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (h_step_12771 : r ≤ r₁) (h_step_9951 : (short d (AuxNs508.AuxNs986.auxDef_3300 σ κ)).choose ≤ aux_sym_10149)
    (h_step_44149 : W₀ = κ * k + aux_sym_10149 + 2)
    (h_step_43576 : aux_sym_4373 = G g * (k + 1) + 2 * d) (hT : T = k + a * k + (d + 1 + E) * aux_sym_4373 + 2 * W₀)
    (hA : A = (algebra d g n k a a' κ E hn).choose * T + 1 + a' * W₀ + d * a' * W₀)
    (hΓ : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j)
    (hK₁ : K₁ = k + d * (2 * aux_sym_4373 + W₀ +
      Fintype.card (AuxNs508.AuxNs986.auxDef_3300 σ κ) * W₀ +
      (Fintype.card (AuxNs508.AuxNs986.auxDef_3300 σ κ)).factorial))
    (hk' : G (d + g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) + k + 2 + T +
      ∑ j ∈ Finset.range d, Γ j + G (g + 1) + K₁ ≤ k') (h_step_37228 : 0 < k')
    (h_step_22640 : 0 < ρ) (h_step_36804 : ρ ≤ 1) (h_step_42259 : ρ ≤ r / (4 * (aux_sym_10149 + 1)))
    (h_step_28124 : ρ ≤ 1 / (8 * E * d ^ 2 + 1))
    (h_step_46271 : ρ ≤ (wide d
      (aux_sym_5681.aux_sym_309.auxDef_3118 α β (AuxNs508.AuxNs986.auxDef_3300 σ κ))
      (β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
          (AuxNs508.AuxNs986.auxDef_3300 σ κ)) n (d + 1) k' hn h_step_37228).choose /
      (G (g + 1) + 1)) :
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
      aux_sym_5681.aux_sym_309.AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' →
      (d * γ' + 1) * J ≤ a * aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
        aux_sym_8528.coeffDef_10 p _ n (β := β) (aux_sym_5681.aux_sym_309.specialize (s ∘ c) den) ≠ 0 →
        aux_sym_5681.aux_sym_309.AuxNs2862 p _ n (aux_sym_5681.aux_sym_309.specialize (s ∘ c) den)
            (fun l => aux_sym_5681.aux_sym_309.specialize (s ∘ c) (num l)) e u τ γ' a
          a' κ E k) →
      aux_sym_5681.aux_sym_309.numberFieldMvpolyCoeffDef_4 κ (r₁ * J) fun i => z (.inl (e i)) := by
  intro F _ _ hd J γ' c z τ M aux_sym_2202 hγ' hu hK
  have := Fintype.ofFinite σ
  have aux_sym_8186 := aux_sym_5681.aux_sym_309.aux_lem_23513
  obtain ⟨h_step_53939, hN₀⟩ := bound γ α den g hden
  have hbq :=
      fun q => bound γ (aux_sym_5681.aux_sym_309.auxDef_3118 α β
          (AuxNs508.AuxNs986.auxDef_3300 σ κ))
    (mvpolyDef_288 den num e u a E Subtype.val q) (g + 1)
    (AuxNs508.AuxNs986.of_mvpoly_lem_261 den num e u Subtype.val hg1 h_step_52434 hκ
        (fun b => b.2) hden hnum q)
  obtain ⟨-, hc₀⟩ := (algebra d g n k a a' κ E hn).choose_spec
  generalize (algebra d g n k a a' κ E hn).choose = c₀ at hA hc₀
  obtain ⟨-, hC⟩ := (short d (AuxNs508.AuxNs986.auxDef_3300 σ κ)).choose_spec
  generalize (short d (AuxNs508.AuxNs986.auxDef_3300 σ κ)).choose = aux_sym_8737 at h_step_9951 hC
  obtain ⟨h_step_47755, h_step_10817⟩ :=
    (wide d (aux_sym_5681.aux_sym_309.auxDef_3118 α β (AuxNs508.AuxNs986.auxDef_3300 σ κ))
      (β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
          (AuxNs508.AuxNs986.auxDef_3300 σ κ)) n (d + 1) k' hn h_step_37228).choose_spec
  generalize (wide d (aux_sym_5681.aux_sym_309.auxDef_3118 α β (AuxNs508.AuxNs986.auxDef_3300 σ κ))
    (β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
        (AuxNs508.AuxNs986.auxDef_3300 σ κ)) n (d + 1) k' hn h_step_37228).choose = ρ'
    at h_step_46271 h_step_47755 h_step_10817
  classical
  have h_step_53667 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_step_47755) (by positivity)
  generalize hN₂ : G (g + 1) = N₂ at hbq hk' h_step_46271
  have hgk : g + 1 ≤ k' := by have := hG (g + 1); omega
  set m := Fintype.card (AuxNs508.AuxNs986.auxDef_3300 σ κ) with hm
  by_contra h_step_48759
  have h_step_54600 : 1 ≤ aux_sym_7133 F := (aux_sym_8186 F).1
  have h_step_16697 : 1 ≤ ρ * J := h_step_54600.trans aux_sym_2202.discr
  have h_step_35628 : 0 < J := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h h_step_22640.le
    linarith
  have h_step_12562 : ρ * J ≤ J := mul_le_of_le_one_left h_step_35628.le h_step_36804
  have hJ1 : 1 ≤ J := h_step_16697.trans h_step_12562
  have h_step_2009 : aux_sym_7133 F ≤ J := aux_sym_2202.discr.trans h_step_12562
  have aux_sym_4336 : ¬ aux_sym_5681.aux_sym_309.numberFieldMvpolyCoeffDef_4 κ (r * J) fun i => z (.inl (e i)) := fun h =>
    h_step_48759 (of_number_field_lem_45 h (mul_le_mul_of_nonneg_right h_step_12771 h_step_35628.le))
  have aux_sym_1538 : 1 ≤ d := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_9388 : k ≤ k' := by omega
  have h_step_39287 : (2 : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 ≤ k')
  have aux_sym_6646 : ∀ l, aux_sym_2211 (z l) ≤ k * J := fun l =>
    (aux_sym_2202.size l).1.trans (mul_le_mul_of_nonneg_right (aux_sym_2202.size l).2 h_step_35628.le)
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (aux_le_lem_8466 aux_sym_8186 (z l)).trans (aux_sym_2202.size l).1) h_step_35628
  set D : 𝓞 F := aux_sym_416 c (z ∘ Sum.inl) den with hD
  have h_step_17519 : eval (z ∘ Sum.inl) (aux_sym_5681.aux_sym_309.specialize c den) = D := eval_eq_of_mvpoly_lem_10 c _ den
  have hD0 : D ≠ 0 := aux_sym_2202.aux_sym_3930
  have h_step_24118 : aux_sym_2211 D ≤ G g * ((k + 1) * J) :=
    have h_step_27728 : (0 : ℝ) ≤ k * J := by positivity
    (hN₀ F c ((k + 1) * J) (by linarith) (fun j => by have := aux_sym_2202.small j; linarith)).2
      (z ∘ Sum.inl) (fun l => by have := aux_sym_6646 (.inl l); simp only [Function.comp]; linarith)
  obtain ⟨ζ, aux_sym_4691, h_step_48533, h_step_19405⟩ := AuxNs508.AuxNs986.aux_lem_28653 aux_sym_4647 D hD0
  rw [hd] at h_step_48533 h_step_19405
  set aux_sym_1699 : 𝓞 F := ζ * D with h_step_22868
  have h_step_4475 : aux_sym_1699 ≠ 0 := mul_ne_zero aux_sym_4691 hD0
  set U : 𝓞 F := z (.inl u) ^ a * aux_sym_1699 ^ E with hU
  set y : (AuxNs508.AuxNs986.auxDef_3300 σ κ) → 𝓞 F :=
    fun b => eval (fun s => z (.inl (e s))) (monomial b.1 1) with hy
  have h_step_14583 : ∀ b, aux_sym_2211 (y b) ≤ κ * k * J := fun b => by
    have := aux_le_lem_2639 aux_sym_8186 b.1 (fun s => z (.inl (e s))) (k * J) (fun s => aux_sym_6646 _)
    rw [b.2] at this
    linarith
  obtain ⟨w, hw1, h_step_36176, h_step_37992⟩ := AuxNs508.AuxNs986.log_le_lem_453
      (r * J + κ * k * J + aux_sym_10149 * aux_sym_7133 F) (by positivity)
  have h_step_8071 : (aux_sym_10149 : ℝ) * aux_sym_7133 F ≤ r * J / 4 := by
    have h1 : (aux_sym_10149 : ℝ) * aux_sym_7133 F ≤ aux_sym_10149 * (ρ * J) :=
      mul_le_mul_of_nonneg_left aux_sym_2202.discr (Nat.cast_nonneg _)
    have h2 : ρ * (4 * (aux_sym_10149 + 1)) ≤ r := (le_div_iff₀ (by positivity)).mp h_step_42259
    have h3 := mul_le_mul_of_nonneg_right h2 h_step_35628.le
    have h4 : 0 ≤ ρ * J := by positivity
    linarith
  have hind : ∀ cc : (AuxNs508.AuxNs986.auxDef_3300 σ κ) → 𝓞 F, (∀ i, aux_sym_2211 (cc i) ≤ r * J)
      →
      ∑ i, cc i * y i = 0 → cc = 0 :=
    fun cc hc hs => eq_zero_of_eval_sum_lem aux_sym_8186 κ (r * J) (by positivity) _ aux_sym_4336 cc hc hs
  obtain ⟨t, v, aux_sym_6395, aux_sym_2965⟩ := hC F hd y w (r * J) (κ * k * J) (by positivity) h_step_14583
    (by linarith [mul_le_mul_of_nonneg_right h_step_9951 (by linarith : (0 : ℝ) ≤ aux_sym_7133 F)]) hind
  set mm : (AuxNs508.AuxNs986.auxDef_3300 σ κ) →
      (AuxNs508.AuxNs986.auxDef_3300 σ κ) → 𝓞 F :=
    fun b i => t b * y i + (w : 𝓞 F) * v b i with h_step_51887
  have h_step_30436 : aux_sym_2211 (w : 𝓞 F) = Real.log w := by
    have := aux_sym_3995 aux_sym_8186 (F := F) (w : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, aux_sym_5167.aux_sym_17]
    push_cast
    rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
  have hmm : ∀ b i, aux_sym_2211 (mm b i) ≤ Real.log w - r * J / 4 := fun b i => by
    have h1 := (aux_sym_2965 b i).1
    have h2 : aux_sym_8737 * aux_sym_7133 F ≤ aux_sym_10149 * aux_sym_7133 F := mul_le_mul_of_nonneg_right h_step_9951 (by linarith)
    change aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ _
    linarith
  have h_step_33413 : (W₀ : ℝ) = κ * k + aux_sym_10149 + 2 := by rw [h_step_44149]; push_cast; ring
  have h_step_23138 : r * J + κ * k * J + aux_sym_10149 * J + J ≤ W₀ * J := by
    rw [h_step_33413]
    have := mul_le_of_le_one_left h_step_35628.le hr1
    linarith
  have h_step_23322 : (aux_sym_10149 : ℝ) * aux_sym_7133 F ≤ aux_sym_10149 * J := mul_le_mul_of_nonneg_left h_step_2009 (Nat.cast_nonneg _)
  have h_step_33534 : Real.log w ≤ W₀ * J := by linarith
  have h_step_50084 : r * J ≤ Real.log w := by
    have : 0 ≤ κ * k * J + aux_sym_10149 * aux_sym_7133 F := by positivity
    linarith
  have h_step_53610 : (aux_sym_4373 : ℝ) = G g * (k + 1) + 2 * d := by rw [h_step_43576]; push_cast; ring
  have h_step_42762 : aux_sym_2211 D ≤ aux_sym_4373 * J := by
    have : (0 : ℝ) ≤ 2 * d * J := by positivity
    rw [h_step_53610]
    linarith
  have h_step_15083 : aux_sym_2211 aux_sym_1699 ≤ aux_sym_4373 * J := by
    have : aux_sym_2211 D + 2 * d * aux_sym_7133 F ≤ aux_sym_4373 * J := by
      rw [h_step_53610]
      linarith [mul_le_mul_of_nonneg_left h_step_2009 (by positivity : (0 : ℝ) ≤ 2 * d)]
    linarith
  have h_step_20015 : aux_sym_2211 ζ ≤ d * aux_sym_4373 * J := by
    have h1 := aux_le_lem_9845 aux_sym_8186 ζ D hD0
    rw [hd] at h1
    have h2 : ((d : ℝ) - 1) * aux_sym_2211 D ≤ ((d : ℝ) - 1) * (aux_sym_4373 * J) :=
      mul_le_mul_of_nonneg_left h_step_42762 (by linarith)
    linarith
  have h_step_33826 : aux_sym_2211 U ≤ a * k * J + E * aux_sym_4373 * J := by
    have h1 := aux_le_lem_1580 aux_sym_8186 (z (.inl u) ^ a) (aux_sym_1699 ^ E)
    have h2 := aux_le_lem_2234 aux_sym_8186 (z (.inl u)) a
    have h3 := aux_le_lem_2234 aux_sym_8186 aux_sym_1699 E
    have h4 : (a : ℝ) * aux_sym_2211 (z (.inl u)) ≤ a * (k * J) :=
      mul_le_mul_of_nonneg_left (aux_sym_6646 _) (by positivity)
    have h5 : (E : ℝ) * aux_sym_2211 aux_sym_1699 ≤ E * (aux_sym_4373 * J) := mul_le_mul_of_nonneg_left h_step_15083 (by positivity)
    linarith
  have h_step_45369 : ∀ b i, aux_sym_2211 (mm b i) ≤ W₀ * J := fun b i => by
    have := hmm b i
    linarith [mul_nonneg hr0.le h_step_35628.le]
  have hTR : (T : ℝ) = k + a * k + (d + 1 + E) * aux_sym_4373 + 2 * W₀ := by rw [hT]; push_cast; ring
  have h_step_39332 : (T : ℝ) * J = k * J + a * k * J + (d + 1 + E) * aux_sym_4373 * J + 2 * W₀ * J := by
    rw [hTR]; ring
  have hnn : 0 ≤ k * J ∧ 0 ≤ a * k * J ∧ 0 ≤ aux_sym_4373 * J ∧ 0 ≤ d * aux_sym_4373 * J ∧ 0 ≤ E * aux_sym_4373 * J ∧
      0 ≤ W₀ * J :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  set aux_sym_6799 := auxDef_8385 z ζ aux_sym_1699 U (w : 𝓞 F) t v y with hzx
  have h_step_937 : ∀ x, aux_sym_2211 (aux_sym_6799 (.inr x)) ≤ T * J := by
    rintro (j | b | ⟨b, i, _ | _⟩)
    · fin_cases j
      · change aux_sym_2211 ζ ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change aux_sym_2211 aux_sym_1699 ≤ T * J
        linarith [hnn.1, hnn.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
      · change aux_sym_2211 U ≤ T * J
        linarith [hnn.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.2]
      · change aux_sym_2211 (w : 𝓞 F) ≤ T * J
        rw [h_step_30436]
        linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
    · change aux_sym_2211 (t b) ≤ T * J
      have := (aux_sym_2965 b b).2.1
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change aux_sym_2211 (v b i) ≤ T * J
      have := (aux_sym_2965 b i).2.2
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1]
    · change aux_sym_2211 (mm b i) ≤ T * J
      have := h_step_45369 b i
      linarith [hnn.1, hnn.2.1, hnn.2.2.1, hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2]
  set h_step_44867 : aux_sym_5681.aux_sym_309.auxDef_3118 α β (AuxNs508.AuxNs986.auxDef_3300 σ κ) → ℝ :=
    Sum.elim τ (fun x => aux_sym_2211 (aux_sym_6799 (.inr x)) / J) with h_step_2274
  have h_step_19812 : h_step_44867 (.inr (.inl 3)) = Real.log w / J := by
    change aux_sym_2211 (w : 𝓞 F) / J = _
    rw [h_step_30436]
  have h_step_34544 : h_step_44867 (.inr (.inl 1)) = aux_sym_2211 aux_sym_1699 / J := rfl
  have h_step_33949 : (k : ℝ) ≤ T := by exact_mod_cast (by rw [hT]; omega : k ≤ T)
  have h_step_38228 : ∀ l, 0 ≤ h_step_44867 l ∧ h_step_44867 l ≤ T := by
    rintro (l | x)
    · exact ⟨h_step_31128 l, (aux_sym_2202.size l).2.trans h_step_33949⟩
    · exact ⟨div_nonneg (aux_le_lem_8466 aux_sym_8186 _) h_step_35628.le, (div_le_iff₀ h_step_35628).mpr (h_step_937 x)⟩
  set rr :=
      fun q : β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
          (AuxNs508.AuxNs986.auxDef_3300 σ κ) =>
    aux_sym_5681.aux_sym_309.specialize c (mvpolyDef_288 den num e u a E Subtype.val q) with h_step_12771
  have h_step_49645 : ∀ l, eval (z ∘ Sum.inl) (aux_sym_5681.aux_sym_309.specialize c den) * z (.inr l) =
      eval (z ∘ Sum.inl) (aux_sym_5681.aux_sym_309.specialize c (num l)) :=
    fun l => by rw [eval_eq_of_mvpoly_lem_10, eval_eq_of_mvpoly_lem_10]; exact aux_sym_2202.rel l
  have h_step_10766 : ∀ q, (rr q).totalDegree ≤ k' ∧ (∀ a₀, aux_sym_2211 ((rr q).coeff a₀) ≤ ρ' * J) ∧
      eval aux_sym_6799 (rr q) = 0 := by
    intro q
    refine ⟨((hbq q).1 (𝓞 F) c).trans hgk, fun a₀ => ?_, ?_⟩
    · have hb := ((hbq q).2 F c (ρ * J) h_step_16697 (fun j => aux_sym_2202.small j)).1 a₀
      have h2 : ρ * (N₂ + 1) ≤ ρ' := (le_div_iff₀ (by positivity)).mp h_step_46271
      have h3 := mul_le_mul_of_nonneg_right h2 h_step_35628.le
      linarith
    · have := eval_eq_zero_of_mvpoly_lem_8 (aux_sym_5681.aux_sym_309.specialize c den)
        (fun l => aux_sym_5681.aux_sym_309.specialize c (num l)) e u a E
        Subtype.val z ζ (w : 𝓞 F) t v h_step_49645 q
      rw [h_step_17519] at this
      change eval aux_sym_6799 (aux_sym_5681.aux_sym_309.specialize c (mvpolyDef_288 den num e u a E Subtype.val q)) = 0
      rw [of_mvpoly_lem_392]
      exact this
  set P : 𝓞 F := aux_sym_1699 * D * (w : 𝓞 F) * (Matrix.of mm).det with hP
  have h_step_12667 : Algebra.norm ℤ (w : 𝓞 F) = (w : ℤ) ^ d := by
    have h := Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (w : ℤ)
    rw [RingOfIntegers.rank F, hd] at h
    rw [← h]
    congr 1
    simp
  have hw0 : (w : 𝓞 F) ≠ 0 := by
    intro h
    have := h_step_12667
    rw [h, Algebra.norm_zero] at this
    exact (pow_ne_zero d (by exact_mod_cast (by omega : w ≠ 0) : (w : ℤ) ≠ 0)) this.symm
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h_step_4475 hD0) hw0) aux_sym_6395
  set M' : ℤ := M * Algebra.norm ℤ P with hM'
  have h_step_42814 : M' ≠ 0 := mul_ne_zero aux_sym_2202.modulus.1 (Algebra.norm_ne_zero_iff.mpr hP0)
  have h_step_53535 : aux_sym_5167.aux_sym_17 M' ≤ k' * J := by
    have h1 := aux_le_lem_3195 M (Algebra.norm ℤ P)
    have h2 := finrank_norm_le_lem aux_sym_8186 P
    rw [hd] at h2
    have h3 := aux_le_lem_1580 aux_sym_8186 (aux_sym_1699 * D * (w : 𝓞 F)) (Matrix.of mm).det
    have h4 := aux_le_lem_1580 aux_sym_8186 (aux_sym_1699 * D) (w : 𝓞 F)
    have h5 := aux_le_lem_1580 aux_sym_8186 aux_sym_1699 D
    have aux_sym_10106 := det_le_of_matrix_lem_3 aux_sym_8186 (Matrix.of mm) (W₀ * J) (by positivity) (fun b i => h_step_45369 b i)
    rw [← hm] at aux_sym_10106
    have h7 : aux_sym_2211 P ≤ 2 * aux_sym_4373 * J + W₀ * J + m * (W₀ * J) + m.factorial := by
      rw [h_step_30436] at h4
      simp only [hP]
      linarith
    have h_step_21241 : (m.factorial : ℝ) ≤ m.factorial * J := le_mul_of_one_le_right (by positivity) hJ1
    have h_step_256 : (d : ℝ) * aux_sym_2211 P ≤ d * (2 * aux_sym_4373 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_step_42554 : (K₁ : ℝ) * J ≤ k' * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K₁ ≤ k')) h_step_35628.le
    have h_step_11541 : (K₁ : ℝ) * J =
        k * J + d * (2 * aux_sym_4373 * J + W₀ * J + m * (W₀ * J) + m.factorial * J) := by
      rw [hK₁]; push_cast; ring
    have h12 := aux_sym_2202.modulus.2
    linarith
  set s : ℝ := Real.log w / J - r / 4 with hs
  have h_step_13950 : Real.log w / J ≤ W₀ := (div_le_iff₀ h_step_35628).mpr h_step_33534
  have h_step_47475 : r ≤ Real.log w / J := (le_div_iff₀ h_step_35628).mpr h_step_50084
  set h_step_18810 : ℕ → ℝ := fun j => if j = 0 then d * (γ' + E * h_step_44867 (.inr (.inl 1))) else
    c₀ * T + ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * h_step_44867 (.inr (.inl 3)))
    with h_step_4689
  have h_step_12338 : ∀ i, 0 ≤ (a' + Γ i) * s + Γ i * (d - 1) * h_step_44867 (.inr (.inl 3)) := fun i => by
    rw [h_step_19812]
    have : 0 ≤ s := by rw [hs]; linarith
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  have h_step_17281 : ∀ j < d + 1, (fun j => if j = 0 then 1 else Γ (j - 1)) j ≤ k' ∧ 0 ≤ h_step_18810 j ∧
      h_step_18810 j + 1 / k' ≤ (fun j => if j = 0 then 1 else Γ (j - 1)) j *
        (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (aux_sym_6799 ((fun j => (Sum.inr (Sum.inl (if j = 0 then 2 else 3)) :
          aux_sym_5681.aux_sym_309.auxDef_3118 α β (AuxNs508.AuxNs986.auxDef_3300 σ κ))) j))) /
              J) := by
    intro j hj
    rcases j with _ | j
    · have h_step_41509 : 0 ≤ aux_sym_2211 aux_sym_1699 / J := div_nonneg (aux_le_lem_8466 aux_sym_8186 _) h_step_35628.le
      have h_step_29043 : aux_sym_6799 (.inr (.inl 2)) = U := rfl
      have hB : 0 ≤ (d : ℝ) * (γ' + E * (aux_sym_2211 aux_sym_1699 / J)) := by positivity
      suffices hA' : (d : ℝ) * (γ' + E * (aux_sym_2211 aux_sym_1699 / J)) + 1 / k' ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U) / J by
        refine ⟨by simp; omega, by simpa [h_step_4689, h_step_34544] using hB, by simpa [h_step_4689, h_step_34544, h_step_29043] using hA'⟩
      have h_step_15300 : Algebra.norm ℤ (z (.inl u)) ≠ 0 := by
        intro h
        rw [h] at hu
        simp only [aux_sym_5167.aux_sym_17, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one,
          mul_zero] at hu
        have : 0 < (d * γ' + 1) * J := by positivity
        linarith
      have h_step_7266 : Algebra.norm ℤ aux_sym_1699 ≠ 0 := Algebra.norm_ne_zero_iff.mpr h_step_4475
      have h_step_38269 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U) =
          a * aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (.inl u))) + E * aux_sym_5167.aux_sym_17 (Algebra.norm ℤ aux_sym_1699) := by
        rw [hU, map_mul, map_pow, map_pow, aux_eq_lem_11461 (pow_ne_zero _ h_step_15300) (pow_ne_zero _ h_step_7266),
          aux_eq_lem_15958 h_step_15300, aux_eq_lem_15958 h_step_7266]
      rw [h_step_38269, le_div_iff₀ h_step_35628]
      have h_step_2030 : ((d : ℝ) * (γ' + E * (aux_sym_2211 aux_sym_1699 / J)) + 1 / k') * J =
          d * γ' * J + d * E * aux_sym_2211 aux_sym_1699 + J / k' := by
        field_simp
      rw [h_step_2030]
      have h1 : (d : ℝ) * E * aux_sym_2211 aux_sym_1699 ≤ d * E * (aux_sym_2211 D + 2 * d * aux_sym_7133 F) :=
        mul_le_mul_of_nonneg_left h_step_48533 (by positivity)
      have h2 : (E : ℝ) * (d * (aux_sym_2211 D - 2 * d * aux_sym_7133 F)) ≤ E * aux_sym_5167.aux_sym_17 (Algebra.norm ℤ aux_sym_1699) :=
        mul_le_mul_of_nonneg_left h_step_19405 (by positivity)
      have h3 : (d : ℝ) ^ 2 * E * aux_sym_7133 F ≤ d ^ 2 * E * (ρ * J) :=
        mul_le_mul_of_nonneg_left aux_sym_2202.discr (by positivity)
      have h4 : ρ * (8 * E * d ^ 2 + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h_step_28124
      have h5 : 8 * E * (d : ℝ) ^ 2 * ρ * J ≤ J := by
        have := mul_le_mul_of_nonneg_right h4 h_step_35628.le
        linarith [mul_nonneg h_step_22640.le h_step_35628.le]
      have aux_sym_10106 : J / k' ≤ J / 2 := div_le_div_of_nonneg_left h_step_35628.le (by norm_num) h_step_39287
      linarith
    · have h_step_4516 : j < d := by omega
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, h_step_4689]
      have h_step_26091 : Γ j ≤ ∑ i ∈ Finset.range d, Γ i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h_step_4516)
      refine ⟨by omega, by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range (j + 1)) => h_step_12338 i
        have : 0 ≤ (c₀ : ℝ) * T := by positivity
        linarith, ?_⟩
      change _ ≤ (Γ j : ℝ) * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (w : 𝓞 F)) / J)
      have h_step_21599 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (w : 𝓞 F)) = d * Real.log w := by
        rw [h_step_12667, aux_eq_lem_15958 (by exact_mod_cast (by omega : w ≠ 0)), aux_sym_5167.aux_sym_17]
        push_cast
        rw [abs_of_nonneg (by positivity), max_eq_right (by exact_mod_cast hw1)]
      rw [h_step_21599, Finset.sum_range_succ, h_step_19812]
      simp only [h_step_19812] at h_step_12338
      have hsum : ∑ i ∈ Finset.range j, ((a' + Γ i) * s + Γ i * (d - 1) * (Real.log w / J)) ≤
          j * ((a' : ℝ) * W₀) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) := by
        refine (Finset.sum_le_sum (g := fun i => (a' : ℝ) * W₀ + W₀ * d * Γ i)
          fun i _ => ?_).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum])
        have h1 : ((a' : ℝ) + Γ i) * s ≤ (a' + Γ i) * W₀ :=
          mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
        have h2 : (Γ i : ℝ) * (d - 1) * (Real.log w / J) ≤ Γ i * (d - 1) * W₀ :=
          mul_le_mul_of_nonneg_left h_step_13950 (mul_nonneg (by positivity) (by linarith))
        linarith
      have hG' := hΓ j
      have h_step_10155 : (A : ℝ) = c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by rw [hA]; push_cast; ring
      rw [h_step_10155] at hG'
      have h3 : (j : ℝ) * (a' * W₀) ≤ d * (a' * W₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_4516.le) (by positivity)
      have h4 : (a' : ℝ) * s ≤ a' * W₀ :=
        mul_le_mul_of_nonneg_left (by rw [hs]; linarith) (by positivity)
      have h5 : 1 / (k' : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h_step_50946 : (Γ j : ℝ) * s = Γ j * (Real.log w / J) - r / 4 * Γ j := by rw [hs]; ring
      have aux_sym_10106 : (Γ j : ℝ) * (d * Real.log w / J) = Γ j * d * (Real.log w / J) := by ring
      linarith only [hsum, hG', h3, h4, h5, h_step_50946, aux_sym_10106]
  obtain ⟨p, hp, h_step_43810, h_step_41104, hkp, hnorm, h_step_17180⟩ := h_step_10817 F hd J aux_sym_6799 rr
    (fun j => .inr (.inl (if j = 0 then 2 else 3))) (fun j => if j = 0 then 1 else Γ (j - 1)) h_step_44867
    h_step_18810 M' (aux_sym_2202.discr.trans (mul_le_mul_of_nonneg_right (h_step_46271.trans (div_le_self h_step_53667.le
      (by linarith [(Nat.cast_nonneg N₂ : (0 : ℝ) ≤ N₂)]))) h_step_35628.le))
    (by
      rintro (l | x)
      · exact ⟨(aux_sym_2202.size l).1, (aux_sym_2202.size l).2.trans (by exact_mod_cast h_step_9388)⟩
      · refine ⟨le_of_eq (by simp only [h_step_2274, Sum.elim_inr]; field_simp), ?_⟩
        exact (h_step_38228 (.inr x)).2.trans (by exact_mod_cast (by omega : T ≤ k')))
    h_step_10766 h_step_17281 h_step_42814 h_step_53535
  have := hp
  have h_step_208 : ∀ i, WittVector.constantCoeff (h_step_43810 i P) ≠ 0 := by
    intro i h
    apply h_step_41104
    have h1 : WittVector.constantCoeff (∏ j, h_step_43810 j P) = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hnorm P, map_intCast] at h1
    exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p _).mp h1) M
  have hcc : ∀ i, WittVector.constantCoeff (h_step_43810 i D) ≠ 0 := fun i => by
    have := h_step_208 i
    rw [hP, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at this
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul this))
  have heval : ∀ i, eval
      (fun l => h_step_43810 i (z (.inl l))) (aux_sym_5681.aux_sym_309.specialize (h_step_43810 i ∘ c) den) = h_step_43810 i D :=
    fun i => by
      rw [eval_eq_of_mvpoly_lem_10, hD, of_mvpoly_lem_168]
      rfl
  have h_step_33510 : ∀ i, aux_sym_8528.coeffDef_10 p (aux_sym_1256.aux_sym_7932 p) n (β := β)
      (aux_sym_5681.aux_sym_309.specialize (h_step_43810 i ∘ c) den) ≠ 0 := by
    intro i h0
    have h1 := eq_of_mvpoly_lem_249 (K := aux_sym_1256.aux_sym_7932 p) (S := aux_sym_1256.aux_sym_7932 p) hn
      (aux_sym_5681.aux_sym_309.specialize (h_step_43810 i ∘ c) den) (fun l => h_step_43810 i (z l))
    rw [h0, map_zero] at h1
    have h2 : aux_sym_8528.wittMvpolyRingHomDef p (aux_sym_1256.aux_sym_7932 p) ((fun l => h_step_43810 i (z l)) ∘ Sum.inl)
        (aux_sym_5681.aux_sym_309.specialize (h_step_43810 i ∘ c) den) = h_step_43810 i D := by
      rw [← heval i]
      simp only [aux_sym_8528.wittMvpolyRingHomDef, coe_eval₂Hom, Algebra.algebraMap_self, WittVector.map_id]
      rfl
    rw [h2] at h1
    exact hcc i (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1.symm)
  have h_step_50782 := h_step_17180
  have h_step_55675 : (fun q : (β ⊕ Bool ⊕ (AuxNs508.AuxNs986.auxDef_3300 σ κ) ×
      (AuxNs508.AuxNs986.auxDef_3300 σ κ)) × Fin d =>
      eval₂ ((WittVector.map C).comp (h_step_43810 q.2))
        (fun l => aux_sym_3790 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β
            (AuxNs508.AuxNs986.auxDef_3300 σ κ) × Fin d => n)
          (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (rr q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => aux_sym_3790 p (fun _ : aux_sym_5681.aux_sym_309.auxDef_3118 α β
            (AuxNs508.AuxNs986.auxDef_3300 σ κ) × Fin d => n)
          (aux_sym_1256.aux_sym_7932 p) (l, q.2))
        (aux_sym_5681.aux_sym_309.mvpolyDef_41 (aux_sym_5681.aux_sym_309.specialize (h_step_43810 q.2 ∘ c) den)
            (fun l => aux_sym_5681.aux_sym_309.specialize (h_step_43810 q.2 ∘ c) (num l))
          e u a E Subtype.val q.1) := by
    funext q
    rw [← eval₂_map, h_step_12771, eq_of_mvpoly_ring_hom_lem_28, of_mvpoly_lem_392]
  rw [h_step_55675] at h_step_50782
  obtain ⟨i, hi⟩ := hc₀ Γ k'
      (by omega) p (aux_sym_1256.aux_sym_7932 p) α β σ (AuxNs508.AuxNs986.auxDef_3300 σ κ)
    (fun i => aux_sym_5681.aux_sym_309.specialize (h_step_43810 i ∘ c) den)
        (fun i l => aux_sym_5681.aux_sym_309.specialize (h_step_43810 i ∘ c) (num l)) e u
    Subtype.val h_step_44867 γ' T s h_step_18810 (fun i => h_step_53939 _ _) Subtype.val_injective
    (fun b hb => ⟨⟨b, hb⟩, rfl⟩) h_step_38228
    (fun b i => by
      change aux_sym_2211 (mm b i) / J ≤ s
      rw [div_le_iff₀ h_step_35628, hs, sub_mul, div_mul_cancel₀ _ h_step_35628.ne']
      linarith [hmm b i])
    (fun i => hK p (by omega) (fun h => h_step_41104 (dvd_mul_of_dvd_left h _)) (h_step_43810 i) (h_step_33510 i))
    (le_of_eq (by rw [h_step_4689]; simp))
    (fun j hj => le_of_eq (by rw [h_step_4689]; simp))
    (fun q => h_step_43810 q.2 (aux_sym_6799 q.1)) h_step_50782
  have hdet' : (Matrix.of fun b j => h_step_43810 i (aux_sym_6799 (.inr (.inr (.inr (b, j, true)))))).det =
      h_step_43810 i (Matrix.of mm).det := by
    rw [RingHom.map_det]
    rfl
  have aux_sym_8200 : h_step_43810 i aux_sym_1699 * eval
      (fun l => h_step_43810 i (z (.inl l))) (aux_sym_5681.aux_sym_309.specialize (h_step_43810 i ∘ c) den) *
      h_step_43810 i (w : 𝓞 F) * (Matrix.of fun b j => h_step_43810 i (aux_sym_6799 (.inr (.inr (.inr (b, j, true)))))).det =
      h_step_43810 i P := by
    rw [heval, hdet', hP]
    simp only [map_mul]
  exact h_step_208 i (by rw [← aux_sym_8200]; exact hi)

end aux_sym_4781.aux_sym_9190.AuxNs896
