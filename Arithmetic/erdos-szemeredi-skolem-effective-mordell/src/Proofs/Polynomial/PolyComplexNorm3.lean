import Proofs.NumberField.NumberFieldPolyFinrank11
import Proofs.Norm.ComplexNormExp2

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

def polyComplexNormDef_9 (a b c g κ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a' : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrenceInternal k H a' u → ∀ r < skolemPeriod_2 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassFormInternal u (skolemPeriod_2 k) r β Q →
      dominantCount_2 β Q = 6 → ¬IsCriticalClassInternal 7 β Q → ¬IsStableClass2 β Q → ¬IsOscillatingClass2 β Q →
        ∃ (l z : ℂ) (A B C g₀ : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 1 / ((a k H : ℝ) + 1) ≤ A ∧
          A ≤ b k H ∧ |B| ≤ b k H ∧ |C| ≤ c k H ∧
          (∀ q : ℕ, 0 < q → 1 / ((κ k H : ℝ) + 1) ^ q ≤ ‖l ^ q - 1‖) ∧
          (∀ m : ℕ, l ^ m ≠ z → 1 / ((κ k H : ℝ) + 1) ^ (m + 1) ≤ ‖l ^ m - z‖) ∧
          (1 / ((g k H : ℝ) + 1) ≤ -g₀ ∨ (g₀ = 0 ∧ 7 * A ≤ |B|)) ∧
          ∀ (x : ℝ) (m : ℕ), dominantPartInternal β Q x m = aux_sym_10675 β ^ m *
            ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im + g₀)

def computableDef_109 : Prop :=
  ∃ a b c g κ : ℕ → ℕ → ℕ, Computable₂ a ∧ Computable₂ b ∧ Computable₂ c ∧ Computable₂ g ∧
    Computable₂ κ ∧ polyComplexNormDef_9 a b c g κ

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_lem_201 {α : Type} [Primcodable α] {M a b c g κ : α → ℕ}
    (hM : Computable M) (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (hg : Computable g) (hκ : Computable κ) :
    Computable fun x => auxDef_781 (M x) (a x) (b x) (c x) (g x) (κ x) := by
  have add := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_add.to_comp.comp hf hf' : Computable fun x => f x + f' x)
  have mul := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (Primrec.nat_mul.to_comp.comp hf hf' : Computable fun x => f x * f' x)
  have pow := fun {f f' : α → ℕ} (hf : Computable f) (hf' : Computable f') =>
    (computable_lem_48.to_comp.comp hf hf' : Computable fun x => f x ^ f' x)
  have aux_sym_2745 := fun n : ℕ => (Computable.const n : Computable fun _ : α => n)
  unfold auxDef_781
  exact mul (aux_sym_2745 16) (pow hκ (add (add (add (add hM (mul hg (add (mul (aux_sym_2745 72) hb)
    (mul (aux_sym_2745 32) hc)))) (mul (aux_sym_2745 16) (pow hκ hM))) (mul (mul (aux_sym_2745 18) ha) hc)) (aux_sym_2745 24)))

theorem lt_of_poly_complex_lem {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}
    (hβ : ∀ i, β i ≠ 0) (hD : dominantCount_2 β Q = 6) : 0 < s ∧ 0 < aux_sym_10675 β := by
  obtain ⟨i, hi⟩ : (dominantIndices_2 β).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    simp [dominantCount_2, h] at hD
  refine ⟨Fin.pos i, ?_⟩
  have : ‖β i‖ = aux_sym_10675 β := (Finset.mem_filter.mp hi).2
  rw [← this]
  exact norm_pos_iff.mpr (hβ i)

theorem aux_lem_26726 (h_step_54171 : SignThresholdEffectiveInternal) (h_step_25417 : computableDef_26)
    (aux_sym_7774 : computableDef_109) : computableDef_176 := by
  obtain ⟨aux_sym_7322, h_step_44574, hS⟩ := h_step_54171
  obtain ⟨aux_sym_1420, W, h_step_10567, hW, hL⟩ := h_step_25417
  obtain ⟨a, b, c, g, κ, ha, hb, hc, hg, hκ, hP⟩ := aux_sym_7774
  refine ⟨fun p => max (max p.1 (aux_sym_1420 p.2.1 p.2.2) + W p.2.1 p.2.2)
    (auxDef_781 (max p.1 (aux_sym_7322 p.2.1 p.2.2)) (a p.2.1 p.2.2 + 1) (b p.2.1 p.2.2)
      (c p.2.1 p.2.2) (g p.2.1 p.2.2 + 1) (κ p.2.1 p.2.2 + 1)), ?_, ?_⟩
  · have hN : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have hk : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have hH : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have two := fun {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) =>
      (hf.comp hk hH : Computable fun p : ℕ × ℕ × ℕ => f p.2.1 p.2.2)
    have succ := fun {f : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) =>
      (Primrec.nat_add.to_comp.comp hf (Computable.const 1) :
        Computable fun p : ℕ × ℕ × ℕ => f p + 1)
    have aux_sym_4537 := fun {f f' : ℕ × ℕ × ℕ → ℕ} (hf : Computable f) (hf' : Computable f') =>
      (Primrec.nat_max.to_comp.comp hf hf' : Computable fun p => max (f p) (f' p))
    exact aux_sym_4537 (Primrec.nat_add.to_comp.comp (aux_sym_4537 hN (two h_step_10567)) (two hW))
      (computable_lem_201 (aux_sym_4537 hN (two h_step_44574)) (succ (two ha)) (two hb) (two hc)
        (succ (two hg)) (succ (two hκ)))
  · intro N k H a' u hu r hr s β Q hf hD aux_sym_9539 hstab
    by_cases h_step_53176 : IsOscillatingClass2 β Q
    · obtain ⟨m, hm1, aux_sym_3668, hneg⟩ := hL k H a' u hu r hr s β Q hf h_step_53176
        (max N (aux_sym_1420 k H)) (le_max_right _ _)
      exact ⟨m, le_trans (le_max_left _ _) hm1, le_trans aux_sym_3668.le (le_max_left _ _), hneg⟩
    obtain ⟨hs, hρ⟩ := lt_of_poly_complex_lem hf.2.1 hD
    obtain ⟨l, z, A, B, C, g₀, hl, hz, hA, h_step_51502, h_step_16121, hC, aux_sym_2961, h_step_26775, h_step_49023, hV⟩ :=
      hP k H a' u hu r hr s β Q hf hD aux_sym_9539 hstab h_step_53176
    have h_step_31344 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := fun n => by push_cast; ring
    obtain ⟨m, hm1, aux_sym_3668, hneg⟩ := le_of_complex_norm_lem_12 (a := a k H + 1) (g := g k H + 1)
      (κ := κ k H + 1) hl hz (Nat.succ_pos _) (by rw [h_step_31344]; exact hA) h_step_51502 h_step_16121 hC (by omega)
      (by rw [h_step_31344]; exact aux_sym_2961) (by rw [h_step_31344]; exact h_step_26775)
      (h_step_49023.imp (fun h => ⟨Nat.succ_pos _, by rw [h_step_31344]; exact h⟩) id) (max N (aux_sym_7322 k H))
    refine ⟨m, le_trans (le_max_left _ _) hm1, le_trans aux_sym_3668 (le_max_right _ _), ?_⟩
    have h_step_29327 : dominantPartInternal β Q m m < 0 := by
      rw [hV]
      exact mul_neg_of_pos_of_neg (pow_pos hρ m) hneg
    have hpos := hS k H a' u hu r hr s β Q hf hs m (le_trans (le_max_right _ _) hm1)
    have : (u (skolemPeriod_2 k * m + r) : ℝ) < 0 := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) h_step_29327.le
      linarith
    exact_mod_cast this

end aux_sym_5167.AuxNs191.AuxNs80
