import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs780

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F)

theorem aux_lem_8938 {x y : F} {A : Γ} (e : x = y) (h : w y ≤ A) : w x ≤ A := e ▸ h

theorem aux_sym_6165 {x y : F} {A B : Γ} (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem aux_le_lem_5433 {x y : F} (h2 : (2 : F) ≠ 0) (hx : w x ≤ w 2) (hy : w y ≤ w 2) :
    w (x * y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy

theorem aux_sym_10744 (hF : AuxStruct248 w δ q) {h : F} (hh : h ≠ 0) : w (q h / h ^ 2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h

theorem aux_le_lem_10064 (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact aux_lem_8938 w (by ring) ((Valuation.map_neg w _).trans_le this)

theorem aux_sym_7015 (hF : AuxStruct248 w δ q) : w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this

theorem aux_lem_1615 (h2 : (2 : F) ≠ 0)
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : AuxStruct248 w δ q) {g h g' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hg' : g' ≠ 0) :
    w (aux_sym_198 D δ q (g * g') h - aux_sym_198 D δ q g h - aux_sym_198 D δ q g' h) ≤
      w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1 : max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) ≤ S := le_max_left _ _
  have aux_sym_4074 : max (w (aux_sym_4775 D δ g' h)) (max (w (aux_sym_165 D g')) (w (aux_sym_165 D h))) ≤ S := le_max_right _ _
  have aux_sym_5952 : w (aux_sym_4775 D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (aux_sym_4775 D δ g' h) ≤ S := (le_max_left _ _).trans aux_sym_4074
  have ha : w (aux_sym_165 D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (aux_sym_165 D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans aux_sym_4074
  have hb : w (aux_sym_165 D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g * g') - g * δ g' - g' * δ g) / (g * g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g * g') - g ^ 2 * q g' - g' ^ 2 * q g -
      ((δ (g * g') - g * δ g' - g' * δ g) / 2) ^ 2) / (g * g') ^ 2 := ⟨_, rfl⟩
  have key : aux_sym_198 D δ q (g * g') h - aux_sym_198 D δ q g h - aux_sym_198 D δ q g' h =
      2 * (aux_sym_4775 D δ g h * aux_sym_4775 D δ g' h) + ε * ε / 2 * (aux_sym_165 D h * aux_sym_165 D h) +
      ε * ((aux_sym_4775 D δ g h + aux_sym_4775 D δ g' h) * aux_sym_165 D h) + R * (aux_sym_165 D h * aux_sym_165 D h) +
      2 * (q h / h ^ 2 * (aux_sym_165 D g * aux_sym_165 D g')) := by
    subst hε hR
    simp only [aux_sym_198, aux_sym_4775, symbol, aux_sym_165, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have aux_sym_3785 : w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1 : w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact aux_sym_6165 w le_rfl (aux_sym_6165 w aux_sym_5952 hJ')
  · exact aux_sym_6165 w (aux_le_lem_5433 w h2 aux_sym_3785 aux_sym_3785) (aux_sym_6165 w hb hb)
  · exact aux_sym_6165 w aux_sym_3785 (aux_sym_6165 w (w.map_add_le aux_sym_5952 hJ') hb)
  · exact aux_sym_6165 w hR1 (aux_sym_6165 w hb hb)
  · simpa only [one_mul] using aux_sym_6165 w le_rfl (aux_sym_6165 w (aux_sym_10744 w δ q hF hh) (aux_sym_6165 w ha ha'))

theorem aux_le_lem_7738 (h2 : (2 : F) ≠ 0)
    (aux_sym_1264 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : AuxStruct248 w δ q) {h : F} (hh : h ≠ 0) :
    w (aux_sym_198 D δ q (-1) h - aux_sym_165 D h ^ 2) ≤ w 2 * w (aux_sym_165 D h) ^ 2 := by
  have aux_sym_6653 : δ 0 = 0 := by
    have := aux_sym_1264 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have aux_sym_2439 : q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have aux_sym_1538 := aux_le_lem_10064 w δ hmul
  have hdm : w (δ (-1)) ≤ w 2 := by
    have := aux_sym_1264 1 (-1)
    simp only [add_neg_cancel, aux_sym_6653, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact aux_lem_8938 w (by ring : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) aux_sym_1538)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, aux_sym_6653, aux_sym_2439, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE : w ((δ (-1) / 2) ^ 2 + q (-1) - 1) ≤ w 2 :=
    aux_lem_8938 w (by field_simp; ring : (δ (-1) / 2) ^ 2 + q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2) ^ 2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) - δ 1 * δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (aux_sym_7015 w δ q hF))
        (aux_le_lem_5433 w h2 aux_sym_1538 hdm))
  have key : aux_sym_198 D δ q (-1) h - aux_sym_165 D h ^ 2 =
      ((δ (-1) / 2) ^ 2 + q (-1) - 1) * aux_sym_165 D h ^ 2 := by
    simp only [aux_sym_198, aux_sym_4775, symbol, aux_sym_165, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl

theorem aux_le_lem_5450 (hF : AuxStruct248 w δ q) {h : F} (hh : h ≠ 0) :
    w (aux_sym_198 D δ q h h - aux_sym_165 D h ^ 2) ≤ w 2 * w (aux_sym_165 D h) ^ 2 := by
  have key : aux_sym_198 D δ q h h - aux_sym_165 D h ^ 2 = 2 * (q h / h ^ 2) * aux_sym_165 D h ^ 2 := by
    simp only [aux_sym_198, aux_sym_4775, symbol, aux_sym_165]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (aux_sym_10744 w δ q hF hh)) le_rfl

theorem aux_le_lem_6855 (h2 : (2 : F) ≠ 0)
    (aux_sym_1264 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : AuxStruct248 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (h_step_23650 : w h ≤ 1)
    (hH : w (1 + h) = 1) :
    w ((1 + h) ^ 2 * aux_sym_198 D δ q g (1 + h) - h ^ 2 * aux_sym_198 D δ q g h -
      h * aux_sym_165 D g * (aux_sym_165 D h - aux_sym_165 D g)) ≤
      w 2 * max (w (aux_sym_4775 D δ g (1 + h))) (w (aux_sym_165 D g)) * w (aux_sym_165 D g) := by
  have h_step_8519 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have aux_sym_1538 := aux_le_lem_10064 w δ hmul
  have hmax : max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left h_step_23650
  have he : w (δ (1 + h) - δ 1 - δ h) ≤ w 2 := by
    have := aux_sym_1264 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, h_step_49467⟩ : ∃ e, e = δ (1 + h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, h_step_49589⟩ : ∃ A, A = q (1 + h) - q 1 - q h - h - ((δ (1 + h) - δ 1 - δ h) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, h_step_32497⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 := ⟨_, rfl⟩
  have key : (1 + h) ^ 2 * aux_sym_198 D δ q g (1 + h) - h ^ 2 * aux_sym_198 D δ q g h -
      h * aux_sym_165 D g * (aux_sym_165 D h - aux_sym_165 D g) =
      -((1 + h) * aux_sym_4775 D δ g (1 + h) * (δ 1 + e) * aux_sym_165 D g) +
        (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * aux_sym_165 D g ^ 2 := by
    subst h_step_49467 h_step_49589 h_step_32497
    simp only [aux_sym_198, aux_sym_4775, symbol, aux_sym_165, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde : w (δ 1 + e) ≤ w 2 := w.map_add_le aux_sym_1538 (h_step_49467 ▸ he)
  have h2h : w (2 * h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' h_step_23650
  have hc : w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (h_step_49589 ▸ hA) (h_step_32497 ▸ aux_sym_7015 w δ q hF)) h2h)
      (aux_le_lem_5433 w h2 aux_sym_1538 hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1 * max (w (aux_sym_4775 D δ g (1 + h))) (w (aux_sym_165 D g)) * w 2 * w (aux_sym_165 D g) :=
          aux_sym_6165 w (aux_sym_6165 w (aux_sym_6165 w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * (w (aux_sym_165 D g) * w (aux_sym_165 D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2 * (max (w (aux_sym_4775 D δ g (1 + h))) (w (aux_sym_165 D g)) * w (aux_sym_165 D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

end AuxNs780

theorem AuxNs780 : AuxNs263 := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have h_step_21213 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have aux_sym_1264 : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨AuxNs780.aux_lem_1615 D w δ q h_step_21213 hmul hF hg hh hg',
    AuxNs780.aux_le_lem_7738 D w δ q h_step_21213 aux_sym_1264 hmul hF hh, AuxNs780.aux_le_lem_5450 D w δ q hF hh,
    fun h_step_23650 hH => AuxNs780.aux_le_lem_6855 D w δ q h_step_21213 aux_sym_1264 hmul hF hg hh h_step_23650 hH⟩

end aux_sym_5167.aux_sym_6426
