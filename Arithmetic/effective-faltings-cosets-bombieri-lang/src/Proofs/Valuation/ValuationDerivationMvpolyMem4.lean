module
public import Proofs.Derivation.DerivationMvpolyPoly35
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.NumberField.NumberFieldMvpolyLog6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890.aux_sym_7242

namespace AuxNs6145

variable {K : Type} [Field K] {n : ℕ}

theorem aux_sym_8037 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : AuxNs711 O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem aux_lt_lem_787 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem aux_sym_93 [CharZero K] {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : derivationDef_74 D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem mem_of_derivation_lem_37 [CharZero K] {O : ValuationSubring K} (D : Fin n → Derivation ℚ K K) {u : Fin n → K}
    (h : ∀ l j, D j (u l) ∈ O) : aux_sym_211 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun l j => ⟨D j (u l), h l j⟩
  have hM : aux_sym_211 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [hM]
  exact M.det.2

theorem aux_sym_5411 [CharZero K] {g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : AuxNs4866 g z) : AuxNs4866 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => aux_sym_10705 h (hw l), hgen⟩

theorem aux_lem_8943 (z : Fin n → K) (l : Fin n) : aux_sym_9536 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, aux_sym_1264, -⟩ :=
    aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, aux_sym_1264 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

theorem aeval_of_mvpoly_lem_28 (z : Fin n → K) {b : ℕ} {p : MvPolynomial (Fin n) ℤ} (hp : aux_sym_388 b p) :
    aux_sym_9536 (b + 2) z (aeval z p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_55918, -⟩ := aux_lem_31905 (Fin n) (Option (Fin n)) b b p 0
  have h1 : aux_sym_388 (b + 1) (-rename some p : MvPolynomial (Option (Fin n)) ℤ) :=
    (aux_lem_31905 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (rename some p) 0).2.2.2.2.1
      (aux_sym_6714 (Nat.le_succ b) (h_step_55918 hp some))
  have h2 : aux_sym_388 (b + 1) (X none : MvPolynomial (Option (Fin n)) ℤ) :=
    aux_sym_6714 (by omega) ((aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1 none)
  refine ⟨-rename some p + X none, ?_,
    (aux_lem_31905 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (-rename some p) (X none)).2.2.2.2.2.1 h1 h2,
    by simp [aeval_rename, Function.comp_def]⟩
  intro h0
  have hmem : (none : Option (Fin n)) ∈ (rename some p).vars := by
    rw [neg_add_eq_zero.mp h0, vars_X]
    exact Finset.mem_singleton_self _
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  exact Option.some_ne_none j hj

theorem aeval_eval_lem_3 (z : Fin n → K) (c : K) (H : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim c z) H =
      (optionEquivLeft ℤ (Fin n) H).eval₂ (aeval z).toRingHom c := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, aeval_X]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some]

theorem aeval_lt_of_mvpoly_poly_lem_2 {O : ValuationSubring K} {z : Fin n → K} (hz : AuxNs711 O z) {c : K}
    (hc : c ≠ 0) (aux_sym_6589 : O.valuation c < 1) {Q : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hQ : Q.eval₂ (aeval z).toRingHom c = 0) : O.valuation (aeval z Q.trailingCoeff) < 1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have h0 : Q.trailingCoeff = Q'.coeff 0 := by
    have h := Polynomial.coeff_mul_X_pow Q' k 0
    rw [zero_add] at h
    unfold Polynomial.trailingCoeff
    rw [← hk, hQ', mul_comm, h]
  have h1 : Q'.eval₂ (aeval z).toRingHom c = 0 := by
    rw [hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ hc)
  have h3 : Q'.eval₂ (aeval z).toRingHom c =
      (Q'.divX).eval₂ (aeval z).toRingHom c * c + (aeval z).toRingHom (Q'.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add Q']
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have h4 : (aeval z).toRingHom Q.trailingCoeff = -(c * (Q'.divX).eval₂ (aeval z).toRingHom c) := by
    rw [h0]
    linear_combination h1 - h3
  change O.valuation ((aeval z).toRingHom Q.trailingCoeff) < 1
  rw [h4, Valuation.map_neg]
  exact aux_lt_lem_787 aux_sym_6589
    (eval₂_mem _ (fun r => aux_sym_8037 hz r) _ ((O.valuation_le_one_iff c).mp aux_sym_6589.le))

end AuxNs6145

open AuxNs6145 in
theorem aux_lem_6192 : AuxNs6145 := by
  intro h_step_2522 h_step_10328 G G' h_step_51950 _ h_step_47694 hSA g K _ _ O n z D c h_step_26873 hD hz hc hcs h_step_8070 h_step_14244
  have hG : aux_sym_8606 G := h_step_51950.1
  obtain ⟨H, h_step_8519, h_step_53716, h_step_29811⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have h_step_17208 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => h_step_8519 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_45595, -⟩ := aux_lem_31905 (Fin n) (Fin n) g g 0 0
  have h_step_4502 : aux_sym_388 g Q.trailingCoeff := hQ ▸ (h_step_45595 H h_step_53716).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp h_step_17208
  have h_step_45019 := aeval_lt_of_mvpoly_poly_lem_2 hz hc h_step_8070 (hQ ▸ (aeval_eval_lem_3 z c H).symm.trans h_step_29811)
  obtain ⟨p, i, hpb, -, h_step_40064, hpu⟩ := h_step_2522 K O n g z Q.trailingCoeff hz hc0 h_step_4502 h_step_45019
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := aux_lem_31905 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have h_step_4656 : aux_sym_211 D z' = aeval z (pderiv i p) := by rw [hz', (h_step_10328 K n D z).1 hD i, aux_sym_93 hD]
  have h_step_45885 : O.valuation (aux_sym_211 D z') = 1 := h_step_4656 ▸ hpu
  have h_step_42397 : aux_sym_211 D z' ≠ 0 := fun h => by rw [h, map_zero] at h_step_45885; exact zero_ne_one h_step_45885
  obtain ⟨h_step_8278, D', hD', hchain⟩ := (h_step_10328 K n D z').2 h_step_42397
  have hg1 : 2 * (g * g + g) + 3 ≤ G^[4] g := by
    have hB : g * g + g ≤ G^[2] g := hG.aux_sym_266 (hG.aux_sym_351 le_rfl le_rfl) (hG.aux_sym_582 1 g)
    have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
    exact hG.aux_sym_266 (hG.aux_sym_351 (le_trans (by norm_num) h3) hB) (hG.up h3 (by norm_num))
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have h_step_31993 : g₁ ≤ G' g := h_step_51950.le (hg₁ ▸ hg1) (by norm_num)
  have h_step_34892 : G (G (G g₁)) ≤ G' g := h_step_51950.le (i := 3 + 4) (hG.aux_le_lem_9759 3 (hg₁ ▸ hg1)) (by norm_num)
  have hpz : aux_sym_9536 g₁ z (aeval z p) := aux_sym_10705 (by omega) (aeval_of_mvpoly_lem_28 z hpb)
  have h_step_24935 : aux_sym_9536 g₁ z (aeval z (pderiv i p)) := aux_sym_10705 (by omega) (aeval_of_mvpoly_lem_28 z (hpd hpb i))
  have h_step_40667 : ∀ l, aux_sym_9536 g₁ z (z l) := fun l => aux_sym_10705 (by omega) (aux_lem_8943 z l)
  have h_step_41143 : ∀ l, aux_sym_9536 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using h_step_40667 l
  have h_step_21214 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using aux_sym_8037 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨h_step_27437, aux_sym_8919⟩ := h_step_47694 g₁ K n z z' (aux_sym_5411 (by omega) h_step_26873) h_step_8278 h_step_41143
  have h_step_27804 : ∀ x ∈ O, aux_sym_9536 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : aux_sym_9536 (G (G (G g₁))) z x := (aux_sym_8919 (G (G g₁)) (hG.aux_sym_582 2 g₁) x).2 hxs
    have h_step_1308 : ∀ l, Function.update z' j x l ∈ O ∧ aux_sym_9536 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, aux_sym_10705 h_step_34892 hxz⟩
      · simpa [Function.update_apply, hl] using ⟨h_step_21214 l, aux_sym_10705 h_step_31993 (h_step_41143 l)⟩
    have hmem : aux_sym_211 D (Function.update z' j x) ∈ O := mem_of_derivation_lem_37 D fun l k => h_step_14244 _ (h_step_1308 l).1 (h_step_1308 l).2 k
    have hinv : (aux_sym_211 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, h_step_45885, inv_one])
    have h3 : D' j x = aux_sym_211 D (Function.update z' j x) * (aux_sym_211 D z')⁻¹ := by
      rw [← (h_step_10328 K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ h_step_42397]
    rw [h3]
    exact mul_mem hmem hinv
  have h_step_38561 : O.valuation (z' i) < 1 := by simpa [hz'] using h_step_40064
  obtain ⟨O', aux_sym_2075, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i h_step_27437 hD' ⟨hz.1, h_step_21214⟩ h_step_38561 h_step_27804
  have hto : ∀ x, aux_sym_9536 g₁ z x → aux_sym_9536 (G g₁) z' x := fun x hx => (aux_sym_8919 g₁ le_rfl x).1 hx
  refine ⟨O', aux_sym_2075, fun j x hx => ?_, fun x hx => hdom x (hto x (aux_sym_10705 (by omega) hx))⟩
  have h_step_14045 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (h_step_40667 l))).1 (hz.2 l)
  have h_step_1308 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using h_step_14045 l
  have hmem : aux_sym_211 D' (Function.update z j x) ∈ O' := mem_of_derivation_lem_37 D' fun l k => hstab k _ (h_step_1308 l)
  have h_step_1618 : aux_sym_211 D z' ∈ O' := by rw [h_step_4656]; exact (hdom _ (hto _ h_step_24935)).1 (aux_sym_8037 hz _)
  rw [← (h_step_10328 K n D z).1 hD j x, hchain]
  exact mul_mem hmem h_step_1618

end aux_sym_5167.aux_sym_6159
