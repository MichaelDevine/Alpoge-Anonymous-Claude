module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs2064

variable {K : Type} [Field K] {n : ℕ}

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : SchemesCurvesSchemeNs O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem val_lt_lem_174 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem deriv_sum_eq_of_mvpoly_poly_lem_2 [CharZero K] {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : IsPolynomialRingsEqPred858 D z) (j : Fin n)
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

theorem matrix_linear_mem_lem_1742 [CharZero K] {O : ValuationSubring K} (D : Fin n → Derivation ℚ K K) {u : Fin n → K}
    (h : ∀ l j, D j (u l) ∈ O) : matrix_linear_eq_lem_128 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun l j => ⟨D j (u l), h l j⟩
  have hM : matrix_linear_eq_lem_128 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [hM]
  exact M.det.2

theorem matrix_linear_prop_lem_1156 [CharZero K] {g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : CoreArithmeticNs2844 g z) : CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => artin_galois_prop_lem_3028 h (hw l), hgen⟩

theorem polynomial_rings_eq_lem_1938 (z : Fin n → K) (l : Fin n) : AlgOfSize 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, matrix_linear_le_lem_250, -⟩ :=
    combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, matrix_linear_le_lem_250 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_354 (z : Fin n → K) {b : ℕ} {p : MvPolynomial (Fin n) ℤ} (hp : Bounded2 b p) :
    AlgOfSize (b + 2) z (aeval z p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Option (Fin n)) b b p 0
  have h1 : Bounded2 (b + 1) (-rename some p : MvPolynomial (Option (Fin n)) ℤ) :=
    (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (rename some p) 0).2.2.2.2.1
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_succ b) (h_eq_hyp_9790 hp some))
  have h2 : Bounded2 (b + 1) (X none : MvPolynomial (Option (Fin n)) ℤ) :=
    witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) ((combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1 none)
  refine ⟨-rename some p + X none, ?_,
    (combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (-rename some p) (X none)).2.2.2.2.2.1 h1 h2,
    by simp [aeval_rename, Function.comp_def]⟩
  intro h0
  have hmem : (none : Option (Fin n)) ∈ (rename some p).vars := by
    rw [neg_add_eq_zero.mp h0, vars_X]
    exact Finset.mem_singleton_self _
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  exact Option.some_ne_none j hj

theorem artin_galois_eq_lem_6734 (z : Fin n → K) (c : K) (H : MvPolynomial (Option (Fin n)) ℤ) :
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

theorem val_lt_of_mvpoly_poly_lem_14 {O : ValuationSubring K} {z : Fin n → K} (hz : SchemesCurvesSchemeNs O z) {c : K}
    (hc : c ≠ 0) (core_arithmetic_eq_lem_15176 : O.valuation c < 1) {Q : Polynomial (MvPolynomial (Fin n) ℤ)}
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
  exact val_lt_lem_174 core_arithmetic_eq_lem_15176
    (eval₂_mem _ (fun r => artin_galois_mem_of_mvpoly_poly_lem_90 hz r) _ ((O.valuation_le_one_iff c).mp core_arithmetic_eq_lem_15176.le))

end PolynomialRingsNs2064

open PolynomialRingsNs2064 in
theorem polynomial_rings_eq_lem_1324 : PolynomialRingsNs2064 := by
  intro h_mem_hyp_232 h_finite_hyp_38 G G' h_step_hyp_58680 _ h_step_hyp_53878 hSA g K _ _ O n z D c h_mem_hyp_2074 hD hz hc hcs h_exp_le_hyp_16 h_eq_hyp_2502
  have hG : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_51478, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) g g 0 0
  have h_step_hyp_5112 : Bounded2 g Q.trailingCoeff := hQ ▸ (h_step_hyp_51478 H h_step_hyp_60686).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp h_ne_zero_hyp_604
  have h_eq_hyp_7818 := val_lt_of_mvpoly_poly_lem_14 hz hc h_exp_le_hyp_16 (hQ ▸ (artin_galois_eq_lem_6734 z c H).symm.trans h_mem_hyp_2294)
  obtain ⟨p, i, hpb, -, h_step_hyp_45388, hpu⟩ := h_mem_hyp_232 K O n g z Q.trailingCoeff hz hc0 h_step_hyp_5112 h_eq_hyp_7818
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 D z' = aeval z (pderiv i p) := by rw [hz', (h_finite_hyp_38 K n D z).1 hD i, deriv_sum_eq_of_mvpoly_poly_lem_2 hD]
  have h_val_hyp_280 : O.valuation (matrix_linear_eq_lem_128 D z') = 1 := h_step_hyp_5298 ▸ hpu
  have h_step_hyp_47934 : matrix_linear_eq_lem_128 D z' ≠ 0 := fun h => by rw [h, map_zero] at h_val_hyp_280; exact zero_ne_one h_val_hyp_280
  obtain ⟨h_step_hyp_9426, D', hD', hchain⟩ := (h_finite_hyp_38 K n D z').2 h_step_hyp_47934
  have hg1 : 2 * (g * g + g) + 3 ≤ G^[4] g := by
    have hB : g * g + g ≤ G^[2] g := hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 le_rfl le_rfl) (hG.core_arithmetic_le_lem_262 1 g)
    have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
    exact hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 (le_trans (by norm_num) h3) hB) (hG.up h3 (by norm_num))
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have h_le_hyp_8934 : g₁ ≤ G' g := h_step_hyp_58680.le (hg₁ ▸ hg1) (by norm_num)
  have h_eq_hyp_6070 : G (G (G g₁)) ≤ G' g := h_step_hyp_58680.le (i := 3 + 4) (hG.core_arithmetic_le_lem_6198 3 (hg₁ ▸ hg1)) (by norm_num)
  have hpz : AlgOfSize g₁ z (aeval z p) := artin_galois_prop_lem_3028 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_354 z hpb)
  have h_norm_lt_hyp_44 : AlgOfSize g₁ z (aeval z (pderiv i p)) := artin_galois_prop_lem_3028 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_354 z (hpd hpb i))
  have h_step_hyp_46074 : ∀ l, AlgOfSize g₁ z (z l) := fun l => artin_galois_prop_lem_3028 (by omega) (polynomial_rings_eq_lem_1938 z l)
  have h_step_hyp_46570 : ∀ l, AlgOfSize g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using h_step_hyp_46074 l
  have h_mem_hyp_1706 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using artin_galois_mem_of_mvpoly_poly_lem_90 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨h_eq_hyp_4730, core_arithmetic_eq_of_has_deriv_lem_2⟩ := h_step_hyp_53878 g₁ K n z z' (matrix_linear_prop_lem_1156 (by omega) h_mem_hyp_2074) h_step_hyp_9426 h_step_hyp_46570
  have h_step_hyp_31522 : ∀ x ∈ O, AlgOfSize (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : AlgOfSize (G (G (G g₁))) z x := (core_arithmetic_eq_of_has_deriv_lem_2 (G (G g₁)) (hG.core_arithmetic_le_lem_262 2 g₁) x).2 hxs
    have h_step_hyp_1538 : ∀ l, Function.update z' j x l ∈ O ∧ AlgOfSize (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, artin_galois_prop_lem_3028 h_eq_hyp_6070 hxz⟩
      · simpa [Function.update_apply, hl] using ⟨h_mem_hyp_1706 l, artin_galois_prop_lem_3028 h_le_hyp_8934 (h_step_hyp_46570 l)⟩
    have hmem : matrix_linear_eq_lem_128 D (Function.update z' j x) ∈ O := matrix_linear_mem_lem_1742 D fun l k => h_eq_hyp_2502 _ (h_step_hyp_1538 l).1 (h_step_hyp_1538 l).2 k
    have hinv : (matrix_linear_eq_lem_128 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, h_val_hyp_280, inv_one])
    have h3 : D' j x = matrix_linear_eq_lem_128 D (Function.update z' j x) * (matrix_linear_eq_lem_128 D z')⁻¹ := by
      rw [← (h_finite_hyp_38 K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ h_step_hyp_47934]
    rw [h3]
    exact mul_mem hmem hinv
  have h_val_hyp_222 : O.valuation (z' i) < 1 := by simpa [hz'] using h_step_hyp_45388
  obtain ⟨O', log_height_le_lem_26, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i h_eq_hyp_4730 hD' ⟨hz.1, h_mem_hyp_1706⟩ h_val_hyp_222 h_step_hyp_31522
  have hto : ∀ x, AlgOfSize g₁ z x → AlgOfSize (G g₁) z' x := fun x hx => (core_arithmetic_eq_of_has_deriv_lem_2 g₁ le_rfl x).1 hx
  refine ⟨O', log_height_le_lem_26, fun j x hx => ?_, fun x hx => hdom x (hto x (artin_galois_prop_lem_3028 (by omega) hx))⟩
  have h_mem_hyp_1124 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (h_step_hyp_46074 l))).1 (hz.2 l)
  have h_step_hyp_1538 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using h_mem_hyp_1124 l
  have hmem : matrix_linear_eq_lem_128 D' (Function.update z j x) ∈ O' := matrix_linear_mem_lem_1742 D' fun l k => hstab k _ (h_step_hyp_1538 l)
  have h_mem_hyp_152 : matrix_linear_eq_lem_128 D z' ∈ O' := by rw [h_step_hyp_5298]; exact (hdom _ (hto _ h_norm_lt_hyp_44)).1 (artin_galois_mem_of_mvpoly_poly_lem_90 hz _)
  rw [← (h_finite_hyp_38 K n D z).1 hD j x, hchain]
  exact mul_mem hmem h_mem_hyp_152

end Arithmetic2.DivisorialModels
