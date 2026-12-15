import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyEq
import Proofs.CoreArithmetic.ArtinGaloisNs3042DerivSumEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField PolynomialRingsNs
noncomputable section

namespace MatrixLinearNs2
section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]
def AbelianHeightsNs314 (D : ι → Derivation k Ω Ω) (O : ValuationSubring Ω) (r : O.ValueGroup) : ℕ → O.ValueGroup → Ω → Prop
  | 0, κ, x => O.valuation x ≤ κ
  | m + 1, κ, x => O.valuation x ≤ κ ∧ ∀ b, AbelianHeightsNs314 D O r m (r * κ) (D b x)

variable {D : ι → Derivation k Ω Ω} {O : ValuationSubring Ω} {r κ κ' : O.ValueGroup} {m : ℕ} {x x' : Ω}
theorem AbelianHeightsNs314.le (h : AbelianHeightsNs314 D O r m κ x) : O.valuation x ≤ κ := by
  cases m with
  | zero => exact h
  | succ m => exact h.1
theorem AbelianHeightsNs314.mono (h : AbelianHeightsNs314 D O r m κ x) (hκ : κ ≤ κ') : AbelianHeightsNs314 D O r m κ' x := by
  induction m generalizing κ κ' x with
  | zero => exact h.le.trans hκ
  | succ m ih => exact ⟨h.le.trans hκ, fun b => ih (h.2 b) (mul_le_mul' le_rfl hκ)⟩
theorem AbelianHeightsNs314.abs_eq_lem_28 (h : AbelianHeightsNs314 D O r (m + 1) κ x) : AbelianHeightsNs314 D O r m κ x := by
  induction m generalizing κ x with
  | zero => exact h.1
  | succ m ih => exact ⟨h.1, fun b => ih (h.2 b)⟩
theorem AbelianHeightsNs314.mvpoly_poly_eq_lem_20 : AbelianHeightsNs314 D O r m κ 0 := by
  have h : ∀ c : O.ValueGroup, O.valuation 0 ≤ c := fun c => by rw [map_zero]; exact zero_le'
  induction m generalizing κ with
  | zero => exact h _
  | succ m ih => exact ⟨h _, fun b => by rw [map_zero]; exact ih⟩
theorem AbelianHeightsNs314.add (h : AbelianHeightsNs314 D O r m κ x) (h' : AbelianHeightsNs314 D O r m κ x') : AbelianHeightsNs314 D O r m κ (x + x') := by
  induction m generalizing κ x x' with
  | zero => exact O.valuation.map_add_le h.le h'.le
  | succ m ih => exact ⟨O.valuation.map_add_le h.le h'.le, fun b => by rw [map_add]; exact ih (h.2 b) (h'.2 b)⟩
theorem AbelianHeightsNs314.mvpoly_poly_eq_lem_14 (h : AbelianHeightsNs314 D O r m κ x) : AbelianHeightsNs314 D O r m κ (-x) := by
  induction m generalizing κ x with
  | zero => exact (O.valuation.map_neg x).le.trans h.le
  | succ m ih => exact ⟨(O.valuation.map_neg x).le.trans h.le, fun b => by rw [map_neg]; exact ih (h.2 b)⟩
theorem AbelianHeightsNs314.mul (h : AbelianHeightsNs314 D O r m κ x) (h' : AbelianHeightsNs314 D O r m κ' x') : AbelianHeightsNs314 D O r m (κ * κ') (x * x') := by
  induction m generalizing κ κ' x x' with
  | zero => exact (map_mul O.valuation x x').le.trans (mul_le_mul' h.le h'.le)
  | succ m ih =>
    refine ⟨(map_mul O.valuation x x').le.trans (mul_le_mul' h.le h'.le), fun b => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((ih h.abs_eq_lem_28 (h'.2 b)).mono (mul_left_comm κ r κ').le).add
      ((ih h'.abs_eq_lem_28 (h.2 b)).mono (by rw [mul_left_comm, mul_comm κ']))
theorem AbelianHeightsNs314.core_arithmetic_prop_lem_8 {α : Type} (s : Finset α) (f : α → Ω) (h : ∀ a ∈ s, AbelianHeightsNs314 D O r m κ (f a)) : AbelianHeightsNs314 D O r m κ (∑ a ∈ s, f a) :=
  Finset.sum_induction f _ (fun _ _ => AbelianHeightsNs314.add) AbelianHeightsNs314.mvpoly_poly_eq_lem_20 h
theorem AbelianHeightsNs314.const (h : x ∈ O) (h0 : ∀ b, D b x = 0) : AbelianHeightsNs314 D O r m 1 x := by
  cases m with
  | zero => exact (O.valuation_le_one_iff x).2 h
  | succ m => exact ⟨(O.valuation_le_one_iff x).2 h, fun b => by rw [h0]; exact AbelianHeightsNs314.mvpoly_poly_eq_lem_20⟩
theorem AbelianHeightsNs314.artinGaloisDef_50 (hr : 1 ≤ r) (h : x ∈ O) (h0 : ∀ b, D b x = 1 ∨ D b x = 0) : AbelianHeightsNs314 D O r m 1 x := by
  cases m with
  | zero => exact (O.valuation_le_one_iff x).2 h
  | succ m =>
    refine ⟨(O.valuation_le_one_iff x).2 h, fun b => ?_⟩
    rcases h0 b with e | e <;> rw [e]
    · exact (AbelianHeightsNs314.const O.one_mem fun b => (D b).map_one_eq_zero).mono (by rwa [mul_one])
    · exact AbelianHeightsNs314.mvpoly_poly_eq_lem_20
theorem val_iff_lem_356 (l : List ι) (b : ι) (x : Ω) : deriv_sum_eq_of_coeff_lem D (l ++ [b]) x = deriv_sum_eq_of_coeff_lem D l (D b x) := by
  simp [deriv_sum_eq_of_coeff_lem]
theorem val_abs_le_lem_4 : AbelianHeightsNs314 D O r m κ x ↔ ∀ l : List ι, l.length ≤ m → O.valuation (deriv_sum_eq_of_coeff_lem D l x) ≤ r ^ l.length * κ := by
  induction m generalizing κ x with
  | zero =>
    refine ⟨fun h l hl => ?_, fun h => ?_⟩
    · obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
      simpa [deriv_sum_eq_of_coeff_lem] using h.le
    · simpa [deriv_sum_eq_of_coeff_lem, AbelianHeightsNs314] using h [] le_rfl
  | succ m ih =>
    refine ⟨fun h l hl => ?_, fun h => ⟨by simpa [deriv_sum_eq_of_coeff_lem] using h [] (Nat.zero_le _), fun b => ih.2 fun l hl => ?_⟩⟩
    · induction l using List.reverseRecOn with
      | nil => simpa [deriv_sum_eq_of_coeff_lem] using h.le
      | append_singleton l b _ =>
        rw [List.length_append, List.length_singleton] at hl ⊢
        rw [val_iff_lem_356, pow_succ, mul_assoc]
        exact ih.1 (h.2 b) l (by omega)
    · have := h (l ++ [b]) (by rw [List.length_append, List.length_singleton]; omega)
      rwa [val_iff_lem_356, List.length_append, List.length_singleton, pow_succ, mul_assoc] at this
theorem val_iff_lem_244 (O : ValuationSubring Ω) (h : x' ≠ 0) : O.valuation x ≤ O.valuation x' ↔ x / x' ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero O.valuation).2 h))]
end
end MatrixLinearNs2

section
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] {n t : ℕ}
def IsInfPlaceFinPlaceExistsPred4 (D : Fin n → Derivation k Ω Ω) (u : Fin n → Ω) : Ω := (Matrix.of fun a i => D a (u i) / u i).det

theorem artin_galois_mem_lem_154 {R : Type} [Field R] [CharZero R] [Algebra R Ω] (D : Derivation R Ω Ω) (s : Set Ω)
    (E : IntermediateField R Ω) (hs : s ⊆ E) (V : Submodule E Ω) (h : ∀ a ∈ s, D a ∈ V) {a : Ω} (ha : a ∈ E)
    (h' : IsAlgebraic (adjoin R s) a) : D a ∈ V := by
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ x ∈ E, ∀ v ∈ V, x * v ∈ V := fun x hx v core_arithmetic_eq_lem_15176 => V.smul_mem ⟨x, hx⟩ core_arithmetic_eq_lem_15176
  have hle : adjoin R s ≤ E := adjoin_le_iff.2 hs
  have h1 : ∀ b ∈ adjoin R s, D b ∈ V := fun b hb => by
    induction hb using adjoin_induction with
    | mem x hx => exact h x hx
    | algebraMap c => rw [D.map_algebraMap]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | inv x hx h2 =>
      rw [D.leibniz_inv, smul_eq_mul]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (neg_mem (pow_mem (inv_mem (hle hx)) 2)) _ h2
    | mul x y hx hy h2 h3 =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact V.add_mem (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (hle hx) _ h3) (polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (hle hy) _ h2)
  have h2 : ∀ p : Polynomial (adjoin R s), Polynomial.aeval a p ∈ E ∧
      D (Polynomial.aeval a p) - Polynomial.aeval a p.derivative * D a ∈ V := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
      have := V.add_mem hp.2 hq.2
      rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
      exact this
    | monomial m c =>
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
      refine ⟨mul_mem (hle c.2) (pow_mem ha m), ?_⟩
      have e : D (algebraMap (adjoin R s) Ω c * a ^ m) - algebraMap (adjoin R s) Ω (c * m) * a ^ (m - 1) * D a =
          a ^ m * D (algebraMap (adjoin R s) Ω c) := by
        rw [D.leibniz, D.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul]
        simp only [smul_eq_mul]
        ring
      rw [e]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (pow_mem ha m) _ (h1 c c.2)
  haveI : CharZero (adjoin R s) := charZero_of_injective_algebraMap (algebraMap R (adjoin R s)).injective
  have h3 : Polynomial.aeval a (minpoly (adjoin R s) a).derivative ≠ 0 :=
    (minpoly.irreducible h'.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  have h4 := (h2 (minpoly (adjoin R s) a)).2
  rw [minpoly.aeval, map_zero, zero_sub] at h4
  have h5 := polynomial_rings_eq_of_mvpoly_poly_lem_560 _ (inv_mem (h2 (minpoly (adjoin R s) a).derivative).1) _ (V.neg_mem_iff.1 h4)
  rwa [inv_mul_cancel_left₀ h3] at h5

theorem matrix_linear_mem_lem_2240 (D : Fin n → Derivation k Ω Ω) (y u : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (hu : IsInfPlaceFinPlaceExistsPred4 D u ≠ 0) (R : Subring Ω) (S : Set Ω) (hyS : ∀ b, y b ∈ S ∧ y b ∈ R)
    (h : ∀ g ∈ S, ∀ i, IsInfPlaceFinPlaceExistsPred4 D (Function.update u i g) / IsInfPlaceFinPlaceExistsPred4 D u ∈ R) :
    (IsInfPlaceFinPlaceExistsPred4 D u)⁻¹ ∈ R ∧ ∀ g ∈ S, ∀ a, (IsInfPlaceFinPlaceExistsPred4 D u)⁻¹ * (D a g / g) ∈ R := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) Ω, M = Matrix.of fun a i => D a (u i) / u i := ⟨_, rfl⟩
  have hd : M.det = IsInfPlaceFinPlaceExistsPred4 D u := by rw [hM]; rfl
  have h_step_hyp_41694 : ∀ g a, ∑ i, M a i * (IsInfPlaceFinPlaceExistsPred4 D (Function.update u i g) / IsInfPlaceFinPlaceExistsPred4 D u) = D a g / g := fun g a => by
    have h1 := congrFun (Matrix.mulVec_cramer M fun a => D a g / g) a
    have h2 : ∀ i, Matrix.cramer M (fun a => D a g / g) i = IsInfPlaceFinPlaceExistsPred4 D (Function.update u i g) := fun i => by
      rw [Matrix.cramer_apply, IsInfPlaceFinPlaceExistsPred4]
      congr 1
      ext a j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Matrix.updateCol_ne hj, Function.update_of_ne hj, hM]
    simp only [Matrix.mulVec, dotProduct, h2, Pi.smul_apply, smul_eq_mul, hd] at h1
    simp only [← mul_div_assoc]
    rw [← Finset.sum_div, h1]
    exact mul_div_cancel_left₀ _ hu
  have hy0 : ∀ b, y b ≠ 0 := fun b e => by simpa [e] using hy b b
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) R, ∀ i b,
      (N i b : Ω) = IsInfPlaceFinPlaceExistsPred4 D (Function.update u i (y b)) / IsInfPlaceFinPlaceExistsPred4 D u * y b :=
    ⟨Matrix.of fun i b => ⟨_, mul_mem (h _ (hyS b).1 i) (hyS b).2⟩, fun _ _ => rfl⟩
  have hMN : M * R.subtype.mapMatrix N = 1 := by
    ext a b
    have : ∀ i, M a i * R.subtype.mapMatrix N i b = M a i * (IsInfPlaceFinPlaceExistsPred4 D (Function.update u i (y b)) / IsInfPlaceFinPlaceExistsPred4 D u) * y b :=
      fun i => by rw [mul_assoc, ← hN]; rfl
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul, h_step_hyp_41694, div_mul_cancel₀ _ (hy0 b), hy,
      Matrix.one_apply]
  have hinv : (IsInfPlaceFinPlaceExistsPred4 D u)⁻¹ = R.subtype N.det := by
    have := congrArg Matrix.det hMN
    rw [Matrix.det_mul, ← RingHom.map_det, hd, Matrix.det_one] at this
    exact inv_eq_of_mul_eq_one_right this
  have hadj : ∀ a i, (IsInfPlaceFinPlaceExistsPred4 D u)⁻¹ * M a i ∈ R := fun a i => by
    have : M * (R.subtype.mapMatrix N * (R.subtype.mapMatrix N).adjugate) = (R.subtype.mapMatrix N).adjugate := by
      rw [← Matrix.mul_assoc, hMN, Matrix.one_mul]
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← RingHom.map_adjugate, ← RingHom.map_det, ← hinv] at this
    have e : (IsInfPlaceFinPlaceExistsPred4 D u)⁻¹ * M a i = (N.adjugate a i : Ω) := congrFun (congrFun this a) i
    rw [e]
    exact (N.adjugate a i).2
  refine ⟨hinv ▸ N.det.2, fun g hg a => ?_⟩
  rw [← h_step_hyp_41694, Finset.mul_sum]
  exact sum_mem fun i _ => by rw [← mul_assoc]; exact mul_mem (hadj a i) (h g hg i)
theorem val_le_of_mono_lem (D : Fin n → Derivation k Ω Ω) (O : ValuationSubring Ω) (R : ℕ → Subring Ω) (J : ℕ → Ω) (β : Ω)
    (ρ : O.ValueGroup) (N : ℕ) (hρ : 1 ≤ ρ) (hm : Monotone R) (hO : ∀ a, R a ≤ O.toSubring)
    (matrix_eq_zero_lem_168 : ∀ a < N, J a ≠ 0 ∧ (J a)⁻¹ ∈ R (a + 1) ∧ O.valuation (J a) ≤ ρ ∧ ∀ g ∈ R a, ∀ b, (J a)⁻¹ * D b g ∈ R (a + 1))
    (h0 : β ≠ 0) (hβ : ∀ a < N, ∀ b, (J a)⁻¹ * (D b β / β) ∈ R (a + 1)) (l : List (Fin n)) (hl : l.length ≤ N) :
    (∀ g ∈ R 0, O.valuation (deriv_sum_eq_of_coeff_lem D l g) ≤ ρ ^ (2 * l.length)) ∧
      O.valuation (deriv_sum_eq_of_coeff_lem D l β) ≤ ρ ^ (2 * l.length) * O.valuation β := by
  have h_le_hyp_5268 : ρ ≤ ρ ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left' hρ
  have key : ∀ m a, a + m ≤ N → (∀ g ∈ R a, MatrixLinearNs2.AbelianHeightsNs314 D O (ρ ^ 2) m 1 g) ∧ (∀ j < a, MatrixLinearNs2.AbelianHeightsNs314 D O (ρ ^ 2) m ρ (J j)) ∧
      MatrixLinearNs2.AbelianHeightsNs314 D O (ρ ^ 2) m (O.valuation β) β := fun m => by
    induction m with
    | zero =>
      exact fun a ha => ⟨fun g hg => (O.valuation_le_one_iff g).2 (hO a hg), fun j hj => (matrix_eq_zero_lem_168 j (by omega)).2.2.1,
        le_refl (O.valuation β)⟩
    | succ m ih =>
      intro a ha
      obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670⟩ := ih (a + 1) (by omega)
      obtain ⟨ideal_zmod_eventually_lem, -, -, prop_fld_68⟩ := matrix_eq_zero_lem_168 a (by omega)
      have h1 : ∀ g ∈ R a, ∀ b, MatrixLinearNs2.AbelianHeightsNs314 D O (ρ ^ 2) m ρ (D b g) := fun g hg b => by
        have := (core_arithmetic_le_lem_2850 a (Nat.lt_succ_self a)).mul (core_arithmetic_le_lem_4728 _ (prop_fld_68 g hg b))
        rwa [mul_inv_cancel_left₀ ideal_zmod_eventually_lem, mul_one] at this
      refine ⟨fun g hg => ⟨(O.valuation_le_one_iff g).2 (hO a hg), fun b => (h1 g hg b).mono (by rwa [mul_one])⟩,
        fun j hj => ⟨(matrix_eq_zero_lem_168 j (by omega)).2.2.1, fun b => ?_⟩, le_refl (O.valuation β), fun b => ?_⟩
      · obtain ⟨linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, -, -⟩ := matrix_eq_zero_lem_168 j (by omega)
        have := (((core_arithmetic_le_lem_2850 j (by omega)).mul (core_arithmetic_le_lem_2850 j (by omega))).mul (h1 _ (hm (Nat.succ_le_of_lt hj) linear_recurrence_eq_lem_486) b)).mvpoly_poly_eq_lem_14
        have e : -(J j * J j * D b (J j)⁻¹) = D b (J j) := by
          rw [Derivation.leibniz_inv, smul_eq_mul]
          field_simp
        rwa [e, ← pow_two] at this
      · have := ((core_arithmetic_le_lem_2850 a (Nat.lt_succ_self a)).mul (core_arithmetic_le_lem_4728 _ (hβ a (by omega) b))).mul core_arithmetic_le_lem_3670
        rw [mul_inv_cancel_left₀ ideal_zmod_eventually_lem, mul_one, div_mul_cancel₀ _ h0] at this
        exact this.mono (mul_le_mul' h_le_hyp_5268 le_rfl)
  obtain ⟨h1, -, h3⟩ := key N 0 (by omega)
  rw [pow_mul]
  exact ⟨fun g hg => by simpa using MatrixLinearNs2.val_abs_le_lem_4.1 (h1 g hg) l hl, MatrixLinearNs2.val_abs_le_lem_4.1 h3 l hl⟩

namespace MatrixLinearNs2
def mvpoly_poly_coeff_ne_zero_lem (T : Set Ω) : Set Ω := T ∪ (fun x => x + 1) '' T
def core_arithmetic_eq_of_matrix_lem_476 (D : Fin n → Derivation k Ω Ω) (T : Set Ω) : ℕ → Set Ω
  | 0 => mvpoly_poly_coeff_ne_zero_lem T
  | a + 1 => core_arithmetic_eq_of_matrix_lem_476 D T a ∪ mvpoly_poly_coeff_ne_zero_lem (Set.image2 (fun u' u => IsInfPlaceFinPlaceExistsPred4 D u' / IsInfPlaceFinPlaceExistsPred4 D u) {u | ∀ i, u i ∈ core_arithmetic_eq_of_matrix_lem_476 D T a} {u | ∀ i, u i ∈ core_arithmetic_eq_of_matrix_lem_476 D T a})
theorem val_exists_lem_26 {T : Set Ω} {E : Subfield Ω} (h : T.Finite) (h' : T ⊆ E) : (mvpoly_poly_coeff_ne_zero_lem T).Finite ∧ mvpoly_poly_coeff_ne_zero_lem T ⊆ E := by
  refine ⟨h.union (h.image _), Set.union_subset h' ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact E.add_mem (h' hx) E.one_mem
theorem val_exists_lem_84 (O : ValuationSubring Ω) {T : Set Ω} {x : Ω} (h : x ∈ T) (h' : x ∈ O) :
    ∃ x' ∈ mvpoly_poly_coeff_ne_zero_lem T, O.valuation x' = 1 ∧ (x' = x ∨ x' = x + 1) := by
  rcases ((O.valuation_le_one_iff x).2 h').eq_or_lt with e | e
  · exact ⟨x, Or.inl h, e, Or.inl rfl⟩
  · exact ⟨x + 1, Or.inr ⟨x, h, rfl⟩, by rw [add_comm]; exact O.valuation.map_one_add_of_lt e, Or.inr rfl⟩
omit [CharZero k] in
theorem matrix_linear_mem_lem_754 {D : Fin n → Derivation k Ω Ω} {E : Subfield Ω} (hE : ∀ a, ∀ x ∈ E, D a x ∈ E) {u : Fin n → Ω}
    (h : ∀ i, u i ∈ E) : IsInfPlaceFinPlaceExistsPred4 D u ∈ E := by
  rw [IsInfPlaceFinPlaceExistsPred4, Matrix.det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => div_mem (hE _ _ (h i)) (h i))
omit [CharZero k] in
theorem matrix_linear_subset_lem_20 {D : Fin n → Derivation k Ω Ω} {E : Subfield Ω} (hE : ∀ a, ∀ x ∈ E, D a x ∈ E) {T : Set Ω} (h : T.Finite)
    (h' : T ⊆ E) (a : ℕ) : (core_arithmetic_eq_of_matrix_lem_476 D T a).Finite ∧ core_arithmetic_eq_of_matrix_lem_476 D T a ⊆ E := by
  induction a with
  | zero => exact val_exists_lem_26 h h'
  | succ a ih =>
    have hf : {u : Fin n → Ω | ∀ i, u i ∈ core_arithmetic_eq_of_matrix_lem_476 D T a}.Finite := Set.Finite.pi' fun _ => ih.1
    have := val_exists_lem_26 (E := E) (hf.image2 (fun u' u => IsInfPlaceFinPlaceExistsPred4 D u' / IsInfPlaceFinPlaceExistsPred4 D u) hf) (by
      rintro _ ⟨u', h1, u, h2, rfl⟩
      exact E.div_mem (matrix_linear_mem_lem_754 hE fun i => ih.2 (h1 i)) (matrix_linear_mem_lem_754 hE fun i => ih.2 (h2 i)))
    exact ⟨ih.1.union this.1, Set.union_subset ih.2 this.2⟩
omit [CharZero k] in
theorem matrix_linear_ne_zero_lem_360 {D : Fin n → Derivation k Ω Ω} {y : Fin n → Ω} (hy : ∀ a b, D a (y b) = if a = b then 1 else 0) :
    IsInfPlaceFinPlaceExistsPred4 D y ≠ 0 := by
  have : (Matrix.of fun a i => D a (y i) / y i) = Matrix.diagonal fun i => (y i)⁻¹ := by
    ext a i
    by_cases h : a = i
    · subst h
      simp [hy]
    · simp [hy, h]
  rw [IsInfPlaceFinPlaceExistsPred4, this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero fun e => by simpa [e] using hy b b
end MatrixLinearNs2

theorem matrix_linear_le_of_val_lem_4 (D : Fin n → Derivation k Ω Ω) (y : Fin n → Ω) (hy : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (E : Subfield Ω) (hE : ∀ a, ∀ x ∈ E, D a x ∈ E) (h_submodule_mem_hyp_62 : ∀ b, y b ∈ E) (S₀ : Set Ω) (hS : S₀.Finite) (hSE : S₀ ⊆ E) (N : ℕ) :
    ∃ U : Finset (Fin n → Ω), (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring Ω, (∀ b, y b ∈ O) →
      ∀ β ∈ S₀, β ≠ 0 → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1 ∨ u i = β) ∧ 1 ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ∧
        ∀ l : List (Fin n), l.length ≤ N →
          (∀ g ∈ S₀, g ∈ O → O.valuation (deriv_sum_eq_of_coeff_lem D l g) ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ^ (2 * l.length)) ∧
          O.valuation (deriv_sum_eq_of_coeff_lem D l β) ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 D u) ^ (2 * l.length) * O.valuation β := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = MatrixLinearNs2.core_arithmetic_eq_of_matrix_lem_476 D (S₀ ∪ Set.range y) := ⟨_, rfl⟩
  have hfin : ∀ a, (L a).Finite ∧ L a ⊆ E := hL ▸ MatrixLinearNs2.matrix_linear_subset_lem_20 hE (hS.union (Set.finite_range y))
    (Set.union_subset hSE (Set.range_subset_iff.2 h_submodule_mem_hyp_62))
  have hmono : Monotone L := hL ▸ monotone_nat_of_le_succ fun a => Set.subset_union_left
  have h_le_hyp_4022 : MatrixLinearNs2.mvpoly_poly_coeff_ne_zero_lem (S₀ ∪ Set.range y) ⊆ L 0 := by rw [hL]; exact subset_rfl
  have val_fld_5668 : ∀ a, MatrixLinearNs2.mvpoly_poly_coeff_ne_zero_lem (Set.image2 (fun u' u => IsInfPlaceFinPlaceExistsPred4 D u' / IsInfPlaceFinPlaceExistsPred4 D u) {u | ∀ i, u i ∈ L a} {u | ∀ i, u i ∈ L a}) ⊆
      L (a + 1) := fun a => by rw [hL]; exact Set.subset_union_right
  have hf : ∀ a, {u : Fin n → Ω | ∀ i, u i ∈ L a}.Finite := fun a => Set.Finite.pi' fun _ => (hfin a).1
  refine ⟨(hf N).toFinset.filter fun u => IsInfPlaceFinPlaceExistsPred4 D u ≠ 0, fun u hu => ?_, fun O h_mem_hyp_2612 β hβ h0 => ?_⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hu
    exact ⟨hu.2, fun i => (hfin N).2 (hu.1 i)⟩
  choose y' core_arithmetic_le_lem_1694 y2 h_val_hyp_172 using fun b => MatrixLinearNs2.val_exists_lem_84 O (T := S₀ ∪ Set.range y) (Or.inr ⟨b, rfl⟩) (h_mem_hyp_2612 b)
  have hy' : ∀ a b, D a (y' b) = if a = b then 1 else 0 := fun a b => by
    rcases h_val_hyp_172 b with e | e <;> simp [e, hy]
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set Ω, ∀ a x, x ∈ T a ↔ x ∈ L a ∧ (O.valuation x = 1 ∨ x = β) :=
    ⟨fun a => {x | _}, fun _ _ => Iff.rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Subring Ω, ∀ a, R a = Subring.closure {x | x ∈ L a ∧ O.valuation x = 1} := ⟨_, fun _ => rfl⟩
  have h_le_hyp_14146 : Monotone R := fun a b h => by
    rw [hR, hR]
    exact Subring.closure_mono fun x hx => ⟨hmono h hx.1, hx.2⟩
  have h_step_hyp_18912 : ∀ a, R a ≤ O.toSubring := fun a => by
    rw [hR]
    exact Subring.closure_le.2 fun x hx => (O.valuation_le_one_iff x).1 hx.2.le
  have hgen : ∀ a, ∀ x ∈ L a, O.valuation x = 1 → x ∈ R a := fun a x h1 h2 => by
    rw [hR]
    exact Subring.subset_closure ⟨h1, h2⟩
  have core_arithmetic_prop_lem_2620 : ∀ a T', MatrixLinearNs2.mvpoly_poly_coeff_ne_zero_lem T' ⊆ L a → ∀ x ∈ T', x ∈ O → x ∈ R a := fun a T' h x h1 h2 => by
    obtain ⟨x', p1, p2, rfl | rfl⟩ := MatrixLinearNs2.val_exists_lem_84 O h1 h2
    · exact hgen a _ (h p1) p2
    · simpa using sub_mem (hgen a _ (h p1) p2) (R a).one_mem
  have hyL : ∀ a b, y' b ∈ L a := fun a b => hmono (Nat.zero_le a) (h_le_hyp_4022 (core_arithmetic_le_lem_1694 b))
  have hyT : ∀ a b, y' b ∈ T a := fun a b => (hT _ _).2 ⟨hyL a b, Or.inl (y2 b)⟩
  choose u u1 core_arithmetic_eq_lem_20322 using fun a => Set.exists_max_image {u : Fin n → Ω | ∀ i, u i ∈ T a} (fun u => O.valuation (IsInfPlaceFinPlaceExistsPred4 D u))
    ((hf a).subset fun u hu i => ((hT _ _).1 (hu i)).1) ⟨y', hyT a⟩
  have u0 : ∀ a, IsInfPlaceFinPlaceExistsPred4 D (u a) ≠ 0 := fun a e => by
    have := core_arithmetic_eq_lem_20322 a y' (hyT a)
    rw [e, map_zero, le_zero_iff, map_eq_zero] at this
    exact MatrixLinearNs2.matrix_linear_ne_zero_lem_360 hy' this
  have hst := fun a => matrix_linear_mem_lem_2240 D y' (u a) hy' (u0 a) (R (a + 1)) (T a)
    (fun b => ⟨hyT a b, hgen _ _ (hyL _ b) (y2 b)⟩) fun g hg i => by
      have h1 : ∀ j, Function.update (u a) i g j ∈ T a := fun j => by
        by_cases e : j = i
        · subst e
          rwa [Function.update_self]
        · rw [Function.update_of_ne e]
          exact u1 a j
      exact core_arithmetic_prop_lem_2620 _ _ (val_fld_5668 a) _ ⟨_, fun j => ((hT _ _).1 (h1 j)).1, _, fun j => ((hT _ _).1 (u1 a j)).1, rfl⟩
        ((MatrixLinearNs2.val_iff_lem_244 O (u0 a)).1 (core_arithmetic_eq_lem_20322 a _ h1))
  have hρ : 1 ≤ O.valuation (IsInfPlaceFinPlaceExistsPred4 D (u N)) := by
    have := (MatrixLinearNs2.val_iff_lem_244 (x := 1) O (u0 N)).2 (by rw [one_div]; exact h_step_hyp_18912 _ (hst N).1)
    rwa [map_one] at this
  refine ⟨u N, ?_, fun i => ((hT _ _).1 (u1 N i)).2, hρ, fun l hl => ?_⟩
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun i => ((hT _ _).1 (u1 N i)).1, u0 N⟩
  refine (val_le_of_mono_lem D O R (fun a => IsInfPlaceFinPlaceExistsPred4 D (u a)) β _ N hρ h_le_hyp_14146 h_step_hyp_18912 (fun a ha => ⟨u0 a, (hst a).1,
    core_arithmetic_eq_lem_20322 N _ fun i => (hT _ _).2 ⟨hmono ha.le ((hT _ _).1 (u1 a i)).1, ((hT _ _).1 (u1 a i)).2⟩, fun g hg b => ?_⟩) h0
    (fun a _ b => (hst a).2 β ((hT _ _).2 ⟨hmono (Nat.zero_le a) (h_le_hyp_4022 (Or.inl (Or.inl hβ))), Or.inr rfl⟩) b) l hl).imp_left
    fun h' g hg h => h' g (core_arithmetic_prop_lem_2620 0 _ h_le_hyp_4022 g (Or.inl hg) h)
  have mvpoly_poly_ideal_exists_lem_42 : Subring.closure {x | x ∈ L a ∧ O.valuation x = 1} ≤ R (a + 1) := hR a ▸ h_le_hyp_14146 (Nat.le_succ a)
  rw [hR] at hg
  induction hg using Subring.closure_induction with
  | mem x hx =>
    have hx0 : x ≠ 0 := fun e => by simpa [e] using hx.2
    have := mul_mem ((hst a).2 x ((hT _ _).2 ⟨hx.1, Or.inl hx.2⟩) b) (mvpoly_poly_ideal_exists_lem_42 (Subring.subset_closure hx))
    rwa [mul_assoc, div_mul_cancel₀ _ hx0] at this
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | one => rw [Derivation.map_one_eq_zero, mul_zero]; exact zero_mem _
  | add x z _ _ h1 h2 => rw [map_add, mul_add]; exact add_mem h1 h2
  | neg x _ h1 => rw [map_neg, mul_neg]; exact neg_mem h1
  | mul x z hx hz h1 h2 =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm, mul_left_comm _ z]
    exact add_mem (mul_mem (mvpoly_poly_ideal_exists_lem_42 hx) h2) (mul_mem (mvpoly_poly_ideal_exists_lem_42 hz) h1)

end

end
end ArtinGaloisNs3042
