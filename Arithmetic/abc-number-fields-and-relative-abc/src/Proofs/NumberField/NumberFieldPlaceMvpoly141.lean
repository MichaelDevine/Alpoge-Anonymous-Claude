import Proofs.NumberField.NumberFieldMvpolyFinrank129
import Proofs.NumberField.NumberFieldPlaceMvpoly147
import Proofs.NumberField.NumberFieldFinrankRingHomLe3

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

def numberFieldLogDef_15 (F : Type) [Field F] [NumberField F] : ℝ := Real.log (3 * finrankExpDef F)

def auxDef_10380 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F

def aux_sym_8792 {F : Type} [Field F] [NumberField F] {r : ℕ} (j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (z : auxDef_13814 r → 𝓞 F) : 𝓞 F :=
  eval ![z (.inl 0), z (.inl 1)] (mvpolyAevalDef_6 j G)

def numberFieldFinrankLogDef_63 : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ numberFieldFinrankLogDef_102 F ∧ 2 ≤
    finrankExpDef F ∧
  numberFieldLogDef_15 F ≤ 2 * auxDef_10380 F ∧ 1 ≤ auxDef_10380 F ∧
  ∀ q : ℕ, Real.log (2 * (finrank ℚ F + q + 1)) ≤
      (1 + Real.log (finrank ℚ F)) * (2 + Real.log (q + 1))

def AuxNs1995 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 → y ≠ 0 →
  0 ≤ aux_sym_4393 x ∧ aux_sym_4393 x ≤ aux_sym_2211 x ∧ aux_sym_4393 (x * y) = aux_sym_4393 x + aux_sym_4393 y ∧
  (∀ k : ℕ, aux_sym_4393 (x ^ k) = k * aux_sym_4393 x) ∧
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * aux_sym_4393 x

def AuxNs2471 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (H : ℝ), 2 ≤ r → 0 ≤ H →
  Real.log (2 * (finrank ℚ F + q + 1)) ≤ numberFieldFinrankLogDef_23 q r F H

def AuxNs4798 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b : 𝓞 F), b ≠ 0 →
  ∃ a₁ b₁ : 𝓞 F, b₁ ≠ 0 ∧ a₁ * b = b₁ * a ∧
    (∀ w : InfinitePlace F, finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b)) ≤
        max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * finrankExpDef F * Real.exp (aux_sym_4157.ht ((a : F) / b))) ∧
    Real.log (Ideal.absNorm (Ideal.span {a₁, b₁}) : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F

def numberFieldDef_192 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ β ζ s₀ : 𝓞 F, ζ * β = s₀ ∧ s₀ ≠ 0 ∧ aux_sym_2211 s₀ ≤ 2 * numberFieldLogDef_15 F ∧
    r * aux_sym_2211 β ≤ aux_sym_2211 y - aux_sym_4393 y + r * numberFieldLogDef_15 F ∧ aux_sym_2211 (y * ζ ^ r) ≤ aux_sym_4393 y + 2 * r * numberFieldLogDef_15 F

def AuxNs2699 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y :
    𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n₀ y' : 𝓞 F), n₀ ≠ 0 ∧ (∀ j, u j ≠ 0) ∧ n₀ * y =
      (∏ j, u j ^ ex r j) * y' ∧
    aux_sym_2211 n₀ ≤ (r ^ 4 + 1) * numberFieldLogDef_15 F ∧ aux_sym_2211 y' ≤ aux_sym_2211 y + (r ^ 4 + 1) * numberFieldLogDef_15 F ∧
    (∀ j, aux_sym_2211 (u j) ≤ aux_sym_4393 y + numberFieldLogDef_15 F) ∧ aux_sym_2211 (∏ j, u j ^ (ex r j - 1)) ≤
        aux_sym_4393 y + r ^ 4 * numberFieldLogDef_15 F ∧
    (1 - 2 / (r : ℝ)) * aux_sym_4393 y - aux_sym_5167.F.numberFieldIdealLogDef_5 (Ideal.span {y}) / finrank ℚ F ≤
      aux_sym_4393 (∏ j, u j ^ (ex r j - 1)) ∧
    ∀ (w : InfinitePlace F) j, 1 ≤ w (u j : F)

def AuxNs936 : Prop := ∀ (F : Type) [Field F] [NumberField F] (β ζ s₀ φ : 𝓞 F), ζ * β =
    s₀ → φ ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (φ : F)) → ∃ ζ' ρ' : 𝓞 F, ζ' * β + ρ' * φ = s₀ ∧
    aux_sym_2211 ζ' ≤ aux_sym_2211 φ + numberFieldLogDef_15 F ∧ aux_sym_2211 ρ' ≤ aux_sym_2211 β + aux_sym_2211 s₀ + numberFieldLogDef_15 F

def AuxNs4715 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), x ≠ 0 →
  (∀ w : InfinitePlace F, 1 ≤ w (x : F)) →
  Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F →
  ∃ s' t' M : 𝓞 F, s' * x + t' * y = M ∧ M ≠ 0 ∧ aux_sym_2211 M ≤ 2 * numberFieldLogDef_15 F ∧ aux_sym_2211 t' ≤ aux_sym_2211 x + numberFieldLogDef_15 F ∧
    aux_sym_2211 s' ≤ aux_sym_2211 y + 3 * numberFieldLogDef_15 F

def numberFieldPlaceMvpolyDef_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ)
  (a b : 𝓞 F), G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) → b ≠ 0 →
  eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4157.ht ((a : F) / b) →
  ∃ (j : ℕ) (x y : 𝓞 F), j ≤ finrank ℚ F + q ∧ (x - j * y) * b = y * a ∧ y ≠ 0 ∧
    eval ![0, 1] (mvpolyAevalDef_6 j G) ≠ 0 ∧ eval ![x, y] (mvpolyAevalDef_6 j G) ≠ 0 ∧
    (∀ w : InfinitePlace F, 1 ≤ w (x : F) ∧
      aux_sym_4157.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (x : F))) ∧
    aux_sym_2211 x ≤ aux_sym_4157.ht ((a : F) / b) + numberFieldLogDef_15 F + Real.log (finrank ℚ F + q + 1) ∧
    aux_sym_2211 y ≤ aux_sym_4157.ht ((a : F) / b) + numberFieldLogDef_15 F ∧
    Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F ∧
    aux_sym_2211 (eval ![x, y] (mvpolyAevalDef_6 j G)) ≤ H + Real.log (q + 1) + q *
             (aux_sym_4157.ht ((a : F) / b) + numberFieldLogDef_15 F) ∧
    aux_sym_5167.F.numberFieldIdealLogDef_5 (Ideal.span {eval ![x, y] (mvpolyAevalDef_6 j G)}) / finrank ℚ F ≤
        numberFieldMvpolyFinrankDef_55 q G a b + numberFieldLogDef_15 F ∧
    ∀ i, aux_sym_2211 ((mvpolyAevalDef_6 j G).coeff i) ≤ H + q * Real.log
        (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)

structure AuxNs5907 {F : Type} [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
    (H h N : ℝ)
    (j : ℕ) (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F) : Prop where
  rel : ∀ i, eval z (mvpolyDef_215 r K (mvpolyAevalDef_6 j G) s₀ n₀ M i) = 0
  shift : j ≤ finrank ℚ F + q
  lead : eval ![0, 1] (mvpolyAevalDef_6 j G) ≠ 0
  aux_sym_6685 : aux_sym_8792 j G z ≠ 0
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ z (.inl 0) ≠ 0 ∧ z (.inl 7) ≠ 0
  coeff : ∀ i, aux_sym_2211 ((mvpolyAevalDef_6 j G).coeff i) ≤
      H + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)
  const : aux_sym_2211 s₀ ≤ 2 * numberFieldLogDef_15 F ∧ aux_sym_2211 n₀ ≤ (r ^ 4 + 1) * numberFieldLogDef_15 F ∧ aux_sym_2211 M ≤ 2 * numberFieldLogDef_15 F
  value : aux_sym_2211 (aux_sym_8792 j G z) ≤ H + Real.log (q + 1) + q * (h + numberFieldLogDef_15 F)
  point : aux_sym_2211 (z (.inl 0)) ≤ h + numberFieldLogDef_15 F + Real.log (finrank ℚ F + q + 1) ∧ aux_sym_2211 (z (.inl 1)) ≤
      h + numberFieldLogDef_15 F ∧
    h - Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4393 (z (.inl 0))
  unit : r * aux_sym_2211 (z (.inl 2)) ≤ aux_sym_2211 (aux_sym_8792 j G z) - aux_sym_4393 (aux_sym_8792 j G z) + r * numberFieldLogDef_15 F ∧
    aux_sym_2211 (z (.inl 3)) ≤ aux_sym_4393 (aux_sym_8792 j G z) + 2 * r * numberFieldLogDef_15 F
  aux_sym_5421 : K * aux_sym_4393 (z (.inl 0)) + ((1 - 2 / (r : ℝ)) * aux_sym_4393
      (aux_sym_8792 j G z) - N - numberFieldLogDef_15 F) ≤
    aux_sym_4393 (z (.inl 7))
  fld_2701 : aux_sym_2211 (z (.inl 7)) ≤ K * aux_sym_2211 (z (.inl 0)) + aux_sym_4393
      (aux_sym_8792 j G z) + r ^ 4 * numberFieldLogDef_15 F
  sizes : aux_sym_2211 (z (.inl 4)) ≤ aux_sym_2211 (z (.inl 7)) + numberFieldLogDef_15 F ∧ aux_sym_2211 (z (.inl 5)) ≤
      aux_sym_2211 (z (.inl 2)) + 3 * numberFieldLogDef_15 F ∧
    aux_sym_2211 (z (.inl 6)) ≤ aux_sym_2211 (aux_sym_8792 j G z) + (r ^ 4 + 1) * numberFieldLogDef_15 F ∧
    aux_sym_2211 (z (.inl 8)) ≤ aux_sym_2211 (z (.inl 1)) + 3 * numberFieldLogDef_15 F ∧ aux_sym_2211 (z (.inl 9)) ≤
             aux_sym_2211 (z (.inl 0)) + numberFieldLogDef_15 F ∧
    ∀ i, aux_sym_2211 (z (.inr i)) ≤ aux_sym_4393 (aux_sym_8792 j G z) + numberFieldLogDef_15 F

def numberFieldMvpolyFinrankDef_117 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H : ℝ) (a b : 𝓞 F), 2 ≤ r → G.IsHomogeneous q → 0 ≤ H →
      (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
  b ≠ 0 → eval ![a, b] G ≠ 0 → Real.log (2 * (finrank ℚ F + q + 1)) ≤ aux_sym_4157.ht ((a : F) / b) →
  ∃ (j : ℕ) (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F),
    AuxNs5907 q r K G H (aux_sym_4157.ht ((a : F) / b)) (numberFieldMvpolyFinrankDef_55 q G a b) j z s₀ n₀ M

def numberFieldMvpolyDef_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F))
  (H h N : ℝ) (j : ℕ) (z : auxDef_13814 r → 𝓞 F) (s₀ n₀ M : 𝓞 F), 2 ≤ r → 0 ≤ H →
      numberFieldFinrankLogDef_23 q r F H ≤ h →
  AuxNs5907 q r K G H h N j z s₀ n₀ M →
  MvpolyCoeffEvalStruct q r K (mvpolyAevalDef_6 j G) h N (aux_sym_4393 (aux_sym_8792 j G z)) (numberFieldFinrankLogDef_23 q r F H) z s₀ n₀ M

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open aux_sym_5167.aux_sym_10058

theorem aux_lem_24658 (hE : AuxNs2471) (hR : numberFieldMvpolyFinrankDef_117) (hF : numberFieldMvpolyDef_11) :
    numberFieldMvpolyExpDef := by
  intro F _ _ q r K G H a b hr hG hH hc hb aux_sym_6589 hh
  obtain ⟨j, z, s₀, n₀, M, hz⟩ := hR F q r K G H a b hr hG hH hc hb aux_sym_6589 ((hE F q r H hr hH).trans hh)
  exact ⟨j, _, z, s₀, n₀, M, hF F q r K G H _ _ j z s₀ n₀ M hr hH hh hz⟩

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_10058

private lemma exp_lt_lem_2 : (6 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith

private lemma log_lt_lem_16 : Real.log 6 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_lt_lem_2

private lemma log_lt_lem_15 : Real.log 4 < 2 :=
  (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith [exp_lt_lem_2])

private lemma aux_le_lem_3728 (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma aux_le_lem_9731 (F : Type) [Field F] [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  unfold numberFieldFinrankLogDef_102
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

private lemma finrank_log_eq_of_number_field_lem_2 (F : Type) [Field F] [NumberField F] :
    numberFieldLogDef_15 F = Real.log 6 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by linarith [aux_le_lem_3728 F]
  unfold numberFieldLogDef_15 finrankExpDef
  have e : (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (numberFieldFinrankLogDef_102 F) := by ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; ring

theorem aux_lem_19497 : numberFieldFinrankLogDef_63 := by
  intro F _ _
  have hd := aux_le_lem_3728 F
  have hL := aux_le_lem_9731 F
  have h_step_40286 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have aux_sym_8200 : 0 ≤ Real.log (finrank ℚ F) * numberFieldFinrankLogDef_102 F := mul_nonneg h_step_40286 hL
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · unfold finrankExpDef
    have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hL
    nlinarith
  · rw [finrank_log_eq_of_number_field_lem_2]
    unfold auxDef_10380
    nlinarith [log_lt_lem_16]
  · unfold auxDef_10380
    nlinarith
  · intro q
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have aux_sym_1386 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hle : 2 * ((finrank ℚ F : ℝ) + q + 1) ≤ 4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1) := by
      nlinarith
    have hpos : (0 : ℝ) < 2 * ((finrank ℚ F : ℝ) + q + 1) := by linarith
    calc Real.log (2 * ((finrank ℚ F : ℝ) + q + 1))
        ≤ Real.log (4 * (finrank ℚ F : ℝ) * ((q : ℝ) + 1)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (finrank ℚ F) + Real.log ((q : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) aux_sym_1386.ne', Real.log_mul (by norm_num) (by linarith)]
      _ ≤ (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) := by
        nlinarith [log_lt_lem_15, mul_nonneg h_step_40286 hlq]

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs1995

variable {F : Type} [Field F] [NumberField F]

theorem norm_log_eq_lem_8 (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 := aux_sym_5167.F.NumberFieldFinrankNs4.aux_le_lem_6866 x hx
  unfold aux_sym_5167.aux_sym_17
  rw [max_eq_right h1]

theorem finrank_norm_eq_lem (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = finrank ℚ F * aux_sym_4393 x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393
  rw [norm_log_eq_lem_8 x hx, mul_div_cancel₀ _ hd.ne']

theorem aux_eq_lem_4688 (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_4393 x = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| / finrank ℚ F := by
  unfold aux_sym_4393
  rw [norm_log_eq_lem_8 x hx]

end AuxNs1995

open AuxNs1995 in
theorem aux_lem_3630 : AuxNs1995 := by
  intro F _ _ x y hx hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  obtain ⟨hlo, hhi⟩ := (aux_sym_5167.F.aux_lem_7820 F x y).2.2.2.2.2.1 hx
  refine ⟨?_, ?_, ?_, ?_, finrank_norm_eq_lem x hx⟩
  · rw [aux_eq_lem_4688 x hx]
    exact div_nonneg hlo hd.le
  · rw [aux_eq_lem_4688 x hx, div_le_iff₀ hd, mul_comm]
    exact hhi
  · rw [aux_eq_lem_4688 x hx, aux_eq_lem_4688 y hy, aux_eq_lem_4688 (x * y) (mul_ne_zero hx hy), ← add_div,
        map_mul,
      Int.cast_mul, abs_mul, Real.log_mul]
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hy))
  · intro k
    rw [aux_eq_lem_4688 x hx, aux_eq_lem_4688 (x ^ k) (pow_ne_zero k hx), map_pow, Int.cast_pow, abs_pow,
        Real.log_pow,
      mul_div_assoc]

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_10058

namespace AuxNs2471

private lemma log_le_lem_565 (q r : ℕ) (hr : 2 ≤ r) :
    2 + Real.log ((q : ℝ) + 1) ≤ 100 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have aux_sym_5417 : Real.log ((q : ℝ) + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) + r := by linarith
  have h5 : (q : ℝ) + r ≤ ((q : ℝ) + r) ^ 5 := by
    calc (q : ℝ) + r = ((q : ℝ) + r) ^ 1 := (pow_one _).symm
      _ ≤ ((q : ℝ) + r) ^ 5 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith

end AuxNs2471

theorem aux_lem_10773 (hC : numberFieldFinrankLogDef_63) : AuxNs2471 := by
  intro F _ _ q r H hr hH
  obtain ⟨hD, -, -, hE, aux_sym_5417⟩ := hC F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_step_42921 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_nonneg hd]
  have hq : 0 ≤ 2 + Real.log ((q : ℝ) + 1) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤
        q + 1 by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)])]
  have hB := AuxNs2471.log_le_lem_565 q r hr
  have aux_sym_6716 : (1 + Real.log (finrank ℚ F)) * (2 + Real.log ((q : ℝ) + 1)) ≤
      auxDef_10380 F * (2 + Real.log ((q : ℝ) + 1)) := by
    unfold auxDef_10380
    apply mul_le_mul_of_nonneg_right _ hq
    nlinarith
  have aux_sym_7381 : auxDef_10380 F * (2 + Real.log ((q : ℝ) + 1)) ≤
      auxDef_10380 F * (100 * ((q : ℝ) + r) ^ 5) :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  have hP : 0 ≤ 100 * ((q : ℝ) + r) ^ 5 := by positivity
  have step3 : auxDef_10380 F * (100 * ((q : ℝ) + r) ^ 5) ≤ numberFieldFinrankLogDef_23 q r F H := by
    unfold numberFieldFinrankLogDef_23
    rw [show (1 + Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F) = auxDef_10380 F from rfl]
    nlinarith
  exact (aux_sym_5417 q).trans (aux_sym_6716.trans (aux_sym_7381.trans step3))

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs936
variable {F : Type} [Field F] [NumberField F]

theorem le_of_place_lem_115 (x : F) (w : InfinitePlace F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  have h2 : ‖w.embedding x‖ ≤ ‖canonicalEmbedding F x‖ := by simpa using h
  exact h2

theorem le_of_place_lem_37 (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have e : (canonicalEmbedding F x) φ = φ x := by simp
  rw [e]
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem le_of_place_lem_124 {x : 𝓞 F} {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ C * K) : aux_sym_2211 x ≤ Real.log C + Real.log K := by
  unfold aux_sym_2211
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by nlinarith) (le_of_place_lem_37 _ (by positivity) h))

theorem log_le_lem_210 (hμ : 2 ≤ finrankExpDef F) : Real.log (finrankExpDef F) ≤ numberFieldLogDef_15 F :=
  Real.log_le_log (by linarith) (by linarith)

omit [NumberField F] in
theorem eq_of_place_lem_25 (w : InfinitePlace F) (x y : F) : w (x * y) = w x * w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_mul, norm_mul]

theorem le_of_place_lem_71 (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    ← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

end AuxNs936

open AuxNs936 in
theorem aux_lem_1810 (hR : numberFieldPlaceDef_8) (hC : numberFieldFinrankLogDef_63) : AuxNs936 := by
  intro F _ _ β ζ s₀ φ hζ hφ hw
  obtain ⟨c, hc⟩ := hR F ζ φ hφ
  have hμ : 2 ≤ finrankExpDef F := (hC F).2.1
  have aux_sym_5417 := log_le_lem_210 hμ
  refine ⟨ζ - c * φ, c * β, by rw [← hζ]; ring, ?_, ?_⟩
  · have h := le_of_place_lem_124 (x := ζ - c * φ) (by linarith)
        (le_max_left 1 (house (φ : F))) fun w =>
      (hc w).trans (mul_le_mul_of_nonneg_left ((le_of_place_lem_115 _ w).trans (le_max_right _ _))
          (by linarith))
    have e : aux_sym_2211 φ = Real.log (max 1 (house (φ : F))) := rfl
    linarith
  · have hM : ∀ w : InfinitePlace F, w ((c * β : 𝓞 F) : F) ≤
        (3 * finrankExpDef F) * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) := by
      intro w
      have h1 := hw w
      have hs := (le_of_place_lem_115 (s₀ : F) w).trans (le_max_right 1 _)
      have hb := (le_of_place_lem_115 (β : F) w).trans (le_max_right 1 _)
      have hs1 := le_max_left 1 (house (s₀ : F))
      have hb1 := le_max_left 1 (house (β : F))
      have hrel : ((c * β : 𝓞 F) : F) * φ = (s₀ : F) - ((ζ - c * φ : 𝓞 F) : F) * β := by
        rw [← hζ]; push_cast; ring
      have aux_sym_8200 := eq_of_place_lem_25 w ((c * β : 𝓞 F) : F) (φ : F)
      rw [hrel] at aux_sym_8200
      have hsub := le_of_place_lem_71 w (s₀ : F) (((ζ - c * φ : 𝓞 F) : F) * β)
      rw [eq_of_place_lem_25] at hsub
      have hr := hc w
      have h_step_45916 : 0 ≤ w (β : F) := by positivity
      have hs0 : 0 ≤ w (s₀ : F) := by positivity
      have h_step_22640 : 0 ≤ w ((c * β : 𝓞 F) : F) := by positivity
      have h_step_1004 : 0 ≤ w (φ : F) := by positivity
      have key : w ((c * β : 𝓞 F) : F) * w (φ : F) ≤
          w (φ : F) * (w (s₀ : F) + finrankExpDef F * w (β : F)) := by
        nlinarith [mul_le_mul_of_nonneg_right hr h_step_45916]
      have aux_sym_4295 : w ((c * β : 𝓞 F) : F) ≤ w (s₀ : F) + finrankExpDef F * w (β : F) := by
        nlinarith
      have m1 : max 1 (house (s₀ : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_right (by positivity) hb1
      have aux_sym_1112 : max 1 (house (β : F)) ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) :=
        le_mul_of_one_le_left (by positivity) hs1
      have aux_sym_9946 : finrankExpDef F * w (β : F) ≤
          finrankExpDef F * (max 1 (house (s₀ : F)) * max 1 (house (β : F))) :=
        mul_le_mul_of_nonneg_left (hb.trans aux_sym_1112) (by linarith)
      have aux_sym_3185 : 1 ≤ max 1 (house (s₀ : F)) * max 1 (house (β : F)) := hs1.trans m1
      nlinarith
    have h := le_of_place_lem_124 (by linarith)
        (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)) hM
    have e0 : Real.log (max 1 (house (s₀ : F)) * max 1 (house (β : F))) =
        Real.log (max 1 (house (s₀ : F))) + Real.log (max 1 (house (β : F))) :=
      Real.log_mul (by positivity) (by positivity)
    have e1 : aux_sym_2211 β = Real.log (max 1 (house (β : F))) := rfl
    have e2 : aux_sym_2211 s₀ = Real.log (max 1 (house (s₀ : F))) := rfl
    have aux_sym_7858 : numberFieldLogDef_15 F = Real.log (3 * finrankExpDef F) := rfl
    linarith

end aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29

end
