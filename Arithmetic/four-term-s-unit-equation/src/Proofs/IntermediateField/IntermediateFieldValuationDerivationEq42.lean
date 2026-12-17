import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs1684

theorem aux_eq_lem_2280 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_sym_5763 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') (ho : aux_sym_9748 γ = aux_sym_9748 γ') :
    γ = γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', hl, ho]

theorem aux_sym_85 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') :
    γ ≤ γ' ↔ aux_sym_9748 γ' ≤ aux_sym_9748 γ := by
  have e : γ ≤ γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) ≤ toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem eq_zero_of_derivation_lem_114 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (g : F) (h : ∀ d, 0 ≤ aux_sym_9748 (S.w d g)) (d : S.Dir) :
    aux_sym_9748 (S.w d g) = 0 := by
  by_contra aux_sym_8036
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm aux_sym_8036)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem alg_hom_eq_lem_94 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact aux_sym_5763 (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.aux_sym_4058])

theorem lt_of_derivation_lem_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, alg_hom_eq_lem_94 S d, ← e]
  exact_mod_cast S.small

theorem eq_of_derivation_lem_341 (h_step_24630 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : aux_sym_9970 D a) (d : S.Dir) (q : Fin 3 × Bool) :
    aux_sym_9970 D (aux_sym_78 a ζ q) ∧ (aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ q) →
      aux_sym_5675 D (S.w d) (S.δ d) a ζ = aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a ζ q) ∧
      aux_sym_261 D (S.w d) (S.δ d) a ζ = auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a ζ q) ∧
      ∀ q', aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ q') → q'.1 = q.1) :=
  h_step_24630 K F D (S.w d) (S.δ d) a ζ (lt_of_derivation_lem_26 S d) (S.ap d) hz hs q

theorem ne_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (aux_sym_5944 : auxDef_71 D w δ b X)
    (hF : ¬ aux_sym_142 D w δ b X) : aux_sym_5 w b ≠ aux_sym_43 w b ^ 8 ∧ w (aux_sym_2142 D δ b) ≠ X :=
  ⟨fun h => hF ⟨aux_sym_5944, Or.inl h⟩, fun h => hF ⟨aux_sym_5944, Or.inr h⟩⟩

def derivationDef_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (aux_sym_68 D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def derivationDef_66 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (aux_sym_68 D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem aux_lem_13786 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : aux_sym_2658 D w δ c = X ^ 2)
    (hA : (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2) (hnb : aux_sym_5 w c < aux_sym w c ^ 8)
    (hE : w (aux_sym_2142 D δ c) ^ 2 < X ^ 2) : aux_sym_7 D w c = X ^ 2 := by
  unfold aux_sym_2658 at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : aux_sym_7 D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (aux_sym_7 D w c) (X ^ 2) with hlt | aux_sym_1561
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle aux_sym_1561

theorem aux_lt_lem_1013 {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem eq_of_valuation_derivation_lem_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : aux_sym_2658 D w δ c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2) :
    auxDef_5415 D w δ c = aux_sym_6 D w c * aux_sym_2 D w c := by
  simp only [auxDef_5415, hd, ↓reduceIte]

namespace AuxNs2542

theorem lt_of_valuation_lem_48 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push_neg at h
    have h_step_21241 : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_step_21241, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer :=
    add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have h_step_21241 : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at h_step_21241
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_step_21241

theorem of_derivation_lem_225 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h_step_15702 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_181 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (aux_sym_9300 : AuxNs297)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [of_derivation_lem_225 D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((aux_sym_9300 K F w δ h2 hap).2 B (lt_of_valuation_lem_48 w B h2 hw)) _)

theorem eq_of_derivation_lem_96 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem le_of_valuation_lem_202 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem le_of_valuation_lem_61 {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have h_step_21241 : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, h_step_21241, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem le_of_valuation_derivation_lem_341 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (aux_sym_3 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (aux_sym_3 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h_step_10505 := eq_of_derivation_lem_96 D (c 2) (c 3) h2 h3
  have aux_sym_3338 := eq_of_derivation_lem_96 D (c 1) (c 3) h1 h3
  have dA := eq_of_derivation_lem_96 D (c 0) (c 1) h0 h1
  have eB := le_of_valuation_lem_202 w δ hap (c 2) (c 3) h2 h3
  have aux_sym_8738 := le_of_valuation_lem_202 w δ hap (c 1) (c 3) h1 h3
  have eA := le_of_valuation_lem_202 w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have aux_sym_2374 : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← h_step_10505]; field_simp
  have aux_sym_4528 : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← aux_sym_3338]; field_simp
  have aux_sym_2868 : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : aux_sym_3 D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold aux_sym_3 aux_sym_14 symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [aux_sym_2374, aux_sym_4528]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (le_of_valuation_lem_61 w _ _ _ _ _ eB aux_sym_8738) _
  · have e : aux_sym_3 D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold aux_sym_3 aux_sym_14 symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [aux_sym_2868, aux_sym_4528]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (le_of_valuation_lem_61 w _ _ _ _ _ eA aux_sym_8738) _

theorem aux_le_lem_9588 {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem eq_of_derivation_lem_534 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = aux_sym_68 D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, aux_sym_68]
  simp only [smul_eq_mul]
  field_simp [aux_sym_8036 i, aux_sym_8036 j]

theorem le_of_valuation_derivation_lem_388 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (aux_sym_2099 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (aux_sym_3 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (aux_sym_3 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (hc : ∀ k, w (c k) = aux_sym_4 w c) (hnb : aux_sym_5 w c < 1)
    (hla : w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) :
    (aux_sym_2 D w c * aux_sym_6281 D w δ c 0) ^ 2 ≤
      max (max (w (aux_sym_2142 D δ c) ^ 2) (aux_sym_7 D w c)) ((w 2 * aux_sym_2 D w c ^ 2) ^ 2) := by
  have aux_sym_8036 := hs.ne
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have h_step_16365 : ∀ n : ℕ, 0 < aux_sym_4 w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n aux_sym_6804)
  have hem : aux_sym w c = 1 := by rw [aux_sym, hc 0, hc 1, max_self, div_self aux_sym_6804]
  have hsup : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    intro i j
    rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_47492 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (aux_sym_68 D c j i) / aux_sym_4 w c ^ 2 := by
    intro i j
    rw [eq_of_derivation_lem_534 D c aux_sym_8036, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : aux_sym_68 D c 3 1 = -aux_sym_68 D c 1 3 := by simp only [aux_sym_68]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = aux_sym_2 D w c := by
    rw [h_step_47492, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 aux_sym_6804)]
  have h_step_33835 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ aux_sym_2 D w c := by
    rw [h_step_47492, div_le_iff₀ (h_step_16365 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self aux_sym_6804]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self aux_sym_6804]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (aux_sym_8036 2) (aux_sym_8036 3)
  have aux_sym_989 : c 1 / c 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_9423 : aux_sym_246 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (aux_sym_8036 3))]
    unfold aux_sym_246
    congr 1
    linear_combination e
  have h_step_16647 : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h_step_28821 : w ((c 2 / c 3) ^ 8 - 1) = aux_sym_5 w c := by
    rw [← h_step_9423, map_div₀, map_pow, hc 3]; rfl
  have h_step_10953 : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply h_step_16647
    have h0 : aux_sym_246 c / c 3 ^ 8 = 0 := by rw [h_step_9423, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (aux_sym_8036 3))
  have hy := hsym _ _ hB0 aux_sym_989 h_step_10953 (h_step_28821 ▸ hnb)
  rw [hdb, h_step_28821] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * aux_sym_2 D w c := by rw [map_mul, hdb]
  have h_step_33460 : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have h_step_20143 : w (aux_sym_2142 D δ c) = aux_sym_2 D w c * w x := by
    have e : aux_sym_2142 D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [aux_sym_2142, h_step_9423, hx, ← h_step_9423]
      by_cases h_step_41701 : (2 : F) = 0
      · simp [h_step_41701]
      · field_simp [aux_sym_8036 1, aux_sym_8036 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, eq_of_derivation_lem_534 D c aux_sym_8036]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 aux_sym_6804), mul_one]
  have h_step_18870 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have h_step_18738 : w 4 ≤ w 2 := by
    rw [h_step_18870, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have h_step_10911 : w 4 ≤ 1 := h_step_18738.trans h2.le
  have h_step_31734 : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left h_step_10911 zero_le).trans (mul_one _).le
  have h_step_22516 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have h_step_11716 : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left h_step_22516 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * aux_sym_2 D w c) (max (w 2 * aux_sym_2 D w c) (aux_sym_5 w c * aux_sym_2 D w c))) := by
    rw [← hwy]
    refine le_trans h_step_33460 (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (aux_sym_5 w c)) ≤ max (w 2) (aux_sym_5 w c) :=
        max_le (le_max_of_le_left h_step_11716) (max_le (le_max_of_le_left h_step_18738) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ aux_sym_2 D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * aux_sym_2 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ aux_sym_2 D w c * aux_sym_5 w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = aux_sym_5 w c * aux_sym_2 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : aux_sym_6281 D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * aux_sym_2 D w c) := by
    have hm := (aux_sym_2099 c aux_sym_8036).1
    rw [aux_sym_6281, div_le_iff₀ (h_step_16365 3)]
    calc w (aux_sym_3 D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          aux_sym_4 w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le h_step_33835) zero_le)) zero_le
  have hmn' : aux_sym_6281 D w δ c 0 ≤
      max (w x) (max (w q * aux_sym_2 D w c) (max (w 2 * aux_sym_2 D w c) (aux_sym_5 w c * aux_sym_2 D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right h_step_31734 zero_le)))))
  have hpos : aux_sym_7 D w c = aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 / max (aux_sym_5 w c) (w 4) := by
    rw [aux_sym_7, hem]; simp only [one_pow, one_mul, mul_one]
  have h_step_53090 : aux_sym_5 w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr h_step_16647) (pow_ne_zero 8 aux_sym_6804)
  have h_step_39694 : 0 < max (aux_sym_5 w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr h_step_53090) (le_max_left _ _)
  have h_step_10829 : max (aux_sym_5 w c) (w 4) ≤ 1 := max_le hnb.le h_step_10911
  refine aux_le_lem_9588 hmn' ?_ ?_ ?_ ?_
  · rw [← h_step_20143]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with aux_sym_5010 | aux_sym_5010
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right aux_sym_5010 zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h_step_55426 : w (q + 2) = w q := w.map_add_eq_of_lt_left aux_sym_5010
      have hqb : aux_sym_5 w c = w q ^ 2 := by
        rw [← h_step_28821, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, h_step_55426, sq]
      have h4 : w 4 < aux_sym_5 w c := by rw [h_step_18870, hqb]; exact pow_lt_pow_left₀ aux_sym_5010 zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt aux_sym_5010).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ h_step_39694]
    calc _ ≤ (aux_sym_2 D w c * (aux_sym_5 w c * aux_sym_2 D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left h_step_10829 zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem le_of_valuation_lem_312 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem le_of_valuation_lem_358 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := le_of_valuation_lem_312 w δ h2 hap b (δ b) (by simp)
  have s2 := le_of_valuation_lem_312 w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have aux_sym_7098 := le_of_valuation_lem_312 w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have aux_sym_7858 : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have aux_sym_755 : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [aux_sym_755, e2, aux_sym_7858]
  exact aux_sym_7098

theorem le_of_valuation_derivation_lem_294 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (al b : F) (aux_sym_8854 : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = aux_sym_5663
    generalize D al = aux_sym_6133
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (le_of_valuation_lem_358 w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm]
  have h_step_2926 : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr aux_sym_8854)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr h_step_2926)]
  exact hE

theorem aux_le_lem_2962 {M L S aux_sym_6281 Y p2 t2 aux_sym_8421 t8 a x aux_sym_867 aux_sym_10768 : Γ}
    (hmn : aux_sym_6281 ≤ M ^ 2 * max aux_sym_10768 (t8 * max L aux_sym_867)) (h_step_32148 : aux_sym_867 ≤ L)
    (hsA : aux_sym_10768 ≤ max S (L * max t2 (max a x))) (h_step_21241 : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : aux_sym_8421 < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : aux_sym_8421 = t2 ^ 2) :
    (M * (M * L) * aux_sym_6281) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max aux_sym_10768 (t8 * max L aux_sym_867) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left h_step_32148, mul_comm]
    exact mul_le_mul_right (le_trans h_step_21241 (le_max_left _ _)) _
  have h1 : M * (M * L) * aux_sym_6281 ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * aux_sym_6281 ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           try simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * aux_sym_6281) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have aux_sym_9233 : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (aux_sym_8421 < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a aux_sym_8421 with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans aux_sym_9233 (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact aux_sym_9233
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have aux_sym_7858 : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [aux_sym_7858]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem aux_lem_22313 {M L a aux_sym_8421 : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : aux_sym_8421 ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (aux_sym_8421 * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have h_step_54988 : max (M ^ 8 * a) (aux_sym_8421 * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [h_step_54988, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have aux_sym_8291 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, aux_sym_8291, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem le_of_valuation_derivation_lem_30 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (aux_sym_2099 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (aux_sym_3 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (aux_sym_3 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (h_step_23286 : w (c 0) = w (c 1)) (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c)
    (hnb : aux_sym_5 w c < aux_sym w c ^ 8) (hpn : aux_sym_2030 D w c ≤ aux_sym w c * aux_sym_2 D w c)
    (hla : w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) :
    (aux_sym w c * aux_sym_2 D w c * aux_sym_6281 D w δ c 2) ^ 2 ≤
      max (max (w (aux_sym_2142 D δ c) ^ 2) (aux_sym_7 D w c)) ((w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2) := by
  have aux_sym_8036 := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (aux_sym_8036 k)
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = aux_sym w c * aux_sym_4 w c := by
    unfold aux_sym; rw [h_step_23286, max_self, div_mul_cancel₀ _ aux_sym_6804]
  have aux_sym_7333 : aux_sym w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have aux_sym_4641 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr aux_sym_4641
  have h_step_37854 : c 0 / c 1 ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 1)
  have aux_sym_989 : c 1 / c 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_45589 : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (aux_sym_8036 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h_step_45589
  have hbe : aux_sym_246 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := aux_sym_8036 1
    unfold aux_sym_246; field_simp; try ring
  have hβ : aux_sym_246 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := aux_sym_8036 1; have := aux_sym_8036 3
    unfold aux_sym_246; field_simp; try ring
  have aux_sym_6910 : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := aux_sym_8036 1; have := aux_sym_8036 3
    unfold lam aux_sym_68; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_step_7183 : D (c 0 / c 1) / (c 0 / c 1) = aux_sym_68 D c 1 0 / (c 0 * c 1) := by
    have := aux_sym_8036 0; have := aux_sym_8036 1
    unfold aux_sym_68; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have h_step_20143 : aux_sym_2142 D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold aux_sym_2142
    rw [hβ, aux_sym_6910]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := aux_sym_8036 0; have := aux_sym_8036 1; have := aux_sym_8036 3
    unfold aux_sym_246; field_simp; try ring
  have h_step_22628 : w (aux_sym_68 D c 3 1) = w (aux_sym_68 D c 1 3) := by
    rw [show aux_sym_68 D c 3 1 = -aux_sym_68 D c 1 3 by unfold aux_sym_68; ring, Valuation.map_neg]
  have h_step_25951 : w (aux_sym_68 D c 1 0) = w (aux_sym_68 D c 0 1) := by
    rw [show aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 by unfold aux_sym_68; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = aux_sym w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ aux_sym_6804]
  have h_step_54749 : aux_sym_5 w c = aux_sym w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold aux_sym_5
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 aux_sym_6804)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have aux_sym_4153 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [h_step_54749] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have h_step_43054 : aux_sym_2 D w c = aux_sym w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [aux_sym_6910]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, h_step_22628, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero aux_sym_7333 aux_sym_6804) aux_sym_6804), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_step_32148 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [h_step_7183, Valuation.map_div, Valuation.map_mul, h_step_25951,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold aux_sym_2030 at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 aux_sym_6804)), h_step_43054] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [h_step_23286, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : aux_sym_6281 D w δ c 2 ≤ aux_sym w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold aux_sym_6281
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 aux_sym_6804))]
    refine le_trans (aux_sym_2099 c aux_sym_8036).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, h_step_23286, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_step_4910 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, h_step_23286, div_self (hw 1)]
  have h_step_2216 : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, h_step_4910, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have h_step_21241 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have h_step_22664 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, h_step_4910, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) h_step_37854 aux_sym_989 h_step_45589 aux_sym_4153
  have aux_sym_8090 := le_of_valuation_derivation_lem_294 D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 aux_sym_989
  have h_step_2030 : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), h_step_2216, mul_one]
    rw [e, h_step_2030]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right aux_sym_8090 _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ aux_sym_5848, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans h_step_22664 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (aux_sym_2142 D δ c) = aux_sym w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [h_step_20143, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → aux_sym_7 D w c = (aux_sym w c * (aux_sym w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold aux_sym_7
    rw [h_step_43054, h_step_54749]
    exact aux_lem_22313 aux_sym_7333 ha0 hlt.le
  rw [h_step_43054]
  exact aux_le_lem_2962 hmn h_step_32148 hG h_step_21241 hY hp hx aux_sym_4153.le h4

theorem eq_of_valuation_derivation_lem_179 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_68 D c j i) = w (aux_sym_68 D c i j) := by
  have e : aux_sym_68 D c j i = -aux_sym_68 D c i j := by simp only [aux_sym_68]; ring
  rw [e, Valuation.map_neg]

theorem eq_of_valuation_lem_268 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem aux_eq_lem_12768 {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra aux_sym_8036
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb aux_sym_8036) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem le_of_valuation_derivation_lem_274 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c) (hpn : aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c)
    (h23 : w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (aux_sym_68 D c 0 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) := by
  have hN : aux_sym_4 w c ≠ 0 := by rw [← aux_sym_514]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have h_step_7475 : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : aux_sym_2 D w c * aux_sym_4 w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2) := by
    unfold aux_sym_2; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : aux_sym_2030 D w c * aux_sym_4 w c ^ 2 = w (aux_sym_68 D c 0 1) := by
    unfold aux_sym_2030; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : aux_sym w c * aux_sym_4 w c = max (w (c 0)) (w (c 1)) := by
    unfold aux_sym; exact div_mul_cancel₀ _ hN
  have h_step_35392 : w (aux_sym_68 D c 0 1) * aux_sym_4 w c <
      max (w (c 0)) (w (c 1)) * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc aux_sym_2030 D w c * aux_sym_4 w c ^ 2 * aux_sym_4 w c = aux_sym_2030 D w c * aux_sym_4 w c ^ 3 := by
          rw [mul_assoc, show aux_sym_4 w c ^ 3 = aux_sym_4 w c ^ 2 * aux_sym_4 w c from pow_succ _ 2]
      _ < aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := h
      _ = aux_sym w c * aux_sym_4 w c * (aux_sym_2 D w c * aux_sym_4 w c ^ 2) := by
          rw [show aux_sym_4 w c ^ 3 = aux_sym_4 w c ^ 2 * aux_sym_4 w c from pow_succ _ 2]; ac_rfl
  set S := aux_sym_2 D w c * aux_sym_4 w c ^ 2 with hS
  have hpS : ∀ i j, w (aux_sym_68 D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.aux_sym_8187 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (aux_sym_68 D c i i) = 0 := fun i => by simp [aux_sym_68]
  have aux_sym_3145 : w (aux_sym_68 D c 0 1) < S := by
    by_contra aux_sym_1561
    replace aux_sym_1561 := not_lt.mp aux_sym_1561
    have h1 : aux_sym_4 w c * S ≤ w (aux_sym_68 D c 0 1) * aux_sym_4 w c := by
      rw [mul_comm (w (aux_sym_68 D c 0 1))]; exact mul_le_mul_right aux_sym_1561 _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ aux_sym_4 w c * S :=
      mul_le_mul_left (max_le (h_step_7475 0) (h_step_7475 1)) _
    exact absurd (lt_of_lt_of_le h_step_35392 (h2.trans h1)) (lt_irrefl _)
  have h_step_20551 : ∀ i, w (aux_sym_68 D c i 2) = S ↔ w (aux_sym_68 D c i 3) = S := by
    intro i
    have aux_sym_8526 : c 3 * aux_sym_68 D c i 2 - c 2 * aux_sym_68 D c i 3 = c i * aux_sym_68 D c 3 2 := by simp only [aux_sym_68]; ring
    have aux_sym_4595 : w (c 3 * aux_sym_68 D c i 2 - c 2 * aux_sym_68 D c i 3) < aux_sym_4 w c * S := by
      rw [aux_sym_8526, map_mul, eq_of_valuation_derivation_lem_179 D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (h_step_7475 i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * aux_sym_68 D c i 2) = aux_sym_4 w c * S := by rw [map_mul, hc3, h]
      have h3 := eq_of_valuation_lem_268 w (by rw [hx]; exact aux_sym_4595)
      rw [hx, map_mul, aux_sym_514] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * aux_sym_68 D c i 3) = aux_sym_4 w c * S := by rw [map_mul, aux_sym_514, h]
      rw [Valuation.map_sub_swap] at aux_sym_4595
      have h3 := eq_of_valuation_lem_268 w (by rw [hy]; exact aux_sym_4595)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have h_step_41736 : ∀ j, w (c 1 * aux_sym_68 D c 0 j - c 0 * aux_sym_68 D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have aux_sym_8526 : c 1 * aux_sym_68 D c 0 j - c 0 * aux_sym_68 D c 1 j = c j * aux_sym_68 D c 0 1 := by simp only [aux_sym_68]; ring
    rw [aux_sym_8526, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (h_step_7475 j) _) h_step_35392
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (aux_sym_68 D c 0 j) = S → w (aux_sym_68 D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * aux_sym_68 D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := h_step_41736 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := eq_of_valuation_lem_268 w hlt
    rw [hx, map_mul] at h3
    exact aux_eq_lem_12768 ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have aux_sym_4104 : ∀ j, w (c 1) ≤ w (c 0) → w (aux_sym_68 D c 1 j) = S → w (aux_sym_68 D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * aux_sym_68 D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := h_step_41736 j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := eq_of_valuation_lem_268 w hlt
    rw [hy, map_mul] at h3
    exact aux_eq_lem_12768 ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (aux_sym_68 D c 0 2) = S ∨ w (aux_sym_68 D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
    have ht : w (aux_sym_68 D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((eq_of_valuation_derivation_lem_179 D w c 0 2).symm.trans ht)
      | exact Or.inr ((eq_of_valuation_derivation_lem_179 D w c 1 2).symm.trans ht)
      | exact Or.inl ((h_step_20551 0).mpr ht)
      | exact Or.inl ((h_step_20551 0).mpr ((eq_of_valuation_derivation_lem_179 D w c 0 3).symm.trans ht))
      | exact Or.inr ((h_step_20551 1).mpr ht)
      | exact Or.inr ((h_step_20551 1).mpr ((eq_of_valuation_derivation_lem_179 D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt aux_sym_3145)
      | exact absurd ((eq_of_valuation_derivation_lem_179 D w c 0 1).symm.trans ht) (ne_of_lt aux_sym_3145)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((eq_of_valuation_derivation_lem_179 D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (h_step_20551 1).mp (hB1 2 hle h)
    · exact (h_step_20551 1).mp h
  · rcases H with h | h
    · exact h
    · exact aux_sym_4104 2 hle h

theorem eq_of_derivation_lem_37 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) :
    c 1 * c 2 ^ 7 * aux_sym_68 D c 2 3 = c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1 + aux_sym_246 c * aux_sym_68 D c 1 3 ∧
      c 0 * c 3 ^ 7 * aux_sym_68 D c 2 3 = c 1 ^ 7 * c 2 * aux_sym_68 D c 0 1 + aux_sym_246 c * aux_sym_68 D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have h_step_21241 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [aux_sym_68, aux_sym_246]
  constructor
  · linear_combination (c 1 * c 3) * h_step_21241 - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * h_step_21241 - (c 0 * D (c 2)) * hE

theorem aux_le_lem_6512 {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have h_step_16991 : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ h_step_16991
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem le_of_valuation_derivation_lem_325 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c) :
    w (aux_sym_68 D c 2 3) / aux_sym_4 w c ^ 2 ≤ max (aux_sym w c ^ 6 * aux_sym_2030 D w c) (aux_sym_5 w c * aux_sym_2 D w c / aux_sym w c) := by
  obtain ⟨e1, e2⟩ := eq_of_derivation_lem_37 D c hs
  have aux_sym_8036 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by
    rw [← aux_sym_514]
    exact aux_sym_8036 2
  have aux_sym_7333 : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (aux_sym_8036 0)) (le_max_left _ _))
  have hem : aux_sym w c * aux_sym_4 w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ aux_sym_6804
  have hpn : aux_sym_2030 D w c * aux_sym_4 w c ^ 2 = w (aux_sym_68 D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)
  have hnb : aux_sym_5 w c * aux_sym_4 w c ^ 8 = w (aux_sym_246 c) := div_mul_cancel₀ _ (pow_ne_zero 8 aux_sym_6804)
  have hep : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr aux_sym_6804) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine aux_le_lem_6512 hem aux_sym_6804 aux_sym_7333 (le_max_left _ _) (hep 1 3) ?_
    have aux_sym_6589 := w.map_add (c 0 ^ 7 * c 3 * aux_sym_68 D c 0 1) (aux_sym_246 c * aux_sym_68 D c 1 3)
    rw [← e1] at aux_sym_6589
    simpa only [map_mul, map_pow, aux_sym_514, hc3, hM, ← hpn, ← hnb] using aux_sym_6589
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine aux_le_lem_6512 hem aux_sym_6804 aux_sym_7333 (le_max_right _ _) (hep 0 2) ?_
    have aux_sym_6589 := w.map_add (c 1 ^ 7 * c 2 * aux_sym_68 D c 0 1) (aux_sym_246 c * aux_sym_68 D c 0 2)
    rw [← e2] at aux_sym_6589
    simpa only [map_mul, map_pow, aux_sym_514, hc3, hM, ← hpn, ← hnb] using aux_sym_6589

theorem of_derivation_lem_232 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    aux_sym_68 D c 0 1 / c 2 ^ 2 * (aux_sym_68 D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * auxDef_6083 D δ c - (c 0 / c 2) ^ 7 * (aux_sym_3 D δ c 2 / c 2 ^ 3) ^ 2 -
        aux_sym_246 c / c 2 ^ 8 * (c 0 / c 2) * (aux_sym_68 D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold auxDef_6083
  field_simp
  ring

theorem le_of_valuation_lem_265 {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem le_of_valuation_derivation_lem_369 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (hc0 : w (c 0) < aux_sym_4 w c) (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c)
    (hla : w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) (X : Γ) (h_step_13830 : aux_sym_8363 D w δ c ≤ w 2 * X) :
    aux_sym_2030 D w c * aux_sym_2 D w c ≤ max (w 2 * X) (max ((w (c 0) / aux_sym_4 w c) ^ 7 * aux_sym_6281 D w δ c 2 ^ 2)
      (aux_sym_5 w c * (w (c 0) / aux_sym_4 w c) * aux_sym_2 D w c ^ 2)) := by
  have h_step_21213 : c 2 ≠ 0 := hs.ne 2
  have aux_sym_5848 : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr h_step_21213
  have hn : aux_sym_4 w c = w (c 2) := aux_sym_514.symm
  have hpn : aux_sym_2030 D w c = w (aux_sym_68 D c 0 1 / c 2 ^ 2) := by
    rw [aux_sym_2030, hn, map_div₀, map_pow]
  have hep : aux_sym_2 D w c = w (aux_sym_68 D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 aux_sym_5848), mul_one]
  have ha : w (c 0) / aux_sym_4 w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : aux_sym_6281 D w δ c 2 = w (aux_sym_3 D δ c 2 / c 2 ^ 3) := by rw [aux_sym_6281, hn, map_div₀, map_pow]
  have hnb : aux_sym_5 w c = w (aux_sym_246 c / c 2 ^ 8) := by rw [aux_sym_5, hn, map_div₀, map_pow]
  have h_step_9175 : aux_sym_8363 D w δ c = w (c 2 * auxDef_6083 D δ c) := by
    rw [aux_sym_8363, if_neg (ne_of_lt hc0), if_pos aux_sym_514, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self aux_sym_5848]
  have key : aux_sym_2030 D w c * aux_sym_2 D w c = w (c 2 * auxDef_6083 D δ c - (c 0 / c 2) ^ 7 *
      (aux_sym_3 D δ c 2 / c 2 ^ 3) ^ 2 - aux_sym_246 c / c 2 ^ 8 * (c 0 / c 2) * (aux_sym_68 D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← of_derivation_lem_232 D δ c h_step_21213, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * auxDef_6083 D δ c) ≤ w 2 * X := h_step_9175 ▸ h_step_13830
  have hy : w ((c 0 / c 2) ^ 7 * (aux_sym_3 D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (aux_sym_3 D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (aux_sym_246 c / c 2 ^ 8 * (c 0 / c 2) * (aux_sym_68 D c 1 3 / c 2 ^ 2) ^ 2) =
      w (aux_sym_246 c / c 2 ^ 8) * w (c 0 / c 2) * w (aux_sym_68 D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact le_of_valuation_lem_265 w _ _ _ _ hu

theorem eq_of_derivation_lem_636 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_634 1 c) 2 = -aux_sym_3 D δ c 3 := by
  simp only [aux_sym_3, aux_sym_14, aux_sym_634, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem eq_of_valuation_lem_432 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w (aux_sym_634 1 c) = aux_sym_4 w c := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = aux_sym_634 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, aux_sym_634 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (aux_sym_634 1 c i)) (Finset.mem_univ j)

theorem eq_of_derivation_lem_447 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    auxDef_6083 D δ (aux_sym_634 1 c) = (c 1 ^ 7 * aux_sym_3 D δ c 3 ^ 2 + aux_sym_68 D c 0 2 *
      (c 3 ^ 8 * c 2 * aux_sym_68 D c 1 0 + -aux_sym_246 c * c 1 * aux_sym_68 D c 0 2)) / c 3 ^ 14 := by
  rw [auxDef_6083, eq_of_derivation_lem_636]
  simp only [aux_sym_634, aux_sym_246, aux_sym_68, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem le_of_valuation_derivation_lem_63 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (hc1 : w (c 1) < aux_sym_4 w c) (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c)
    (hla : w (aux_sym_68 D c 0 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) (X : Γ)
    (h_step_13830 : aux_sym_8363 D w δ (aux_sym_634 1 c) ≤ w 2 * X) :
    aux_sym_2030 D w c * aux_sym_2 D w c ≤ max (w 2 * X) (max ((w (c 1) / aux_sym_4 w c) ^ 7 * aux_sym_6281 D w δ c 3 ^ 2)
      (aux_sym_5 w c * (w (c 1) / aux_sym_4 w c) * aux_sym_2 D w c ^ 2)) := by
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← aux_sym_514]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have h_step_16365 : 0 < aux_sym_4 w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ aux_sym_6804)
  set m := aux_sym_3 D δ c 3 with hm
  set P := aux_sym_68 D c 0 2 with hP
  set Q := aux_sym_68 D c 1 0 with h_step_17269
  set T1 := c 1 ^ 7 * m ^ 2 with aux_sym_9572
  set aux_sym_6445 := P * (-aux_sym_246 c * c 1 * P) with aux_sym_9278
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -aux_sym_246 c * c 1 * P) with hS
  have aux_sym_3059 : M = S - T1 - aux_sym_6445 := by rw [hM, hS, aux_sym_9572, aux_sym_9278]; ring
  have h_step_43837 : w M ≤ max (w S) (max (w T1) (w aux_sym_6445)) := by
    rw [aux_sym_3059]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have h_step_27217 : aux_sym_8363 D w δ (aux_sym_634 1 c) = aux_sym_4 w c * (w S / aux_sym_4 w c ^ 14) := by
    have e0 : ¬ w (aux_sym_634 1 c 0) = aux_sym_4 w c := ne_of_lt hc1
    have e2 : w (aux_sym_634 1 c 2) = aux_sym_4 w c := hc3
    unfold aux_sym_8363
    rw [eq_of_valuation_lem_432, if_neg e0, if_pos e2, eq_of_derivation_lem_447, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (aux_sym_68 D c 0 1) := by
    rw [show Q = -aux_sym_68 D c 0 1 by rw [h_step_17269]; simp only [aux_sym_68]; ring, w.map_neg]
  have aux_sym_8077 : aux_sym_2030 D w c * aux_sym_2 D w c * aux_sym_4 w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, aux_sym_514, hQ, hla, aux_sym_2030]
    field_simp
  have aux_sym_5370 : aux_sym_8363 D w δ (aux_sym_634 1 c) * aux_sym_4 w c ^ 13 = w S := by rw [h_step_27217]; field_simp
  have h_step_56050 : (w (c 1) / aux_sym_4 w c) ^ 7 * aux_sym_6281 D w δ c 3 ^ 2 * aux_sym_4 w c ^ 13 = w T1 := by
    simp only [aux_sym_9572, map_mul, map_pow, aux_sym_6281, hm]
    field_simp
  have h_step_49801 : aux_sym_5 w c * (w (c 1) / aux_sym_4 w c) * aux_sym_2 D w c ^ 2 * aux_sym_4 w c ^ 13 = w aux_sym_6445 := by
    simp only [aux_sym_9278, map_mul, Valuation.map_neg, hla, aux_sym_5]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * aux_sym_4 w c ^ 13 → aux_sym_2030 D w c * aux_sym_2 D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (aux_sym_8077.symm ▸ h) h_step_16365
  rcases le_max_iff.1 h_step_43837 with h | h
  · exact (key _ (h.trans aux_sym_5370.ge)).trans (h_step_13830.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans h_step_56050.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans h_step_49801.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem eq_of_derivation_lem_574 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) :
    c 2 ^ 7 * aux_sym_3 D δ c 3 = c 3 ^ 7 * aux_sym_3 D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        aux_sym_68 D c 0 1 := by
  have h_step_21241 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have aux_sym_8291 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp aux_sym_8291).resolve_left h_step_21241
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [aux_sym_3, aux_sym_14, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem le_of_valuation_derivation_lem_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (aux_sym_9300 : AuxNs297)
    (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c) :
    aux_sym_6281 D w δ c 3 ≤ max (aux_sym_6281 D w δ c 2) (aux_sym_2030 D w c) := by
  have hF : ∀ k, w (c k) ≤ aux_sym_4 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : aux_sym_4 w c ≠ 0 := by rw [← aux_sym_514]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have h_step_15702 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ aux_sym_4 w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have h_step_37200 := (aux_sym_9300 K F w δ h2 hap).1 c hs.eq
  have aux_sym_8391 : w (c 0 ^ 4 - c 1 ^ 4) ≤ aux_sym_4 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have h_step_54230 : w (c 0 ^ 4 - c 2 ^ 4) ≤ aux_sym_4 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have aux_sym_6602 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ aux_sym_4 w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have h_step_53198 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have aux_sym_8526 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [h_step_53198, mul_div_cancel_left₀ _ h_step_15702]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ aux_sym_4 w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (h_step_37200.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [aux_sym_8526]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show aux_sym_4 w c ^ 8 = aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' aux_sym_8391 h_step_54230
    · rw [map_mul, show aux_sym_4 w c ^ 8 = aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' aux_sym_6602 (hx 3)
  have key := eq_of_derivation_lem_574 D δ c hs
  have hle : aux_sym_4 w c ^ 7 * w (aux_sym_3 D δ c 3) ≤
      aux_sym_4 w c ^ 7 * max (w (aux_sym_3 D δ c 2)) (aux_sym_4 w c * w (aux_sym_68 D c 0 1)) := by
    have e1 : aux_sym_4 w c ^ 7 * w (aux_sym_3 D δ c 3) = w (c 2 ^ 7 * aux_sym_3 D δ c 3) := by
      rw [map_mul, map_pow, aux_sym_514]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (aux_sym_68 D c 0 1) / aux_sym_4 w c ^ 2 = aux_sym_4 w c * w (aux_sym_68 D c 0 1) / aux_sym_4 w c ^ 3 := by
    rw [pow_succ' (aux_sym_4 w c) 2, mul_div_mul_left _ _ hN]
  unfold aux_sym_6281 aux_sym_2030
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem eq_of_valuation_lem_442 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu aux_sym_6589 hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have h_step_21241 : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm aux_sym_6589 ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h_step_21241)
  rcases le_total (w x) (w y) with h | h
  · have h_step_18367 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x h_step_18367 hx ?_, h_step_18367⟩
    rwa [Valuation.map_sub_swap]
  · have h_step_14239 : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨h_step_14239, key x y h_step_14239 hy hb⟩

theorem eq_of_valuation_lem_199 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 1)

theorem eq_of_valuation_derivation_lem_131 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (hem : ¬ aux_sym w c < 1) (h_step_7172 : aux_sym w (aux_sym_648 c) = 1) (hnb : aux_sym_5 w c < 1) :
    ∀ k, w (c k) = aux_sym_4 w c := by
  have hle : ∀ k, w (c k) ≤ aux_sym_4 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : aux_sym_4 w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have aux_sym_6804 : 0 < aux_sym_4 w c := zero_lt_iff.mpr hN
  have hbe : w (aux_sym_246 c) < aux_sym_4 w c ^ 8 := by
    have h := hnb
    unfold aux_sym_5 at h
    rwa [div_lt_iff₀ (pow_pos aux_sym_6804 8), one_mul] at h
  have aux_sym_3145 : max (w (c 0)) (w (c 1)) = aux_sym_4 w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold aux_sym at h
    rwa [le_div_iff₀ aux_sym_6804, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    have h := h_step_7172
    unfold aux_sym at h
    rw [eq_of_valuation_lem_199, div_eq_one_iff_eq hN] at h
    exact h
  have h_step_41068 : w (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by
      unfold aux_sym_246
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := eq_of_valuation_lem_442 w (c 0) (c 1) _ (hle 0) (hle 1) aux_sym_3145 hbe
  obtain ⟨h2, h3⟩ := eq_of_valuation_lem_442 w (c 2) (c 3) _ (hle 2) (hle 3) h23 h_step_41068
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem eq_of_derivation_lem_499 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_648 c) 0 = aux_sym_3 D δ c 2 := by
  unfold aux_sym_3
  congr 1
  simp [aux_sym_14, Matrix.det_fin_three, aux_sym_648, Fin.succAbove, Fin.lt_def]
  ring

theorem eq_of_valuation_lem_410 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (aux_sym_6589 : w v = X * N ^ 6)
    (h_step_2717 : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have aux_sym_3668 : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right h_step_2717 (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, aux_sym_6589, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right aux_sym_3668 (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, aux_sym_6589]

theorem aux_eq_lem_12923 (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem aux_eq_lem_1557 (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem lt_of_valuation_derivation_lem_65 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, aux_sym_9970 D c → (∀ k, w (c k) = aux_sym_4 w c) → aux_sym_5 w c < 1 →
      w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 →
      (aux_sym_2 D w c * aux_sym_6281 D w δ c 0) ^ 2 ≤
        max (max (w (aux_sym_2142 D δ c) ^ 2) (aux_sym_7 D w c)) ((w 2 * aux_sym_2 D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 0) = w (c 1) → w (c 2) = aux_sym_4 w c →
      w (c 3) = aux_sym_4 w c → aux_sym_5 w c < aux_sym w c ^ 8 → aux_sym_2030 D w c ≤ aux_sym w c * aux_sym_2 D w c →
      w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 →
      (aux_sym w c * aux_sym_2 D w c * aux_sym_6281 D w δ c 2) ^ 2 ≤
        max (max (w (aux_sym_2142 D δ c) ^ 2) (aux_sym_7 D w c)) ((w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2))
    (h_step_6701 : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c → w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (aux_sym_68 D c 0 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hem : ¬ aux_sym w c < 1)
    (hR : aux_sym w (aux_sym_648 c) = 1 ∧ aux_sym_5 w c < 1 ∧ aux_sym_6 D w c < aux_sym_2 D w c ∧ aux_sym_9735 D w δ c < aux_sym_2 D w c)
    (hz : aux_sym_2658 D w δ c = X ^ 2)
    (hd : ¬ aux_sym_2658 D w δ c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2)
    (h_step_33569 : finsetDef_69 D w δ c ≤ w 2 * X) :
    (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2 := by
  have aux_sym_3246 := eq_of_valuation_derivation_lem_131 D w c hs hem hR.1 hR.2.1
  have hN : aux_sym_4 w c ≠ 0 := by
    rw [← aux_sym_3246 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < aux_sym_4 w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have h_step_15944 : aux_sym w c = 1 := by
    unfold aux_sym
    rw [aux_sym_3246 0, aux_sym_3246 1, max_self, div_self hN]
  have h_step_28139 : aux_sym_5 w c < aux_sym w c ^ 8 := by
    rw [h_step_15944, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold aux_sym_2658 at hz'
  rw [if_pos h_step_28139] at hz'
  have hA2 : (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : aux_sym_7 D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have aux_sym_2947 : w (aux_sym_2142 D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have h_step_47722 : (w 2 * aux_sym_2 D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, h_step_15944, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (aux_sym_2142 D δ c) ^ 2) (aux_sym_7 D w c)) ((w 2 * aux_sym_2 D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le aux_sym_2947 hP2) h_step_47722.le)
  have aux_sym_6229 : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : aux_sym_6 D w c * aux_sym_2 D w c = X := le_antisymm (aux_sym_6229 _ _ hA2) (aux_sym_6229 _ _ (not_lt.mp hlt))
  have h_step_50014 : max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    have h := hR.2.2.1
    unfold aux_sym_6 at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c := by
    rw [h_step_15944, one_mul]
    unfold aux_sym_2030
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) h_step_50014)
  have h23 : w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) h_step_50014
  have h13 := (h_step_6701 c hs (aux_sym_3246 2) (aux_sym_3246 3) hpn h23).1 (le_of_eq ((aux_sym_3246 0).trans (aux_sym_3246 1).symm))
  have h_step_41736 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, aux_sym_6281 D w δ c k < aux_sym_2 D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (aux_sym_3 D δ c k) = aux_sym_6281 D w δ c k * aux_sym_4 w c ^ 3 := fun k => by
    unfold aux_sym_6281
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) with hle | hle
  ·
    have hQ : w (aux_sym_68 D c 2 3) = aux_sym_6 D w c * aux_sym_4 w c ^ 2 := by
      unfold aux_sym_6
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : aux_sym_2 D w c * aux_sym_6281 D w δ c 0 ≤ X := aux_sym_6229 _ _ (bound _ (hAC c hs aux_sym_3246 hR.2.1 h13))
    have aux_sym_6589 : w (c 1 * c 2 * aux_sym_68 D c 1 3 * aux_sym_68 D c 2 3) = X * aux_sym_4 w c ^ 6 := by
      simp only [map_mul]
      rw [aux_sym_3246 1, aux_sym_3246 2, h13, hQ, ← hX', aux_eq_lem_1557]
      ac_rfl
    have hsum := eq_of_valuation_lem_410 w _ _ _ _ _ _ hN hX (hmi 0) aux_sym_6589 (hmn 0) hm0
    have h_step_13830 : aux_sym_8363 D w δ c = X := by
      unfold aux_sym_8363
      rw [if_pos (aux_sym_3246 0)]
      unfold aux_decl_519
      rw [map_div₀, map_pow, hsum, aux_sym_3246 0]
      exact aux_eq_lem_12923 _ _ hN
    have hle' : aux_sym_8363 D w δ (aux_sym_634 0 c) ≤ finsetDef_69 D w δ c :=
      Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k c)) (Finset.mem_univ 0)
    have hk : aux_sym_634 0 c = c := rfl
    rw [hk, h_step_13830] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans h_step_33569) h_step_41736)
  ·
    have hP : w (aux_sym_68 D c 0 1) = aux_sym_6 D w c * aux_sym_4 w c ^ 2 := by
      unfold aux_sym_6
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((aux_sym_3246 0).trans (aux_sym_3246 1).symm) (aux_sym_3246 2) (aux_sym_3246 3) h_step_28139 hpn.le h13
    rw [h_step_15944, one_mul] at hD
    have aux_sym_3668 : aux_sym_2 D w c * aux_sym_6281 D w δ c 2 ≤ X := aux_sym_6229 _ _ (bound _ hD)
    have h_step_37854 : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := eq_of_valuation_lem_199 w c
    have h31 : aux_sym_68 D c 3 1 = -aux_sym_68 D c 1 3 := by
      unfold aux_sym_68
      ring
    have aux_sym_6589 : w (aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_68 D (aux_sym_648 c) 1 3 * aux_sym_68 D (aux_sym_648 c) 2 3) =
        X * aux_sym_4 w c ^ 6 := by
      show w (c 3 * c 0 * aux_sym_68 D c 3 1 * aux_sym_68 D c 0 1) = X * aux_sym_4 w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, aux_sym_3246 3, aux_sym_3246 0, h13, hP, ← hX', aux_eq_lem_1557]
      ac_rfl
    have hsum := eq_of_valuation_lem_410 w _ _ _ _ _ _ hN hX (hmi 2) aux_sym_6589 (hmn 2) aux_sym_3668
    have h_step_13830 : aux_sym_8363 D w δ (aux_sym_648 c) = X := by
      unfold aux_sym_8363
      rw [if_pos (show w (aux_sym_648 c 0) = aux_sym_4 w (aux_sym_648 c) from by rw [h_step_37854]; exact aux_sym_3246 2)]
      unfold aux_decl_519
      rw [eq_of_derivation_lem_499, h_step_37854, map_div₀, map_pow, hsum,
        show aux_sym_648 c 0 = c 2 from rfl, aux_sym_3246 2]
      exact aux_eq_lem_12923 _ _ hN
    have hle' : aux_sym_8363 D w δ (aux_sym_634 2 c) ≤ finsetDef_69 D w δ c :=
      Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k c)) (Finset.mem_univ 2)
    have hk : aux_sym_634 2 c = aux_sym_648 c := rfl
    rw [hk, h_step_13830] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans h_step_33569) h_step_41736)

theorem eq_of_valuation_derivation_lem_61 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (h_step_14694 : w (c 0) < aux_sym_4 w c) (h_step_13577 : w (c 1) < aux_sym_4 w c) :
    w (c 2) = aux_sym_4 w c ∧ w (c 3) = aux_sym_4 w c := by
  have hle : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : aux_sym_4 w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ h_step_14694 zero_le (by norm_num)
    · exact pow_lt_pow_left₀ h_step_13577 zero_le (by norm_num)
  have h23 : w (c 2) = aux_sym_4 w c ∨ w (c 3) = aux_sym_4 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_step_14694)
    · exact absurd hi' (ne_of_gt h_step_13577)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra aux_sym_8036
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra aux_sym_8036
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem lt_of_valuation_derivation_lem_33 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 0) = w (c 1) → w (c 2) = aux_sym_4 w c →
      w (c 3) = aux_sym_4 w c → aux_sym_5 w c < aux_sym w c ^ 8 → aux_sym_2030 D w c ≤ aux_sym w c * aux_sym_2 D w c →
      w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 →
      (aux_sym w c * aux_sym_2 D w c * aux_sym_6281 D w δ c 2) ^ 2 ≤
        max (max (w (aux_sym_2142 D δ c) ^ 2) (aux_sym_7 D w c)) ((w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2))
    (h_step_6701 : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c → w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (aux_sym_68 D c 0 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      w (aux_sym_68 D c 2 3) / aux_sym_4 w c ^ 2 ≤ max (aux_sym w c ^ 6 * aux_sym_2030 D w c) (aux_sym_5 w c * aux_sym_2 D w c / aux_sym w c))
    (h_step_26352 : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 0) < aux_sym_4 w c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 → ∀ X : Γ, aux_sym_8363 D w δ c ≤ w 2 * X →
      aux_sym_2030 D w c * aux_sym_2 D w c ≤ max (w 2 * X) (max ((w (c 0) / aux_sym_4 w c) ^ 7 * aux_sym_6281 D w δ c 2 ^ 2)
        (aux_sym_5 w c * (w (c 0) / aux_sym_4 w c) * aux_sym_2 D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hem : aux_sym w c < 1)
    (hR : aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c ∧ aux_sym_6281 D w δ c 2 < aux_sym w c * aux_sym_2 D w c)
    (aux_sym_3145 : w (c 0) = w (c 1))
    (hz : aux_sym_2658 D w δ c = X ^ 2)
    (hd : ¬ aux_sym_2658 D w δ c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2)
    (h_step_33569 : finsetDef_69 D w δ c ≤ w 2 * X) :
    (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have aux_sym_6804 : 0 < aux_sym_4 w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / aux_sym_4 w c = aux_sym w c := by
    show w (c 0) / aux_sym_4 w c = max (w (c 0)) (w (c 1)) / aux_sym_4 w c
    rw [← aux_sym_3145, max_self]
  have hw0 : w (c 0) = aux_sym w c * aux_sym_4 w c := by rw [← hm, div_mul_cancel₀ _ aux_sym_6804.ne']
  have hm0 : 0 < aux_sym w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) aux_sym_6804
  have h_step_14694 : w (c 0) < aux_sym_4 w c := by rw [hw0]; exact mul_lt_of_lt_one_left aux_sym_6804 hem
  have h_step_13577 : w (c 1) < aux_sym_4 w c := aux_sym_3145 ▸ h_step_14694
  obtain ⟨aux_sym_514, hc3⟩ := eq_of_valuation_derivation_lem_61 w c hs h_step_14694 h_step_13577
  have hnb : aux_sym_5 w c ≤ aux_sym w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / aux_sym_4 w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos aux_sym_6804 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [aux_sym_3145]
  have he0 : 0 < aux_sym_2 D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have h_step_46769 : aux_sym w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs aux_sym_514 hc3
  have hmax : max (aux_sym w c ^ 6 * aux_sym_2030 D w c) (aux_sym_5 w c * aux_sym_2 D w c / aux_sym w c) < aux_sym_2 D w c := by
    refine max_lt ?_ ?_
    · calc aux_sym w c ^ 6 * aux_sym_2030 D w c ≤ aux_sym_2030 D w c := mul_le_of_le_one_left zero_le h_step_46769
        _ < aux_sym w c * aux_sym_2 D w c := hR.1
        _ < aux_sym_2 D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc aux_sym_5 w c * aux_sym_2 D w c ≤ aux_sym w c ^ 8 * aux_sym_2 D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = aux_sym w c ^ 7 * (aux_sym_2 D w c * aux_sym w c) := by rw [pow_succ]; ac_rfl
        _ < aux_sym_2 D w c * aux_sym w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos aux_sym_6804 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (h_step_6701 c hs aux_sym_514 hc3 hR.1 h23).1 aux_sym_3145.le
  have h_step_54353 : 0 < X := zero_lt_iff.mpr hX
  have hpos : aux_sym_7 D w c ≤ X ^ 2 := by
    rw [← hz]; unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_step_47722 : (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have h_step_42629 : aux_sym_5 w c * aux_sym_2 D w c ^ 2 ≤ X * aux_sym w c ^ 6 := by
    rcases eq_or_ne (aux_sym_5 w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have h_step_43866 : 0 < aux_sym w c ^ 4 * max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have h_step_388 : aux_sym w c ^ 4 * max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) ≤ aux_sym w c ^ 4 * aux_sym w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 ≤ X ^ 2 * (aux_sym w c ^ 4 * aux_sym w c ^ 8) := by
      have h := hpos
      unfold aux_sym_7 at h
      rw [div_le_iff₀ h_step_43866] at h
      exact h.trans (mul_le_mul_of_nonneg_left h_step_388 zero_le)
    have h3 : (aux_sym_5 w c * aux_sym_2 D w c ^ 2) ^ 2 ≤ (X * aux_sym w c ^ 6) ^ 2 := by
      calc (aux_sym_5 w c * aux_sym_2 D w c ^ 2) ^ 2 = aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (aux_sym w c ^ 4 * aux_sym w c ^ 8) := h1
        _ = (X * aux_sym w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have aux_sym_8470 : aux_sym w c * aux_sym_2 D w c * aux_sym_6281 D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs aux_sym_3145 aux_sym_514 hc3 hb hR.1.le hla
      have hE : w (aux_sym_2142 D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold aux_sym_2658; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) h_step_47722.le))
    · have h1 : (aux_sym w c * aux_sym_2 D w c) ^ 2 * aux_sym w c ^ 6 ≤ X * aux_sym w c ^ 6 := by
        calc (aux_sym w c * aux_sym_2 D w c) ^ 2 * aux_sym w c ^ 6 = aux_sym_5 w c * aux_sym_2 D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * aux_sym w c ^ 6 := h_step_42629
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc aux_sym w c * aux_sym_2 D w c * aux_sym_6281 D w δ c 2 ≤ aux_sym w c * aux_sym_2 D w c * (aux_sym w c * aux_sym_2 D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (aux_sym w c * aux_sym_2 D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : aux_sym_6281 D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (aux_sym_6281 D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact h_step_54353
    · calc aux_sym_6281 D w δ c 2 ^ 2 = aux_sym_6281 D w δ c 2 * aux_sym_6281 D w δ c 2 := sq _
        _ < aux_sym w c * aux_sym_2 D w c * aux_sym_6281 D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := aux_sym_8470
  have h_step_13830 : aux_sym_8363 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ h_step_33569
    have h := Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k c)) (Finset.mem_univ 0)
    have hk : aux_sym_634 0 c = c := by simp [aux_sym_634]
    simp only [hk] at h
    exact h
  have hG := h_step_26352 c hs h_step_14694 aux_sym_514 hc3 hla X h_step_13830
  rw [hm] at hG
  have h_step_43411 : aux_sym_2030 D w c * aux_sym_2 D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left h_step_54353 h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : aux_sym_5 w c * aux_sym w c * aux_sym_2 D w c ^ 2 * aux_sym w c ^ 6 ≤ aux_sym w c ^ 7 * X * aux_sym w c ^ 6 := by
        calc aux_sym_5 w c * aux_sym w c * aux_sym_2 D w c ^ 2 * aux_sym w c ^ 6
            = aux_sym w c ^ 7 * (aux_sym_5 w c * aux_sym_2 D w c ^ 2) := by rw [pow_succ' (aux_sym w c) 6]; ac_rfl
          _ ≤ aux_sym w c ^ 7 * (X * aux_sym w c ^ 6) := mul_le_mul_of_nonneg_left h_step_42629 zero_le
          _ = aux_sym w c ^ 7 * X * aux_sym w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left h_step_54353 (pow_lt_one₀ zero_le hem (by norm_num)))
  have h_step_33657 : w (aux_sym_68 D c 2 3) / aux_sym_4 w c ^ 2 * aux_sym_2 D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (aux_sym w c ^ 6 * aux_sym_2030 D w c) (aux_sym_5 w c * aux_sym_2 D w c / aux_sym w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le h_step_46769) h_step_43411
    · have h1 : aux_sym_5 w c * aux_sym_2 D w c / aux_sym w c * aux_sym_2 D w c * aux_sym w c ≤
          X * aux_sym w c ^ 5 * aux_sym w c := by
        calc aux_sym_5 w c * aux_sym_2 D w c / aux_sym w c * aux_sym_2 D w c * aux_sym w c = aux_sym_5 w c * aux_sym_2 D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * aux_sym w c ^ 6 := h_step_42629
          _ = X * aux_sym w c ^ 5 * aux_sym w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right h_step_54353 (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : aux_sym_6 D w c * aux_sym_2 D w c < X := by
    show max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) / aux_sym_4 w c ^ 2 * aux_sym_2 D w c < X
    rcases max_choice (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) with h | h <;> rw [h]
    · exact h_step_43411
    · exact h_step_33657
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem aux_lt_lem_337 {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | aux_sym_989
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr aux_sym_989) ha) hb

theorem eq_of_valuation_lem_263 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem aux_lt_lem_996 {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (h_step_54353 : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (aux_lt_lem_337 (pow_lt_one₀ zero_le hm (by norm_num)) hX h_step_54353)

theorem lt_of_valuation_derivation_lem_34 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h_step_6701 : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c → w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (aux_sym_68 D c 0 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      w (aux_sym_68 D c 2 3) / aux_sym_4 w c ^ 2 ≤ max (aux_sym w c ^ 6 * aux_sym_2030 D w c) (aux_sym_5 w c * aux_sym_2 D w c / aux_sym w c))
    (h_step_26352 : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 0) < aux_sym_4 w c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 → ∀ X : Γ, aux_sym_8363 D w δ c ≤ w 2 * X →
      aux_sym_2030 D w c * aux_sym_2 D w c ≤ max (w 2 * X) (max ((w (c 0) / aux_sym_4 w c) ^ 7 * aux_sym_6281 D w δ c 2 ^ 2)
        (aux_sym_5 w c * (w (c 0) / aux_sym_4 w c) * aux_sym_2 D w c ^ 2)))
    (h_step_10372 : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 1) < aux_sym_4 w c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      w (aux_sym_68 D c 0 2) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 → ∀ X : Γ, aux_sym_8363 D w δ (aux_sym_634 1 c) ≤ w 2 * X →
      aux_sym_2030 D w c * aux_sym_2 D w c ≤ max (w 2 * X) (max ((w (c 1) / aux_sym_4 w c) ^ 7 * aux_sym_6281 D w δ c 3 ^ 2)
        (aux_sym_5 w c * (w (c 1) / aux_sym_4 w c) * aux_sym_2 D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, aux_sym_9970 D c → w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c →
      aux_sym_6281 D w δ c 3 ≤ max (aux_sym_6281 D w δ c 2) (aux_sym_2030 D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (hem : aux_sym w c < 1)
    (hR : aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c ∧ aux_sym_6281 D w δ c 2 < aux_sym w c * aux_sym_2 D w c)
    (aux_sym_3145 : w (c 0) ≠ w (c 1))
    (hz : aux_sym_2658 D w δ c = X ^ 2)
    (hd : ¬ aux_sym_2658 D w δ c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2)
    (h_step_33569 : finsetDef_69 D w δ c ≤ w 2 * X) :
    (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, h_step_46135⟩ := hR
  have aux_sym_8036 : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < aux_sym_4 w c := lt_of_lt_of_le (zero_lt_iff.mpr (aux_sym_8036 0)) (hle 0)
  have h_step_7172 : max (w (c 0)) (w (c 1)) / aux_sym_4 w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := (div_lt_one₀ hN).mp h_step_7172
  have h_step_25897 : w (c 0) < aux_sym_4 w c := lt_of_le_of_lt (le_max_left _ _) hM
  have h_step_23923 : w (c 1) < aux_sym_4 w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have h_step_41736 : w (c 1 ^ 8 - c 0 ^ 8) < aux_sym_4 w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ h_step_23923 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h_step_25897 zero_le (by norm_num))
  have hA : w (c 2) = aux_sym_4 w c → w (c 3) = aux_sym_4 w c := by
    intro he
    by_contra h3
    have h_step_54981 : w (c 3) < aux_sym_4 w c := lt_of_le_of_ne (hle 3) h3
    have aux_sym_6589 : w (c 3 ^ 8 - c 2 ^ 8) = aux_sym_4 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h_step_54981 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at aux_sym_6589
    exact absurd aux_sym_6589 (ne_of_lt h_step_41736)
  have hB : w (c 3) = aux_sym_4 w c → w (c 2) = aux_sym_4 w c := by
    intro he
    by_contra h2'
    have h_step_8682 : w (c 2) < aux_sym_4 w c := lt_of_le_of_ne (hle 2) h2'
    have aux_sym_6589 : w (c 3 ^ 8 - c 2 ^ 8) = aux_sym_4 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h_step_8682 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at aux_sym_6589
    exact absurd aux_sym_6589 (ne_of_lt h_step_41736)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : aux_sym_4 w c = w (c i) := hi
  obtain ⟨h_step_1831, h_step_28678⟩ : w (c 2) = aux_sym_4 w c ∧ w (c 3) = aux_sym_4 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt h_step_25897)
    · exact absurd hi' (ne_of_gt h_step_23923)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (aux_sym_246 c) = max (w (c 0)) (w (c 1)) ^ 8 := eq_of_valuation_lem_263 w _ _ aux_sym_3145
  have hnb : aux_sym_5 w c = aux_sym w c ^ 8 := by
    unfold aux_sym_5 aux_sym; rw [hbe, div_pow]
  have hE : aux_sym w c * aux_sym_2 D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have h_step_16991 : aux_sym w c ≠ 0 := left_ne_zero_of_mul hE
  have h_step_20981 : aux_sym_2 D w c ≠ 0 := right_ne_zero_of_mul hE
  have h_step_15944 : aux_sym w c ≤ 1 := hem.le
  have h_step_18870 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact aux_lt_lem_337 h2 h2.le one_ne_zero
  have hpos : aux_sym_7 D w c = (aux_sym w c * aux_sym_2 D w c) ^ 4 := by
    have hmax : max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) = aux_sym w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le h_step_18870.le)
    unfold aux_sym_7
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ h_step_16991) (pow_ne_zero _ h_step_16991)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (aux_sym w c ^ 4) (aux_sym_2 D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (aux_sym w c * aux_sym_2 D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : aux_sym_7 D w c ≤ X ^ 2 := by
      rw [← hz]; unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (aux_sym w c * aux_sym_2 D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have h_step_9652 : w (aux_sym_68 D c 2 3) / aux_sym_4 w c ^ 2 ≤
      max (aux_sym w c ^ 6 * aux_sym_2030 D w c) (aux_sym w c ^ 7 * aux_sym_2 D w c) := by
    have h := hAF c hs h_step_1831 h_step_28678
    rwa [hnb, (pow_succ (aux_sym w c) 7 : aux_sym w c ^ 8 = aux_sym w c ^ 7 * aux_sym w c), mul_right_comm,
      mul_div_cancel_right₀ _ h_step_16991] at h
  have h_step_15192 : w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    have hN2 : 0 < aux_sym_4 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt h_step_9652 (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h_step_15944))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le h_step_15944))
    · exact aux_lt_lem_337 (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl h_step_20981
  have hr0 : w (c 0) / aux_sym_4 w c ≤ aux_sym w c := by
    unfold aux_sym
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (aux_sym_4 w c)⁻¹
  have hr1 : w (c 1) / aux_sym_4 w c ≤ aux_sym w c := by
    unfold aux_sym
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (aux_sym_4 w c)⁻¹
  have h_step_16009 : ∀ k, aux_sym_8363 D w δ (aux_sym_634 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D w δ (aux_sym_634 k c)) (Finset.mem_univ k)) h_step_33569
  have aux_sym_9572 : w 2 * X < X := aux_lt_lem_337 h2 le_rfl hX
  have h_step_35135 : aux_sym_2030 D w c * aux_sym_2 D w c < X := by
    rcases lt_or_gt_of_ne aux_sym_3145 with h | h
    · have hla := (h_step_6701 c hs h_step_1831 h_step_28678 hpn h_step_15192).1 h.le
      refine lt_of_le_of_lt (h_step_26352 c hs h_step_25897 h_step_1831 h_step_28678 hla X (h_step_16009 0)) (max_lt aux_sym_9572 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 h_step_15944)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ h_step_46135 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact aux_lt_lem_996 hem hr0 hXE hX
    · have hla := (h_step_6701 c hs h_step_1831 h_step_28678 hpn h_step_15192).2 h.le
      have aux_sym_1236 : aux_sym_6281 D w δ c 3 < aux_sym w c * aux_sym_2 D w c :=
        lt_of_le_of_lt (hAI c hs h_step_1831 h_step_28678) (max_lt h_step_46135 hpn)
      refine lt_of_le_of_lt (h_step_10372 c hs h_step_23923 h_step_1831 h_step_28678 hla X (h_step_16009 1)) (max_lt aux_sym_9572 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 h_step_15944)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ aux_sym_1236 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact aux_lt_lem_996 hem hr1 hXE hX
  have h_step_16054 : aux_sym_6 D w c * aux_sym_2 D w c < X := by
    unfold aux_sym_6
    rcases max_choice (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) with h | h <;> rw [h]
    · exact h_step_35135
    · refine lt_of_le_of_lt (mul_le_mul_left h_step_9652 _) ?_
      rcases max_choice (aux_sym w c ^ 6 * aux_sym_2030 D w c) (aux_sym w c ^ 7 * aux_sym_2 D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h_step_15944)) h_step_35135
      · have he : aux_sym w c ^ 7 * aux_sym_2 D w c * aux_sym_2 D w c =
            aux_sym w c ^ 5 * (aux_sym w c * aux_sym_2 D w c) ^ 2 := by
          rw [mul_pow, sq (aux_sym_2 D w c), (pow_add (aux_sym w c) 5 2 : aux_sym w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact aux_lt_lem_337 (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ h_step_16054 zero_le two_ne_zero

end AuxNs2542

theorem AuxNs2542 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X) :
    (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have h_step_39173 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  by_cases hd : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤
      (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) *
        aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [eq_of_valuation_derivation_lem_105 D S.aux_sym_6643 S.δ0 _ hd] at hN
    exact aux_lt_lem_1013 h_step_39173 hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have h_step_2799 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) (i, s)) :=
      (h_step_24630 K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) h_step_39173 S.aux_sym_1668 hζ hs (i, s)).1
    have h_step_33569 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X := by
      unfold auxDef_5415 at hN
      rwa [if_neg hd] at hN
    have h_step_41257 := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_181 D S.aux_sym_6643 S.δ0 aux_sym_9300 h_step_39173 S.aux_sym_1668
    have hAB := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_341 D S.aux_sym_6643 S.δ0 S.aux_sym_1668
    have hAC := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_388 D S.aux_sym_6643 S.δ0 h_step_41257 hAB h_step_39173 S.aux_sym_1668
    have hAD := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_30 D S.aux_sym_6643 S.δ0 h_step_41257 hAB h_step_39173 S.aux_sym_1668
    have h_step_6701 := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_274 D S.aux_sym_6643
    have hAF := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_325 D S.aux_sym_6643
    have h_step_26352 := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_369 D S.aux_sym_6643 S.δ0
    have h_step_10372 := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_63 D S.aux_sym_6643 S.δ0
    have hAI := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.le_of_valuation_derivation_lem_24 D S.aux_sym_6643 S.δ0 aux_sym_9300 h_step_39173 S.aux_sym_1668
    by_cases hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [aux_sym_644, if_pos hem] at hR'
      by_cases aux_sym_3145 : S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s) 0) = S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s) 1)
      · exact aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.lt_of_valuation_derivation_lem_33 D S.aux_sym_6643 S.δ0 hAD h_step_6701 hAF h_step_26352 h_step_39173 X hX _ h_step_2799 hem hR' aux_sym_3145
          h2 hd h_step_33569
      · exact aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.lt_of_valuation_derivation_lem_34 D S.aux_sym_6643 S.δ0 h_step_6701 hAF h_step_26352 h_step_10372 hAI h_step_39173 X hX _ h_step_2799 hem hR'
          aux_sym_3145 h2 hd h_step_33569
    · have hR' := hR
      rw [aux_sym_644, if_neg hem] at hR'
      exact aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs2542.lt_of_valuation_derivation_lem_65 D S.aux_sym_6643 S.δ0 hAC hAD h_step_6701 h_step_39173 X hX _ h_step_2799 hem hR' h2 hd h_step_33569

theorem eq_of_valuation_lem_166 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [aux_sym_4, Fin.univ_succ, max_assoc]

theorem eq_of_valuation_lem_21 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
  rw [eq_of_valuation_lem_166, eq_of_valuation_lem_166]
  exact max_comm _ _

theorem eq_of_valuation_lem_106 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w h_step_21241, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_step_21241, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem lt_of_valuation_derivation_lem_67 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : aux_sym_9970 D b)
    (hn : aux_sym_5 w b ≠ aux_sym_43 w b ^ 8) (s : Bool) : aux_sym_5 w (aux_sym_389 s b) < aux_sym w (aux_sym_389 s b) ^ 8 := by
  have h_step_43565 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by unfold aux_sym_246; linear_combination hs.eq
  have aux_sym_1930 : aux_sym_4 w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, eq_of_valuation_lem_166]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < aux_sym_4 w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ aux_sym_1930)
  have hle : aux_sym_5 w b ≤ aux_sym_43 w b ^ 8 := by
    unfold aux_sym_5 aux_sym_43; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have aux_sym_3145 : w (aux_sym_246 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (aux_sym_246 b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [h_step_43565]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : aux_sym_5 w b < aux_sym_43 w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < aux_sym_4 w b := zero_lt_iff.mpr aux_sym_1930
  have h_step_45983 : aux_sym_43 w b ≤ aux_sym w b := by
    unfold aux_sym_43 aux_sym; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have h_step_19931 : aux_sym_43 w b ≤ aux_sym w (aux_sym_648 b) := by
    unfold aux_sym_43 aux_sym; rw [eq_of_valuation_lem_21]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have h_step_44529 : aux_sym_5 w (aux_sym_648 b) = aux_sym_5 w b := by
    unfold aux_sym_5; rw [eq_of_valuation_lem_21]
    rw [show aux_sym_246 (aux_sym_648 b) = aux_sym_246 b from h_step_43565.symm]
  cases s
  · show aux_sym_5 w b < aux_sym w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le h_step_45983 8)
  · show aux_sym_5 w (aux_sym_648 b) < aux_sym w (aux_sym_648 b) ^ 8
    rw [h_step_44529]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le h_step_19931 8)

theorem le_of_valuation_lem_424 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem le_of_valuation_lem_464 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem le_of_valuation_lem_52 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : aux_sym_49 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using le_of_valuation_lem_464 hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (le_of_valuation_lem_424 hA (pow_ne_zero _ hh) hh) ih)

theorem of_derivation_lem_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : aux_sym_9970 D c) (two : (2 : F) ≠ 0) :
    aux_sym_2142 D δ c - aux_sym_2142 D δ (aux_sym_648 c) =
      aux_sym_1755 D c * (δ (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (aux_sym_246 c / c 1 ^ 8) / (aux_sym_246 c / c 1 ^ 8)) -
      (4 * derivationDef_55 D c + 8 * aux_sym_1755 D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (aux_sym_648 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have aux_sym_4153 : aux_sym_648 c 1 = c 3 := rfl
  have aux_sym_8664 : aux_sym_648 c 3 = c 1 := rfl
  unfold aux_sym_2142
  rw [hba, hla, aux_sym_4153, aux_sym_8664]
  unfold symbol
  generalize δ (aux_sym_246 c / c 3 ^ 8) = x1
  generalize δ (aux_sym_246 c / c 1 ^ 8) = aux_sym_9368
  generalize δ (c 1 / c 3) = aux_sym_2778
  generalize δ (c 3 / c 1) = y2
  simp only [aux_sym_1755, derivationDef_55, lam, aux_sym_68, aux_sym_246, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem lt_of_valuation_lem_146 {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (aux_sym_5848 : w 2 < 1) (he1 : w e1 ≤ w 2) (aux_sym_5187 : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have h_step_13367 : w 2 ≤ 1 := aux_sym_5848.le
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl h_step_13367) (by rw [mul_one]; exact h_step_13367)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' h_step_18870 le_rfl) (le_trans aux_sym_5187 h_step_13367)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem lt_of_valuation_derivation_lem_84 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (aux_sym_5848 : w 2 < 1) (hA : aux_sym_49 2 w δ) (two : (2 : F) ≠ 0) (hs : aux_sym_9970 D c)
    (hE : w (2 * aux_sym_1755 D c) < X) (hT : w (derivationDef_55 D c) < X) :
    w (aux_sym_2142 D δ c - aux_sym_2142 D δ (aux_sym_648 c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : aux_sym_246 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have h_step_269 : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have h_step_23650 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : aux_sym_246 c / c 1 ^ 8 = aux_sym_246 c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (aux_sym_246 c / c 1 ^ 8) / (aux_sym_246 c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := le_of_valuation_lem_424 hA hg1 (pow_ne_zero 8 h_step_269)
    have hp := le_of_valuation_lem_52 hA h_step_269 8
    push_cast at hp
    have e : δ (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (aux_sym_246 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (aux_sym_246 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (aux_sym_246 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (aux_sym_246 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have aux_sym_5187 : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := le_of_valuation_lem_424 hA h_step_23650 h_step_269
    have h_step_11541 : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [h_step_11541, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_valuation_lem_464 hA) hm)
  rw [of_derivation_lem_41 D δ hs two]
  exact lt_of_valuation_lem_146 w X _ _ _ _ aux_sym_5848 he1 aux_sym_5187 hE hT

theorem lt_of_valuation_derivation_lem_48 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (aux_sym_5848 : w 2 < 1) (two : (2 : F) ≠ 0) (hs : aux_sym_9970 D c) (hR : aux_sym_644 D w δ c)
    (h2 : aux_sym_2658 D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2)
    (hnb : aux_sym_5 w c < aux_sym w c ^ 8) : w (2 * aux_sym_1755 D c) < X ∧ w (derivationDef_55 D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := eq_of_valuation_lem_166 w c
  have aux_sym_1930 : aux_sym_4 w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < aux_sym_4 w c := zero_lt_iff.mpr aux_sym_1930
  have h_step_41068 : w (aux_sym_246 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold aux_sym_5 aux_sym at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ aux_sym_1930))] at hnb
  have aux_sym_3145 : w (c 0) = w (c 1) := eq_of_valuation_lem_106 w h_step_41068
  have h_step_17304 : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [aux_sym_3145, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
    unfold aux_sym_644 at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := by
        unfold aux_sym at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold aux_sym at he
      rw [eq_of_valuation_lem_21, div_eq_iff aux_sym_1930, one_mul] at he
      exact he
  have h_step_43565 : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by unfold aux_sym_246; linear_combination hs.eq
  have h_step_41318 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← h_step_43565, h23]
    exact h_step_41068.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = aux_sym_4 w c := by rw [← h23, eq_of_valuation_lem_106 w h_step_41318, max_self]
  have hem : aux_sym w c = w (c 1 / c 3) := by unfold aux_sym; rw [h_step_17304, map_div₀, hc3]
  have h_step_28821 : aux_sym_5 w c = w (aux_sym_246 c / c 3 ^ 8) := by unfold aux_sym_5; rw [map_div₀, map_pow, hc3]
  have h_step_52177 : aux_sym w c ≤ 1 := by
    unfold aux_sym; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < aux_sym_4 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ aux_sym_1930)
  have hep : w (aux_sym_68 D c 3 1 / c 3 ^ 2) ≤ aux_sym_2 D w c := by
    unfold aux_sym_2; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have h_step_55948 : w (aux_sym_68 D c 1 0 / c 3 ^ 2) ≤ aux_sym_6 D w c := by
    unfold aux_sym_6; rw [map_div₀, map_pow, hc3]
    have : w (aux_sym_68 D c 1 0) = w (aux_sym_68 D c 0 1) := by
      rw [show aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 by unfold aux_sym_68; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have h_step_13426 : aux_sym_6 D w c * aux_sym_2 D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have aux_sym_8526 : derivationDef_55 D c = (aux_sym_68 D c 3 1 / c 3 ^ 2) * (aux_sym_68 D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold derivationDef_55 lam; field_simp
    have h_step_44633 : w (c 0 / c 1) = 1 := by rw [map_div₀, aux_sym_3145, div_self (hc 1)]
    rw [aux_sym_8526, map_mul, map_mul, map_mul, map_pow, h_step_44633, one_pow, mul_one, ← hem]
    calc _ ≤ aux_sym_2 D w c * aux_sym_6 D w c * 1 := mul_le_mul' (mul_le_mul' hep h_step_55948) h_step_52177
      _ = aux_sym_6 D w c * aux_sym_2 D w c := by rw [mul_one, mul_comm]
      _ < X := h_step_13426
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
    have h_step_39703 : w (aux_sym_68 D c 3 1) ≤ w (aux_sym_68 D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have h_step_30718 : w (aux_sym_68 D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.aux_sym_8187 3 1 (by decide))
    have h_step_5230 : 0 < w (aux_sym_68 D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr h_step_30718) h_step_39703
    have h_step_1237 : aux_sym_68 D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp h_step_5230.ne'
    have h_step_46342 : aux_sym_2 D w c = w (aux_sym_68 D c q.1 q.2 / c 3 ^ 2) := by
      unfold aux_sym_2; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have h_step_18870 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl aux_sym_5848.le) (by rw [mul_one]; exact aux_sym_5848)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) = w Mf := by
      rcases le_total (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨aux_sym_246 c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, h_step_28821]⟩
    obtain ⟨Mf, h_step_17938, h_step_54861⟩ := hMf
    have h_step_12367 : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← h_step_54861, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ h_step_18870)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : aux_sym_7 D w c = w ((aux_sym_68 D c q.1 q.2 / c 3 ^ 2) ^ 4 * (aux_sym_246 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold aux_sym_7; rw [h_step_54861, h_step_46342, h_step_28821, hem]; simp only [map_div₀, map_mul, map_pow]
    have h_step_46366 : aux_sym_7 D w c ≤ X ^ 2 := by
      rw [← h2]; unfold aux_sym_2658; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h_step_31068 : w (aux_sym_68 D c 3 1 / aux_sym_68 D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ h_step_5230, one_mul]; exact h_step_39703
    have h_step_53198 : (2 * aux_sym_1755 D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (aux_sym_68 D c q.1 q.2 / c 3 ^ 2) ^ 4 * (aux_sym_246 c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (aux_sym_68 D c 3 1 / aux_sym_68 D c q.1 q.2) ^ 4 := by
      unfold aux_sym_1755 lam; field_simp
    have e : w (2 * aux_sym_1755 D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        aux_sym_7 D w c * w Mf * w (aux_sym_68 D c 3 1 / aux_sym_68 D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w h_step_53198
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * aux_sym_1755 D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc aux_sym_7 D w c * w Mf * w (aux_sym_68 D c 3 1 / aux_sym_68 D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' h_step_46366 le_rfl) (pow_le_one₀ zero_le h_step_31068)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left h_step_12367 hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem alg_hom_lt_of_derivation_lem_16 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X) :
    aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have h_step_10735 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_step_10688 := h_step_24630 K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) aux_sym_5848 S.aux_sym_1668 h_step_10735 hs (i, s)
  have h_step_43592 : aux_sym_9970 D (aux_sym_425 (algebraMap K F z) i a) :=
    (h_step_24630 K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) aux_sym_5848 S.aux_sym_1668 h_step_10735 hs (i, false)).1
  have hSc := h_step_10688.1
  obtain ⟨h_step_27243, heF⟩ := ne_of_valuation_derivation_lem_3 aux_sym_5944 hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) <
      aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 := lt_of_valuation_derivation_lem_67 h_step_43592 h_step_27243 s
  refine ⟨hnb, ?_⟩
  have hle : S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold aux_sym_2658; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have aux_sym_8036 : S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := AuxNs2542 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF true hR h2 hN
      obtain ⟨hE, hT⟩ := lt_of_valuation_derivation_lem_48 D S.aux_sym_6643 S.δ0 _ X aux_sym_5848 two hSc hR h2 hX hA hnb
      have hd := lt_of_valuation_derivation_lem_84 D S.aux_sym_6643 S.δ0 _ X aux_sym_5848 S.aux_sym_1668 two hSc hE hT
      have h_step_30052 : aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, true)) = aux_sym_425 (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [h_step_30052] at hd
      intro heq
      apply heF
      have e : aux_sym_2142 D S.δ0 (aux_sym_425 (algebraMap K F z) i a) =
          aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, true)) -
            (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, true)) -
              aux_sym_2142 D S.δ0 (aux_sym_425 (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' aux_sym_8036) zero_le two_ne_zero

theorem le_of_valuation_derivation_lem_275 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : aux_sym_7 D w c = X ^ 2) (hem : aux_sym w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2) :
    aux_sym_5 w c ≤ w 4 * aux_sym w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < aux_sym_5 w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : aux_sym_2 D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [aux_sym_7, h0]
  have hmax : max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) = aux_sym_5 w c := max_eq_left hlt.le
  have hden : 0 < aux_sym w c ^ 4 * aux_sym_5 w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 = X ^ 2 * (aux_sym w c ^ 4 * aux_sym_5 w c) := by
    have h := hpos
    unfold aux_sym_7 at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 ≤
      (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 * (aux_sym w c ^ 4 * aux_sym_5 w c) := by
    rw [heq]
    gcongr
  have hq : 0 < aux_sym_2 D w c ^ 4 * aux_sym_5 w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 = (aux_sym_2 D w c ^ 4 * aux_sym_5 w c) * aux_sym_5 w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 * (aux_sym w c ^ 4 * aux_sym_5 w c) =
      (aux_sym_2 D w c ^ 4 * aux_sym_5 w c) * (w 4 * aux_sym w c ^ 8) := by
    rw [h4, show aux_sym w c ^ 8 = aux_sym w c ^ 4 * aux_sym w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace AuxNs4820

theorem of_derivation_lem_119 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    aux_sym_14 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      aux_sym_68 D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * aux_sym_68 D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [aux_sym_14, symbol, aux_sym_68, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have aux_sym_7858 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [aux_sym_7858]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_276 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : aux_sym_49 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (aux_sym_14 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (aux_sym_68 D g 3 1) * w (g 2)) (w (g 1) * w (aux_sym_68 D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [of_derivation_lem_119 D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (aux_sym_68 D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (aux_sym_68 D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (aux_sym_68 D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (aux_sym_68 D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem le_of_valuation_lem_138 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem le_of_valuation_lem_243 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (u v : F) (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu aux_sym_6589)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem le_of_valuation_lem_302 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using le_of_valuation_lem_138 w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (le_of_valuation_lem_243 w δ hap _ _ (pow_ne_zero _ hy) hy)
      (le_of_valuation_lem_302 w δ hap y hy n))

theorem le_of_valuation_lem_467 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h_step_35764 : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx h_step_35764
    have h1 := le_of_valuation_lem_243 w δ hap (x / y ^ 8) (y ^ 8) hq h_step_35764
    rw [div_mul_cancel₀ x h_step_35764] at h1
    have h2 := le_of_valuation_lem_302 w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := le_of_valuation_lem_243 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_valuation_lem_138 w δ hap) h)

theorem lt_of_valuation_lem_9 {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (h_step_38062 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (h_step_11403 : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have h_step_40752 : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have aux_sym_5173 : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, h_step_40752, one_pow]
  have aux_sym_6653 : 0 < d := lt_of_le_of_lt zero_le' h_step_38062
  have aux_sym_1538 : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (aux_sym_5173 3).le
        (aux_sym_5173 2).le) h_step_40752.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have h_step_21241 : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ h_step_38062, sq]
  have h_step_12493 : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left aux_sym_6653 aux_sym_1538
  have aux_sym_5488 : 0 < d ^ 2 := pow_pos aux_sym_6653 2
  have h_step_29834 : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [h_step_21241]; exact h_step_12493)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (aux_sym_5173 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h_step_38062
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h_step_38062
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [h_step_11403, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with h_step_24134
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [h_step_24134]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS h_step_29834
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [h_step_24134]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, aux_sym_5173, one_mul]
  rw [hw, h_step_21241]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (aux_sym_5173 8).le (map_one w).le
    have h_step_17156 : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, h_step_21241]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans h_step_12493 aux_sym_1538)
    rw [map_mul, h_step_21241]
    exact mul_lt_of_lt_one_right aux_sym_5488 h_step_17156
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right h_step_38062 aux_sym_6653
  have aux_sym_9222 : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ aux_sym_6653
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have aux_sym_8421 : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu aux_sym_6653)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) aux_sym_9222) aux_sym_8421

theorem eq_of_valuation_lem_300 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_step_21241, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem eq_of_valuation_lem_236 {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : aux_sym_4 w g = N := by
  unfold aux_sym_4
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem eq_of_valuation_lem_255 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem lt_of_valuation_lem_53 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (h_step_21241 : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := eq_of_valuation_lem_255 w h2 x h
  have b := eq_of_valuation_lem_255 w h2 (x ^ 2) a
  have c := eq_of_valuation_lem_255 w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at h_step_21241
  exact lt_irrefl _ h_step_21241

theorem lt_of_valuation_derivation_lem_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (aux_sym_3145 : w (aux_sym_68 D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D g q.1 q.2))
    (h23 : w (aux_sym_68 D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D g q.1 q.2)) :
    (∀ k, w (g k) = aux_sym_4 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = aux_sym_2 D w g := by
  have hnA := eq_of_valuation_lem_236 w g N hN
  have aux_sym_6804 : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have h_step_16365 : 0 < N := zero_lt_iff.mpr aux_sym_6804
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply lt_of_valuation_lem_53 w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ h_step_16365]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos h_step_16365 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero aux_sym_6804 aux_sym_6804
    have key : ∀ i j, w (aux_sym_68 D g i j) = w (u j - u i) := by
      intro i j
      have e : aux_sym_68 D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [aux_sym_68, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have aux_sym_7333 : 0 < M := lt_of_le_of_lt zero_le aux_sym_3145
    have h31 : w (aux_sym_68 D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact aux_sym_3145
        · show w (u 1 - u 1) < M
          simp [aux_sym_7333]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have aux_sym_3246 : M < M := by
        rw [Finset.sup_lt_iff (by simpa using aux_sym_7333)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ aux_sym_3246
    rw [lam, map_div₀, map_mul, h31, hN, hN, aux_sym_2, hnA, sq]

theorem lt_of_valuation_derivation_lem_47 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (h2 : w 2 < 1) (hem : ¬ aux_sym w c < 1)
    (hR : aux_sym w (aux_sym_648 c) = 1 ∧ aux_sym_5 w c < 1 ∧ aux_sym_6 D w c < aux_sym_2 D w c ∧ aux_sym_9735 D w δ c < aux_sym_2 D w c) :
    ∀ g ∈ ({c, aux_sym_648 c} : Set (Fin 4 → F)), (∀ k, w (g k) = aux_sym_4 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = aux_sym_2 D w g := by
  have aux_sym_8036 := hs.ne
  set N := aux_sym_4 w c with h_step_50861
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (aux_sym_8036 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have h_step_16365 : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have aux_sym_6804 : N ≠ 0 := h_step_16365.ne'
  have hbe : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold aux_sym_246
    linear_combination hs.eq
  have hb : w (aux_sym_246 c) < N ^ 8 := by
    have h := hR.2.1
    unfold aux_sym_5 at h
    rwa [div_lt_one₀ (pow_pos h_step_16365 8)] at h
  have h_step_51421 : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold aux_sym
    rw [div_lt_one₀ h_step_16365]
    exact hlt
  obtain ⟨h0, h1⟩ := eq_of_valuation_lem_300 w (c 0) (c 1) N (by unfold aux_sym_246 at hb; exact hb) h_step_51421
  have hac : ∀ i, aux_sym_648 c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have h_step_38127 : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold aux_sym at h
    have h_step_55367 : 0 < aux_sym_4 w (aux_sym_648 c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq h_step_55367.ne'] at h
    change max (w (c 2)) (w (c 3)) = aux_sym_4 w (aux_sym_648 c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := eq_of_valuation_lem_300 w (c 2) (c 3) N (by rw [← hbe]; exact hb) h_step_38127
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold aux_sym_6 aux_sym_2 at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos h_step_16365 2)] at hnn
  have hpa : ∀ i j, aux_sym_68 D (aux_sym_648 c) (i + 2) (j + 2) = aux_sym_68 D c i j := by
    intro i j
    simp only [aux_sym_68, hac]
  have h_step_24407 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact lt_of_valuation_derivation_lem_46 D w g N h2 aux_sym_8036 hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have h_step_39727 : aux_sym_68 D (aux_sym_648 c) 0 1 = aux_sym_68 D c 2 3 := hpa 2 3
    have h_step_23490 : aux_sym_68 D (aux_sym_648 c) 2 3 = aux_sym_68 D c 0 1 := hpa 0 1
    refine lt_of_valuation_derivation_lem_46 D w (aux_sym_648 c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact aux_sym_8036 _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold aux_sym_246 at hb
      exact hb
    · rw [h_step_39727]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn h_step_24407)
    · rw [h_step_23490]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn h_step_24407)

theorem lt_of_valuation_lem_60 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have h_step_21241 : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h_step_21241)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem lt_of_valuation_lem_142 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have h_step_40752 : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' h_step_40752 k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) h_step_40752)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem lt_of_valuation_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : aux_sym_9970 D c)
    (h2 : w 2 < 1) (hem : ¬ aux_sym w c < 1)
    (hu : ∀ g ∈ ({c, aux_sym_648 c} : Set (Fin 4 → F)), (∀ k, w (g k) = aux_sym_4 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = aux_sym_2 D w g)
    (hpos : aux_sym_7 D w c = X ^ 2) (hlt : w 4 * aux_sym w c ^ 8 < aux_sym_5 w c)
    (aux_sym_4104 : w (aux_sym_2142 D δ c) ^ 2 < X ^ 2)
    (hcc : w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) ≤ w 2 * max (w (aux_sym_1755 D c))
      (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) -
        8 * aux_sym_1755 D c))) :
    ∀ g ∈ ({c, aux_sym_648 c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = aux_sym_2 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (aux_sym_2142 D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have aux_sym_8036 := hs.ne
  obtain ⟨hu0, h_step_43800, h_step_17229⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, h_step_22731⟩ := hu (aux_sym_648 c) (Set.mem_insert_of_mem _ rfl)
  have hnA : aux_sym_4 w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 0)
  have h_step_24993 : 0 < aux_sym_4 w c := zero_lt_iff.mpr hnA
  have h_step_15944 : aux_sym w c = 1 := by
    unfold aux_sym
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [h_step_15944, one_pow, mul_one] at hlt
  have h_step_48287 : aux_sym_246 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := aux_sym_8036 3
    unfold aux_sym_246
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have h_step_27275 : aux_sym_246 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := aux_sym_8036 1
    unfold aux_sym_246
    rw [div_pow]
    field_simp
  have h_step_37779 : aux_sym_5 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold aux_sym_5
    rw [h_step_48287, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have h_step_44529 : aux_sym_5 w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold aux_sym_5
    rw [h_step_27275, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨aux_sym_5852, h_step_48128⟩ := lt_of_valuation_lem_60 w (c 2 / c 3) (h_step_37779 ▸ hlt)
  obtain ⟨aux_sym_9466, h_step_45589⟩ := lt_of_valuation_lem_60 w (c 0 / c 1) (h_step_44529 ▸ hlt)
  have h_step_38701 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← h_step_45589, ← h_step_44529, h_step_37779, h_step_48128]
  have aux_sym_1538 : w ((c 2 / c 3) ^ 4 - 1) < 1 := lt_of_valuation_lem_142 w _ h_step_43800
  have aux_sym_6653 : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le aux_sym_5852
  have h_step_53090 : aux_sym_5 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have h_step_41741 : lam D c ≠ 0 :=
    div_ne_zero (hs.aux_sym_8187 3 1 (by decide)) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have h_step_20981 : 0 < aux_sym_2 D w c := by
    rw [← h_step_17229]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_step_41741)
  have h_step_55665 : 0 < aux_sym_2 D w c ^ 2 := pow_pos h_step_20981 2
  have h_step_7183 : lam D (aux_sym_648 c) = - lam D c := by
    unfold lam aux_sym_68 aux_sym_648
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have h_step_6321 : aux_sym_2 D w (aux_sym_648 c) = aux_sym_2 D w c := by
    rw [← h_step_22731, h_step_7183, Valuation.map_neg, h_step_17229]
  have hX : X = aux_sym_2 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : aux_sym_7 D w c = aux_sym_2 D w c ^ 4 * aux_sym_5 w c := by
      unfold aux_sym_7
      simp only [h_step_15944, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ h_step_53090]
    rw [hp, h_step_37779, h_step_48128] at hpos
    have e : X ^ 2 = (aux_sym_2 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have h_step_54353 : 0 < X := by rw [hX]; exact mul_pos h_step_55665 aux_sym_6653
  have h_step_7328 : w (aux_sym_2142 D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp aux_sym_4104
  have h_step_31734 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have h_step_14486 : w 8 ≤ 1 := le_trans h_step_31734 h2.le
  have hdiff : w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) < X := by
    by_cases h_step_15702 : (2 : F) = 0
    · rw [h_step_15702, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_step_54353
    have h1 := aux_sym_8036 1
    have h3 := aux_sym_8036 3
    have h_step_16647 : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have h_step_23975 : w (aux_sym_246 c) = aux_sym_5 w c * aux_sym_4 w c ^ 8 := by
      unfold aux_sym_5
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have aux_sym_5764 : w 2 * w (aux_sym_1755 D c) = aux_sym_2 D w c ^ 2 * aux_sym_5 w c := by
      have e : aux_sym_1755 D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * aux_sym_246 c := by
        unfold aux_sym_1755
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, h_step_17229, h_step_23975] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (aux_sym_1755 D c) * aux_sym_4 w c ^ 8 = w (aux_sym_1755 D c) * (w 2 * aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4) := by
            rw [show w 2 * aux_sym_4 w c ^ 4 * aux_sym_4 w c ^ 4 = w 2 * aux_sym_4 w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = aux_sym_2 D w c ^ 2 * (aux_sym_5 w c * aux_sym_4 w c ^ 8) := e1
        _ = aux_sym_2 D w c ^ 2 * aux_sym_5 w c * aux_sym_4 w c ^ 8 := by rw [mul_assoc]
    have hG : aux_sym_246 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [h_step_48287]
      field_simp
    have h_step_35767 : D (c 2 / c 3) * c 3 ^ 2 = aux_sym_68 D c 3 2 := by
      unfold aux_sym_68
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have h_step_30293 : D (aux_sym_246 c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have h_step_50647 : w (D (c 2 / c 3)) ≤ aux_sym_2 D w c := by
      have e := congrArg w h_step_35767
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (aux_sym_68 D c 3 2) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
        unfold aux_sym_2
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos h_step_24993 2)).mp hle
    set T := aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8))
      with h_step_53689
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (aux_sym_246 c / c 3 ^ 8) := by
      rw [h_step_53689]
      field_simp
    have hT : w 2 * w T ≤ w 8 * aux_sym_2 D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, h_step_17229] at e1
      have e2 : w 2 * w T = aux_sym_2 D w c * w (D (aux_sym_246 c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * aux_sym_4 w c ^ 4 = w T * (w 2 * aux_sym_4 w c ^ 4) := by ac_rfl
          _ = aux_sym_2 D w c * aux_sym_4 w c ^ 4 * w (D (aux_sym_246 c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, h_step_30293, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc aux_sym_2 D w c * (w 8 * w (D (c 2 / c 3))) ≤ aux_sym_2 D w c * (w 8 * aux_sym_2 D w c) := by
            gcongr
        _ = w 8 * (aux_sym_2 D w c * aux_sym_2 D w c) := by ac_rfl
    have h_step_36039 : w 2 * w (aux_sym_1755 D c) < X := by
      rw [aux_sym_5764, hX, h_step_37779, h_step_48128]
      apply mul_lt_mul_of_pos_left _ h_step_55665
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left aux_sym_1538 aux_sym_6653
        _ = _ := mul_one _
    have h_step_6004 : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt h_step_31734 aux_sym_5852) h_step_55665
    have hL : w (T - 8 * aux_sym_1755 D c) ≤ max (w T) (w (aux_sym_1755 D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h_step_14486) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ h_step_36039 ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ h_step_6004 h_step_36039)
  have h_step_7257 : w (aux_sym_2142 D δ (aux_sym_648 c)) < X := by
    have e : aux_sym_2142 D δ (aux_sym_648 c) = (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) + aux_sym_2142 D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff h_step_7328
  have h_step_37318 : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = aux_sym_2 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, h_step_17229]
  have h_step_28637 : w ((c 1 / c 3) ^ 4 * lam D (aux_sym_648 c) ^ 2) = aux_sym_2 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, h_step_22731,
      h_step_6321]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨aux_sym_5852, hX, ?_⟩
    rw [h_step_37318, ← hX]
    exact h_step_7328
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = aux_sym_2 D w (aux_sym_648 c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (aux_sym_2142 D δ (aux_sym_648 c)) < w ((c 1 / c 3) ^ 4 * lam D (aux_sym_648 c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [h_step_6321, h_step_28637, h_step_38701, ← hX]
    exact ⟨aux_sym_5852, rfl, h_step_7257⟩

theorem eq_of_derivation_lem_300 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    aux_decl_519 D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * aux_sym_14 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold aux_decl_519 aux_sym_3 lam aux_sym_68
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem eq_of_valuation_derivation_lem_44 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = aux_sym_4 w g) :
    aux_sym_8363 D w δ g = w ((4 * aux_sym_14 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : aux_sym_4 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold aux_sym_8363
  rw [if_pos (hu 0), eq_of_derivation_lem_300 D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem le_of_valuation_derivation_lem_288 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = aux_sym_4 w g)
    (hm : w (aux_sym_14 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (aux_sym_68 D g 3 1) * w (g 2)) (w (g 1) * w (aux_sym_68 D g 3 2))) :
    w (4 * aux_sym_14 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * aux_sym_2 D w g := by
  have hN : aux_sym_4 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (aux_sym_68 D g i j) ≤ aux_sym_2 D w g * aux_sym_4 w g ^ 2 := by
    intro i j
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * aux_sym_14 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (aux_sym_14 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (aux_sym_68 D g 3 1) * w (g 2)) (w (g 1) * w (aux_sym_68 D g 3 2)) ≤
      aux_sym_2 D w g * aux_sym_4 w g ^ 2 * aux_sym_4 w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < aux_sym_4 w g * aux_sym_4 w g * aux_sym_4 w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (aux_sym_14 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (aux_sym_2 D w g * aux_sym_4 w g ^ 2 * aux_sym_4 w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * aux_sym_2 D w g * (aux_sym_4 w g * aux_sym_4 w g * aux_sym_4 w g) := by
        simp only [sq]; ac_rfl

theorem lt_of_valuation_lem_57 {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with h_step_42880
  have aux_sym_6653 : 0 < d := lt_of_le_of_lt zero_le' hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le') hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have h_step_21241 : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le'
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) aux_sym_6653)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have aux_sym_9222 : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right h_step_21241 (mul_pos aux_sym_6653 hee)
      _ = d * d * (e * e) := by ac_rfl
  have aux_sym_8421 : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' h_step_21241) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ aux_sym_8421)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ aux_sym_9222)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem of_valuation_derivation_lem_92 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = aux_sym_4 w g)
    (hla : w (lam D g) = aux_sym_2 D w g) (h_step_17229 : lam D g ≠ 0) (h_step_38062 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = aux_sym_2 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (h_step_13830 : aux_sym_8363 D w δ g ≤ w 2 * X)
    (hm : w (aux_sym_14 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (aux_sym_68 D g 3 1) * w (g 2)) (w (g 1) * w (aux_sym_68 D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := eq_of_valuation_derivation_lem_44 D w δ g hg hu
  rw [hQ, hX] at h_step_13830
  have hε := le_of_valuation_derivation_lem_288 D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ h_step_17229
  refine lt_of_valuation_lem_57 w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * aux_sym_14 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (aux_sym_2 D w g) h2 hla ?_ h_step_38062 h_step_13830 ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr h_step_17229
  · rw [hL]; exact hε

theorem eq_of_derivation_lem_496 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem lt_of_valuation_lem_29 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem aux_eq_lem_4650 {F : Type} [Field F] (c0 c1 c2 aux_sym_10146 h_step_43083 L1 L2 aux_sym_6390 : F)
    (h : c0 ^ 8 + aux_sym_10146 ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * h_step_43083 + aux_sym_10146 ^ 8 * aux_sym_6390 = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - aux_sym_6390) - c0 ^ 8 * (h_step_43083 - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - aux_sym_6390) := by
  linear_combination (-1 : F) * hD + aux_sym_6390 * h

theorem aux_eq_zero_lem_807 {F : Type} [Field F] (c0 c1 c2 aux_sym_10146 d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : aux_sym_10146 = -(c0 + c1 + c2)) (h_step_56180 : d3 = -(d0 + d1 + d2)) :
    (aux_sym_10146 * d1 - c1 * d3) * (c2 - aux_sym_10146) * (c0 - c1) - c1 * (aux_sym_10146 * d2 - c2 * d3) * (c0 - c1) +
      aux_sym_10146 * (c1 * d0 - c0 * d1) * (c2 - aux_sym_10146) = 0 := by
  subst hc3 h_step_56180
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem of_valuation_derivation_lem_18 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (aux_sym_648 c 2 / aux_sym_648 c 3 - 1) < 1)
    (h_step_16523 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (h_step_11615 : w (D (aux_sym_648 c 2 / aux_sym_648 c 3) / (aux_sym_648 c 2 / aux_sym_648 c 3) +
        ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 - 1) * lam D (aux_sym_648 c)) <
      w (((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 - 1) * lam D (aux_sym_648 c))) :
    False := by
  have aux_sym_8036 := hs.ne
  have hc0 := aux_sym_8036 0
  have hc1 := aux_sym_8036 1
  have aux_sym_514 := aux_sym_8036 2
  have hc3 := aux_sym_8036 3
  have hac : aux_sym_648 c 2 / aux_sym_648 c 3 = c 0 / c 1 := by simp [aux_sym_648]
  have h_step_2943 : lam D (aux_sym_648 c) = - lam D c := by
    simp only [lam, aux_sym_68, aux_sym_648]
    simp
    ring
  rw [hac, h_step_2943] at h_step_11615
  rw [hac] at hA
  have aux_sym_6910 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam aux_sym_68
    field_simp
  obtain ⟨hB1, h_step_48128⟩ := lt_of_valuation_lem_29 w (c 2 / c 3) hB
  obtain ⟨hA1, h_step_45589⟩ := lt_of_valuation_lem_29 w (c 0 / c 1) hA
  by_cases h_step_17944 : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * h_step_17944
    have h_step_46257 : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have h_step_41461 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [h_step_46257, h_step_46257, h_step_46257]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * h_step_17944
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 h_step_41461
    have h_step_53649 : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := aux_eq_zero_lem_807 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) h_step_17944 h_step_53649 hDs
    have aux_sym_8526 : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [aux_sym_6910, eq_of_derivation_lem_496 D _ _ aux_sym_514 hc3, eq_of_derivation_lem_496 D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have h_step_30093 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := h_step_46257 (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - h_step_17944
    have h_step_49518 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := h_step_46257 (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - h_step_17944
    rw [h_step_30093] at h_step_16523
    rw [h_step_49518] at h_step_11615
    have h_step_53620 : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact h_step_16523)
      rwa [Valuation.map_neg] at h
    have h_step_13830 : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact h_step_11615)
      rwa [Valuation.map_neg] at h
    have h_step_5914 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' h_step_16523)
    have h_step_9377 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' h_step_11615)
    have h_step_33655 : c 2 / c 3 - 1 ≠ 0 := fun h => h_step_5914 (by rw [h]; ring)
    have h_step_54353 : c 0 / c 1 - 1 ≠ 0 := fun h => h_step_9377 (by rw [h]; ring)
    have h_step_17229 : lam D c ≠ 0 := fun h => h_step_5914 (by rw [h]; ring)
    have aux_sym_5944 : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero h_step_17229 h_step_33655) h_step_54353)
    have h_step_10118 : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have h_step_22240 : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, h_step_53620, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, h_step_13830, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [aux_sym_8526]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left aux_sym_5944 h_step_10118
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left aux_sym_5944 h_step_22240
    exact lt_irrefl _ hlt
  have h_step_21241 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 h_step_17944
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      aux_sym_246 c * lam D c := by
    rw [eq_of_derivation_lem_496 D _ _ (aux_sym_8036 2) (aux_sym_8036 3),
      eq_of_derivation_lem_496 D _ _ (aux_sym_8036 0) (aux_sym_8036 1), aux_sym_6910]
    unfold aux_sym_246
    apply aux_eq_lem_4650 _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [aux_sym_8036 i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ h_step_21241
    norm_num at hD
    linear_combination hD
  have hbe : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold aux_sym_246
    linear_combination hs.eq
  have h_step_30259 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * aux_sym_246 c := by
    rw [hbe]
    field_simp
  have h_step_54585 : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * aux_sym_246 c := by
    unfold aux_sym_246
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (aux_sym_246 c * lam D c) := by
    linear_combination lam D c * h_step_30259
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (aux_sym_246 c * lam D c)) := by
    linear_combination -lam D c * h_step_54585
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (aux_sym_8036 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (aux_sym_8036 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (aux_sym_246 c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left h_step_16523 hp2
      _ = w (aux_sym_246 c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have aux_sym_5848 : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (aux_sym_246 c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left h_step_11615 hp0
      _ = w (aux_sym_246 c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : aux_sym_246 c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (aux_sym_246 c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * h_step_30259 - lam D c * h_step_54585
  have hpos : 0 < w (aux_sym_246 c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 h_step_45589) h_step_48128
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (aux_sym_246 c * lam D c)) <
      w (aux_sym_246 c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (aux_sym_246 c * lam D c) < w (aux_sym_246 c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem eq_of_valuation_lem_67 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra aux_sym_8036
  have hlt : w y < M := lt_of_le_of_ne hy aux_sym_8036
  have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w h_step_21241, map_pow, hx] at h
  exact lt_irrefl _ h

theorem le_of_valuation_lem_200 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem lt_of_valuation_lem_40 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (h_step_21241 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := le_of_valuation_lem_200 w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have h_step_48525 : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := le_of_valuation_lem_200 w _ _ h_step_48525 (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := le_of_valuation_lem_200 w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at h_step_21241
  exact absurd h_step_21241 (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem lt_of_valuation_lem_126 {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem lt_of_valuation_derivation_lem_69 {K F : Type} [Field K] [Field F] [Algebra K F] (h_step_21241 : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (h2 : w 2 < 1)
    (hem : aux_sym w c < 1) (hpn : aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c) (hB1 : aux_sym_5 w c < aux_sym w c ^ 8) :
    w (c 0) = aux_sym w c * aux_sym_4 w c ∧ w (c 1) = aux_sym w c * aux_sym_4 w c ∧ w (c 2) = aux_sym_4 w c ∧
      w (c 3) = aux_sym_4 w c ∧ w (aux_sym_648 c 2 / aux_sym_648 c 3 - 1) < 1 ∧
      w (lam D c) * aux_sym w c = aux_sym_2 D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < aux_sym w c ^ 7 * aux_sym_2 D w c := by
  have aux_sym_8036 := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_8036 i))
  have hle : ∀ i, w (c i) ≤ aux_sym_4 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have aux_sym_6804 : 0 < aux_sym_4 w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = aux_sym w c * aux_sym_4 w c := by
    unfold aux_sym
    rw [div_mul_cancel₀ _ aux_sym_6804.ne']
  have h_step_12367 : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := by
    have h := hem
    unfold aux_sym at h
    have := (div_lt_iff₀ aux_sym_6804).mp h
    rwa [one_mul] at this
  have hbe : w (aux_sym_246 c) < (aux_sym w c * aux_sym_4 w c) ^ 8 := by
    have h := hB1
    unfold aux_sym_5 at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos aux_sym_6804 8)).mp h
  have h_step_43565 : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold aux_sym_246
    linear_combination hs.eq
  have h_step_6539 : w (aux_sym_246 c) < aux_sym_4 w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact h_step_12367
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : aux_sym_4 w c = w (c k) := hk
  have h23 : w (c 2) = aux_sym_4 w c ∧ w (c 3) = aux_sym_4 w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) h_step_12367))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) h_step_12367))
    · refine ⟨hk'.symm, eq_of_valuation_lem_67 w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← h_step_43565]
      exact h_step_6539
    · refine ⟨eq_of_valuation_lem_67 w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← h_step_43565]
      exact h_step_6539
  have aux_sym_3145 : w (c 0) = aux_sym w c * aux_sym_4 w c ∧ w (c 1) = aux_sym w c * aux_sym_4 w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (aux_sym w c * aux_sym_4 w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = aux_sym w c * aux_sym_4 w c := by rw [← hMN, max_eq_right h]
      refine ⟨eq_of_valuation_lem_67 w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = aux_sym w c * aux_sym_4 w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, eq_of_valuation_lem_67 w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have aux_sym_7333 : 0 < aux_sym w c * aux_sym_4 w c := by
    rw [← aux_sym_3145.1]
    exact hpos 0
  have hA : w (aux_sym_648 c 2 / aux_sym_648 c 3 - 1) < 1 := by
    have hac : aux_sym_648 c 2 / aux_sym_648 c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply lt_of_valuation_lem_40 w _ h2
    · rw [map_div₀, aux_sym_3145.1, aux_sym_3145.2, div_self aux_sym_7333.ne']
    · have aux_sym_8291 : (c 0 / c 1) ^ 8 - 1 = aux_sym_246 c / c 1 ^ 8 := by
        unfold aux_sym_246
        have := aux_sym_8036 1
        field_simp
      rw [aux_sym_8291, map_div₀, map_pow, aux_sym_3145.2, div_lt_iff₀ (pow_pos aux_sym_7333 8), one_mul]
      exact hbe
  have aux_sym_7039 : ∀ i j, aux_sym_68 D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := aux_sym_8036 i
    have := aux_sym_8036 j
    unfold aux_sym_68
    field_simp
  have aux_sym_6910 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [aux_sym_7039]
    have := aux_sym_8036 1
    have := aux_sym_8036 3
    field_simp
  have h_step_53620 : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := aux_sym_8036 2
    have := aux_sym_8036 3
    field_simp
  have h_step_46257 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero h_step_21241 h_step_21241) h_step_21241
  have aux_sym_446 : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := aux_sym_8036 i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [aux_sym_446, aux_sym_446, aux_sym_446, aux_sym_446]
    apply mul_left_cancel₀ h_step_46257
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + aux_sym_246 c * lam D c := by
    rw [h_step_53620, aux_sym_6910]
    unfold aux_sym_246
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨aux_sym_514, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := aux_sym_3145
  have hN2 : 0 < aux_sym_4 w c ^ 2 := pow_pos aux_sym_6804 2
  have hm0 : 0 < aux_sym w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at aux_sym_7333
    exact lt_irrefl _ aux_sym_7333
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) =
      aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ hN2.ne']
  have h_step_38093 : ∀ i j, w (aux_sym_68 D c i j) ≤ aux_sym_2 D w c * aux_sym_4 w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_4369 : w (lam D c) * aux_sym w c * aux_sym_4 w c ^ 2 = w (aux_sym_68 D c 3 1) := by
    rw [aux_sym_7039, map_mul, map_mul, hc3, hc1, ← aux_sym_6910, sq]
    ac_rfl
  have h_step_9496 : w (lam D c) * aux_sym w c ≤ aux_sym_2 D w c := by
    have := h_step_38093 3 1
    rw [← h_step_4369, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have h_step_14704 : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.aux_sym_8187 3 1 (by decide)) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have h_step_13830 : w (D (c 0) / c 0 - D (c 1) / c 1) * aux_sym w c < aux_sym_2 D w c := by
    have h := hpn
    unfold aux_sym_2030 at h
    rw [div_lt_iff₀ hN2, aux_sym_7039, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : aux_sym w c * aux_sym_4 w c * (aux_sym w c * aux_sym_4 w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * aux_sym w c) * (aux_sym w c * aux_sym_4 w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 2 = aux_sym_2 D w c * (aux_sym w c * aux_sym_4 w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have h_step_24568 : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have h_step_27656 : w (D (c 2 / c 3) / (c 2 / c 3)) < aux_sym w c ^ 7 * aux_sym_2 D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        aux_sym w c ^ 7 * aux_sym_2 D w c * aux_sym_4 w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (aux_sym w c * aux_sym_4 w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * aux_sym w c) * (aux_sym w c ^ 7 * aux_sym_4 w c ^ 8) := by
        rw [mul_pow, h_step_24568 (aux_sym w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : aux_sym w c ^ 7 * aux_sym_2 D w c * aux_sym_4 w c ^ 8 =
          aux_sym_2 D w c * (aux_sym w c ^ 7 * aux_sym_4 w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right h_step_13830 (mul_pos (pow_pos hm0 7) (pow_pos aux_sym_6804 8))
    have aux_sym_1183 : w (aux_sym_246 c * lam D c) < aux_sym w c ^ 7 * aux_sym_2 D w c * aux_sym_4 w c ^ 8 := by
      rw [map_mul]
      calc w (aux_sym_246 c) * w (lam D c) < (aux_sym w c * aux_sym_4 w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe h_step_14704
        _ = (w (lam D c) * aux_sym w c) * (aux_sym w c ^ 7 * aux_sym_4 w c ^ 8) := by
            rw [mul_pow, h_step_24568 (aux_sym w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ aux_sym_2 D w c * (aux_sym w c ^ 7 * aux_sym_4 w c ^ 8) := mul_le_mul_of_nonneg_right h_step_9496 zero_le
        _ = aux_sym w c ^ 7 * aux_sym_2 D w c * aux_sym_4 w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 aux_sym_1183
    rw [← hI2, map_mul, map_pow, aux_sym_514] at h
    have aux_sym_7858 : aux_sym w c ^ 7 * aux_sym_2 D w c * aux_sym_4 w c ^ 8 = aux_sym_4 w c ^ 8 * (aux_sym w c ^ 7 * aux_sym_2 D w c) := by
      ac_rfl
    rw [aux_sym_7858, mul_lt_mul_iff_right₀ (pow_pos aux_sym_6804 8)] at h
    exact h
  have hla : w (lam D c) * aux_sym w c = aux_sym_2 D w c := by
    refine le_antisymm h_step_9496 (not_lt.mp fun hlt => ?_)
    have he0 : 0 < aux_sym_2 D w c := lt_of_le_of_lt zero_le hlt
    have h_step_31372 : w (D (c 2 / c 3) / (c 2 / c 3)) < aux_sym_2 D w c :=
      lt_of_lt_of_le h_step_27656 (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * aux_sym w c < aux_sym_2 D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [aux_sym_6910]; ring, ?_⟩
        exact lt_of_valuation_lem_126 w _ _ _ _ hlt h_step_13830
      · exact ⟨lam D c, by rw [aux_sym_6910]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [h_step_53620]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) h_step_31372
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * aux_sym w c < aux_sym_2 D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact lt_of_valuation_lem_126 w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (aux_sym_68 D c i j) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = aux_sym w c * aux_sym_4 w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [aux_sym_7039, map_mul, map_mul, hci]
      calc aux_sym w c * aux_sym_4 w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ aux_sym w c * aux_sym_4 w c * aux_sym_4 w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * aux_sym w c) * aux_sym_4 w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have h_step_12413 : ∀ i j, w (aux_sym_68 D c i j) = w (aux_sym_68 D c j i) := by
      intro i j
      rw [show aux_sym_68 D c i j = -aux_sym_68 D c j i by unfold aux_sym_68; ring, Valuation.map_neg]
    have h_step_41318 : w (aux_sym_68 D c 2 3) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      rw [aux_sym_7039, map_mul, map_mul, aux_sym_514, hc3, Valuation.map_sub_swap, ← h_step_53620]
      have aux_sym_755 : aux_sym_4 w c * aux_sym_4 w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * aux_sym_4 w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [aux_sym_755]
      exact mul_lt_mul_of_pos_right h_step_31372 hN2
    have hz : ∀ i, w (aux_sym_68 D c i i) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      intro i
      rw [show aux_sym_68 D c i i = 0 by unfold aux_sym_68; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (aux_sym_68 D c q.1 q.2) < aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (aux_sym_68 D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [h_step_12413]
          exact hA1 0 2 (Or.inl rfl)
        · rw [h_step_12413]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact h_step_41318
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [h_step_12413]
          exact hA1 0 3 (Or.inl rfl)
        · rw [h_step_12413]
          exact hA1 1 3 (Or.inr rfl)
        · rw [h_step_12413]
          exact h_step_41318
        · exact hz 3
    have h_step_28252 := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at h_step_28252
    exact lt_irrefl _ h_step_28252
  exact ⟨hc0, hc1, aux_sym_514, hc3, hA, hla, h_step_27656⟩

theorem eq_of_derivation_lem_105 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (aux_sym_648 c) = -lam D c := by
  have h1 : aux_sym_648 c 1 = c 3 := rfl
  have h3 : aux_sym_648 c 3 = c 1 := rfl
  simp only [lam, aux_sym_68, h1, h3]
  ring

theorem aux_iff_lem_1724 {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem aux_iff_lem_714 {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, aux_iff_lem_1724]

theorem lt_of_valuation_lem_3 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have aux_sym_8291 : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have aux_sym_755 : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [aux_sym_8291, map_mul, aux_sym_755, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [aux_sym_8291, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem lt_of_valuation_derivation_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : aux_sym_9970 D c)
    (h2 : w 2 < 1) (hem : aux_sym w c < 1) (hc0 : w (c 0) = aux_sym w c * aux_sym_4 w c)
    (hc1 : w (c 1) = aux_sym w c * aux_sym_4 w c) (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c)
    (hA : w (aux_sym_648 c 2 / aux_sym_648 c 3 - 1) < 1) (hla : w (lam D c) * aux_sym w c = aux_sym_2 D w c)
    (h_step_53620 : w (D (c 2 / c 3) / (c 2 / c 3)) < aux_sym w c ^ 7 * aux_sym_2 D w c)
    (hpos : aux_sym_7 D w c = X ^ 2) (hlt : w 4 * aux_sym w c ^ 8 < aux_sym_5 w c)
    (aux_sym_4104 : w (aux_sym_2142 D δ c) ^ 2 < X ^ 2)
    (hcc : w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) ≤ w 2 * max (w (aux_sym_1755 D c))
      (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) -
        8 * aux_sym_1755 D c))) :
    w 2 < w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) ∧
      X = (aux_sym_2 D w c * aux_sym w c) ^ 2 * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) ∧
      w (aux_sym_2142 D δ (aux_sym_648 c)) < w ((aux_sym_648 c 3 / aux_sym_648 c 1) ^ 4 * lam D (aux_sym_648 c) ^ 2) *
        w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) := by
  have aux_sym_8036 := hs.ne
  have h_step_39290 := aux_sym_8036 0
  have h_step_43986 := aux_sym_8036 1
  have h_step_41168 := aux_sym_8036 2
  have h_step_5009 := aux_sym_8036 3
  have e2 : aux_sym_648 c 2 = c 0 := rfl
  have aux_sym_7858 : aux_sym_648 c 3 = c 1 := rfl
  have e1 : aux_sym_648 c 1 = c 3 := rfl
  rw [e2, aux_sym_7858] at hA
  rw [e2, aux_sym_7858, e1, eq_of_derivation_lem_105]
  have hnA : aux_sym_4 w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr h_step_5009
  have h_step_16991 : aux_sym w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr h_step_43986
    rw [hc1, h, zero_mul]
  have h_step_7172 : 0 < aux_sym w c := lt_of_le_of_ne (zero_le ..) (Ne.symm h_step_16991)
  have h_step_28637 : w (c 1 / c 3) = aux_sym w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have h_step_37318 : w (c 3 / c 1) * aux_sym w c = 1 := by
    rw [← h_step_28637, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero h_step_43986 h_step_5009), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, aux_sym_514, hc3, div_self hnA]
  have hbe : aux_sym_246 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [aux_sym_246, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 h_step_43986), mul_one]
  have hnb : aux_sym_5 w c = aux_sym w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [aux_sym_5, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have h_step_21241 : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (aux_sym w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := lt_of_valuation_lem_3 w (c 0 / c 1) h_step_21241
  have aux_sym_1538 : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have h_step_41741 : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.aux_sym_8187 3 1 (by decide)) (mul_ne_zero h_step_43986 h_step_5009)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr h_step_41741
  have hep : aux_sym_2 D w c = w (lam D c) * aux_sym w c := hla.symm
  have hX : X = (aux_sym_2 D w c * aux_sym w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have h_step_53090 : aux_sym_5 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : aux_sym_7 D w c = ((aux_sym_2 D w c * aux_sym w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [aux_sym_7, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 h_step_16991) h_step_53090), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (aux_iff_lem_1724.mp hpos.ge) (aux_iff_lem_1724.mp hpos.le)
  have aux_sym_6653 : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have aux_sym_5944 : 0 < w (lam D c) ^ 2 * aux_sym w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos h_step_7172 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * aux_sym w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have h_step_54353 : 0 < X := by rw [hXZ]; exact mul_pos aux_sym_6653 aux_sym_5944
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, h_step_28637]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (aux_sym_2142 D δ c) < X := aux_iff_lem_714.mp aux_sym_4104
  have hdiff : w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) < X := by
    by_cases h_step_41701 : (2 : F) = 0
    · have aux_sym_5848 : w 2 = 0 := by rw [h_step_41701, map_zero]
      rw [aux_sym_5848, zero_mul] at hcc
      exact lt_of_le_of_lt hcc h_step_54353
    have h_step_53114 : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have h_step_31734 : w 8 ≤ 1 := (h_step_53114.trans aux_sym_1538).le
    have aux_sym_5764 : w 2 * w (aux_sym_1755 D c) < X := by
      have e : 2 * aux_sym_1755 D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [aux_sym_1755, aux_sym_246]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, h_step_28637, hsq]
      have e' : w (lam D c) ^ 2 * aux_sym w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right h_step_54353 aux_sym_1538
    have h_step_43565 : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by rw [aux_sym_246]; linear_combination hs.eq
    have aux_sym_4939 : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := h_step_43565 ▸ sub_ne_zero.mpr hs.off.1
    have hG : aux_sym_246 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [h_step_43565, div_pow, sub_div, div_self (pow_ne_zero 8 h_step_5009)]
    have h_step_41509 : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 h_step_5009)
    have h_step_30293 : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8))) < X := by
      have h_step_41068 : aux_sym_246 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 h_step_5009)]
      have e : 2 * (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, h_step_30293, h_step_41068]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (aux_sym w c ^ 7 * aux_sym_2 D w c) :=
            mul_le_mul_right h_step_53620.le _
        _ = w 8 * (w (lam D c) ^ 2 * aux_sym w c ^ 4) * (w (c 3 / c 1) * aux_sym w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * aux_sym w c ^ 4) := by rw [h_step_37318, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * aux_sym w c ^ 4) :=
            mul_lt_mul_of_pos_right h_step_53114 aux_sym_5944
        _ = X := hXZ.symm
    have h_step_44833 : w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) - 8 * aux_sym_1755 D c) ≤
        max (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)))) (w (aux_sym_1755 D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' h_step_31734
    calc w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c)
        ≤ w 2 * max (w (aux_sym_1755 D c)) (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) - 8 * aux_sym_1755 D c)) := hcc
      _ ≤ w 2 * max (w (aux_sym_1755 D c)) (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (h_step_44833.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (aux_sym_1755 D c)) (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [aux_sym_5764, hT]
  have e : aux_sym_2142 D δ (aux_sym_648 c) = aux_sym_2142 D δ c + (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem aux_lt_lem_288 (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (aux_sym_2947 : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (aux_sym_4735 : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have aux_sym_6653 : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, aux_sym_6653, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, aux_sym_6653, hn])
  have aux_sym_7803 : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [aux_sym_7803, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have h_step_18726 : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have h_step_34422 : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp aux_sym_2947 with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have aux_sym_8976 : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have aux_sym_10764 : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp aux_sym_4735 with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ h_step_34422).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos h_step_18726 h_step_34422) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) h_step_34422)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt aux_sym_8976 aux_sym_10764) (lt_irrefl _)

theorem eq_of_derivation_lem_346 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_3 D δ (aux_sym_648 c) 0 = aux_sym_3 D δ c 2 := by
  unfold aux_sym_3 aux_sym_14
  congr 1
  simp [Matrix.det_fin_three, aux_sym_648, Fin.succAbove]
  ring

theorem lt_of_valuation_derivation_lem_30 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : aux_sym_9970 D c)
    (h2 : w 2 < 1) (hem : aux_sym w c < 1) (hc0 : w (c 0) = aux_sym w c * aux_sym_4 w c)
    (hc1 : w (c 1) = aux_sym w c * aux_sym_4 w c) (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c)
    (hA : w (aux_sym_648 c 2 / aux_sym_648 c 3 - 1) < 1) (hla : w (lam D c) * aux_sym w c = aux_sym_2 D w c)
    (aux_sym_9466 : w 2 < w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1))
    (hX : X = (aux_sym_2 D w c * aux_sym w c) ^ 2 * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1))
    (h_step_53406 : aux_sym_8363 D w δ c ≤ w 2 * X) (h_step_24133 : aux_sym_8363 D w δ (aux_sym_648 c) ≤ w 2 * X) :
    w (aux_sym_3 D δ c 2) < aux_sym w c * aux_sym_2 D w c * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * aux_sym_4 w c ^ 3 := by
  have h_step_10671 : aux_sym_648 c 2 / aux_sym_648 c 3 = c 0 / c 1 := rfl
  rw [h_step_10671] at aux_sym_9466 hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have aux_sym_1930 : aux_sym_4 w c ≠ 0 := by rw [← aux_sym_514]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : aux_sym w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < aux_sym_4 w c := zero_lt_iff.mpr aux_sym_1930
  have h_step_17817 : w (c 0) ≠ aux_sym_4 w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
    have hle : aux_sym w c * aux_sym_4 w c ≤ aux_sym_4 w c := mul_le_of_le_one_left' hem.le
    have aux_sym_3246 : ∀ i, w (aux_sym_648 c i) ≤ aux_sym_4 w c := by
      intro i; fin_cases i <;> simp [aux_sym_648, hc0, hc1, aux_sym_514, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => aux_sym_3246 i)
    rw [← aux_sym_514]; exact Finset.le_sup (f := fun i => w (aux_sym_648 c i)) (Finset.mem_univ 0)
  have h_step_46373 : aux_sym_4 w c * w (auxDef_6083 D δ c) ≤ w 2 * X := by
    have e : aux_sym_8363 D w δ c = aux_sym_4 w c * w (auxDef_6083 D δ c) := by
      unfold aux_sym_8363; rw [if_neg h_step_17817, if_pos aux_sym_514]
    rwa [e] at h_step_53406
  have h_step_4786 : aux_sym_4 w c * w (aux_decl_519 D δ (aux_sym_648 c)) ≤ w 2 * X := by
    have e : aux_sym_8363 D w δ (aux_sym_648 c) = aux_sym_4 w c * w (aux_decl_519 D δ (aux_sym_648 c)) := by
      unfold aux_sym_8363; rw [hnA, if_pos (show w (aux_sym_648 c 0) = aux_sym_4 w c from aux_sym_514)]
    rwa [e] at h_step_24133
  have hmi := eq_of_derivation_lem_346 D δ c
  have h_step_39048 : aux_sym_68 D (aux_sym_648 c) 1 3 = aux_sym_68 D c 3 1 := rfl
  have h_step_13305 : aux_sym_68 D (aux_sym_648 c) 2 3 = aux_sym_68 D c 0 1 := rfl
  have hT : aux_decl_519 D δ (aux_sym_648 c) * c 2 ^ 7 =
      aux_sym_3 D δ c 2 ^ 2 + c 3 * c 0 * aux_sym_68 D c 3 1 * aux_sym_68 D c 0 1 := by
    unfold aux_decl_519
    rw [hmi, h_step_39048, h_step_13305]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : auxDef_6083 D δ c * c 2 ^ 14 = c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2 +
      aux_sym_68 D c 1 3 * (c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1 + aux_sym_246 c * c 0 * aux_sym_68 D c 1 3) := by
    unfold auxDef_6083
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have aux_sym_7039 : w (aux_sym_68 D c 3 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    have e : aux_sym_68 D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_step_44872 : w (aux_sym_68 D c 1 3) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    rw [← aux_sym_7039, show aux_sym_68 D c 1 3 = - aux_sym_68 D c 3 1 by unfold aux_sym_68; ring, Valuation.map_neg]
  have hbe : w (aux_sym_246 c) = aux_sym w c ^ 8 * aux_sym_4 w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : aux_sym_246 c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold aux_sym_246; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w aux_sym_9466, map_pow, hc1, mul_pow, sq]
  have hX' : X = aux_sym w c ^ 2 * aux_sym_2 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (aux_sym_2 D w c ^ 2)]
  have hp0 : aux_sym_2 D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.aux_sym_8187 3 1 (by decide)) (mul_ne_zero h1 h3)
  have aux_sym_2947 : w (aux_sym_3 D δ c 2) ^ 2 ≤ max (w 2 * (aux_sym w c ^ 2 * aux_sym_2 D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * aux_sym_4 w c ^ 6) (aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 4 * w (aux_sym_68 D c 0 1)) := by
    have e : aux_sym_3 D δ c 2 ^ 2 = (aux_sym_3 D δ c 2 ^ 2 + c 3 * c 0 * aux_sym_68 D c 3 1 * aux_sym_68 D c 0 1) -
        c 3 * c 0 * aux_sym_68 D c 3 1 * aux_sym_68 D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, aux_sym_514, ← hX']
      calc w (aux_decl_519 D δ (aux_sym_648 c)) * aux_sym_4 w c ^ 7 =
          aux_sym_4 w c * w (aux_decl_519 D δ (aux_sym_648 c)) * aux_sym_4 w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * aux_sym_4 w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, aux_sym_7039]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have aux_sym_4735 : aux_sym_2 D w c * aux_sym_4 w c ^ 11 * w (aux_sym_68 D c 0 1) ≤
      max (max (w 2 * (aux_sym w c ^ 2 * aux_sym_2 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * aux_sym_4 w c ^ 13)
        (aux_sym w c ^ 7 * aux_sym_4 w c ^ 7 * w (aux_sym_3 D δ c 2) ^ 2))
        (aux_sym w c ^ 9 * aux_sym_2 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * aux_sym_4 w c ^ 13) := by
    have e : aux_sym_68 D c 1 3 * c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1 = (auxDef_6083 D δ c * c 2 ^ 14 -
        c 0 ^ 7 * aux_sym_3 D δ c 2 ^ 2) - aux_sym_246 c * c 0 * aux_sym_68 D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (aux_sym_68 D c 1 3 * c 2 ^ 8 * c 3 * aux_sym_68 D c 0 1) =
        aux_sym_2 D w c * aux_sym_4 w c ^ 11 * w (aux_sym_68 D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, h_step_44872, aux_sym_514, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, aux_sym_514, ← hX']
      calc w (auxDef_6083 D δ c) * aux_sym_4 w c ^ 14 = aux_sym_4 w c * w (auxDef_6083 D δ c) * aux_sym_4 w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * aux_sym_4 w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, h_step_44872]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact aux_lt_lem_288 (aux_sym_4 w c) (aux_sym w c) (aux_sym_2 D w c) (w (aux_sym_68 D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (aux_sym_3 D δ c 2)) aux_sym_1930 he0 hp0 hem aux_sym_9466 aux_sym_2947 aux_sym_4735

theorem eq_of_derivation_lem_145 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_3 D δ c 2 = 4 * aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) 0 := by
  unfold aux_sym_3
  congr 1
  unfold aux_sym_14 aux_sym_648
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem of_valuation_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (h2 : w 2 < 1) (hem : aux_sym w c < 1) (hc0 : w (c 0) = aux_sym w c * aux_sym_4 w c)
    (hc1 : w (c 1) = aux_sym w c * aux_sym_4 w c) (aux_sym_514 : w (c 2) = aux_sym_4 w c) (hc3 : w (c 3) = aux_sym_4 w c)
    (hla : w (lam D c) * aux_sym w c = aux_sym_2 D w c) (hpn : aux_sym_2030 D w c < aux_sym w c * aux_sym_2 D w c)
    (hA : w (aux_sym_648 c 2 / aux_sym_648 c 3 - 1) < 1) (aux_sym_9466 : w 2 < w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1))
    (hmi : w (aux_sym_3 D δ c 2) < aux_sym w c * aux_sym_2 D w c * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * aux_sym_4 w c ^ 3)
    (hm : w (aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) 0 - aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_648 c 3 *
        symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3)) ≤
      w 2 * max (w (aux_sym_68 D (aux_sym_648 c) 3 1) * w (aux_sym_648 c 2)) (w (aux_sym_648 c 1) * w (aux_sym_68 D (aux_sym_648 c) 3 2)))
    (ha : w ((4 * symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3) / lam D (aux_sym_648 c)) ^ 2 -
        ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 - 1)) < w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 - 1)) :
    False := by
  have aux_sym_8036 := hs.ne
  have hw1 : w (aux_sym_648 c 1) = aux_sym_4 w c := hc3
  have aux_sym_5848 : w (aux_sym_648 c 2) = aux_sym w c * aux_sym_4 w c := hc0
  have h_step_26305 : w (aux_sym_648 c 3) = aux_sym w c * aux_sym_4 w c := hc1
  have aux_sym_6804 : aux_sym_4 w c ≠ 0 := by rw [← aux_sym_514]; exact (Valuation.ne_zero_iff w).mpr (aux_sym_8036 2)
  have hl : lam D c * (c 1 * c 3) = aux_sym_68 D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have h_step_22628 : w (aux_sym_68 D c 3 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have h_step_22344 : aux_sym_68 D c 3 1 ≠ 0 := hs.aux_sym_8187 3 1 (by decide)
  have hP0 : aux_sym_2 D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at h_step_22628; exact h_step_22344 ((Valuation.zero_iff w).mp h_step_22628)
  have h_step_4308 : aux_sym w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact aux_sym_8036 0 ((Valuation.zero_iff w).mp hc0)
  have h_step_1194 : aux_sym_68 D (aux_sym_648 c) 3 1 = -(aux_sym_68 D c 3 1) := by simp [aux_sym_68, aux_sym_648] <;> ring
  have aux_sym_1386 : w (aux_sym_68 D (aux_sym_648 c) 3 1) = aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    rw [h_step_1194, Valuation.map_neg, h_step_22628]
  have aux_sym_5010 : w (aux_sym_68 D (aux_sym_648 c) 3 2) < aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 2 := by
    have e1 : aux_sym_68 D (aux_sym_648 c) 3 2 = -(aux_sym_68 D c 0 1) := by simp [aux_sym_68, aux_sym_648] <;> ring
    have e2 : w (aux_sym_68 D c 0 1) = aux_sym_2030 D w c * aux_sym_4 w c ^ 2 := by
      unfold aux_sym_2030; rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 aux_sym_6804))
  have hmax : max (w (aux_sym_68 D (aux_sym_648 c) 3 1) * w (aux_sym_648 c 2))
      (w (aux_sym_648 c 1) * w (aux_sym_68 D (aux_sym_648 c) 3 2)) ≤
      aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
    apply max_le
    · rw [aux_sym_1386, aux_sym_5848]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc aux_sym_4 w c * w (aux_sym_68 D (aux_sym_648 c) 3 2) ≤ aux_sym_4 w c * (aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 2) :=
            mul_le_mul_right aux_sym_5010.le _
        _ = aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have h_step_54353 : aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h_step_4308 hP0) (pow_ne_zero 3 aux_sym_6804)
  have h_step_20067 : w (4 * aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) 0) <
      aux_sym w c * aux_sym_2 D w c * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * aux_sym_4 w c ^ 3 := by
    rw [← eq_of_derivation_lem_145]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_648 c 3 *
      symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3))) <
      aux_sym w c * aux_sym_2 D w c * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * aux_sym_4 w c ^ 3 := by
    have e : 4 * (aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_648 c 3 *
        symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3)) =
        4 * aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) 0 - 4 * (aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) 0 -
          aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_648 c 3 *
            symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h_step_20067 ?_)
    rw [map_mul]
    calc w 4 * w (aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) 0 - aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_648 c 3 *
            symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3)) ≤
          1 * (w 2 * (aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 3) := one_mul _
      _ < w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * (aux_sym w c * aux_sym_2 D w c * aux_sym_4 w c ^ 3) :=
          mul_lt_mul_of_pos_right aux_sym_9466 (zero_lt_iff.mpr h_step_54353)
      _ = aux_sym w c * aux_sym_2 D w c * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * aux_sym_4 w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (aux_sym_648 c) * (aux_sym_648 c 1 * aux_sym_648 c 3) = aux_sym_68 D (aux_sym_648 c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (aux_sym_8036 3) (aux_sym_8036 1))
  have h_step_14704 : lam D (aux_sym_648 c) ≠ 0 := by
    intro h; rw [h, zero_mul, h_step_1194, eq_comm, neg_eq_zero] at hl'; exact h_step_22344 hl'
  have h_step_35783 : w (lam D (aux_sym_648 c)) * aux_sym w c = aux_sym_2 D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, h_step_26305, aux_sym_1386] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 aux_sym_6804) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_648 c 3 *
      symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3)) =
      aux_sym_648 c 1 * aux_sym_648 c 2 * aux_sym_648 c 3 *
        (4 * symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3) / lam D (aux_sym_648 c)) *
        lam D (aux_sym_648 c) := by
    rw [mul_assoc _ (4 * symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3) /
      lam D (aux_sym_648 c)), div_mul_cancel₀ _ h_step_14704]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, aux_sym_5848, h_step_26305] at hT
  have hwa : w (4 * symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3) /
      lam D (aux_sym_648 c)) < w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← h_step_35783]
    calc aux_sym w c * (w (lam D (aux_sym_648 c)) * aux_sym w c) * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) *
          aux_sym_4 w c ^ 3 = (aux_sym w c * (w (lam D (aux_sym_648 c)) * aux_sym w c) * aux_sym_4 w c ^ 3) *
          w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (aux_sym w c * (w (lam D (aux_sym_648 c)) * aux_sym w c) * aux_sym_4 w c ^ 3) *
          w (4 * symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3) /
            lam D (aux_sym_648 c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_step_40630 : w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 - 1) =
      w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) := by
    have e : (aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 - 1 =
        ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) * (((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w aux_sym_9466]
  have aux_sym_2090 : w ((4 * symbol D δ (aux_sym_648 c 2 / aux_sym_648 c 3) (aux_sym_648 c 1 / aux_sym_648 c 3) /
      lam D (aux_sym_648 c)) ^ 2) < w ((aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 - 1) := by
    rw [map_pow, h_step_40630, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w aux_sym_2090] at ha
  exact lt_irrefl _ ha

theorem of_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (h2 : (2 : F) ≠ 0) :
    aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c =
      aux_sym_1755 D c * (δ (aux_sym_246 c / c 1 ^ 8) / (aux_sym_246 c / c 1 ^ 8) - δ (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) -
        8 * aux_sym_1755 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold aux_sym_2142 symbol aux_sym_1755 lam aux_sym_68 aux_sym_246 aux_sym_648
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_617 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    aux_sym_2142 D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : aux_sym_246 g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold aux_sym_246
    rw [div_pow]
    field_simp
    linear_combination heq
  have h_step_40752 : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : aux_sym_246 g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam aux_sym_68
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have aux_sym_989 : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold aux_sym_2142
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = aux_sym_1795
  generalize δ (g 1 / g 3) = aux_sym_6682
  generalize D (g 2 / g 3) = h_step_10505
  generalize g 2 / g 3 = Y at h_step_40752 hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem le_of_valuation_derivation_lem_293 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (h_step_15702 : (2 : F) ≠ 0) (hap : aux_sym_49 2 w δ) :
    w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) ≤ w 2 * max (w (aux_sym_1755 D c))
      (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) -
        8 * aux_sym_1755 D c)) := by
  have hx : aux_sym_246 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨aux_sym_9197, aux_sym_2752⟩ := le_of_valuation_lem_467 w δ hap _ _ hx hy
  have e1 : aux_sym_246 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = aux_sym_246 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at aux_sym_9197
  rw [inv_div] at aux_sym_2752
  rw [of_derivation_lem_38 D δ c hs h_step_15702]
  set L := aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) -
    8 * aux_sym_1755 D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (aux_sym_1755 D c) * w 2 := by gcongr
      _ = w 2 * w (aux_sym_1755 D c) := mul_comm _ _
      _ ≤ w 2 * max (w (aux_sym_1755 D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (aux_sym_1755 D c)) (w L) := by gcongr; exact le_max_right _ _

end AuxNs4820

theorem of_derivation_alg_hom_lem_9 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 < aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (h_step_33569 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hem : ¬ aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < 1)
    (hR' : aux_sym S.aux_sym_6643 (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s))) = 1 ∧ aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z)
      (i, s)) < 1 ∧
      aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ∧ aux_sym_9735 D
        S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have hap : aux_sym_49 2 S.aux_sym_6643 S.δ0 := S.aux_sym_1668
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) (i, s)) :=
    (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ aux_sym_5848 hap hz' hs (i, s)).1
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize aux_sym_78 a (algebraMap K F z) (i, s) = c at *
  have aux_sym_8036 : ∀ k, c k ≠ 0 := aux_sym_9897.ne
  have h_step_26240 : ∀ k, aux_sym_648 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [aux_sym_648, aux_sym_9897.ne]
  have h_step_29953 : aux_sym_648 c 0 ^ 8 + aux_sym_648 c 3 ^ 8 = aux_sym_648 c 1 ^ 8 + aux_sym_648 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * aux_sym_9897.eq
  have h_step_16023 : (aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (aux_sym_8036 1))]
    exact aux_sym_9897.off.1
  have h_step_22731 : lam D (aux_sym_648 c) ≠ 0 :=
    div_ne_zero (aux_sym_9897.aux_sym_8187 1 3 (by decide)) (mul_ne_zero (aux_sym_8036 3) (aux_sym_8036 1))
  have hcc := AuxNs4820.le_of_valuation_derivation_lem_293 D S.aux_sym_6643 S.δ0 c aux_sym_9897 h_step_15702 hap
  have h_step_53406 : aux_sym_8363 D S.aux_sym_6643 S.δ0 c ≤ S.aux_sym_6643 2 * X :=
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) (Finset.mem_univ 0)) h_step_33569
  have h_step_24133 : aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_648 c) ≤ S.aux_sym_6643 2 * X :=
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) (Finset.mem_univ 2)) h_step_33569
  have h_step_32519 := AuxNs4820.eq_of_derivation_lem_617 D S.δ0 (aux_sym_648 c) h_step_26240 h_step_29953 h_step_16023 h_step_22731 h_step_15702
  have aux_sym_1112 := AuxNs4820.le_of_valuation_derivation_lem_276 D S.aux_sym_6643 S.δ0 (aux_sym_648 c) hap (h_step_26240 1) (h_step_26240 2) (h_step_26240 3)
  have h_step_11240 : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (aux_sym_8036 3))]
    intro h
    apply aux_sym_9897.off.1
    linear_combination aux_sym_9897.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (aux_sym_9897.aux_sym_8187 3 1 (by decide)) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
  have hu := AuxNs4820.lt_of_valuation_derivation_lem_47 D S.aux_sym_6643 S.δ0 c aux_sym_9897 aux_sym_5848 hem hR'
  have hf := AuxNs4820.lt_of_valuation_derivation_lem_79 D S.aux_sym_6643 S.δ0 c X aux_sym_9897 aux_sym_5848 hem hu hpos hlt hB.2 hcc
  have aux_sym_2239 : c ∈ ({c, aux_sym_648 c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have aux_sym_10627 : aux_sym_648 c ∈ ({c, aux_sym_648 c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, h_step_40752, h_step_27985⟩ := hu c aux_sym_2239
  obtain ⟨hu2, h_step_33477, h_step_47940⟩ := hu (aux_sym_648 c) aux_sym_10627
  obtain ⟨h_step_22870, hX1, aux_sym_4735⟩ := hf c aux_sym_2239
  obtain ⟨h42, hX2, aux_sym_2947⟩ := hf (aux_sym_648 c) aux_sym_10627
  have h_step_31616 := AuxNs4820.eq_of_derivation_lem_617 D S.δ0 c aux_sym_8036 aux_sym_9897.eq h_step_11240 hl h_step_15702
  have a1 := AuxNs4820.lt_of_valuation_lem_9 S.aux_sym_6643 _ _ _ _ _ aux_sym_5848 h_step_40752 h_step_22870
    ((aux_sym_9300 K F S.aux_sym_6643 S.δ0 aux_sym_5848 hap).2 _ h_step_40752) aux_sym_4735 h_step_31616
  have a2 := AuxNs4820.lt_of_valuation_lem_9 S.aux_sym_6643 _ _ _ _ _ aux_sym_5848 h_step_33477 h42
    ((aux_sym_9300 K F S.aux_sym_6643 S.δ0 aux_sym_5848 hap).2 _ h_step_33477) aux_sym_2947 h_step_32519
  have m1 := AuxNs4820.le_of_valuation_derivation_lem_276 D S.aux_sym_6643 S.δ0 c hap (aux_sym_8036 1) (aux_sym_8036 2) (aux_sym_8036 3)
  have r1 := AuxNs4820.of_valuation_derivation_lem_92 D S.aux_sym_6643 S.δ0 c X aux_sym_5848 aux_sym_8036 hu1 h_step_27985 hl h_step_22870 hX1 h_step_53406 m1 a1
  have r2 := AuxNs4820.of_valuation_derivation_lem_92 D S.aux_sym_6643 S.δ0 (aux_sym_648 c) X aux_sym_5848 h_step_26240 hu2 h_step_47940 h_step_22731 h42 hX2
    h_step_24133 aux_sym_1112 a2
  exact AuxNs4820.of_valuation_derivation_lem_18 D S.aux_sym_6643 c aux_sym_9897 aux_sym_5848 h_step_40752 h_step_33477 r1 r2

theorem of_derivation_alg_hom_lem_15 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 < aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (h_step_33569 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < 1)
    (hR' : aux_sym_2030 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) *
      aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ∧
      aux_sym_6281 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) 2 < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) *
        aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have hap : aux_sym_49 2 S.aux_sym_6643 S.δ0 := S.aux_sym_1668
  have aux_sym_9897 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) (i, s)) :=
    (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ aux_sym_5848 hap hz' hs (i, s)).1
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize aux_sym_78 a (algebraMap K F z) (i, s) = c at *
  have aux_sym_8036 : ∀ k, c k ≠ 0 := aux_sym_9897.ne
  have h_step_26240 : ∀ k, aux_sym_648 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [aux_sym_648, aux_sym_9897.ne]
  have h_step_29953 : aux_sym_648 c 0 ^ 8 + aux_sym_648 c 3 ^ 8 = aux_sym_648 c 1 ^ 8 + aux_sym_648 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * aux_sym_9897.eq
  have h_step_16023 : (aux_sym_648 c 2 / aux_sym_648 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (aux_sym_8036 1))]
    exact aux_sym_9897.off.1
  have h_step_22731 : lam D (aux_sym_648 c) ≠ 0 :=
    div_ne_zero (aux_sym_9897.aux_sym_8187 1 3 (by decide)) (mul_ne_zero (aux_sym_8036 3) (aux_sym_8036 1))
  have hcc := AuxNs4820.le_of_valuation_derivation_lem_293 D S.aux_sym_6643 S.δ0 c aux_sym_9897 h_step_15702 hap
  have h_step_53406 : aux_sym_8363 D S.aux_sym_6643 S.δ0 c ≤ S.aux_sym_6643 2 * X :=
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) (Finset.mem_univ 0)) h_step_33569
  have h_step_24133 : aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_648 c) ≤ S.aux_sym_6643 2 * X :=
    le_trans (Finset.le_sup (f := fun k => aux_sym_8363 D S.aux_sym_6643 S.δ0 (aux_sym_634 k c)) (Finset.mem_univ 2)) h_step_33569
  have h_step_32519 := AuxNs4820.eq_of_derivation_lem_617 D S.δ0 (aux_sym_648 c) h_step_26240 h_step_29953 h_step_16023 h_step_22731 h_step_15702
  have aux_sym_1112 := AuxNs4820.le_of_valuation_derivation_lem_276 D S.aux_sym_6643 S.δ0 (aux_sym_648 c) hap (h_step_26240 1) (h_step_26240 2) (h_step_26240 3)
  obtain ⟨hc0, hc1, aux_sym_514, hc3, hA', hla, h_step_53620⟩ :=
    AuxNs4820.lt_of_valuation_derivation_lem_69 h_step_15702 D S.aux_sym_6643 c aux_sym_9897 aux_sym_5848 hem hR'.1 hB.1
  obtain ⟨aux_sym_9466, hX, hE⟩ := AuxNs4820.lt_of_valuation_derivation_lem_14 D S.aux_sym_6643 S.δ0 c X aux_sym_9897 aux_sym_5848 hem hc0 hc1 aux_sym_514 hc3
    hA' hla h_step_53620 hpos hlt hB.2 hcc
  have a2 := AuxNs4820.lt_of_valuation_lem_9 S.aux_sym_6643 _ _ _ _ _ aux_sym_5848 hA' aux_sym_9466
    ((aux_sym_9300 K F S.aux_sym_6643 S.δ0 aux_sym_5848 hap).2 _ hA') hE h_step_32519
  have hmi := AuxNs4820.lt_of_valuation_derivation_lem_30 D S.aux_sym_6643 S.δ0 c X aux_sym_9897 aux_sym_5848 hem hc0 hc1 aux_sym_514 hc3 hA' hla
    aux_sym_9466 hX h_step_53406 h_step_24133
  exact AuxNs4820.of_valuation_derivation_lem_38 D S.aux_sym_6643 S.δ0 c aux_sym_9897 aux_sym_5848 hem hc0 hc1 aux_sym_514 hc3 hla hR'.1 hA' aux_sym_9466
    hmi aux_sym_1112 a2

theorem AuxNs4820 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) :
    aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact le_of_valuation_derivation_lem_275 D S.aux_sym_6643 _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have h_step_33569 : finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X := by
    have e : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = finsetDef_69 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap
      K F z) (i, s)) := by
      unfold auxDef_5415
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have h_step_12408 := hR
  unfold aux_sym_644 at h_step_12408
  split_ifs at h_step_12408 with h1
  · exact of_derivation_alg_hom_lem_15 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos hlt hd
      h_step_33569 h1 h_step_12408
  · exact of_derivation_alg_hom_lem_9 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos hlt hd
      h_step_33569 h1 h_step_12408

theorem eq_of_valuation_lem_221 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [aux_sym_4, Finset.sup, Fin.univ_succ, max_assoc]

theorem eq_of_valuation_lem_20 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra aux_sym_8036
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne aux_sym_8036 with hl | hl
  · have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ h_step_21241, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem eq_of_derivation_lem_202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * aux_sym_68 D b i j = b j * aux_sym_68 D b i k - b i * aux_sym_68 D b j k := by
  unfold aux_sym_68; ring

theorem of_derivation_lem_239 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : aux_sym_9970 D b) :
    b 0 * b 1 * b 2 ^ 8 * aux_sym_68 D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * aux_sym_68 D b 1 0 + b 0 * b 2 * aux_sym_246 b * aux_sym_68 D b 3 1 := by
  have h_step_21241 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h_step_21241
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at h_step_21241
    linear_combination h_step_21241
  unfold aux_sym_68 aux_sym_246
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem finset_le_of_valuation_derivation_lem_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (aux_sym_5848 : w 2 < 1) (hs : aux_sym_9970 D b)
    (hR : aux_sym_644 D w δ b) (h_step_47722 : aux_sym_5 w b ≤ w 4 * aux_sym w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = aux_sym_4 w b ∧ w (b 3) = aux_sym_4 w b ∧ w (b 1) ≤ aux_sym_4 w b ∧
      w (aux_sym_246 b) ≤ w 4 * w (b 1) ^ 8 ∧ w (aux_sym_68 D b 0 1) * aux_sym_4 w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := eq_of_valuation_lem_221 w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) with hE
  set N := aux_sym_4 w b with h_step_50861
  have h_step_45803 : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_18870 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left aux_sym_5848.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := aux_sym_5848
  have h_step_45756 : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have h_step_42814 : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (aux_sym_246 b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold aux_sym_5 aux_sym at h_step_47722
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos h_step_45803 8)] at h_step_47722
    exact h_step_47722
  have h_step_16306 : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos h_step_42814 8) h_step_18870)
  have aux_sym_3145 := eq_of_valuation_lem_20 w h_step_16306
  rw [aux_sym_3145, max_self] at hbe h_step_45756 h_step_42814
  have h_step_4308 : 0 < E := by
    have aux_sym_8036 : w (aux_sym_68 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.aux_sym_8187 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr aux_sym_8036)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (aux_sym_68 D b 0 1) * N < w (b 1) * E := by
    unfold aux_sym_644 at hR
    split_ifs at hR with hem
    · unfold aux_sym at hem
      rw [aux_sym_3145, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right h_step_45803, div_self h_step_45803.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, aux_sym_3145, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold aux_sym_2030 aux_sym aux_sym_2 at h1
        rw [aux_sym_3145, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos h_step_45803 3)
        have e1 : w (aux_sym_68 D b 0 1) / N ^ 2 * N ^ 3 = w (aux_sym_68 D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have h_step_23923 : w (b 1) = N := by
        apply le_antisymm h_step_45756
        unfold aux_sym at hem
        rw [aux_sym_3145, max_self, ← h_step_50861, not_lt, le_div_iff₀ h_step_45803, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold aux_sym at h1
        rw [eq_of_valuation_lem_221] at h1
        simp only [aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← aux_sym_3145]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, aux_sym_3145, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold aux_sym_6 aux_sym_2 at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos h_step_45803 2)] at h1
        have h2 : w (aux_sym_68 D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [h_step_23923, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 h_step_45803
  obtain ⟨hmax, aux_sym_7039⟩ := key
  have h_step_1456 : aux_sym_246 b = b 2 ^ 8 - b 3 ^ 8 := by unfold aux_sym_246; linear_combination hs.eq
  have h_step_24509 : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← h_step_1456, hmax]
    calc w (aux_sym_246 b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos h_step_42814 8) h_step_18870
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le h_step_45756 8
  have h23 := eq_of_valuation_lem_20 w h_step_24509
  rw [h23, max_self] at hmax
  exact ⟨aux_sym_3145, h23.trans hmax, hmax, h_step_45756, hbe, aux_sym_7039⟩

theorem finset_eq_of_valuation_derivation_lem_3 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : aux_sym_9970 D b) (h_step_18870 : w 4 < 1)
    (aux_sym_3145 : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (aux_sym_246 b) ≤ w 4 * w (b 1) ^ 8)
    (aux_sym_7039 : w (aux_sym_68 D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) :
    w (aux_sym_68 D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with h_step_3918
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have aux_sym_7333 : 0 < M := hb 1
  have aux_sym_6804 : 0 < N := hb 3
  have hle : ∀ i j, w (aux_sym_68 D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_12413 : ∀ i j, w (aux_sym_68 D b i j) = w (aux_sym_68 D b j i) := by
    intro i j; rw [show aux_sym_68 D b i j = -aux_sym_68 D b j i by unfold aux_sym_68; ring, Valuation.map_neg]
  have h_step_4308 : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.aux_sym_8187 0 1 (by decide)))) (hle 0 1)
  by_contra aux_sym_8036
  have h31 : w (aux_sym_68 D b 3 1) < E := lt_of_le_of_ne (hle 3 1) aux_sym_8036
  have h_step_8633 : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have h_step_30487 : w (aux_sym_68 D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (aux_sym_68 D b 0 1) * N < M * E := aux_sym_7039
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have h_step_45596 : w (aux_sym_68 D b 3 2) < E := by
    have aux_sym_8526 := of_derivation_lem_239 D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * aux_sym_68 D b 3 2) = M * M * N ^ 8 * w (aux_sym_68 D b 3 2) := by
      simp only [map_mul, map_pow]; rw [aux_sym_3145, h2]
    have aux_sym_799 : w (b 2 * b 3 * b 0 ^ 8 * aux_sym_68 D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [aux_sym_3145, h2, h_step_12413 1 0]
      calc N * N * M ^ 8 * w (aux_sym_68 D b 0 1) = N * M ^ 8 * (w (aux_sym_68 D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left aux_sym_7039 (mul_pos aux_sym_6804 (pow_pos   aux_sym_7333 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left h_step_8633 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have aux_sym_4050 : w (b 0 * b 2 * aux_sym_246 b * aux_sym_68 D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [aux_sym_3145, h2]
      calc M * N * w (aux_sym_246 b) * w (aux_sym_68 D b 3 1) ≤ M * N * w (aux_sym_246 b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos aux_sym_7333 8) h_step_18870) (mul_pos aux_sym_7333 aux_sym_6804)) h_step_4308
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left h_step_8633 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt aux_sym_799 aux_sym_4050)
    rw [← aux_sym_8526, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_46018 : w (aux_sym_68 D b 2 3) < E := by rw [h_step_12413]; exact h_step_45596
  have h_step_11356 : w (aux_sym_68 D b 3 0) < E := by
    have hc := congrArg w (eq_of_derivation_lem_202 D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * aux_sym_68 D b 3 1) < M * E by
        rw [map_mul, aux_sym_3145]; exact mul_lt_mul_of_pos_left h31 aux_sym_7333)
      (show w (b 3 * aux_sym_68 D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact aux_sym_7039))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_8183 : w (aux_sym_68 D b 2 1) < E := by
    have hc := congrArg w (eq_of_derivation_lem_202 D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * aux_sym_68 D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left h_step_46018 aux_sym_6804))
      (show w (b 2 * aux_sym_68 D b 1 3) < N * E by
        rw [map_mul, h2, h_step_12413]; exact mul_lt_mul_of_pos_left h31 aux_sym_6804))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_step_26933 : w (aux_sym_68 D b 2 0) < E := by
    have hc := congrArg w (eq_of_derivation_lem_202 D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * aux_sym_68 D b 2 3) < N * E by
        rw [map_mul, aux_sym_3145]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left h_step_46018 aux_sym_6804))
      (show w (b 2 * aux_sym_68 D b 0 3) < N * E by
        rw [map_mul, h2, h_step_12413]; exact mul_lt_mul_of_pos_left h_step_11356 aux_sym_6804))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have aux_sym_3246 : ∀ i j, w (aux_sym_68 D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h_step_30487 | exact h_step_46018 | exact h_step_45596 | exact h_step_11356 | exact h_step_8183 | exact h_step_26933
      | (rw [h_step_12413]; first | exact h_step_30487 | exact h_step_11356 | exact h_step_8183 | exact h_step_26933 | exact h31)
      | (simp [aux_sym_68]; exact h_step_4308)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le h_step_4308
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => aux_sym_3246 q.1 q.2)

theorem eq_of_valuation_derivation_lem_339 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (aux_sym_5848 : w 2 < 1) (hs : aux_sym_9970 D b) (hR : aux_sym_644 D w δ b) (hpos : aux_sym_7 D w b = X ^ 2)
    (h_step_47722 : aux_sym_5 w b ≤ w 4 * aux_sym w b ^ 8) : w (aux_sym_1755 D b) = X := by
  obtain ⟨aux_sym_3145, h_step_16116, h_step_5069, hMN, hbe, aux_sym_7039⟩ := finset_le_of_valuation_derivation_lem_12 aux_sym_5848 hs hR h_step_47722
  have aux_sym_755 : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have h_step_18870 : w 4 < 1 := by
    rw [aux_sym_755]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left aux_sym_5848.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := aux_sym_5848
  have h_step_27883 : w (b 1) ≤ w (b 3) := by rw [h_step_5069]; exact hMN
  have h_step_44872 : w (aux_sym_68 D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2) := by
    rw [h_step_5069]; exact aux_sym_7039
  have hE := finset_eq_of_valuation_derivation_lem_3 hs h_step_18870 aux_sym_3145 (h_step_16116.trans h_step_5069.symm) h_step_27883 hbe h_step_44872
  have h_step_47541 := hpos
  unfold aux_sym_7 at h_step_47541
  rw [max_eq_right h_step_47722] at h_step_47541
  unfold aux_sym_2 aux_sym aux_sym_5 at h_step_47541
  rw [← hE, aux_sym_3145, max_self, ← h_step_5069, aux_sym_755] at h_step_47541
  have aux_sym_7333 : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have aux_sym_6804 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have aux_sym_9449 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (aux_sym_1755 D b) ^ 2 = X ^ 2 := by
    rw [← h_step_47541]
    unfold aux_sym_1755 lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (aux_sym_1755 D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem alg_hom_eq_of_derivation_lem_39 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) (h_step_47722 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8) :
    S.aux_sym_6643 (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_step_2799 := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) aux_sym_5848 S.aux_sym_1668 hz' hs (i, s)).1
  exact eq_of_valuation_derivation_lem_339 aux_sym_5848 h_step_2799 hR hpos h_step_47722


theorem aux_sym_8966 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ (aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' ≤ aux_sym_9748 γ) := by
  have e : γ ≤ γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) ≤ toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem aux_lt_lem_349 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (aux_sym_8966 h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem aux_lt_lem_811 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : aux_sym_9748 γ = aux_sym_9748 γ') :
    aux_sym_6360 γ < aux_sym_6360 γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (aux_sym_8966 h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (aux_sym_5763 h h' h1 ho) (ne_of_lt hlt)

theorem lt_of_derivation_lem_56 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {γ : Γ} (ho : aux_sym_9748 γ = 0) (g : F)
    (h : γ < S.aux_sym_6643 g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply aux_lt_lem_349 hd
  rw [S.size d g]
  exact aux_lt_lem_811 h0 h (by rw [ho, S.aux_sym_4058])

theorem lt_of_derivation_lem_145 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.aux_sym_6643 g < S.aux_sym_6643 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply aux_lt_lem_349 hd
  rw [S.size d g, S.size d h]
  exact aux_lt_lem_811 ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.aux_sym_4058, S.aux_sym_4058])

theorem eq_of_valuation_lem_289 {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hl | hl
  · have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem eq_of_valuation_lem_390 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold aux_sym_4
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem eq_of_derivation_lem_148 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, alg_hom_eq_lem_94 S d]

theorem aux_le_lem_6210 {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem aux_eq_lem_9085 {F : Type} (c : Fin 4 → F) :
    aux_sym_648 c 0 = c 2 ∧ aux_sym_648 c 1 = c 3 ∧ aux_sym_648 c 2 = c 0 ∧ aux_sym_648 c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem aux_eq_lem_1068 {F : Type} (c : Fin 4 → F) : aux_sym_648 (aux_sym_648 c) = c := by
  funext j; fin_cases j <;> rfl

theorem aux_sym_7096 {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    aux_sym_389 s' x = aux_sym_389 s x ∨ aux_sym_389 s' x = aux_sym_648 (aux_sym_389 s x) := by
  cases s <;> cases s' <;> simp [aux_sym_389, aux_eq_lem_1068]

theorem eq_of_valuation_lem_387 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
  rw [eq_of_valuation_lem_390, eq_of_valuation_lem_390]; exact max_comm _ _

theorem finset_le_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (aux_sym_68 D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 c) q.1 q.2) := by
  have h : ∀ j : Fin 4, aux_sym_648 c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : aux_sym_68 D (aux_sym_648 c) (k + 2) (l + 2) = aux_sym_68 D c k l := by simp only [aux_sym_68, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem eq_of_derivation_lem_68 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : aux_sym_9970 D b) :
    derivationDef_66 D b = derivationDef_55 D b + 2 * aux_sym_1755 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have aux_sym_6793 :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have h_step_21241 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_step_21241
    linear_combination (-1 : F) * hD
  have aux_sym_4295 : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : derivationDef_66 D b - derivationDef_55 D b - 2 * aux_sym_1755 D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold derivationDef_66 derivationDef_55 aux_sym_1755 aux_sym_246 lam aux_sym_68
    field_simp
    ring
  rw [aux_sym_6793, aux_sym_4295] at e1
  linear_combination e1

theorem eq_of_derivation_lem_738 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : aux_sym_9970 D b) : aux_sym_1755 D (aux_sym_648 b) = aux_sym_1755 D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : aux_sym_246 (aux_sym_648 b) = aux_sym_246 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have aux_sym_6910 : lam D (aux_sym_648 b) = - lam D b := by
    show aux_sym_68 D (aux_sym_648 b) 3 1 / (b 3 * b 1) = -(aux_sym_68 D b 3 1 / (b 1 * b 3))
    simp only [aux_sym_68, aux_eq_lem_9085]
    field_simp
    ring
  unfold aux_sym_1755
  rw [aux_sym_6910, hbe]
  show (-lam D b) ^ 2 * aux_sym_246 b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * aux_sym_246 b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem eq_of_derivation_lem_186 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : aux_sym_9970 D b) : derivationDef_55 D (aux_sym_648 b) = -derivationDef_66 D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold derivationDef_55 derivationDef_66 lam
  simp only [aux_sym_68, aux_eq_lem_9085]
  field_simp
  ring

theorem eq_of_derivation_lem_354 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : aux_sym_9970 D b) : derivationDef_66 D (aux_sym_648 b) = -derivationDef_55 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold derivationDef_55 derivationDef_66 lam
  simp only [aux_sym_68, aux_eq_lem_9085]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_229 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (aux_sym_3145 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : aux_sym_644 D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : aux_sym_4 w b = w (b 1) := by
    rw [eq_of_valuation_lem_390, aux_sym_3145, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : aux_sym w b = 1 := by rw [aux_sym, aux_sym_3145, max_self, hN, div_self hP]
  unfold aux_sym_644 at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [aux_sym, eq_of_valuation_lem_387, hN, div_eq_one_iff_eq hP] at he
  have aux_sym_7719 : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at aux_sym_7719
  exact absurd aux_sym_7719 (ne_of_lt hlt)

theorem le_of_valuation_derivation_lem_4 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : aux_sym_9970 D b) (hX : X ≠ 0)
    (aux_sym_3145 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (h_step_47722 : w (aux_sym_246 b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : aux_sym_2658 D w δ b ≤ X ^ 2) (hN : auxDef_5415 D w δ b ≤ w 2 * X) :
    w (aux_sym_1755 D b) ≤ X ∧ w (derivationDef_55 D b) ≤ w 2 * X ∧ w (derivationDef_66 D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (derivationDef_55 D b) < w 2 * X) := by
  have aux_sym_989 := hb.ne 0
  have hb1 := hb.ne 1
  have h_step_52102 := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h_step_52102
  have h_step_21213 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : aux_sym_4 w b = w (b 3) := by
    rw [eq_of_valuation_lem_390, aux_sym_3145, h23, max_self, max_self, max_eq_right hPQ]
  have hem : aux_sym w b = w (b 1 / b 3) := by
    rw [aux_sym, aux_sym_3145, max_self, hN', map_div₀]
  have hep : aux_sym_2 D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [aux_sym_2, hN']
  have h_step_27641 : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ aux_sym_2 D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact aux_le_lem_6210 _ hx'
  have h_step_54719 : w (aux_sym_68 D b 3 1 / b 3 ^ 2) ≤ aux_sym_2 D w b :=
    h_step_27641 _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : aux_sym_5 w b = w (aux_sym_246 b / b 3 ^ 8) := by rw [aux_sym_5, hN', map_div₀, map_pow]
  have h_step_51084 : w 4 * aux_sym w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (aux_sym_246 b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h_step_47722)).mpr h_step_47722
  have h_step_40522 : aux_sym_5 w b < w 4 * aux_sym w b ^ 8 := by
    have e : aux_sym_246 b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (aux_sym_246 b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, h_step_51084, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, h_step_52102, h4])
  have h_step_27048 : w (aux_sym_1755 D b) ^ 2 ≤ aux_sym_7 D w b := by
    rw [aux_sym_7, max_eq_right h_step_40522.le]
    have aux_sym_801 : aux_sym_1755 D b ^ 2 = (aux_sym_68 D b 3 1 / b 3 ^ 2) ^ 4 * (aux_sym_246 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold aux_sym_1755 lam
      field_simp
      ring
    have h_step_35953 : w ((aux_sym_68 D b 3 1 / b 3 ^ 2) ^ 4 * (aux_sym_246 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (aux_sym_68 D b 3 1 / b 3 ^ 2) ^ 4 * aux_sym_5 w b ^ 2 /
        (aux_sym w b ^ 4 * (w 4 * aux_sym w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, aux_sym_801, h_step_35953]
    exact aux_le_lem_6210 _ (mul_le_mul_left (pow_le_pow_left' h_step_54719 4) _)
  have h_step_2415 : aux_sym_7 D w b ≤ aux_sym_2658 D w δ b := le_max_of_le_left (le_max_right _ _)
  have aux_sym_5764 : w (aux_sym_1755 D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((h_step_27048.trans h_step_2415).trans hx)
  have h_step_42392 : aux_sym_2658 D w δ b ≤ (w 2 * (aux_sym w b * aux_sym_2 D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (h_step_27641 g hg) _) 2) _) 2
  have aux_sym_8036 : aux_sym_6 D w b * aux_sym_2 D w b ≤ w 2 * X := by
    have e : auxDef_5415 D w δ b = aux_sym_6 D w b * aux_sym_2 D w b := by rw [auxDef_5415, if_pos h_step_42392]
    exact e ▸ hN
  have h_step_7428 : w (aux_sym_68 D b 0 1 / b 3 ^ 2) ≤ aux_sym_6 D w b := by
    rw [aux_sym_6, hN', map_div₀, map_pow]
    exact aux_le_lem_6210 _ (le_max_left _ _)
  have eT : derivationDef_55 D b = aux_sym_68 D b 0 1 / b 3 ^ 2 * (aux_sym_68 D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold derivationDef_55 lam aux_sym_68
    field_simp
    ring
  have hT : w (derivationDef_55 D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, aux_sym_3145, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' h_step_7428 h_step_54719).trans aux_sym_8036) _
  have aux_sym_1386 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have h_step_18631 : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero h_step_21213 hX)
  have h12 : w (derivationDef_55 D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' aux_sym_1386)
  refine ⟨aux_sym_5764, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right h_step_18631 ?_)⟩
  · rw [eq_of_derivation_lem_68 D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right aux_sym_5764 _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem alg_hom_le_of_derivation_lem (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) (h_step_47722 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.aux_sym_6643 (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) = X)
    (hlt : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X) ∧
      (aux_sym (S.w d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := aux_sym_78 a ζ (i, s) with hc
  have h_step_41701 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have aux_sym_9897 : aux_sym_9970 D c := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a ζ h_step_41701 S.aux_sym_1668 hz' hs (i, s)).1
  have hc0 := aux_sym_9897.ne 0
  have hc1 := aux_sym_9897.ne 1
  have hc3 := aux_sym_9897.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = aux_sym_246 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * aux_sym_9897.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have h_step_24993 := eq_of_valuation_lem_390 S.aux_sym_6643 c
  have h_step_2910 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.aux_sym_6643).mpr hc0)) ?_)
    rw [h_step_24993]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.aux_sym_6643 (aux_sym_246 c) < S.aux_sym_6643 4 * max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) ^ 8 := by
    have h := hlt
    unfold aux_sym_5 aux_sym at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 h_step_2910))] at h
  have h_step_39727 : S.aux_sym_6643 (c 0) = S.aux_sym_6643 (c 1) :=
    eq_of_valuation_lem_289 (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ h_step_41701)))
  have aux_sym_7333 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = S.aux_sym_6643 (c 1) := by rw [h_step_39727, max_self]
  have h_step_15830 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = aux_sym_4 S.aux_sym_6643 c := by
    have hR' := hR
    unfold aux_sym_644 at hR'
    split_ifs at hR' with hem
    · unfold aux_sym at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr h_step_2910)] at hem
      rw [h_step_24993] at hem ⊢
      rcases le_total (max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1))) (max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [aux_sym, eq_of_valuation_lem_387, div_eq_one_iff_eq h_step_2910] at he
      exact he
  have h_step_23490 : S.aux_sym_6643 (c 2) = S.aux_sym_6643 (c 3) := by
    apply eq_of_valuation_lem_289
    rw [hbe, h_step_15830]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ h_step_41701)).trans
      (pow_le_pow_left' ?_ 8))
    rw [h_step_24993]; exact le_max_left _ _
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 c = S.aux_sym_6643 (c 3) := by rw [← h_step_15830, h_step_23490, max_self]
  have h13 : S.aux_sym_6643 (c 1) ≤ S.aux_sym_6643 (c 3) := by
    rw [← aux_sym_6804, h_step_24993]; exact le_max_of_le_left (le_max_right _ _)
  have aux_sym_1538 : S.aux_sym_6643 (aux_sym_246 c) < S.aux_sym_6643 (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← aux_sym_7333]; exact hlt'
  have h_step_56180 : S.aux_sym_6643 (aux_sym_246 c) < S.aux_sym_6643 (4 * c 3 ^ 8) := lt_of_lt_of_le aux_sym_1538 (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, aux_sym_2439⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
  have hg0 : S.aux_sym_6643 (aux_sym_68 D c q0.1 q0.2) ≠ 0 := by
    rw [← aux_sym_2439]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.aux_sym_6643).mpr
      (aux_sym_9897.aux_sym_8187 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : aux_sym_68 D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have h_step_9071 : X ^ 2 < S.aux_sym_6643 ((2 * (c 1 / c 3 * (aux_sym_68 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have h_step_16991 : aux_sym S.aux_sym_6643 c = S.aux_sym_6643 (c 1 / c 3) := by rw [aux_sym, aux_sym_7333, aux_sym_6804, map_div₀]
    have h_step_20981 : aux_sym_2 D S.aux_sym_6643 c = S.aux_sym_6643 (aux_sym_68 D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [aux_sym_2, aux_sym_2439, aux_sym_6804, map_div₀, map_pow]
    have h_step_53090 : aux_sym_5 S.aux_sym_6643 c = S.aux_sym_6643 (aux_sym_246 c / c 3 ^ 8) := by rw [aux_sym_5, aux_sym_6804, map_div₀, map_pow]
    rw [← hpos, aux_sym_7, max_eq_right hlt.le, h_step_16991, h_step_20981, h_step_53090]
    have e : (aux_sym_68 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (aux_sym_246 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (aux_sym_68 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (aux_sym_246 c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.aux_sym_6643 (aux_sym_68 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.aux_sym_6643 (aux_sym_246 c / c 3 ^ 8) ^ 2 /
        (S.aux_sym_6643 (c 1 / c 3) ^ 4 * (S.aux_sym_6643 4 * S.aux_sym_6643 (c 1 / c 3) ^ 8)) =
        S.aux_sym_6643 ((aux_sym_68 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (aux_sym_246 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le aux_sym_1538)).mpr aux_sym_1538
  have h_step_16732 : X ^ 2 < S.aux_sym_6643 ((2 * (c 3 / c 1 * (aux_sym_68 D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le h_step_9071 ?_
    have e : (2 * (c 3 / c 1 * (aux_sym_68 D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (aux_sym_68 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have h_step_51372 : aux_sym_9748 (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.aux_sym_4058 _
  intro d
  have aux_sym_5848 := eq_of_derivation_lem_148 S d
  have h_step_38452 : S.w d 2 < 1 := aux_sym_5848 ▸ h_step_41701
  have h_step_47959 := lt_of_derivation_lem_145 S d aux_sym_1538
  have h_step_18527 := lt_of_derivation_lem_145 S d h_step_56180
  have aux_sym_5877 : S.w d (c 0) = S.w d (c 1) := by
    apply eq_of_valuation_lem_289
    refine lt_of_lt_of_le h_step_47959 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_step_38452)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have h_step_49662 : S.w d (c 2) = S.w d (c 3) := by
    apply eq_of_valuation_lem_289
    rw [hbe]
    refine lt_of_lt_of_le h_step_18527 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h_step_38452)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have h_step_20600 : aux_sym_4 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [eq_of_valuation_lem_390, aux_sym_5877, h_step_49662, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((h_step_46992 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := eq_of_derivation_lem_341 h_step_24630 S a ζ hz' hs d (i, s')
  have h_step_31198 := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have h_step_3918 : auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases aux_sym_7096 s s' (aux_sym_425 ζ i a) with hs' | hs'
  ·
    have hcc : aux_sym_78 a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd h_step_3918
    have hPQ := le_of_valuation_derivation_lem_229 D (S.w d) (S.δ d) c hc1 aux_sym_5877 h_step_49662 hR'
    obtain ⟨h1, h2, h3, h_step_6129⟩ := le_of_valuation_derivation_lem_4 D (S.w d) (S.δ d) c X (aux_sym_68 D c q0.1 q0.2) aux_sym_9897
      hX aux_sym_5877 h_step_49662 hPQ h_step_47959 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ q0)) (lt_of_derivation_lem_56 S d h_step_51372 _ h_step_9071) hxd h_step_3918
    rw [aux_sym_5848] at h2 h3 h_step_6129
    refine ⟨h1, h2, h3, fun hem => h_step_6129 ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [aux_sym, aux_sym_5877, max_self, h_step_20600, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [aux_sym, eq_of_valuation_lem_387, h_step_20600, max_eq_right hPQ] at hem
      have h_step_7172 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_step_49662, max_self, div_self hQ] at h_step_7172
      exact absurd h_step_7172 (lt_irrefl _)
  ·
    have hcc : aux_sym_78 a ζ (i, s') = aux_sym_648 c := hs'
    rw [hcc] at hR' hxd h_step_3918 h_step_31198
    have hPQ := le_of_valuation_derivation_lem_229 D (S.w d) (S.δ d) (aux_sym_648 c) hc3 h_step_49662 aux_sym_5877 hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, h_step_6129⟩ := le_of_valuation_derivation_lem_4 D (S.w d) (S.δ d) (aux_sym_648 c) X
      (aux_sym_68 D c q0.1 q0.2) h_step_31198 hX h_step_49662 aux_sym_5877 hPQ (by rw [hbx]; exact h_step_18527)
      (finset_le_of_valuation_derivation_lem_11 D (S.w d) c q0.1 q0.2)
      (lt_of_derivation_lem_56 S d h_step_51372 _ h_step_16732) hxd h_step_3918
    rw [aux_sym_5848, eq_of_derivation_lem_186 D c aux_sym_9897, Valuation.map_neg] at h2 h_step_6129
    rw [aux_sym_5848, eq_of_derivation_lem_354 D c aux_sym_9897, Valuation.map_neg] at h3
    rw [eq_of_derivation_lem_738 D c aux_sym_9897] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => h_step_6129 ?_⟩
    · rw [aux_sym, aux_sym_5877, max_self, h_step_20600, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [aux_sym, eq_of_valuation_lem_387, h_step_20600, max_eq_right hle] at hem
      have h_step_7172 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [h_step_49662, max_self, div_self hQ] at h_step_7172
      exact lt_irrefl _ h_step_7172

theorem aux_eq_lem_12792 {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem eq_of_derivation_lem_604 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    aux_sym_68 D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold aux_sym_68
  field_simp

theorem of_derivation_lem_129 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (aux_sym_68 D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (aux_sym_68 D c 1 0 / (c 1 * c 0)) =
      aux_sym_68 D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have h_step_21241 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h_step_21241
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [aux_eq_lem_12792 (aux_sym_8036 0), aux_eq_lem_12792 (aux_sym_8036 1), aux_eq_lem_12792 (aux_sym_8036 2),
      aux_eq_lem_12792 (aux_sym_8036 3)]
    have h_step_46257 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at h_step_21241
      linear_combination h_step_21241
    rcases mul_eq_zero.mp h_step_46257 with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [eq_of_derivation_lem_604 D c 3 2 (aux_sym_8036 3) (aux_sym_8036 2), eq_of_derivation_lem_604 D c 1 0 (aux_sym_8036 1) (aux_sym_8036 0),
    eq_of_derivation_lem_604 D c 3 1 (aux_sym_8036 3) (aux_sym_8036 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem eq_of_derivation_lem_27 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    derivationDef_66 D c - derivationDef_55 D c = 2 * aux_sym_1755 D c := by
  have hk := of_derivation_lem_129 D c aux_sym_8036 heq
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  calc derivationDef_66 D c - derivationDef_55 D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (aux_sym_68 D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (aux_sym_68 D c 1 0 / (c 1 * c 0))) := by
        unfold derivationDef_66 derivationDef_55
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (aux_sym_68 D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * aux_sym_1755 D c := by
        unfold aux_sym_1755 aux_sym_246 lam
        field_simp

theorem le_of_derivation_lem_27 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (aux_sym_8036 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (derivationDef_55 D c) ≤ S.aux_sym_6643 2 * X) (aux_sym_4030 : S.w d (derivationDef_66 D c) ≤ S.aux_sym_6643 2 * X) :
    S.w d (aux_sym_1755 D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have aux_sym_5848 : S.w d 2 = S.aux_sym_6643 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact aux_sym_5763 (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.aux_sym_4058])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (aux_sym_1755 D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← eq_of_derivation_lem_27 D c aux_sym_8036 heq, aux_sym_5848]
    exact le_trans (Valuation.map_sub _ _ _) (max_le aux_sym_4030 h12)
  calc S.w d (aux_sym_1755 D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (aux_sym_1755 D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem eq_of_derivation_lem_495 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    derivationDef_55 D (aux_sym_648 c) = - derivationDef_66 D c := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  simp only [derivationDef_55, derivationDef_66, lam, aux_sym_68, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem eq_of_derivation_lem_290 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    derivationDef_66 D (aux_sym_648 c) = - derivationDef_55 D c := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  simp only [derivationDef_55, derivationDef_66, lam, aux_sym_68, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem eq_of_derivation_lem_237 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    aux_sym_1755 D (aux_sym_648 c) = aux_sym_1755 D c := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [aux_sym_1755, aux_sym_246, lam, aux_sym_68, aux_sym_648, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def auxDef_13156 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem aux_mono_lem_132 : Monotone auxDef_13156 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem aux_lem_4825 {γ : Γ} (h : γ ≠ 0) :
    auxDef_13156 γ =
      ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [aux_eq_lem_2280 h]
  unfold auxDef_13156
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem aux_eq_lem_7746 {γ : Γ} (h : aux_sym_9748 γ = 0) : auxDef_13156 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [aux_lem_4825 h0]
  conv_rhs => rw [aux_eq_lem_2280 h0, h, neg_zero]

theorem eq_of_derivation_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) :
    auxDef_13156 (S.w d g) = S.aux_sym_6643 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [aux_lem_4825 h1, S.size d g]
  conv_rhs => rw [aux_eq_lem_2280 h0, S.aux_sym_4058 g, neg_zero]

theorem eq_of_derivation_lem_417 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    auxDef_13156 (aux_sym_4 (S.w d) b) = aux_sym_4 S.aux_sym_6643 b := by
  unfold aux_sym_4
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ aux_mono_lem_132 (map_zero _)]
  simp only [Function.comp_def, eq_of_derivation_lem_262]

theorem eq_of_derivation_lem_350 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    auxDef_13156 (aux_sym (S.w d) b) = aux_sym S.aux_sym_6643 b := by
  unfold aux_sym
  rw [map_div₀, aux_mono_lem_132.map_max, eq_of_derivation_lem_262, eq_of_derivation_lem_262,
    eq_of_derivation_lem_417]

theorem lt_of_derivation_lem_126 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : aux_sym_9748 Y = 0)
    (h : S.aux_sym_6643 g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := aux_mono_lem_132 (not_lt.mp hc)
  rw [aux_eq_lem_7746 hY, eq_of_derivation_lem_262] at h1
  exact absurd h (not_lt.mpr h1)

theorem eq_of_derivation_lem_720 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : S.w d 2 = S.aux_sym_6643 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, alg_hom_eq_lem_94 S d]

theorem of_derivation_lem_209 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : aux_sym_49 2 S.aux_sym_6643 (S.δ d) := by
  have hp := fun x => eq_of_derivation_lem_262 S d x
  obtain ⟨aux_sym_1264, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := aux_mono_lem_132 (aux_sym_1264 g h)
    rwa [map_mul, aux_mono_lem_132.map_max, hp, hp, hp, hp] at this
  · have := aux_mono_lem_132 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := aux_mono_lem_132 hpr
    rwa [map_mul, hp, hp] at this

theorem aux_eq_lem_2694 {F : Type} (b : Fin 4 → F) : aux_sym_648 (aux_sym_648 b) = b := by
  funext j
  fin_cases j <;> rfl

theorem aux_eq_lem_2086 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    aux_sym_78 a ζ (i, !s) = aux_sym_648 (aux_sym_78 a ζ (i, s)) := by
  cases s <;> simp [aux_sym_78, aux_sym_389, aux_eq_lem_2694]

theorem eq_of_valuation_lem_325 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 b i)) (Finset.mem_univ 1)

theorem eq_of_derivation_lem_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : aux_sym (S.w d) b = 1) : aux_sym S.aux_sym_6643 b = 1 := by
  rw [← eq_of_derivation_lem_350 S d, h, map_one]

theorem eq_of_derivation_lem_312 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) 0 = aux_sym_14 D c (δ ∘ c) 2 := by
  unfold aux_sym_14
  simp [Matrix.det_fin_three, aux_sym_648, Fin.succAbove]
  ring

def derivationDef_36 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def auxDef_5767 {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def derivationDef_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def derivationDef_121 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * aux_decl_519 D δ (aux_sym_648 c) / 2 - derivationDef_36 D c * derivationDef_16 D δ c ^ 2 - derivationDef_55 D c / 2

def derivationDef_130 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  aux_sym_9970 D c ∧ X ≠ 0 ∧ aux_sym_9748 X = 0 ∧ aux_sym_644 D S.aux_sym_6643 S.δ0 c ∧ S.aux_sym_6643 (c 0) = S.aux_sym_6643 (c 1) ∧
    S.aux_sym_6643 (c 2) = aux_sym_4 S.aux_sym_6643 c ∧ S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c ∧ aux_sym_5 S.aux_sym_6643 c = S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 c ^ 8 ∧
    X = S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 ∧ S.aux_sym_6643 (aux_sym_1755 D c) = X ∧
    aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ≤ S.aux_sym_6643 2 * X ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 c) < X

namespace AuxNs3960

theorem eq_of_valuation_lem_185 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = aux_sym_4 w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 w c ^ 8) :
    w (c 2) = aux_sym_4 w c ∧ w (c 3) = aux_sym_4 w c := by
  have h2 : w (c 2) ≤ aux_sym_4 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ aux_sym_4 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with aux_sym_1247 | e2
  · exfalso
    have aux_sym_7858 : w (c 3) = aux_sym_4 w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt aux_sym_1247)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, aux_sym_7858]
      exact pow_lt_pow_left₀ aux_sym_1247 zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, aux_sym_7858] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with aux_sym_2187 | aux_sym_7858
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ aux_sym_2187 zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact aux_sym_7858


theorem le_of_valuation_derivation_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (hR : aux_sym_644 D w δ c) :
    w (c 2) = aux_sym_4 w c ∧ w (c 3) = aux_sym_4 w c ∧ aux_sym w (aux_sym_648 c) = 1 ∧ aux_sym w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ aux_sym_4 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ aux_sym_4 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ aux_sym_4 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ aux_sym_4 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < aux_sym_4 w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have h_step_2030 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < aux_sym_4 w c ^ 8 := by
    unfold aux_sym_644 at hR
    split_ifs at hR with hem
    · unfold aux_sym at hem
      rw [div_lt_one₀ hN] at hem
      have aux_sym_7933 : w (c 0) < aux_sym_4 w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < aux_sym_4 w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (aux_sym_4 w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : aux_sym_4 w c < aux_sym_4 w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact aux_sym_7933
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ aux_sym_7933 zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold aux_sym at hA
      rw [eq_of_valuation_lem_325, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold aux_sym_5 aux_sym_246 at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, aux_sym_7858⟩ := eq_of_valuation_lem_185 w c h_step_2030.1 h_step_2030.2
  refine ⟨e2, aux_sym_7858, ?_, ?_⟩
  · unfold aux_sym
    rw [eq_of_valuation_lem_325]
    show max (w (c 2)) (w (c 3)) / aux_sym_4 w c = 1
    rw [h_step_2030.1, div_self hN.ne']
  · unfold aux_sym
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem aux_eq_lem_6461 {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    aux_sym_648 c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem eq_of_derivation_lem_414 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    aux_sym_68 D (aux_sym_648 c) i j = aux_sym_68 D c (i + 2) (j + 2) := by
  simp only [aux_sym_68, aux_eq_lem_6461]

theorem aux_eq_lem_12558 (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem eq_of_valuation_derivation_lem_288 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_2 D w (aux_sym_648 c) = aux_sym_2 D w c := by
  unfold aux_sym_2
  rw [eq_of_valuation_lem_325]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [eq_of_derivation_lem_414]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : aux_sym_68 D c q.1 q.2 = aux_sym_68 D (aux_sym_648 c) (q.1 + 2) (q.2 + 2) := by
      rw [eq_of_derivation_lem_414, aux_eq_lem_12558, aux_eq_lem_12558]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem eq_of_valuation_derivation_lem_244 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_6 D w (aux_sym_648 c) = aux_sym_6 D w c := by
  unfold aux_sym_6
  rw [eq_of_valuation_lem_325]
  show max (w (aux_sym_68 D c 2 3)) (w (aux_sym_68 D c 0 1)) / _ = _
  rw [max_comm]

theorem eq_of_valuation_derivation_lem_201 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : aux_sym_9970 D c) :
    aux_sym_5 w (aux_sym_648 c) = aux_sym_5 w c := by
  unfold aux_sym_5
  rw [eq_of_valuation_lem_325]
  have hb : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem eq_of_derivation_lem_271 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    aux_sym_14 D (aux_sym_648 c) (δ ∘ aux_sym_648 c) k = aux_sym_14 D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold aux_sym_14
    simp [Matrix.det_fin_three, aux_sym_648, Fin.succAbove]
    ring

theorem eq_of_valuation_derivation_lem_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    aux_sym_6281 D w δ (aux_sym_648 c) k = aux_sym_6281 D w δ c (k + 2) := by
  unfold aux_sym_6281 aux_sym_3
  rw [eq_of_derivation_lem_271, eq_of_valuation_lem_325]

theorem eq_of_valuation_derivation_lem_45 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    aux_sym_9735 D w δ (aux_sym_648 c) = aux_sym_9735 D w δ c := by
  unfold aux_sym_9735
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [eq_of_valuation_derivation_lem_38]
    exact Finset.le_sup (f := aux_sym_6281 D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← aux_eq_lem_12558 k, ← eq_of_valuation_derivation_lem_38]
    exact Finset.le_sup (f := aux_sym_6281 D w δ (aux_sym_648 c)) (Finset.mem_univ _)

theorem eq_of_valuation_derivation_lem_129 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (hR : aux_sym_644 D w δ c) (h1 : aux_sym w c = 1) :
    aux_sym_644 D w δ (aux_sym_648 c) ∧ aux_sym_2 D w (aux_sym_648 c) = aux_sym_2 D w c := by
  have hep := eq_of_valuation_derivation_lem_288 D w c
  have hn1 : ¬ aux_sym w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold aux_sym_644 at hR
  rw [if_neg hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold aux_sym_644
  rw [if_neg (by rw [ha]; exact lt_irrefl 1), aux_eq_lem_2694, hep,
    eq_of_valuation_derivation_lem_201 D w c hs, eq_of_valuation_derivation_lem_244, eq_of_valuation_derivation_lem_45]
  exact ⟨h1, hb, hnn, hj⟩

theorem le_of_valuation_derivation_lem_328 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : aux_sym_9970 D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : aux_sym_644 D w δ c)
    (aux_sym_5944 : aux_sym_2658 D w δ c ≤ X ^ 2) (hN : auxDef_5415 D w δ c ≤ w 2 * X)
    (h_step_47722 : aux_sym_2658 D w δ c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2) :
    w (derivationDef_55 D c) ≤ w 2 * X ∧ w (derivationDef_66 D c) ≤ w 2 * X ∧
      (aux_sym w c < 1 → w (derivationDef_55 D c) < w 2 * X) := by
  obtain ⟨aux_sym_514, hc3, -, h_step_22516⟩ := le_of_valuation_derivation_lem_262 D w δ c hs hR
  have aux_sym_8036 := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (aux_sym_8036 i)
  have h_step_37854 : aux_sym_4 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have aux_sym_5848 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_step_18870 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : aux_sym w c ≠ 0 := by
    unfold aux_sym
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) h_step_37854
  have hP : ∀ i j, w (aux_sym_68 D c i j) / aux_sym_4 w c ^ 2 ≤ aux_sym_2 D w c := fun i j => by
    unfold aux_sym_2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : aux_sym_2 D w c ≠ 0 := by
    have aux_sym_3145 : w (aux_sym_68 D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.aux_sym_8187 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero aux_sym_3145 (pow_ne_zero _ h_step_37854))) (hP 0 1))
  have hpd : aux_sym_7 D w c ≤ (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_step_47722
  have hnb : aux_sym_5 w c ≤ w 4 * aux_sym w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have h_step_53090 : aux_sym_5 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold aux_sym_7 at hpd
    rw [max_eq_left h.le] at hpd
    rw [h_step_18870] at h
    have e1 : aux_sym_2 D w c ^ 4 * aux_sym_5 w c ^ 2 / (aux_sym w c ^ 4 * aux_sym_5 w c) =
        aux_sym_2 D w c ^ 4 * aux_sym_5 w c / aux_sym w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 * aux_sym w c ^ 4 =
        aux_sym_2 D w c ^ 4 * (w 2 ^ 2 * aux_sym w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have h_step_8410 : aux_sym_5 w c < aux_sym w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [h_step_18870]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have aux_sym_3145 : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (aux_sym_246 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold aux_sym_246
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : aux_sym_5 w c = aux_sym w c ^ 8 := by
      unfold aux_sym_5 aux_sym
      rw [hb, div_pow]
    exact absurd this (ne_of_lt h_step_8410)
  have hc1 : w (c 1) = aux_sym w c * aux_sym_4 w c := by
    unfold aux_sym
    rw [aux_sym_3145, max_self, div_mul_cancel₀ _ h_step_37854]
  have hc0 : w (c 0) = aux_sym w c * aux_sym_4 w c := aux_sym_3145.trans hc1
  have h_step_46842 : aux_sym_6 D w c * aux_sym_2 D w c ≤ w 2 * X := by
    have e : auxDef_5415 D w δ c = aux_sym_6 D w c * aux_sym_2 D w c := by
      unfold auxDef_5415
      simp only [h_step_47722, ite_true]
    rw [← e]
    exact hN
  have h_step_15279 : w (aux_sym_68 D c 1 0) / aux_sym_4 w c ^ 2 ≤ aux_sym_6 D w c := by
    have e : aux_sym_68 D c 1 0 = -(aux_sym_68 D c 0 1) := by
      unfold aux_sym_68
      ring
    unfold aux_sym_6
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (derivationDef_55 D c) ≤ w 2 * X * aux_sym w c := by
    have e : w (derivationDef_55 D c) =
        w (aux_sym_68 D c 3 1) / aux_sym_4 w c ^ 2 * (w (aux_sym_68 D c 1 0) / aux_sym_4 w c ^ 2) * aux_sym w c := by
      simp only [derivationDef_55, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ h_step_46842) le_rfl
    rw [mul_comm (aux_sym_6 D w c)]
    exact mul_le_mul' (hP 3 1) h_step_15279
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero aux_sym_5848 hX)
  have h_step_38535 : w (derivationDef_55 D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le h_step_22516)
  have aux_sym_5764 : w (aux_sym_1755 D c) ≤ X := by
    have hbe : w (aux_sym_246 c) = aux_sym_5 w c * aux_sym_4 w c ^ 8 := by
      unfold aux_sym_5
      rw [div_mul_cancel₀ _ (pow_ne_zero _ h_step_37854)]
    have e : w (aux_sym_1755 D c) =
        (w (aux_sym_68 D c 3 1) / aux_sym_4 w c ^ 2) ^ 2 * (aux_sym_5 w c / (w 2 * aux_sym w c ^ 6)) := by
      simp only [aux_sym_1755, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (aux_sym_1755 D c) ≤ aux_sym_2 D w c ^ 2 * (aux_sym_5 w c / (w 2 * aux_sym w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have aux_sym_8116 : aux_sym_7 D w c = (aux_sym_2 D w c ^ 2 * (aux_sym_5 w c / (w 2 * aux_sym w c ^ 6))) ^ 2 := by
      unfold aux_sym_7
      rw [max_eq_right hnb, h_step_18870]
      field_simp
    have hz : aux_sym_7 D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) aux_sym_5944
    rw [aux_sym_8116] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨h_step_38535, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := eq_of_derivation_lem_27 D c aux_sym_8036 hs.eq
  have e : derivationDef_66 D c = 2 * aux_sym_1755 D c + derivationDef_55 D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ h_step_38535)
  rw [map_mul]
  exact mul_le_mul' le_rfl aux_sym_5764

theorem of_derivation_lem_96 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    derivationDef_36 D c * auxDef_5767 c =
      (c 1 / c 3 * (aux_sym_68 D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold derivationDef_36 auxDef_5767 lam
  field_simp

theorem aux_lem_6859 {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    aux_sym_246 c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold aux_sym_246
  field_simp
  ring

theorem le_of_valuation_derivation_lem_35 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : aux_sym_9970 D c) (h2 : w 2 < 1) (hR : aux_sym_644 D w δ c) (hb : aux_sym_5 w c < aux_sym w c ^ 8)
    (aux_sym_5944 : aux_sym_2658 D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2) ^ 2 < aux_sym_2658 D w δ c) :
    w (derivationDef_36 D c * auxDef_5767 c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := le_of_valuation_derivation_lem_262 D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : aux_sym_5 w c = w (aux_sym_246 c) / w (c 3) ^ 8 := by unfold aux_sym_5; rw [← hc3]
  have h_step_7172 : aux_sym w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold aux_sym; rw [← hc3]
  have aux_sym_3145 : w (c 0) = w (c 1) := by
    by_contra aux_sym_8036
    refine lt_irrefl (aux_sym_5 w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', h_step_7172, div_pow]
    congr 1
    unfold aux_sym_246
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : aux_sym w c = w (c 1 / c 3) := by rw [h_step_7172, aux_sym_3145, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, h_step_38057⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : aux_sym_5 w c = w Y * w Z * aux_sym w c ^ 8 := by
    have e := congrArg w (aux_lem_6859 c h1 h3)
    rw [← hY, ← h_step_38057] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (aux_sym_68 D c 3 1 / c 3 ^ 2) ≤ aux_sym_2 D w c := by
    unfold aux_sym_2
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (derivationDef_36 D c * auxDef_5767 c) =
      (aux_sym w c * w (aux_sym_68 D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [of_derivation_lem_96 D c h1 h3 h_step_15702, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ aux_sym_5944
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (derivationDef_36 D c * auxDef_5767 c) ≤
        w 2 * (aux_sym w c * aux_sym_2 D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [h_step_38057, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) = aux_sym_5 w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have h_step_33655 : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have h_step_38445 : aux_sym_5 w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : aux_sym_7 D w c = aux_sym_2 D w c ^ 4 * (w Y * w Y * aux_sym w c ^ 4) := by
      unfold aux_sym_7
      rw [hmax, mul_div_assoc, h_step_38445, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (derivationDef_36 D c * auxDef_5767 c) ^ 2 =
        w (aux_sym_68 D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * aux_sym w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold aux_sym_2658
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem of_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    aux_sym_14 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * aux_sym_68 D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          aux_sym_68 D c 1 0 := by
  unfold aux_sym_14 symbol aux_sym_68
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem le_of_valuation_derivation_lem_200 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : aux_sym_49 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (aux_sym_14 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (aux_sym_68 D c 3 1)) (w (c 3) * w (aux_sym_68 D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [of_derivation_lem D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (aux_sym_68 D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (aux_sym_68 D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (aux_sym_68 D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (aux_sym_68 D c 1 0)
              = w 2 * (w (c 3) * w (aux_sym_68 D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem aux_eq_lem_9620 {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem alg_hom_of_derivation_lem_31 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) (h_step_47722 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.aux_sym_6643 (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) = X)
    (heq : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8) :
    derivationDef_130 S (aux_sym_78 a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨h_step_54353, aux_sym_1338, -⟩, -⟩ := ht
  set c := aux_sym_78 a (algebraMap K F z) (i, s) with hc
  have aux_sym_9897 : aux_sym_9970 D c := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) aux_sym_5848 S.aux_sym_1668 hz' hs (i, s)).1
  obtain ⟨aux_sym_514, hc3, -, -⟩ := le_of_valuation_derivation_lem_262 D S.aux_sym_6643 S.δ0 c aux_sym_9897 hR
  have hp0 : 0 < S.aux_sym_6643 (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (aux_sym_9897.ne 0)))
  have hnA : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.aux_sym_6643 (c j)) (Finset.mem_univ 0)
  have hem : aux_sym S.aux_sym_6643 c ≠ 0 := by
    unfold aux_sym
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h_step_21213 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_step_53090 : aux_sym_5 S.aux_sym_6643 c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero h_step_21213 h_step_21213) (pow_ne_zero _ hem)
  have aux_sym_3145 : S.aux_sym_6643 (c 0) = S.aux_sym_6643 (c 1) := by
    by_contra aux_sym_8036
    have aux_sym_8291 : aux_sym_5 S.aux_sym_6643 c = aux_sym S.aux_sym_6643 c ^ 8 := by
      unfold aux_sym_5 aux_sym aux_sym_246
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne aux_sym_8036 with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [aux_sym_8291]; exact lt_irrefl _)
  have hX : X = S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2 := by
    have hp := hpos
    unfold aux_sym_7 at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) h_step_53090), heq, h4,
      aux_eq_lem_9620] at hp
    have h_step_1054 : aux_sym S.aux_sym_6643 c ^ 4 * (S.aux_sym_6643 2 * S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero h_step_21213 h_step_21213) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ h_step_1054 hp)).symm
  have hN' : aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c ≤ S.aux_sym_6643 2 * X := by
    unfold auxDef_5415 at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨aux_sym_9897, h_step_54353, aux_sym_1338, hR, aux_sym_3145, aux_sym_514, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le' hB.2⟩

theorem le_of_valuation_lem_166 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem le_of_valuation_lem_428 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem le_of_valuation_lem_148 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem le_of_valuation_lem_433 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := le_of_valuation_lem_148 hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_valuation_lem_428 hap) h)

theorem le_of_valuation_lem_255 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using le_of_valuation_lem_428 hap
  | succ n ih =>
    have h := le_of_valuation_lem_148 hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem eq_of_derivation_lem_264 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem eq_of_derivation_lem_325 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_523 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem le_of_valuation_derivation_lem_146 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have h_step_10197 : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg h_step_10197
  have aux_sym_2947 := le_of_valuation_lem_433 hap hh
  have aux_sym_4735 : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (le_of_valuation_lem_148 hap hg h_step_10197) (le_of_valuation_lem_255 hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (le_of_valuation_lem_166 w 8) aux_sym_2947
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [eq_of_derivation_lem_264 D δ hg' hk, eq_of_derivation_lem_264 D δ hg hh,
      eq_of_derivation_lem_523 D hg hk, eq_of_derivation_lem_325 D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left aux_sym_4735 _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left aux_sym_2947 _) (mul_le_mul_right (le_max_right _ _) _)

theorem eq_of_derivation_lem_702 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c = -(aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (aux_sym_246 c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  have aux_sym_6595 : aux_sym_648 c 1 = c 3 := rfl
  have aux_sym_8197 : aux_sym_648 c 3 = c 1 := rfl
  have aux_sym_7858 : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : aux_sym_246 (aux_sym_648 c) / aux_sym_648 c 3 ^ 8 = aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [aux_sym_7858, aux_sym_8197]
    field_simp
  have e2 : aux_sym_648 c 1 / aux_sym_648 c 3 = (c 1 / c 3)⁻¹ := by
    rw [aux_sym_6595, aux_sym_8197, inv_div]
  have aux_sym_755 : lam D (aux_sym_648 c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold aux_sym_2142
  rw [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197]
  field_simp
  ring

theorem eq_of_derivation_lem_127 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam aux_sym_68
  field_simp

theorem of_derivation_lem_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * aux_sym_68 D c 1 0 / (c 1 * aux_sym_246 c) := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold aux_sym_246
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold aux_sym_68 aux_sym_246
  field_simp
  push_cast
  ring

theorem lt_of_valuation_derivation_lem_54 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : aux_sym_49 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (aux_sym_8036 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : aux_sym_4 w c = N)
    (hbe : w (aux_sym_246 c) = w 4 * N ^ 8) (h_step_54353 : X ≠ 0) (hX : X = w 2 * aux_sym_2 D w c ^ 2)
    (aux_sym_5764 : w (aux_sym_1755 D c) = X) (hnn : aux_sym_6 D w c * aux_sym_2 D w c ≤ w 2 * X)
    (h_step_20143 : w (aux_sym_2142 D δ c) < X) :
    w (aux_sym_2142 D δ (aux_sym_648 c)) < X := by
  have h1 := aux_sym_8036 1
  have h3 := aux_sym_8036 3
  have aux_sym_9449 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have aux_sym_6804 : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 0)
  have h_step_18870 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have h_step_31734 : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have aux_sym_6910 : w (lam D c) ^ 2 * w 2 = X := by
    have e : aux_sym_1755 D c = lam D c ^ 2 * (aux_sym_246 c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold aux_sym_1755
      ring
    rw [← aux_sym_5764, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, h_step_18870]
    congr 1
    field_simp
  have hep : w (lam D c) = aux_sym_2 D w c := by
    have e : w (lam D c) ^ 2 * w 2 = aux_sym_2 D w c ^ 2 * w 2 := by rw [aux_sym_6910, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ aux_sym_9449 e)
  have h_step_20981 : aux_sym_2 D w c ≠ 0 := by
    intro h
    apply h_step_54353
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * aux_sym_68 D c 1 0 / (c 1 * aux_sym_246 c)) = w 2 * (w (aux_sym_68 D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, h_step_31734, hc 0, hc 1, hbe, h_step_18870]
    field_simp
  have aux_sym_7039 : w (aux_sym_68 D c 1 0) ≤ max (w (aux_sym_68 D c 0 1)) (w (aux_sym_68 D c 2 3)) := by
    have e : aux_sym_68 D c 1 0 = - aux_sym_68 D c 0 1 := by
      unfold aux_sym_68
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have h_step_12194 : w (aux_sym_68 D c 1 0) / N ^ 2 ≤ aux_sym_6 D w c := by
    unfold aux_sym_6
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left aux_sym_7039 _
  have h_step_55948 : aux_sym_6 D w c ≤ w 2 * w 2 * aux_sym_2 D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr h_step_20981)
    calc aux_sym_6 D w c * aux_sym_2 D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * aux_sym_2 D w c * aux_sym_2 D w c := by rw [hX]; simp only [sq, mul_assoc]
  have aux_sym_799 : w 2 ≤ 1 := le_of_lt h2
  have h_step_12739 : w (8 * c 0 ^ 7 * aux_sym_68 D c 1 0 / (c 1 * aux_sym_246 c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (aux_sym_68 D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * aux_sym_2 D w c) :=
          mul_le_mul_right (le_trans h_step_12194 h_step_55948) _
      _ ≤ 1 * (1 * 1 * aux_sym_2 D w c) :=
          mul_le_mul' aux_sym_799 (mul_le_mul_left (mul_le_mul' aux_sym_799 aux_sym_799) _)
      _ = aux_sym_2 D w c := by simp
  have hg : aux_sym_246 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have h_step_12413 := le_of_valuation_derivation_lem_146 D hap hg hh
  rw [eq_of_derivation_lem_127 D c aux_sym_8036, of_derivation_lem_110 D c aux_sym_8036 hb, max_eq_left h_step_12739] at h_step_12413
  have h_step_12083 : aux_sym_1755 D c = aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold aux_sym_1755
    ring
  have hdiff : w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) ≤ w 2 * X := by
    rw [eq_of_derivation_lem_702 D δ c aux_sym_8036 heq, map_mul, Valuation.map_neg]
    calc w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (aux_sym_246 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (aux_sym_246 c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right h_step_12413 _
      _ = w 2 * w (aux_sym_1755 D c) := by rw [h_step_12083, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [aux_sym_5764]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr h_step_54353)
      _ = X := one_mul X
  have e : aux_sym_2142 D δ (aux_sym_648 c) = (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) + aux_sym_2142 D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) h_step_20143)

theorem of_derivation_lem_183 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : derivationDef_130 S c X) (h1 : aux_sym S.aux_sym_6643 c = 1)
    (hs' : aux_sym_9970 D (aux_sym_648 c)) :
    derivationDef_130 S (aux_sym_648 c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, aux_sym_1338, hR, aux_sym_3145, h2n, h_step_27707, hnb, hXe, aux_sym_5764, hnn, h_step_20143⟩ := hC
  obtain ⟨-, -, h_step_15935, -⟩ := le_of_valuation_derivation_lem_262 D S.aux_sym_6643 S.δ0 c hs hR
  obtain ⟨h_step_30107, hep⟩ := eq_of_valuation_derivation_lem_129 D S.aux_sym_6643 S.δ0 c hs hR h1
  have aux_sym_8036 := hs.ne
  have h_step_35558 := eq_of_valuation_lem_325 S.aux_sym_6643 c
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 2)
  have hmax : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = aux_sym_4 S.aux_sym_6643 c := by
    have e := h1
    unfold aux_sym at e
    exact (div_eq_one_iff_eq aux_sym_6804).mp e
  have hc0 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c := by rw [← hmax, ← aux_sym_3145, max_self]
  have hc1 : S.aux_sym_6643 (c 1) = aux_sym_4 S.aux_sym_6643 c := by rw [← aux_sym_3145, hc0]
  have aux_sym_7858 : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have h_step_13607 : aux_sym_5 S.aux_sym_6643 (aux_sym_648 c) = aux_sym_5 S.aux_sym_6643 c := by unfold aux_sym_5; rw [aux_sym_7858, h_step_35558]
  have h_step_7951 : aux_sym_6 D S.aux_sym_6643 (aux_sym_648 c) = aux_sym_6 D S.aux_sym_6643 c := by
    show max (S.aux_sym_6643 (aux_sym_68 D c 2 3)) (S.aux_sym_6643 (aux_sym_68 D c 0 1)) / aux_sym_4 S.aux_sym_6643 (aux_sym_648 c) ^ 2 = _
    rw [max_comm, h_step_35558]
    rfl
  have hbe : S.aux_sym_6643 (aux_sym_246 c) = S.aux_sym_6643 4 * aux_sym_4 S.aux_sym_6643 c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold aux_sym_5 at e
    exact (div_eq_iff (pow_ne_zero 8 aux_sym_6804)).mp e
  have hci : ∀ i, S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact h_step_27707
  refine ⟨hs', hX, aux_sym_1338, h_step_30107, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.aux_sym_6643 (c 2) = S.aux_sym_6643 (c 3)
    rw [h2n, h_step_27707]
  · show S.aux_sym_6643 (c 0) = _
    rw [h_step_35558, hc0]
  · show S.aux_sym_6643 (c 1) = _
    rw [h_step_35558, hc1]
  · rw [h_step_13607, hnb, h_step_15935, h1]
  · rw [hXe, h_step_15935, h1, hep]
  · rw [eq_of_derivation_lem_237 D c aux_sym_8036 hs.eq, aux_sym_5764]
  · rw [h_step_7951, hep]
    exact hnn
  · refine lt_of_valuation_derivation_lem_54 D S.aux_sym_6643 S.δ0 S.aux_sym_1668 S.small c X (aux_sym_4 S.aux_sym_6643 c) aux_sym_8036 hs.eq hs.off.1
      hci rfl hbe hX ?_ aux_sym_5764 hnn h_step_20143
    rw [hXe, h1, one_mul]

theorem le_of_valuation_lem_323 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : aux_sym_49 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem lt_of_valuation_lem_72 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem lt_of_valuation_derivation_lem_58 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : aux_sym_49 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (h_step_46571 : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_41701 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_31637 : (4 : F) ≠ 0 := by norm_num
  have h_step_12910 : 0 < w 2 := (Valuation.pos_iff w).mpr h_step_41701
  have h_step_18870 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have h_step_28960 : 0 < w 4 := (Valuation.pos_iff w).mpr h_step_31637
  have h_step_4308 : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt h_step_28960)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with h_step_41183
  set P := b ^ 8 with h_step_45036
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [h_step_41183, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_step_42762 : D P = 8 * b ^ 7 * D b := by
    rw [h_step_45036, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have h_step_28256 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, h_step_42762, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [h_step_28256]
    rw [h_step_45036]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (aux_sym_9300 K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply lt_of_valuation_lem_72 w h_step_41701
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right h_step_12910 hA2
    · rw [h_step_18870]; exact mul_lt_of_lt_one_right h_step_12910 h2
    · rw [hE, h_step_18870]; exact mul_lt_of_lt_one_right h_step_12910 h2
  · apply lt_of_valuation_lem_72 w (mul_ne_zero h_step_31637 hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) h_step_28960
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply lt_of_valuation_lem_72 w (mul_ne_zero h_step_31637 hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      le_of_valuation_lem_323 hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) h_step_28960
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [h_step_45036, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem lt_of_valuation_derivation_lem_63 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (h_step_46571 : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have h_step_17229 : D b / b ≠ 0 := div_ne_zero h_step_46571 hb
  have aux_sym_2101 : 0 < w (D b / b) := (Valuation.pos_iff w).mpr h_step_17229
  have h_step_18870 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ aux_sym_2101).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') h_step_18870))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem lt_of_derivation_lem_146 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : derivationDef_130 S c X) (d : S.Dir) :
    S.aux_sym_6643 (derivationDef_36 D c * (derivationDef_16 D (S.δ d) c + auxDef_5767 c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, aux_sym_3145, -, h_step_30268, hnb, -, aux_sym_5764, hnn, h_step_20143⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have h_step_41701 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_31637 : (4 : F) ≠ 0 := by norm_num
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have h_step_12910 : 0 < S.aux_sym_6643 2 := (Valuation.pos_iff _).mpr h_step_41701
  have h_step_18870 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
  have h_step_28960 : 0 < S.aux_sym_6643 4 := (Valuation.pos_iff _).mpr h_step_31637
  have h_step_5956 : S.aux_sym_6643 4 < 1 := by rw [h_step_18870]; exact mul_lt_one' aux_sym_5848 aux_sym_5848
  have h_step_55233 : 0 < X := zero_lt_iff.mpr hX
  have h_step_10395 : aux_sym_49 2 S.aux_sym_6643 S.δ0 := S.aux_sym_1668
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.aux_sym_6643 (S.δ d g - S.δ0 g - φ * D g) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : aux_sym_4 S.aux_sym_6643 c = S.aux_sym_6643 (c 3) := h_step_30268.symm
  have h_step_13174 : 0 < S.aux_sym_6643 (c 1) := (Valuation.pos_iff _).mpr h1
  have h_step_5772 : 0 < S.aux_sym_6643 (c 3) := (Valuation.pos_iff _).mpr h3
  have h_step_4000 : S.aux_sym_6643 (c 1) ≤ S.aux_sym_6643 (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with h_step_53407
  set b := c 1 / c 3 with h_step_48490
  have h_step_37854 : A ≠ 0 := div_ne_zero h0 h1
  have aux_sym_989 : b ≠ 0 := div_ne_zero h1 h3
  have h_step_3140 : S.aux_sym_6643 A = 1 := by rw [h_step_53407, map_div₀, aux_sym_3145, div_self (ne_of_gt h_step_13174)]
  have hwb : S.aux_sym_6643 b ≤ 1 := by
    rw [h_step_48490, map_div₀]
    exact (div_le_one₀ h_step_5772).mpr h_step_4000
  have h_step_39290 : c 0 = A * c 1 := by rw [h_step_53407]; field_simp
  have h_step_43986 : c 1 = b * c 3 := by rw [h_step_48490]; field_simp
  have h_step_20551 : derivationDef_36 D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, derivationDef_16 D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have aux_sym_4153 : auxDef_5767 c = (A ^ 4 - 1) / 2 := rfl
  have hbe : aux_sym_246 c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold aux_sym_246
    rw [h_step_53407, h_step_48490]
    field_simp
  have h_step_11819 : aux_sym_2142 D S.δ0 c =
      aux_sym_246 c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold aux_sym_2142
    rw [hbe]
  clear_value A b
  have h_step_22628 : aux_sym_68 D c 3 1 = c 3 ^ 2 * D b := by
    unfold aux_sym_68
    rw [h_step_43986, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_step_25951 : aux_sym_68 D c 1 0 = c 1 ^ 2 * D A := by
    unfold aux_sym_68
    rw [h_step_39290, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h_step_24062 : D b ≠ 0 := by
    intro h
    apply hs.aux_sym_8187 3 1 (by decide)
    rw [h_step_22628, h, mul_zero]
  have h_step_22812 : D A ≠ 0 := by
    intro h
    apply hs.aux_sym_8187 1 0 (by decide)
    rw [h_step_25951, h, mul_zero]
  have aux_sym_6910 : lam D c = D b / b := by
    unfold lam
    rw [h_step_22628, h_step_43986]
    field_simp
  rw [aux_sym_6910] at h_step_20551 hat h_step_11819
  have hE : S.aux_sym_6643 (A ^ 8 - 1) = S.aux_sym_6643 4 := by
    have h := hnb
    unfold aux_sym_5 aux_sym at h
    rw [aux_sym_3145, max_self, hnA] at h
    have h' : S.aux_sym_6643 (b ^ 8 * (A ^ 8 - 1)) = S.aux_sym_6643 4 * S.aux_sym_6643 (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, h_step_48490, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.aux_sym_6643 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 aux_sym_989)) h'
  have h_step_28213 : ∀ x : F, S.aux_sym_6643 x ≤ 1 → S.aux_sym_6643 (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have h_step_13645 : ∀ x : F, S.aux_sym_6643 2 < S.aux_sym_6643 x → S.aux_sym_6643 (x + 2) = S.aux_sym_6643 x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.aux_sym_6643 (A - 1) < 1 := by
    by_contra aux_sym_8036
    have e1 : S.aux_sym_6643 (A - 1) = 1 := le_antisymm (h_step_28213 A (le_of_eq h_step_3140)) (not_lt.mp aux_sym_8036)
    have g : ∀ y : F, S.aux_sym_6643 y = 1 → S.aux_sym_6643 (y + 2) = 1 := fun y hy => by
      rw [h_step_13645 y (by rw [hy]; exact aux_sym_5848), hy]
    have e2 : S.aux_sym_6643 (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have aux_sym_755 : S.aux_sym_6643 (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have aux_sym_8291 : S.aux_sym_6643 (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, aux_sym_755, g _ aux_sym_755, one_mul]
    rw [hE] at aux_sym_8291
    exact absurd aux_sym_8291 (ne_of_lt h_step_5956)
  have hA2 : S.aux_sym_6643 (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 aux_sym_5848)
  have aux_sym_9466 : S.aux_sym_6643 (A ^ 4 - 1) ≤ S.aux_sym_6643 2 := by
    by_contra aux_sym_8036
    have hgt := not_le.mp aux_sym_8036
    have e : S.aux_sym_6643 (A ^ 8 - 1) = S.aux_sym_6643 (A ^ 4 - 1) * S.aux_sym_6643 (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, h_step_13645 _ hgt]
    rw [hE, h_step_18870] at e
    have hlt : S.aux_sym_6643 2 * S.aux_sym_6643 2 < S.aux_sym_6643 (A ^ 4 - 1) * S.aux_sym_6643 (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have h_step_15601 : S.aux_sym_6643 (auxDef_5767 c) ≤ 1 := by
    rw [aux_sym_4153, map_div₀]
    exact (div_le_one₀ h_step_12910).mpr aux_sym_9466
  have hμ : S.aux_sym_6643 (D A / A) ≤ S.aux_sym_6643 4 * S.aux_sym_6643 (D b / b) := by
    have hn1 : S.aux_sym_6643 (aux_sym_68 D c 0 1) / aux_sym_4 S.aux_sym_6643 c ^ 2 ≤ aux_sym_6 D S.aux_sym_6643 c := by
      unfold aux_sym_6
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.aux_sym_6643 (aux_sym_68 D c 3 1) / aux_sym_4 S.aux_sym_6643 c ^ 2 ≤ aux_sym_2 D S.aux_sym_6643 c := by
      unfold aux_sym_2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have aux_sym_8200 := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← aux_sym_5764] at aux_sym_8200
    have hP : S.aux_sym_6643 (aux_sym_68 D c 0 1 / c 3 ^ 2 * (aux_sym_68 D c 3 1 / c 3 ^ 2)) ≤ S.aux_sym_6643 (2 * aux_sym_1755 D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact aux_sym_8200
    have h_step_16741 : aux_sym_68 D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← h_step_25951]
      unfold aux_sym_68
      ring
    have aux_sym_8526 : 2 * aux_sym_1755 D c = -(aux_sym_68 D c 0 1 / c 3 ^ 2 * (aux_sym_68 D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [h_step_16741, h_step_22628]
      unfold aux_sym_1755 aux_sym_246
      rw [aux_sym_6910, h_step_39290, h_step_43986]
      field_simp
    have hP0 : 0 < S.aux_sym_6643 (aux_sym_68 D c 0 1 / c 3 ^ 2 * (aux_sym_68 D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, h_step_16741, h_step_22628]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) h_step_22812
      have aux_sym_6544 : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) h_step_24062
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero aux_sym_6544 (pow_ne_zero _ h3))
    generalize hQ : aux_sym_68 D c 0 1 / c 3 ^ 2 * (aux_sym_68 D c 3 1 / c 3 ^ 2) = Q at hP aux_sym_8526 hP0
    generalize aux_sym_5944 : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at aux_sym_8526
    rw [aux_sym_8526, map_mul, Valuation.map_neg] at hP
    have h_step_299 : 1 ≤ S.aux_sym_6643 Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← aux_sym_5944, map_div₀, map_mul, map_mul, map_mul, h_step_3140, one_mul, hE] at h_step_299
    have hμp : 0 < S.aux_sym_6643 (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero h_step_22812 h_step_37854)
    rw [le_div_iff₀ hμp, one_mul] at h_step_299
    calc S.aux_sym_6643 (D A / A) ≤ S.aux_sym_6643 (D b / b) * S.aux_sym_6643 4 * S.aux_sym_6643 b := h_step_299
      _ ≤ S.aux_sym_6643 (D b / b) * S.aux_sym_6643 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.aux_sym_6643 4 * S.aux_sym_6643 (D b / b) := mul_comm _ _
  have h_step_30188 : S.aux_sym_6643 (derivationDef_36 D c) = X := by
    have e : derivationDef_36 D c * (A ^ 8 - 1) = 4 * aux_sym_1755 D c := by
      rw [h_step_20551]
      unfold aux_sym_1755 aux_sym_246
      rw [aux_sym_6910, h_step_39290, h_step_43986]
      field_simp
      ring
    have e' := congrArg S.aux_sym_6643 e
    rw [map_mul, map_mul, hE, aux_sym_5764, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt h_step_28960) e'
  have hm := lt_of_valuation_derivation_lem_58 aux_sym_9300 D S.aux_sym_6643 S.δ0 aux_sym_5848 h_step_10395 A b h_step_37854 aux_sym_989 h_step_24062 hA1 hA2 hE
  have hY : S.aux_sym_6643 ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : aux_sym_2142 D S.δ0 c = derivationDef_36 D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [h_step_11819, h_step_20551]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold aux_sym_246
      rw [h_step_39290, h_step_43986]
      field_simp
      ring
    have h := h_step_20143
    rw [e, map_mul, h_step_30188] at h
    exact (mul_lt_mul_iff_right₀ h_step_55233).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← aux_sym_4153] at hm
  have h_step_1054 : S.aux_sym_6643 (A ^ 8 * derivationDef_16 D S.δ0 c + auxDef_5767 c) < 1 := by
    have e : A ^ 8 * derivationDef_16 D S.δ0 c + auxDef_5767 c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * derivationDef_16 D S.δ0 c + auxDef_5767 c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have h_step_34558 : S.aux_sym_6643 (derivationDef_16 D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * derivationDef_16 D S.δ0 c =
        (A ^ 8 * derivationDef_16 D S.δ0 c + auxDef_5767 c) - auxDef_5767 c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_step_1054) h_step_15601)
    rw [← e, map_mul, map_pow, h_step_3140, one_pow, one_mul] at h
    exact h
  have hs0 : S.aux_sym_6643 (derivationDef_16 D S.δ0 c + auxDef_5767 c) < 1 := by
    have e : derivationDef_16 D S.δ0 c + auxDef_5767 c =
        (A ^ 8 * derivationDef_16 D S.δ0 c + auxDef_5767 c) -
          (A ^ 8 - 1) * derivationDef_16 D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ h_step_1054 ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' h_step_34558) h_step_5956
  have hdir := lt_of_valuation_derivation_lem_63 D S.aux_sym_6643 S.δ0 (S.δ d) φ aux_sym_5848 hc A b h_step_37854 aux_sym_989 h_step_24062 hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have aux_sym_4289 : S.aux_sym_6643 (derivationDef_16 D (S.δ d) c + auxDef_5767 c) < 1 := by
    have e : derivationDef_16 D (S.δ d) c + auxDef_5767 c =
        (derivationDef_16 D S.δ0 c + auxDef_5767 c) +
          (derivationDef_16 D (S.δ d) c - derivationDef_16 D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, h_step_30188]
  exact mul_lt_of_lt_one_right h_step_55233 aux_sym_4289

theorem lt_of_valuation_lem_83 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push_neg at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem lt_of_valuation_lem_42 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    lt_of_valuation_lem_83 w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    lt_of_valuation_lem_83 w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact lt_of_valuation_lem_83 w h2 hx h2'

theorem eq_of_valuation_lem_364 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem lt_of_valuation_lem_200 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, eq_of_valuation_lem_364 w hx, one_mul]
  exact hy

theorem lt_of_valuation_lem_16 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := eq_of_valuation_lem_364 w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem lt_of_valuation_lem_164 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact lt_of_valuation_lem_200 w ih hx

theorem aux_lt_lem_364 {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem lt_of_derivation_lem_16 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : derivationDef_130 S c X) (d : S.Dir) :
    S.aux_sym_6643 (derivationDef_121 D (S.δ d) c) < X := by
  have hH := lt_of_derivation_lem_146 aux_sym_9300 D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, aux_sym_3145, h_step_22664, h_step_30268, hnb, hXe, aux_sym_5764, hnn, -⟩ := hC
  have hap : aux_sym_49 2 S.aux_sym_6643 (S.δ d) := of_derivation_lem_209 S d
  have hE := le_of_valuation_derivation_lem_200 D S.aux_sym_6643 (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have h_step_22628 : aux_sym_68 D c 3 1 ≠ 0 := hs.aux_sym_8187 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero h_step_22628 (mul_ne_zero h1 h3)
  have key : derivationDef_121 D (S.δ d) c =
      derivationDef_36 D c * derivationDef_16 D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (aux_sym_14 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (aux_sym_14 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * aux_sym_68 D c 3 1 * derivationDef_16 D (S.δ d) c) / c 2 ^ 6 -
        derivationDef_55 D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : aux_sym_3 D (S.δ d) (aux_sym_648 c) 0 = 4 * aux_sym_14 D c (S.δ d ∘ c) 2 := by
      unfold aux_sym_3
      rw [eq_of_derivation_lem_312]
    have h_step_44721 : aux_sym_68 D (aux_sym_648 c) 1 3 = aux_sym_68 D c 3 1 := rfl
    have h_step_7347 : aux_sym_68 D (aux_sym_648 c) 2 3 = aux_sym_68 D c 0 1 := rfl
    have h_step_43820 : aux_sym_68 D c 1 0 = - aux_sym_68 D c 0 1 := by unfold aux_sym_68; ring
    have a0 : aux_sym_648 c 0 = c 2 := rfl
    have a1 : aux_sym_648 c 1 = c 3 := rfl
    have a2 : aux_sym_648 c 2 = c 0 := rfl
    unfold derivationDef_121 aux_decl_519
    rw [hm, h_step_44721, h_step_7347, a0, a1, a2]
    simp only [derivationDef_36, derivationDef_16, derivationDef_55, lam, h_step_43820]
    generalize aux_sym_14 D c (S.δ d ∘ c) 2 = aux_sym_6281
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = aux_sym_4960
    generalize aux_sym_68 D c 0 1 = Q
    generalize aux_sym_68 D c 3 1 = P at h_step_22628 ⊢
    field_simp
    ring
  have aux_sym_6804 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by rw [← h_step_30268]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < aux_sym_4 S.aux_sym_6643 c := zero_lt_iff.mpr aux_sym_6804
  have ha0 : S.aux_sym_6643 (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c = S.aux_sym_6643 (c 1) := by
    unfold aux_sym
    rw [aux_sym_3145, max_self, div_mul_cancel₀ _ aux_sym_6804]
  have hep : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    intro i j
    unfold aux_sym_2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.aux_sym_6643 (aux_sym_68 D c 1 0) ≤ aux_sym_6 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    have h_step_43820 : aux_sym_68 D c 1 0 = - aux_sym_68 D c 0 1 := by unfold aux_sym_68; ring
    rw [h_step_43820, Valuation.map_neg]
    unfold aux_sym_6
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 aux_sym_6804)]
    exact le_max_left _ _
  have h4 : S.aux_sym_6643 4 = S.aux_sym_6643 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have h_step_21241 : S.aux_sym_6643 8 = S.aux_sym_6643 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have h_step_25670 : S.aux_sym_6643 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have h_step_43580 : S.aux_sym_6643 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.aux_sym_6643 (aux_sym_246 c) = S.aux_sym_6643 4 * S.aux_sym_6643 (c 1) ^ 8 := by
    have h := hnb
    unfold aux_sym_5 at h
    rw [div_eq_iff (pow_ne_zero 8 aux_sym_6804)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have h_step_23923 : S.aux_sym_6643 (c 1) ≤ aux_sym_4 S.aux_sym_6643 c :=
    Finset.le_sup (f := fun i => S.aux_sym_6643 (c i)) (Finset.mem_univ 1)
  have he1 : aux_sym S.aux_sym_6643 c ≤ 1 := by
    unfold aux_sym
    rw [aux_sym_3145, max_self, div_le_one₀ hN]
    exact h_step_23923
  have hp0 : aux_sym_2 D S.aux_sym_6643 c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have h_step_18186 : aux_sym_6 D S.aux_sym_6643 c ≤ aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
    have h := mul_le_mul' hnn (le_refl (aux_sym_2 D S.aux_sym_6643 c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.aux_sym_6643 2 * (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) ^ 2) * (aux_sym_2 D S.aux_sym_6643 c)⁻¹ =
        (S.aux_sym_6643 2 * S.aux_sym_6643 2 * aux_sym S.aux_sym_6643 c) * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) *
          (aux_sym_2 D S.aux_sym_6643 c * (aux_sym_2 D S.aux_sym_6643 c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have h_step_38364 : aux_sym_1755 D c = derivationDef_36 D c *
      (auxDef_5767 c ^ 2 + auxDef_5767 c) := by
    unfold aux_sym_1755 derivationDef_36 auxDef_5767 aux_sym_246
    field_simp
    ring
  have haI : auxDef_5767 c ^ 2 + auxDef_5767 c = aux_sym_246 c / (4 * c 1 ^ 8) := by
    unfold auxDef_5767 aux_sym_246
    field_simp
    ring
  have aux_sym_4153 : S.aux_sym_6643 (auxDef_5767 c ^ 2 + auxDef_5767 c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero h_step_43580 (pow_ne_zero 8 ha0))
  have h_step_20551 : S.aux_sym_6643 (derivationDef_36 D c) = X := by
    rw [← aux_sym_5764, h_step_38364, Valuation.map_mul, aux_sym_4153, mul_one]
  have h_step_37767 : S.aux_sym_6643 (auxDef_5767 c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : auxDef_5767 c ^ 2 + auxDef_5767 c =
        auxDef_5767 c * (auxDef_5767 c + 1) := by ring
    have aux_sym_1264 : S.aux_sym_6643 (auxDef_5767 c + 1) = S.aux_sym_6643 (auxDef_5767 c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, aux_sym_1264] at aux_sym_4153
    exact absurd aux_sym_4153 (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have aux_sym_3487 : S.aux_sym_6643 (derivationDef_16 D (S.δ d) c + auxDef_5767 c) < 1 := by
    rw [Valuation.map_mul, h_step_20551] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.aux_sym_6643 (derivationDef_16 D (S.δ d) c) ≤ 1 := by
    have e : derivationDef_16 D (S.δ d) c =
        (derivationDef_16 D (S.δ d) c + auxDef_5767 c) - auxDef_5767 c := by ring
    rw [e]
    exact Valuation.map_sub_le _ aux_sym_3487.le h_step_37767
  have hAv : S.aux_sym_6643 (c 0 / c 1) = 1 := by rw [Valuation.map_div, aux_sym_3145, div_self ha0]
  have h_step_45589 : S.aux_sym_6643 ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = aux_sym_246 c / c 1 ^ 8 := by unfold aux_sym_246; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact h_step_25670
  have hA : S.aux_sym_6643 (c 0 / c 1 - 1) < 1 := lt_of_valuation_lem_42 S.aux_sym_6643 ht hAv.le h_step_45589
  have h_step_28211 : S.aux_sym_6643 (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, h_step_22664, h_step_30268, div_self aux_sym_6804]
  have h_step_48128 : S.aux_sym_6643 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = aux_sym_246 c / c 3 ^ 8 := by
      unfold aux_sym_246
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, h_step_30268, div_lt_one₀ (pow_pos hN 8)]
    calc S.aux_sym_6643 4 * S.aux_sym_6643 (c 1) ^ 8 ≤ S.aux_sym_6643 4 * aux_sym_4 S.aux_sym_6643 c ^ 8 := by gcongr
      _ < aux_sym_4 S.aux_sym_6643 c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h_step_25670
  have hB : S.aux_sym_6643 (c 2 / c 3 - 1) < 1 := lt_of_valuation_lem_42 S.aux_sym_6643 ht h_step_28211.le h_step_48128
  have hR : S.aux_sym_6643 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    lt_of_valuation_lem_200 S.aux_sym_6643 (lt_of_valuation_lem_164 S.aux_sym_6643 hA 2)
      (lt_of_valuation_lem_164 S.aux_sym_6643 (lt_of_valuation_lem_16 S.aux_sym_6643 hB) 6)
  have hQ : S.aux_sym_6643 (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (lt_of_valuation_lem_200 S.aux_sym_6643
      (lt_of_valuation_lem_164 S.aux_sym_6643 (lt_of_valuation_lem_16 S.aux_sym_6643 hA) 6)
      (lt_of_valuation_lem_164 S.aux_sym_6643 (lt_of_valuation_lem_16 S.aux_sym_6643 hB) 6))
  have htp : ∀ n : ℕ, S.aux_sym_6643 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have h_step_12154 : 0 < S.aux_sym_6643 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) ^ 2 = X * aux_sym_4 S.aux_sym_6643 c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_step_8288 : S.aux_sym_6643 (aux_sym_14 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [aux_sym_3145]
      calc S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 3 1) ≤ S.aux_sym_6643 (c 1) * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [h_step_30268]
      calc aux_sym_4 S.aux_sym_6643 c * S.aux_sym_6643 (aux_sym_68 D c 1 0) ≤ aux_sym_4 S.aux_sym_6643 c * (aux_sym_6 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by
            gcongr
        _ ≤ aux_sym_4 S.aux_sym_6643 c * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) := by gcongr
        _ = aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have aux_sym_1520 : S.aux_sym_6643 (2 * c 0 * aux_sym_68 D c 3 1 * derivationDef_16 D (S.δ d) c) ≤
      S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, aux_sym_3145]
    calc S.aux_sym_6643 2 * S.aux_sym_6643 (c 1) * S.aux_sym_6643 (aux_sym_68 D c 3 1) * S.aux_sym_6643 (derivationDef_16 D (S.δ d) c) ≤
          S.aux_sym_6643 2 * S.aux_sym_6643 (c 1) * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have aux_sym_9572 : S.aux_sym_6643 (derivationDef_36 D c * derivationDef_16 D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine aux_lt_lem_364 hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h_step_20551]
    calc X * S.aux_sym_6643 (derivationDef_16 D (S.δ d) c) ^ 2 *
          S.aux_sym_6643 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.aux_sym_6643 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.aux_sym_6643 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have aux_sym_10464 : S.aux_sym_6643 (8 * (aux_sym_14 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h_step_21241, h_step_22664,
      div_lt_iff₀ (pow_pos hN 6)]
    refine aux_lt_lem_364 (mul_ne_zero hX (pow_ne_zero 6 aux_sym_6804)) ?_ (htp 3)
    calc S.aux_sym_6643 2 ^ 3 * S.aux_sym_6643 (aux_sym_14 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.aux_sym_6643 2 ^ 3 * (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3)) ^ 2 := by
          gcongr
      _ = S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) ^ 2 * S.aux_sym_6643 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * aux_sym_4 S.aux_sym_6643 c ^ 6 * S.aux_sym_6643 2 ^ (3 + 1) := by rw [hK]
  have aux_sym_9278 : S.aux_sym_6643 (4 * (aux_sym_14 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * aux_sym_68 D c 3 1 * derivationDef_16 D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, h_step_22664,
      div_lt_iff₀ (pow_pos hN 6)]
    refine aux_lt_lem_364 (mul_ne_zero hX (pow_ne_zero 6 aux_sym_6804)) ?_ (htp 2)
    calc S.aux_sym_6643 2 ^ 2 * S.aux_sym_6643 (aux_sym_14 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.aux_sym_6643 (2 * c 0 * aux_sym_68 D c 3 1 * derivationDef_16 D (S.δ d) c) ≤
          S.aux_sym_6643 2 ^ 2 * (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3)) *
          (S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3)) := by
          gcongr
      _ = S.aux_sym_6643 2 * (aux_sym S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 3) ^ 2 * S.aux_sym_6643 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * aux_sym_4 S.aux_sym_6643 c ^ 6 * S.aux_sym_6643 2 ^ (2 + 1) := by rw [hK]
  have aux_sym_2708 : S.aux_sym_6643 (derivationDef_55 D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine aux_lt_lem_364 hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : derivationDef_55 D c = aux_sym_68 D c 3 1 * aux_sym_68 D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold derivationDef_55 lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ h_step_12154, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, aux_sym_3145, h_step_30268, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.aux_sym_6643 (aux_sym_68 D c 3 1) * S.aux_sym_6643 (aux_sym_68 D c 1 0) * S.aux_sym_6643 (c 1) ^ 7 ≤
          (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) * (aux_sym_6 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) * S.aux_sym_6643 (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c * S.aux_sym_6643 (c 1) * (S.aux_sym_6643 (c 1) ^ 6 * aux_sym_4 S.aux_sym_6643 c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.aux_sym_6643 2 * X * aux_sym_4 S.aux_sym_6643 c * (S.aux_sym_6643 (c 1) ^ 6 * aux_sym_4 S.aux_sym_6643 c ^ 4) := by gcongr
      _ = X * S.aux_sym_6643 2 * (S.aux_sym_6643 (c 1) ^ 6 * aux_sym_4 S.aux_sym_6643 c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ aux_sym_9572 aux_sym_10464) aux_sym_9278) aux_sym_2708

theorem aux_eq_lem_8221 {F : Type} [Field F] [CharZero F] (h_step_10710 h_step_4600 s AuxStruct291 a1 tt e1 aux_sym_5246 : F)
    (h_step_20551 : AuxStruct291 ≠ 0) (hsub : h_step_10710 - h_step_4600 = 2 * s) (hs : s = AuxStruct291 * (a1 ^ 2 + a1))
    (he : e1 = aux_sym_5246 / 2 - AuxStruct291 * tt ^ 2 - h_step_4600 / 2) :
    h_step_10710 = 2 * (aux_sym_5246 / 2 + AuxStruct291 * a1 + 2 * a1 * (AuxStruct291 * (tt + a1)) - (AuxStruct291 * (tt + a1)) ^ 2 / AuxStruct291 - e1) := by
  have h : (AuxStruct291 * (tt + a1)) ^ 2 / AuxStruct291 = AuxStruct291 * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem eq_of_derivation_lem_675 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    aux_sym_1755 D c = derivationDef_36 D c * (auxDef_5767 c ^ 2 + auxDef_5767 c) := by
  unfold aux_sym_1755 aux_sym_246 derivationDef_36 auxDef_5767
  field_simp
  ring

theorem aux_eq_lem_11147 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    auxDef_5767 c ^ 2 + auxDef_5767 c = aux_sym_246 c / (4 * c 1 ^ 8) := by
  unfold auxDef_5767 aux_sym_246
  field_simp
  ring

theorem aux_eq_lem_11316 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * auxDef_5767 c = (c 0 / c 1) ^ 4 - 1 := by
  unfold auxDef_5767
  field_simp


theorem le_of_derivation_lem_34 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : derivationDef_130 S c X)
    (d : S.Dir) (hR : aux_sym_644 D (S.w d) (S.δ d) c)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : auxDef_5415 D (S.w d) (S.δ d) c ≤ S.aux_sym_6643 2 * X)
    (hnd : (S.w d 2 * (aux_sym (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) ^ 2 < aux_sym_2658 D (S.w d) (S.δ d) c) :
    S.w d (derivationDef_66 D c) ≤ S.aux_sym_6643 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := lt_of_derivation_lem_146 aux_sym_9300 D S c X hC d
  have hI := lt_of_derivation_lem_16 aux_sym_9300 D S c X hC d
  obtain ⟨hs, hX, aux_sym_1338, -, aux_sym_3145, h2n, -, hnb, -, aux_sym_5764, -, -⟩ := hC
  have aux_sym_5848 : S.w d 2 = S.aux_sym_6643 2 := eq_of_derivation_lem_720 S d
  have h_step_39173 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have h_step_21213 : S.aux_sym_6643 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_step_22430 : 0 < S.aux_sym_6643 (2 : F) := lt_of_le_of_ne zero_le (Ne.symm h_step_21213)
  have h_step_24650 : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.aux_sym_6643 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = S.aux_sym_6643 (c 1) := by rw [aux_sym_3145, max_self]
  have hbe : S.aux_sym_6643 (aux_sym_246 c) = S.aux_sym_6643 4 * S.aux_sym_6643 (c 1) ^ 8 := by
    have h := hnb
    unfold aux_sym_5 aux_sym at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have h_step_43580 : S.aux_sym_6643 (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have h_step_20551 : derivationDef_36 D c ≠ 0 := by
    simp [derivationDef_36, lam, hs.ne, hs.aux_sym_8187 3 1 (by decide)]
  have h_step_32158 : S.aux_sym_6643 (derivationDef_36 D c) = X := by
    have h := aux_sym_5764
    rw [eq_of_derivation_lem_675 D c (hs.ne 1) (hs.ne 3), map_mul,
      aux_eq_lem_11147 c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero h_step_43580 (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have aux_sym_8526 := aux_eq_lem_8221 (derivationDef_66 D c) (derivationDef_55 D c) (aux_sym_1755 D c) (derivationDef_36 D c)
    (auxDef_5767 c) (derivationDef_16 D (S.δ d) c) (derivationDef_121 D (S.δ d) c)
    (c 2 * aux_decl_519 D (S.δ d) (aux_sym_648 c)) h_step_20551 (eq_of_derivation_lem_27 D c hs.ne hs.eq)
    (eq_of_derivation_lem_675 D c (hs.ne 1) (hs.ne 3)) rfl
  have aux_sym_4271 : S.w d (c 2 * aux_decl_519 D (S.δ d) (aux_sym_648 c)) ≤ S.aux_sym_6643 2 * X := by
    have hA := (le_of_valuation_derivation_lem_262 D (S.w d) (S.δ d) c hs hR).1
    have hz : auxDef_5415 D (S.w d) (S.δ d) c = finsetDef_69 D (S.w d) (S.δ d) c := by
      unfold auxDef_5415
      rw [if_neg (not_le.mpr hnd)]
    have hle : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 2 c) ≤ finsetDef_69 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (Finset.mem_univ 2)
    have hk : aux_sym_634 2 c = aux_sym_648 c := rfl
    have e0 : aux_sym_648 c 0 = c 2 := rfl
    have h_step_13830 : aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_648 c) = S.w d (c 2 * aux_decl_519 D (S.δ d) (aux_sym_648 c)) := by
      unfold aux_sym_8363
      rw [eq_of_valuation_lem_325, e0, if_pos hA, map_mul, hA]
    rw [← h_step_13830, ← hk]
    exact le_trans hle (hz ▸ hN)
  have h_step_9380 : aux_sym_5 (S.w d) c < aux_sym (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := aux_mono_lem_132 (not_lt.mp hcon)
    have hpr : auxDef_13156 (aux_sym_5 (S.w d) c) = aux_sym_5 S.aux_sym_6643 c := by
      unfold aux_sym_5
      rw [map_div₀, map_pow, eq_of_derivation_lem_262, eq_of_derivation_lem_417]
    rw [map_pow, eq_of_derivation_lem_350, hpr, hnb] at h1
    have hem : aux_sym S.aux_sym_6643 c ≠ 0 := by
      unfold aux_sym
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.aux_sym_6643 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' h_step_39173 h_step_39173
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := le_of_valuation_derivation_lem_35 D (S.w d) (S.δ d) c X hs (lt_of_derivation_lem_26 S d) hR h_step_9380 aux_sym_5944 hnd
  have h3 : S.aux_sym_6643 (2 * auxDef_5767 c * (derivationDef_36 D c *
      (derivationDef_16 D (S.δ d) c + auxDef_5767 c))) < X := by
    have h1 : S.aux_sym_6643 ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, aux_sym_3145, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, aux_eq_lem_11316]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.aux_sym_6643 ((derivationDef_36 D c *
      (derivationDef_16 D (S.δ d) c + auxDef_5767 c)) ^ 2 / derivationDef_36 D c) < X := by
    rw [map_div₀, map_pow, h_step_32158, div_lt_iff₀ h_step_24650, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * aux_decl_519 D (S.δ d) (aux_sym_648 c) / 2) ≤ X := by
    rw [map_div₀, aux_sym_5848, div_le_iff₀ h_step_22430, mul_comm X]
    exact aux_sym_4271
  rw [aux_sym_8526, map_mul, aux_sym_5848]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (lt_of_derivation_lem_126 S d _ aux_sym_1338 h3).le)
    (lt_of_derivation_lem_126 S d _ aux_sym_1338 h4).le) (lt_of_derivation_lem_126 S d _ aux_sym_1338 hI).le

theorem lt_of_derivation_lem_65 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : aux_sym_9748 X = 0)
    (h : S.aux_sym_6643 g < S.aux_sym_6643 2 * X) : S.w d g < S.aux_sym_6643 2 * X := by
  by_contra hc
  have h1 := aux_mono_lem_132 (not_lt.mp hc)
  rw [map_mul, aux_eq_lem_7746 hX, aux_eq_lem_7746 (S.aux_sym_4058 2),
    eq_of_derivation_lem_262] at h1
  exact absurd h (not_lt.mpr h1)

theorem eq_of_derivation_lem_718 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    auxDef_13156 (aux_sym_5 (S.w d) b) = aux_sym_5 S.aux_sym_6643 b := by
  unfold aux_sym_5
  rw [map_div₀, map_pow, eq_of_derivation_lem_262, eq_of_derivation_lem_417]

theorem eq_of_derivation_lem_381 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) :
    c 0 * auxDef_6083 D δ c / 2 = c 0 ^ 8 * aux_sym_3 D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      derivationDef_55 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      aux_sym_1755 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  unfold auxDef_6083 derivationDef_55 aux_sym_1755 lam aux_sym_246 aux_sym_68
  field_simp
  ring

theorem of_derivation_lem_58 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * aux_sym_3 D δ c 2 ^ 2 / (2 * c 2 ^ 14) + aux_sym_1755 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (derivationDef_36 D c * auxDef_5767 c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (derivationDef_36 D c * (derivationDef_16 D δ c + auxDef_5767 c) *
            (derivationDef_16 D δ c + auxDef_5767 c) -
          2 * auxDef_5767 c *
            (derivationDef_36 D c * (derivationDef_16 D δ c + auxDef_5767 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (derivationDef_36 D c * derivationDef_16 D δ c) *
            derivationDef_16 D δ c) +
      8 * c 0 ^ 8 * (aux_sym_14 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (aux_sym_14 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * derivationDef_16 D δ c) / c 2 ^ 14 := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  unfold aux_sym_3 aux_sym_1755 aux_sym_246 derivationDef_36 auxDef_5767 derivationDef_16
  generalize aux_sym_14 D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem lt_of_derivation_lem_17 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : derivationDef_130 S c X)
    (d : S.Dir) (hR : aux_sym_644 D (S.w d) (S.δ d) c)
    (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : auxDef_5415 D (S.w d) (S.δ d) c ≤ S.aux_sym_6643 2 * X)
    (hnd : (S.w d 2 * (aux_sym (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) ^ 2 < aux_sym_2658 D (S.w d) (S.δ d) c) (hV : aux_sym (S.w d) c < 1) :
    S.w d (derivationDef_55 D c) < S.aux_sym_6643 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have aux_sym_9176 := hC
  obtain ⟨hs, hX, h_step_21165, h_step_12408, aux_sym_3145, h_step_53852, h_step_16821, h_step_53090, hXe, aux_sym_5764, hnn, h_step_20143⟩ := hC
  have aux_sym_8036 := hs.ne
  have h_step_35558 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by rw [← h_step_16821]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 3)
  have aux_sym_5848 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h_step_47061 : S.aux_sym_6643 2 < 1 := by rw [← eq_of_derivation_lem_720 S d]; exact lt_of_derivation_lem_26 S d
  have h_step_55233 : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.aux_sym_6643 (aux_sym_68 D c i j) ≤ aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold aux_sym_2
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 h_step_35558)]
  obtain ⟨-, -, -, h_step_16991⟩ := le_of_valuation_derivation_lem_262 D S.aux_sym_6643 S.δ0 c hs h_step_12408
  have hc0 : S.aux_sym_6643 (c 0) = aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := by
    unfold aux_sym; rw [← aux_sym_3145, max_self, div_mul_cancel₀ _ h_step_35558]
  have hc1 : S.aux_sym_6643 (c 1) = aux_sym S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c := aux_sym_3145 ▸ hc0
  rcases lt_or_eq_of_le h_step_16991 with hlt | heq1
  ·
    apply lt_of_derivation_lem_65 S d _ h_step_21165
    have hem : aux_sym S.aux_sym_6643 c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (aux_sym_8036 0) ((Valuation.zero_iff _).mp hc0)
    have aux_sym_7163 : S.aux_sym_6643 (derivationDef_55 D c) = aux_sym S.aux_sym_6643 c * (S.aux_sym_6643 (aux_sym_68 D c 3 1) / aux_sym_4 S.aux_sym_6643 c ^ 2) *
        (S.aux_sym_6643 (aux_sym_68 D c 1 0) / aux_sym_4 S.aux_sym_6643 c ^ 2) := by
      unfold derivationDef_55 lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, h_step_16821]
      field_simp
    have h31 : S.aux_sym_6643 (aux_sym_68 D c 3 1) / aux_sym_4 S.aux_sym_6643 c ^ 2 ≤ aux_sym_2 D S.aux_sym_6643 c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_step_35558))]; exact hep 3 1
    have h_step_42554 : S.aux_sym_6643 (aux_sym_68 D c 1 0) / aux_sym_4 S.aux_sym_6643 c ^ 2 ≤ aux_sym_6 D S.aux_sym_6643 c := by
      have e : aux_sym_68 D c 1 0 = - aux_sym_68 D c 0 1 := by unfold aux_sym_68; ring
      unfold aux_sym_6
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 h_step_35558))]
      exact le_max_left _ _
    calc S.aux_sym_6643 (derivationDef_55 D c) ≤ aux_sym S.aux_sym_6643 c * (aux_sym_6 D S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) := by
          rw [aux_sym_7163, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (aux_sym_6 D S.aux_sym_6643 c)]; exact mul_le_mul' h31 h_step_42554) _
      _ ≤ aux_sym S.aux_sym_6643 c * (S.aux_sym_6643 2 * X) := mul_le_mul_right hnn _
      _ < S.aux_sym_6643 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero aux_sym_5848 hX)) hlt
  ·
    have hH := lt_of_derivation_lem_146 aux_sym_9300 D S c X aux_sym_9176 d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at h_step_53090
    rw [heq1, one_mul] at hXe
    have h_step_18870 : S.aux_sym_6643 4 = S.aux_sym_6643 2 * S.aux_sym_6643 2 := by rw [← map_mul]; norm_num
    have h_step_5956 : S.aux_sym_6643 4 < 1 := by
      rw [h_step_18870]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_47061.le) h_step_47061
    have h_step_14777 : S.aux_sym_6643 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have h_step_39119 : S.aux_sym_6643 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_step_5956.le) h_step_47061
    have hbe : S.aux_sym_6643 (aux_sym_246 c) = S.aux_sym_6643 4 * aux_sym_4 S.aux_sym_6643 c ^ 8 := by
      unfold aux_sym_5 at h_step_53090; rwa [div_eq_iff (pow_ne_zero 8 h_step_35558)] at h_step_53090
    have h_step_45589 : S.aux_sym_6643 ((c 0 / c 1) ^ 8 - 1) = S.aux_sym_6643 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = aux_sym_246 c / c 1 ^ 8 := by
        have := aux_sym_8036 1
        unfold aux_sym_246; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have h_step_20551 : S.aux_sym_6643 (derivationDef_36 D c) = X := by
      have e : aux_sym_1755 D c = derivationDef_36 D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := aux_sym_8036 1
        have := aux_sym_8036 3
        unfold aux_sym_1755 aux_sym_246 derivationDef_36; field_simp; ring
      rw [e, map_mul, map_div₀, h_step_45589, div_self h_step_14777, mul_one] at aux_sym_5764
      exact aux_sym_5764
    have aux_sym_4153 : S.aux_sym_6643 (auxDef_5767 c) ≤ 1 := by
      have e : auxDef_5767 c * (auxDef_5767 c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold auxDef_5767; ring
      have h1 : S.aux_sym_6643 (auxDef_5767 c * (auxDef_5767 c + 1)) = 1 := by
        rw [e, map_div₀, h_step_45589, div_self h_step_14777]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.aux_sym_6643 (auxDef_5767 c + 1) = S.aux_sym_6643 (auxDef_5767 c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.aux_sym_6643 (auxDef_5767 c) ≤
          S.aux_sym_6643 (auxDef_5767 c) * S.aux_sym_6643 (auxDef_5767 c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.aux_sym_6643 (derivationDef_16 D (S.δ d) c + auxDef_5767 c) < 1 := by
      have h := hH
      rw [map_mul, h_step_20551] at h
      exact (mul_lt_mul_iff_right₀ h_step_55233).mp (by rwa [mul_one])
    have htA : S.aux_sym_6643 (derivationDef_16 D (S.δ d) c) ≤ 1 := by
      have e : derivationDef_16 D (S.δ d) c =
          (derivationDef_16 D (S.δ d) c + auxDef_5767 c) - auxDef_5767 c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le aux_sym_4153)
    have hT : S.aux_sym_6643 (derivationDef_36 D c * (derivationDef_16 D (S.δ d) c + auxDef_5767 c) *
            (derivationDef_16 D (S.δ d) c + auxDef_5767 c) -
          2 * auxDef_5767 c *
            (derivationDef_36 D c * (derivationDef_16 D (S.δ d) c + auxDef_5767 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (derivationDef_36 D c * derivationDef_16 D (S.δ d) c) *
            derivationDef_16 D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' h_step_47061.le aux_sym_4153)) hH
      · rw [map_mul, map_mul, h_step_45589, map_mul, h_step_20551]
        calc S.aux_sym_6643 4 * (X * S.aux_sym_6643 (derivationDef_16 D (S.δ d) c)) *
              S.aux_sym_6643 (derivationDef_16 D (S.δ d) c) ≤ S.aux_sym_6643 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left h_step_55233 h_step_5956
    have hP0 : S.aux_sym_6643 (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, h_step_53852, h_step_16821]
      field_simp
    have h_step_44540 := lt_of_derivation_lem_126 S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (derivationDef_36 D c * (derivationDef_16 D (S.δ d) c + auxDef_5767 c) *
            (derivationDef_16 D (S.δ d) c + auxDef_5767 c) -
          2 * auxDef_5767 c *
            (derivationDef_36 D c * (derivationDef_16 D (S.δ d) c + auxDef_5767 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (derivationDef_36 D c * derivationDef_16 D (S.δ d) c) *
            derivationDef_16 D (S.δ d) c)) h_step_21165 (by rw [map_mul, hP0, one_mul]; exact hT)
    have h_step_4308 := le_of_valuation_derivation_lem_200 D S.aux_sym_6643 (S.δ d) c (of_derivation_lem_209 S d) (aux_sym_8036 0) (aux_sym_8036 1)
      (aux_sym_8036 3)
    have hM : aux_sym_4 S.aux_sym_6643 c * (aux_sym_2 D S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c ^ 2) =
        aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
      rw [pow_two]; ac_rfl
    have hε : S.aux_sym_6643 (aux_sym_14 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.aux_sym_6643 2 * (aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) := by
      rw [← hM]
      refine le_trans h_step_4308 (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [h_step_16821]; exact mul_le_mul_right (hep 1 0) _
    have aux_sym_6910 : S.aux_sym_6643 (lam D c) ≤ aux_sym_2 D S.aux_sym_6643 c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, h_step_16821, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_step_35558 h_step_35558)),
        ← pow_two]
      exact hep 3 1
    have aux_sym_4074 : S.aux_sym_6643 (c 0 * c 1 * c 3 * lam D c * derivationDef_16 D (S.δ d) c) ≤
        aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c := by
      simp only [map_mul]
      rw [hc0, hc1, h_step_16821]
      exact le_trans (mul_le_mul' (mul_le_mul_right aux_sym_6910 _) htA) (le_of_eq (mul_one _))
    have hε2 : S.aux_sym_6643 (aux_sym_14 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * derivationDef_16 D (S.δ d) c) ≤
        aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' h_step_47061.le)) aux_sym_4074)
    have h_step_53491 : S.aux_sym_6643 (8 * c 0 ^ 8 * (aux_sym_14 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (aux_sym_14 D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * derivationDef_16 D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, h_step_53852]
      calc _ ≤ S.aux_sym_6643 8 * aux_sym_4 S.aux_sym_6643 c ^ 8 *
            (S.aux_sym_6643 2 * (aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c)) *
            (aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_4 S.aux_sym_6643 c * aux_sym_2 D S.aux_sym_6643 c) / aux_sym_4 S.aux_sym_6643 c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 h_step_35558))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.aux_sym_6643 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left h_step_55233 h_step_39119
    have h_step_24047 := lt_of_derivation_lem_126 S d _ h_step_21165 h_step_53491
    obtain ⟨h_step_38452, h_step_37123, -, -⟩ := le_of_valuation_derivation_lem_262 D (S.w d) (S.δ d) c hs hR
    have hn : aux_sym_4 (S.w d) c ≠ 0 := by rw [← h_step_37123]; exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 3)
    have h_step_9380 : aux_sym_5 (S.w d) c < aux_sym (S.w d) c ^ 8 := by
      by_contra hc
      have h := aux_mono_lem_132 (not_lt.mp hc)
      rw [map_pow, eq_of_derivation_lem_350, heq1, one_pow, eq_of_derivation_lem_718, h_step_53090] at h
      exact absurd h (not_le.mpr h_step_5956)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : aux_sym_5 (S.w d) c = aux_sym (S.w d) c ^ 8 := by
        unfold aux_sym_5 aux_sym aux_sym_246
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt h_step_9380)
    have h_step_23380 : S.w d (c 0) = aux_sym (S.w d) c * aux_sym_4 (S.w d) c := by
      unfold aux_sym; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have h_step_38505 : S.w d (c 1) = aux_sym (S.w d) c * aux_sym_4 (S.w d) c := hcd ▸ h_step_23380
    have he : aux_sym (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at h_step_23380; exact (aux_sym_8036 0) ((Valuation.zero_iff _).mp h_step_23380)
    have h_step_17817 : S.w d (c 0) ≠ aux_sym_4 (S.w d) c := by
      rw [h_step_23380]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have h_step_13830 : aux_sym_4 (S.w d) c * S.w d (auxDef_6083 D (S.δ d) c) ≤ S.aux_sym_6643 2 * X := by
      have hz : auxDef_5415 D (S.w d) (S.δ d) c = finsetDef_69 D (S.w d) (S.δ d) c := by
        unfold auxDef_5415; rw [if_neg (not_le.mpr hnd)]
      have h1 : aux_sym_8363 D (S.w d) (S.δ d) c ≤ finsetDef_69 D (S.w d) (S.δ d) c := by
        unfold finsetDef_69
        exact Finset.le_sup (f := fun k => aux_sym_8363 D (S.w d) (S.δ d) (aux_sym_634 k c)) (Finset.mem_univ 0)
      unfold aux_sym_8363 at h1
      rw [if_neg h_step_17817, if_pos h_step_38452] at h1
      exact le_trans h1 (hz ▸ hN)
    have h_step_16601 := le_of_valuation_derivation_lem_35 D (S.w d) (S.δ d) c X hs (lt_of_derivation_lem_26 S d) hR h_step_9380 aux_sym_5944 hnd
    have aux_sym_799 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (derivationDef_36 D c * auxDef_5767 c)) < X := by
      have h_step_13420 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = aux_sym (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [h_step_23380, h_step_38505, h_step_38452, h_step_37123]
        field_simp
      rw [map_mul, h_step_13420]
      exact lt_of_le_of_lt (mul_le_mul_right h_step_16601 _)
        (mul_lt_of_lt_one_left h_step_55233 (pow_lt_one₀ zero_le' hV (by norm_num)))
    have h_step_20935 : S.w d (c 0 * auxDef_6083 D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, h_step_23380, eq_of_derivation_lem_720, mul_assoc]
      calc aux_sym (S.w d) c * (aux_sym_4 (S.w d) c * S.w d (auxDef_6083 D (S.δ d) c)) / S.aux_sym_6643 2 ≤
            aux_sym (S.w d) c * (S.aux_sym_6643 2 * X) / S.aux_sym_6643 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr aux_sym_5848)).mpr (mul_le_mul_right h_step_13830 _)
        _ = aux_sym (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left h_step_55233 hV
    have h_step_29834 : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [h_step_23380, h_step_38505, h_step_38452, h_step_37123]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.aux_sym_8187 3 1 (by decide)) (mul_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
    have aux_sym_8526 := eq_of_derivation_lem_381 D (S.δ d) c aux_sym_8036
    have aux_sym_2720 := of_derivation_lem_58 D (S.δ d) c aux_sym_8036 hl
    have e1 : derivationDef_55 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * auxDef_6083 D (S.δ d) c / 2 - (c 0 ^ 8 * aux_sym_3 D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          aux_sym_1755 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [aux_sym_8526]; ring
    have hlt : S.w d (derivationDef_55 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, aux_sym_2720]
      exact Valuation.map_sub_lt _ h_step_20935 (Valuation.map_add_lt _ (Valuation.map_add_lt _ aux_sym_799 h_step_44540) h_step_24047)
    rw [map_mul, h_step_29834, mul_one] at hlt
    have e2 : derivationDef_55 D c = 2 * (derivationDef_55 D c / 2) := by ring
    rw [e2, map_mul, eq_of_derivation_lem_720]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr aux_sym_5848)

end AuxNs3960

theorem le_of_derivation_lem_35 (aux_sym_9300 : AuxNs297) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : aux_sym_348 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : derivationDef_130 S c X)
    (h_step_43722 : aux_sym S.aux_sym_6643 c = 1 → derivationDef_130 S (aux_sym_648 c) X)
    (d : S.Dir) (hR : aux_sym_644 D (S.w d) (S.δ d) c) (aux_sym_5944 : aux_sym_2658 D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : auxDef_5415 D (S.w d) (S.δ d) c ≤ S.aux_sym_6643 2 * X)
    (h_step_30107 : aux_sym (S.w d) c = 1 → aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_648 c) = aux_sym_2658 D (S.w d) (S.δ d) c ∧
      auxDef_5415 D (S.w d) (S.δ d) (aux_sym_648 c) = auxDef_5415 D (S.w d) (S.δ d) c) :
    S.w d (derivationDef_55 D c) ≤ S.aux_sym_6643 2 * X ∧ S.w d (derivationDef_66 D c) ≤ S.aux_sym_6643 2 * X ∧
      (aux_sym (S.w d) c < 1 → S.w d (derivationDef_55 D c) < S.aux_sym_6643 2 * X) ∧
      (aux_sym (S.w d) (aux_sym_648 c) < 1 → S.w d (derivationDef_66 D c) < S.aux_sym_6643 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : aux_sym_9970 D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have aux_sym_5848 := eq_of_derivation_lem_720 S d
  obtain ⟨-, -, h_step_15935, hem⟩ := AuxNs3960.le_of_valuation_derivation_lem_262 D (S.w d) (S.δ d) c hs hR
  have hna : ¬ aux_sym (S.w d) (aux_sym_648 c) < 1 := by rw [h_step_15935]; exact lt_irrefl 1
  by_cases h_step_47722 : aux_sym_2658 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (aux_sym (S.w d) c * aux_sym_2 D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, aux_sym_9222⟩ := AuxNs3960.le_of_valuation_derivation_lem_328 D (S.w d) (S.δ d) c X hs
      (lt_of_derivation_lem_26 S d) hX hR aux_sym_5944 (by rw [aux_sym_5848]; exact hN) h_step_47722
    rw [aux_sym_5848] at t1 t2 aux_sym_9222
    exact ⟨t1, t2, aux_sym_9222, fun h => absurd h hna⟩
  · push_neg at h_step_47722
    have t2 := AuxNs3960.le_of_derivation_lem_34 aux_sym_9300 D S c X hC d hR aux_sym_5944 hN h_step_47722
    have aux_sym_9222 := fun h => AuxNs3960.lt_of_derivation_lem_17 aux_sym_9300 D S c X hC d hR aux_sym_5944 hN h_step_47722 h
    refine ⟨?_, t2, aux_sym_9222, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (aux_sym_9222 h)
    · have h_step_34421 := h_step_43722 (eq_of_derivation_lem_34 S d c h)
      obtain ⟨h_step_14512, hep⟩ := AuxNs3960.eq_of_valuation_derivation_lem_129 D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, h_step_46842⟩ := h_step_30107 h
      have h_step_320 : (S.w d 2 * (aux_sym (S.w d) (aux_sym_648 c) * aux_sym_2 D (S.w d) (aux_sym_648 c)) ^ 2) ^ 2 <
          aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_648 c) := by
        rw [h_step_15935, hep, hz2, ← h]
        exact h_step_47722
      have := AuxNs3960.le_of_derivation_lem_34 aux_sym_9300 D S (aux_sym_648 c) X h_step_34421 d h_step_14512
        (by rw [hz2]; exact aux_sym_5944) (by rw [h_step_46842]; exact hN) h_step_320
      rwa [eq_of_derivation_lem_290 D c hs.ne, Valuation.map_neg] at this

theorem eq_of_derivation_lem_33 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : aux_sym_9970 D (aux_sym_648 c))
    (hR : aux_sym_644 D (S.w d) (S.δ d) (aux_sym_648 c)) : aux_sym S.aux_sym_6643 c = 1 := by
  obtain ⟨h2, -, -, -⟩ := AuxNs3960.le_of_valuation_derivation_lem_262 D (S.w d) (S.δ d) (aux_sym_648 c) hs hR
  have h0 : S.aux_sym_6643 (c 0) = aux_sym_4 S.aux_sym_6643 c := by
    rw [← eq_of_derivation_lem_262 S d, ← eq_of_derivation_lem_417 S d, ← eq_of_valuation_lem_325]
    exact congrArg auxDef_13156 h2
  have aux_sym_8036 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = aux_sym_4 S.aux_sym_6643 c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.aux_sym_6643 (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.aux_sym_6643 (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold aux_sym
  rw [hm, div_self aux_sym_8036]

theorem AuxNs3960 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) (h_step_47722 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.aux_sym_6643 (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) = X)
    (heq : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X) ∧
      (aux_sym (S.w d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := AuxNs3960.alg_hom_of_derivation_lem_31 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA
    hB hpos h_step_47722 hS0 heq
  intro d
  have h_step_2799 : ∀ q, aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) q) := fun q =>
    (eq_of_derivation_lem_341 h_step_24630 S a (algebraMap K F z) hz' hs d q).1
  have aux_sym_5848 := eq_of_derivation_lem_720 S d
  have hcd : ∀ s', aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s')) →
      aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s')) ≤ S.aux_sym_6643 2 * X := by
    intro s' h
    obtain ⟨hx2, h_step_14239, -⟩ := (eq_of_derivation_lem_341 h_step_24630 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← h_step_14239, ← aux_sym_5848]
    exact ht.2.2.2 d
  have h_step_30107 : ∀ s', aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s')) →
      aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (i, s')) = 1 →
      aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s'))) =
        aux_sym_2658 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s')) ∧
      auxDef_5415 D (S.w d) (S.δ d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s'))) =
        auxDef_5415 D (S.w d) (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (AuxNs3960.eq_of_valuation_derivation_lem_129 D (S.w d) (S.δ d) _ (h_step_2799 _) h h1).1
    rw [← aux_eq_lem_2086] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (eq_of_derivation_lem_341 h_step_24630 S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (eq_of_derivation_lem_341 h_step_24630 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have h_step_43722 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = 1 →
      derivationDef_130 S (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s))) X := fun h1 =>
    AuxNs3960.of_derivation_lem_183 aux_sym_9300 D S _ X hC h1
      (by rw [← aux_eq_lem_2086]; exact h_step_2799 _)
  obtain ⟨s', hR'⟩ := ((h_step_46992 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have aux_sym_8036 := (h_step_2799 (i, s)).ne
  have heqs := (h_step_2799 (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := le_of_derivation_lem_35 aux_sym_9300 D S _ X hC h_step_43722 d hR' (hcd _ hR').1
      (hcd _ hR').2 (h_step_30107 _ hR')
    exact ⟨le_of_derivation_lem_27 S d _ X aux_sym_8036 heqs t1 t2, t1, t2, aux_sym_9222, aux_sym_8421⟩
  · subst e
    rw [aux_eq_lem_2086] at hR'
    have h_step_13589 := hcd _ (by rw [aux_eq_lem_2086]; exact hR')
    rw [aux_eq_lem_2086] at h_step_13589
    have h1 : aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = 1 :=
      eq_of_derivation_lem_33 S d _ (by rw [← aux_eq_lem_2086]; exact h_step_2799 _) hR'
    have h_step_14512 := h_step_30107 (!s) (by rw [aux_eq_lem_2086]; exact hR')
    rw [aux_eq_lem_2086] at h_step_14512
    obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := le_of_derivation_lem_35 aux_sym_9300 D S _ X (h_step_43722 h1)
      (fun _ => by rw [aux_eq_lem_2694]; exact hC) d hR' h_step_13589.1 h_step_13589.2 h_step_14512
    rw [eq_of_derivation_lem_495 D _ aux_sym_8036, Valuation.map_neg] at t1 aux_sym_9222
    rw [eq_of_derivation_lem_290 D _ aux_sym_8036, Valuation.map_neg] at t2 aux_sym_8421
    rw [aux_eq_lem_2694] at aux_sym_8421
    exact ⟨le_of_derivation_lem_27 S d _ X aux_sym_8036 heqs t2 t1, t2, t1, aux_sym_8421, aux_sym_9222⟩

theorem aux_sym_550 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ aux_sym_6360 γ < aux_sym_6360 γ' ∨ (aux_sym_6360 γ = aux_sym_6360 γ' ∧ aux_sym_9748 γ' < aux_sym_9748 γ) := by
  have e : γ < γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) < toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem aux_eq_zero_lem_2036 : aux_sym_6360 (1 : Γ) = 0 := by
  simp [aux_sym_6360]
  rfl

theorem aux_eq_zero_lem_817 : aux_sym_9748 (1 : Γ) = 0 := by
  simp [aux_sym_9748]
  rfl

theorem aux_eq_lem_4842 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    aux_sym_9748 (γ * γ') = aux_sym_9748 γ + aux_sym_9748 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), aux_sym_9748 (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [aux_sym_9748]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem lt_of_derivation_lem_127 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (h_step_45495 : aux_sym_9748 B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.aux_sym_6643 g < B := by
  by_contra aux_sym_1561
  push_neg at aux_sym_1561
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at aux_sym_1561
    exact hB (le_antisymm aux_sym_1561 zero_le')
  have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (aux_sym_6360 B) (aux_sym_6360 (S.aux_sym_6643 g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (aux_sym_550 hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have aux_sym_1338 : ∀ d, 0 ≤ aux_sym_9748 (S.w d g) := fun d => by
      have := (aux_sym_85 (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := eq_zero_of_derivation_lem_114 S g aux_sym_1338 d0
    have heq : S.w d0 g = B :=
      aux_sym_5763 (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, h_step_45495])
    exact absurd heq (ne_of_lt hlt)
  · have : S.aux_sym_6643 g < B := (aux_sym_550 h0 hB).mpr (Or.inl h1)
    exact absurd aux_sym_1561 (not_le.mpr this)

theorem lt_of_derivation_lem_135 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 p K F D) {g : F} (h : S.aux_sym_6643 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (aux_sym_550 h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (aux_sym_550 hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.aux_sym_4058, aux_eq_zero_lem_817] at h2
    exact absurd h2 (lt_irrefl 0)

theorem eq_of_valuation_lem_467 {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (aux_sym_6589 : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem lt_of_valuation_lem_47 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push_neg at hx
  have aux_sym_1264 : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [aux_sym_1264 _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [aux_sym_1264 _ a2]; exact a2
  have aux_sym_6438 := hm _ _ a2 a3
  have aux_sym_6135 : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [aux_sym_1264 _ aux_sym_6438]; exact aux_sym_6438
  have aux_sym_1912 := hm _ _ aux_sym_6438 aux_sym_6135
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr aux_sym_1912)

theorem lt_of_valuation_lem_14 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (aux_sym_6589 : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply lt_of_valuation_lem_47 w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr aux_sym_6589)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le' (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem alg_hom_lt_of_valuation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (aux_sym_4173 : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le aux_sym_4173 hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hL) hk

theorem alg_hom_lt_of_valuation_lem_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have aux_sym_6142 : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem eq_of_valuation_lem_144 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem alg_hom_lt_of_valuation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (aux_sym_8036 : ∀ i, c i ≠ 0) (h3 : w (c 3) = aux_sym_4 w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = aux_sym_4 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : aux_sym_4 w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (aux_sym_8036 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := aux_sym_8036 i
    have := aux_sym_8036 3
    field_simp
  rw [e]
  apply alg_hom_lt_of_valuation_lem_15 w (hR j) (alg_hom_lt_of_valuation_lem_10 w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem alg_hom_lt_of_valuation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = aux_sym_4 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = aux_sym_4 w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, aux_sym_1143⟩ := hac i
  obtain ⟨j', u', hu', aux_sym_7117⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [aux_sym_1143, map_mul, hu, one_mul]
  have htop : w (c i') = aux_sym_4 w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨aux_sym_5270, aux_sym_6142⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [aux_sym_6142, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ aux_sym_5270)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [aux_sym_1143, aux_sym_7117, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem alg_hom_eq_of_valuation_lem_24 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (h_step_18726 : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * aux_sym_78 a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (aux_sym_78 a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have aux_sym_4691 : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr h_step_18726
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_4691]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, aux_sym_4691]; done)
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hz]; done)
      | (refine ⟨1, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hz]; done)
      | (refine ⟨2, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hz]; done)
      | (refine ⟨3, ?_⟩; simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648, hz]; done)

theorem eq_of_derivation_lem_339 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : aux_sym_9970 D c) (h2 : (2 : F) ≠ 0) :
    derivationDef_66 D c - derivationDef_55 D c = 2 * aux_sym_1755 D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have h_step_21241 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ h_step_21241
    linear_combination h
  have key : derivationDef_66 D c - derivationDef_55 D c - 2 * aux_sym_1755 D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold derivationDef_66 derivationDef_55 aux_sym_1755 aux_sym_246 lam aux_sym_68
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem of_derivation_alg_hom_lem_6 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) (h_step_47722 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.aux_sym_6643 (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X) ∧
      (aux_sym (S.w d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X)) :
    ¬ AuxNs3684 S a := by
  set c := aux_sym_78 a (algebraMap K F z) (i, s) with hc
  have aux_sym_5848 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have h_step_40277 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aux_sym_9897 : aux_sym_9970 D c := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a _ aux_sym_5848 S.aux_sym_1668 h_step_40277 hs (i, s)).1
  have aux_sym_8036 := aux_sym_9897.ne
  have h_step_41701 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have h_step_18726 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.aux_sym_6643 (algebraMap K F z) = 1 := by
    have h_step_21241 : S.aux_sym_6643 (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, h_step_40277, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.aux_sym_6643 (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.aux_sym_6643 (c i) = aux_sym_4 S.aux_sym_6643 c →
      ∃ κ : K, S.aux_sym_6643 (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := alg_hom_eq_of_valuation_lem_24 S.aux_sym_6643 a z hζ1 h_step_18726 (i, s)
    have hPa := alg_hom_lt_of_valuation_lem_17 S.aux_sym_6643 a c hac hca hP
    rintro ⟨i0, aux_sym_3336, aux_sym_8999, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 aux_sym_3336 aux_sym_8999
    exact hno κ hk
  have aux_sym_6589 : ∀ k, S.aux_sym_6643 (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (aux_sym_8036 k)
  have hnA := eq_of_valuation_lem_144 S.aux_sym_6643 c
  have hnpos : 0 < aux_sym_4 S.aux_sym_6643 c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (aux_sym_6589 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have aux_sym_1930 : aux_sym_4 S.aux_sym_6643 c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * aux_sym_9897.eq
  have hb01 : S.aux_sym_6643 (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) ^ 8 := by
    apply S.aux_sym_6643.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : aux_sym S.aux_sym_6643 c < 1
  · have aux_sym_3145 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < aux_sym_4 S.aux_sym_6643 c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = aux_sym_4 S.aux_sym_6643 c := by
      rw [hnA] at aux_sym_3145 ⊢
      rcases le_total (max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1))) (max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at aux_sym_3145
        exact absurd aux_sym_3145 (lt_irrefl _)
    have h_step_8410 : S.aux_sym_6643 (c 2 ^ 8 - c 3 ^ 8) < max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ aux_sym_3145 zero_le' (by norm_num))
    have h_step_28401 := lt_of_valuation_lem_14 S.aux_sym_6643 aux_sym_5848 (aux_sym_8036 3) h_step_8410
    have h_step_44287 := eq_of_valuation_lem_467 S.aux_sym_6643 (aux_sym_8036 3) h_step_28401
    have h3 : S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c := by rw [← h23, h_step_44287, max_self]
    apply alg_hom_lt_of_valuation_lem_16 S.aux_sym_6643 c aux_sym_8036 h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.aux_sym_6643 (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) aux_sym_3145
    · refine ⟨0, ?_⟩
      show S.aux_sym_6643 (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) aux_sym_3145
    · refine ⟨1, ?_⟩
      show S.aux_sym_6643 (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact h_step_28401
    · refine ⟨1, ?_⟩
      show S.aux_sym_6643 (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (aux_sym_8036 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold aux_sym_644 at hR'
    rw [if_neg hem] at hR'
    obtain ⟨h_step_27537, hnb, -, -⟩ := hR'
    have aux_sym_3145 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = aux_sym_4 S.aux_sym_6643 c := by
      have hle : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) ≤ aux_sym_4 S.aux_sym_6643 c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : aux_sym_4 S.aux_sym_6643 (aux_sym_648 c) = aux_sym_4 S.aux_sym_6643 c := by
      rw [eq_of_valuation_lem_144, eq_of_valuation_lem_144]
      exact max_comm _ _
    have h23 : max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) = aux_sym_4 S.aux_sym_6643 c := by
      unfold aux_sym at h_step_27537
      rw [hA, div_eq_one_iff_eq aux_sym_1930] at h_step_27537
      exact h_step_27537
    have hb : S.aux_sym_6643 (c 0 ^ 8 - c 1 ^ 8) < aux_sym_4 S.aux_sym_6643 c ^ 8 := by
      unfold aux_sym_5 aux_sym_246 at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have h_step_16297 := lt_of_valuation_lem_14 S.aux_sym_6643 aux_sym_5848 (aux_sym_8036 1) (by rw [aux_sym_3145]; exact hb)
    have h_step_28401 := lt_of_valuation_lem_14 S.aux_sym_6643 aux_sym_5848 (aux_sym_8036 3) (by rw [h23, heq]; exact hb)
    have h_step_43004 := eq_of_valuation_lem_467 S.aux_sym_6643 (aux_sym_8036 1) h_step_16297
    have h_step_44287 := eq_of_valuation_lem_467 S.aux_sym_6643 (aux_sym_8036 3) h_step_28401
    have h1 : S.aux_sym_6643 (c 1) = aux_sym_4 S.aux_sym_6643 c := by rw [← aux_sym_3145, h_step_43004, max_self]
    have h3 : S.aux_sym_6643 (c 3) = aux_sym_4 S.aux_sym_6643 c := by rw [← h23, h_step_44287, max_self]
    have hg1 : S.aux_sym_6643 (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self aux_sym_1930]
    by_cases h_step_23599 : ∃ κ : K, S.aux_sym_6643 (c 1 / c 3 - algebraMap K F κ) < 1
    · apply alg_hom_lt_of_valuation_lem_16 S.aux_sym_6643 c aux_sym_8036 h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.aux_sym_6643 (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := aux_sym_8036 1
          have := aux_sym_8036 3
          field_simp
        rw [e]
        refine alg_hom_lt_of_valuation_lem_15 S.aux_sym_6643 ⟨1, by rw [map_one]; exact h_step_16297⟩ h_step_23599 ?_ hg1.le
        rw [map_div₀, h_step_43004, div_self (aux_sym_6589 1)]
      · exact h_step_23599
      · refine ⟨1, ?_⟩
        show S.aux_sym_6643 (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact h_step_28401
      · refine ⟨1, ?_⟩
        show S.aux_sym_6643 (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (aux_sym_8036 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have h_step_30032 : ¬ ∃ κ : K, S.aux_sym_6643 (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply h_step_23599
        have := alg_hom_lt_of_valuation_lem_10 S.aux_sym_6643 h (by rw [map_div₀, h1, h3, div_self aux_sym_1930])
        rwa [inv_div] at this
      obtain ⟨d1, aux_sym_1538⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact h_step_23599 (S.regular _ hn)
      obtain ⟨d2, aux_sym_5488⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact h_step_30032 (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aux_sym_8036 k))
      have h_step_38473 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        eq_of_valuation_lem_467 (S.w d) (aux_sym_8036 1) (lt_of_derivation_lem_135 S h_step_16297 d)
      have h_step_17125 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        eq_of_valuation_lem_467 (S.w d) (aux_sym_8036 3) (lt_of_derivation_lem_135 S h_step_28401 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at aux_sym_1538
      have aux_sym_1247 : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at aux_sym_5488
      have h_step_29735 : aux_sym (S.w d2) c < 1 := by
        have h_step_38850 : S.w d2 (c 3) ≤ aux_sym_4 (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold aux_sym
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) h_step_38850), h_step_38473, max_self]
        exact lt_of_lt_of_le aux_sym_1247 h_step_38850
      have h_step_26474 : aux_sym (S.w d1) (aux_sym_648 c) < 1 := by
        have h_step_22516 : S.w d1 (c 1) ≤ aux_sym_4 (S.w d1) (aux_sym_648 c) :=
          Finset.le_sup (f := fun k => S.w d1 (aux_sym_648 c k)) (Finset.mem_univ 3)
        unfold aux_sym
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) h_step_22516)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < aux_sym_4 (S.w d1) (aux_sym_648 c)
        rw [h_step_17125, max_self]
        exact lt_of_lt_of_le l1 h_step_22516
      have hB : S.aux_sym_6643 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr h_step_41701) ht.1.1
      have h_step_45495 : aux_sym_9748 (S.aux_sym_6643 2 * X) = 0 := by
        rw [aux_eq_lem_4842 ((Valuation.ne_zero_iff _).mpr h_step_41701) ht.1.1, S.aux_sym_4058, ht.1.2.1]
        rfl
      have h_step_50904 := lt_of_derivation_lem_127 S (derivationDef_55 D c) hB h_step_45495 (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 h_step_29735)
      have h_step_43373 := lt_of_derivation_lem_127 S (derivationDef_66 D c) hB h_step_45495 (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 h_step_26474)
      have hlt : S.aux_sym_6643 (2 * aux_sym_1755 D c) < S.aux_sym_6643 2 * X := by
        rw [← eq_of_derivation_lem_339 D c aux_sym_9897 h_step_41701]
        exact S.aux_sym_6643.map_sub_lt h_step_43373 h_step_50904
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def auxDef_7914 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem aux_mono_lem_119 : Monotone auxDef_7914 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem aux_lem_25070 {γ : Γ} (h : γ ≠ 0) :
    auxDef_7914 γ =
      ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [aux_eq_lem_2280 h]
  unfold auxDef_7914
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem aux_eq_lem_15402 {γ : Γ} (h : aux_sym_9748 γ = 0) : auxDef_7914 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [aux_lem_25070 h0]
  conv_rhs => rw [aux_eq_lem_2280 h0, h, neg_zero]

theorem eq_of_derivation_lem_71 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (g : F) :
    auxDef_7914 (S.w d g) = S.aux_sym_6643 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [aux_lem_25070 h1, S.size d g]
  conv_rhs => rw [aux_eq_lem_2280 h0, S.aux_sym_4058 g, neg_zero]

theorem eq_of_derivation_lem_479 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    auxDef_7914 (aux_sym_4 (S.w d) b) = aux_sym_4 S.aux_sym_6643 b := by
  unfold aux_sym_4
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ aux_mono_lem_119 (map_zero _)]
  simp only [Function.comp_def, eq_of_derivation_lem_71]

theorem eq_of_derivation_lem_374 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    auxDef_7914 (aux_sym_5 (S.w d) b) = aux_sym_5 S.aux_sym_6643 b := by
  unfold aux_sym_5
  rw [map_div₀, map_pow, eq_of_derivation_lem_71, eq_of_derivation_lem_479]

theorem eq_of_derivation_lem_759 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    auxDef_7914 (aux_sym_43 (S.w d) b) = aux_sym_43 S.aux_sym_6643 b := by
  unfold aux_sym_43
  rw [map_div₀, aux_mono_lem_119.map_min, aux_mono_lem_119.map_max,
    aux_mono_lem_119.map_max, eq_of_derivation_lem_71, eq_of_derivation_lem_71, eq_of_derivation_lem_71,
    eq_of_derivation_lem_71, eq_of_derivation_lem_479]

theorem of_derivation_lem_276 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : aux_sym_246 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    aux_sym_2142 D δ' b - aux_sym_2142 D δ b =
      aux_sym_1755 D b * ((δ' (aux_sym_246 b / b 3 ^ 8) - δ (aux_sym_246 b / b 3 ^ 8) - φ * D (aux_sym_246 b / b 3 ^ 8)) /
        (aux_sym_246 b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8))) := by
  unfold aux_sym_2142 symbol aux_sym_1755 lam aux_sym_68
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem eq_of_derivation_lem_361 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : aux_sym_1755 D (aux_sym_389 s b) = aux_sym_1755 D b := by
  cases s
  · simp [aux_sym_389]
  · show aux_sym_1755 D (aux_sym_648 b) = aux_sym_1755 D b
    unfold aux_sym_1755 lam aux_sym_246 aux_sym_68 aux_sym_648
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem eq_of_derivation_lem_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (h_step_2799 : aux_sym_9970 D b) (h_step_15702 : (2 : F) ≠ 0) (aux_sym_5764 : S.aux_sym_6643 (aux_sym_1755 D b) = X)
    (hT : S.aux_sym_6643 2 * S.aux_sym_6643 (aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8))) < X)
    (hX : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) b) = X) : S.aux_sym_6643 (aux_sym_2142 D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : aux_sym_246 b ≠ 0 := sub_ne_zero.mpr h_step_2799.off.1
  have hd := of_derivation_lem_276 D S.δ0 (S.δ d) φ b (h_step_2799.ne 1) (h_step_2799.ne 3) hbe h_step_15702
  have h_step_54353 : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.aux_sym_6643 (aux_sym_246 b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (h_step_2799.ne 3)))
  have hh : S.aux_sym_6643 (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (h_step_2799.ne 1) (h_step_2799.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (aux_sym_246 b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.aux_sym_6643 (aux_sym_1755 D b * ((S.δ d (aux_sym_246 b / b 3 ^ 8) - S.δ0 (aux_sym_246 b / b 3 ^ 8) -
      φ * D (aux_sym_246 b / b 3 ^ 8)) / (aux_sym_246 b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, aux_sym_5764]
    calc X * (S.aux_sym_6643 (S.δ d (aux_sym_246 b / b 3 ^ 8) - S.δ0 (aux_sym_246 b / b 3 ^ 8) - φ * D (aux_sym_246 b / b 3 ^ 8)) /
          S.aux_sym_6643 (aux_sym_246 b / b 3 ^ 8)) ≤ X * S.aux_sym_6643 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_step_54353 S.small
  have t2 : S.aux_sym_6643 ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (aux_sym_246 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (aux_sym_246 b / b 3 ^ 8) / (aux_sym_246 b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.aux_sym_6643.map_sub_eq_of_lt_left (x := aux_sym_2142 D (S.δ d) b)
    (y := aux_sym_2142 D (S.δ d) b - aux_sym_2142 D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace AuxNs1389

theorem eq_of_valuation_lem_350 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem eq_of_valuation_lem_33 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_step_21241, map_pow, max_eq_right h.le]
  · have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow, max_eq_left h.le]

theorem eq_of_valuation_derivation_lem_269 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c)
    (hB : aux_sym_5 w c < aux_sym w c ^ 8) (hR : aux_sym_644 D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = aux_sym_4 w c := by
  have hnA := eq_of_valuation_lem_350 w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have h_step_35814 : w (c 0) ≤ aux_sym_4 w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have h_step_24993 : aux_sym_4 w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) h_step_35814).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ aux_sym_4 w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (aux_sym_246 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [aux_sym_5, aux_sym, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have h_step_27275 : w (aux_sym_246 c) < aux_sym_4 w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have h_step_23490 : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold aux_sym_246; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := eq_of_valuation_lem_33 w (c 0) (c 1) h
    rw [← aux_sym_246] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = aux_sym_4 w c := by
      unfold aux_sym_644 at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < aux_sym_4 w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold aux_sym
          rw [← div_self h_step_24993]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have h_step_30052 : aux_sym_4 w (aux_sym_648 c) = aux_sym_4 w c := by
          rw [eq_of_valuation_lem_350, hnA]; simp [aux_sym_648, max_comm]
        unfold aux_sym at hx
        rw [h_step_30052, div_eq_one_iff_eq h_step_24993] at hx
        simpa [aux_sym_648] using hx
    by_contra h3
    have h_step_15635 : w (c 3) < aux_sym_4 w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = aux_sym_4 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have aux_sym_8036 : w (c 2) ≠ w (c 3) := by rw [h2]; exact h_step_15635.ne'
    have := eq_of_valuation_lem_33 w (c 2) (c 3) aux_sym_8036
    rw [← h_step_23490, h23] at this
    exact absurd h_step_27275 (by rw [this]; exact lt_irrefl _)

theorem of_derivation_lem_103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (h_step_15702 : (2 : F) ≠ 0) :
    2 * (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (aux_sym_68 D c 1 0 / c 3 ^ 2) * (aux_sym_68 D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * aux_sym_1755 D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (aux_sym_246 c) (c 3 ^ 8)]
  unfold aux_sym_1755 lam aux_sym_68 aux_sym_246 at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem lt_of_valuation_derivation_lem_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : aux_sym_9970 D c)
    (h2 : w 2 < 1) (hA : (aux_sym_6 D w c * aux_sym_2 D w c) ^ 2 < X ^ 2) (aux_sym_3145 : w (c 0) = w (c 1))
    (h3 : w (c 3) = aux_sym_4 w c) (aux_sym_5764 : w (aux_sym_1755 D c) = X) :
    w 2 * w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8))) < X := by
  have h_step_54353 : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases h_step_15702 : (2 : F) = 0
  · rw [h_step_15702, map_zero, zero_mul]
    exact h_step_54353
  have aux_sym_8036 : aux_sym_6 D w c * aux_sym_2 D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have h_step_23923 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, of_derivation_lem_103 D c hs h_step_15702]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ aux_sym_8036
    have aux_sym_8291 : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have h_step_28134 : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have h_step_41832 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, aux_sym_3145, div_self h_step_23923, one_pow]
    have aux_sym_10327 : w (aux_sym_68 D c 1 0 / c 3 ^ 2) ≤ aux_sym_6 D w c := by
      unfold aux_sym_6
      rw [map_div₀, map_pow, h3, show aux_sym_68 D c 1 0 = -aux_sym_68 D c 0 1 by unfold aux_sym_68; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_step_32287 : w (aux_sym_68 D c 3 1 / c 3 ^ 2) ≤ aux_sym_2 D w c := by
      unfold aux_sym_2
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, h_step_41832, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (aux_sym_68 D c 1 0 / c 3 ^ 2) * w (aux_sym_68 D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * aux_sym_6 D w c * aux_sym_2 D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' aux_sym_8291 h_step_28134) aux_sym_10327) h_step_32287
      _ = aux_sym_6 D w c * aux_sym_2 D w c := by rw [one_mul, one_mul]
  · rw [map_mul, aux_sym_5764, map_pow]
    exact mul_lt_of_lt_one_left h_step_54353 (pow_lt_one' h2 (by norm_num))

theorem le_of_valuation_lem_284 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (u v : F) (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem le_of_valuation_lem_359 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := le_of_valuation_lem_284 w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem le_of_valuation_lem_10 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using le_of_valuation_lem_359 w δ hap
  | succ n ih =>
    have h := le_of_valuation_lem_284 w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem le_of_valuation_lem_278 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : aux_sym_49 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := le_of_valuation_lem_284 w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := le_of_valuation_lem_10 w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := le_of_valuation_lem_284 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := le_of_valuation_lem_359 w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem of_derivation_lem_155 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : aux_sym_9970 D c) (h2 : (2 : F) ≠ 0) :
    aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c =
      aux_sym_1755 D c * (δ (aux_sym_246 c / c 1 ^ 8) / (aux_sym_246 c / c 1 ^ 8) - δ (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) -
        8 * aux_sym_1755 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold aux_sym_2142 symbol aux_sym_1755 lam aux_sym_68 aux_sym_246 aux_sym_648
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem lt_of_valuation_derivation_lem_89 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : aux_sym_9970 D c) (h2 : w 2 < 1) (hap : aux_sym_49 2 w δ) (aux_sym_5764 : w (aux_sym_1755 D c) = X)
    (hT : w 2 * w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8))) < X) :
    w (aux_sym_2142 D δ (aux_sym_648 c) - aux_sym_2142 D δ c) < X := by
  have h_step_54353 : 0 < X := lt_of_le_of_lt zero_le hT
  have h_step_15702 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : aux_sym_1755 D c = 0 := by unfold aux_sym_1755; rw [h0]; simp
    rw [e0, map_zero] at aux_sym_5764
    rw [← aux_sym_5764] at h_step_54353
    exact lt_irrefl _ h_step_54353
  have hx : aux_sym_246 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨aux_sym_9197, aux_sym_2752⟩ := le_of_valuation_lem_278 w δ hap _ _ hx hy
  have e1 : aux_sym_246 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = aux_sym_246 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at aux_sym_9197
  rw [inv_div] at aux_sym_2752
  have h_step_21241 : w 8 ≤ 1 := by
    have aux_sym_8291 : (8 : F) = 2 ^ 3 := by norm_num
    rw [aux_sym_8291, map_pow]
    exact pow_le_one' h2.le 3
  rw [of_derivation_lem_155 D δ c hs h_step_15702]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, aux_sym_5764]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right h_step_54353 h2
  · rw [map_mul]
    have hm : w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)) -
        8 * aux_sym_1755 D c) ≤ max (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)))) (w (8 * aux_sym_1755 D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8)))) (w (8 * aux_sym_1755 D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * aux_sym_1755 D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, aux_sym_5764]
          exact mul_le_of_le_one_left' h_step_21241
        _ < X := mul_lt_of_lt_one_right h_step_54353 h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (aux_sym_246 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (aux_sym_246 c / c 3 ^ 8) / (aux_sym_246 c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem of_derivation_lem_251 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) (d : S.Dir) : aux_sym_49 2 S.aux_sym_6643 (S.δ d) := by
  have hp := fun x => eq_of_derivation_lem_71 S d x
  obtain ⟨aux_sym_1264, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := aux_mono_lem_119 (aux_sym_1264 g h)
    rwa [map_mul, aux_mono_lem_119.map_max, hp, hp, hp, hp] at this
  · have := aux_mono_lem_119 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := aux_mono_lem_119 hpr
    rwa [map_mul, hp, hp] at this

end AuxNs1389


theorem AuxNs1389 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X) :
    ∀ d, ¬ aux_sym_142 D (S.w d) (S.δ d) (aux_sym_425 (algebraMap K F z) i a) X := by
  intro d h_step_55963
  have aux_sym_6672 := ne_of_valuation_derivation_lem_3 aux_sym_5944 hF
  rcases h_step_55963.2 with h | h
  · apply aux_sym_6672.1
    have := congrArg auxDef_7914 h
    rwa [eq_of_derivation_lem_374, map_pow, eq_of_derivation_lem_759] at this
  · have hX : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) (aux_sym_425 (algebraMap K F z) i a)) = X := by
      have := congrArg auxDef_7914 h
      rwa [eq_of_derivation_lem_71, aux_eq_lem_15402 ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have h_step_2799 : aux_sym_9970 D (aux_sym_78 a (algebraMap K F z) (i, s)) := (eq_of_derivation_lem_341 h_step_24630 S a _ hz' hs d (i, s)).1
    have h_step_15702 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have aux_sym_4595 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
    have hA := AuxNs2542 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN
    have hB := alg_hom_lt_of_derivation_lem_16 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN
    have hpos := aux_lem_13786 D S.aux_sym_6643 S.δ0 _ X h2 hA hB.1 hB.2
    have h_step_47722 := AuxNs4820 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos
    have hS0 := alg_hom_eq_of_derivation_lem_39 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hpos h_step_47722
    have hP := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs1389.eq_of_valuation_derivation_lem_269 D S.aux_sym_6643 S.δ0 _ h_step_2799 hB.1 hR
    have hT := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs1389.lt_of_valuation_derivation_lem_9 D S.aux_sym_6643 _ X h_step_2799 aux_sym_4595 hA
      hP.1 hP.2 hS0
    have h_step_18364 : S.aux_sym_6643 (aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [aux_sym_78, aux_sym_389] using hX
      · have hE := aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs1389.lt_of_valuation_derivation_lem_89 D S.aux_sym_6643 (S.δ d) _ X
          h_step_2799 aux_sym_4595 (aux_sym_5167.aux_sym_4461.AuxNs1684.AuxNs1389.of_derivation_lem_251 S d) hS0 hT
        have hb : aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, true)) = aux_sym_425 (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_648]
        rw [hb] at hE
        have := S.aux_sym_6643.map_sub_eq_of_lt_left (x := aux_sym_2142 D (S.δ d) (aux_sym_425 (algebraMap K F z) i a))
          (y := aux_sym_2142 D (S.δ d) (aux_sym_425 (algebraMap K F z) i a) -
            aux_sym_2142 D (S.δ d) (aux_sym_78 a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := eq_of_derivation_lem_29 S d _ X h_step_2799 h_step_15702 hS0 hT h_step_18364
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem aux_sym_4162 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    aux_sym_6360 γ ≤ aux_sym_6360 γ' := by
  have e : γ ≤ γ' ↔ toLex (aux_sym_6360 γ, -aux_sym_9748 γ) ≤ toLex (aux_sym_6360 γ', -aux_sym_9748 γ') := by
    conv_lhs => rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem aux_lt_lem_858 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (aux_sym_4162 h' h h1) (not_le.mpr hl)

theorem aux_eq_zero_lem_973 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [aux_sym_6360, aux_sym_9748] <;> rfl

theorem aux_eq_lem_4947 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), aux_sym_9748 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [aux_sym_9748]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem aux_eq_lem_6016 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simp [aux_eq_zero_lem_973.2]
  | succ n ih =>
    rw [pow_succ, aux_eq_lem_4947 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem aux_eq_lem_13161 {x : Γ} (hx : x ≠ 0) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  have h := aux_eq_lem_4947 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, aux_eq_zero_lem_973.2] at h
  linarith

theorem lt_of_derivation_lem_46 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : aux_sym_348 2 K F D) {g : F} (hg : S.aux_sym_6643 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases aux_sym_6713 : g = 0
  · rw [aux_sym_6713, map_zero]; exact zero_lt_one
  have h0 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_6713
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_6713
  have hl : aux_sym_6360 (S.aux_sym_6643 g) < aux_sym_6360 1 := by
    rcases (aux_sym_4162 h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (aux_sym_5763 h0 one_ne_zero h (by rw [S.aux_sym_4058, aux_eq_zero_lem_973.2])) hg.ne
  exact aux_lt_lem_858 hd one_ne_zero (by rw [S.size]; exact hl)

theorem lt_of_valuation_lem_23 {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem eq_of_valuation_lem_137 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h_step_21241, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_step_21241, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem eq_of_valuation_lem_126 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    aux_sym_4 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold aux_sym_4
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem iff_of_valuation_lem_29 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    aux_sym_5 w c ≤ w 4 * aux_sym w c ^ 8 ↔ w (aux_sym_246 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < aux_sym_4 w c ^ 8 := by
    rw [eq_of_valuation_lem_126]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold aux_sym_5 aux_sym
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem eq_of_valuation_lem_22 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (aux_sym_246 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply eq_of_valuation_lem_137 w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (aux_sym_246 c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem eq_of_valuation_lem_464 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem eq_of_valuation_derivation_lem_327 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ aux_sym_4 w b' = aux_sym_4 w b ∧ aux_sym_2 D w b' = aux_sym_2 D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have aux_sym_7039 : ∀ i j, w (aux_sym_68 D b' i j) = w (aux_sym_68 D b (σ i) (σ j)) := by
    intro i j
    have e : aux_sym_68 D b' i j = u i * u j * aux_sym_68 D b (σ i) (σ j) := by
      simp only [aux_sym_68, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : aux_sym_4 w b' = aux_sym_4 w b := by
    unfold aux_sym_4
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold aux_sym_2
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (aux_sym_7039 q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (aux_sym_68 D b q.1 q.2) = w (aux_sym_68 D b' (τ q.1) (τ q.2)) := by rw [aux_sym_7039, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem aux_eq_lem_2867 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, aux_sym_78 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [aux_sym_78, aux_sym_389, aux_sym_425, aux_sym_648]⟩

theorem eq_of_valuation_derivation_lem_245 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (aux_sym_78 a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (aux_sym_78 a ζ q k')) ∧
      aux_sym_4 w (aux_sym_78 a ζ q) = aux_sym_4 w a ∧ aux_sym_2 D w (aux_sym_78 a ζ q) = aux_sym_2 D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := aux_eq_lem_2867 ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨eq_of_valuation_lem_464 w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := eq_of_valuation_derivation_lem_327 D w a (aux_sym_78 a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem eq_of_valuation_derivation_lem_197 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 w (aux_sym_648 b) = aux_sym_4 w b ∧ aux_sym_2 D w (aux_sym_648 b) = aux_sym_2 D w b ∧ aux_sym_43 w (aux_sym_648 b) = aux_sym_43 w b ∧
      aux_sym w (aux_sym_648 b) = max (w (b 2)) (w (b 3)) / aux_sym_4 w b := by
  obtain ⟨-, h2, h3⟩ := eq_of_valuation_derivation_lem_327 D w b (aux_sym_648 b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [aux_sym_648])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / aux_sym_4 w (aux_sym_648 b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / aux_sym_4 w (aux_sym_648 b) = _
    rw [h2]

theorem eq_of_valuation_derivation_lem_177 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    aux_sym_43 w (aux_sym_389 s b) = aux_sym_43 w b := by
  cases s
  · rfl
  · exact (eq_of_valuation_derivation_lem_197 D w b).2.2.1

theorem aux_eq_lem_460 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : aux_sym_78 a ζ (i, s') = aux_sym_648 (aux_sym_78 a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem le_of_valuation_derivation_lem_290 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : aux_sym_246 c ≠ 0)
    (aux_sym_7039 : aux_sym_68 D c 3 1 ≠ 0) (aux_sym_3145 : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (aux_sym_246 c) ≤ w 4 * w (c 1) ^ 8) :
    aux_sym_4 w c = w (c 3) ∧ aux_sym w c = w (c 1) / w (c 3) ∧ aux_sym_43 w c = w (c 1) / w (c 3) ∧
      w (aux_sym_1755 D c) ^ 2 ≤ aux_sym_7 D w c ∧ (w (aux_sym_1755 D c) ^ 2 = aux_sym_7 D w c →
        w (aux_sym_1755 D c) = w 2 * (aux_sym_2 D w c * aux_sym w c) ^ 2 * (w (aux_sym_246 c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (aux_sym_246 c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (aux_sym_68 D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr aux_sym_7039
  have hw1 := hw 1
  have h_step_26305 := hw 3
  have hnA : aux_sym_4 w c = w (c 3) := by
    rw [eq_of_valuation_lem_126, aux_sym_3145, h23, max_self, max_self, max_eq_right h13]
  have hem : aux_sym w c = w (c 1) / w (c 3) := by unfold aux_sym; rw [hnA, aux_sym_3145, max_self]
  have aux_sym_9897 : aux_sym_43 w c = w (c 1) / w (c 3) := by
    unfold aux_sym_43; rw [hnA, aux_sym_3145, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : aux_sym_5 w c = w (aux_sym_246 c) / w (c 3) ^ 8 := by unfold aux_sym_5; rw [hnA]
  have h_step_25092 : 0 < w (c 3) := zero_lt_iff.mpr h_step_26305
  have hP : w (aux_sym_68 D c 3 1) / w (c 3) ^ 2 ≤ aux_sym_2 D w c := by
    unfold aux_sym_2; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos h_step_25092 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (aux_sym_5 w c) (w 4 * aux_sym w c ^ 8) = w 4 * aux_sym w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos h_step_25092 8)).mpr hh
  have h_step_3163 : aux_sym_7 D w c = (w 2 * (aux_sym_2 D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (aux_sym_246 c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold aux_sym_7; rw [hmax, hnb, hem, h4]; field_simp
  have aux_sym_5764 : w (aux_sym_1755 D c) = w 2 * (w (aux_sym_68 D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (aux_sym_246 c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold aux_sym_1755 lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, aux_sym_9897, ?_, ?_⟩
  · rw [aux_sym_5764, h_step_3163]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans h_step_3163)


theorem alg_hom_le_of_derivation_lem_26 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) (h_step_47722 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.aux_sym_6643 (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X) ∧
      (aux_sym (S.w d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X))
    (hM : ¬ AuxNs3684 S a)
    (h_step_26114 : ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ aux_sym_9748 (aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := aux_sym_78 a ζ (i, s) with h_step_47321
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have h_step_41701 : S.aux_sym_6643 2 < 1 := by exact_mod_cast S.small
  have h_step_2799 : aux_sym_9970 D c := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a ζ h_step_41701 S.aux_sym_1668 hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := h_step_2799.ne
  have hbe : aux_sym_246 c ≠ 0 := sub_ne_zero.mpr h_step_2799.off.1
  have aux_sym_7039 : aux_sym_68 D c 3 1 ≠ 0 := h_step_2799.aux_sym_8187 3 1 (by decide)
  have h_step_15702 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have h_step_44790 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_step_41068 : aux_sym_246 c = c 2 ^ 8 - c 3 ^ 8 := by unfold aux_sym_246; linear_combination h_step_2799.eq
  have h_step_27275 : aux_sym_246 (aux_sym_648 c) = aux_sym_246 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -h_step_2799.eq
  have h_step_54353 : X ≠ 0 := ht.1.1
  have h_step_51372 : aux_sym_9748 X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (aux_sym_1755 D c) = X := by
    have aux_sym_8036 : aux_sym_1755 D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact h_step_54353 hS0.symm
    have hnd : ∀ d, S.w d (aux_sym_1755 D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr aux_sym_8036
    have hlg : ∀ d, aux_sym_6360 (S.w d (aux_sym_1755 D c)) = aux_sym_6360 X := fun d => by rw [S.size, hS0]
    have aux_sym_1338 : ∀ d, 0 ≤ aux_sym_9748 (S.w d (aux_sym_1755 D c)) := fun d => by
      have h := (aux_sym_85 (hnd d) h_step_54353 (hlg d)).mp (hreg d).1
      rwa [h_step_51372] at h
    intro d
    exact aux_sym_5763 (hnd d) h_step_54353 (hlg d) (by rw [eq_zero_of_derivation_lem_114 S _ aux_sym_1338 d, h_step_51372])
  have h_step_212 : ∀ w : Valuation F Γ,
      w (aux_sym_246 c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (aux_sym_246 c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr h_step_44790) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have h_step_31637 : S.aux_sym_6643 4 < 1 := lt_of_valuation_lem_23 S.aux_sym_6643 h_step_41701
  have aux_sym_6653 : S.aux_sym_6643 (aux_sym_246 c) ≤ S.aux_sym_6643 4 * max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) ^ 8 :=
    (iff_of_valuation_lem_29 S.aux_sym_6643 c hc0).mp h_step_47722
  have h_step_8566 : S.aux_sym_6643 (c 0) = S.aux_sym_6643 (c 1) := eq_of_valuation_lem_22 S.aux_sym_6643 c hc0 h_step_31637 aux_sym_6653
  have h_step_33069 : S.aux_sym_6643 (aux_sym_246 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [h_step_212]; rw [h_step_8566, max_self] at aux_sym_6653; exact aux_sym_6653
  have h_step_29335 := eq_of_valuation_lem_126 S.aux_sym_6643 c
  have aux_sym_7333 : 0 < max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have h_step_31542 : S.aux_sym_6643 (aux_sym_246 c) < max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) ^ 8 := by
    refine aux_sym_6653.trans_lt ?_
    calc S.aux_sym_6643 4 * max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) ^ 8
        < 1 * max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) ^ 8 := mul_lt_mul_of_pos_right h_step_31637 (pow_pos aux_sym_7333 8)
      _ = _ := one_mul _
  have aux_sym_2568 : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < aux_sym_4 S.aux_sym_6643 c
    · rw [h_step_29335] at hA
      have hlt : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) < max (S.aux_sym_6643 (c 2)) (S.aux_sym_6643 (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have h_step_23490 : S.aux_sym_6643 (c 2) = S.aux_sym_6643 (c 3) := eq_of_valuation_lem_137 S.aux_sym_6643 (c 2) (c 3) (by
        rw [← h_step_41068]; exact h_step_31542.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [h_step_23490, max_self] at hlt
      have h_step_25092 : 0 < S.aux_sym_6643 (c 3) := lt_of_le_of_lt zero_le' hlt
      have aux_sym_6612 : S.aux_sym_6643 (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_step_25092]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.aux_sym_6643 (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ h_step_25092]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have h_step_37123 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := lt_of_derivation_lem_46 S aux_sym_6612 d
      have d1 := lt_of_derivation_lem_46 S r1 d
      rw [map_div₀, div_lt_one₀ h_step_37123] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← h_step_41068]
        calc S.w d (aux_sym_246 c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨eq_of_valuation_lem_137 (S.w d) _ _ hb, d1.le, d0.le⟩
    · have h_step_10671 : max (S.aux_sym_6643 (c 0)) (S.aux_sym_6643 (c 1)) = aux_sym_4 S.aux_sym_6643 c :=
        le_antisymm (by rw [h_step_29335]; exact le_max_left _ _) (not_lt.mp hA)
      have h_step_24993 : 0 < aux_sym_4 S.aux_sym_6643 c := h_step_10671 ▸ aux_sym_7333
      have h_step_15944 : ¬ aux_sym S.aux_sym_6643 c < 1 := by unfold aux_sym; rw [div_lt_one₀ h_step_24993]; exact hA
      have h_step_30107 := hR
      unfold aux_sym_644 at h_step_30107
      rw [if_neg h_step_15944] at h_step_30107
      have hac := h_step_30107.1
      rw [(eq_of_valuation_derivation_lem_197 D S.aux_sym_6643 c).2.2.2, div_eq_one_iff_eq h_step_24993.ne'] at hac
      have h_step_23490 : S.aux_sym_6643 (c 2) = S.aux_sym_6643 (c 3) := eq_of_valuation_lem_137 S.aux_sym_6643 (c 2) (c 3) (by
        rw [← h_step_41068, hac, ← h_step_10671]; exact h_step_31542)
      have h_step_49509 : ∀ k, S.aux_sym_6643 (c k) = aux_sym_4 S.aux_sym_6643 c := by
        intro k
        rw [h_step_8566, max_self] at h_step_10671
        rw [h_step_23490, max_self] at hac
        fin_cases k
        · exact h_step_8566.trans h_step_10671
        · exact h_step_10671
        · exact h_step_23490.trans hac
        · exact hac
      obtain ⟨-, aux_sym_3543, h_step_3190, -⟩ := eq_of_valuation_derivation_lem_245 D S.aux_sym_6643 a hz' hDz (i, s)
      rw [← h_step_47321] at aux_sym_3543 h_step_3190
      have ha : ∀ k, S.aux_sym_6643 (a k) = aux_sym_4 S.aux_sym_6643 a := by
        intro k; obtain ⟨k', hk'⟩ := aux_sym_3543 k; rw [hk', h_step_49509, h_step_3190]
      have h_step_13865 := hM
      unfold AuxNs3684 at h_step_13865
      push_neg at h_step_13865
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := h_step_13865 0 j (ha 0)
        have ha0 : S.aux_sym_6643 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.aux_sym_6643 (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have aux_sym_6640 : S.aux_sym_6643 (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have aux_sym_5302 : S.w d (algebraMap K F k) = 1 := by rw [alg_hom_eq_lem_94 S d k, aux_sym_6640]
        have hd := lt_of_derivation_lem_46 S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← aux_sym_5302]; exact Valuation.map_eq_of_sub_lt _ (by rw [aux_sym_5302]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := eq_of_valuation_derivation_lem_245 D (S.w d) a hz' hDz (i, s)
      rw [← h_step_47321] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have h_step_7688 : ∀ d, S.w d (aux_sym_246 c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ aux_sym_7 D (S.w d) c ∧ aux_sym_7 D (S.w d) c ≤ aux_sym_5675 D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = aux_sym_7 D (S.w d) c → X = S.w d 2 * (aux_sym_2 D (S.w d) c * aux_sym (S.w d) c) ^ 2 *
        (S.w d (aux_sym_246 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      aux_sym_43 (S.w d) c = aux_sym (S.w d) c := by
    intro d hle
    obtain ⟨h_step_49662, f1, aux_sym_1305⟩ := aux_sym_2568 d
    have hb := (h_step_212 (S.w d)).mp hle
    have h_step_6280 := lt_of_valuation_lem_23 (S.w d) (lt_of_derivation_lem_26 S d)
    have aux_sym_5877 : S.w d (c 0) = S.w d (c 1) := eq_of_valuation_lem_22 (S.w d) c hc0 h_step_6280
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, aux_sym_9897, h_step_22545, heq2⟩ :=
      le_of_valuation_derivation_lem_290 D (S.w d) c hc0 h_step_15702 hbe aux_sym_7039 aux_sym_5877 h_step_49662 f1 hb
    rw [hE d] at h_step_22545 heq2
    refine ⟨h_step_22545, ?_, heq2, by rw [aux_sym_9897, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', aux_sym_644 D (S.w d) (S.δ d) (aux_sym_78 a ζ (i, s')) :=
      ((h_step_46992 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((eq_of_derivation_lem_341 h_step_24630 S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : aux_sym_7 D (S.w d) (aux_sym_78 a ζ (i, s')) ≤ aux_sym_5675 D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold aux_sym_2658; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [aux_eq_lem_460 a ζ i s s' hss, ← h_step_47321] at hR' hz2
      obtain ⟨hA', h_step_20194, -, h_step_7172⟩ := eq_of_valuation_derivation_lem_197 D (S.w d) c
      have h_step_15944 : aux_sym (S.w d) (aux_sym_648 c) = 1 := by
        rw [h_step_7172, hnA, h_step_49662, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold aux_sym_644 at hR'
      rw [if_neg (by rw [h_step_15944]; exact lt_irrefl 1)] at hR'
      have hcc : aux_sym_648 (aux_sym_648 c) = c := by funext k; fin_cases k <;> rfl
      have h_step_50585 : aux_sym (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : aux_sym_7 D (S.w d) (aux_sym_648 c) = aux_sym_7 D (S.w d) c := by
        unfold aux_sym_7 aux_sym_5; rw [h_step_20194, hA', h_step_27275, h_step_15944, h_step_50585]
      rw [hp] at hz2; exact hz2
  have aux_sym_8036 : aux_sym_246 c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero h_step_44790 (pow_ne_zero _ (hc0 1)))
  have aux_sym_3246 : ∀ d, S.w d (aux_sym_246 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases h_step_33069.lt_or_eq with hlt | heq
    · exact fun d => (lt_of_derivation_lem_46 S hlt d).le
    · have hnd : ∀ d, S.w d (aux_sym_246 c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr aux_sym_8036
      have h_step_41092 : S.aux_sym_6643 (aux_sym_246 c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr aux_sym_8036
      have aux_sym_1338 : ∀ d, aux_sym_9748 (S.w d (aux_sym_246 c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (aux_sym_246 c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (aux_sym_85 (hnd d) h_step_41092 (S.size d _)).mpr (by rw [S.aux_sym_4058]; exact hpos.le)
        obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := h_step_7688 d hle
        have hx : aux_sym_5675 D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := aux_sym_838 (le_antisymm p1 (p2.trans hx.le))
        have hT := h_step_26114 d hx
        obtain ⟨-, -, -, h_step_10010⟩ := eq_of_valuation_derivation_lem_245 D (S.w d) a hz' hDz (i, s)
        rw [← h_step_47321] at h_step_10010
        have h_step_38454 : aux_sym_43 (S.w d) (aux_sym_425 ζ i a) = aux_sym_43 (S.w d) c :=
          (eq_of_valuation_derivation_lem_177 D (S.w d) (aux_sym_425 ζ i a) s).symm
        rw [h_step_38454, ← h_step_10010, aux_sym_2364, mul_comm] at hT
        have h_step_55589 : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have h_step_16362 : S.w d (aux_sym_246 c / (4 * c 1 ^ 8)) =
            S.w d (aux_sym_246 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, h_step_55589]
        rw [← h_step_16362] at hY
        have hX' := h_step_54353
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have aux_sym_5848 := left_ne_zero_of_mul hA1
        have h_step_55908 := right_ne_zero_of_mul hA1
        have h_step_45233 : aux_sym_2 D (S.w d) c * aux_sym (S.w d) c ≠ 0 := fun h0 => h_step_55908 (by rw [h0]; simp)
        have e := congrArg aux_sym_9748 hY
        rw [aux_eq_lem_4947 hA1 hW, aux_eq_lem_4947 aux_sym_5848 h_step_55908,
          aux_eq_lem_6016 h_step_45233] at e
        have aux_sym_6212 : aux_sym_9748 (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have h_step_18726 : ∀ d, aux_sym_9748 (S.w d (aux_sym_246 c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := eq_zero_of_derivation_lem_114 S (aux_sym_246 c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, aux_eq_lem_13161 (hnd d)]; linarith [aux_sym_1338 d])
        intro d
        have h := hinv d
        rw [map_inv₀, aux_eq_lem_13161 (hnd d)] at h
        linarith
      intro d
      exact (aux_sym_5763 (hnd d) h_step_41092 (S.size d _) (by rw [h_step_18726 d, S.aux_sym_4058])).trans_le h_step_33069
  intro d
  obtain ⟨p1, p2, -⟩ := h_step_7688 d (aux_sym_3246 d)
  exact p1.trans p2

def auxDef_9633 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def auxDef_382 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative auxDef_9633)

theorem aux_eq_lem_11349 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    auxDef_382 (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem aux_mono_lem_85 : Monotone auxDef_382 := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [aux_eq_lem_11349, aux_eq_lem_11349, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem aux_eq_lem_6307 (γ : Γ) : aux_sym_6360 (auxDef_382 γ) = aux_sym_6360 γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [aux_eq_lem_11349]
  simp [aux_sym_6360]

theorem aux_eq_lem_13637 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ = aux_sym_6360 γ') :
    auxDef_382 γ = auxDef_382 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [aux_sym_6360, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [aux_eq_lem_11349, aux_eq_lem_11349, hl]

theorem aux_lt_lem_997 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : aux_sym_6360 γ < aux_sym_6360 γ') :
    γ < γ' := by
  rw [aux_eq_lem_2280 h, aux_eq_lem_2280 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem aux_eq_zero_lem_696 : aux_sym_6360 (1 : Γ) = 0 ∧ aux_sym_9748 (1 : Γ) = 0 := by
  constructor <;> simp [aux_sym_6360, aux_sym_9748] <;> rfl

theorem eq_of_valuation_lem_311 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 (v.map auxDef_382 aux_mono_lem_85) b = auxDef_382 (aux_sym_4 v b) := by
  unfold aux_sym_4
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ aux_mono_lem_85 (map_zero _)]
  rfl

theorem eq_of_valuation_lem_351 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_43 (v.map auxDef_382 aux_mono_lem_85) b = auxDef_382 (aux_sym_43 v b) := by
  unfold aux_sym_43
  rw [map_div₀, aux_mono_lem_85.map_min, aux_mono_lem_85.map_max,
    aux_mono_lem_85.map_max, eq_of_valuation_lem_311]
  rfl

theorem eq_of_valuation_derivation_lem_305 {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_2 D (v.map auxDef_382 aux_mono_lem_85) b = auxDef_382 (aux_sym_2 D v b) := by
  unfold aux_sym_2
  rw [map_div₀, map_pow, eq_of_valuation_lem_311,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ aux_mono_lem_85 (map_zero _)]
  rfl

theorem of_derivation_lem_238 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (d : S.Dir) :
    (S.w d).map auxDef_382 aux_mono_lem_85 =
      S.aux_sym_6643.map auxDef_382 aux_mono_lem_85 := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact aux_eq_lem_13637 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem lt_of_derivation_lem_144 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : aux_sym_348 p K F D) (d : S.Dir) (x : F) (h : S.aux_sym_6643 x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.aux_sym_6643 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : aux_sym_6360 (S.aux_sym_6643 x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := aux_lt_lem_997 one_ne_zero h0 (aux_eq_zero_lem_696.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (aux_sym_85 one_ne_zero h0 (aux_eq_zero_lem_696.1.trans hc)).mpr
        (by rw [S.aux_sym_4058, aux_eq_zero_lem_696.2])
      exact absurd h (not_lt.mpr this)
  exact aux_lt_lem_997 hd one_ne_zero
    (by rw [S.size, aux_eq_zero_lem_696.1]; exact hl)

theorem eq_of_valuation_lem_170 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h_step_21241 : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h_step_21241 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_step_21241 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem eq_of_valuation_lem_6 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_4 v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold aux_sym_4
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem eq_of_valuation_lem_7 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : aux_sym_4 v (aux_sym_425 ζ i a) = aux_sym_4 v a := by
  have hu := eq_of_valuation_lem_170 v ζ hz
  rw [eq_of_valuation_lem_6, eq_of_valuation_lem_6]
  fin_cases i <;> simp [aux_sym_425, hu] <;> simp only [max_comm, max_left_comm]

theorem eq_of_valuation_lem_424 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    aux_sym_43 v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / aux_sym_4 v b ^ 2 := by
  unfold aux_sym_43
  rw [eq_of_valuation_lem_6]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem alg_hom_eq_zero_of_derivation_lem_7 (aux_sym_9300 : AuxNs297) (h_step_24630 : Choice) (h_step_46992 : auxDef_34) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : aux_sym_348 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : aux_sym_9970 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (aux_sym_5944 : auxDef_71 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X)
    (hF : ¬ aux_sym_142 D S.aux_sym_6643 S.δ0 (aux_sym_425 (algebraMap K F z) i a) X) (s : Bool)
    (hR : aux_sym_644 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)))
    (h2 : aux_sym_2658 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : auxDef_5415 D S.aux_sym_6643 S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 2 * X)
    (hA : (aux_sym_6 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) * aux_sym_2 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) < aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.aux_sym_6643 (aux_sym_2142 D S.δ0 (aux_sym_78 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : aux_sym_7 D S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) = X ^ 2) (h_step_47722 : aux_sym_5 S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ≤ S.aux_sym_6643 4 * aux_sym S.aux_sym_6643 (aux_sym_78 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.aux_sym_6643 (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (aux_sym_1755 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) ≤ S.aux_sym_6643 2 * X ∧
      (aux_sym (S.w d) (aux_sym_78 a (algebraMap K F z) (i, s)) < 1 → S.w d (derivationDef_55 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X) ∧
      (aux_sym (S.w d) (aux_sym_648 (aux_sym_78 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (derivationDef_66 D (aux_sym_78 a (algebraMap K F z) (i, s))) < S.aux_sym_6643 2 * X))
    (hM : ¬ AuxNs3684 S a)
    (h_step_26114 : ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ aux_sym_9748 (aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D (S.w d) a))
    (hx : ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, aux_sym_9748 (aux_sym_43 (S.w d) (aux_sym_425 (algebraMap K F z) i a) * aux_sym_2 D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := aux_sym_425 (algebraMap K F z) i a with h_step_48490
  have aux_sym_8090 : aux_sym_9970 D b := by
    have := (h_step_24630 K F D S.aux_sym_6643 S.δ0 a (algebraMap K F z) S.small S.aux_sym_1668 hz' hs (i, false)).1
    simpa [aux_sym_78, aux_sym_389] using this
  have hnA : ∀ v : Valuation F Γ, aux_sym_4 v b = aux_sym_4 v a := fun v =>
    eq_of_valuation_lem_7 v _ hz' i a
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.aux_sym_6643 (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.aux_sym_6643 (b j) = max (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.aux_sym_6643 (b 0)) (S.aux_sym_6643 (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, aux_sym_6142, hk⟩ : ∃ k, S.aux_sym_6643 (b k) = max (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.aux_sym_6643 (b 2)) (S.aux_sym_6643 (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have h_step_33150 : ∀ d, aux_sym_4 (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have aux_sym_8036 : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.aux_sym_6643 (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, aux_sym_8999.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.aux_sym_6643 (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr aux_sym_8036)),
        ← aux_sym_8999]
      exact Finset.le_sup (f := fun k => S.aux_sym_6643 (a k)) (Finset.mem_univ l)
    have h_step_18868 : S.aux_sym_6643 (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have h_step_33282 : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (lt_of_derivation_lem_144 S d _ hκ).le (by rw [alg_hom_eq_lem_94 S d κ]; exact h_step_18868))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ aux_sym_8036).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' h_step_33282
  have aux_sym_1930 : aux_sym_4 S.aux_sym_6643 a = S.aux_sym_6643 (a i0) := aux_sym_8999
  have h_step_4970 : aux_sym_68 D a q.1 q.2 ≠ 0 := by
    have h1 : S.aux_sym_6643 (aux_sym_68 D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.aux_sym_8187 0 1 (by decide))
    have h2 : S.aux_sym_6643 (aux_sym_68 D a 0 1) ≤ S.aux_sym_6643 (aux_sym_68 D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * aux_sym_68 D a q.1 q.2 / a i0 ^ 4 with h_step_45057
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (aux_sym_8090.ne j) (aux_sym_8090.ne k)) h_step_4970) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, aux_sym_4 v a = v (a i0) →
      aux_sym_43 v b * aux_sym_2 D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v aux_sym_6589
    rw [eq_of_valuation_lem_424, aux_sym_2, hnA, aux_sym_6589, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (aux_sym_68 D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [h_step_45057, map_div₀, map_mul, map_pow]
  have hg0 : S.aux_sym_6643 g = aux_sym_43 S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 a := by
    rw [hP S.aux_sym_6643 aux_sym_1930, hg, hj0, aux_sym_6142, hq]
  have hgd : ∀ d, S.w d g ≤ aux_sym_43 (S.w d) b * aux_sym_2 D (S.w d) a := by
    intro d
    rw [hP (S.w d) (h_step_33150 d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, aux_sym_6360 (aux_sym_43 (S.w d) b * aux_sym_2 D (S.w d) a) = aux_sym_6360 (S.w d g) := by
    intro d
    have hfl : auxDef_382 (aux_sym_43 (S.w d) b * aux_sym_2 D (S.w d) a) =
        auxDef_382 (aux_sym_43 S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 a) := by
      rw [map_mul, map_mul, ← eq_of_valuation_lem_351, ← eq_of_valuation_lem_351, ← eq_of_valuation_derivation_lem_305,
        ← eq_of_valuation_derivation_lem_305, of_derivation_lem_238]
    calc aux_sym_6360 (aux_sym_43 (S.w d) b * aux_sym_2 D (S.w d) a)
        = aux_sym_6360 (auxDef_382 (aux_sym_43 (S.w d) b * aux_sym_2 D (S.w d) a)) := (aux_eq_lem_6307 _).symm
      _ = aux_sym_6360 (auxDef_382 (aux_sym_43 S.aux_sym_6643 b * aux_sym_2 D S.aux_sym_6643 a)) := by rw [hfl]
      _ = aux_sym_6360 (S.aux_sym_6643 g) := by rw [aux_eq_lem_6307, hg0]
      _ = aux_sym_6360 (S.w d g) := (S.size d g).symm
  have aux_sym_1338 : ∀ d, aux_sym_9748 (aux_sym_43 (S.w d) b * aux_sym_2 D (S.w d) a) ≤ aux_sym_9748 (S.w d g) := by
    intro d
    have h_step_17737 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have h_step_28935 : aux_sym_43 (S.w d) b * aux_sym_2 D (S.w d) a ≠ 0 := fun h =>
      h_step_17737 (le_antisymm (h ▸ hgd d) zero_le)
    exact (aux_sym_85 h_step_17737 h_step_28935 (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ aux_sym_9748 (S.w d g) := fun d => le_trans (h_step_26114 d (hx d)) (aux_sym_1338 d)
  intro d
  exact le_antisymm (eq_zero_of_derivation_lem_114 S g hnn d ▸ aux_sym_1338 d) (h_step_26114 d (hx d))

end AuxNs1684

theorem AuxNs1684 : AuxStruct28 auxDef_1867 := by
  intro aux_sym_9300 h_step_24630 h_step_46992 K F _ _ _ _ _ D S a z X hz hs ht i aux_sym_5944 hF
  obtain ⟨s, hR, h2, hN⟩ := id aux_sym_5944
  have hA := AuxNs1684.AuxNs2542 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN
  have hB := AuxNs1684.alg_hom_lt_of_derivation_lem_16 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN
  have hpos := AuxNs1684.aux_lem_13786 D S.aux_sym_6643 S.δ0 _ X h2 hA hB.1 hB.2
  have h_step_47722 := AuxNs1684.AuxNs4820 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos
  have hS0 := AuxNs1684.alg_hom_eq_of_derivation_lem_39 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hpos h_step_47722
  have hreg := (lt_or_eq_of_le h_step_47722).elim
    (fun hlt => AuxNs1684.alg_hom_le_of_derivation_lem aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos h_step_47722 hS0 hlt)
    (fun heq => AuxNs1684.AuxNs3960 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos h_step_47722 hS0 heq)
  have hM := AuxNs1684.of_derivation_alg_hom_lem_6 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos h_step_47722 hS0 hreg
  refine ⟨hM, AuxNs1684.AuxNs1389 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN, fun h_step_26114 => ?_⟩
  have hx : ∀ d, aux_sym_5675 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (AuxNs1684.alg_hom_le_of_derivation_lem_26 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos h_step_47722 hS0 hreg hM h_step_26114 d)
  exact fun d => ⟨hx d,
    AuxNs1684.alg_hom_eq_zero_of_derivation_lem_7 aux_sym_9300 h_step_24630 h_step_46992 D S a z X hz hs ht i aux_sym_5944 hF s hR h2 hN hA hB hpos h_step_47722 hS0 hreg hM h_step_26114 hx d⟩

end aux_sym_5167.aux_sym_4461
