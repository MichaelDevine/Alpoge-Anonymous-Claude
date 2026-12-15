module
public import Proofs.CoreArithmetic.ArtinGaloisNs2200ArtinGaloisLt
public import Proofs.CombinatoricsGraph.ArtinGaloisNs2200ComplexAnalyticLt
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs3010

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs480
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.CoreArithmeticNs3528 AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2200 ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328}
  {c : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {p₀ : CoreArithmeticNs226 L} {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)}

namespace ArtinGaloisNs1620

variable (G) in
theorem log_le_lem_10 : 0 < G.S * G.u * G.B₀ * G.PolynomialRingsNs134 :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.core_arithmetic_lt_lem_826)
    (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem log_card_le_lem_228 : 0 ≤ Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) :=
  Real.log_nonneg (Nat.one_le_cast.mpr (log_le_lem_10 G))

variable (w) in
theorem card_le_lem_8 : (1 : ℝ) ≤ Fintype.card w.D :=
  Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty)

theorem log_le_lem_212 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {t : ℝ}
    (ht : t ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    t * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) ≤ sc.T :=
  (mul_le_mul_of_nonneg_right ht (log_card_le_lem_228 G)).trans hF.size_le

theorem exp_le_of_log_prime_lem (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {m : ℕ}
    (hm : (m : ℝ) ≤ ((G.n : ℝ) + 2) * Fintype.card w.D) :
    (((G.S * G.u * G.B₀ * G.PolynomialRingsNs134) ^ m : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hP : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) := by exact_mod_cast log_le_lem_10 G
  rw [Nat.cast_pow, ← Real.exp_log hP, ← Real.exp_nat_mul, Real.exp_le_exp]
  exact log_le_lem_212 hF hm

theorem log_card_le_lem_114 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {x : ℕ} (hx : 0 < x)
    (hxP : x ≤ G.S * G.u * G.B₀ * G.PolynomialRingsNs134) : (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T :=
  calc (Fintype.card w.D : ℝ) * Real.log x
      ≤ (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxP))
          (Nat.cast_nonneg _)
    _ ≤ sc.T := log_le_lem_212 hF (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by linarith [(G.n.cast_nonneg : (0 : ℝ) ≤ G.n)]))

theorem log_le_lem_1452 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {h : ℝ} (h0 : 0 ≤ h)
    (hh : 1 + h ≤ ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ)) : Real.log (1 + h) ≤ sc.T :=
  calc Real.log (1 + h) ≤ Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) := Real.log_le_log (by linarith) hh
    _ = 1 * Real.log ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) := (one_mul _).symm
    _ ≤ sc.T := log_le_lem_212 hF (by
        nlinarith [card_le_lem_8 w, mul_nonneg (G.n.cast_nonneg : (0 : ℝ) ≤ G.n)
          (zero_le_one.trans (card_le_lem_8 w))])

variable (G) in
theorem artin_galois_le_lem_1414 : G.PolynomialRingsNs134 ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 ^ 4 * G.val_fld_1494 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ G.law.one_le) G.prop_fld_2388
  have h3 : (G.PolynomialRingsNs134 : ℝ) ≤ w.artinGaloisDef_1328 ^ 4 * G.val_fld_1494 * (G.PolynomialRingsNs134 : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  exact_mod_cast h3.trans G.prop_fld_1816

variable (G) in
theorem card_exists_lem_106 (a : ℕ) : G.B₀ ≤ G.CoreArithmeticNs3984 a :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem artin_galois_le_lem_1514 (m : ℕ) : G.B₀ ≤ G.M m :=
  le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ G.q₀.2.pos)

variable (G) in
theorem artin_galois_le_lem_662 (a : ℕ) : G.CoreArithmeticNs3984 a ≤ G.S * G.u * G.B₀ * G.PolynomialRingsNs134 := by
  have hq := G.q₀.2.pos
  have h2 : 2 * G.e * (G.n - a - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
  calc G.CoreArithmeticNs3984 a ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n + G.e) * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    _ = G.S * G.u * G.B₀ := by rw [pow_add]
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem artin_galois_le_lem_3440 (m : ℕ) : G.M m ≤ G.S * G.u * G.B₀ * G.PolynomialRingsNs134 := by
  have hq := G.q₀.2.pos
  calc G.M m ≤ G.S * G.B₀ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ G.S * G.u * G.B₀ :=
        Nat.mul_le_mul_right _ (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hq))
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem artin_galois_le_lem_3336 : G.PolynomialRingsNs134 ≤ G.S * G.u * G.B₀ * G.PolynomialRingsNs134 :=
  le_mul_of_one_le_left (Nat.zero_le _)
    (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.core_arithmetic_lt_lem_826)

variable (G) in
theorem artin_galois_le_lem_124 : G.u ≤ G.s := Nat.pow_le_pow_right G.q₀.2.pos (by omega)

variable (G) in
theorem artin_galois_le_lem_2316 (hn : 0 < G.n) : 1 + G.s ≤ G.S * G.u * G.B₀ * G.PolynomialRingsNs134 := by
  have hq := G.q₀.2.pos
  have hsS : G.s ≤ G.S := Nat.pow_le_pow_right hq (Nat.le_mul_of_pos_right _ hn)
  have hu2 : 2 ≤ G.u :=
    calc 2 ≤ (G.q₀ : ℕ) := G.q₀.2.two_le
      _ = (G.q₀ : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ G.u := Nat.pow_le_pow_right hq G.abs_le_lem_1178
  have hs1 : 1 ≤ G.s := Nat.one_le_pow _ _ hq
  have hm := Nat.mul_le_mul hsS hu2
  calc 1 + G.s ≤ G.S * G.u := by linarith
    _ ≤ G.S * G.u * G.B₀ := le_mul_of_one_le_right (Nat.zero_le _) G.core_arithmetic_lt_lem_826
    _ ≤ _ := le_mul_of_one_le_right (Nat.zero_le _) (Nat.pos_of_ne_zero (NeZero.ne _))

variable (G) in
theorem galois_eq_zero_lem : G.val_fld_1494 ≤ (G.u : ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans G.prop_fld_2388) (one_le_pow₀ G.law.one_le)).trans G.le_u

omit [IsGalois ℚ L] in
theorem combinatorics_graph_eq_zero_lem_558 : NumberField.house (0 : L) = 0 := by
  simpa using NumberField.house_intCast (K := L) (0 : ℤ)

theorem abs_le_lem_2126 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) : 0 ≤ sc.T :=
  le_trans (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hF.card_le

end ArtinGaloisNs1620

open ArtinGaloisNs1620 in
theorem artin_galois_le_lem_3246 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (absZmodDef_18 G k γ : ℝ) := by
  refine hF.prop_fld_1504.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (artin_galois_le_lem_1414 G).trans (card_exists_lem_106 G a)
  · exact (artin_galois_le_lem_1414 G).trans (artin_galois_le_lem_1514 G _)

open ArtinGaloisNs1620 in
theorem artin_galois_le_lem_3628 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (IsAbsZmodLtPred G k γ : ℝ) := by
  refine hF.prop_fld_1504.trans (Nat.cast_le.mpr ?_)
  rcases γ with a | j
  · exact (artin_galois_le_lem_1414 G).trans (card_exists_lem_106 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show IsAbsZmodLtPred G k (.inr j) = G.CoreArithmeticNs3984 (k + 1 + j) from if_pos h]
      exact (artin_galois_le_lem_1414 G).trans (card_exists_lem_106 G _)
    · rw [show IsAbsZmodLtPred G k (.inr j) = G.PolynomialRingsNs134 from if_neg h]

open ArtinGaloisNs1620 in
theorem log_card_le_lem_244 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (Fintype.card w.D : ℝ) * Real.log (absZmodDef_18 G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact log_card_le_lem_114 hF (NeZero.pos _) (artin_galois_le_lem_662 G a)
  · exact log_card_le_lem_114 hF (NeZero.pos _) (artin_galois_le_lem_3440 G _)

open ArtinGaloisNs1620 in
theorem log_card_le_lem_80 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n)
    (γ : Fin k ⊕ Fin (G.n - k)) : (Fintype.card w.D : ℝ) * Real.log (IsAbsZmodLtPred G k γ) ≤ sc.T := by
  rcases γ with a | j
  · exact log_card_le_lem_114 hF (NeZero.pos _) (artin_galois_le_lem_662 G a)
  · by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show IsAbsZmodLtPred G k (.inr j) = G.CoreArithmeticNs3984 (k + 1 + j) from if_pos h]
      exact log_card_le_lem_114 hF (NeZero.pos _) (artin_galois_le_lem_662 G _)
    · rw [show IsAbsZmodLtPred G k (.inr j) = G.PolynomialRingsNs134 from if_neg h]
      exact log_card_le_lem_114 hF (NeZero.pos _) (artin_galois_le_lem_3336 G)

open ArtinGaloisNs1620 in
theorem log_card_le_lem_166 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) (k : ℕ) :
    (Fintype.card w.D : ℝ) * Real.log (G.CoreArithmeticNs3984 k) ≤ sc.T :=
  log_card_le_lem_114 hF (NeZero.pos _) (artin_galois_le_lem_662 G k)

open ArtinGaloisNs1620 in
theorem exp_card_le_lem_6 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) (k : ℕ) :
    (Fintype.card (ZmodStruct30 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_le_lem_76 G k)).trans (exp_le_of_log_prime_lem hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open ArtinGaloisNs1620 in
theorem exp_card_le_lem_8 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) (k : ℕ) :
    (Fintype.card (ZmodStruct56 G k) : ℝ) ≤ Real.exp sc.T :=
  (Nat.cast_le.mpr (card_le_lem_754 G k)).trans (exp_le_of_log_prime_lem hF (by
    push_cast
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card w.D)]))

open ArtinGaloisNs1620 in
theorem artin_galois_le_lem_3732 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (absZmodDef_18 G k (.inr j) : ℝ) * sc.T ^ c ≤ G.CoreArithmeticNs3984 k := by
  have hN : G.CoreArithmeticNs3984 k = G.M (k + 1 + j) * G.u := by
    show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀ =
      (G.q₀ : ℕ) ^ (2 * G.e * (G.n - (k + 1 + j))) * G.B₀ * (G.q₀ : ℕ) ^ G.e
    rw [hj, add_zero, Nat.sub_sub, pow_add]
    ring
  calc (absZmodDef_18 G k (.inr j) : ℝ) * sc.T ^ c ≤ (G.M (k + 1 + j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.card_le_fld_26 (Nat.cast_nonneg _)
    _ = G.CoreArithmeticNs3984 k := by rw [hN]; exact (Nat.cast_mul _ _).symm

open ArtinGaloisNs1620 in
theorem artin_galois_le_lem_1896 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k))
    (hj : (j : ℕ) = 0) : (IsAbsZmodLtPred G k (.inr j) : ℝ) * sc.T ^ c ≤ G.CoreArithmeticNs3984 k := by
  have hq := G.q₀.2.pos
  have key : IsAbsZmodLtPred G k (.inr j) * G.u ≤ G.CoreArithmeticNs3984 k := by
    by_cases h : k + 1 + (j : ℕ) < G.n
    · rw [show IsAbsZmodLtPred G k (.inr j) = G.CoreArithmeticNs3984 (k + 1 + j) from if_pos h]
      rw [hj, add_zero] at h ⊢
      have hm : G.n - k - 1 = (G.n - (k + 1) - 1) + 1 := by omega
      show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k + 1) - 1)) * G.B₀ * (G.q₀ : ℕ) ^ G.e ≤
        (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
      rw [mul_right_comm, ← pow_add, hm, mul_add_one]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by linarith))
    · rw [show IsAbsZmodLtPred G k (.inr j) = G.PolynomialRingsNs134 from if_neg h]
      have h0 : G.n - k - 1 = 0 := by omega
      calc G.PolynomialRingsNs134 * G.u ≤ G.B₀ * G.u := Nat.mul_le_mul (artin_galois_le_lem_1414 G) le_rfl
        _ = G.CoreArithmeticNs3984 k := by
          show G.B₀ * (G.q₀ : ℕ) ^ G.e = (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀
          rw [h0, mul_zero, add_zero, mul_comm]
  calc (IsAbsZmodLtPred G k (.inr j) : ℝ) * sc.T ^ c ≤ (IsAbsZmodLtPred G k (.inr j) : ℝ) * G.u :=
        mul_le_mul_of_nonneg_left hF.card_le_fld_26 (Nat.cast_nonneg _)
    _ ≤ G.CoreArithmeticNs3984 k := by exact_mod_cast key

theorem card_le_lem_114 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) :
    (Fintype.card w.D : ℝ) / G.u ≤ sc.τ / 4 := by
  have h := hF.card_le_fld_20
  have hx : 0 ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
  rw [mul_div_assoc] at h
  have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  nlinarith [mul_nonneg hn hx]

theorem card_le_lem_934 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) : 1 / (G.u : ℝ) ≤ sc.τ / 4 :=
  calc 1 / (G.u : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u :=
        div_le_div_of_nonneg_right (ArtinGaloisNs1620.card_le_lem_8 w) (Nat.cast_nonneg _)
    _ ≤ sc.τ / 4 := card_le_lem_114 hF

open ArtinGaloisNs1620 in
theorem log_le_lem_504 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n) :
    Real.log (1 + NumberField.house (((G.s : ℕ) : 𝓞 L) : L)) ≤ sc.T := by
  have hh : NumberField.house (((G.s : ℕ) : 𝓞 L) : L) = (G.s : ℝ) := by
    have h := NumberField.house_intCast (K := L) (G.s : ℤ)
    rw [Int.cast_natCast, Nat.abs_cast, Int.cast_natCast] at h
    have e : (((G.s : ℕ) : 𝓞 L) : L) = ((G.s : ℕ) : L) := by first | norm_cast | simp | rfl
    rw [e, h]
  rw [hh]
  exact log_le_lem_1452 hF (Nat.cast_nonneg _) (by exact_mod_cast artin_galois_le_lem_2316 G (by omega))

open ArtinGaloisNs1620 in
theorem log_le_lem_862 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) {k : ℕ} (hk : k < G.n) {c₀ : ℤ}
    (hc : c₀ = 0 ∨ c₀ = 1) :
    Real.log (1 + NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)) ≤
      sc.T := by
  have hc1 : ((|c₀| : ℤ) : ℝ) ≤ 1 := by rcases hc with rfl | rfl <;> simp
  have hH : NumberField.house (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) ≤ G.val_fld_1494 := by
    split_ifs
    · exact G.inf_place_exp_le_lem_6 k
    · have e1 : (((G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L) = ((G.π k : 𝓞 L) : L) * ((c₀ : ℤ) : L) := by push_cast; rfl
      rw [e1]
      calc _ ≤ NumberField.house ((G.π k : 𝓞 L) : L) * NumberField.house ((c₀ : ℤ) : L) :=
            NumberField.house_mul_le _ _
        _ ≤ G.val_fld_1494 * 1 := by
          rw [NumberField.house_intCast]
          exact mul_le_mul (G.inf_place_exp_le_lem_6 k) hc1 (by positivity) (zero_le_one.trans G.prop_fld_2388)
        _ = G.val_fld_1494 := mul_one _
  have h0 := NumberField.house_nonneg (((if k + 1 < G.n then G.π k else G.π k * (c₀ : 𝓞 L)) : 𝓞 L) : L)
  refine log_le_lem_1452 hF h0 ?_
  have hs : (1 : ℝ) + G.s ≤ ((G.S * G.u * G.B₀ * G.PolynomialRingsNs134 : ℕ) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (artin_galois_le_lem_2316 G (by omega))
  have hus : (G.u : ℝ) ≤ G.s := Nat.cast_le.mpr (artin_galois_le_lem_124 G)
  linarith [galois_eq_zero_lem G]

theorem log_le_lem_206 (hF : ArtinGaloisStruct632 w G c sc g p₀ convexMeasureDef_462) :
    Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
  rw [show (((0 : 𝓞 L)) : L) = 0 from map_zero _, ArtinGaloisNs1620.combinatorics_graph_eq_zero_lem_558, add_zero, Real.log_one]
  exact ArtinGaloisNs1620.abs_le_lem_2126 hF

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs480
