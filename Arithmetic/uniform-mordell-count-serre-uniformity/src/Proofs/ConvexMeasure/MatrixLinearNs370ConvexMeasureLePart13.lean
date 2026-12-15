module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
import Proofs.CoreArithmetic.CoreArithmeticNs3364CardLeSum
import Proofs.CoreArithmetic.CoreArithmeticNs3364PrimeProdLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

structure Sc where
  J : ℝ
  lam : ℝ
namespace Sc
def t (s : Sc) : ℝ := Real.log s.J
def IsConvexMeasureLePred (s : Sc) : ℝ := (Real.log s.J)⁻¹ ^ 2
def coreArithmeticDef_1504 (s : Sc) (a : ℕ) : ℝ := s.t⁻¹ ^ a
def convexMeasureDef_126 (s : Sc) (c : ℕ) : ℝ := s.lam⁻¹ ^ c
def ConvexMeasureNs1540 (C : ℕ) (s : Sc) : Prop := (C : ℝ) ≤ s.t ∧ s.t ^ C ≤ s.lam ∧ s.lam ^ C ≤ s.J
def ArtinGaloisStruct12 (s : Sc) (n C₀ : ℕ) : ℕ := ⌈s.J ^ ((n + 4) * C₀ + 20)⌉₊
def CoreArithmeticNs2686 (s : Sc) (n C₀ : ℕ) : ℝ := Real.log (s.ArtinGaloisStruct12 n C₀)
end Sc
def val_eq_lem_8 : Filter Sc := ⨅ C : ℕ, 𝓟 {s | s.ConvexMeasureNs1540 C}

theorem Sc.ConvexMeasureNs1540.mono {C C' : ℕ} {s : Sc} (h : s.ConvexMeasureNs1540 C) (hC : C' ≤ C) : s.ConvexMeasureNs1540 C' := by
  rcases Nat.eq_zero_or_pos C with rfl | hpos
  · rwa [Nat.le_zero.1 hC]
  obtain ⟨h1, h2, h3⟩ := h
  have ht : 1 ≤ s.t := le_trans (by exact_mod_cast hpos) h1
  have hl : 1 ≤ s.lam := (one_le_pow₀ ht).trans h2
  exact ⟨le_trans (by exact_mod_cast hC) h1, (pow_le_pow_right₀ ht hC).trans h2, (pow_le_pow_right₀ hl hC).trans h3⟩
theorem convex_measure_le_lem_1798 {p : Sc → Prop} : (∀ᶠ s in val_eq_lem_8, p s) ↔ ∃ C, ∀ s : Sc, s.ConvexMeasureNs1540 C → p s := by
  have hanti : Antitone fun C : ℕ => {s : Sc | s.ConvexMeasureNs1540 C} := fun _ _ hC _ hs => Sc.ConvexMeasureNs1540.mono hs hC
  simpa [val_eq_lem_8] using (HasAntitoneBasis.iInf_principal hanti).1.eventually_iff (q := p)
theorem convex_measure_eventually_lem_62 (C : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, s.ConvexMeasureNs1540 C := convex_measure_le_lem_1798.2 ⟨C, fun _ h => h⟩
theorem convex_measure_eventually_lem_10 (c : ℝ) : ∀ᶠ s : Sc in val_eq_lem_8, c ≤ s.t :=
  (convex_measure_eventually_lem_62 ⌈c⌉₊).mono fun _ h => (Nat.le_ceil c).trans h.1
theorem convex_measure_le_lem_3816 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.t ^ a ≤ s.lam := by
  filter_upwards [convex_measure_eventually_lem_10 c, convex_measure_eventually_lem_10 0, convex_measure_eventually_lem_62 (a + 1)] with s hc h0 h
  calc c * s.t ^ a ≤ s.t * s.t ^ a := by gcongr
    _ = s.t ^ (a + 1) := by ring
    _ ≤ s.lam := h.2.1
theorem convex_measure_eventually_lem_46 (c : ℝ) : ∀ᶠ s : Sc in val_eq_lem_8, c ≤ s.lam := by simpa using convex_measure_le_lem_3816 c 0
theorem convex_measure_le_lem_3066 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.lam ^ a ≤ s.J := by
  filter_upwards [convex_measure_eventually_lem_46 c, convex_measure_eventually_lem_46 0, convex_measure_eventually_lem_62 (a + 1)] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.2.2
theorem convex_measure_eventually_lem_42 (c : ℝ) : ∀ᶠ s : Sc in val_eq_lem_8, c ≤ s.J := by simpa using convex_measure_le_lem_3066 c 0
theorem convex_measure_le_lem_2518 : ∀ᶠ s : Sc in val_eq_lem_8, 2 ≤ s.t ∧ s.t ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [convex_measure_eventually_lem_10 2, convex_measure_eventually_lem_62 1] with s h2 h
  exact ⟨h2, by simpa using h.2.1, by simpa using h.2.2⟩
private theorem convex_measure_le_lem_536 {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem convex_measure_eventually_lem_116 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.t ^ b * s.coreArithmeticDef_1504 (a + b + 1) ≤ s.coreArithmeticDef_1504 a := by
  filter_upwards [convex_measure_eventually_lem_10 c, convex_measure_eventually_lem_10 1] with s hc h1
  exact convex_measure_le_lem_536 (one_pos.trans_le h1) hc b a
theorem convex_measure_eventually_lem_106 (c : ℝ) (b a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.lam ^ b * s.convexMeasureDef_126 (a + b + 1) ≤ s.convexMeasureDef_126 a := by
  filter_upwards [convex_measure_eventually_lem_46 c, convex_measure_eventually_lem_46 1] with s hc h1
  exact convex_measure_le_lem_536 (one_pos.trans_le h1) hc b a
theorem convex_measure_le_lem_2824 (c : ℝ) (a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, c * s.convexMeasureDef_126 1 ≤ s.coreArithmeticDef_1504 a := by
  filter_upwards [convex_measure_le_lem_3816 c a, convex_measure_eventually_lem_10 1, convex_measure_eventually_lem_46 1] with s hc ht hl
  have core_arithmetic_prop_lem_2528 : 0 < s.t ^ a := by positivity
  rw [Sc.convexMeasureDef_126, Sc.coreArithmeticDef_1504, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) core_arithmetic_prop_lem_2528, one_mul]
  exact hc
theorem convex_measure_eventually_lem_138 (a : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, 1 ≤ s.coreArithmeticDef_1504 a * s.lam := by
  filter_upwards [convex_measure_le_lem_3816 1 a, convex_measure_eventually_lem_10 1] with s hc ht
  rw [Sc.coreArithmeticDef_1504, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem convex_measure_lt_lem_288 : ∀ᶠ s : Sc in val_eq_lem_8, (∀ a, 0 < s.coreArithmeticDef_1504 a) ∧ Antitone s.coreArithmeticDef_1504 ∧ (∀ a, 0 < s.convexMeasureDef_126 a) ∧ Antitone s.convexMeasureDef_126 := by
  filter_upwards [convex_measure_eventually_lem_10 1, convex_measure_eventually_lem_46 1] with s ht hl
  refine ⟨fun a => by unfold Sc.coreArithmeticDef_1504; positivity, fun a b hab => ?_, fun a => by unfold Sc.convexMeasureDef_126; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem convex_measure_le_lem_2348 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, 20 * s.t ≤ s.CoreArithmeticNs2686 n C₀ ∧
    s.CoreArithmeticNs2686 n C₀ ≤ ((n + 4) * C₀ + 21) * s.t ∧ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.ArtinGaloisStruct12 n C₀ := by
  filter_upwards [convex_measure_eventually_lem_42 2, convex_measure_eventually_lem_42 (2 ^ (n + 3)), convex_measure_eventually_lem_10 0] with s h2 hn ht
  set N := (n + 4) * C₀ + 20 with hN
  have matrix_eq_zero_lem_168 : 0 < s.J := by linarith
  have h_le_hyp_5780 : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : s.J ^ N ≤ s.ArtinGaloisStruct12 n C₀ := Nat.le_ceil _
  have mvpoly_poly_ideal_exists_lem_42 : (s.ArtinGaloisStruct12 n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.ArtinGaloisStruct12 n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ polynomial_rings_le_of_mvpoly_poly_lem_152⟩
  · calc 20 * s.t ≤ (N : ℝ) * s.t := by gcongr; exact_mod_cast Nat.le_add_left _ _
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.CoreArithmeticNs2686 n C₀ := Real.log_le_log (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152
  · calc s.CoreArithmeticNs2686 n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) mvpoly_poly_ideal_exists_lem_42
      _ = ((n + 4) * C₀ + 21) * s.t := by rw [Real.log_pow, hN, Sc.t]; push_cast; ring
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem log_le_lem_254 {p : Sc → Prop} (h : ∀ᶠ s in val_eq_lem_8, p s) : ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ᶠ J : ℝ in atTop,
    ∀ l : ℝ, Real.log J ^ b / 2 ≤ l → l ≤ Real.log J ^ b → p ⟨J, l⟩ := by
  obtain ⟨C, hC⟩ := convex_measure_le_lem_1798.1 h
  refine ⟨C + 1, fun b hb => ?_⟩
  have h_step_hyp_47216 : ∀ᶠ J : ℝ in atTop, Real.log J ^ (b * C) ≤ J := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := b * C)).eventuallyLE, eventually_ge_atTop 0] with J matrix_eq_zero_lem_168 h0
    simpa [abs_of_nonneg h0] using (le_abs_self _).trans matrix_eq_zero_lem_168
  filter_upwards [h_step_hyp_47216, Real.tendsto_log_atTop.eventually_ge_atTop (C : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 2] with J matrix_eq_zero_lem_168 h_abs_le_hyp_124 h2 l hl hl'
  have deriv_coeff_nat_deg_le_lem_6 : Real.log J ^ C ≤ l :=
    calc Real.log J ^ C = Real.log J ^ C * 2 / 2 := by ring
      _ ≤ Real.log J ^ C * Real.log J / 2 := by gcongr
      _ ≤ Real.log J ^ b / 2 := by rw [← pow_succ]; gcongr; linarith
      _ ≤ l := hl
  refine hC _ ⟨h_abs_le_hyp_124, deriv_coeff_nat_deg_le_lem_6, ?_⟩
  calc l ^ C ≤ (Real.log J ^ b) ^ C := pow_le_pow_left₀ (le_trans (by positivity) deriv_coeff_nat_deg_le_lem_6) hl' C
    _ ≤ J := by rwa [← pow_mul]

def PolynomialRingsNs922 (C₀ : ℕ) (J : ℝ) : Type := {p : Nat.Primes // J ^ C₀ ≤ (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀}
theorem PolynomialRingsNs922.prime_iff_of_inj_lem (C₀ : ℕ) (J : ℝ) : Function.Injective fun p : PolynomialRingsNs922 C₀ J => p.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem PolynomialRingsNs922.convex_measure_eq_of_prime_lem_38 {C₀ : ℕ} {J : ℝ} {q : ℕ} :
    q ∈ (Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime ↔ ∃ p : PolynomialRingsNs922 C₀ J, p.1.1 = q := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    exact ⟨⟨⟨q, hq⟩, Nat.ceil_le.1 h1, (Nat.le_floor_iff' hq.ne_zero).1 h2⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨Nat.ceil_le.2 p.2.1, Nat.le_floor p.2.2⟩, p.1.2⟩
theorem PolynomialRingsNs922.convex_measure_eq_of_measurable_lem (C₀ : ℕ) (J : ℝ) : Finite (PolynomialRingsNs922 C₀ J) :=
  Finite.of_injective (β := ↥((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime))
    (fun p => ⟨p.1.1, PolynomialRingsNs922.convex_measure_eq_of_prime_lem_38.2 ⟨p, rfl⟩⟩) fun _ _ h => PolynomialRingsNs922.prime_iff_of_inj_lem C₀ J (Subtype.mk.inj h)
instance (C₀ : ℕ) (J : ℝ) : Finite (PolynomialRingsNs922 C₀ J) := PolynomialRingsNs922.convex_measure_eq_of_measurable_lem C₀ J
def IsPrimeCardLePred (C₀ : ℕ) (J : ℝ) : ℕ := ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card
theorem PolynomialRingsNs922.card_le_of_matrix_lem_2 {C₀ : ℕ} {J : ℝ} (T : Finset (PolynomialRingsNs922 C₀ J)) : T.card ≤ IsPrimeCardLePred C₀ J :=
  Finset.card_le_card_of_injOn (fun p => p.1.1) (fun p _ => Finset.mem_coe.2 (PolynomialRingsNs922.convex_measure_eq_of_prime_lem_38.2 ⟨p, rfl⟩))
    (PolynomialRingsNs922.prime_iff_of_inj_lem C₀ J).injOn
def ConvexMeasureNs2124 {C₀ : ℕ} {J : ℝ} (ε : ℝ) (Q : PolynomialRingsNs922 C₀ J → Prop) : Prop :=
  ∃ schemes_curves_prop_lem_1272 : Finset ℕ, (schemes_curves_prop_lem_1272.card : ℝ) ≤ ε * IsPrimeCardLePred C₀ J ∧ ∀ p : PolynomialRingsNs922 C₀ J, p.1.1 ∉ schemes_curves_prop_lem_1272 → Q p
namespace ConvexMeasureNs2124
variable {C₀ : ℕ} {J ε ε' : ℝ} {Q Q' : PolynomialRingsNs922 C₀ J → Prop}
theorem core_arithmetic_eq_lem_180 (hε : 0 ≤ ε) (h : ∀ p, Q p) : ConvexMeasureNs2124 ε Q := ⟨∅, by simpa using by positivity, fun p _ => h p⟩
theorem mono (h : ConvexMeasureNs2124 ε Q) (hε : ε ≤ ε') (hQ : ∀ p, Q p → Q' p) : ConvexMeasureNs2124 ε' Q' :=
  let ⟨b, hb, H⟩ := h
  ⟨b, hb.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), fun p hp => hQ p (H p hp)⟩
theorem card_eq_lem_258 (T : Finset (PolynomialRingsNs922 C₀ J)) (hT : (T.card : ℝ) ≤ ε * IsPrimeCardLePred C₀ J) (h : ∀ p ∉ T, Q p) : ConvexMeasureNs2124 ε Q :=
  ⟨T.image fun p => p.1.1, le_trans (by exact_mod_cast Finset.card_image_le) hT,
    fun p hp => h p fun hpT => hp (Finset.mem_image_of_mem _ hpT)⟩
theorem core_arithmetic_eq_lem_264 (h : ConvexMeasureNs2124 ε Q) (h' : ConvexMeasureNs2124 ε' Q') : ConvexMeasureNs2124 (ε + ε') fun p => Q p ∧ Q' p := by
  obtain ⟨b, hb, H⟩ := h
  obtain ⟨b', hb', H'⟩ := h'
  refine ⟨b ∪ b', ?_, fun p hp => ?_⟩
  · have : ((b ∪ b').card : ℝ) ≤ b.card + b'.card := by exact_mod_cast Finset.card_union_le b b'
    linarith
  · rw [Finset.mem_union, not_or] at hp
    exact ⟨H p hp.1, H' p hp.2⟩
theorem convex_measure_eq_lem_962 {N : ℕ} {Q : Fin N → PolynomialRingsNs922 C₀ J → Prop} (h : ∀ i, ConvexMeasureNs2124 ε (Q i)) :
    ConvexMeasureNs2124 (N * ε) fun p => ∀ i, Q i p := by
  choose b hb H using h
  refine ⟨Finset.univ.biUnion b, ?_, fun p hp i => H i p fun hi => hp (Finset.mem_biUnion.2 ⟨i, by simp, hi⟩)⟩
  calc ((Finset.univ.biUnion b).card : ℝ) ≤ ∑ i, ((b i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin N, ε * IsPrimeCardLePred C₀ J := Finset.sum_le_sum fun i _ => hb i
    _ = N * ε * IsPrimeCardLePred C₀ J := by simp [mul_assoc]
theorem core_arithmetic_eventually_of_abs_lem (h : ConvexMeasureNs2124 ε Q) (hε : ε < 1) (hn : 0 < IsPrimeCardLePred C₀ J) : ∃ p, Q p := by
  obtain ⟨b, hb, H⟩ := h
  have hn' : (0 : ℝ) < IsPrimeCardLePred C₀ J := by exact_mod_cast hn
  have hlt : b.card < IsPrimeCardLePred C₀ J := by exact_mod_cast hb.trans_lt (mul_lt_of_lt_one_left hn' hε)
  obtain ⟨q, hq, hqb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, rfl⟩ := PolynomialRingsNs922.convex_measure_eq_of_prime_lem_38.1 hq
  exact ⟨p, H p hqb⟩
theorem convex_measure_prop_of_log_prime_lem (f : Nat.Primes → ℝ) (h0 : ∀ p, 0 ≤ f p) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset Nat.Primes, ∑ p ∈ s, f p * Real.log (p : ℕ) ≤ B) (hB : 2 * B ≤ ε * δ * IsPrimeCardLePred C₀ J) :
    ConvexMeasureNs2124 (C₀ := C₀) (J := J) ε fun p => f p.1 ≤ δ := by
  classical
  have := Fintype.ofFinite (PolynomialRingsNs922 C₀ J)
  have hB0 : 0 ≤ B := by simpa using h ∅
  have hM : 0 ≤ ε * IsPrimeCardLePred C₀ J := nonneg_of_mul_nonneg_right (a := δ) (by linarith) hδ
  have diff_on_diff_exists_lem_8 : ∀ p : Nat.Primes, 1 ≤ 2 * Real.log (p : ℕ) := fun p => by
    have : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hsum : ∑ p : PolynomialRingsNs922 C₀ J, f p.1 ≤ δ * (ε * IsPrimeCardLePred C₀ J) :=
    calc ∑ p : PolynomialRingsNs922 C₀ J, f p.1 ≤ ∑ p : PolynomialRingsNs922 C₀ J, 2 * (f p.1 * Real.log (p.1 : ℕ)) :=
          Finset.sum_le_sum fun p _ => by nlinarith [h0 p.1, diff_on_diff_exists_lem_8 p.1]
      _ = 2 * ∑ q ∈ Finset.univ.image fun p : PolynomialRingsNs922 C₀ J => p.1, f q * Real.log (q : ℕ) := by
          rw [← Finset.mul_sum]
          exact congrArg _ (Finset.sum_image (f := fun q : Nat.Primes => f q * Real.log (q : ℕ))
            fun _ _ _ _ h => Subtype.ext h).symm
      _ ≤ 2 * B := by gcongr; exact h _
      _ ≤ δ * (ε * IsPrimeCardLePred C₀ J) := by linarith
  exact card_eq_lem_258 _ (CoreArithmeticNs3364.card_le_of_sum_lem _ _ (fun p _ => h0 p.1) hδ.le hM hsum) fun p hp => by simpa using hp
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_48 {m : ℤ} (hm : m ≠ 0) (h : 2 * Real.log |(m : ℝ)| ≤ ε * IsPrimeCardLePred C₀ J) :
    ConvexMeasureNs2124 (C₀ := C₀) (J := J) ε fun p => ¬ ((p.1.1 : ℕ) : ℤ) ∣ m := by
  have hm' : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  refine ⟨m.natAbs.primeFactors, (CoreArithmeticNs3364.log_card_le_lem_60 hm').trans ?_, fun p hp hd => hp ?_⟩
  · rwa [Nat.cast_natAbs, Int.cast_abs]
  · exact Nat.mem_primeFactors.2 ⟨p.1.2, Int.natCast_dvd.1 hd, hm'⟩
theorem choice {Θ : Type} [Fintype Θ] [Nonempty Θ] (f₀ : Θ → ℝ) (f : Θ → PolynomialRingsNs922 C₀ J → ℝ)
    (h₀ : ∀ θ, 0 ≤ f₀ θ) (h : ∀ θ p, 0 ≤ f θ p) {B₀ B : ℝ} (hB₀ : (𝔼 θ, f₀ θ) ≤ B₀) (hε : 0 < ε)
    (hB : ConvexMeasureNs2124 ε' fun p => (𝔼 θ, f θ p) ≤ B) :
    ∃ θ, f₀ θ ≤ 3 * B₀ ∧ ConvexMeasureNs2124 (ε + ε') fun p => f θ p ≤ 3 * B / ε := by
  classical
  have := Fintype.ofFinite (PolynomialRingsNs922 C₀ J)
  set good : Finset (PolynomialRingsNs922 C₀ J) := Finset.univ.filter fun p => (𝔼 θ, f θ p) ≤ B
  have h_eq_hyp_8354 : (𝔼 θ, ∑ p ∈ good, f θ p) ≤ B * good.card := by
    rw [Finset.expect_sum_comm, mul_comm, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (Finset.mem_filter.1 hp).2
  obtain ⟨θ, hθ₀, hθ⟩ := CoreArithmeticNs3364.core_arithmetic_exists_lem_1222 f₀ (fun θ => ∑ p ∈ good, f θ p) h₀
    (fun θ => Finset.sum_nonneg fun p _ => h θ p) hB₀ h_eq_hyp_8354
  refine ⟨θ, hθ₀, ?_⟩
  have hcard : ((good.filter fun p => 3 * B / ε < f θ p).card : ℝ) ≤ ε * good.card := by
    rcases good.eq_empty_or_nonempty with hg | ⟨p, hp⟩
    · simp [hg]
    have hB0 : 0 ≤ B := (Finset.expect_nonneg fun θ _ => h θ p).trans (Finset.mem_filter.1 hp).2
    refine CoreArithmeticNs3364.card_le_of_sum_lem _ _ (fun p _ => h θ p) (by positivity) (by positivity) (hθ.trans_eq ?_)
    field_simp
  have h_step_hyp_11694 : ConvexMeasureNs2124 ε fun p => p ∈ good → f θ p ≤ 3 * B / ε := by
    refine card_eq_lem_258 _ (hcard.trans ?_) fun p hp hg => not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hg, hlt⟩)
    gcongr
    exact PolynomialRingsNs922.card_le_of_matrix_lem_2 good
  exact (h_step_hyp_11694.core_arithmetic_eq_lem_264 hB).mono le_rfl fun p hp => hp.1 (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp.2⟩)
end ConvexMeasureNs2124
theorem convex_measure_le_lem_436 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, s.J ^ 9 ≤ IsPrimeCardLePred C₀ s.J := by
  filter_upwards [convex_measure_eventually_lem_42 (361 ^ 2)] with s matrix_eq_zero_lem_168
  have h1 : 1 ≤ s.J := le_trans (by norm_num) matrix_eq_zero_lem_168
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : CoreArithmeticNs3364.IsPrimeProdLePred m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast polynomial_rings_eq_lem_774)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast norm_le_lem_540
    linarith
  have h_le_hyp_1552 : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (CoreArithmeticNs3364.card_le_lem_146 matrix_eq_zero_lem_168 h_le_hyp_1552).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem convex_measure_lt_lem_312 {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, 0 < IsPrimeCardLePred C₀ s.J := by
  filter_upwards [convex_measure_le_lem_436 h, convex_measure_eventually_lem_42 1] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end PlacedTensorLiouville.MatrixLinearNs370
