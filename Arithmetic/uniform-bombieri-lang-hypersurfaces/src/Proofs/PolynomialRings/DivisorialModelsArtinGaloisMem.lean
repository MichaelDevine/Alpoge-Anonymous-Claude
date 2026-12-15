module
public import Proofs.PolynomialRings.DivisorialModelsRing
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.DivisorialModels
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.CompleteVarieties Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs1064

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : SchemesCurvesSchemeNs O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem coeff_exists_lem_102 {O : ValuationSubring K} {z : Fin n → K} (hz : SchemesCurvesSchemeNs O z) {s : K} (hs : s ∈ ring z) :
    s ∈ O := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz.2 j
  | algebraMap q => rw [eq_ratCast]; exact hz.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem core_arithmetic_mem_lem_830 {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    {p : Polynomial R} (hp : p.Monic) {b : K} (he : p.eval₂ φ b = 0) : b ∈ O := by
  let f : R →+* O := φ.codRestrict O hφ
  have hf : (algebraMap O K).comp f = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O b := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact he⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem artin_galois_mem_lem_1300 {O : ValuationSubring K} {z : Fin n → K} (hz : SchemesCurvesSchemeNs O z) {b : K}
    (hb : IsIntegral (ring z) b) : b ∈ O := by
  obtain ⟨p, hp, he⟩ := hb
  exact core_arithmetic_mem_lem_830 (algebraMap (ring z) K) (fun r => coeff_exists_lem_102 hz r.2) hp he

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem val_lt_lem_174 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem deriv_sum_eq_of_mvpoly_poly_lem_2 {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : IsPolynomialRingsEqPred858 D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_628 {h : ℕ} {c : MvPolynomial (Fin n) ℤ} (i : Fin n) (hc : Bounded2 h c) :
    Bounded2 h (modMonomial c (Finsupp.single i 1)) := by
  have hcoeff : ∀ m ∈ (modMonomial c (Finsupp.single i 1)).support,
      (modMonomial c (Finsupp.single i 1)).coeff m = c.coeff m := by
    intro m hm
    rw [mem_support_iff] at hm
    by_cases hle : Finsupp.single i 1 ≤ m
    · exact absurd (coeff_modMonomial_of_le _ hle) hm
    · exact coeff_modMonomial_of_not_le _ hle
  have hsub : (modMonomial c (Finsupp.single i 1)).support ⊆ c.support := by
    intro m hm
    have := hcoeff m hm
    rw [mem_support_iff] at hm ⊢
    rwa [← this]
  refine ⟨(Finset.sup_mono hsub).trans hc.1, le_trans ?_ hc.2⟩
  rw [Finset.sum_congr rfl fun m hm => congrArg Int.natAbs (hcoeff m hm)]
  exact Finset.sum_le_sum_of_subset hsub

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1008 (c : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    i ∉ (modMonomial c (Finsupp.single i 1)).vars := by
  rw [mem_vars]
  rintro ⟨d, hd, hi⟩
  rw [mem_support_iff] at hd
  apply hd
  apply coeff_modMonomial_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

def artinGaloisDef_576 (z : Fin n → K) (hz : AlgebraicIndependent ℚ z) : ArtinGaloisNs758 :=
  { K := K, τ := Fin n, y := z, indep := hz }

theorem polynomial_rings_eq_lem_1938 (z : Fin n → K) (l : Fin n) : AlgOfSize 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, matrix_linear_le_lem_250, -⟩ :=
    combinatorics_graph_eq_lem_6106 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, matrix_linear_le_lem_250 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

variable {G : ℕ → ℕ}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_354 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {b : ℕ} (hb : 2 ≤ b)
    {c : MvPolynomial (Fin n) ℤ} (hc : Bounded2 b c) : AlgOfSize (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded2 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  exact (hL.2.1 (artinGaloisDef_576 z hz) b (Fin n)).1 z (aeval z c) (fun l => artin_galois_prop_lem_3028 hb (polynomial_rings_eq_lem_1938 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩

theorem polynomial_rings_prop_lem_794 (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {B : ℕ} (hB : 2 ≤ B) {y x : K}
    (hy : AlgOfSize B z y) (hx : QuotOfSize B (fun o : Option (Fin n) => o.elim y z) x) : AlgOfSize (G B) z x := by
  refine (hL.2.1 (artinGaloisDef_576 z hz) B (Option (Fin n))).1 _ x (fun l => ?_) hx
  cases l with
  | none => exact hy
  | some j => exact artin_galois_prop_lem_3028 hB (polynomial_rings_eq_lem_1938 z j)

theorem polynomial_rings_prop_lem_1306 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n)
    {b : ℕ} {x : K} (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, core_arithmetic_eq_lem_9086, -⟩ := hL.1 (artinGaloisDef_576 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hL.1 (artinGaloisDef_576 z hz) (G b) (z i) (z i) (core_arithmetic_eq_lem_9086 i) (core_arithmetic_eq_lem_9086 i)
  have hb : b ≤ G (G b) := (hG.core_arithmetic_le_lem_36 b).le.trans (hG.1 (hG.core_arithmetic_le_lem_36 b).le)
  obtain ⟨-, hmul, -⟩ := hL.1 (artinGaloisDef_576 z hz) (G (G b)) x (z i)⁻¹ (artin_galois_prop_lem_3028 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem polynomial_rings_prop_lem_802 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z)
    (i : Fin n) {b : ℕ} {x : K} (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, core_arithmetic_eq_lem_9086, -⟩ := hL.1 (artinGaloisDef_576 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hL.1 (artinGaloisDef_576 z hz) (G b) (z i) x⁻¹ (core_arithmetic_eq_lem_9086 i) hinv
  rw [div_eq_mul_inv]
  exact artin_galois_prop_lem_3028 (hG.1 (hG.core_arithmetic_le_lem_36 (G b)).le) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem polynomial_rings_mem_of_val_lem_24 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hz : AlgebraicIndependent ℚ z) (hD : IsPolynomialRingsEqPred858 D z) {b : ℕ}
    (h_eq_hyp_2502 : ∀ x ∈ O, AlgOfSize (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : AlgOfSize b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have h_eq_hyp_5250 : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _ (val_lt_lem_174 hxv (h_eq_hyp_2502 _ hu (polynomial_rings_prop_lem_802 hG hL hz i hx) i))
      (val_lt_lem_174 hu1 (h_eq_hyp_2502 x h_eq_hyp_5250 (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem polynomial_rings_prop_of_val_lem_26 (hG : CoreArithmeticNs3170 G) (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_mem_hyp_232 : PolynomialRingsNs1742) (hz : AlgebraicIndependent ℚ z)
    (hD : IsPolynomialRingsEqPred858 D z) (hc : SchemesCurvesSchemeNs O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_eq_hyp_2502 : ∀ x ∈ O, AlgOfSize (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : IsMvpolyPolyValLtPred h O z i := by
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (artin_galois_mem_of_mvpoly_poly_lem_90 hc (modMonomial c (Finsupp.single i 1)))) coeff_ne_zero_of_val_lem
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_step_hyp_45388, hpd⟩ := h_mem_hyp_232 K O n h z _ hc hr0 (polynomial_rings_prop_of_mvpoly_poly_lem_628 i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact polynomial_rings_prop_of_mvpoly_poly_lem_1008 c j hj
    have hx : AlgOfSize (G (h * h + h + 2)) z (aeval z p) :=
      polynomial_rings_prop_of_mvpoly_poly_lem_354 hL hz (by omega) (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hp)
    have hq := polynomial_rings_mem_of_val_lem_24 (i := i) hG hL hz hD h_eq_hyp_2502 h_step_hyp_45388 hx
    have hd := h_eq_hyp_2502 _ hq (polynomial_rings_prop_lem_1306 hG hL hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_2 hD j p, heq] at hpd
    exact (val_lt_lem_174 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by rw [hr1]; exact val_lt_lem_174 hi (artin_galois_mem_of_mvpoly_poly_lem_90 hc _)), hr1]

theorem polynomial_rings_mem_of_val_lem_10 (h_step_hyp_39358 : PolynomialRingsNs76) {O' : ValuationSubring K} (hz : AlgebraicIndependent ℚ z) {h : ℕ}
    (h_step_hyp_58906 : IsMvpolyPolyValLtPred h O z i) (hc' : SchemesCurvesSchemeNs O' z)
    (h_eq_hyp_4800 : ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1) {a : K} (ha : a ∈ O)
    (hsize : AlgOfSize h z a) : a ∈ O' := by
  obtain ⟨b, hb, hba, hb1⟩ := h_step_hyp_39358 K O n h z i a hz h_step_hyp_58906 hsize ha
  have h_le_hyp_7696 := h_eq_hyp_4800 b hb hb1
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by rintro rfl; simp at hb1
  have h_le_hyp_12640 : b⁻¹ ∈ O' := by rw [← O'.valuation_le_one_iff, map_inv₀, h_le_hyp_7696, inv_one]
  have hab : a = b * a * b⁻¹ := by field_simp
  rw [hab]
  exact mul_mem (artin_galois_mem_lem_1300 hc' hba) h_le_hyp_12640

end PolynomialRingsNs1064

open PolynomialRingsNs1064 in
theorem polynomial_rings_eq_lem_5062 : PolynomialRingsNs1064 := by
  intro h_step_hyp_62958 h_mem_hyp_232 h_step_hyp_39358 h_eq_hyp_2228 h_step_hyp_9402 hAD h_step_hyp_41094 h_step_hyp_23864 G G' h_step_hyp_58680 hL h_step_hyp_20206 g K _ _ O n z D i h_mem_hyp_2074 hD hc hi h_eq_hyp_2502
  have hG : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  have hz : AlgebraicIndependent ℚ z := h_mem_hyp_2074.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have IsAbelianHeightsLePred24 : ∀ {c m : ℕ}, c ≤ 1000 → 2 ≤ m → c ≤ G^[m] g := fun hc hm =>
    hG.up (hc.trans (hG.core_arithmetic_le_lem_2840 g)) hm
  have computable_eq_lem_826 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.core_arithmetic_le_lem_2330 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, AlgOfSize (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_eq_hyp_2502 x hx (artin_galois_prop_lem_3028 (h_step_hyp_58680.le le_rfl hm) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := h_step_hyp_20206 g K n z h_mem_hyp_2074
  have h_eq_hyp_3720 := fun k => h_step_hyp_23864 K n (G g) k z D i y W hD hgen hW
  have val_fld_4718 : 2 ≤ G g := (hG.witt_subspace_le_lem_236 g).trans' (by omega)
  have h4 : 4 * G g ≤ G^[5] g := hG.tensor_liouville_le_lem_8 (IsAbelianHeightsLePred24 (by norm_num) (by norm_num)) (computable_eq_lem_826 (m := 1) (m' := 4) (by norm_num))
  have hN : G (4 * G g) ≤ G^[6] g := hG.abelian_heights_le_lem_2 h4
  have hde : AlgOfSize (G (4 * G g)) z (mvpolyPolyDef_778 z y W.derivative) :=
    polynomial_rings_prop_lem_794 hL hz (by omega) (artin_galois_prop_lem_3028 (by omega) hy) (h_eq_hyp_3720 0).2
  have diff_deriv_eq_lem_12 : ∀ k ≤ G (4 * G g) + 1, AlgOfSize (G^[11] g) z ((D i)^[k] y) := by
    intro k hk
    have h2 : G (4 * G g) + 2 ≤ G^[7] g := hG.log_le_lem_14 hN (IsAbelianHeightsLePred24 (by norm_num) (by norm_num))
    have ha : G g + (k + 1) ≤ G^[8] g := hG.log_le_lem_14 (computable_eq_lem_826 (m := 1) (m' := 7) (by norm_num)) (by omega)
    have polynomial_rings_eq_lem_5864 : (G g + k + 1) ^ 3 ≤ G^[9] g := hG.artin_galois_le_of_nat_deg_lem (by omega) (IsAbelianHeightsLePred24 (by norm_num) (by norm_num))
    have hB : 30 * (G g + k + 1) ^ 3 ≤ G^[10] g := hG.tensor_liouville_le_lem_8 (IsAbelianHeightsLePred24 (by norm_num) (by norm_num)) polynomial_rings_eq_lem_5864
    have hle : G g + k + 1 ≤ (G g + k + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact artin_galois_prop_lem_3028 (hG.abelian_heights_le_lem_2 hB)
      (polynomial_rings_prop_lem_794 hL hz (by omega) (artin_galois_prop_lem_3028 (by omega) hy) (h_eq_hyp_3720 k).1)
  have h_step_hyp_24042 : G^[3] (G (G^[11] g * G^[11] g + G^[11] g + 2)) ≤ G^[17] g := by
    have h1 : G^[11] g * G^[11] g ≤ G^[12] g := hG.tensor_liouville_le_lem_8 le_rfl le_rfl
    have h2 : G^[11] g + 2 ≤ G^[12] g := hG.log_le_lem_14 le_rfl (IsAbelianHeightsLePred24 (by norm_num) (by norm_num))
    have h3 : G^[11] g * G^[11] g + (G^[11] g + 2) ≤ G^[13] g := hG.log_le_lem_14 h1 h2
    have h5 : G^[11] g * G^[11] g + G^[11] g + 2 ≤ G^[13] g := by omega
    exact hG.core_arithmetic_le_lem_6198 3 (hG.abelian_heights_le_lem_2 h5)
  have h_step_hyp_47732 : IsMvpolyPolyValLtPred (G^[11] g) O z i :=
    polynomial_rings_prop_of_val_lem_26 hG hL h_mem_hyp_232 hz hD hc hi fun x hx hs => star 17 (by norm_num) x hx (artin_galois_prop_lem_3028 h_step_hyp_24042 hs)
  obtain ⟨O', h_step_hyp_42500, hunit⟩ := h_step_hyp_9402 K O n z i hz hc hi
  have hc' : SchemesCurvesSchemeNs O' z := (h_step_hyp_42500 0).1
  have step : ∀ a ∈ O, AlgOfSize (G^[11] g) z a → a ∈ O' := fun a ha hs =>
    polynomial_rings_mem_of_val_lem_10 h_step_hyp_39358 hz h_step_hyp_47732 hc' hunit ha hs
  have h_mem_hyp_2612 : y ∈ O := core_arithmetic_mem_lem_830 (aeval z).toRingHom (fun r => artin_galois_mem_of_mvpoly_poly_lem_90 hc r) hgen.1
    (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have h_le_hyp_1406 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_mem_hyp_2612
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 11 (by norm_num) _ (ih (by omega)) (diff_deriv_eq_lem_12 k (by omega)) i
  have h_mem_hyp_3430 : y ∈ O' := step y h_mem_hyp_2612 (artin_galois_prop_lem_3028 (computable_eq_lem_826 (m := 1) (by norm_num)) hy)
  have h_deriv_hyp_32 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    PolynomialRingsNs1064.eval₂_mem (aeval z).toRingHom (fun r => artin_galois_mem_of_mvpoly_poly_lem_90 hc' r) W.derivative h_mem_hyp_3430
  have hquot := (h_eq_hyp_2228 K O' n (G (4 * G g)) z i _ hz (h_step_hyp_42500 _) hde hgen.2.2.1).1 h_deriv_hyp_32
  refine ⟨O', hAD K O' n z i hzi h_step_hyp_42500,
    h_step_hyp_41094 K O' n (G (4 * G g)) z D i y W ((h_step_hyp_62958 K n z).1 g h_mem_hyp_2074) hD h_step_hyp_42500 hgen hquot
      (fun k hk => step _ (h_le_hyp_1406 k hk) (diff_deriv_eq_lem_12 k hk)),
    fun x hx => ⟨fun h_eq_hyp_5250 => step x h_eq_hyp_5250 (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 11 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := polynomial_rings_mem_of_val_lem_24 hG hL hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (artin_galois_prop_lem_3028 (computable_eq_lem_826 (by norm_num)) (polynomial_rings_prop_lem_1306 hG hL hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact val_lt_lem_174 (h_step_hyp_42500 0).2.1 hq'

end Arithmetic2.DivisorialModels
