module
public import Proofs.PolynomialRings.PolynomialRingsNs1842LogLe14
public import Proofs.PolynomialRings.PolynomialRingsNs1842MatrixDetSum
public import Proofs.PolynomialRings.DivisorialModelsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.DivisorialModels Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace PolynomialRingsNs1064

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem witt_subspace_le_lem_236 (hG : ArtinGaloisNs2378 a G) (i b : ℕ) : a + G^[i] b + 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.log_le_lem_14 _

theorem polynomial_rings_prop_of_mvpoly_poly_lem_354 (hG : ArtinGaloisNs2378 a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {b : ℕ}
    (hb : 2 ≤ b) {c : MvPolynomial (Fin n) ℤ} (hc : Bounded2 b c) : AlgOfSize (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded2 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  refine (hG.field K n z hz hn).quot b (Fin n) z (aeval z c) ?_
    (fun l => artin_galois_prop_lem_3028 hb (DivisorialModels.PolynomialRingsNs1064.polynomial_rings_eq_lem_1938 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩
  rw [Fintype.card_fin]
  exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))

theorem polynomial_rings_prop_lem_794 (hG : ArtinGaloisNs2378 a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {B : ℕ}
    (hB : 2 ≤ B) {y x : K} (hy : AlgOfSize B z y) (hx : QuotOfSize B (fun o : Option (Fin n) => o.elim y z) x) :
    AlgOfSize (G B) z x := by
  refine (hG.field K n z hz hn).quot B (Option (Fin n)) _ x ?_ (fun l => ?_) hx
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right hn 1).trans ((by omega : a + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _))
  · cases l with
    | none => exact hy
    | some j => exact artin_galois_prop_lem_3028 hB (DivisorialModels.PolynomialRingsNs1064.polynomial_rings_eq_lem_1938 z j)

theorem polynomial_rings_prop_lem_1306 (hG : ArtinGaloisNs2378 a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, core_arithmetic_eq_lem_9086, -⟩ := hG.core_arithmetic_eq_lem_13166 (DivisorialModels.PolynomialRingsNs1064.artinGaloisDef_576 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hG.core_arithmetic_eq_lem_13166 (DivisorialModels.PolynomialRingsNs1064.artinGaloisDef_576 z hz) (G b) (z i) (z i) (core_arithmetic_eq_lem_9086 i) (core_arithmetic_eq_lem_9086 i)
  have hb : b ≤ G (G b) := hG.core_arithmetic_le_lem_262 2 b
  obtain ⟨-, hmul, -⟩ := hG.core_arithmetic_eq_lem_13166 (DivisorialModels.PolynomialRingsNs1064.artinGaloisDef_576 z hz) (G (G b)) x (z i)⁻¹
    (artin_galois_prop_lem_3028 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem polynomial_rings_prop_lem_802 (hG : ArtinGaloisNs2378 a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, core_arithmetic_eq_lem_9086, -⟩ := hG.core_arithmetic_eq_lem_13166 (DivisorialModels.PolynomialRingsNs1064.artinGaloisDef_576 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hG.core_arithmetic_eq_lem_13166 (DivisorialModels.PolynomialRingsNs1064.artinGaloisDef_576 z hz) (G b) (z i) x⁻¹ (core_arithmetic_eq_lem_9086 i) hinv
  rw [div_eq_mul_inv]
  exact artin_galois_prop_lem_3028 (hG.mono (hG.core_arithmetic_le_lem_262 1 (G b))) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem polynomial_rings_mem_of_val_lem_24 (hG : ArtinGaloisNs2378 a G) (hz : AlgebraicIndependent ℚ z) (hD : IsPolynomialRingsEqPred858 D z) {b : ℕ}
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
    Valuation.map_add_lt _
      (DivisorialModels.PolynomialRingsNs1064.val_lt_lem_174 hxv (h_eq_hyp_2502 _ hu (polynomial_rings_prop_lem_802 hG hz i hx) i))
      (DivisorialModels.PolynomialRingsNs1064.val_lt_lem_174 hu1 (h_eq_hyp_2502 x h_eq_hyp_5250 (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem polynomial_rings_prop_of_val_lem_26 (hG : ArtinGaloisNs2378 a G) (h_mem_hyp_232 : PolynomialRingsNs1742) (hT : IsTranscendenceBasis ℚ z) (hn : n ≤ a)
    (hD : IsPolynomialRingsEqPred858 D z) (hc : SchemesCurvesSchemeNs O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_eq_hyp_2502 : ∀ x ∈ O, AlgOfSize (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : IsMvpolyPolyValLtPred h O z i := by
  have hz : AlgebraicIndependent ℚ z := hT.1
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (DivisorialModels.PolynomialRingsNs1064.artin_galois_mem_of_mvpoly_poly_lem_90 hc (modMonomial c (Finsupp.single i 1)))) coeff_ne_zero_of_val_lem
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_step_hyp_45388, hpd⟩ :=
      h_mem_hyp_232 K O n h z _ hc hr0 (DivisorialModels.PolynomialRingsNs1064.polynomial_rings_prop_of_mvpoly_poly_lem_628 i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact DivisorialModels.PolynomialRingsNs1064.polynomial_rings_prop_of_mvpoly_poly_lem_1008 c j hj
    have hx : AlgOfSize (G (h * h + h + 2)) z (aeval z p) :=
      polynomial_rings_prop_of_mvpoly_poly_lem_354 hG hT hn (by omega) (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) hp)
    have hq := polynomial_rings_mem_of_val_lem_24 (i := i) hG hz hD h_eq_hyp_2502 h_step_hyp_45388 hx
    have hd := h_eq_hyp_2502 _ hq (polynomial_rings_prop_lem_1306 hG hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp [hz.ne_zero i]
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← DivisorialModels.PolynomialRingsNs1064.deriv_sum_eq_of_mvpoly_poly_lem_2 hD j p, heq] at hpd
    exact (DivisorialModels.PolynomialRingsNs1064.val_lt_lem_174 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by
    rw [hr1]; exact DivisorialModels.PolynomialRingsNs1064.val_lt_lem_174 hi (DivisorialModels.PolynomialRingsNs1064.artin_galois_mem_of_mvpoly_poly_lem_90 hc _)), hr1]

end PolynomialRingsNs1064

open Arithmetic2.PolynomialRingsNs1842.PolynomialRingsNs1064 in
theorem polynomial_rings_eq_lem_5062 : PolynomialRingsNs1064 := by
  intro h_mem_hyp_232 h_step_hyp_39358 h_eq_hyp_2228 h_step_hyp_9402 hAD h_step_hyp_41094 h_step_hyp_23864 a G G' h_step_hyp_55878 h_step_hyp_20206 g K _ _ O n z D i h_mem_hyp_2074 hD hc hi h_eq_hyp_2502
  have hG : ArtinGaloisNs2378 a G := h_step_hyp_55878.1
  have hT : IsTranscendenceBasis ℚ z := h_mem_hyp_2074.1
  have hn : n ≤ a := h_mem_hyp_2074.2.1
  have hz : AlgebraicIndependent ℚ z := hT.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have computable_eq_lem_826 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.combinatorics_graph_le_lem_1586 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, AlgOfSize (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_eq_hyp_2502 x hx (artin_galois_prop_lem_3028 ((computable_eq_lem_826 hm).trans (h_step_hyp_55878.2 g)) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := h_step_hyp_20206 g K n z h_mem_hyp_2074
  have h_eq_hyp_3720 := fun k => h_step_hyp_23864 K n (G g) k z D i y W hD hgen hW
  have val_fld_4718 : 2 ≤ G g := (hG.log_le_lem_14 g).trans' (by omega)
  have hg1 : G g ≤ a + G^[1] g := Nat.le_add_left _ _
  have h4 : 4 * G g ≤ G^[2] g := by
    have h : 4 * (G g * 0 + G g + 0 + 1) ≤ G^[2] g := hG.abelian_heights_le_lem_614 hg1 (Nat.zero_le _)
    omega
  have hN : G (4 * G g) ≤ G^[3] g := hG.abelian_heights_le_lem_2 h4
  have hde : AlgOfSize (G (4 * G g)) z (mvpolyPolyDef_778 z y W.derivative) :=
    polynomial_rings_prop_lem_794 hG hT hn (by omega) (artin_galois_prop_lem_3028 (by omega) hy) (h_eq_hyp_3720 0).2
  have diff_deriv_eq_lem_12 : ∀ k ≤ G (4 * G g) + 1, AlgOfSize (G^[7] g) z ((D i)^[k] y) := by
    intro k hk
    have complex_analytic_lt_lem_12 : a + G^[3] g + 2 ≤ G^[4] g := witt_subspace_le_lem_236 hG 3 g
    have h_le_hyp_14202 : G g ≤ G^[4] g := computable_eq_lem_826 (m := 1) (m' := 4) (by norm_num)
    have h_le_hyp_7930 : G g ≤ a + G^[4] g := h_le_hyp_14202.trans (Nat.le_add_left _ _)
    have h_le_hyp_14932 : k + 1 ≤ a + G^[4] g := by omega
    have h5 : 4 * (G g * (k + 1) + G g + (k + 1) + 1) ≤ G^[5] g := hG.abelian_heights_le_lem_614 h_le_hyp_7930 h_le_hyp_14932
    have core_arithmetic_eq_lem_23628 : (2 * (G g + k + 1)) ^ 4 ≤ G^[6] g := hG.artin_galois_le_of_nat_deg_lem (by omega)
    have h_le_hyp_10858 : 30 * (G g + k + 1) ^ 3 ≤ (2 * (G g + k + 1)) ^ 4 := by
      have ht : 2 ≤ G g + k + 1 := by omega
      generalize G g + k + 1 = t at ht ⊢
      calc 30 * t ^ 3 ≤ 16 * t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * t) ^ 4 := by ring
    have h7 : G (30 * (G g + k + 1) ^ 3) ≤ G^[7] g := hG.abelian_heights_le_lem_2 (h_le_hyp_10858.trans core_arithmetic_eq_lem_23628)
    have hX : G g + k + 1 ≤ 30 * (G g + k + 1) ^ 3 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact artin_galois_prop_lem_3028 h7 (polynomial_rings_prop_lem_794 hG hT hn (by omega) (artin_galois_prop_lem_3028 (by omega) hy) (h_eq_hyp_3720 k).1)
  have h_step_hyp_24042 : G^[3] (G (G^[7] g * G^[7] g + G^[7] g + 2)) ≤ G^[12] g := by
    have h1 : 4 * (G^[7] g * G^[7] g + G^[7] g + G^[7] g + 1) ≤ G^[8] g :=
      hG.abelian_heights_le_lem_614 (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have h2 : G (G^[7] g * G^[7] g + G^[7] g + 2) ≤ G^[9] g := hG.abelian_heights_le_lem_2 (by omega)
    have e : G^[3] (G^[9] g) = G^[12] g := (Function.iterate_add_apply G 3 9 g).symm
    exact (hG.mono.iterate 3 h2).trans e.le
  have h_step_hyp_47732 : IsMvpolyPolyValLtPred (G^[7] g) O z i :=
    polynomial_rings_prop_of_val_lem_26 hG h_mem_hyp_232 hT hn hD hc hi fun x hx hs => star 12 (by norm_num) x hx (artin_galois_prop_lem_3028 h_step_hyp_24042 hs)
  obtain ⟨O', h_step_hyp_42500, hunit⟩ := h_step_hyp_9402 K O n z i hz hc hi
  have hc' : SchemesCurvesSchemeNs O' z := (h_step_hyp_42500 0).1
  have step : ∀ a ∈ O, AlgOfSize (G^[7] g) z a → a ∈ O' := fun a ha hs =>
    DivisorialModels.PolynomialRingsNs1064.polynomial_rings_mem_of_val_lem_10 h_step_hyp_39358 hz h_step_hyp_47732 hc' hunit ha hs
  have h_mem_hyp_2612 : y ∈ O := DivisorialModels.PolynomialRingsNs1064.core_arithmetic_mem_lem_830 (aeval z).toRingHom
    (fun r => DivisorialModels.PolynomialRingsNs1064.artin_galois_mem_of_mvpoly_poly_lem_90 hc r) hgen.1 (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have h_le_hyp_1406 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_mem_hyp_2612
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 7 (by norm_num) _ (ih (by omega)) (diff_deriv_eq_lem_12 k (by omega)) i
  have h_le_hyp_4456 : G g ≤ G^[7] g := computable_eq_lem_826 (m := 1) (by norm_num)
  have h_mem_hyp_3430 : y ∈ O' := step y h_mem_hyp_2612 (artin_galois_prop_lem_3028 h_le_hyp_4456 hy)
  have h_deriv_hyp_32 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    DivisorialModels.PolynomialRingsNs1064.eval₂_mem (aeval z).toRingHom
      (fun r => DivisorialModels.PolynomialRingsNs1064.artin_galois_mem_of_mvpoly_poly_lem_90 hc' r) W.derivative h_mem_hyp_3430
  have hquot := (h_eq_hyp_2228 K O' n (G (4 * G g)) z i _ hz (h_step_hyp_42500 _) hde hgen.2.2.1).1 h_deriv_hyp_32
  refine ⟨O', hAD K O' n z i hzi h_step_hyp_42500,
    h_step_hyp_41094 K O' n (G (4 * G g)) z D i y W hT hD h_step_hyp_42500 hgen hquot (fun k hk => step _ (h_le_hyp_1406 k hk) (diff_deriv_eq_lem_12 k hk)),
    fun x hx => ⟨fun h_eq_hyp_5250 => step x h_eq_hyp_5250 (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 7 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := polynomial_rings_mem_of_val_lem_24 hG hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (artin_galois_prop_lem_3028 (computable_eq_lem_826 (by norm_num)) (polynomial_rings_prop_lem_1306 hG hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact DivisorialModels.PolynomialRingsNs1064.val_lt_lem_174 (h_step_hyp_42500 0).2.1 hq'

end Arithmetic2.PolynomialRingsNs1842
