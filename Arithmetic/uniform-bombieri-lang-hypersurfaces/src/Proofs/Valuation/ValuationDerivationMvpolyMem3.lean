module
public import Proofs.Derivation.DerivationMvpolyPoly35
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.NumberField.NumberFieldMvpolyLog6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs890.aux_sym_7242

namespace aux_sym_4880

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem aux_sym_8037 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : AuxNs711 O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem aux_mem_lem_2766 {O : ValuationSubring K} {z : Fin n → K} (hz : AuxNs711 O z) {s : K} (hs : s ∈ ring z) :
    s ∈ O := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz.2 j
  | algebraMap q => rw [eq_ratCast]; exact hz.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem mem_of_poly_lem_15 {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    {p : Polynomial R} (hp : p.Monic) {b : K} (he : p.eval₂ φ b = 0) : b ∈ O := by
  let f : R →+* O := φ.codRestrict O hφ
  have hf : (algebraMap O K).comp f = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O b := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact he⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem aux_sym_10156 {O : ValuationSubring K} {z : Fin n → K} (hz : AuxNs711 O z) {b : K}
    (hb : IsIntegral (ring z) b) : b ∈ O := by
  obtain ⟨p, hp, he⟩ := hb
  exact mem_of_poly_lem_15 (algebraMap (ring z) K) (fun r => aux_mem_lem_2766 hz r.2) hp he

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem aux_lt_lem_787 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem aux_sym_93 {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : derivationDef_74 D z) (j : Fin n)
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

theorem finsupp_of_mvpoly_lem_3 {h : ℕ} {c : MvPolynomial (Fin n) ℤ} (i : Fin n) (hc : aux_sym_388 h c) :
    aux_sym_388 h (modMonomial c (Finsupp.single i 1)) := by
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

theorem aux_sym_9934 (c : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    i ∉ (modMonomial c (Finsupp.single i 1)).vars := by
  rw [mem_vars]
  rintro ⟨d, hd, hi⟩
  rw [mem_support_iff] at hd
  apply hd
  apply coeff_modMonomial_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

def auxDef_4941 (z : Fin n → K) (hz : AlgebraicIndependent ℚ z) : AuxNs1828 :=
  { K := K, τ := Fin n, y := z, indep := hz }

theorem aux_lem_8943 (z : Fin n → K) (l : Fin n) : aux_sym_9536 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, aux_sym_1264, -⟩ :=
    aux_lem_31905 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, aux_sym_1264 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

variable {G : ℕ → ℕ}

theorem aeval_of_mvpoly_lem_28 (hL : AuxNs32.AuxNs263 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {b : ℕ} (hb : 2 ≤ b)
    {c : MvPolynomial (Fin n) ℤ} (hc : aux_sym_388 b c) : aux_sym_9536 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := aux_lem_31905 (Fin n) (Fin n) b b 0 0
  have h1 : aux_sym_388 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  exact (hL.2.1 (auxDef_4941 z hz) b (Fin n)).1 z (aeval z c) (fun l => aux_sym_10705 hb (aux_lem_8943 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩

theorem of_option_lem_24 (hL : AuxNs32.AuxNs263 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {B : ℕ} (hB : 2 ≤ B) {y x : K}
    (hy : aux_sym_9536 B z y) (hx : AuxNs6360 B (fun o : Option (Fin n) => o.elim y z) x) : aux_sym_9536 (G B) z x := by
  refine (hL.2.1 (auxDef_4941 z hz) B (Option (Fin n))).1 _ x (fun l => ?_) hx
  cases l with
  | none => exact hy
  | some j => exact aux_sym_10705 hB (aux_lem_8943 z j)

theorem aux_lem_21310 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n)
    {b : ℕ} {x : K} (hx : aux_sym_9536 b z x) : aux_sym_9536 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, aux_sym_3988, -⟩ := hL.1 (auxDef_4941 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hL.1 (auxDef_4941 z hz) (G b) (z i) (z i) (aux_sym_3988 i) (aux_sym_3988 i)
  have hb : b ≤ G (G b) := (hG.aux_sym_117 b).le.trans (hG.1 (hG.aux_sym_117 b).le)
  obtain ⟨-, hmul, -⟩ := hL.1 (auxDef_4941 z hz) (G (G b)) x (z i)⁻¹ (aux_sym_10705 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem aux_lem_12697 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z)
    (i : Fin n) {b : ℕ} {x : K} (hx : aux_sym_9536 b z x) : aux_sym_9536 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, aux_sym_3988, -⟩ := hL.1 (auxDef_4941 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hL.1 (auxDef_4941 z hz) (G b) (z i) x⁻¹ (aux_sym_3988 i) hinv
  rw [div_eq_mul_inv]
  exact aux_sym_10705 (hG.1 (hG.aux_sym_117 (G b)).le) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem aux_mem_lem_1369 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (hz : AlgebraicIndependent ℚ z) (hD : derivationDef_74 D z) {b : ℕ}
    (h_step_14244 : ∀ x ∈ O, aux_sym_9536 (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : aux_sym_9536 b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have h_step_30374 : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _ (aux_lt_lem_787 hxv (h_step_14244 _ hu (aux_lem_12697 hG hL hz i hx) i))
      (aux_lt_lem_787 hu1 (h_step_14244 x h_step_30374 (aux_sym_10705 (hG.aux_sym_582 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem aux_lem_28372 (hG : aux_sym_8606 G) (hL : AuxNs32.AuxNs263 G) (h_step_2522 : AuxNs5175) (hz : AlgebraicIndependent ℚ z)
    (hD : derivationDef_74 D z) (hc : AuxNs711 O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_step_14244 : ∀ x ∈ O, aux_sym_9536 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : mvpolyAevalDef_50 h O z i := by
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra aux_sym_8036
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aux_sym_8037 hc (modMonomial c (Finsupp.single i 1)))) aux_sym_8036
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_step_40064, hpd⟩ := h_step_2522 K O n h z _ hc hr0 (finsupp_of_mvpoly_lem_3 i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact aux_sym_9934 c j hj
    have hx : aux_sym_9536 (G (h * h + h + 2)) z (aeval z p) :=
      aeval_of_mvpoly_lem_28 hL hz (by omega) (aux_sym_6714 (by omega) hp)
    have hq := aux_mem_lem_1369 (i := i) hG hL hz hD h_step_14244 h_step_40064 hx
    have hd := h_step_14244 _ hq (aux_lem_21310 hG hL hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← aux_sym_93 hD j p, heq] at hpd
    exact (aux_lt_lem_787 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by rw [hr1]; exact aux_lt_lem_787 hi (aux_sym_8037 hc _)), hr1]

theorem aux_mem_lem_707 (h_step_34781 : AuxNs298) {O' : ValuationSubring K} (hz : AlgebraicIndependent ℚ z) {h : ℕ}
    (h_step_52144 : mvpolyAevalDef_50 h O z i) (hc' : AuxNs711 O' z)
    (h_step_27837 : ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1) {a : K} (ha : a ∈ O)
    (hsize : aux_sym_9536 h z a) : a ∈ O' := by
  obtain ⟨b, hb, hba, hb1⟩ := h_step_34781 K O n h z i a hz h_step_52144 hsize ha
  have h_step_27555 := h_step_27837 b hb hb1
  have aux_sym_989 : b ≠ 0 := by rintro rfl; simp at hb1
  have h_step_45370 : b⁻¹ ∈ O' := by rw [← O'.valuation_le_one_iff, map_inv₀, h_step_27555, inv_one]
  have hab : a = b * a * b⁻¹ := by field_simp
  rw [hab]
  exact mul_mem (aux_sym_10156 hc' hba) h_step_45370

end aux_sym_4880

open aux_sym_4880 in
theorem aux_lem_22703 : aux_sym_4880 := by
  intro h_step_55733 h_step_2522 h_step_34781 h_step_12883 h_step_8254 hAD h_step_36283 h_step_21151 G G' h_step_51950 hL h_step_17875 g K _ _ O n z D i h_step_26873 hD hc hi h_step_14244
  have hG : aux_sym_8606 G := h_step_51950.1
  have hz : AlgebraicIndependent ℚ z := h_step_26873.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have aux_sym_2745 : ∀ {c m : ℕ}, c ≤ 1000 → 2 ≤ m → c ≤ G^[m] g := fun hc hm =>
    hG.up (hc.trans (hG.aux_le_lem_4309 g)) hm
  have aux_sym_6917 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.aux_sym_3857 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, aux_sym_9536 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_step_14244 x hx (aux_sym_10705 (h_step_51950.le le_rfl hm) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := h_step_17875 g K n z h_step_26873
  have h_step_21104 := fun k => h_step_21151 K n (G g) k z D i y W hD hgen hW
  have aux_sym_7803 : 2 ≤ G g := (hG.aux_le_lem_2123 g).trans' (by omega)
  have h4 : 4 * G g ≤ G^[5] g := hG.aux_sym_351 (aux_sym_2745 (by norm_num) (by norm_num)) (aux_sym_6917 (m := 1) (m' := 4) (by norm_num))
  have hN : G (4 * G g) ≤ G^[6] g := hG.aux_le_lem_6 h4
  have hde : aux_sym_9536 (G (4 * G g)) z (auxDef_7241 z y W.derivative) :=
    of_option_lem_24 hL hz (by omega) (aux_sym_10705 (by omega) hy) (h_step_21104 0).2
  have aux_sym_2511 : ∀ k ≤ G (4 * G g) + 1, aux_sym_9536 (G^[11] g) z ((D i)^[k] y) := by
    intro k hk
    have h2 : G (4 * G g) + 2 ≤ G^[7] g := hG.aux_sym_266 hN (aux_sym_2745 (by norm_num) (by norm_num))
    have ha : G g + (k + 1) ≤ G^[8] g := hG.aux_sym_266 (aux_sym_6917 (m := 1) (m' := 7) (by norm_num)) (by omega)
    have aux_sym_8664 : (G g + k + 1) ^ 3 ≤ G^[9] g := hG.aux_sym_32 (by omega) (aux_sym_2745 (by norm_num) (by norm_num))
    have hB : 30 * (G g + k + 1) ^ 3 ≤ G^[10] g := hG.aux_sym_351 (aux_sym_2745 (by norm_num) (by norm_num)) aux_sym_8664
    have hle : G g + k + 1 ≤ (G g + k + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact aux_sym_10705 (hG.aux_le_lem_6 hB)
      (of_option_lem_24 hL hz (by omega) (aux_sym_10705 (by omega) hy) (h_step_21104 k).1)
  have h_step_21305 : G^[3] (G (G^[11] g * G^[11] g + G^[11] g + 2)) ≤ G^[17] g := by
    have h1 : G^[11] g * G^[11] g ≤ G^[12] g := hG.aux_sym_351 le_rfl le_rfl
    have h2 : G^[11] g + 2 ≤ G^[12] g := hG.aux_sym_266 le_rfl (aux_sym_2745 (by norm_num) (by norm_num))
    have h3 : G^[11] g * G^[11] g + (G^[11] g + 2) ≤ G^[13] g := hG.aux_sym_266 h1 h2
    have h5 : G^[11] g * G^[11] g + G^[11] g + 2 ≤ G^[13] g := by omega
    exact hG.aux_le_lem_9759 3 (hG.aux_le_lem_6 h5)
  have h_step_42234 : mvpolyAevalDef_50 (G^[11] g) O z i :=
    aux_lem_28372 hG hL h_step_2522 hz hD hc hi fun x hx hs => star 17 (by norm_num) x hx (aux_sym_10705 h_step_21305 hs)
  obtain ⟨O', h_step_37513, hunit⟩ := h_step_8254 K O n z i hz hc hi
  have hc' : AuxNs711 O' z := (h_step_37513 0).1
  have step : ∀ a ∈ O, aux_sym_9536 (G^[11] g) z a → a ∈ O' := fun a ha hs =>
    aux_mem_lem_707 h_step_34781 hz h_step_42234 hc' hunit ha hs
  have h_step_33697 : y ∈ O := mem_of_poly_lem_15 (aeval z).toRingHom (fun r => aux_sym_8037 hc r) hgen.1
    (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have h_step_5154 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_step_33697
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 11 (by norm_num) _ (ih (by omega)) (aux_sym_2511 k (by omega)) i
  have h_step_44562 : y ∈ O' := step y h_step_33697 (aux_sym_10705 (aux_sym_6917 (m := 1) (by norm_num)) hy)
  have h_step_53636 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    aux_sym_4880.eval₂_mem (aeval z).toRingHom (fun r => aux_sym_8037 hc' r) W.derivative h_step_44562
  have hquot := (h_step_12883 K O' n (G (4 * G g)) z i _ hz (h_step_37513 _) hde hgen.2.2.1).1 h_step_53636
  refine ⟨O', hAD K O' n z i hzi h_step_37513,
    h_step_36283 K O' n (G (4 * G g)) z D i y W ((h_step_55733 K n z).1 g h_step_26873) hD h_step_37513 hgen hquot
      (fun k hk => step _ (h_step_5154 k hk) (aux_sym_2511 k hk)),
    fun x hx => ⟨fun h_step_30374 => step x h_step_30374 (aux_sym_10705 (hG.aux_sym_582 11 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := aux_mem_lem_1369 hG hL hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (aux_sym_10705 (aux_sym_6917 (by norm_num)) (aux_lem_21310 hG hL hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact aux_lt_lem_787 (h_step_37513 0).2.1 hq'

end aux_sym_5167.aux_sym_6159
