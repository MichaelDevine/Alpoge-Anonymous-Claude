module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.Derivation.DerivationMvpolyMatrixDefs
public import Proofs.Valuation.ValuationDerivationMvpolyMem3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_6159 aux_sym_5167.AuxNs890.aux_sym_7242

namespace aux_sym_4880

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem aux_le_lem_2123 (hG : AuxNs5212 a G) (i b : ℕ) : a + G^[i] b + 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.aux_sym_266 _

theorem aeval_of_mvpoly_lem_28 (hG : AuxNs5212 a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {b : ℕ}
    (hb : 2 ≤ b) {c : MvPolynomial (Fin n) ℤ} (hc : aux_sym_388 b c) : aux_sym_9536 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := aux_lem_31905 (Fin n) (Fin n) b b 0 0
  have h1 : aux_sym_388 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  refine (hG.field K n z hz hn).quot b (Fin n) z (aeval z c) ?_
    (fun l => aux_sym_10705 hb (aux_sym_6159.aux_sym_4880.aux_lem_8943 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩
  rw [Fintype.card_fin]
  exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))

theorem of_option_lem_24 (hG : AuxNs5212 a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {B : ℕ}
    (hB : 2 ≤ B) {y x : K} (hy : aux_sym_9536 B z y) (hx : AuxNs6360 B (fun o : Option (Fin n) => o.elim y z) x) :
    aux_sym_9536 (G B) z x := by
  refine (hG.field K n z hz hn).quot B (Option (Fin n)) _ x ?_ (fun l => ?_) hx
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right hn 1).trans ((by omega : a + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _))
  · cases l with
    | none => exact hy
    | some j => exact aux_sym_10705 hB (aux_sym_6159.aux_sym_4880.aux_lem_8943 z j)

theorem aux_lem_21310 (hG : AuxNs5212 a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : aux_sym_9536 b z x) : aux_sym_9536 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, aux_sym_3988, -⟩ := hG.aux_sym_5779 (aux_sym_6159.aux_sym_4880.auxDef_4941 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hG.aux_sym_5779 (aux_sym_6159.aux_sym_4880.auxDef_4941 z hz) (G b) (z i) (z i) (aux_sym_3988 i) (aux_sym_3988 i)
  have hb : b ≤ G (G b) := hG.aux_sym_582 2 b
  obtain ⟨-, hmul, -⟩ := hG.aux_sym_5779 (aux_sym_6159.aux_sym_4880.auxDef_4941 z hz) (G (G b)) x (z i)⁻¹
    (aux_sym_10705 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem aux_lem_12697 (hG : AuxNs5212 a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : aux_sym_9536 b z x) : aux_sym_9536 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, aux_sym_3988, -⟩ := hG.aux_sym_5779 (aux_sym_6159.aux_sym_4880.auxDef_4941 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hG.aux_sym_5779 (aux_sym_6159.aux_sym_4880.auxDef_4941 z hz) (G b) (z i) x⁻¹ (aux_sym_3988 i) hinv
  rw [div_eq_mul_inv]
  exact aux_sym_10705 (hG.mono (hG.aux_sym_582 1 (G b))) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem aux_mem_lem_1369 (hG : AuxNs5212 a G) (hz : AlgebraicIndependent ℚ z) (hD : derivationDef_74 D z) {b : ℕ}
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
    Valuation.map_add_lt _
      (aux_sym_6159.aux_sym_4880.aux_lt_lem_787 hxv (h_step_14244 _ hu (aux_lem_12697 hG hz i hx) i))
      (aux_sym_6159.aux_sym_4880.aux_lt_lem_787 hu1 (h_step_14244 x h_step_30374 (aux_sym_10705 (hG.aux_sym_582 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem aux_lem_28372 (hG : AuxNs5212 a G) (h_step_2522 : AuxNs5175) (hT : IsTranscendenceBasis ℚ z) (hn : n ≤ a)
    (hD : derivationDef_74 D z) (hc : AuxNs711 O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (h_step_14244 : ∀ x ∈ O, aux_sym_9536 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : mvpolyAevalDef_50 h O z i := by
  have hz : AlgebraicIndependent ℚ z := hT.1
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra aux_sym_8036
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (aux_sym_6159.aux_sym_4880.aux_sym_8037 hc (modMonomial c (Finsupp.single i 1)))) aux_sym_8036
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, h_step_40064, hpd⟩ :=
      h_step_2522 K O n h z _ hc hr0 (aux_sym_6159.aux_sym_4880.finsupp_of_mvpoly_lem_3 i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact aux_sym_6159.aux_sym_4880.aux_sym_9934 c j hj
    have hx : aux_sym_9536 (G (h * h + h + 2)) z (aeval z p) :=
      aeval_of_mvpoly_lem_28 hG hT hn (by omega) (aux_sym_6714 (by omega) hp)
    have hq := aux_mem_lem_1369 (i := i) hG hz hD h_step_14244 h_step_40064 hx
    have hd := h_step_14244 _ hq (aux_lem_21310 hG hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp [hz.ne_zero i]
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← aux_sym_6159.aux_sym_4880.aux_sym_93 hD j p, heq] at hpd
    exact (aux_sym_6159.aux_sym_4880.aux_lt_lem_787 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by
    rw [hr1]; exact aux_sym_6159.aux_sym_4880.aux_lt_lem_787 hi (aux_sym_6159.aux_sym_4880.aux_sym_8037 hc _)), hr1]

end aux_sym_4880

open aux_sym_5167.AuxNs5494.aux_sym_4880 in
theorem aux_lem_22703 : aux_sym_4880 := by
  intro h_step_2522 h_step_34781 h_step_12883 h_step_8254 hAD h_step_36283 h_step_21151 a G G' h_step_49494 h_step_17875 g K _ _ O n z D i h_step_26873 hD hc hi h_step_14244
  have hG : AuxNs5212 a G := h_step_49494.1
  have hT : IsTranscendenceBasis ℚ z := h_step_26873.1
  have hn : n ≤ a := h_step_26873.2.1
  have hz : AlgebraicIndependent ℚ z := hT.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have aux_sym_6917 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.aux_le_lem_5421 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, aux_sym_9536 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => h_step_14244 x hx (aux_sym_10705 ((aux_sym_6917 hm).trans (h_step_49494.2 g)) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := h_step_17875 g K n z h_step_26873
  have h_step_21104 := fun k => h_step_21151 K n (G g) k z D i y W hD hgen hW
  have aux_sym_7803 : 2 ≤ G g := (hG.aux_sym_266 g).trans' (by omega)
  have hg1 : G g ≤ a + G^[1] g := Nat.le_add_left _ _
  have h4 : 4 * G g ≤ G^[2] g := by
    have h : 4 * (G g * 0 + G g + 0 + 1) ≤ G^[2] g := hG.aux_le_lem_5683 hg1 (Nat.zero_le _)
    omega
  have hN : G (4 * G g) ≤ G^[3] g := hG.aux_le_lem_6 h4
  have hde : aux_sym_9536 (G (4 * G g)) z (auxDef_7241 z y W.derivative) :=
    of_option_lem_24 hG hT hn (by omega) (aux_sym_10705 (by omega) hy) (h_step_21104 0).2
  have aux_sym_2511 : ∀ k ≤ G (4 * G g) + 1, aux_sym_9536 (G^[7] g) z ((D i)^[k] y) := by
    intro k hk
    have aux_sym_4030 : a + G^[3] g + 2 ≤ G^[4] g := aux_le_lem_2123 hG 3 g
    have h_step_51349 : G g ≤ G^[4] g := aux_sym_6917 (m := 1) (m' := 4) (by norm_num)
    have h_step_28395 : G g ≤ a + G^[4] g := h_step_51349.trans (Nat.le_add_left _ _)
    have h_step_54209 : k + 1 ≤ a + G^[4] g := by omega
    have h5 : 4 * (G g * (k + 1) + G g + (k + 1) + 1) ≤ G^[5] g := hG.aux_le_lem_5683 h_step_28395 h_step_54209
    have aux_sym_10106 : (2 * (G g + k + 1)) ^ 4 ≤ G^[6] g := hG.aux_sym_32 (by omega)
    have h_step_38790 : 30 * (G g + k + 1) ^ 3 ≤ (2 * (G g + k + 1)) ^ 4 := by
      have ht : 2 ≤ G g + k + 1 := by omega
      generalize G g + k + 1 = t at ht ⊢
      calc 30 * t ^ 3 ≤ 16 * t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * t) ^ 4 := by ring
    have h7 : G (30 * (G g + k + 1) ^ 3) ≤ G^[7] g := hG.aux_le_lem_6 (h_step_38790.trans aux_sym_10106)
    have hX : G g + k + 1 ≤ 30 * (G g + k + 1) ^ 3 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact aux_sym_10705 h7 (of_option_lem_24 hG hT hn (by omega) (aux_sym_10705 (by omega) hy) (h_step_21104 k).1)
  have h_step_21305 : G^[3] (G (G^[7] g * G^[7] g + G^[7] g + 2)) ≤ G^[12] g := by
    have h1 : 4 * (G^[7] g * G^[7] g + G^[7] g + G^[7] g + 1) ≤ G^[8] g :=
      hG.aux_le_lem_5683 (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have h2 : G (G^[7] g * G^[7] g + G^[7] g + 2) ≤ G^[9] g := hG.aux_le_lem_6 (by omega)
    have e : G^[3] (G^[9] g) = G^[12] g := (Function.iterate_add_apply G 3 9 g).symm
    exact (hG.mono.iterate 3 h2).trans e.le
  have h_step_42234 : mvpolyAevalDef_50 (G^[7] g) O z i :=
    aux_lem_28372 hG h_step_2522 hT hn hD hc hi fun x hx hs => star 12 (by norm_num) x hx (aux_sym_10705 h_step_21305 hs)
  obtain ⟨O', h_step_37513, hunit⟩ := h_step_8254 K O n z i hz hc hi
  have hc' : AuxNs711 O' z := (h_step_37513 0).1
  have step : ∀ a ∈ O, aux_sym_9536 (G^[7] g) z a → a ∈ O' := fun a ha hs =>
    aux_sym_6159.aux_sym_4880.aux_mem_lem_707 h_step_34781 hz h_step_42234 hc' hunit ha hs
  have h_step_33697 : y ∈ O := aux_sym_6159.aux_sym_4880.mem_of_poly_lem_15 (aeval z).toRingHom
    (fun r => aux_sym_6159.aux_sym_4880.aux_sym_8037 hc r) hgen.1 (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have h_step_5154 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact h_step_33697
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 7 (by norm_num) _ (ih (by omega)) (aux_sym_2511 k (by omega)) i
  have h_step_16277 : G g ≤ G^[7] g := aux_sym_6917 (m := 1) (by norm_num)
  have h_step_44562 : y ∈ O' := step y h_step_33697 (aux_sym_10705 h_step_16277 hy)
  have h_step_53636 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    aux_sym_6159.aux_sym_4880.eval₂_mem (aeval z).toRingHom
      (fun r => aux_sym_6159.aux_sym_4880.aux_sym_8037 hc' r) W.derivative h_step_44562
  have hquot := (h_step_12883 K O' n (G (4 * G g)) z i _ hz (h_step_37513 _) hde hgen.2.2.1).1 h_step_53636
  refine ⟨O', hAD K O' n z i hzi h_step_37513,
    h_step_36283 K O' n (G (4 * G g)) z D i y W hT hD h_step_37513 hgen hquot (fun k hk => step _ (h_step_5154 k hk) (aux_sym_2511 k hk)),
    fun x hx => ⟨fun h_step_30374 => step x h_step_30374 (aux_sym_10705 (hG.aux_sym_582 7 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := aux_mem_lem_1369 hG hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (aux_sym_10705 (aux_sym_6917 (by norm_num)) (aux_lem_21310 hG hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact aux_sym_6159.aux_sym_4880.aux_lt_lem_787 (h_step_37513 0).2.1 hq'

end aux_sym_5167.AuxNs5494
