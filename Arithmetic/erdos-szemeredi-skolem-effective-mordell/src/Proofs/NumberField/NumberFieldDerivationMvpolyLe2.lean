import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation6
import Proofs.Derivation.DerivationMvpolyMatrixLe3
import Proofs.NumberField.NumberFieldFinrankNormLe

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial NumberField Module Height aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs416
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)

private theorem aux_le_lem_5722 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem aux_eq_lem_14377 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x : K}
    (hx : x ∈ z.A) (m : ℕ) : z.val (x ^ m) = z.val x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, aux_lem_319]
  | succ k ih => rw [pow_succ, aux_lem_585 z (pow_mem hx k) hx, ih, pow_succ]

private theorem aux_lem_4993 {K F : Type} [Field K] [Field F] (z : aux_sym_5167.V.AuxStruct13 K F) {x : K}
    (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← aux_lem_585 z hx hx', mul_inv_cancel₀ h0, aux_lem_319]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem aux_le_lem_6726 {F : Type} [Field F] [NumberField F] (hl : AuxNs1230)
    (w : aux_sym_9762 F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

private theorem aux_lem_12972 (N : ℕ+) {S S' : ℕ} (h : S ≤ S') : aux_sym_7170 N S ∣ aux_sym_7170 N S' := by
  unfold aux_sym_7170
  have h1 : aux_decl_18 (2 ^ S) ∣ aux_decl_18 (2 ^ S') :=
    PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h))
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left N h1) S).trans (pow_dvd_pow _ h)

private theorem aux_lem_12673 {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ}
    (h : 𝒢.AuxNs1374 a X L k) (hL : L ≤ L') (hle : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) :
    𝒢.AuxNs1374 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs => h.2.2.2 H hH
    (aux_lem_30828 (by have := h.2.2.1; omega) le_rfl (aux_sym_7553 hle) hs)⟩

private theorem aux_lt_lem_971 (L : ℕ) : L < size L :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem norm_le_of_number_field_lem_3 (hl : AuxNs1230) (h_step_3579 : derivationMvpolyLogDef) (hT : auxDef_11788)
    {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) {a L s m : ℕ} {t : Fin s → 𝒢.K}
    {f σ : 𝒢.K} (hP : 𝒢.AuxNs1374 a 2 L 3) (hs : s < a) (aux_sym_10627 : m ≤ a) (ht : ∀ j, 𝒢.aux_sym_8954 2 L (t j))
    (hf : 𝒢.aux_sym_8954 2 L f) (hσ : 𝒢.aux_sym_8954 2 L σ)
    (h_step_6366 : ∀ O : ValuationSubring 𝒢.K, AuxNs711 O t → σ * f ^ m ∈ O) (w : aux_sym_9762 F) (N : ℕ+)
    (hw : ∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) :
    w.norm (𝒢.z.val σ * 𝒢.z.val f ^ m) ≤ w.bound (aux_sym_7170 N (size (L + aux_sym_4185 a 5))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  have ha : 0 < a := by omega
  have h_step_4123 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) = m + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have h_step_41736 : aux_sym_270 2 (size L) (monomial d (1 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial d one_ne_zero, hd]
      have := aux_lt_lem_971 L
      omega
    · simp only [mvpolyCoeffSumDef_18, support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        coeff_monomial, ite_true, Int.natAbs_one]
      exact Nat.one_le_two_pow
  have hden : aeval ![σ, f] (monomial d (1 : ℤ)) = σ * f ^ m := by
    simp [d, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hb : 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 1) (σ * f ^ m) := by
    have h := (h_step_3579 F 𝒢 a 2 L).2.2.2.1 (Fin 2) ![σ, f] (monomial d 1) hsa h_step_4123 le_rfl
      (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
      (fun l => by fin_cases l <;> simpa) h_step_41736
    rwa [hden] at h
  have aux_sym_1515 : 𝒢.z.val (σ * f ^ m) = 𝒢.z.val σ * 𝒢.z.val f ^ m := by
    rw [aux_lem_585 𝒢.z hσ.1 (pow_mem hf.1 m), aux_eq_lem_14377 𝒢.z hf.1]
  rw [← aux_sym_1515]
  by_cases aux_sym_989 : σ * f ^ m = 0
  · rw [aux_sym_989, aux_sym_290, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  have hc1 := aux_lt_lem_312 a 1
  have h_step_19645 : 2 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := aux_le_lem_4508 a 1
  have h_step_32226 : 2 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_4508 a 2
  have h_step_31210 : 2 * aux_sym_4185 a 3 ≤ aux_sym_4185 a 4 := aux_le_lem_4508 a 3
  have h_step_24101 : 2 * aux_sym_4185 a 4 ≤ aux_sym_4185 a 5 := aux_le_lem_4508 a 4
  have hR1 : 𝒢.AuxNs1374 a 2 (L + aux_sym_4185 a 1) 0 := aux_lem_12673 𝒢 hP (by omega) (by rw [aux_eq_lem_4160]; omega)
  have h_step_45370 : 𝒢.aux_sym_8954 2 (L + aux_sym_4185 a 1 + 1) (σ * f ^ m)⁻¹ :=
    ((h_step_3579 F 𝒢 a 2 (L + aux_sym_4185 a 1)).2.2.2.2.1 _ hR1 hb).2
  have h_step_2433 : 𝒢.AuxNs1374 a 2 (L + aux_sym_4185 a 1 + 1) 0 :=
    aux_lem_12673 𝒢 hP (by omega) (by rw [aux_eq_lem_4160]; omega)
  obtain ⟨-, -, hT'⟩ := hT F (Fin s) (Fin 1) 𝒢 a (L + aux_sym_4185 a 1 + 1) t (fun _ => (σ * f ^ m)⁻¹) h_step_2433
    (by simp only [Fintype.card_fin]; omega)
    (fun j => 𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (ht j)) (fun _ => h_step_45370)
    (fun O hO => ⟨0, aux_le_lem_5722 O (inv_ne_zero aux_sym_989)
      (by rw [inv_inv]; exact h_step_6366 O hO)⟩) w N hw
  obtain ⟨hinv, aux_sym_8036⟩ := aux_lem_4993 𝒢.z hb.1 h_step_45370.1 aux_sym_989
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (𝒢.z.val (σ * f ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => aux_sym_8036 (((hN w _ 0).2.2.2.1).1 h.symm)
  rw [← div_eq_mul_inv, one_le_div hpos] at hT'
  exact hT'.trans (aux_le_lem_6726 hl w (aux_lem_12972 N
    (aux_sym_7553 (show L + aux_sym_4185 a 1 + 1 + aux_sym_4185 a 4 ≤ L + aux_sym_4185 a 5 by omega))))

private theorem mvpoly_poly_eq_of_option_lem {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [Derivation.leibniz, hp, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some] <;> ring

private theorem aeval_eval_of_mvpoly_lem_8 {σ F : Type} [Field F] (w : σ → F) (y : F)
    (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem finrank_le_of_number_field_lem_12 (h_step_3579 : derivationMvpolyLogDef) (h_step_29959 : auxDef_230) (h_step_14542 : AuxNs3435)
    {G : ℕ → ℕ} (hR : AuxNs5666.AuxNs1919 G) {F : Type} [Field F] [NumberField F] (𝒢 : Germ F)
    {a L : ℕ} (hP : 𝒢.AuxNs1374 a 2 L 3) (ha : 0 < a) {σ : Fin (𝒢.s + 1) → 𝒢.K}
    (hσ : ∀ l, 𝒢.aux_sym_8954 2 L (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) (i : Fin 𝒢.s) :
    logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      G (size (L + 1 + aux_sym_4185 a 1 + aux_sym_4185 a 2)) *
        (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) := by
  classical
  set r : Fin 𝒢.s → 𝒢.K := fun l => σ l.succ / σ 0 with h_step_19755
  have h_step_4123 : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  have hc1 := aux_lt_lem_312 a 1
  have h_step_19645 : 2 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := aux_le_lem_4508 a 1
  have h_step_32226 : 2 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_4508 a 2
  have h_step_12408 : 𝒢.AuxNs1374 a 2 L 0 := 𝒢.aux_lem_20275 (by norm_num) hP
  have h_step_6343 := (h_step_3579 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) h_step_12408 (hσ 0)
  have hr : ∀ l, 𝒢.aux_sym_8954 2 (L + 1 + aux_sym_4185 a 1) (r l) := fun l => by
    have h := aux_lem_30819 𝒢 (h_step_3579 F 𝒢 a 2 (L + 1)).2.2.2.1 hsa ha (by omega) le_rfl
      (𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (hσ l.succ)) h_step_6343.2
    simpa [h_step_19755, div_eq_mul_inv] using h
  have h_step_49090 : 𝒢.AuxNs1374 a 2 (L + 1 + aux_sym_4185 a 1) 2 := aux_lem_12673 𝒢 hP (by omega) (by omega)
  have h_step_15907 : 𝒢.aux_sym_8954 2 (L + 1 + aux_sym_4185 a 1) (𝒢.T i) :=
    𝒢.aux_sym_8761 (by norm_num) le_rfl (by omega) (((h_step_3579 F 𝒢 a 2 L).2.1 le_rfl).2 i)
  have aux_sym_2511 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (r b) = 0) → d (𝒢.T i) = 0 := by
    intro d hd
    have hli : LinearIndependent 𝒢.K fun b j => 𝒢.D j (r b) := ((h_step_29959 F 𝒢 (Fin 𝒢.s) r).1).1 hind
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b j => 𝒢.D j (r b)
    have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hM
    have hsum := (h_step_3579 F 𝒢 a 2 L).2.2.1 d
    have aux_sym_6589 : M.mulVec (fun j => d (𝒢.T j)) = M.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext b
      have h : d (r b) = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
        have h1 : ⇑(∑ j, d (𝒢.T j) • 𝒢.D j) = ∑ j, ⇑(d (𝒢.T j) • 𝒢.D j) :=
          map_sum Derivation.coeFnAddMonoidHom _ _
        calc d (r b) = (∑ j, d (𝒢.T j) • 𝒢.D j) (r b) := by rw [← hsum]
          _ = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
            rw [h1, Finset.sum_apply]
            simp [Derivation.smul_apply]
      rw [hd b] at h
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact congrFun (hinj aux_sym_6589) i
  obtain ⟨P, hPs, hPe, h_step_28935⟩ := (h_step_29959 F 𝒢 (Fin 𝒢.s) r).2 a 2 (L + 1 + aux_sym_4185 a 1) (𝒢.T i) h_step_49090 hind hr
    h_step_15907 aux_sym_2511
  set g₀ := size (L + 1 + aux_sym_4185 a 1 + aux_sym_4185 a 2) with hg₀
  have hbdd : aux_sym_388 g₀ P := ⟨hPs.1, hPs.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_45595, -⟩ :=
    h_step_14542 (Fin 𝒢.s) (Fin 𝒢.s) g₀ g₀ 0 0
  set R := optionEquivLeft ℤ (Fin 𝒢.s) P
  set w : Fin 𝒢.s → F := 𝒢.z.val ∘ r with h_step_21501
  set x := 𝒢.z.val (𝒢.T i)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim (𝒢.T i) r ∈ 𝒢.z.A := by
    rintro (_ | l)
    · exact 𝒢.mem i
    · exact (hr l).1
  have h_step_55675 : (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (𝒢.T i) r)) = fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  have aux_sym_5102 : R.eval₂ (aeval w).toRingHom x = 0 := by
    rw [aeval_eval_of_mvpoly_lem_8, ← h_step_55675]
    have h := (aux_sym_10227 𝒢.z _ hmem P).2
    rw [hPe, aux_sym_290] at h
    exact h.symm
  have h_step_36023 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    apply h_step_28935
    rw [h_step_55675, ← aeval_eval_of_mvpoly_lem_8, mvpoly_poly_eq_of_option_lem, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := aux_sym_3246 (k + 1)
    rw [Polynomial.coeff_derivative]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hk, zero_mul, zero_mul]
  have h := hR g₀ F (Fin 𝒢.s) w x R (h_step_45595 P hbdd) h_step_36023 aux_sym_5102
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hG : (0 : ℝ) ≤ G g₀ := Nat.cast_nonneg _
  simp only [aux_sym_4157.ht, ← Finset.sum_div] at h
  have h' : logHeight₁ x ≤ G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ x ≤ G g₀ * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (𝒢.z.val ∘ σ) := fun l => by
    have hq : w l = 𝒢.z.val (σ l.succ) / 𝒢.z.val (σ 0) := by
      simp only [h_step_21501, h_step_19755, Function.comp_apply, div_eq_mul_inv]
      rw [aux_lem_585 𝒢.z (hσ l.succ).1 h_step_6343.2.1, (aux_lem_4993 𝒢.z (hσ 0).1 h_step_6343.2.1 h0).1]
    rw [hq, logHeight₁_div_eq_logHeight]
    have he : ![𝒢.z.val (σ l.succ), 𝒢.z.val (σ 0)] = (𝒢.z.val ∘ σ) ∘ ![l.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin 𝒢.s, logHeight (𝒢.z.val ∘ σ) :=
          Finset.sum_le_sum fun l _ => hw l
      _ = 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by simp
  exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hG)

private theorem aux_le_lem_1607 {a L n m k : ℕ} (h_step_4123 : a ≤ L) (hn : n ≤ a) (hm : m ≤ a)
    (hk : k ≤ (size (L + 1 + aux_sym_4185 a 1 + aux_sym_4185 a 2) + 2) ^ 11 ^ 18) :
    n * k * (n * m + 1) ≤ size (L + aux_sym_4185 a 3) := by
  set M := L + 1 + aux_sym_4185 a 1 + aux_sym_4185 a 2 with h_step_20107
  have h_step_50112 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hE : size M + 2 ≤ 2 ^ (2 ^ M + 1) := by
    have h2 : 2 ≤ 2 ^ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h_step_50112
    unfold size
    rw [pow_succ]
    omega
  have h_step_11541 : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  have hk' : k ≤ 2 ^ 2 ^ (M + 64) := by
    have aux_sym_4200 : (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 64) := by
      calc (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 1) * 2 ^ 63 :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) h_step_11541
        _ = 2 ^ (M + 64) := by rw [← pow_add]
    calc k ≤ (2 ^ (2 ^ M + 1)) ^ 11 ^ 18 := hk.trans (Nat.pow_le_pow_left hE _)
      _ = 2 ^ ((2 ^ M + 1) * 11 ^ 18) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) aux_sym_4200
  have hnm : n * (n * m + 1) ≤ 2 ^ (3 * a) := by
    have aux_sym_2090 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n * (n * m + 1) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (a + 1) ^ 3 := by ring
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left aux_sym_2090 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have h3a : 3 * a ≤ 2 ^ (M + 64) := by
    have haM : a ≤ M := by omega
    have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 2 ^ M * 4 ≤ 2 ^ (M + 64) := by
      calc 2 ^ M * 4 = 2 ^ (M + 2) := by rw [pow_add 2 M 2]; norm_num
        _ ≤ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : M + 65 ≤ L + aux_sym_4185 a 3 := by
    have h_step_19645 : 2 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 2 := aux_le_lem_4508 a 1
    have h_step_32226 : 2 * aux_sym_4185 a 2 ≤ aux_sym_4185 a 3 := aux_le_lem_4508 a 2
    have hc1 : 1000 ≤ aux_sym_4185 a 1 := by
      simp only [aux_sym_4185, pow_one]
      omega
    omega
  calc n * k * (n * m + 1) = n * (n * m + 1) * k := by ring
    _ ≤ 2 ^ (3 * a) * 2 ^ 2 ^ (M + 64) := Nat.mul_le_mul hnm hk'
    _ = 2 ^ (3 * a + 2 ^ (M + 64)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ (M + 65) := by
        have h_step_4553 : 2 ^ (M + 65) = 2 ^ (M + 64) * 2 := pow_succ 2 (M + 64)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = size (M + 65) := rfl
    _ ≤ size (L + aux_sym_4185 a 3) := aux_sym_7553 hM

private theorem aux_le_lem_4070 {A H Λ d ℓ m s Q S : ℝ} (hsum : A ≤ s * (Q * (d + s * H)))
    (h₁ : H ≤ m * Λ + 2 * d * ℓ) (h₂ : -(2 * d * ℓ) ≤ m * Λ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hS : s * Q * (s * m + 1) ≤ S) :
    A ≤ S * (Λ + d * (1 + 2 * ℓ)) := by
  have h_step_931 : 0 ≤ d * ℓ := mul_nonneg hd hℓ
  have hu : 0 ≤ Λ + 2 * d * ℓ := by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hΛ.le)]
  have hH : H ≤ m * (Λ + 2 * d * ℓ) := by nlinarith [mul_nonneg h_step_931 (sub_nonneg.2 hm)]
  have h_step_1917 : 0 ≤ s * Q := mul_nonneg hs hQ
  have aux_sym_4595 : 0 ≤ s * m := mul_nonneg hs (by linarith)
  have h_step_22712 : s * Q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s * m + 1) h_step_1917]
  have h_step_39348 : s * Q * (s * m) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s * m ≤ s * m + 1) h_step_1917]
  calc A ≤ s * (Q * (d + s * H)) := hsum
    _ = s * Q * d + s * Q * s * H := by ring
    _ ≤ s * Q * d + s * Q * s * (m * (Λ + 2 * d * ℓ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg h_step_1917 hs)]
    _ = s * Q * d + s * Q * (s * m) * (Λ + 2 * d * ℓ) := by ring
    _ ≤ S * d + S * (Λ + 2 * d * ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right h_step_22712 hd, mul_le_mul_of_nonneg_right h_step_39348 hu]
    _ = S * (Λ + d * (1 + 2 * ℓ)) := by ring

theorem aux_sym_1887 : AuxNs3594 := by
  intro hl hF h_step_14542 hR h_step_3579 h_step_29959 hT F _ _ 𝒢 a L q s m t f σ hP hs hm₀ aux_sym_10627 ht hf hσ h_step_41279 hind h_step_6366 c N
    hc
  classical
  have ha : 0 < a := by omega
  have hb : ∀ (w : aux_sym_9762 F) l, w.norm ((𝒢.z.val ∘ σ) l * (fun i => 𝒢.z.val (f i)) (c w) ^ m) ≤
      w.bound (aux_sym_7170 N (size (L + aux_sym_4185 a 5))) := fun w l =>
    norm_le_of_number_field_lem_3 hl h_step_3579 hT 𝒢 hP hs aux_sym_10627 (ht (c w)) (hf (c w)).2 (hσ l)
      (fun O hO => h_step_6366 (c w) O hO l) w N (hc w)
  have h_step_12408 : 𝒢.AuxNs1374 a 2 L 0 := 𝒢.aux_lem_20275 (by norm_num) hP
  have h_step_4729 : 𝒢.z.val (σ 0) ≠ 0 := ((h_step_3579 F 𝒢 a 2 L).2.2.2.2.1 (σ 0) h_step_12408 (hσ 0)).1 h_step_41279
  have hβ : ∀ i, 𝒢.z.val (f i) ≠ 0 := fun i =>
    ((h_step_3579 F 𝒢 a 2 L).2.2.2.2.1 (f i) h_step_12408 (hf i).2).1 (hf i).1
  obtain ⟨h₁, h₂⟩ := aux_sym_5167.AuxNs416.AuxNs3594.finrank_norm_le_of_number_field_lem_10 hl (𝒢.z.val ∘ σ)
    (fun i => 𝒢.z.val (f i)) c _ h_step_4729 hβ hb
  have h_step_50127 : AuxNs5666.AuxNs1919 (aux_sym_6031 0)^[9] := hR 0 (aux_sym_6031 0) (aux_sym_6031 0)^[9] ⟨(hF 0).1, fun _ => le_rfl⟩
  have h_step_40667 := fun i => finrank_le_of_number_field_lem_12 h_step_3579 h_step_29959 h_step_14542 h_step_50127 𝒢 hP ha hσ h_step_41279 hind i
  have hk := (hF 0).2.1 9 (size (L + 1 + aux_sym_4185 a 1 + aux_sym_4185 a 2))
  rw [zero_add, zero_add, show 2 * 9 = 18 from rfl] at hk
  have hnum := aux_le_lem_1607 (n := 𝒢.s) hP.2.1 hP.1 aux_sym_10627 hk
  have h_step_8939 := (Nat.cast_le (α := ℝ)).2 hnum
  push_cast at h_step_8939
  generalize (aux_sym_6031 0)^[9] (size (L + 1 + aux_sym_4185 a 1 + aux_sym_4185 a 2)) = Q at h_step_40667 h_step_8939
  clear hk hnum h_step_50127 hb
  have hsum : ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      𝒢.s * ((Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ))) := by
    calc ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
          ∑ _i : Fin 𝒢.s, (Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) :=
          Finset.sum_le_sum fun i _ => h_step_40667 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact aux_le_lem_4070 hsum h₁ h₂ (by exact_mod_cast hm₀) (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_step_8939

end aux_sym_5167.V.AuxNs1303
