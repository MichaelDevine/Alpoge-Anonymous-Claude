module
public import Proofs.ArtinGalois.CurvesDefsSubmoduleCoeffWitt

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section Bounds
variable {G : ℕ → ℕ}

private theorem artin_galois_le_lem_998 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (hB G hG).2.2.2.1 i j b b' hij hb

private theorem artin_galois_le_lem_1826 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (artin_galois_le_lem_998 hB hG hij le_rfl)

private theorem artin_galois_le_lem_2626 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) (i b : ℕ) : b ≤ G^[i] b :=
  artin_galois_le_lem_998 hB hG (Nat.zero_le i) le_rfl

private theorem artin_galois_le_lem_316 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {c i : ℕ} (b : ℕ) (hc : c ≤ 10 ^ 9)
    (hi : 3 ≤ i) : c ≤ G^[i] b :=
  artin_galois_le_lem_1826 hB hG (hc.trans ((hB G hG).2.2.2.2.2.1 b)) hi

private theorem artin_galois_le_lem_3184 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).1

private theorem artin_galois_le_lem_3686 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem artin_galois_le_lem_1756 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem artin_galois_le_lem_2684 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {x i b : ℕ} (k : ℕ)
    (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact artin_galois_le_lem_998 hB hG le_rfl hx

private theorem artin_galois_le_lem_1228 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {x i b : ℕ} (hx : x ≤ G^[i] b)
    (hi : 3 ≤ i) : 1 + x ≤ G^[i + 1] b :=
  artin_galois_le_lem_3184 hB hG (artin_galois_le_lem_316 hB hG b (by norm_num) hi) hx

private theorem artin_galois_le_lem_3100 (hB : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) {i : ℕ} (b : ℕ) (hi : 0 < i) :
    1 ≤ G^[i] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply']
  exact (Nat.zero_le _).trans_lt ((hB G hG).1 _)

end Bounds

private theorem artin_galois_le_lem_2498 {c : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 ≤ (c : ℝ) * (1 + X) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem convex_measure_prop_lem_1456 {c : ℕ} {X : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) : X ≤ (c : ℝ) * (1 + X) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private theorem submodule_le_of_witt_mvpoly_lem {c c' : ℕ} {X H : ℝ} (hH : 0 ≤ H) (hX : X ≤ (c' : ℝ) * (1 + H)) :
    (c : ℝ) * (1 + X) ≤ ((c * (1 + c') : ℕ) : ℝ) * (1 + H) := by
  have h1 : 1 + X ≤ (1 + (c' : ℝ)) * (1 + H) := by nlinarith
  push_cast
  calc (c : ℝ) * (1 + X) ≤ c * ((1 + c') * (1 + H)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * (1 + c') * (1 + H) := by ring

private theorem artin_galois_le_lem_530 {c c' : ℕ} {X X' : ℝ} (hc : c ≤ c') (hX : X ≤ X') (h_step_hyp_61424 : 0 ≤ X) :
    (c : ℝ) * (1 + X) ≤ (c' : ℝ) * (1 + X') :=
  mul_le_mul (by exact_mod_cast hc) (by linarith) (by linarith) (Nat.cast_nonneg _)

section ConvexMeasureNs2232
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem artin_galois_prop_lem_2054 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : CoreArithmeticNs42 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : CoreArithmeticNs42 F t y g' H' f := by
  obtain ⟨A, B, hB0, hA, h_step_hyp_16512, h_step_hyp_34548, hBc, heq⟩ := h
  exact ⟨A, B, hB0, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_hyp_16512.trans hg,
    fun i j => (h_step_hyp_34548 i j).trans hH, fun j => (hBc j).trans hH, heq⟩

private theorem artin_galois_eventually_lem_120 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) : CoreArithmeticNs42 F t y g H 1 := by
  refine ⟨1, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [AbcStatement.ht, hH]
    · simp [AbcStatement.ht, hH]
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp [AbcStatement.ht, hH]

end ConvexMeasureNs2232

private theorem artin_galois_prop_lem_2202 {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : DegreeLe P g)
    (hg : g ≤ g') : DegreeLe P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem artin_galois_eq_lem_732 : IsArtinGaloisEqPred1426 := by
  intro h_step_hyp_53560 h_step_hyp_52250 h_step_hyp_26490 h_step_hyp_106 h_step_hyp_62958 h_step_hyp_60506 h_step_hyp_24732 hRS hB hRE val_fld_256 G hG h_step_hyp_21180 F K _ _ _ _ t y P e g H
    hK hM h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622 he hH hinf hrep
  have hlift : Lift G G^[99] := ⟨hG, fun _ => le_rfl⟩
  have matrix_linear_mem_lem_1702 : Transcendental F t := hM.transcendental
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => matrix_linear_mem_lem_1702 (h ▸ isAlgebraic_zero)
  have hH₁ : (0 : ℝ) ≤ (G^[3] g : ℕ) * (1 + H) := artin_galois_le_lem_2498 hH
  obtain ⟨hΔ, h_tot_deg_le_hyp_74, h_step_hyp_22752, r, h_step_hyp_28850, h_step_hyp_49404, h_card_lt_hyp_30, h_step_hyp_56100⟩ :=
    h_step_hyp_53560 G G^[99] hlift F K P t y (G^[3] g) _ hM h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_eq_hyp_7622
  have h_step_hyp_18922 : aeval t P.discr ≠ 0 := fun h0 => matrix_linear_mem_lem_1702 ⟨P.discr, hΔ, h0⟩
  obtain ⟨h_step_hyp_17992, h_step_hyp_46072, -, -⟩ := hRE F K hK t matrix_linear_mem_lem_1702
  have h_step_hyp_24056 : h_step_hyp_17992.D t = 1 := h_step_hyp_46072 ▸ h_step_hyp_17992.prop_fld_716
  have h_le_hyp_1704 := h_step_hyp_52250 val_fld_256
  have hInt := h_step_hyp_26490 h_le_hyp_1704 F K P t y r h_step_hyp_17992.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_step_hyp_18768 h_step_hyp_24056 h_step_hyp_28850 h_card_lt_hyp_30 le_rfl
  have h_step_hyp_9172 := h_step_hyp_106 h_le_hyp_1704 F K P t y r h_step_hyp_17992.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM h_step_hyp_18768 h_step_hyp_24056 h_step_hyp_28850 h_card_lt_hyp_30 le_rfl
  have hn : P.natDegree ≤ G^[3] g := IsPolyCoeffNatDegLePred6.1
  have hδ : P.discr.natDegree ≤ G^[5] g := h_tot_deg_le_hyp_74.trans
    (artin_galois_le_lem_3686 hB hG (artin_galois_le_lem_316 hB hG g (by norm_num) (by norm_num))
      (artin_galois_le_lem_1756 hB hG le_rfl (artin_galois_le_lem_316 hB hG g (by norm_num) le_rfl)))
  have h_discr_nat_deg_le_hyp : P.natDegree * P.discr.natDegree ≤ G^[6] g :=
    artin_galois_le_lem_3686 hB hG (artin_galois_le_lem_1826 hB hG hn (by norm_num)) hδ
  have hr : r.natDegree ≤ P.discr.natDegree := natDegree_le_of_dvd h_step_hyp_49404 hΔ
  have h_eq_hyp_8478 : G^[3] g ≤ G^[6] g := artin_galois_le_lem_998 hB hG (by norm_num) le_rfl
  have h_le_hyp_344 : G^[5] g ≤ G^[6] g := artin_galois_le_lem_998 hB hG (by norm_num) le_rfl
  obtain ⟨H₂, hH₂⟩ : ∃ X : ℝ, X = (G^[99] (G^[3] g) : ℕ) * (1 + (G^[3] g : ℕ) * (1 + H)) :=
    ⟨_, rfl⟩
  rw [← hH₂] at h_step_hyp_22752 h_step_hyp_56100
  have h_le_hyp_9188 : 0 ≤ H₂ := hH₂ ▸ artin_galois_le_lem_2498 hH₁
  have h_le_hyp_12260 : height_2 P ≤ H₂ := hH₂ ▸ h_eq_hyp_7622.trans (convex_measure_prop_lem_1456 (artin_galois_le_lem_3100 hB hG _ (by norm_num)) hH₁)
  have h_step_hyp_31214 := h_step_hyp_62958 G hG h_step_hyp_21180 F K P t y r h_step_hyp_17992.D (G^[6] g) (P.natDegree * P.discr.natDegree) H₂ hM
    h_step_hyp_24056 (artin_galois_prop_lem_2202 IsPolyCoeffNatDegLePred6 h_eq_hyp_8478) h_le_hyp_12260 h_le_hyp_9188 hΔ (hδ.trans h_le_hyp_344) (hr.trans (hδ.trans h_le_hyp_344)) h_discr_nat_deg_le_hyp h_step_hyp_22752 h_step_hyp_56100
  obtain ⟨a, ha⟩ : ∃ a, a = (G^[6] g + 2) ^ 9 + 6 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x, x = G^[(G^[6] g + 2) ^ 9] (G^[6] g) := ⟨_, rfl⟩
  rw [← hg₃] at h_step_hyp_31214
  have h_step_hyp_31334 : g₃ = G^[a] g := by rw [hg₃, ha, Function.iterate_add_apply]
  have h_le_hyp_8746 : a ≤ G^[9] g := ha ▸ artin_galois_le_lem_3184 hB hG
    (artin_galois_le_lem_1756 hB hG
      (artin_galois_le_lem_3184 hB hG le_rfl (artin_galois_le_lem_316 hB hG g (by norm_num) (by norm_num)))
      (artin_galois_le_lem_316 hB hG g (by norm_num) (by norm_num)))
    (artin_galois_le_lem_316 hB hG g (by norm_num) (by norm_num))
  have h_le_hyp_9924 : 7 ≤ a := by
    have : 1 ≤ (G^[6] g + 2) ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  have h_step_hyp_49526 : G^[7] g ≤ g₃ := h_step_hyp_31334 ▸ artin_galois_le_lem_998 hB hG h_le_hyp_9924 le_rfl
  obtain ⟨H₃, h_le_hyp_5880⟩ : ∃ X : ℝ, X = (g₃ : ℝ) * (1 + H₂) := ⟨_, rfl⟩
  rw [← h_le_hyp_5880] at h_step_hyp_31214
  have h_le_hyp_14794 : 0 ≤ H₃ := h_le_hyp_5880 ▸ artin_galois_le_lem_2498 h_le_hyp_9188
  have h_le_hyp_1478 : 1 ≤ g₃ := (artin_galois_le_lem_3100 hB hG g (by norm_num : 0 < 7)).trans h_step_hyp_49526
  have h_le_hyp_11384 : height_2 P ≤ H₃ := h_le_hyp_5880 ▸ h_le_hyp_12260.trans (convex_measure_prop_lem_1456 h_le_hyp_1478 h_le_hyp_9188)
  have h_step_hyp_29800 : G^[3] g ≤ g₃ := (artin_galois_le_lem_998 hB hG (by norm_num) le_rfl).trans h_step_hyp_49526
  have hSp := h_step_hyp_60506 G G^[99] hlift F K P t y e g₃ H₃ (Fin P.natDegree × Fin (2 * P.discr.natDegree))
    (fun p => IsAbsPropPred64 h_step_hyp_17992.D t r P.natDegree (P.natDegree * P.discr.natDegree)
      (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) hK hM h_step_hyp_18768 (artin_galois_prop_lem_2202 IsPolyCoeffNatDegLePred6 h_step_hyp_29800) h_le_hyp_11384
    (he.trans h_step_hyp_29800) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact (artin_galois_le_lem_3686 hB hG (artin_galois_le_lem_1826 hB hG hn (by norm_num))
        (artin_galois_le_lem_3686 hB hG (artin_galois_le_lem_316 hB hG g (by norm_num) (by norm_num)) hδ)).trans h_step_hyp_49526)
    hinf hrep (fun p => ⟨hInt _ (C (X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)) (by
        rw [mul_div_cancel₀ _ h_step_hyp_18922, eval₂_mul, eval₂_C, eval₂_X_pow]
        simp), h_step_hyp_31214 _ _ p.2.2 p.1.2⟩)
    (fun x hx => by
      obtain ⟨A, c, hx⟩ := h_step_hyp_9172 x hx
      refine ⟨A, fun p => c p.1 p.2, ?_⟩
      rw [hx, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range])
  choose s hs using hSp
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j < P.natDegree,
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ (e * P.natDegree)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, e * P.natDegree = e * j + k :=
      ⟨_, (Nat.add_sub_cancel' (Nat.mul_le_mul_left e hj.le)).symm⟩
    have hinv : IsIntegral (Algebra.adjoin F {t⁻¹}) t⁻¹ :=
      isIntegral_algebraMap (R := Algebra.adjoin F {t⁻¹}) (A := K)
        (x := ⟨t⁻¹, Algebra.self_mem_adjoin_singleton F _⟩)
    have heq : y ^ j / t ^ (e * P.natDegree) = (y / t ^ e) ^ j * t⁻¹ ^ k := by
      rw [hk, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
    rw [heq]
    exact (hinf.pow j).mul (hinv.pow k)
  obtain ⟨𝓑, h_step_hyp_8702, hint, h_step_hyp_63148, hdl, h_step_hyp_2520, h_step_hyp_25822⟩ :=
    h_step_hyp_24732 hRE F K P t y (e * P.natDegree) s hK hM h_step_hyp_18768 deriv_coeff_nat_deg_le_lem_6
      (fun d _ => ⟨fun b hb => ((hs d).2.1 b hb).1, (hs d).2.2⟩)
  subst h_step_hyp_8702
  have h_le_hyp_4568 : e * P.natDegree ≤ G^[4] g :=
    artin_galois_le_lem_3686 hB hG he hn
  obtain ⟨g₄, hg₄⟩ : ∃ x, x = G^[99] (g₃ + e * P.natDegree) := ⟨_, rfl⟩
  have h_nat_deg_le_hyp_42 : g₃ + e * P.natDegree ≤ g₄ := hg₄ ▸ artin_galois_le_lem_2626 hB hG _ _
  obtain ⟨H₄, h_le_hyp_8272⟩ : ∃ X : ℝ, X = (g₄ : ℝ) * (1 + H₃) := ⟨_, rfl⟩
  have h_le_hyp_6982 : 0 ≤ H₄ := h_le_hyp_8272 ▸ artin_galois_le_lem_2498 h_le_hyp_14794
  have h_le_hyp_10688 : 1 ≤ g₄ := h_le_hyp_1478.trans (le_of_add_le_left h_nat_deg_le_hyp_42)
  have h_le_hyp_6292 : height_2 P ≤ H₄ := h_le_hyp_8272 ▸ h_le_hyp_11384.trans (convex_measure_prop_lem_1456 h_le_hyp_10688 h_le_hyp_14794)
  have h_step_hyp_60152 : G^[3] g ≤ g₄ := h_step_hyp_29800.trans (le_of_add_le_left h_nat_deg_le_hyp_42)
  have h_eq_hyp_2938 := (hRS G G^[99] hlift F K 𝓑 P y g₄ H₄ hK hM h_step_hyp_18768 (artin_galois_prop_lem_2202 IsPolyCoeffNatDegLePred6 h_step_hyp_60152) h_le_hyp_6292
    (fun l => (hdl l).trans (le_of_add_le_right h_nat_deg_le_hyp_42))).1
  obtain ⟨h_step_hyp_45706, h_le_hyp_11012⟩ : ∃ x, x = G^[99] g₄ := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_58202, h_step_hyp_61850⟩ : ∃ X : ℝ, X = (h_step_hyp_45706 : ℝ) * (1 + H₄) := ⟨_, rfl⟩
  rw [← h_le_hyp_11012, ← h_step_hyp_61850] at h_eq_hyp_2938
  have h_le_hyp_12546 : g₄ ≤ h_step_hyp_45706 := h_le_hyp_11012 ▸ artin_galois_le_lem_2626 hB hG _ _
  have h_le_hyp_12178 : 0 ≤ h_step_hyp_58202 := h_step_hyp_61850 ▸ artin_galois_le_lem_2498 h_le_hyp_6982
  have h_le_hyp_858 : 1 ≤ h_step_hyp_45706 := h_le_hyp_10688.trans h_le_hyp_12546
  have h_le_hyp_12396 : height_2 P ≤ h_step_hyp_58202 := h_step_hyp_61850 ▸ h_le_hyp_6292.trans (convex_measure_prop_lem_1456 h_le_hyp_858 h_le_hyp_6982)
  have h_step_hyp_884 : ∀ l, CoreArithmeticNs42 F 𝓑.t y h_step_hyp_45706 h_step_hyp_58202 (𝓑.ω l) := by
    intro l
    by_cases hl : l = 0
    · rw [hl, h_step_hyp_2520]
      exact artin_galois_eventually_lem_120 h_le_hyp_12178
    · obtain ⟨b, hb, heq⟩ := h_step_hyp_25822 l hl
      rw [heq]
      have h_step_hyp_3412 : G^[99] (g₃ + 𝓑.d l) ≤ g₄ :=
        hg₄ ▸ artin_galois_le_lem_998 hB hG le_rfl (Nat.add_le_add_left (hdl l) _)
      exact h_eq_hyp_2938 b (artin_galois_prop_lem_2054 ((hs _).2.1 b hb).2 h_step_hyp_3412 (h_le_hyp_8272 ▸ artin_galois_le_lem_530 h_step_hyp_3412 le_rfl h_le_hyp_14794))
  have h_eq_hyp_9492 := (hRS G G^[99] hlift F K 𝓑 P y h_step_hyp_45706 h_step_hyp_58202 hK hM h_step_hyp_18768
    (artin_galois_prop_lem_2202 IsPolyCoeffNatDegLePred6 (h_step_hyp_60152.trans h_le_hyp_12546)) h_le_hyp_12396
    (fun l => ((hdl l).trans (le_of_add_le_right h_nat_deg_le_hyp_42)).trans h_le_hyp_12546)).2 h_step_hyp_884
  obtain ⟨h_step_hyp_39168, h_le_hyp_6324⟩ : ∃ x, x = G^[99] h_step_hyp_45706 := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_9106, h_step_hyp_32336⟩ : ∃ X : ℝ, X = (h_step_hyp_39168 : ℝ) * (1 + h_step_hyp_58202) := ⟨_, rfl⟩
  rw [← h_le_hyp_6324, ← h_step_hyp_32336] at h_eq_hyp_9492
  have h_le_hyp_5744 : h_step_hyp_45706 ≤ h_step_hyp_39168 := h_le_hyp_6324 ▸ artin_galois_le_lem_2626 hB hG _ _
  have h_le_hyp_376 : h_step_hyp_58202 ≤ h_step_hyp_9106 := h_step_hyp_32336 ▸ convex_measure_prop_lem_1456 (h_le_hyp_858.trans h_le_hyp_5744) h_le_hyp_12178
  have matrix_eq_zero_lem_168 : ∀ x k, x ≤ G^[a + k] g → k ≤ 307 → x ≤ jump G g := by
    intro x k hx hk
    have hk' : k ≤ G^[9] g := artin_galois_le_lem_316 hB hG g (hk.trans (by norm_num)) (by norm_num)
    have hak : a + k ≤ G^[99] g :=
      artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_3184 hB hG h_le_hyp_8746 hk') (by norm_num)
    exact hx.trans (artin_galois_le_lem_998 hB hG hak le_rfl)
  have hc₁ : G^[3] g ≤ G^[a] g := artin_galois_le_lem_998 hB hG (by omega) le_rfl
  have hc₂ : G^[99] (G^[3] g) * (1 + G^[3] g) ≤ G^[a + 103] g :=
    artin_galois_le_lem_3686 hB hG (artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_2684 hB hG 99 (le_refl (G^[3] g)))
      (by omega)) (artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_1228 hB hG hc₁ (by omega)) (by omega))
  have hc₃ : g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)) ≤ G^[a + 105] g :=
    artin_galois_le_lem_3686 hB hG (artin_galois_le_lem_1826 hB hG h_step_hyp_31334.le (by omega))
      (artin_galois_le_lem_1228 hB hG hc₂ (by omega))
  have h_le_hyp_13422 : g₄ ≤ G^[a + 106] g := by
    rw [hg₄]
    refine artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_2684 hB hG 99 (artin_galois_le_lem_3184 hB hG h_step_hyp_31334.le
      (artin_galois_le_lem_1826 hB hG h_le_hyp_4568 (by omega)))) (by omega)
  have hc₄ : g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))) ≤ G^[a + 107] g :=
    artin_galois_le_lem_3686 hB hG h_le_hyp_13422 (artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_1228 hB hG hc₃ (by omega)) (by omega))
  have h_le_hyp_14698 : h_step_hyp_45706 ≤ G^[a + 206] g := by
    rw [h_le_hyp_11012]
    exact artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_2684 hB hG 99 h_le_hyp_13422) (by omega)
  have h_step_hyp_29520 : h_step_hyp_45706 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)))) ≤ G^[a + 207] g :=
    artin_galois_le_lem_3686 hB hG h_le_hyp_14698 (artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_1228 hB hG hc₄ (by omega)) (by omega))
  have h_le_hyp_592 : h_step_hyp_39168 ≤ G^[a + 306] g := by
    rw [h_le_hyp_6324]
    exact artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_2684 hB hG 99 h_le_hyp_14698) (by omega)
  have h_ne_zero_hyp_1800 : h_step_hyp_39168 * (1 + h_step_hyp_45706 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) ≤
      G^[a + 307] g :=
    artin_galois_le_lem_3686 hB hG h_le_hyp_592 (artin_galois_le_lem_1826 hB hG (artin_galois_le_lem_1228 hB hG h_step_hyp_29520 (by omega)) (by omega))
  have h_ne_zero_hyp_124 : h_step_hyp_9106 ≤ ((h_step_hyp_39168 * (1 + h_step_hyp_45706 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) :
      ℕ) : ℝ) * (1 + H) := by
    rw [h_step_hyp_32336]; refine submodule_le_of_witt_mvpoly_lem hH ?_
    rw [h_step_hyp_61850]; refine submodule_le_of_witt_mvpoly_lem hH ?_
    rw [h_le_hyp_8272]; refine submodule_le_of_witt_mvpoly_lem hH ?_
    rw [h_le_hyp_5880]; refine submodule_le_of_witt_mvpoly_lem hH ?_
    rw [hH₂]; exact submodule_le_of_witt_mvpoly_lem hH le_rfl
  have h_le_hyp_15222 : h_step_hyp_9106 ≤ (jump G g : ℝ) * (1 + H) :=
    h_ne_zero_hyp_124.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast matrix_eq_zero_lem_168 _ _ h_ne_zero_hyp_1800 le_rfl) (by linarith))
  have h_step_hyp_36114 : h_step_hyp_39168 ≤ jump G g := matrix_eq_zero_lem_168 _ _ h_le_hyp_592 (by norm_num)
  have hcard : Fintype.card 𝓑.WittSubspaceNs16 ≤ P.natDegree * (e * P.natDegree) := by
    have hm : 𝓑.m + 1 = P.natDegree := by
      rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    rw [Fintype.card_sigma]
    calc ∑ l, Fintype.card (Fin (𝓑.d l - 1)) ≤ ∑ _l : Fin (𝓑.m + 1), e * P.natDegree :=
          Finset.sum_le_sum fun l _ => by
            rw [Fintype.card_fin]
            exact (Nat.sub_le _ _).trans (hdl l)
      _ = (𝓑.m + 1) * (e * P.natDegree) := by simp
      _ = P.natDegree * (e * P.natDegree) := by rw [hm]
  refine ⟨𝓑, rfl, hint, h_step_hyp_63148, hcard.trans (matrix_eq_zero_lem_168 _ 0 ?_ (by norm_num)),
    fun l => (hdl l).trans (matrix_eq_zero_lem_168 _ 0 (artin_galois_le_lem_1826 hB hG h_le_hyp_4568 (by omega)) (by norm_num)),
    fun l => ⟨artin_galois_prop_lem_2054 (h_step_hyp_884 l) ((h_le_hyp_5744.trans h_step_hyp_36114)) (h_le_hyp_376.trans h_le_hyp_15222),
      artin_galois_prop_lem_2054 (h_eq_hyp_9492.1 l) h_step_hyp_36114 h_le_hyp_15222⟩, fun l l' b j => (h_eq_hyp_9492.2 l l' b j).trans h_le_hyp_15222⟩
  exact artin_galois_le_lem_1826 hB hG
    (artin_galois_le_lem_3686 hB hG (artin_galois_le_lem_1826 hB hG hn (by norm_num)) h_le_hyp_4568) (by omega)

end Corollaries.Curves
