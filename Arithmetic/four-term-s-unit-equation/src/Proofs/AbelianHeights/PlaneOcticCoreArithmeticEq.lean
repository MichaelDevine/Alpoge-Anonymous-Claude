import Proofs.WittSubspace.FieldWittSubspace646
import Proofs.AbelianHeights.PlaneOcticCoreArithmeticNs2126

noncomputable section

namespace Arithmetic2.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic2.LevelSeven Arithmetic2.LevelSeven.Field Arithmetic2.ArtinGaloisNs304 Arithmetic2.ArtinGaloisNs780

namespace AbelianHeightsNs310

theorem core_arithmetic_eq_lem_7242 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Fin 4 → R) :
    f (abelianHeightsDef_30 u) = abelianHeightsDef_30 (f ∘ u) := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem abelian_heights_eq_lem_1788 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    abelianHeightsDef_30 (c • u) = c ^ 8 * abelianHeightsDef_30 u := by
  simp only [abelianHeightsDef_30, sum_eq_lem_856, Pi.smul_apply, smul_eq_mul]
  ring

theorem abs_eq_zero_lem_312 {F : Type} [Field F] [CharZero F] (j : Fin 3) :
    {r : F | abelianHeightsDef_30 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ derivDef_2 j) = 0}.Finite := by
  let V : Fin 4 → Polynomial F := ![Polynomial.C 2, -1, Polynomial.X, -1 - Polynomial.X]
  let p : Polynomial F := abelianHeightsDef_30 (V ∘ derivDef_2 j)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r : F, p.eval r = abelianHeightsDef_30 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ derivDef_2 j) := by
    intro r
    have h := core_arithmetic_eq_lem_7242 (Polynomial.evalRingHom r) (V ∘ derivDef_2 j)
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize derivDef_2 j i = k
    fin_cases k <;> simp [V]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := matrix_linear_eq_of_mvpoly_poly_lem_12 1
    rw [h0, Polynomial.eval_zero] at h1
    fin_cases j <;> norm_num [abelianHeightsDef_30, sum_eq_lem_856, derivDef_2, Equiv.swap_apply_def] at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun r hr => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, matrix_linear_eq_of_mvpoly_poly_lem_12] at hr ⊢
  exact hr

theorem witt_subspace_exists_lem_6 {α : Type} (s : Set α) (hs : s.Finite) (f : α → ℝ) :
    ∃ M : ℝ, ∀ x ∈ s, f x ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image f).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

theorem core_arithmetic_le_lem_4308 {F : Type} [Field F] [NumberField F] (a : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (a i / a j) ≤ logHeight a := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![a i, a j] = a ∘ ![i, j] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

theorem abelian_heights_finite_of_log_height_lem {F : Type} [Field F] [NumberField F]
    (T : Set (Projectivization F (Fin 4 → F))) (B : ℝ)
    (h : ∀ P ∈ T, ∀ i j, logHeight₁ ((P.rep i / P.rep j) ^ 8) ≤ B) : T.Finite := by
  have hR := NumberField.finite_setOfPred_logHeight₁_le F (B / 8)
  have hI : Set.InjOn (fun P : Projectivization F (Fin 4 → F) => fun i j => P.rep i / P.rep j)
      T := by
    intro P _ Q _ hPQ
    obtain ⟨k, hk⟩ : ∃ k, P.rep k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact P.rep_nonzero (funext hc)
    have e : ∀ i, P.rep i / P.rep k = Q.rep i / Q.rep k := fun i => congrFun (congrFun hPQ i) k
    have hk' : Q.rep k ≠ 0 := by
      intro h0
      have h1 := e k
      rw [div_self hk, h0, div_zero] at h1
      exact one_ne_zero h1
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep k / Q.rep k, funext fun i => ?_⟩
    have h1 := e i
    rw [div_eq_div_iff hk hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hk']
    linear_combination -h1
  have hfin : (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
      {x : F | logHeight₁ x ≤ B / 8}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR
  refine Set.Finite.of_finite_image (hfin.subset ?_) hI
  rintro _ ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro i j
  have h1 := h P hP i j
  rw [logHeight₁_pow] at h1
  push_cast at h1
  linarith


def CoreArithmeticNs2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (w : F) : Prop :=
  ∃ n : ℤ, v.valuation F w = WithZero.exp (8 * n)

def IsPrimeSpectrumPropPred30 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (w : F) :
    Prop :=
  ∀ v ∉ S, w = 0 ∨ CoreArithmeticNs2 v w

theorem abelian_heights_prop_of_prime_spectrum_lem_16 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : CoreArithmeticNs2 v (x ^ 8) := by
  obtain ⟨k, hk⟩ := Arithmetic2.LevelSeven.Field.WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hx
  refine ⟨k, ?_⟩
  rw [map_pow, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  norm_cast

theorem abelian_heights_prop_of_prime_spectrum_lem_42 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w : F}
    (h : CoreArithmeticNs2 v w) : CoreArithmeticNs2 v (-w) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Valuation.map_neg, hn]⟩

theorem abelian_heights_prop_of_prime_spectrum_lem_46 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w w' : F}
    (h : CoreArithmeticNs2 v w) (h' : CoreArithmeticNs2 v w') : CoreArithmeticNs2 v (w / w') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n - m, ?_⟩
  rw [map_div₀, hn, hm, ← WithZero.exp_sub]
  congr 1
  ring

theorem abelian_heights_prop_of_prime_spectrum_lem_30 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (x : F) :
    IsPrimeSpectrumPropPred30 S (x ^ 8) := by
  intro v _
  by_cases hx : x = 0
  · left
    rw [hx]
    ring
  · exact Or.inr (abelian_heights_prop_of_prime_spectrum_lem_16 v hx)

theorem abelian_heights_prop_of_prime_spectrum_lem_60 {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {w : F}
    (h : IsPrimeSpectrumPropPred30 S w) : IsPrimeSpectrumPropPred30 S (-w) := by
  intro v core_arithmetic_eq_lem_15176
  rcases h v core_arithmetic_eq_lem_15176 with h0 | h0
  · left
    rw [h0, neg_zero]
  · exact Or.inr (abelian_heights_prop_of_prime_spectrum_lem_42 h0)

theorem abelian_heights_prop_of_prime_spectrum_val_lem {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) {w : F} (h : IsPrimeSpectrumPropPred30 S w) : IsPrimeSpectrumPropPred30 S (2 * w) := by
  intro v core_arithmetic_eq_lem_15176
  rcases h v core_arithmetic_eq_lem_15176 with h0 | ⟨n, hn⟩
  · left
    rw [h0, mul_zero]
  · exact Or.inr ⟨n, by rw [map_mul, h2 v core_arithmetic_eq_lem_15176, one_mul, hn]⟩

theorem artin_galois_prop_lem_1100 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (a : Fin 4 → F) (h : ∀ i, IsPrimeSpectrumPropPred30 S (a i)) : Full S a := by
  intro v core_arithmetic_eq_lem_15176 k hk i
  rw [map_div₀]
  rcases h i v core_arithmetic_eq_lem_15176 with h0 | ⟨n, hn⟩
  · right
    rw [h0, map_zero, zero_div]
    exact zero_le
  rcases h k v core_arithmetic_eq_lem_15176 with h0 | ⟨m, hm⟩
  · right
    rw [h0, map_zero, div_zero]
    exact zero_le
  have hle := hk i
  rw [hn, hm, WithZero.exp_le_exp] at hle
  rw [hn, hm, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le hle with he | hlt
  · left
    rw [he, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem abelian_heights_not_of_prime_spectrum_val_lem {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (core_arithmetic_eq_lem_15176 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (g q : F) (hg : g ≠ 0) (hq : CoreArithmeticNs2 v q)
    (h : g ^ 2 = -32 * q) : False := by
  obtain ⟨m, hm⟩ := Arithmetic2.LevelSeven.Field.WittSubspaceNs1092.val_eq_of_prime_spectrum_lem_38 v hg
  obtain ⟨n, hn⟩ := hq
  have h32 : (-32 : F) = -(2 ^ 5) := by norm_num
  have h1 := congrArg (fun w => v.valuation F w) h
  rw [map_pow, map_mul, h32, Valuation.map_neg, map_pow, core_arithmetic_eq_lem_15176, hm, hn, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem complex_analytic_ne_zero_lem_6 {F : Type} [Field F] [NumberField F] (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (h1 : logHeight₁ (c / b) ≤ B) (h2 : logHeight₁ (d / b) ≤ B) (x y : F)
    (hx : x = b ∨ x = c ∨ x = d) (hy : y = b ∨ y = c ∨ y = d) : logHeight₁ (x / y) ≤ 2 * B := by
  have hinv : ∀ s t : F, logHeight₁ (s / t) = logHeight₁ (t / s) := fun s t => by
    rw [← inv_div, logHeight₁_inv]
  have hcd : logHeight₁ (c / d) ≤ 2 * B := by
    have e : c / d = (c / b) * (d / b)⁻¹ := by field_simp
    rw [e]
    have := logHeight₁_mul_le (c / b) (d / b)⁻¹
    rw [logHeight₁_inv] at this
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | (rw [div_self (by assumption), logHeight₁_one]; linarith)
    | linarith
    | (rw [hinv]; linarith)


theorem matrix_linear_mem_lem_616 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ)
    (hA : ∀ a : Fin 4 → F, IsPolynomialRingsPropPred2 a → Full S a → IsAbelianHeightsExistsPred284 a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, abelianHeightsDef_30 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ derivDef_2 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : b + c + d = 0) (h_ne_zero_hyp_1044 : b + c ≠ 0)
    (h_ne_zero_hyp_752 : b + d ≠ 0) (IsFinrankHasSumSumExistsPred : IsPrimeSpectrumPropPred30 S b) (cont_eq_lem_72 : IsPrimeSpectrumPropPred30 S c) (wd : IsPrimeSpectrumPropPred30 S d) :
    logHeight₁ (c / b) ≤ B ∧ logHeight₁ (d / b) ≤ B := by
  have hdb : d / b = -1 - c / b := by
    field_simp
    linear_combination hs
  rw [hdb]
  by_cases hq : c = -2 * b ∨ c = b ∨ d = -2 * b ∨ d = b
  · apply hR
    rcases hq with h | h | h | h
    · right; left
      rw [h]
      field_simp
    · left
      rw [h, div_self hb]
    · left
      have e : c = b := by linear_combination hs - h
      rw [e, div_self hb]
    · right; left
      have e : c = -2 * b := by linear_combination hs - h
      rw [e]
      field_simp
  push Not at hq
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := hq
  let a : Fin 4 → F := ![2 * b, -b, c, d]
  have hP : IsPolynomialRingsPropPred2 a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      show 2 * b + -b + c + d = 0
      linear_combination hs
    · intro i
      fin_cases i
      exacts [mul_ne_zero two_ne_zero hb, neg_ne_zero.2 hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | (intro h
           simp [a] at h
           first
             | exact hb (by linear_combination h)
             | exact witt_subspace_eq_lem_336 (by linear_combination h)
             | exact core_arithmetic_exists_lem_182 (by linear_combination h)
             | exact matrix_linear_ne_zero_lem_334 (by linear_combination h)
             | exact core_arithmetic_exists_lem_1208 (by linear_combination h)
             | exact hb (by linear_combination -h)
             | exact witt_subspace_eq_lem_336 (by linear_combination -h)
             | exact core_arithmetic_exists_lem_182 (by linear_combination -h)
             | exact matrix_linear_ne_zero_lem_334 (by linear_combination -h)
             | exact core_arithmetic_exists_lem_1208 (by linear_combination -h)
             | exact hb (by linear_combination hs - h)
)
  have hF : Full S a := by
    refine artin_galois_prop_lem_1100 S a fun i => ?_
    fin_cases i
    exacts [abelian_heights_prop_of_prime_spectrum_val_lem h2 IsFinrankHasSumSumExistsPred, abelian_heights_prop_of_prime_spectrum_lem_60 IsFinrankHasSumSumExistsPred, cont_eq_lem_72, wd]
  rcases hA a hP hF with ⟨j, hj⟩ | hh
  · apply hR
    right; right
    refine ⟨j, ?_⟩
    let V : Fin 4 → F := ![2, -1, c / b, -1 - c / b]
    have hav : a = b • V := by
      funext i
      fin_cases i
      · show 2 * b = b * 2
        ring
      · show -b = b * -1
        ring
      · show c = b * (c / b)
        field_simp
      · show d = b * (-1 - c / b)
        field_simp
        linear_combination hs
    rw [hav] at hj
    have e : abelianHeightsDef_30 ((b • V) ∘ derivDef_2 j) = b ^ 8 * abelianHeightsDef_30 (V ∘ derivDef_2 j) :=
      abelian_heights_eq_lem_1788 b (V ∘ derivDef_2 j)
    rw [e] at hj
    exact (mul_eq_zero.1 hj).resolve_left (pow_ne_zero 8 hb)
  · rw [← hdb]
    have e1 : logHeight₁ (c / b) = logHeight₁ (a 2 / a 1) := by
      show _ = logHeight₁ (c / -b)
      rw [div_neg, logHeight₁_neg]
    have e2 : logHeight₁ (d / b) = logHeight₁ (a 3 / a 1) := by
      show _ = logHeight₁ (d / -b)
      rw [div_neg, logHeight₁_neg]
    rw [e1, e2]
    exact ⟨(core_arithmetic_le_lem_4308 a 2 1).trans hh, (core_arithmetic_le_lem_4308 a 3 1).trans hh⟩

theorem core_arithmetic_prop_lem_3466 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ a : Fin 4 → F, IsPolynomialRingsPropPred2 a → Full S a → IsAbelianHeightsExistsPred284 a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, abelianHeightsDef_30 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ derivDef_2 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (a : Fin 4 → F) (z : Fin 4) (hz : a z = 0) (hs : ∑ i, a i = 0)
    (hp : ∀ i j, i ≠ j → a i + a j ≠ 0) (hw : ∀ i, IsPrimeSpectrumPropPred30 S (a i)) :
    ∀ i j, logHeight₁ (a i / a j) ≤ 2 * B := by
  have coeff_ne_zero_of_val_lem : ∀ k, k ≠ z → a k ≠ 0 := fun k hk h => hp z k (Ne.symm hk) (by rw [hz, h, add_zero])
  rw [Fin.sum_univ_four] at hs
  have key : ∀ b c d : Fin 4, b ≠ z → c ≠ z → d ≠ z → a b + a c + a d = 0 → b ≠ c → b ≠ d →
      ∀ i j, (i = z ∨ i = b ∨ i = c ∨ i = d) → (j = z ∨ j = b ∨ j = c ∨ j = d) →
      logHeight₁ (a i / a j) ≤ 2 * B := by
    intro b c d hb hc hd h_le_hyp_13608 hbc supp_coeff_le_of_mvpoly_poly_lem_80 i j hi hj
    obtain ⟨h1, h_eq_hyp_8490⟩ := matrix_linear_mem_lem_616 S h2 B hA hR (a b) (a c) (a d) (coeff_ne_zero_of_val_lem b hb) (coeff_ne_zero_of_val_lem c hc) (coeff_ne_zero_of_val_lem d hd) h_le_hyp_13608
      (hp b c hbc) (hp b d supp_coeff_le_of_mvpoly_poly_lem_80) (hw b) (hw c) (hw d)
    rcases hi with rfl | hi
    · rw [hz, zero_div, logHeight₁_zero]
      linarith
    rcases hj with rfl | hj
    · rw [hz, div_zero, logHeight₁_zero]
      linarith
    exact complex_analytic_ne_zero_lem_6 (a b) (a c) (a d) (coeff_ne_zero_of_val_lem b hb) (coeff_ne_zero_of_val_lem c hc) (coeff_ne_zero_of_val_lem d hd) B hB h1 h_eq_hyp_8490 (a i) (a j)
      (by rcases hi with rfl | rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl <;> simp)
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  obtain rfl | rfl | rfl | rfl := h4 z
  · exact key 1 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)

theorem sum_eq_zero_of_prime_spectrum_val_lem {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (core_arithmetic_eq_lem_15176 : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hE : ∀ i, CoreArithmeticNs2 v (a i)) (hs : ∑ i, a i = 0) (j : Fin 3) (hj : abelianHeightsDef_30 (a ∘ derivDef_2 j) = 0) :
    ∃ u : Fin 4 → F, (u 3 = -32 ∧ ∑ i, u i = 0 ∧ abelianHeightsDef_30 u = 0 ∧ u ∉ matrix_linear_eq_of_matrix_lem_4 '' polynomial_rings_eq_lem_5214 F) ∧
      ∀ i k, a i / a k = u (derivDef_2 j i) / u (derivDef_2 j k) := by
  have hσ : ∀ i, derivDef_2 j (derivDef_2 j i) = i := fun i => Equiv.swap_apply_self _ _ _
  set σ := derivDef_2 j
  set c : F := -32 / a (σ 3) with h_step_hyp_53444
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (ha _)
  have hu : ∀ i, (c • (a ∘ σ)) i = c * a (σ i) := fun i => rfl
  refine ⟨c • (a ∘ σ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, h_step_hyp_53444]
    field_simp [ha (σ 3)]
  · simp only [hu, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ a, hs, mul_zero]
  · rw [abelian_heights_eq_lem_1788, hj, mul_zero]
  · rintro ⟨P, -, hP⟩
    have h0 := congrFun hP 0
    have h3 := congrFun hP 3
    rw [hu] at h0 h3
    simp [matrix_linear_eq_of_matrix_lem_4] at h0 h3
    have hg : (P.1 ^ 2 + 3 - 2 * P.2) ^ 2 = -32 * (a (σ 0) / a (σ 3)) := by
      rw [h0, h_step_hyp_53444]
      ring
    refine abelian_heights_not_of_prime_spectrum_val_lem v core_arithmetic_eq_lem_15176 (P.1 ^ 2 + 3 - 2 * P.2) (a (σ 0) / a (σ 3)) ?_ (abelian_heights_prop_of_prime_spectrum_lem_46 (hE _) (hE _)) hg
    intro h
    apply mul_ne_zero hc (ha (σ 0))
    rw [← h0, h]
    ring
  · intro i k
    rw [hu, hu, hσ, hσ, mul_div_mul_left _ _ hc]


theorem log_height_eq_lem_24 {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ ((x i / x j) ^ 8) =
      logHeight₁ ((![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) i /
        (![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) j) := by
  rw [div_pow]
  fin_cases i <;> fin_cases j <;> simp [neg_div, div_neg, logHeight₁_neg]

theorem ideal_exists_of_prime_lem : IsArtinGaloisEqPred1282 := by
  intro h_coeff_lt_hyp_12 h_step_hyp_9402 F _ _ core_arithmetic_eq_lem_15176
  obtain ⟨v0, abs_sum_le_lem_246⟩ := core_arithmetic_eq_lem_15176
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F 2 ≠ 1} with h_step_hyp_43226
  have hS : S.Finite := Arithmetic2.LevelSeven.Field.WittSubspaceNs1092.prime_spectrum_val_abs_ne_lem_2 (2 : F) two_ne_zero
  have h2 : ∀ v ∉ S, v.valuation F 2 = 1 := fun v core_arithmetic_eq_lem_15176 => by simpa [h_step_hyp_43226] using core_arithmetic_eq_lem_15176
  obtain ⟨WittSubspaceNs1172, hA⟩ : ∃ WittSubspaceNs1172 : ℝ, ∀ a : Fin 4 → F, IsPolynomialRingsPropPred2 a → Full S a →
      IsAbelianHeightsExistsPred284 a ∨ logHeight a ≤ WittSubspaceNs1172 :=
    ⟨_, fun a hp hf => h_coeff_lt_hyp_12 F S hS a hp hf⟩
  have h_abs_hyp_36 : ∀ (u : Fin 4 → F) (i k : Fin 4),
      logHeight₁ (u i / u k) ≤ ∑ i', ∑ k', logHeight₁ (u i' / u k') := by
    intro u i k
    calc logHeight₁ (u i / u k) ≤ ∑ k', logHeight₁ (u i / u k') :=
          Finset.single_le_sum (f := fun k' => logHeight₁ (u i / u k'))
            (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ k', logHeight₁ (u i' / u k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  obtain ⟨SchemesCurvesNs650, val_fld_2436⟩ := witt_subspace_exists_lem_6 _ (h_step_hyp_9402 F) fun u => ∑ i', ∑ k', logHeight₁ (u i' / u k')
  have h_step_hyp_23680 : {r : F | r = 1 ∨ r = -2 ∨
      ∃ j, abelianHeightsDef_30 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ derivDef_2 j) = 0}.Finite := by
    refine ((Set.finite_singleton (1 : F)).union ((Set.finite_singleton (-2 : F)).union
      (Set.finite_iUnion fun j => abs_eq_zero_lem_312 (F := F) j))).subset ?_
    rintro r (h | h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  obtain ⟨CoreArithmeticNs626, val_fld_5392⟩ := witt_subspace_exists_lem_6 _ h_step_hyp_23680 fun r => logHeight₁ r + logHeight₁ (-1 - r)
  set B := |WittSubspaceNs1172| + |SchemesCurvesNs650| + |CoreArithmeticNs626| with h_step_hyp_21066
  have hB0 : 0 ≤ B := by positivity
  have hA' : ∀ a : Fin 4 → F, IsPolynomialRingsPropPred2 a → Full S a → IsAbelianHeightsExistsPred284 a ∨ logHeight a ≤ B := by
    intro a hp hf
    rcases hA a hp hf with h | h
    · exact Or.inl h
    · right
      have := le_abs_self WittSubspaceNs1172
      have := abs_nonneg SchemesCurvesNs650
      have := abs_nonneg CoreArithmeticNs626
      linarith
  have hR' : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, abelianHeightsDef_30 ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ derivDef_2 j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B := by
    intro r hr
    have h := val_fld_5392 r hr
    have := zero_le_logHeight₁ r
    have := zero_le_logHeight₁ (-1 - r)
    have := le_abs_self CoreArithmeticNs626
    have := abs_nonneg WittSubspaceNs1172
    have := abs_nonneg SchemesCurvesNs650
    constructor <;> linarith
  apply abelian_heights_finite_of_log_height_lem _ (2 * B)
  rintro P ⟨heq, coeff_ne_zero_of_val_lem, h_ne_hyp_266, h_ne_zero_hyp_410⟩ i j
  rw [log_height_eq_lem_24]
  set x := P.rep
  set a : Fin 4 → F := ![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] with h_step_hyp_44200
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_four]
    show x 0 ^ 8 + x 1 ^ 8 + -x 2 ^ 8 + -x 3 ^ 8 = 0
    linear_combination heq
  have h_step_hyp_18170 : ∀ i j, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h
         simp [a] at h
         first
           | exact coeff_ne_zero_of_val_lem (by linear_combination h)
           | exact coeff_ne_zero_of_val_lem (by linear_combination -h)
           | exact h_ne_hyp_266 (by linear_combination h)
           | exact h_ne_hyp_266 (by linear_combination -h)
           | exact h_ne_zero_hyp_410 (by linear_combination h)
           | exact h_ne_zero_hyp_410 (by linear_combination -h)
           | exact coeff_ne_zero_of_val_lem (by linear_combination h + heq)
           | exact coeff_ne_zero_of_val_lem (by linear_combination -h + heq)
           | exact coeff_ne_zero_of_val_lem (by linear_combination h - heq)
           | exact coeff_ne_zero_of_val_lem (by linear_combination -h - heq)
           | exact h_ne_hyp_266 (by linear_combination h + heq)
           | exact h_ne_hyp_266 (by linear_combination -h + heq)
           | exact h_ne_hyp_266 (by linear_combination h - heq)
           | exact h_ne_hyp_266 (by linear_combination -h - heq)
           | exact h_ne_zero_hyp_410 (by linear_combination h + heq)
           | exact h_ne_zero_hyp_410 (by linear_combination -h + heq)
)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, IsPrimeSpectrumPropPred30 S (a i) := by
    intro i
    fin_cases i
    exacts [abelian_heights_prop_of_prime_spectrum_lem_30 S _, abelian_heights_prop_of_prime_spectrum_lem_30 S _, abelian_heights_prop_of_prime_spectrum_lem_60 (abelian_heights_prop_of_prime_spectrum_lem_30 S _),
      abelian_heights_prop_of_prime_spectrum_lem_60 (abelian_heights_prop_of_prime_spectrum_lem_30 S _)]
  revert i j
  by_cases hz : ∃ z, a z = 0
  · obtain ⟨z, hz⟩ := hz
    exact core_arithmetic_prop_lem_3466 S h2 B hB0 hA' hR' a z hz hsum h_step_hyp_18170 deriv_coeff_nat_deg_le_lem_6
  push Not at hz
  have e0 : ∀ i, a i = 0 ↔ x i = 0 := by
    intro i
    fin_cases i <;> simp [a]
  have hx : ∀ i, x i ≠ 0 := fun i h => hz i ((e0 i).2 h)
  have hE : ∀ i, CoreArithmeticNs2 v0 (a i) := by
    intro i
    fin_cases i
    exacts [abelian_heights_prop_of_prime_spectrum_lem_16 v0 (hx 0), abelian_heights_prop_of_prime_spectrum_lem_16 v0 (hx 1), abelian_heights_prop_of_prime_spectrum_lem_42 (abelian_heights_prop_of_prime_spectrum_lem_16 v0 (hx 2)),
      abelian_heights_prop_of_prime_spectrum_lem_42 (abelian_heights_prop_of_prime_spectrum_lem_16 v0 (hx 3))]
  intro i j
  rcases hA' a ⟨hsum, hz, h_step_hyp_18170⟩ (artin_galois_prop_lem_1100 S a deriv_coeff_nat_deg_le_lem_6) with ⟨combinatoricsGraphDef_306, h_step_hyp_38906⟩ | hh
  · obtain ⟨u, hu, log_height_finrank_le_lem_62⟩ := sum_eq_zero_of_prime_spectrum_val_lem v0 abs_sum_le_lem_246 a hz hE hsum combinatoricsGraphDef_306 h_step_hyp_38906
    rw [log_height_finrank_le_lem_62]
    have h1 := (h_abs_hyp_36 u (derivDef_2 combinatoricsGraphDef_306 i) (derivDef_2 combinatoricsGraphDef_306 j)).trans (val_fld_2436 u hu)
    have := le_abs_self SchemesCurvesNs650
    have := abs_nonneg WittSubspaceNs1172
    have := abs_nonneg CoreArithmeticNs626
    linarith
  · have := core_arithmetic_le_lem_4308 a i j
    linarith

end AbelianHeightsNs310

theorem AbelianHeightsNs310 : IsArtinGaloisEqPred1282 := by
  exact AbelianHeightsNs310.ideal_exists_of_prime_lem

end Arithmetic2.PlaneOctic
