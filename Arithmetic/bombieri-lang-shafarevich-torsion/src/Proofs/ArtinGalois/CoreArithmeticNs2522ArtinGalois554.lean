import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearNs396
import Proofs.ArtinGalois.CoreArithmeticNs2522NcardAbsEq
import Proofs.AbelianHeights.CoreArithmeticNs2522MatrixLinearIff
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspaceEq
import Proofs.ArtinGalois.CoreArithmeticNs2522CardProdMem
import Proofs.CoreArithmetic.CoreArithmeticNs2794MatrixLinearEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K PolynomialRingsNs410 Height Module

def artinGaloisDef_554 (g k N d : ℕ) : ℕ := 2 * d * (N ^ (2 * g)) ^ d + wittSubspaceDef_174 g (2 * k * (d * N ^ 2)) + g

def artinGaloisDef_1532 (e : ℕ → ℕ) (N d n : ℕ) : ℕ := (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1) + n * n) * (d * N ^ 2)

def artinGaloisDef_1114 (g d n c s : ℕ) : ℕ := d * ((coreArithmeticDef_2118 n * d + 1) * (c + (g + 1) * (3 * d * coreArithmeticDef_418 d)) +
  coreArithmeticDef_2118 n * ((4 ^ g + 1) * d + d * coreArithmeticDef_418 d + 1) + s) + ((4 ^ g + 1) * d + d * coreArithmeticDef_418 d)

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem PolynomialRingsNs1366.ArtinGaloisNs3030.ncard_abs_le_of_finrank_lem (matrix_linear_dvd_of_ideal_prime_lem : WittSubspaceNs424.PolynomialRingsNs780 e C) (wittSubspaceDef_534 : LogHeightFinrankMatrixStruct g N c) (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : PolynomialRingsNs1366 g k ⊤} (sep : X.ArtinGaloisNs3030 r) (r₀ : r ≠ 0) (hd : d = coreArithmeticDef_2762 g k N)
    (hn : n = artinGaloisDef_554 g k N d) (hr : (artinGaloisDef_1532 e N d n).factorial ∣ r) : X.finrank_abs_zmod_ne_zero_lem.encard ≤ ((2 * 3 ^ artinGaloisDef_1114 g d n c
      (∑ m ∈ Finset.range (coreArithmeticDef_2918 e n (coreArithmeticDef_2118 n * d + 1)), C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.GaloisFinrankStruct N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := finrank_prop_lem_4 L
  have hF : coreArithmeticDef_418 (finrank ℚ L) ≤ coreArithmeticDef_418 d := by
    unfold coreArithmeticDef_418
    gcongr
  choose a ha using fun m : X.finrank_abs_zmod_ne_zero_lem => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : PolynomialRingsRepresentsNs i (p b hb) (core_arithmetic_nonempty_lem N X.Ω ((N : ℝ) • linear_recurrence_eq_of_computable_lem b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.core_arithmetic_eq_zero_lem_866 · (linear_recurrence_eq_of_computable_lem b))).symm.trans h.2⟩
  have ne (b : PolynomialRingsStruct384 (Fin g)) (hb : (b : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem) (s) : ∃ l, D.form s l (linear_recurrence_eq_of_computable_lem b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', inf_place_fld_8, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 X.absDef_314 even N₀ ((N : ℝ) • linear_recurrence_eq_of_computable_lem b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero inf_place_fld_8 fun z => hl (by simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : PolynomialRingsStruct384 (Fin g)) : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem := fun σ => map_zero _
  have hy : PolynomialRingsRepresentsNs i (p 0 zero) (matrixMatrixDef_44 N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [witt_subspace_ne_zero_lem_248 X.absDef_314, show linear_recurrence_eq_of_computable_lem (0 : PolynomialRingsStruct384 (Fin g)) = 0 by ext <;> simp [linear_recurrence_eq_of_computable_lem]]
    simp [mvpoly_poly_eq_lem_4, matrixMatrixDef_44, sym, PolynomialRingsNs1402.torus_fourier_ne_zero_lem]
  choose J matrix_eq_zero_lem_168 using ne 0 zero
  have hE := D.finrank_prod_eq_lem_10 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => matrix_eq_zero_lem_168 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.finrank_eq_lem_286 δ
  have mem (m : X.finrank_abs_zmod_ne_zero_lem) : (a m : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) → MatrixLinearNs1568 (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, log_height_exp_card_exists_lem, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, artinGaloisDef_554, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) : logHeight (matrixProdDef δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * coreArithmeticDef_418 d : ℕ) := by
    have h₁ := frame.log_height_finrank_le_of_galois_lem (p b hb)
    have h₂ := log_height_finrank_le_lem_12 X.absDef_314 N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 b
      obtain ⟨l, hl⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 hm
      exact_mod_cast PolynomialRingsNs1402.convex_measure_prop_of_zmod_lem_308 (a := linear_recurrence_eq_of_computable_lem b) ⟨m, l, m₀, .trans (by ext <;> simp [linear_recurrence_eq_of_computable_lem]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg) (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := witt_subspace_prop_of_mvpoly_poly_lem_158 matrix_linear_dvd_of_ideal_prime_lem (n := n) (r := coreArithmeticDef_2118 n * d + 1) (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => matrixDerivDef_6 (D.trace δ) x) (PolynomialRingsNs1366.abelian_heights_eq_lem_124 theta hE E₀ hS)
    (fun j Q hQ z x => deriv_sum_eq_zero_of_mvpoly_poly_lem_22 (fun l => (theta l).1) hQ
      (PolynomialRingsNs1366.mvpoly_poly_eq_zero_lem_22 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.artin_galois_ne_zero_lem_294 frame N₀ even x.2)
    (fun f => (PolynomialRingsNs1366.mvpoly_poly_ne_zero_lem_38 theta (by positivity) f).imp fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, artinGaloisDef_554]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold wittSubspaceDef_174
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : PolynomialRingsStruct384 (Fin g) // (b : PolynomialRingsStruct384 (Fin g) ⧸ X.lattice) ∈ X.finrank_abs_zmod_ne_zero_lem} => ⟨linear_recurrence_eq_of_computable_lem b, ne b b.2⟩)
    (fun b => D.artin_galois_prop_lem_2316 δ (hp b b.2))
    (fun j hj Q hQ z x => sep.artin_galois_eq_zero_of_mvpoly_poly_lem_94 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * coreArithmeticDef_418 d) : ℕ)) (by positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.log_height_finrank_card_le_lem_6 frame N₀ even wittSubspaceDef_534 hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (card_ncard_le_of_log_height_lem (X.ncard_abs_eq_zero_lem_2 (mul_ne_zero X.ne_zero N₀))
    (x := fun m => matrixProdDef δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz => ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.artin_galois_prop_lem_2316 δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.artin_galois_ne_zero_lem_294 frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [artinGaloisDef_1114, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.artin_galois_prop_lem_2316 δ (hp _ (mem m))
    obtain ⟨κ', inf_place_fld_8, hκ'⟩ := D.artin_galois_prop_lem_2316 δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.artin_galois_eq_lem_4056 frame (ne _ (mem m)) (z := κ * z / κ') (a' := linear_recurrence_eq_of_computable_lem (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := polynomial_rings_exists_lem_28 X.absDef_314 N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [linear_recurrence_eq_of_computable_lem, mul_sub]

private theorem witt_subspace_exists_lem_6 (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum).sum,
    fun hf => LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (by fun_prop) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (by fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (sum_le_lem_488 (fun k => f (g, k)) (by omega)).trans (sum_le_lem_488
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

attribute [local irreducible] Computable in
theorem artin_galois_eq_lem_6706 (wittSubspaceDef_534 : MatrixLinearAlgebraNs2) : IsComputableNcardExistsPred := by
  intro e C matrix_linear_dvd_of_ideal_prime_lem
  obtain ⟨c, hc, wittSubspaceDef_534⟩ := wittSubspaceDef_534
  obtain ⟨N, hN, coreArithmeticDef_782⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * coreArithmeticDef_1530 x.1 :=
    ⟨_, by unfold coreArithmeticDef_1530; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, core_arithmetic_exists_lem_920⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = coreArithmeticDef_2762 x.1 x.2 (N x) :=
    ⟨_, by unfold coreArithmeticDef_2762; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = artinGaloisDef_554 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold artinGaloisDef_554 wittSubspaceDef_174; fun_prop, fun _ => rfl⟩
  obtain ⟨r, hr, le⟩ := witt_subspace_exists_lem_6 fun x => artinGaloisDef_1532 e (N x) (d x) (n x)
  obtain ⟨B, hB, le'⟩ := witt_subspace_exists_lem_6 fun x => (2 * 3 ^ artinGaloisDef_1114 x.1 (d x) (n x) (c x.1 (N x))
    (∑ m ∈ Finset.range (coreArithmeticDef_2918 e (n x) (coreArithmeticDef_2118 (n x) * d x + 1)), C m 1) + 1) ^ n x * (x.2 * N x * x.2) ^ (2 * x.1)
  refine ⟨fun t => 2 * (r t).factorial, B, fun he hC => ?_, fun t => ⟨by positivity, even_two_mul _,
    fun g k X ht sep => ?_⟩⟩
  · obtain ⟨s, hs, sum_eq_lem_1098⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = coreArithmeticDef_2118 (n x) :=
      ⟨_, by unfold coreArithmeticDef_2118; fun_prop, fun _ => rfl⟩
    obtain ⟨b, hb, artin_galois_le_lem_2990⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = coreArithmeticDef_2918 e (n x) (s x * d x + 1) :=
      ⟨_, (WittSubspaceNs1178.computable_eq_lem_1238 he).comp (by fun_prop), fun _ => rfl⟩
    obtain ⟨u, hu, norm_sum_le_lem_4⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ Finset.range (b x), C m 1 :=
      ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
        LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_1308 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_14 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
    obtain ⟨w, hw, primeSpectrumIdealPrimeSpectrumDef_10⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = c x.1 (N x) := ⟨_, hc.comp .fst hN, fun _ => rfl⟩
    have := hr (by simp only [artinGaloisDef_1532, ← sum_eq_lem_1098, ← artin_galois_le_lem_2990]; fun_prop)
    exact ⟨by fun_prop, hB (by simp only [artinGaloisDef_1114, coreArithmeticDef_418, ← sum_eq_lem_1098, ← artin_galois_le_lem_2990, ← norm_sum_le_lem_4, ← primeSpectrumIdealPrimeSpectrumDef_10]; fun_prop)⟩
  · have h_dvd_hyp_98 : 8 ∣ N (g, k) := coreArithmeticDef_782 _ ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _) 2
    exact (sep.ncard_abs_le_of_finrank_lem matrix_linear_dvd_of_ideal_prime_lem (wittSubspaceDef_534 g _ (coreArithmeticDef_782 (g, k)).ge ((by norm_num : 4 ∣ 8).trans h_dvd_hyp_98))
      (by rw [coreArithmeticDef_782, coreArithmeticDef_1530]; positivity) h_dvd_hyp_98 (by positivity) (core_arithmetic_exists_lem_920 (g, k)) (en (g, k))
      ((Nat.factorial_dvd_factorial (le t g k ht)).mul_left 2)).trans (Nat.cast_le.2 (le' t g k ht))

end CoreArithmeticNs2522
