import Proofs.ArtinGalois.WittSubspaceNs360Le128

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360
open NumberField IsDedekindDomain ArtinGaloisNs540

namespace CombinatoricsGraphLocalNs

section IsFinrankLogSuppEventuallyPred
variable {L : Type} [Field L] [NumberField L]

def matrix_linear_eq_lem_60 (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem combinatorics_graph_eq_of_prime_lem_104 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    matrix_linear_eq_lem_60 S (f + g) (f' + g') = matrix_linear_eq_lem_60 S f f' + matrix_linear_eq_lem_60 S g g' := by
  simp only [matrix_linear_eq_lem_60, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem combinatorics_graph_eq_of_prime_lem_12 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    matrix_linear_eq_lem_60 S (f - g) (f' - g') = matrix_linear_eq_lem_60 S f f' - matrix_linear_eq_lem_60 S g g' := by
  simp only [matrix_linear_eq_lem_60, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem sum_mem_of_prime_lem_16 (S : Finset Nat.Primes) {ι : Type} (t : Finset ι)
    (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : matrix_linear_eq_lem_60 S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t,
        matrix_linear_eq_lem_60 S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [matrix_linear_eq_lem_60]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                          combinatorics_graph_eq_of_prime_lem_104, ih]

theorem combinatorics_graph_le_of_prime_lem_26 (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ}
    {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : matrix_linear_eq_lem_60 S f f' ≤ matrix_linear_eq_lem_60 S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _))
        (Finset.sum_le_sum fun h _ => hf' h)

def primePrimeDef_30 (w : Nat.Primes → WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
  fun q h => WittSubspaceNs940.wittSubspaceDef_478 (w q) q (h y)

def primePrimeDef_8 (w : Nat.Primes → WittSubspaceNs940.primeSpectrumDef_62 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) →
    ℝ :=
  fun q h => max (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (h y)) 0

def logNormDef (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def IsLogPrimeCardEqZeroPred (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem log_card_eq_of_prime_lem (w : Nat.Primes → WittSubspaceNs940.primeSpectrumDef_62 L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L)
    (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (h y)) = 0) :
    WittSubspaceNs940.logPrimeCardDef w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      matrix_linear_eq_lem_60 S (fun q h => φ (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (h y)))
          (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold WittSubspaceNs940.logPrimeCardDef matrix_linear_eq_lem_60
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra h_mem_hyp_2486
  exact hq (by simp [hS q h_mem_hyp_2486])

end IsFinrankLogSuppEventuallyPred

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def combinatoricsGraphDef_298 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (matrixLinearDef_1292 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (W : WittSubspaceNs940.primeSpectrumDef_62 L) (q : ℕ)
    (P : Fin d → WittSubspaceNs940.primeSpectrumDef_62 F) : ℝ :=
  ∑ a, (WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 W q) (σ (A a) x₀) - IsValLePred14 W (σ (A a) x₀)
      (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + WittSubspaceNs940.wittSubspaceDef_478 W q (d.factorial :
        L)) + 1 else 0) -
    WittSubspaceNs940.wittSubspaceDef_478 W q (Matrix.of fun a => matrixLinearDef_1292 (A a)).det

theorem matrix_det_log_le_lem_4 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (matrixLinearDef_1292 : Fin d → Fin s → L) (A : Fin s → Fin d)
    {w : WittSubspaceNs940.primeSpectrumDef_62 L}
    {q : ℕ} (hw : WittSubspaceNs940.LiesOver2 w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → WittSubspaceNs940.primeSpectrumDef_62 F) :
    ∑ a, (max (WittSubspaceNs940.wittSubspaceDef_478 w q (h (σ (A a) x₀))) 0 + WittSubspaceNs940.wittSubspaceDef_478 w q (h
        (1 - σ (A a) x₀))) -
        ∑ a, IsValLePred14 (primeSpectrumDef_6 h w) (σ (A a) x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + WittSubspaceNs940.wittSubspaceDef_478 w q
            (d.factorial : L)) + 1 else 0) -
        WittSubspaceNs940.wittSubspaceDef_478 w q (h (Matrix.of fun a => matrixLinearDef_1292 (A a)).det) ≤
      combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 h w) q P := by
  have h_step_hyp_22396 : ∀ y : L, max (WittSubspaceNs940.wittSubspaceDef_478 w q (h y)) 0 + WittSubspaceNs940.wittSubspaceDef_478 w q (h
      (1 - y)) ≤
      WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 (primeSpectrumDef_6 h w) q) y := by
    intro y
    have := artin_galois_le_lem_3352 (val_iff_lem_140 h hw) y
    rwa [artin_galois_eq_lem_8538, artin_galois_eq_lem_8538] at this
  have hsum : ∑ a, (max (WittSubspaceNs940.wittSubspaceDef_478 w q (h (σ (A a) x₀))) 0 +
      WittSubspaceNs940.wittSubspaceDef_478 w q (h (1 - σ (A a) x₀))) -
      ∑ a, IsValLePred14 (primeSpectrumDef_6 h w) (σ (A a) x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P (A a)) (q : F)).toNat ≤
      ∑ a, (WittSubspaceNs940.linearRecurrenceDef_36 (WittSubspaceNs940.wittSubspaceDef_478 (primeSpectrumDef_6 h w) q) (σ (A a) x₀) -
        IsValLePred14 (primeSpectrumDef_6 h w) (σ (A a) x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [h_step_hyp_22396 (σ (A a) x₀)]
  unfold combinatoricsGraphDef_298
  simp only [artin_galois_eq_lem_8538, map_natCast]
  linarith

def matrixDetLogDef (x : Fin d → L) (matrixLinearDef_1292 : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, WittSubspaceNs940.linearRecurrenceDef_36 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
    (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => matrixLinearDef_1292 (A a)).det‖

theorem matrix_det_log_le_lem_2 (x : Fin d → L) (matrixLinearDef_1292 : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ)
    (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ
            (h (Matrix.of fun a => matrixLinearDef_1292 (A a)).det)‖ ≤
      matrixDetLogDef x matrixLinearDef_1292 A (τ.comp (h : L →+* L)) := by
  have h_step_hyp_22396 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ
      (h (1 - x (A a)))‖ - Real.log 2 ≤ WittSubspaceNs940.linearRecurrenceDef_36
          (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖)
          (x (A a)) :=
    fun a => log_norm_le_lem_12 (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_step_hyp_22396 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  unfold matrixDetLogDef
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => matrixLinearDef_1292 (A a)).det‖ =
      ‖τ (h (Matrix.of fun a => matrixLinearDef_1292 (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem val_eq_lem_236 (τ : F →ₐ[ℚ] L) {P : WittSubspaceNs940.primeSpectrumDef_62 F} {W : WittSubspaceNs940.primeSpectrumDef_62 L}
    (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    IsValLePred14 W (τ x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
          1 then 1 - 1 / (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) : ℝ) else 1 := by
  have e1 := val_iff_lem_70 hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact val_iff_lem_70 hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)).toNat : ℕ) : ℝ) = (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)
      : ℝ) := by
    have h0 : ((WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F)).toNat : ℤ) = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 P (q : F) :=
      Int.toNat_of_nonneg (val_eq_zero_lem_16 (val_le_lem_128 P q))
    exact_mod_cast h0
  unfold IsValLePred14
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem log_sum_le_of_prime_lem_26 (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_abs_hyp_36 : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have diff_on_diff_exists_lem_8 := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h_log_le_hyp_20 : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) diff_on_diff_exists_lem_8
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G :=
          mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log
              (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have h_card_hyp_132 : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const,
        nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) *
        (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum h_abs_hyp_36
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S,
        (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end CombinatoricsGraphLocalNs

open CombinatoricsGraphLocalNs in
theorem combinatorics_graph_lt_lem_614 : WittSubspaceNs940.IsArtinGaloisEqPred1548 := by
  intro h_step_hyp_51326 hFI hIP h_ne_zero_hyp_832 h_ne_zero_hyp_538 h_eq_hyp_2550 h_step_hyp_33864 h_le_hyp_2816 h_step_hyp_11562 L F _ _ _ _ _ d s σ x₀ ζ matrixLinearDef_1292 A hd hgen diff_det_eq_of_matrix_lem_6
  classical
  have core_arithmetic_eq_lem_3242 : 0 < d := hd ▸ Module.finrank_pos
  have h_le_hyp_6002 : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ galois_finrank_card_le_lem_6 (σ ⟨0, core_arithmetic_eq_lem_3242⟩)
  have h_step_hyp_61504 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast core_arithmetic_eq_lem_3242.trans_le h_le_hyp_6002
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, core_arithmetic_eq_lem_3242⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, core_arithmetic_eq_lem_3242⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => prime_spectrum_ideal_prop_lem (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    val_iff_lem_112 ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔
      (primeSpectrumDef_6 h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, val_eq_lem_442]
    rfl
  choose H h_step_hyp_55882 h_step_hyp_60686 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    artin_galois_prop_of_galois_matrix_lem h_step_hyp_51326 hFI hIP h_ne_zero_hyp_832 h_ne_zero_hyp_538 σ x₀ ζ matrixLinearDef_1292 A hgen diff_det_eq_of_matrix_lem_6 h_le_hyp_6002 (val_iff_lem_140 h (hw₀ q)) (P q h)
        (hPc q h)
  choose matrix_linear_mem_of_val_lem_10 _ h_step_hyp_7160 using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose AbsStruct68 h_step_hyp_58672 h_step_hyp_54952 using fun h : L ≃ₐ[ℚ] L =>
    matrix_log_ne_zero_of_det_lem h_ne_zero_hyp_538 ζ (fun i => σ i x₀) matrixLinearDef_1292 A hgen.ne diff_det_eq_of_matrix_lem_6 (τ₀.comp (h : L →+* L))
  obtain ⟨h_step_hyp_13638, -, h_step_hyp_35418⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => matrixDetLogDef (fun i => σ i x₀) matrixLinearDef_1292 A (τ₀.comp (h : L →+* L)))
        Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → WittSubspaceNs940.LinearRecurrenceSymbolsNs d | WittSubspaceNs940.matrixDetDerivDef ζ
      (fun i => σ i x₀) matrixLinearDef_1292 J ≠ 0},
      IsPrimeValAbsExistsPred2 (WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 J)) ∪
      (⋃ b ∈ {b : WittSubspaceNs940.LinearRecurrenceSymbolsNs d | b.ArtinGaloisStruct12 ζ (fun i => σ i x₀) ≠ 0},
      IsPrimeValAbsExistsPred2 (b.ArtinGaloisStruct12 ζ (fun i => σ i x₀))) ∪
      (IsPrimeValAbsExistsPred2 (Matrix.of fun a => matrixLinearDef_1292 (A a)).det ∪ IsPrimeValAbsExistsPred2 ((d.factorial : ℕ) : L)) ∪ ⋃ i,
      (IsPrimeValAbsExistsPred2 (σ i x₀) ∪ IsPrimeValAbsExistsPred2 (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J matrix_eq_zero_lem_168 => prime_spectrum_prime_abs_mem_lem matrix_eq_zero_lem_168).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => prime_spectrum_prime_abs_mem_lem hb)).union
      ((prime_spectrum_prime_abs_mem_lem diff_det_eq_of_matrix_lem_6).union (prime_spectrum_prime_abs_mem_lem hfac))).union
      (Set.finite_iUnion fun i => (prime_spectrum_prime_abs_mem_lem (hgen.ne i).1).union
          (prime_spectrum_prime_abs_mem_lem (hsub i)))
  set S := hfin.toFinset with hS
  have h_disjoint_hyp_10 : ∀ q ∉ S, ∀ J, WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 J ≠ 0 →
      q ∉ IsPrimeValAbsExistsPred2 (WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 J) :=
    fun q hq J matrix_eq_zero_lem_168 hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) matrix_eq_zero_lem_168 hb)))))
  have h_nat_deg_hyp_62 : ∀ q ∉ S, ∀ b : WittSubspaceNs940.LinearRecurrenceSymbolsNs d, b.ArtinGaloisStruct12 ζ (fun i => σ i x₀) ≠ 0 →
      q ∉ IsPrimeValAbsExistsPred2 (b.ArtinGaloisStruct12 ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have h_step_hyp_16574 : ∀ q ∉ S, q ∉ IsPrimeValAbsExistsPred2 (Matrix.of fun a => matrixLinearDef_1292 (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have h_step_hyp_15048 : ∀ q ∉ S, q ∉ IsPrimeValAbsExistsPred2 ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have h_sum_hyp_82 : ∀ q ∉ S, ∀ i, q ∉ IsPrimeValAbsExistsPred2 (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have h_step_hyp_14148 : ∀ q ∉ S, ∀ i, q ∉ IsPrimeValAbsExistsPred2 (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have witt_subspace_eq_zero_lem_174 : ∀ y : L, (∀ q ∉ S, q ∉ IsPrimeValAbsExistsPred2 y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L,
      WittSubspaceNs940.wittSubspaceDef_478 (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← artin_galois_eq_lem_8538]
    exact artin_galois_eq_zero_of_prime_lem_6 (val_iff_lem_140 h (hw₀ q)) (hy q hq)
  refine ⟨fun q => primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q), fun q => H q (matrix_linear_mem_of_val_lem_10 q), τ₀.comp (h_step_hyp_13638 : L →+* L),
    AbsStruct68 h_step_hyp_13638, fun q => ⟨val_iff_lem_140 _ (hw₀ q), h_step_hyp_55882 q (matrix_linear_mem_of_val_lem_10 q)⟩, (h_step_hyp_58672 h_step_hyp_13638).1,
    (h_step_hyp_58672 h_step_hyp_13638).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-WittSubspaceNs940.wittSubspaceDef_478 (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) q (WittSubspaceNs940.matrixDetDerivDef ζ
          (fun i => σ i x₀) matrixLinearDef_1292 (H q (matrix_linear_mem_of_val_lem_10 q))) -
        WittSubspaceNs940.IsValEqPred ζ
            (fun i => σ i x₀) (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) (H q (matrix_linear_mem_of_val_lem_10 q))) * Real.log
            (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra h_mem_hyp_2486
    apply hq
    have matrix_eq_zero_lem_168 := (h_step_hyp_55882 q (matrix_linear_mem_of_val_lem_10 q)).1
    have hO := val_iff_lem_140 (matrix_linear_mem_of_val_lem_10 q) (hw₀ q)
    have h1 := artin_galois_eq_zero_of_prime_lem_6 hO (h_disjoint_hyp_10 q h_mem_hyp_2486 _ matrix_eq_zero_lem_168)
    have h2 : WittSubspaceNs940.IsValEqPred ζ
        (fun i => σ i x₀) (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) (H q (matrix_linear_mem_of_val_lem_10 q)) = 0 := by
      unfold WittSubspaceNs940.IsValEqPred
      have core_arithmetic_eq_lem_7230 : ∀ a, (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)).valuation L
          ((H q (matrix_linear_mem_of_val_lem_10 q) a).ArtinGaloisStruct12 ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra core_arithmetic_eq_lem_15176
          exact h_nat_deg_hyp_62 q h_mem_hyp_2486 _ (artin_galois_ne_zero_lem_578 matrix_eq_zero_lem_168 a) ⟨_, hO, core_arithmetic_eq_lem_15176⟩
      simp only [core_arithmetic_eq_lem_7230, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have h_card_le_hyp_198 : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have core_arithmetic_prop_lem_2390 : matrix_linear_eq_lem_60 S (fun q h => combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 h (w₀ q)) q (P q h))
      (fun h => matrixDetLogDef (fun i => σ i x₀) matrixLinearDef_1292 A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-WittSubspaceNs940.wittSubspaceDef_478 (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) q
        (WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 (H q (matrix_linear_mem_of_val_lem_10 q))) -
        WittSubspaceNs940.IsValEqPred ζ
            (fun i => σ i x₀) (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) (H q (matrix_linear_mem_of_val_lem_10 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (h_step_hyp_13638 : L →+* L))
            (WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 (AbsStruct68 h_step_hyp_13638))‖) := by
    unfold matrix_linear_eq_lem_60
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) q
              (P q (matrix_linear_mem_of_val_lem_10 q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) q
              (P q (matrix_linear_mem_of_val_lem_10 q)) :=
              Finset.sum_le_sum fun h _ => h_step_hyp_7160 q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have diff_on_diff_exists_lem_8 := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) q
            (P q (matrix_linear_mem_of_val_lem_10 q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 diff_on_diff_exists_lem_8
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_step_hyp_60686 q (matrix_linear_mem_of_val_lem_10 q)) diff_on_diff_exists_lem_8) h_step_hyp_61504.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, matrixDetLogDef (fun i => σ i x₀) matrixLinearDef_1292 A (τ₀.comp (h_step_hyp_13638 : L →+* L)) :=
            Finset.sum_le_sum fun h _ => h_step_hyp_35418 h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * matrixDetLogDef (fun i => σ i x₀) matrixLinearDef_1292 A
            (τ₀.comp (h_step_hyp_13638 : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h_step_hyp_54952 h_step_hyp_13638) h_step_hyp_61504.le
  have core_arithmetic_prop_lem_2588 : matrix_linear_eq_lem_60 S ((∑ a, (primePrimeDef_8 w₀ (σ (A a) x₀) + primePrimeDef_30 w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        IsValLePred14 (primeSpectrumDef_6 h (w₀ q)) (σ (A a) x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P q h (A a)) ((q : ℕ) :
            F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + WittSubspaceNs940.wittSubspaceDef_478 (w₀ q) q (d.factorial : L)) + 1 else 0) -
      primePrimeDef_30 w₀ (Matrix.of fun a => matrixLinearDef_1292 (A a)).det)
      ((∑ a, (IsLogPrimeCardEqZeroPred τ₀ (σ (A a) x₀) + logNormDef τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - logNormDef τ₀
      (Matrix.of fun a => matrixLinearDef_1292 (A a)).det) ≤
          matrix_linear_eq_lem_60 S (fun q h => combinatoricsGraphDef_298 σ x₀ matrixLinearDef_1292 A (primeSpectrumDef_6 h (w₀ q)) q (P q h))
        (fun h => matrixDetLogDef (fun i => σ i x₀) matrixLinearDef_1292 A (τ₀.comp (h : L →+* L))) := by
    refine combinatorics_graph_le_of_prime_lem_26 S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, primePrimeDef_8, primePrimeDef_30]
      exact matrix_det_log_le_lem_4 σ x₀ matrixLinearDef_1292 A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, IsLogPrimeCardEqZeroPred, logNormDef,
        Finset.sum_const_zero, sub_zero]
      exact matrix_det_log_le_lem_2 (fun i => σ i x₀) matrixLinearDef_1292 A τ₀ h
  rw [combinatorics_graph_eq_of_prime_lem_12, combinatorics_graph_eq_of_prime_lem_12, combinatorics_graph_eq_of_prime_lem_12, sum_mem_of_prime_lem_16, sum_mem_of_prime_lem_16] at core_arithmetic_prop_lem_2588
  simp only [combinatorics_graph_eq_of_prime_lem_104] at core_arithmetic_prop_lem_2588
  have val_fld_2826 : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀ ≤
      matrix_linear_eq_lem_60 S (primePrimeDef_8 w₀ (σ (A a) x₀)) (IsLogPrimeCardEqZeroPred τ₀ (σ (A a) x₀)) := by
    intro a
    have e := log_card_eq_of_prime_lem w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [witt_subspace_eq_zero_lem_174 _ (fun q hq => h_sum_hyp_82 q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * WittSubspaceNs940.logPrimeCardDef w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (h_le_hyp_2816 h_step_hyp_33864 L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) h_step_hyp_61504.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have val_fld_1674 : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ IsPrimeValAbsExistsPred2 y) →
      matrix_linear_eq_lem_60 S (primePrimeDef_30 w₀ y) (logNormDef τ₀ y) = 0 := by
    intro y hy hyS
    have e := log_card_eq_of_prime_lem w₀ τ₀ id y S (fun q hq h => by simp [witt_subspace_eq_zero_lem_174 _ hyS q hq h])
    rw [h_eq_hyp_2550 L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have val_fld_2138 : ∀ a, matrix_linear_eq_lem_60 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      IsValLePred14 (primeSpectrumDef_6 h (w₀ q)) (σ (A a) x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := h_step_hyp_11562 h_step_hyp_33864 L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1
        (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ h_step_hyp_61504, hd] at e
    have he : matrix_linear_eq_lem_60 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        IsValLePred14 (primeSpectrumDef_6 h (w₀ q)) (σ (A a) x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P q h (A a)) ((q : ℕ) :
            F)).toNat)
        (fun _ => 0) = ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L,
          (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) =
              1 then 1 - 1 / (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) *
                  Real.log (q : ℕ) := by
      unfold matrix_linear_eq_lem_60
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [val_eq_lem_236 (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have h_sum_mem_hyp_158 : ∑ q ∈ S, WittSubspaceNs940.wittSubspaceDef_478 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) =
      Real.log (d.factorial : ℝ) := by
    have e := val_fld_1674 _ hfac h_step_hyp_15048
    unfold matrix_linear_eq_lem_60 primePrimeDef_30 logNormDef at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        h_card_le_hyp_198] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (∑ q ∈ S, WittSubspaceNs940.wittSubspaceDef_478 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) - Real.log
            (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left h_step_hyp_61504.ne']
  have val_fld_3886 : matrix_linear_eq_lem_60 S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + WittSubspaceNs940.wittSubspaceDef_478 (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 *
          s * Real.log 2) := by
    have hc := log_sum_le_of_prime_lem_26 S (Nat.card (L ≃ₐ[ℚ] L)) s
        (fun q => WittSubspaceNs940.wittSubspaceDef_478 (w₀ q) q (d.factorial : L))
      (fun q => val_ne_zero_lem_108 (hw₀ q) (val_le_lem_128 _ _))
    rw [h_sum_mem_hyp_158] at hc
    unfold matrix_linear_eq_lem_60
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_card_le_hyp_198]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h_step_hyp_61504.le
    linarith
  have h_card_sum_le_hyp_4 : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀) ≤ ∑ a : Fin s,
      (matrix_linear_eq_lem_60 S (primePrimeDef_8 w₀ (σ (A a) x₀)) (IsLogPrimeCardEqZeroPred τ₀ (σ (A a) x₀)) +
        matrix_linear_eq_lem_60 S (primePrimeDef_30 w₀ (1 - σ (A a) x₀)) (logNormDef τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (val_fld_2826 a).trans_eq (add_zero _).symm |>.trans_eq
          (congrArg _ (val_fld_1674 _ (hsub (A a)) fun q hq => h_step_hyp_14148 q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have h_sum_hyp_38 : ∑ a : Fin s, matrix_linear_eq_lem_60 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      IsValLePred14 (primeSpectrumDef_6 h (w₀ q)) (σ (A a) x₀) (WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ s * (Nat.card (L ≃ₐ[ℚ] L) *
          (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => val_fld_2138 a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have val_fld_2596 := val_fld_1674 _ diff_det_eq_of_matrix_lem_6 h_step_hyp_16574
  have h_eq_hyp_1326 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
      (s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
          (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-WittSubspaceNs940.wittSubspaceDef_478 (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) q
        (WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 (H q (matrix_linear_mem_of_val_lem_10 q))) -
        WittSubspaceNs940.IsValEqPred ζ
            (fun i => σ i x₀) (primeSpectrumDef_6 (matrix_linear_mem_of_val_lem_10 q) (w₀ q)) (H q (matrix_linear_mem_of_val_lem_10 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (h_step_hyp_13638 : L →+* L))
            (WittSubspaceNs940.matrixDetDerivDef ζ (fun i => σ i x₀) matrixLinearDef_1292 (AbsStruct68 h_step_hyp_13638))‖) := by
    have h_eq_hyp_6194 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
            (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [h_eq_hyp_6194]
    refine le_trans ?_ (core_arithmetic_prop_lem_2588.trans core_arithmetic_prop_lem_2390)
    rw [val_fld_2596, sub_zero]
    exact sub_le_sub (sub_le_sub h_card_sum_le_hyp_4 h_sum_hyp_38) val_fld_3886
  have h_card_le_hyp_212 := le_of_mul_le_mul_left h_eq_hyp_1326 h_step_hyp_61504
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h_step_hyp_55716 : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := h_step_hyp_61504.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤
        (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have coreArithmeticDef_2204 := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have artin_galois_eq_lem_10278 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have artin_galois_eq_lem_1364 := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hsn
    nlinarith
  have h_discr_log_hyp : (s : ℝ) * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [h_discr_log_hyp]
  linarith

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360
