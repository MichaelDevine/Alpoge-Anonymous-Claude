module
public import Proofs.PolynomialRings.ArtinGaloisNs2960Specialise

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2 Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38 MvPolynomial NumberField

namespace ArtinGaloisNs1582

theorem norm_prod_le_lem {x : ℤ} {X b : ℕ} (hX : 1 ≤ X) (h : x.natAbs ≤ X ^ b) : artinGaloisDef x ≤ b * Real.log X := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (Nat.one_le_cast.2 hX)) ?_)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

theorem artin_galois_prop_of_galois_log_lem (hT : PolynomialRingsStruct96) {γ Φ B : Type} {s : ℕ} {𝓖 : ArtinGaloisNs80 γ s Φ B} {c : γ → ℤ}
    {𝓜 : ArtinGaloisNs80 Empty s Φ B} (hs : Specialises 𝓖 c 𝓜) {X b κ m J₀ Q N : ℕ} (hc : ∀ g, (c g).natAbs ≤ X ^ b) (hX : 2 ≤ X)
    (hV : IsLogHeightGaloisPrimeNeZeroPred 𝓖 b κ m J₀ Q) (hN : 2 * (J₀ + Q * b ^ 2) ≤ N) {J : ℝ} (matrix_eq_zero_lem_168 : N * Real.log X ≤ J) {t : Fin s → ℚ}
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {ϑ : L} {w : Nat.Primes → CoreArithmeticInjNs2 L} {β : Nat.Primes → B}
    {τ : L →+* ℂ} {βi : B} (hat : LinearRecurrenceStruct2 𝓜 b t L ϑ) (ht : ∀ i, Height.logHeight₁ (t i) ≤ b * J)
    (hw : ∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, ArtinGaloisNs1938 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i))))
    (hsum : J / b ≤ (∑ᶠ q : Nat.Primes, (matrix_linear_eventually_lem_124 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.absDef_232 (β q))) -
        𝓜.expDef_4 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) - Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.absDef_232 βi))‖) :
    MatrixLinearNs100 κ m J t := by
  obtain ⟨hH, hP, zmodDef_48⟩ := hT 𝓖 c 𝓜 hs
  obtain ⟨-, hfr, -, -, -, -, -, hph⟩ := hs.tree
  have sqrtNormIntegralDef : 1 / 2 ≤ Real.log X :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
  have convexMeasureDef_642 : 0 ≤ Real.log X := by linarith
  have hN' : (2 * (J₀ + Q * b ^ 2) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) convexMeasureDef_642).trans matrix_eq_zero_lem_168
  have a1 : (J₀ : ℝ) * (1 / 2) ≤ J₀ * Real.log X := mul_le_mul_of_nonneg_left sqrtNormIntegralDef (Nat.cast_nonneg _)
  have a2 : (Q * b ^ 2 : ℝ) * (1 / 2) ≤ Q * b ^ 2 * Real.log X := mul_le_mul_of_nonneg_left sqrtNormIntegralDef (by positivity)
  have a3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have polynomial_rings_le_lem_1128 : (0 : ℝ) ≤ Q * b ^ 2 := by positivity
  have CoreArithmeticNs3418 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have matrix_det_ne_zero_of_lin_indep_lem_4 : (b : ℝ) ≤ b ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero b
  have root : zmodDef_250 c (fun i => (t i : L)) ϑ 𝓖.W = 0 := by
    have := hat.root
    rwa [zmodDef_250, Polynomial.eval₂_eq_eval_map, ← (hP L _).2.1, ← Polynomial.eval₂_eq_eval_map] at this
  refine hV J c t b.factorial (by linarith) (fun g => ?_) (hH hat.conjecture_proved_entry) ht ((hP ℚ t).1 ▸ hat.ne)
    (fun f => (hP ℚ t).2.2 f ▸ hat.sep f) (Int.natCast_ne_zero.2 b.factorial_ne_zero) ?_ L ϑ w β τ βi hat.card
    ((hP L _).2.1 ▸ hat.split.1) (fun f => (hP L _).2.2 f ▸ hat.split.2 f) root (fun q => ⟨(hw q).1, fun h i => ?_⟩) ?_
  · have := mul_le_mul_of_nonneg_left ((norm_prod_le_lem (by omega) (hc g)).trans (mul_le_mul_of_nonneg_right matrix_det_ne_zero_of_lin_indep_lem_4 convexMeasureDef_642)) CoreArithmeticNs3418
    linarith
  · have h₁ : artinGaloisDef (b.factorial : ℤ) ≤ b * Real.log (b + 1 : ℕ) :=
      norm_prod_le_lem (Nat.succ_pos b) (b.factorial_le_pow.trans (Nat.pow_le_pow_left b.le_succ b))
    have h₂ : Real.log (b + 1 : ℕ) ≤ b := by
      simpa using Real.log_le_sub_one_of_pos (x := (b + 1 : ℕ)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b))) CoreArithmeticNs3418
    linarith
  · rw [zmodDef_48, hfr]
    exact (hw q).2 (not_le.1 fun hq => h (Int.natCast_dvd_natCast.2 (q.2.dvd_factorial.2 hq))) i
  · simpa only [ArtinGaloisNs80.expDef_4, zmodDef_48, hfr, hph] using hsum

theorem witt_subspace_exists_lem_6 {I : Type} [Finite I] (f : I → ℕ) : ∃ N, ∀ i, f i ≤ N :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

end ArtinGaloisNs1582
open ArtinGaloisNs1582

theorem artin_galois_eq_lem_9464 : IsPolynomialRingsEqPred408 := by
  intro hT hG hV d
  choose 𝒢 fin _ cover using fun (b s : ℕ) (S : Finset (Frame d s)) => hG (LinearRecurrenceStruct22 d s S) S s b
  have : ∀ b s S, Finite (𝒢 b s S) := fun b s S => (fin b s S).to_subtype
  choose κ J₀ Q hQ using fun (b : ℕ) (i : Σ (s : Fin d) (S : Finset (Frame d (s + 1))), 𝒢 (b + 1) (s + 1) S) =>
    hV _ _ _ _ i.2.2.1 (b + 1) (Nat.succ_pos _) b.succ_pos
  choose ackermannBound h_le_hyp_8318 using fun b => witt_subspace_exists_lem_6 (κ b)
  choose monoAbsDef h_finrank_le_hyp_52 using fun b m => witt_subspace_exists_lem_6 fun i => 2 * (J₀ b i m + Q b i m * (b + 1) ^ 2)
  refine ⟨fun b => ackermannBound (b - 1), fun b => monoAbsDef (b - 1), fun G h_step_hyp_642 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs artin_galois_eq_lem_3870 hdb hX polynomial_rings_eq_of_mvpoly_poly_lem_560 matrix_eq_zero_lem_168 hat
    ht hw hsum => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨𝓖, h_step_hyp_56654, c, mvpoly_poly_submodule_exists_lem_6, hc⟩ := cover _ _ S X 𝓜 polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨H, H0, CoreArithmeticNs1650, MatrixLinearNs2648⟩ := artin_galois_prop_of_galois_log_lem hT mvpoly_poly_submodule_exists_lem_6 hc hX (hQ b ⟨⟨s, artin_galois_eq_lem_3870⟩, S, 𝓖, h_step_hyp_56654⟩ m)
    (h_finrank_le_hyp_52 b m ⟨⟨s, artin_galois_eq_lem_3870⟩, S, 𝓖, h_step_hyp_56654⟩) matrix_eq_zero_lem_168 hat ht hw hsum
  exact ⟨H, H0, ⟨CoreArithmeticNs1650.1.trans ((h_le_hyp_8318 b _).trans (h_step_hyp_642 (b + 1))), CoreArithmeticNs1650.2⟩, MatrixLinearNs2648⟩

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
