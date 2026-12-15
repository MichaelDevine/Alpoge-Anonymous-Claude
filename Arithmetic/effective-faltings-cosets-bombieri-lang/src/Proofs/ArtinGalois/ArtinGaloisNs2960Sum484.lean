module
public import Proofs.ArtinGalois.ArtinGaloisNs2960CoreArithmeticNs1480

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open MvPolynomial IntermediateField

private def sumDef_484 (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), f k

private theorem mono_le_lem_32 (f : ℕ → ℕ) : Monotone (sumDef_484 f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private theorem combinatorics_graph_le_lem_358 (f : ℕ → ℕ) (n : ℕ) : f n ≤ sumDef_484 f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

def artinGaloisDef_926 (G : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b + 1 + G b

def IsMvpolyPolyLePred58 (ArtinGaloisNs928 IsMvpolyPolySubmoduleIffPred6 : ℕ → ℕ) (b : ℕ) : ℕ := ArtinGaloisNs928 (artinGaloisDef_926 IsMvpolyPolySubmoduleIffPred6 b)

theorem artin_galois_prop_of_mvpoly_poly_lem_270 {σ : Type} {X n m : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : ConvexMeasurePermNs 2 n P)
    (hnm : n ≤ m) : ConvexMeasurePermNs X m P :=
  ⟨h.1.trans hnm, h.2.trans ((Nat.pow_le_pow_left hX n).trans (Nat.pow_le_pow_right (by omega) hnm))⟩

theorem artin_galois_prop_of_norm_lem_2 {X b s : ℕ} (hX : 2 ≤ X) {y : artinGaloisDef_1112 s} (h : ∀ χ : artinGaloisDef_1112 s →+* ℂ, ‖χ y‖ ≤ 1) :
    PolynomialRingsNs56 X b y := by
  intro χ r hr _
  refine (h χ).trans (one_le_pow₀ ?_)
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem core_arithmetic_prop_lem_3116 (hH : IsMvpolyPolyLePred26) {X a b s : ℕ} (hX : 2 ≤ X) {K : artinGaloisDef_462 s} {f : K} (h : ArtinGaloisClosureNs X a f)
    (hab : a ≤ b) : ArtinGaloisClosureNs X b f := by
  obtain ⟨y, z, hy, hz, h_eq_hyp_1518, h_mem_hyp_3410, h_step_hyp_21172, hf⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 h_eq_hyp_1518 hab, (hH s X a b z z hX).1 h_mem_hyp_3410 hab, h_step_hyp_21172, hf⟩

private theorem artin_galois_ne_zero_lem_642 {X b s : ℕ} (hX : 2 ≤ X) (K : artinGaloisDef_462 s) : ArtinGaloisClosureNs X b (1 : K) :=
  ⟨1, 1, by simp, by simp, artin_galois_prop_of_norm_lem_2 hX fun χ => by simp,
    artin_galois_prop_of_norm_lem_2 hX fun χ => by simp, one_ne_zero, by simp⟩

theorem artin_galois_ne_zero_lem_678 {X b s : ℕ} (hX : 2 ≤ X) {K : artinGaloisDef_462 s} {f : K} (h : ArtinGaloisClosureNs X b f) : ArtinGaloisClosureNs X b (artinGaloisDef_1476 f) := by
  unfold artinGaloisDef_1476
  split_ifs
  · exact artin_galois_ne_zero_lem_642 hX K
  · exact h

theorem finrank_nat_deg_le_lem_18 {s : ℕ} (Θ : artinGaloisDef_1112 s) : IsIntegral (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s) :=
  ((mem_integralClosure_iff (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)).1 Θ.2).tower_top

theorem finrank_nat_deg_le_lem_2 {s : ℕ} (Θ : artinGaloisDef_1112 s) :
    Module.finrank (artinGaloisDef_1536 s) (artinGaloisDef_1560 Θ) ≤ (minpoly (mvpolyPolyDef_380 s) Θ).natDegree := by
  have hi : IsIntegral (mvpolyPolyDef_380 s) (Θ : artinGaloisDef_666 s) := (mem_integralClosure_iff (mvpolyPolyDef_380 s) (artinGaloisDef_666 s)).1 Θ.2
  rw [artinGaloisDef_1560, adjoin.finrank (finrank_nat_deg_le_lem_18 Θ)]
  have hm := minpoly.monic hi
  have hp : ((minpoly (mvpolyPolyDef_380 s) (Θ : artinGaloisDef_666 s)).map (algebraMap (mvpolyPolyDef_380 s) (artinGaloisDef_1536 s))) ≠ 0 :=
    (hm.map _).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (artinGaloisDef_1536 s) (Θ : artinGaloisDef_666 s) hp
    (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have := Polynomial.natDegree_le_natDegree hd
  rw [hm.natDegree_map] at this
  have heq : minpoly (mvpolyPolyDef_380 s) (Θ : artinGaloisDef_666 s) = minpoly (mvpolyPolyDef_380 s) Θ :=
    minpoly.algebraMap_eq Subtype.val_injective Θ
  rwa [heq] at this

theorem artin_galois_prop_lem_2022 {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : ArtinGaloisNs2150 X b₀ s d t c) :
    ArtinGaloisClosureNs X b 𝔽.core_arithmetic_eq_lem_15304 := by
  have hζ : PolynomialRingsNs56 X b 𝔽.ζ := artin_galois_prop_of_norm_lem_2 hX fun χ => by
    have h1 : ‖χ 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).1 h1).le
  exact ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simp, hζ, artin_galois_prop_of_norm_lem_2 hX fun χ => by simp, one_ne_zero,
    by simp [ArtinGaloisNs2150.core_arithmetic_eq_lem_15304]⟩

theorem artin_galois_prop_lem_1926 {X b₀ s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : ArtinGaloisNs2150 X b₀ s d t c)
    (i : Fin d) : ArtinGaloisClosureNs X b₀ (𝔽.conj i) := by
  have hcast : ((𝔽.g₀ : artinGaloisDef_1112 s) : artinGaloisDef_666 s) = (𝔽.g₀ : artinGaloisDef_666 s) := by simp
  have h_step_hyp_21172 : (𝔽.g₀ : artinGaloisDef_1112 s) ≠ 0 := by
    intro h
    have := congrArg 𝔽.χ h
    rw [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact 𝔽.hg.1 this
  have hg0 : (𝔽.g₀ : artinGaloisDef_666 s) ≠ 0 := by
    rw [← hcast]
    exact fun h => h_step_hyp_21172 (Subtype.ext h)
  have h_le_hyp_6738 : PolynomialRingsNs56 X b₀ (𝔽.g₀ : artinGaloisDef_1112 s) := by
    intro χ r hr _
    rw [map_intCast, Complex.norm_intCast]
    have h1 : |(𝔽.g₀ : ℝ)| ≤ (X : ℝ) ^ b₀ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast 𝔽.hg.2
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  refine ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hcast]; exact intCast_mem _ _, (𝔽.hy i).2.1, h_le_hyp_6738, h_step_hyp_21172, ?_⟩
  rw [hcast]
  simp only [ArtinGaloisNs2150.conj, IntermediateField.coe_div, SubringClass.coe_intCast]
  exact div_mul_cancel₀ _ hg0

theorem artin_galois_prop_of_mono_lem_4 (hH : IsMvpolyPolyLePred26) (hG : IsArtinGaloisEqPred860) {ArtinGaloisNs928 IsMvpolyPolySubmoduleIffPred6 : ℕ → ℕ} (hF : ArtinGaloisHouseNs ArtinGaloisNs928)
    (hS : IsMvpolyPolyExistsPred12 IsMvpolyPolySubmoduleIffPred6) (h_step_hyp_45194 : Monotone IsMvpolyPolySubmoduleIffPred6) {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ}
    (𝔽 : ArtinGaloisNs2150 X b₀ s d t c) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hs : s ≤ b) (hd : d ≤ b) (a : LinearRecurrenceSymbolsNs d) :
    ArtinGaloisClosureNs X (IsMvpolyPolyLePred58 ArtinGaloisNs928 IsMvpolyPolySubmoduleIffPred6 b) (a.ArtinGaloisStruct12 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj) ∧
      ArtinGaloisClosureNs X (IsMvpolyPolyLePred58 ArtinGaloisNs928 IsMvpolyPolySubmoduleIffPred6 b) (a.val 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj) := by
  haveI : FiniteDimensional (artinGaloisDef_1536 s) (artinGaloisDef_1560 𝔽.Θ) := adjoin.finiteDimensional (finrank_nat_deg_le_lem_18 𝔽.Θ)
  obtain ⟨𝒟⟩ := hG s (artinGaloisDef_1560 𝔽.Θ)
  have h_le_hyp_3448 : b ≤ artinGaloisDef_926 IsMvpolyPolySubmoduleIffPred6 b := by unfold artinGaloisDef_926; omega
  have h_step_hyp_48964 := hF X (artinGaloisDef_926 IsMvpolyPolySubmoduleIffPred6 b) s (artinGaloisDef_1560 𝔽.Θ) 𝒟 hX (hs.trans h_le_hyp_3448)
    ((finrank_nat_deg_le_lem_2 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans h_le_hyp_3448)))
  obtain ⟨P, P', hP, hP', matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hS d a
  have h_step_hyp_38134 := matrix_linear_eq_of_mvpoly_poly_lem_12 (artinGaloisDef_1560 𝔽.Θ) 𝔽.core_arithmetic_eq_lem_15304 𝔽.conj
  have hconj : ∀ i, ArtinGaloisClosureNs X (artinGaloisDef_926 IsMvpolyPolySubmoduleIffPred6 b) (𝔽.conj i) := fun i =>
    core_arithmetic_prop_lem_3116 hH hX (artin_galois_prop_lem_1926 hX 𝔽 i) (hb₀.trans h_le_hyp_3448)
  have hargs : ∀ o : Option (Fin d × Bool), ArtinGaloisClosureNs X (artinGaloisDef_926 IsMvpolyPolySubmoduleIffPred6 b)
      (o.elim 𝔽.core_arithmetic_eq_lem_15304 fun p => if p.2 then (𝔽.conj p.1)⁻¹ else 𝔽.conj p.1) := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact artin_galois_prop_lem_2022 hX 𝔽
    · exact hconj i
    · exact (h_step_hyp_48964.1 _ (hconj i)).1
  have hcard : Fintype.card (Option (Fin d × Bool)) ≤ artinGaloisDef_926 IsMvpolyPolySubmoduleIffPred6 b := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, artinGaloisDef_926]
    omega
  have h_le_hyp_3546 : IsMvpolyPolySubmoduleIffPred6 d ≤ artinGaloisDef_926 IsMvpolyPolySubmoduleIffPred6 b := (h_step_hyp_45194 hd).trans (by unfold artinGaloisDef_926; omega)
  refine ⟨?_, ?_⟩
  · rw [← h_step_hyp_38134.1]
    exact h_step_hyp_48964.2.2 _ _ P hcard hargs (artin_galois_prop_of_mvpoly_poly_lem_270 hX hP h_le_hyp_3546)
  · rw [← h_step_hyp_38134.2]
    exact h_step_hyp_48964.2.2 _ _ P' hcard hargs (artin_galois_prop_of_mvpoly_poly_lem_270 hX hP' h_le_hyp_3546)

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 in
theorem Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.artin_galois_eq_lem_3184 : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.IsArtinGaloisEqPred1690 := by
  rintro hH hG ⟨ArtinGaloisNs928, h_le_hyp_14450⟩ ⟨IsMvpolyPolySubmoduleIffPred6, h_step_hyp_45194⟩
  refine ⟨IsMvpolyPolyLePred58 (sumDef_484 ArtinGaloisNs928) (sumDef_484 IsMvpolyPolySubmoduleIffPred6), fun G _ h_le_hyp_14222 => ?_⟩
  have hF := h_le_hyp_14450 _ (mono_le_lem_32 ArtinGaloisNs928) (combinatorics_graph_le_lem_358 ArtinGaloisNs928)
  have hS := h_step_hyp_45194 _ (mono_le_lem_32 IsMvpolyPolySubmoduleIffPred6) (combinatorics_graph_le_lem_358 IsMvpolyPolySubmoduleIffPred6)
  intro X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  obtain ⟨h1, h2⟩ := artin_galois_prop_of_mono_lem_4 hH hG hF hS (mono_le_lem_32 IsMvpolyPolySubmoduleIffPred6) 𝔽 hX hb₀ hs hd a
  exact ⟨core_arithmetic_prop_lem_3116 hH hX (artin_galois_ne_zero_lem_678 hX h2) (h_le_hyp_14222 b), core_arithmetic_prop_lem_3116 hH hX (artin_galois_ne_zero_lem_678 hX h1) (h_le_hyp_14222 b)⟩
