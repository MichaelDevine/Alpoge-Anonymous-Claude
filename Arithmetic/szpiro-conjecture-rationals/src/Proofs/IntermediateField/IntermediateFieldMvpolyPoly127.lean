module
public import Proofs.Galois.GaloisIntermediateFieldNumberField35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open MvPolynomial IntermediateField

private def finsetSumDef_111 (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), f k

private theorem aux_mono_lem_39 (f : ℕ → ℕ) : Monotone (finsetSumDef_111 f) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

private theorem aux_le_lem_1196 (f : ℕ → ℕ) (n : ℕ) : f n ≤ finsetSumDef_111 f n :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

def auxDef_7840 (G : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b + 1 + G b

def auxDef_9738 (aux_sym_3197 aux_sym_10409 : ℕ → ℕ) (b : ℕ) : ℕ := aux_sym_3197 (auxDef_7840 aux_sym_10409 b)

theorem of_mvpoly_lem_269 {σ : Type} {X n m : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : aux_sym_270 2 n P)
    (hnm : n ≤ m) : aux_sym_270 X m P :=
  ⟨h.1.trans hnm, h.2.trans ((Nat.pow_le_pow_left hX n).trans (Nat.pow_le_pow_right (by omega) hnm))⟩

theorem of_ring_hom_complex_lem_33 {X b s : ℕ} (hX : 2 ≤ X) {y : auxDef_9537 s} (h : ∀ χ : auxDef_9537 s →+* ℂ, ‖χ y‖ ≤ 1) :
    AuxNs211 X b y := by
  intro χ r hr _
  refine (h χ).trans (one_le_pow₀ ?_)
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

private theorem aux_lem_26520 (hH : auxDef_4380) {X a b s : ℕ} (hX : 2 ≤ X) {K : intermediateFieldDef_17 s} {f : K} (h : aux_sym_907 X a f)
    (hab : a ≤ b) : aux_sym_907 X b f := by
  obtain ⟨y, z, hy, hz, h_step_8828, h_step_44395, h_step_18726, hf⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 h_step_8828 hab, (hH s X a b z z hX).1 h_step_44395 hab, h_step_18726, hf⟩

private theorem aux_lem_24765 {X b s : ℕ} (hX : 2 ≤ X) (K : intermediateFieldDef_17 s) : aux_sym_907 X b (1 : K) :=
  ⟨1, 1, by simp, by simp, of_ring_hom_complex_lem_33 hX fun χ => by simp,
    of_ring_hom_complex_lem_33 hX fun χ => by simp, one_ne_zero, by simp⟩

theorem aux_lem_25909 {X b s : ℕ} (hX : 2 ≤ X) {K : intermediateFieldDef_17 s} {f : K} (h : aux_sym_907 X b f) : aux_sym_907 X b (auxDef_12804 f) := by
  unfold auxDef_12804
  split_ifs
  · exact aux_lem_24765 hX K
  · exact h

theorem aux_lem_33415 {s : ℕ} (Θ : auxDef_9537 s) : IsIntegral (localizationDef_13 s) (Θ : auxDef_5737 s) :=
  ((mem_integralClosure_iff (mvpolyDef_89 s) (auxDef_5737 s)).1 Θ.2).tower_top

theorem poly_finrank_le_lem {s : ℕ} (Θ : auxDef_9537 s) :
    Module.finrank (localizationDef_13 s) (auxDef_13582 Θ) ≤ (minpoly (mvpolyDef_89 s) Θ).natDegree := by
  have hi : IsIntegral (mvpolyDef_89 s) (Θ : auxDef_5737 s) := (mem_integralClosure_iff (mvpolyDef_89 s) (auxDef_5737 s)).1 Θ.2
  rw [auxDef_13582, adjoin.finrank (aux_lem_33415 Θ)]
  have hm := minpoly.monic hi
  have hp : ((minpoly (mvpolyDef_89 s) (Θ : auxDef_5737 s)).map (algebraMap (mvpolyDef_89 s) (localizationDef_13 s))) ≠ 0 :=
    (hm.map _).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (localizationDef_13 s) (Θ : auxDef_5737 s) hp
    (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have := Polynomial.natDegree_le_natDegree hd
  rw [hm.natDegree_map] at this
  have heq : minpoly (mvpolyDef_89 s) (Θ : auxDef_5737 s) = minpoly (mvpolyDef_89 s) Θ :=
    minpoly.algebraMap_eq Subtype.val_injective Θ
  rwa [heq] at this

theorem of_complex_lem_600 {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : AuxNs4659 X b₀ s d t c) :
    aux_sym_907 X b 𝔽.aux_sym_6651 := by
  have hζ : AuxNs211 X b 𝔽.ζ := of_ring_hom_complex_lem_33 hX fun χ => by
    have h1 : ‖χ 𝔽.ζ‖ ^ d.factorial = 1 := by rw [← norm_pow, ← map_pow, 𝔽.hζ.2.1, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.factorial_ne_zero d)).1 h1).le
  exact ⟨𝔽.ζ, 1, 𝔽.hζ.1, by simp, hζ, of_ring_hom_complex_lem_33 hX fun χ => by simp, one_ne_zero,
    by simp [AuxNs4659.aux_sym_6651]⟩

theorem of_complex_lem_556 {X b₀ s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (hX : 2 ≤ X) (𝔽 : AuxNs4659 X b₀ s d t c)
    (i : Fin d) : aux_sym_907 X b₀ (𝔽.conj i) := by
  have hcast : ((𝔽.g₀ : auxDef_9537 s) : auxDef_5737 s) = (𝔽.g₀ : auxDef_5737 s) := by simp
  have h_step_18726 : (𝔽.g₀ : auxDef_9537 s) ≠ 0 := by
    intro h
    have := congrArg 𝔽.χ h
    rw [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact 𝔽.hg.1 this
  have hg0 : (𝔽.g₀ : auxDef_5737 s) ≠ 0 := by
    rw [← hcast]
    exact fun h => h_step_18726 (Subtype.ext h)
  have h_step_24178 : AuxNs211 X b₀ (𝔽.g₀ : auxDef_9537 s) := by
    intro χ r hr _
    rw [map_intCast, Complex.norm_intCast]
    have h1 : |(𝔽.g₀ : ℝ)| ≤ (X : ℝ) ^ b₀ := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast 𝔽.hg.2
    refine h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith
  refine ⟨𝔽.y i, 𝔽.g₀, (𝔽.hy i).1, by rw [hcast]; exact intCast_mem _ _, (𝔽.hy i).2.1, h_step_24178, h_step_18726, ?_⟩
  rw [hcast]
  simp only [AuxNs4659.conj, IntermediateField.coe_div, SubringClass.coe_intCast]
  exact div_mul_cancel₀ _ hg0

theorem of_complex_lem_461 (hH : auxDef_4380) (hG : auxDef_5310) {aux_sym_3197 aux_sym_10409 : ℕ → ℕ} (hF : AuxNs6562 aux_sym_3197)
    (hS : mvpolyOptionAevalDef_2 aux_sym_10409) (h_step_39906 : Monotone aux_sym_10409) {X b₀ b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ}
    (𝔽 : AuxNs4659 X b₀ s d t c) (hX : 2 ≤ X) (hb₀ : b₀ ≤ b) (hs : s ≤ b) (hd : d ≤ b) (a : AuxNs323 d) :
    aux_sym_907 X (auxDef_9738 aux_sym_3197 aux_sym_10409 b) (a.aux_sym_363 𝔽.aux_sym_6651 𝔽.conj) ∧
      aux_sym_907 X (auxDef_9738 aux_sym_3197 aux_sym_10409 b) (a.val 𝔽.aux_sym_6651 𝔽.conj) := by
  haveI : FiniteDimensional (localizationDef_13 s) (auxDef_13582 𝔽.Θ) := adjoin.finiteDimensional (aux_lem_33415 𝔽.Θ)
  obtain ⟨𝒟⟩ := hG s (auxDef_13582 𝔽.Θ)
  have h_step_12549 : b ≤ auxDef_7840 aux_sym_10409 b := by unfold auxDef_7840; omega
  have h_step_43326 := hF X (auxDef_7840 aux_sym_10409 b) s (auxDef_13582 𝔽.Θ) 𝒟 hX (hs.trans h_step_12549)
    ((poly_finrank_le_lem 𝔽.Θ).trans (𝔽.hΘ.2.trans (hb₀.trans h_step_12549)))
  obtain ⟨P, P', hP, hP', aux_sym_398⟩ := hS d a
  have h_step_33668 := aux_sym_398 (auxDef_13582 𝔽.Θ) 𝔽.aux_sym_6651 𝔽.conj
  have hconj : ∀ i, aux_sym_907 X (auxDef_7840 aux_sym_10409 b) (𝔽.conj i) := fun i =>
    aux_lem_26520 hH hX (of_complex_lem_556 hX 𝔽 i) (hb₀.trans h_step_12549)
  have hargs : ∀ o : Option (Fin d × Bool), aux_sym_907 X (auxDef_7840 aux_sym_10409 b)
      (o.elim 𝔽.aux_sym_6651 fun p => if p.2 then (𝔽.conj p.1)⁻¹ else 𝔽.conj p.1) := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact of_complex_lem_600 hX 𝔽
    · exact hconj i
    · exact (h_step_43326.1 _ (hconj i)).1
  have hcard : Fintype.card (Option (Fin d × Bool)) ≤ auxDef_7840 aux_sym_10409 b := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, auxDef_7840]
    omega
  have h_step_12907 : aux_sym_10409 d ≤ auxDef_7840 aux_sym_10409 b := (h_step_39906 hd).trans (by unfold auxDef_7840; omega)
  refine ⟨?_, ?_⟩
  · rw [← h_step_33668.1]
    exact h_step_43326.2.2 _ _ P hcard hargs (of_mvpoly_lem_269 hX hP h_step_12907)
  · rw [← h_step_33668.2]
    exact h_step_43326.2.2 _ _ P' hcard hargs (of_mvpoly_lem_269 hX hP' h_step_12907)

end aux_sym_5167.aux_sym_10678.AuxNs6472

open aux_sym_5167.aux_sym_10678.AuxNs6472 in
theorem aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_10415 : aux_sym_5167.aux_sym_10678.AuxNs6472.auxDef_10861 := by
  rintro hH hG ⟨aux_sym_3197, h_step_52251⟩ ⟨aux_sym_10409, h_step_39906⟩
  refine ⟨auxDef_9738 (finsetSumDef_111 aux_sym_3197) (finsetSumDef_111 aux_sym_10409), fun G _ h_step_51441 => ?_⟩
  have hF := h_step_52251 _ (aux_mono_lem_39 aux_sym_3197) (aux_le_lem_1196 aux_sym_3197)
  have hS := h_step_39906 _ (aux_mono_lem_39 aux_sym_10409) (aux_le_lem_1196 aux_sym_10409)
  intro X b₀ b s d t c 𝔽 hX hb₀ hs hd a
  obtain ⟨h1, h2⟩ := of_complex_lem_461 hH hG hF hS (aux_mono_lem_39 aux_sym_10409) 𝔽 hX hb₀ hs hd a
  exact ⟨aux_lem_26520 hH hX (aux_lem_25909 hX h2) (h_step_51441 b), aux_lem_26520 hH hX (aux_lem_25909 hX h1) (h_step_51441 b)⟩
