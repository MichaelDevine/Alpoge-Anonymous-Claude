module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

namespace WittSubspaceNs168

theorem witt_subspace_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans (Nat.cast_le.2 h)

theorem artin_galois_le_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_subspace_le_of_prime_lem_4 h))

theorem witt_subspace_prop_of_witt_mvpoly_lem_92 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : WittSubspaceNs468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    WittSubspaceNs468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_subspace_le_of_prime_lem_4 hk), h2, fun Q hQ => ?_, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (artin_galois_le_of_prime_lem_20 _ hk) _) (witt_subspace_le_of_prime_lem_4 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_subspace_le_of_prime_lem_4 hk hB, SetLike.le_def.1 (mul_le_mul' (artin_galois_le_of_prime_lem_20 _ hk) (witt_subspace_le_of_prime_lem_4 hk)) hB'⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_232 {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : PolynomialRingsNs2298 den num k ρ J c z τ M) (hk : k ≤ k') (matrix_eq_zero_lem_168 : 0 ≤ J) :
    PolynomialRingsNs2298 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  artin_galois_ne_zero_of_matrix_det_lem := h.artin_galois_ne_zero_of_matrix_det_lem
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) matrix_eq_zero_lem_168)⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {ν : Type} {P : MvPolynomial ν ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem log_height_ne_zero_lem_4 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

end WittSubspaceNs168

open WittSubspaceNs168 in
theorem tot_deg_le_lem_214 : WittSubspaceNs168 := by
  intro G G' hG witt_mvpoly_poly_le_lem_6 bound core_arithmetic_prop_lem_2590 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum hr
  classical
  have IsPolyCoeffNatDegLePred6 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have h_finrank_le_hyp_42 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, abs_exists_of_submodule_lem_2⟩ := witt_mvpoly_poly_le_lem_6 n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', h_exp_eq_hyp_8, hk'⟩ := abs_exists_of_submodule_lem_2 k κ a
  set g' : ℕ := g + 2 * a + G (n + g + k + κ + a) with hg'
  have hgg : g ≤ g' := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g' := by
    have : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  have hr' : 1 ≤ (g' : ℝ) * r := by
    have hr0 : 0 ≤ r := by
      by_contra hneg
      have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 hneg).le
      linarith
    exact hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hgg) hr0)
  obtain ⟨ρ, hρ, h_eq_hyp_1326⟩ := core_arithmetic_prop_lem_2590 γ α β σ den num e u n (max k k') d a a κ E g' r hn hsize
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hden hgg) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) hgg) hr'
  have h_lt_hyp_894 : 0 < ρ := by
    by_contra hneg
    have : (G g' : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hneg)
    linarith
  have h_le_hyp_724 : G g' ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have hn1 : n ≤ G^[0] g := by simp; omega
    have schemes_curves_mem_lem_272 : k ≤ G^[0] g := by simp; omega
    have core_arithmetic_eq_lem_3242 : d ≤ G^[0] g := by simp; omega
    have h_le_hyp_2576 : κ ≤ G^[0] g := by simp; omega
    have hng : n + g ≤ G^[1] g := hG.1.log_le_lem_14 hn1 h0
    have polynomial_rings_eq_lem_2624 : t ≤ G^[2] g := ht.trans (hG.1.abelian_heights_le_lem_2 hng)
    have hdk : d * k ≤ G^[1] g := hG.1.tensor_liouville_le_lem_8 core_arithmetic_eq_lem_3242 schemes_curves_mem_lem_272
    have h_le_hyp_11462 : d * k * t ≤ G^[3] g := hG.1.tensor_liouville_le_lem_8 (hG.1.up hdk (by norm_num)) polynomial_rings_eq_lem_2624
    have matrix_linear_le_lem_796 : 1 ≤ G^[3] g := hG.1.up (i := 0) (show 1 ≤ g by omega) (by norm_num)
    have h_le_hyp_7256 : d * k * t + 1 ≤ G^[4] g := hG.1.log_le_lem_14 h_le_hyp_11462 matrix_linear_le_lem_796
    have h_le_hyp_13106 : a ≤ G^[5] g := hG.1.tensor_liouville_le_lem_8 (hG.1.up schemes_curves_mem_lem_272 (by norm_num)) h_le_hyp_7256
    have h_step_hyp_44948 : n + g + k ≤ G^[2] g := hG.1.log_le_lem_14 (hG.1.up hng (by norm_num)) (hG.1.up schemes_curves_mem_lem_272 (by norm_num))
    have h_eq_hyp_1790 : n + g + k + κ ≤ G^[3] g := hG.1.log_le_lem_14 h_step_hyp_44948 (hG.1.up h_le_hyp_2576 (by norm_num))
    have h_le_hyp_1400 : n + g + k + κ + a ≤ G^[6] g := hG.1.log_le_lem_14 (hG.1.up h_eq_hyp_1790 (by norm_num)) h_le_hyp_13106
    have h_le_hyp_6126 : G (n + g + k + κ + a) ≤ G^[7] g := hG.1.abelian_heights_le_lem_2 h_le_hyp_1400
    have htwo : 2 ≤ G^[5] g :=
      hG.1.up (i := 1) (show 2 ≤ G g by have := hG.1.witt_subspace_le_lem_236 g; omega) (by norm_num)
    have h_step_hyp_34306 : 2 * a ≤ G^[6] g := hG.1.tensor_liouville_le_lem_8 htwo h_le_hyp_13106
    have h_le_hyp_9834 : g + 2 * a ≤ G^[7] g := hG.1.log_le_lem_14 (hG.1.up h0 (by norm_num)) h_step_hyp_34306
    have h_le_hyp_9156 : g' ≤ G^[8] g := hG.1.log_le_lem_14 h_le_hyp_9834 h_le_hyp_6126
    exact hG.le (hG.1.abelian_heights_le_lem_2 h_le_hyp_9156) (by norm_num)
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_724) h_lt_hyp_894.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm sumDef_588 => ?_⟩
  have matrix_eq_zero_lem_168 : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((discr_abs_le_lem_18 F).trans hP.discr)) h_lt_hyp_894.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (log_height_ne_zero_lem_4 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_eq_hyp_1326 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (witt_subspace_prop_of_mvpoly_poly_lem_232 hP (le_max_left _ _) matrix_eq_zero_lem_168.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_not_hyp_164 s h_le_hyp_9414
    exact witt_subspace_prop_of_witt_mvpoly_lem_92 (hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (IsPolyCoeffNatDegLePred6 _ _) (fun l => h_finrank_le_hyp_42 l _ _) h_le_hyp_9414 hτ
      (sumDef_588 p (lt_of_le_of_lt (le_max_left _ _) hp) h_not_hyp_164 s)) (le_max_right _ _)

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
