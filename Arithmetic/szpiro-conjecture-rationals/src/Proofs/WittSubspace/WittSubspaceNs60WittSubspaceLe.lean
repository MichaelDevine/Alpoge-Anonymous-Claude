module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)

private theorem witt_subspace_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type} {k k' : ℕ} (h : k ≤ k') :
    IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem artin_galois_le_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type} {k k' : ℕ}
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_subspace_le_of_prime_lem_4 h))

private theorem WittSubspaceNs468.mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α}
    {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ} (h : WittSubspaceNs468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    WittSubspaceNs468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_subspace_le_of_prime_lem_4 hk), h2, fun Q hQ => ?_, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (artin_galois_le_of_prime_lem_20 _ hk) _) (witt_subspace_le_of_prime_lem_4 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_subspace_le_of_prime_lem_4 hk hB, SetLike.le_def.1 (mul_le_mul' (artin_galois_le_of_prime_lem_20 _ hk) (witt_subspace_le_of_prime_lem_4 hk)) hB'⟩

private theorem PolynomialRingsNs2298.mono {γ α β F : Type} [Field F] [NumberField F] {den : MvPolynomial (γ ⊕ α) ℤ}
    {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ}
    {M : ℤ} (h : PolynomialRingsNs2298 den num k ρ J c z τ M) (hk : k ≤ k') (matrix_eq_zero_lem_168 : 0 ≤ J) :
    PolynomialRingsNs2298 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  artin_galois_ne_zero_of_matrix_det_lem := h.artin_galois_ne_zero_of_matrix_det_lem
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) matrix_eq_zero_lem_168)⟩

theorem witt_subspace_eq_lem_2342 : IsWittSubspaceEqPred446 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 witt_mvpoly_poly_le_lem_6 bound core_arithmetic_prop_lem_2590 γ α β σ _ _ _ _ den num e u n k d κ hn hk r hr
  classical
  obtain ⟨CombinatoricsGraphNs1088, h_tot_deg_le_hyp_6, -⟩ := bound γ α den
  choose ArtinGaloisNs2240 h_eq_hyp_2344 _ using fun l => bound γ α (num l)
  obtain ⟨t, ht⟩ := witt_mvpoly_poly_le_lem_6 n (CombinatoricsGraphNs1088 + ∑ l, ArtinGaloisNs2240 l) hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', hk'⟩ := ht k κ a
  obtain ⟨ρ, hρ, h_eq_hyp_1326⟩ := core_arithmetic_prop_lem_2590 γ α β σ den num e u n (max k k') d a a κ E hn r hr
  refine ⟨ρ, hρ, fun F _ _ hd J γ' c z τ M hP hγ hnorm sumDef_588 => ?_⟩
  have matrix_eq_zero_lem_168 : 0 < J := pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).1.trans hP.discr)) hρ.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (z l) (z l)).2.2.2.1.trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_eq_hyp_1326 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M (hP.mono (le_max_left _ _) matrix_eq_zero_lem_168.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_not_hyp_164 s hden
    have hsum : ∀ l, ArtinGaloisNs2240 l ≤ CombinatoricsGraphNs1088 + ∑ l, ArtinGaloisNs2240 l := fun l =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Nat.le_add_left _ _)
    exact (hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
      (k : ℝ) ((h_tot_deg_le_hyp_6 _ _).trans (Nat.le_add_right _ _)) (fun l => (h_eq_hyp_2344 l _ _).trans (hsum l)) hden hτ
      (sumDef_588 p (lt_of_le_of_lt (le_max_left _ _) hp) h_not_hyp_164 s)).mono (le_max_right _ _)

end Arithmetic2.V.WittSubspaceNs60
