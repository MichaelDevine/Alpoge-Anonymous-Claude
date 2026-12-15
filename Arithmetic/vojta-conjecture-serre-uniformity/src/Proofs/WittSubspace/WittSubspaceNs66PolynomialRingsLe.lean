module
public import Proofs.WittSubspace.WittSubspaceNs66RationalMvpolyPoly66

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.V.EffectiveForm
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private theorem WittSubspaceNs1180.polynomial_rings_le_lem_666 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

private theorem WittSubspaceNs1180.polynomial_rings_le_lem_278 {a : ℕ} {G : ℕ → ℕ} (hG : WittSubspaceNs1180 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := hG.polynomial_rings_le_lem_666 x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem witt_subspace_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem artin_galois_le_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') :
    submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_subspace_le_of_prime_lem_4 h))

private theorem witt_subspace_prop_of_witt_mvpoly_lem_92 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {e : σ → α}
    {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : WittSubspaceNs468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    WittSubspaceNs468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_subspace_le_of_prime_lem_4 hk), h2, fun Q hQ => ?_, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (artin_galois_le_of_prime_lem_20 _ hk) _) (witt_subspace_le_of_prime_lem_4 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_subspace_le_of_prime_lem_4 hk hB,
    SetLike.le_def.1 (mul_le_mul' (artin_galois_le_of_prime_lem_20 _ hk) (witt_subspace_le_of_prime_lem_4 hk)) hB'⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_232 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : PolynomialRingsNs2298 den num k ρ J c z τ M) (hk : k ≤ k') (matrix_eq_zero_lem_168 : 0 ≤ J) :
    PolynomialRingsNs2298 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  artin_galois_ne_zero_of_matrix_det_lem := h.artin_galois_ne_zero_of_matrix_det_lem
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) matrix_eq_zero_lem_168)⟩

private theorem discr_abs_le_lem_24 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  simp only [Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6]
  linarith

theorem witt_subspace_eq_lem_320 : PolynomialRingsNs1112 := by
  intro a G G' core_arithmetic_exists_lem_630 witt_mvpoly_poly_le_lem_6 bound core_arithmetic_prop_lem_2590 γ α β σ _ _ _ _ den num e u n k d κ g Q r hσ hn hk hg
    hden hnum hr
  classical
  have hG := core_arithmetic_exists_lem_630.1
  have hmono := hG.1
  have h_tot_deg_le_hyp_6 := (bound γ α den g hden).1
  have h_eq_hyp_2344 := fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, h_step_hyp_14332⟩ := witt_mvpoly_poly_le_lem_6 n g hn
  set A : ℕ := k * (d * k * t + 1) with hA
  obtain ⟨E, k', h_exp_eq_hyp_8, hk'⟩ := h_step_hyp_14332 k κ A
  set subsetLogPrice : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + d + A + A + κ + E + card γ + card α + card β + card σ ≤ subsetLogPrice := by
    omega
  obtain ⟨ρ, hρ, h_eq_hyp_1326⟩ := core_arithmetic_prop_lem_2590 γ α β σ den num e u n (max k k') d A A κ E subsetLogPrice Q r hσ hn hsize
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hden (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) (by omega)) hr
  have hg1 : 2 * g ≤ G g := by have := hG.polynomial_rings_le_lem_278 g; omega
  have polynomial_rings_eq_lem_2624 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hg2 : g ≤ G (G g) := by
    have h1 := hG.polynomial_rings_le_lem_278 g
    have h2 := hG.polynomial_rings_le_lem_278 (G g)
    omega
  have val_fld_2980 : A ≤ G (G (G g)) := by
    refine le_trans ?_ (hG.polynomial_rings_le_lem_666 _)
    have core_arithmetic_eq_lem_1694 : k ≤ G (G g) := by omega
    have has_deriv_eq_lem_62 : d ≤ G (G g) := by omega
    have h1 : d * k * t ≤ G (G g) * G (G g) * G (G g) :=
      Nat.mul_le_mul (Nat.mul_le_mul has_deriv_eq_lem_62 core_arithmetic_eq_lem_1694) polynomial_rings_eq_lem_2624
    have h2 : A ≤ G (G g) * (G (G g) * G (G g) * G (G g) + 1) :=
      Nat.mul_le_mul core_arithmetic_eq_lem_1694 (by omega)
    refine h2.trans ?_
    set y := G (G g)
    nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
  have hg3 : g ≤ G (G (G g)) := hg2.trans (by have := hG.polynomial_rings_le_lem_278 (G (G g)); omega)
  have h_le_hyp_2660 : E + k' ≤ G (G (G (G (G g)))) := by
    refine h_exp_eq_hyp_8.trans (hmono ?_)
    have := hG.polynomial_rings_le_lem_278 (G (G (G g)))
    omega
  have h_le_hyp_3882 : subsetLogPrice ≤ G (G (G (G (G (G g))))) := by
    have h4 := hG.polynomial_rings_le_lem_278 (G (G (G g)))
    have h5 := hG.polynomial_rings_le_lem_278 (G (G (G (G g))))
    have core_arithmetic_eq_lem_23628 := hG.polynomial_rings_le_lem_278 (G (G (G (G (G g)))))
    omega
  have val_fld_4214 : G subsetLogPrice ≤ G' g := by
    refine (hmono h_le_hyp_3882).trans ?_
    refine le_trans ?_ (core_arithmetic_exists_lem_630.2 g)
    have h_dvd_hyp_98 := hG.polynomial_rings_le_lem_278 (G (G (G (G (G (G (G g)))))))
    have h7 := hG.polynomial_rings_le_lem_278 (G (G (G (G (G (G g))))))
    have h_eq_hyp_32 := hG.polynomial_rings_le_lem_278 (G (G (G (G (G (G (G (G g))))))))
    have core_arithmetic_eq_lem_2660 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [core_arithmetic_eq_lem_2660]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G subsetLogPrice := by positivity
  have h_lt_hyp_894 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) val_fld_4214) h_lt_hyp_894.le), ?_⟩
  intro F _ _ hd J γ' c z τ M hP hγ hnorm sumDef_588
  have matrix_eq_zero_lem_168 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((discr_abs_le_lem_24 F).trans hP.discr)) h_lt_hyp_894.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (Real.log_nonneg (le_max_left _ _)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine h_eq_hyp_1326 F hd J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (witt_subspace_prop_of_mvpoly_poly_lem_232 hP (le_max_left _ _) matrix_eq_zero_lem_168.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((d : ℝ) * ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (A : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_not_hyp_164 s h_le_hyp_9414
    exact witt_subspace_prop_of_witt_mvpoly_lem_92 (hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (h_tot_deg_le_hyp_6 _ _) (fun l => h_eq_hyp_2344 l _ _) h_le_hyp_9414
      hτ (sumDef_588 p (lt_of_le_of_lt (le_max_left _ _) hp) h_not_hyp_164 s)) (le_max_right _ _)

end Arithmetic2.V.WittSubspaceNs66
