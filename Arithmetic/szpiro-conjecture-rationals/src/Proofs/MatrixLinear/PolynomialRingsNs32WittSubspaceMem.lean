module
public import Proofs.CoreArithmetic.Arithmetic2Mono
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs32
open Arithmetic2 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem witt_subspace_mem_lem_394 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    IsSubmoduleAbsLePred p dep K ω a ≤ IsSubmoduleAbsLePred p dep K ω b := by
  intro f hf
  rw [IsSubmoduleAbsLePred, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  exact fun m hm => (show deg_ne_lem p ω m ≤ a from hf hm).trans h

theorem matrix_linear_le_of_prime_lem_36 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ U j := by
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
  have h0 : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ (witt_subspace_mem_lem_394 p _ K 1 hk'))
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf_right _ (witt_subspace_mem_lem_394 p _ K 1 hk'))
      (iInf_mono fun f => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mul_mem_mul (sup_le_sup (sup_le_sup le_rfl h0) ih ha) (witt_subspace_mem_lem_394 p _ K 1 hk' hb)))

theorem matrix_linear_prop_lem_1220 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k k' J₀ Q : ℕ} (hk : 0 < k)
    (h_le_hyp_916 : k ≤ k') (h : MvpolyPolyDiscrStruct4 d ι κ n s k' J₀ Q) : MvpolyPolyDiscrStruct4 d ι κ n s k J₀ Q := by
  intro F _ _ hF J z ρ u g τ γ M matrix_eq_zero_lem_168 hD hz hρ hu hM hMk
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 h_le_hyp_916
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) matrix_eq_zero_lem_168
  have hinv : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (Nat.cast_pos.2 hk) hk'
  obtain ⟨p, hp, σ, h1, h2, h3, h4⟩ := h F hF J z ρ u g τ γ M matrix_eq_zero_lem_168 hD hz
    (fun i => ⟨(hρ i).1.trans h_le_hyp_916, (hρ i).2⟩)
    (fun j hj => ⟨(hu j hj).1.trans h_le_hyp_916, (hu j hj).2.1, (hu j hj).2.2.1,
      le_trans (by linarith) (hu j hj).2.2.2⟩)
    hM (hMk.trans (mul_le_mul_of_nonneg_right hk' h_lt_hyp_1466))
  exact ⟨p, hp, σ, h1, lt_of_le_of_lt h_le_hyp_916 h2, h3, fun G hG => h4 G (matrix_linear_le_of_prime_lem_36 h_le_hyp_916 _ _ _ _ s hG)⟩

theorem matrix_linear_prop_lem_1864 {constantSizeC blockSize : ℕ → ℕ} (hM : IsWittSubspaceExistsPred10) (hC : IsCardExistsPred90 constantSizeC) (hO : IsCardLePred122 blockSize) :
    IsWittSubspaceExistsPred298 := by
  intro d ι κ _ _ n s k hn hk
  obtain ⟨m, hm⟩ : ∃ m, m = max k (max (Fintype.card ι) (max (Fintype.card κ) (max d (max n s)))) := ⟨_, rfl⟩
  have artin_galois_eq_lem_8704 : k ≤ m := by omega
  have h_card_le_hyp_324 : Fintype.card ι ≤ m := by omega
  have h_card_le_hyp_188 : Fintype.card κ ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hnm : n ≤ m := by omega
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : s ≤ m := by omega
  have hsq : m * m ≤ blockSize m := by rw [← sq]; exact hO.1 m
  have h_le_hyp_3340 : m ≤ blockSize m := le_trans (Nat.le_mul_of_pos_left m (by omega)) hsq
  obtain ⟨𝒯, hT, h⟩ := hC (ι × Fin d) (κ × Fin d) Unit n s (blockSize m)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h_card_le_hyp_324 hdm).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h_card_le_hyp_188 hdm).trans hsq)
    (by rw [Fintype.card_unit]; omega) hn (hnm.trans h_le_hyp_3340) (polynomial_rings_eq_of_mvpoly_poly_lem_560.trans h_le_hyp_3340)
  obtain ⟨J₀, Q, hH⟩ := abs_exists_lem_18 hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, matrix_linear_prop_lem_1220 hk artin_galois_eq_lem_8704 (hO.2 d ι κ n s m _ _ h_card_le_hyp_324 h_card_le_hyp_188 hdm hn hnm polynomial_rings_eq_of_mvpoly_poly_lem_560 (h J₀ Q hH))⟩

end Arithmetic2.V.PolynomialRingsNs32
