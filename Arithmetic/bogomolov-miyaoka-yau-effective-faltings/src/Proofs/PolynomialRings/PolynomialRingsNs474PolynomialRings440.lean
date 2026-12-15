module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.ArtinGalois.ArtinGaloisNs996ArtinGaloisExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs474
open MvPolynomial

variable (S : MatrixLinearNs708)

theorem polynomial_rings_prop_lem_440 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (a : S.G.CoreArithmeticNs62 S.E) :
    S.Integral O a := by
  classical
  have hx := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 a
  obtain ⟨o, -, ho⟩ := hx.polynomial_rings_eq_lem_40
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun l => O.valuation (a.1.rep l)) ⟨o, Finset.mem_univ _⟩
  have hm0 : a.1.rep m ≠ 0 := by
    intro h
    have := hm o (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ho this
  refine (ArtinGaloisNs996.artin_galois_iff_lem_200 S O a).2 ⟨_, hx, m, hΛ m, hm0, fun l => ?_⟩
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hm0)]
  exact hm l (Finset.mem_univ _)

theorem polynomial_rings_prop_of_prime_val_lem (h_eq_hyp_8782 : PolynomialRingsNs924) (h_finrank_le_hyp_46 : PolynomialRingsNs1814) (h_step_hyp_29370 : CombinatoricsGraphNs320)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {O : ValuationSubring S.E} (h_step_hyp_58940 : S.ArtinGaloisNs3078 O) {p : ℕ} (hp : p.Prime)
    (h_step_hyp_11210 : O.valuation (p : S.E) < 1) {H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)} (log_height_le_lem_26 : MatrixLinearNs18 H)
    {A : Set (S.G.CoreArithmeticNs62 S.E)} {τ : S.E ≃ₐ[S.k] S.E} (h_step_hyp_63080 : IsNormLePred4 O 1 τ)
    (h_step_hyp_10044 : ∀ b, b ∈ H ↔ S.arithmeticAction τ b ∈ H) (hτ2 : ∀ u : S.G.CoreArithmeticNs62 S.E, p ^ 2 • u = 0 → S.arithmeticAction τ u = u)
    (h_mem_hyp_3518 : ∀ x ∈ A, S.arithmeticAction τ x ∈ A) (h_exists_hyp_262 : ∀ x ∈ A, IsOfFinAddOrder (S.arithmeticAction τ x - x))
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.CoreArithmeticNs62 S.E, p • u = 0 → x' - x - u ∈ H → u ∈ H) :
    ∀ x ∈ A, S.arithmeticAction τ x - x ∈ H := by
  classical
  obtain ⟨H', H₁, hH, hH₁, h_step_hyp_5942⟩ := h_eq_hyp_8782 S O h_step_hyp_58940
  obtain ⟨-, hL⟩ := h_finrank_le_hyp_46 S O h_step_hyp_58940
  have h_mem_hyp_1212 : ∀ b ∈ H, S.arithmeticAction τ b ∈ H := fun b hb => (h_step_hyp_10044 b).1 hb
  have h2 : ∀ y, p ^ 2 • y ∈ H → S.arithmeticAction τ y - y ∈ H := by
    intro y hy
    obtain ⟨h, hh, hph⟩ := log_height_le_lem_26 (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hy
    have hfix := hτ2 (y - h) (by rw [smul_sub, hph, sub_self])
    have e : S.arithmeticAction τ y - y = S.arithmeticAction τ h - h := by
      rw [map_sub] at hfix
      rw [← sub_eq_zero] at hfix ⊢
      rw [← hfix]; abel
    rw [e]
    exact sub_mem (h_mem_hyp_1212 h hh) hh
  have h_step_hyp_53676 : ∀ j : ℕ, ∀ x ∈ A, (S.arithmeticAction τ ^ j) x ∈ A := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_mem_hyp_3518 x hx)
  intro x hx
  have hxi := polynomial_rings_prop_lem_440 S hΛ O x
  have hd : S.arithmeticAction τ x - x ∈ H₁ :=
    (h_step_hyp_5942 _ ((hH _).2 (ArtinGaloisNs996.artin_galois_prop_lem_784 S h_step_hyp_63080 hxi)) x ((hH _).2 hxi)).2
      (ArtinGaloisNs996.artin_galois_prop_lem_2280 S h_step_hyp_63080 hxi)
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h_exists_hyp_262 x hx)
  obtain ⟨e, he⟩ := ArtinGaloisNs996.artin_galois_eq_zero_of_prime_val_lem S hp h_step_hyp_11210 hL hH₁ hd hnpos.ne' hn
  by_contra hns
  obtain ⟨j, hj1, hj2⟩ :=
    ArtinGaloisNs996.artin_galois_mem_of_prime_lem_68 h_step_hyp_29370 H (S.arithmeticAction τ) h_mem_hyp_1212 hp h2
      (by rw [he]; exact zero_mem _) hns
  obtain ⟨h, hh, hph⟩ := log_height_le_lem_26 p hp.ne_zero _ hj2
  have hu : (S.arithmeticAction τ ^ j) x - x - h ∈ H :=
    hsep x hx _ (h_step_hyp_53676 j x hx) _ (by rw [smul_sub, hph, sub_self]) (by simpa using hh)
  exact hj1 (by simpa using add_mem hu hh)

end Corollaries.LogCotangent.PolynomialRingsNs474
