module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.Galois.GaloisIntermediateFieldValuationMem

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1476
open MvPolynomial

variable (S : AuxNs1802)

theorem aux_lem_7106 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E)
    (a : S.G.AuxStruct13 S.E) :
    S.Integral O a := by
  classical
  have hx := AuxNs3590.AuxStruct13.aux_lem_21389 a
  obtain ⟨o, -, ho⟩ := hx.aux_lem_175
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_max_image Finset.univ (fun l => O.valuation (a.1.rep l)) ⟨o, Finset.mem_univ _⟩
  have hm0 : a.1.rep m ≠ 0 := by
    intro h
    have := hm o (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ho this
  refine (AuxNs2317.aux_iff_lem_613 S O a).2 ⟨_, hx, m, hΛ m, hm0, fun l => ?_⟩
  refine (O.valuation_le_one_iff _).1 ?_
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hm0)]
  exact hm l (Finset.mem_univ _)

theorem mem_of_alg_hom_prime_lem (h_step_50127 : AuxNs2802) (h_step_14446 : AuxNs5432) (h_step_25942 : AuxNs2249)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {O : ValuationSubring S.E} (h_step_52168 : S.AuxNs6688 O) {p : ℕ} (hp : p.Prime)
    (h_step_9840 : O.valuation (p : S.E) < 1) {H : AddSubgroup (S.G.AuxStruct13 S.E)} (aux_sym_2075 : AuxNs53 H)
    {A : Set (S.G.AuxStruct13 S.E)} {τ : S.E ≃ₐ[S.k] S.E} (h_step_55849 : auxDef_824 O 1 τ)
    (h_step_8829 : ∀ b, b ∈ H ↔ S.aux_sym_47 τ b ∈ H) (hτ2 : ∀ u : S.G.AuxStruct13 S.E, p ^ 2 • u = 0 → S.aux_sym_47 τ u = u)
    (h_step_45515 : ∀ x ∈ A, S.aux_sym_47 τ x ∈ A) (h_step_30331 : ∀ x ∈ A, IsOfFinAddOrder (S.aux_sym_47 τ x - x))
    (hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.AuxStruct13 S.E, p • u = 0 → x' - x - u ∈ H → u ∈ H) :
    ∀ x ∈ A, S.aux_sym_47 τ x - x ∈ H := by
  classical
  obtain ⟨H', H₁, hH, hH₁, h_step_5198⟩ := h_step_50127 S O h_step_52168
  obtain ⟨-, hL⟩ := h_step_14446 S O h_step_52168
  have h_step_14949 : ∀ b ∈ H, S.aux_sym_47 τ b ∈ H := fun b hb => (h_step_8829 b).1 hb
  have h2 : ∀ y, p ^ 2 • y ∈ H → S.aux_sym_47 τ y - y ∈ H := by
    intro y hy
    obtain ⟨h, hh, hph⟩ := aux_sym_2075 (p ^ 2) (pow_ne_zero 2 hp.ne_zero) _ hy
    have hfix := hτ2 (y - h) (by rw [smul_sub, hph, sub_self])
    have e : S.aux_sym_47 τ y - y = S.aux_sym_47 τ h - h := by
      rw [map_sub] at hfix
      rw [← sub_eq_zero] at hfix ⊢
      rw [← hfix]; abel
    rw [e]
    exact sub_mem (h_step_14949 h hh) hh
  have h_step_47505 : ∀ j : ℕ, ∀ x ∈ A, (S.aux_sym_47 τ ^ j) x ∈ A := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_step_45515 x hx)
  intro x hx
  have hxi := aux_lem_7106 S hΛ O x
  have hd : S.aux_sym_47 τ x - x ∈ H₁ :=
    (h_step_5198 _ ((hH _).2 (AuxNs2317.of_alg_hom_lem_63 S h_step_55849 hxi)) x ((hH _).2 hxi)).2
      (AuxNs2317.of_alg_hom_lem_161 S h_step_55849 hxi)
  obtain ⟨n, hnpos, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (h_step_30331 x hx)
  obtain ⟨e, he⟩ := AuxNs2317.eq_zero_of_prime_lem_16 S hp h_step_9840 hL hH₁ hd hnpos.ne' hn
  by_contra hns
  obtain ⟨j, hj1, hj2⟩ :=
    AuxNs2317.mem_of_prime_lem_86 h_step_25942 H (S.aux_sym_47 τ) h_step_14949 hp h2
      (by rw [he]; exact zero_mem _) hns
  obtain ⟨h, hh, hph⟩ := aux_sym_2075 p hp.ne_zero _ hj2
  have hu : (S.aux_sym_47 τ ^ j) x - x - h ∈ H :=
    hsep x hx _ (h_step_47505 j x hx) _ (by rw [smul_sub, hph, sub_self]) (by simpa using hh)
  exact hj1 (by simpa using add_mem hu hh)

end AuxNs3019.AuxNs3294.AuxNs1476
