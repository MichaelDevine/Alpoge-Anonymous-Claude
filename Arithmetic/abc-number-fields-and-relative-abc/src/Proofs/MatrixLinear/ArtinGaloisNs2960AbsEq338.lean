import Proofs.ArtinGalois.ArtinGaloisNs2960SymbolsMvpolyPolySupp

section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2 Arithmetic2.WittSubspaceWeightNs10.Core MvPolynomial NumberField IsDedekindDomain

namespace PolynomialRingsNs1776

theorem abs_eq_lem_338 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))

theorem polynomial_rings_eq_lem_4290 {L : Type} [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    matrix_linear_eventually_lem_124 w q a = -matrix_linear_eventually_lem_124 w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases abs_eq_lem_338 h with rfl | rfl <;> simp
  rw [matrix_linear_eventually_lem_124, matrix_linear_eventually_lem_124, nat_deg_exists_lem, this, WithZero.log_inv, ← neg_div, nat_deg_exists_lem, nat_deg_exists_lem]
  push_cast
  rfl

theorem log_norm_eq_lem_10 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases abs_eq_lem_338 h with rfl | rfl <;> simp

theorem val_eq_of_prime_spectrum_ideal_lem_26 {L : Type} [Field L] [NumberField L] (w : CoreArithmeticInjNs2 L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩

theorem matrix_linear_le_lem_536 {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (finrank_le_lem_260 : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (matrix_eq_zero_lem_168 : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have matrix_linear_eq_lem_4104 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have ConvexMeasureNs1902 : 0 ≤ J := le_trans (by positivity) matrix_eq_zero_lem_168
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ matrix_linear_eq_lem_4104 (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have IsPolynomialRingsExistsPred146 : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left IsPolynomialRingsExistsPred146 (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ matrix_linear_eq_lem_4104]
    refine le_trans ?_ matrix_eq_zero_lem_168
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this matrix_linear_eq_lem_4104.le]
  linarith

variable {d : ℕ} {G : ℕ → ℕ} {monoAbsDef : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}

theorem mvpolyPolyAbsDef_2 (hH : IsLogHeightFinrankLogLePred2 G) (hS : IsGaloisFinrankExistsPred G) (hW : IsMvpolyPolyInfPlaceNeZeroPred4 d G monoAbsDef) (hP : WittSubspaceNs686)
    (hF : LinearRecurrenceStruct4)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : MatrixLinearStateNs X b s r (coeffDef_90 d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d)
    (matrix_eq_zero_lem_168 : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement.ht x₀) (h_le_hyp_6646 : Real.log X ≤ AbcStatement.ht x₀)
    (ht : monoAbsDef (G b) m * Real.log X ≤ AbcStatement.ht x₀) :
    IsMvpolyPolyExistsPred246 X (G b) S₀.combinatorics_graph_eq_of_finrank_lem ∨ MatrixLinearNs100 (G (G b)) m (AbcStatement.ht x₀) S₀.combinatorics_graph_eq_of_finrank_lem := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, polynomial_rings_eq_of_mvpoly_poly_lem_560, hat, hgen, diff_det_eq_of_matrix_lem_6, hfr⟩
  obtain ⟨w, H, τ, AbsStruct68, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen diff_det_eq_of_matrix_lem_6
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, h_step_hyp_25648⟩ := hfr AbsStruct68 hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX polynomial_rings_eq_of_mvpoly_poly_lem_560 ht hat
    (hH X b s r d F x₀ S₀ hd hX hb h_le_hyp_6646) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, h_step_hyp_4030⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [h_step_hyp_4030])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.expDef_4 Empty.elim S₀.combinatorics_graph_eq_of_finrank_lem ϑ (w q) (β q) =
        IsValEqPred ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [ArtinGaloisNs80.expDef_4, IsValEqPred]
      refine if_congr ?_ rfl rfl
      simp only [hβ, LinearRecurrenceSymbolsNs.val, val_eq_of_prime_spectrum_ideal_lem_26 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).ArtinGaloisStruct12 ζ fun i => σ i x₀) = 1)
    simp only [fun q => polynomial_rings_eq_lem_4290 (w q) (q : Nat.Primes) (hph q), eps, log_norm_eq_lem_10 τ h_step_hyp_25648,
        sub_neg_eq_add]
    exact (matrix_linear_le_lem_536 hs (by omega) hat.card (hn.trans hG) hY matrix_eq_zero_lem_168).trans hsum

end PolynomialRingsNs1776
open PolynomialRingsNs1776

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem matrix_linear_le_lem_2256 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : IsSubmoduleAbsLePred p dep K ω γ ≤ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem witt_subspace_mem_lem_580 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  have h0 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
    simpa using abs_mem_lem_232 (p := p) (ω := ω) (γ := 0) (Q := (0 : CoreArithmeticNs16 K dep)) (zero_mem _) 0
  exact matrix_linear_le_lem_2256 h h0

theorem witt_subspace_mem_of_submodule_lem_22 {M M' N N' : Submodule K (CoreArithmeticNs16 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem submodule_le_lem_22 {ω : ι → ℝ} (γ γ' : ℝ) :
    IsSubmoduleAbsLePred p dep K ω γ * IsSubmoduleAbsLePred p dep K ω γ' ≤ IsSubmoduleAbsLePred p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => witt_subspace_mem_lem_190 hQ hR

theorem matrix_linear_mem_of_submodule_lem_122 {ω : ι → ℝ} {M : Submodule K (CoreArithmeticNs16 K dep)} {s t : ℝ} {x y : CoreArithmeticNs16 K dep}
    (hx : x ∈ M * IsSubmoduleAbsLePred p dep K ω s) (hy : y ∈ IsSubmoduleAbsLePred p dep K ω t) :
        x * y ∈ M * IsSubmoduleAbsLePred p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact witt_subspace_mem_of_submodule_lem_22 le_rfl (submodule_le_lem_22 s t) this

theorem matrix_linear_mem_of_submodule_lem_132 {ω : ι → ℝ} {M M' : Submodule K (CoreArithmeticNs16 K dep)} {s s' : ℝ} {x : CoreArithmeticNs16 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * IsSubmoduleAbsLePred p dep K ω s) : x ∈ M' * IsSubmoduleAbsLePred p dep K ω s' :=
  witt_subspace_mem_of_submodule_lem_22 hM (matrix_linear_le_lem_2256 hs) hx

theorem matrix_linear_mem_of_submodule_lem_104 {ω : ι → ℝ} {M : Submodule K (CoreArithmeticNs16 K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : CoreArithmeticNs16 K dep}
    (hx : x ∈ M) : x ∈ M * IsSubmoduleAbsLePred p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (witt_subspace_mem_lem_580 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

theorem submodule_mem_lem_118 {N M : Submodule K (CoreArithmeticNs16 K dep)} (hNM : N ≤ M) {v a g Y : CoreArithmeticNs16 K dep}
    {k q s b : ℝ} (core_arithmetic_eq_lem_15176 : v - (1 + a * g) ∈ N * IsSubmoduleAbsLePred p dep K 1 k) (ha : a ∈ IsSubmoduleAbsLePred p dep K 1 1)
    (hY : Y ∈ IsSubmoduleAbsLePred p dep K 1 q) (h_step_hyp_6388 : g * Y ∈ M * IsSubmoduleAbsLePred p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (h_le_hyp_10258 : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * IsSubmoduleAbsLePred p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact witt_subspace_mem_of_submodule_lem_22 le_sup_left (matrix_linear_le_lem_2256 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact matrix_linear_mem_of_submodule_lem_132 le_sup_right hs (matrix_linear_mem_of_submodule_lem_122 h_step_hyp_6388 ha)
  · exact matrix_linear_mem_of_submodule_lem_132 (hNM.trans le_sup_right) h_le_hyp_10258 (matrix_linear_mem_of_submodule_lem_122 core_arithmetic_eq_lem_15176 hY)
end

section card_le_lem_860
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
end card_le_lem_860

theorem witt_subspace_mem_of_submodule_lem_24 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} {j : ℕ}
    {x : CoreArithmeticNs16 K fun _ : ι => n} (h1 : x ∈ IsSubmoduleAbsLePred p _ K 1 k) (h2 : x ∈ IsSubmoduleAbsLePred p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleAbsDef_20 p K n k r ⊔ null p K n k r τ γ U j) * IsSubmoduleAbsLePred p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem artin_galois_le_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) : submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (matrix_linear_le_lem_2256 (Nat.cast_le.2 hk)))

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

end

end
