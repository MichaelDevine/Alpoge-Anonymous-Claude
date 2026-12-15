import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.ArtinGalois.ArtinGaloisNs1708MvpolyPoly6

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V NumberField Module SmoothCurve SmoothCurve.AbelianHeightsStateNs.PolynomialRingsNs1124 ArtinGaloisNs1708 WithZero MilnorWood
namespace WittSubspaceNs414

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {x : CoreArithmeticNs226 K L} {τ u : L} {ρ : K}

omit [IsAlgClosed K] [CoreArithmeticNs2252 K L] in
theorem artin_galois_eq_lem_3096 (hρ : ρ ≠ 0) (ou : x.nat_deg_exists_lem u = 1) : x.nat_deg_exists_lem (ρ⁻¹ • u) = 1 := by
  have u0 : u ≠ 0 := fun h => by simp [h, CoreArithmeticNs226.nat_deg_exists_lem] at ou
  rw [Algebra.smul_def, x.artin_galois_ne_zero_lem_4 ((map_ne_zero _).2 (inv_ne_zero hρ)) u0, x.artin_galois_ne_zero_lem_566, ou, zero_add]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 (h_step_hyp_46492 : x.nat_deg_exists_lem τ = 1) (ou : x.nat_deg_exists_lem u = 1) : x.ev (τ / ρ⁻¹ • u) = x.ev (τ / u) * ρ := by
  have u0 : u ≠ 0 := fun h => by simp [h, CoreArithmeticNs226.nat_deg_exists_lem] at ou
  have h_lt_hyp_930 : τ ≠ 0 := fun h => by simp [h, CoreArithmeticNs226.nat_deg_exists_lem] at h_step_hyp_46492
  rw [Algebra.smul_def, map_inv₀, mul_comm, ← div_div, div_inv_eq_mul, x.matrix_linear_prop_lem_644 _ (abs_le_lem_1042 x ρ),
    x.mvpoly_poly_eq_lem_994 (f := algebraMap K L ρ) (a := ρ) (by simp)]
  rw [map_div₀, x.sum_eq_zero_lem_206 u0, x.sum_eq_zero_lem_206 h_lt_hyp_930, h_step_hyp_46492, ou, div_self exp_ne_zero]

end

variable {E : Type} [Field E] [NumberField E]

theorem inf_place_fin_place_ne_zero_of_sum_lem (M : ℕ) : ∑ v : InfinitePlace E, v.mult * Real.log (v (M : E)) = finrank ℚ E * Real.log M := by
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem convex_measure_eq_lem_512 {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {μ : InfinitePlace E → E} {μ' : FinitePlace E → E}
    (h : ∀ v, μ v ≠ 0) (h' : ∀ v, μ' v ≠ 0) (fin : (Set.range μ').Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v * (M : E)⁻¹)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v * M')) =
      ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v)) -
        finrank ℚ E * (Real.log M + Real.log M') := by
  have n : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have n' : (M' : E) ≠ 0 := Nat.cast_ne_zero.2 hM'
  have e : ∀ v : InfinitePlace E, Real.log (v (μ v * (M : E)⁻¹)) = Real.log (v (μ v)) - Real.log (v M) := fun v => by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      Real.log_div (InfinitePlace.pos_iff.2 (h v)).ne' (InfinitePlace.pos_iff.2 n).ne']
  have e' : ∀ v : FinitePlace E, Real.log (v (μ' v * M')) = Real.log (v (μ' v)) + Real.log (v M') := fun v => by
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h' v)).ne' (FinitePlace.pos_iff.2 n').ne']
  have := fin_place_log_eq_zero_of_inf_place_lem_10 n'
  simp only [e, e', mul_sub, Finset.sum_sub_distrib]
  rw [finsum_add_distrib (fin_place_log_eq_lem_2 fin h') (fin_place_log_eq_lem_2 Set.finite_range_const fun _ => n')]
  rw [inf_place_fin_place_ne_zero_of_sum_lem] at this ⊢
  linarith

theorem fin_place_abs_ne_lem {ν : FinitePlace E → E} (fin : (Set.range ν).Finite) (h : ∀ v, ν v ≠ 0) :
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite :=
  (fin_place_log_eq_lem_2 fin h).subset fun v core_arithmetic_eq_lem_15176 => Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.2 (h v)) core_arithmetic_eq_lem_15176

end WittSubspaceNs414
open WittSubspaceNs414

theorem log_ne_zero_lem_6 (h : WittSubspaceStruct218) : MatrixLinearNs2012.IsIdealFinrankExistsPred := by
  classical
  intro N hN
  refine ⟨Real.log (8 * N ^ 5 : ℕ) + Real.log (N ^ 3 : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ A I ψ g m x y τ T H hg hm hA ap hI hT ⟨s, hs⟩
  subst hm
  have M0 : 8 * N ^ 5 ≠ 0 := by positivity
  have MatrixLinearNs328 : N ^ 3 ≠ 0 := by positivity
  obtain ⟨s₁, h₁⟩ := h.val_fld_258 K L F A ψ _ x y τ hA ap
  choose! s₂ h₂ using fun (ρ : K) (hρ : ρ ≠ 0) (Δ : ArtinGaloisNs88 K L) (matrix_linear_ne_zero_lem_350 : Δ ∈ T) => h.val_fld_6348 K L F A ψ g _ x y τ
    (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) hA ap (artin_galois_eq_lem_3096 hρ (hT Δ matrix_linear_ne_zero_lem_350).1.ord)
  obtain ⟨E, _, _, _, σ, sub⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 F
    ((s ∪ s₁) ∪ (T.biUnion (s₂ ((8 * N ^ 5 : ℕ) : K)⁻¹) ∪ T.biUnion (s₂ (N ^ 3 : ℕ))))
  simp only [Finset.coe_union, Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion₂_subset_iff] at sub
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub.1.1
  obtain ⟨χ, inj, hχ⟩ := h₁ E σ sub.1.2
  have fin := convex_measure_eq_lem_52 (σ : E →+* K) T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩
  have d : ∀ v : InfinitePlace E, ∃ ι, IsDivisorDisc g χ v.1 ι (μ v * ((8 * N ^ 5 : ℕ) : E)⁻¹) := fun v => by
    obtain ⟨Δ, matrix_linear_ne_zero_lem_350, e, φ, hφ, w⟩ := hμ v
    refine h₂ _ (inv_ne_zero (Nat.cast_ne_zero.2 M0)) Δ matrix_linear_ne_zero_lem_350 E σ χ _ _ {a | ‖φ a‖ ≤ 1} (sub.2.1 Δ matrix_linear_ne_zero_lem_350) hχ ?_
      (fun a m => (hφ a).ge.trans m)
      ((h.val_fld_4646 K L g _ N x y Δ _ hg hN ap (hT Δ matrix_linear_ne_zero_lem_350).1).2 φ (by push_cast; rfl) (hT Δ matrix_linear_ne_zero_lem_350).2 w)
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 hA.param (hT Δ matrix_linear_ne_zero_lem_350).1.ord, map_mul, map_inv₀, map_natCast, ← e, RingHom.coe_coe]
  have d' : ∀ v : FinitePlace E, ∃ ι, IsDivisorDisc g χ v.1 ι (μ' v * (N ^ 3 : ℕ)) := fun v => by
    obtain ⟨Δ, matrix_linear_ne_zero_lem_350, e, W, hW, w⟩ := hμ' v
    refine h₂ _ (Nat.cast_ne_zero.2 MatrixLinearNs328) Δ matrix_linear_ne_zero_lem_350 E σ χ _ _ W.toSubring (sub.2.2 Δ matrix_linear_ne_zero_lem_350) hχ ?_ (fun a m => (hW a).1 m)
      ((h.val_fld_4646 K L g _ N x y Δ _ hg hN ap (hT Δ matrix_linear_ne_zero_lem_350).1).1 W.toSubring (by push_cast; rfl) w)
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 hA.param (hT Δ matrix_linear_ne_zero_lem_350).1.ord, map_mul, map_natCast, ← e, RingHom.coe_coe]
  refine ⟨E, _, inferInstance, _, χ, _, _, inj, fun i f m => σ.injective ?_, d, d', fin_place_abs_ne_lem
    ((fin.image (· * ((N ^ 3 : ℕ) : E))).subset ?_) fun v => (d' v).elim fun _ e => e.1, ?_⟩
  · exact ((hχ i f).trans (((y i).artin_galois_iff_lem_356 (hI f m i).le).2 (hI f m i))).trans (map_zero σ).symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [convex_measure_eq_lem_512 M0 MatrixLinearNs328 (fun v => (d v).elim fun _ e => left_ne_zero_of_mul e.1)
    (fun v => (d' v).elim fun _ e => left_ne_zero_of_mul e.1) fin, ← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E),
    finrank_mul_finrank]
  linarith

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
