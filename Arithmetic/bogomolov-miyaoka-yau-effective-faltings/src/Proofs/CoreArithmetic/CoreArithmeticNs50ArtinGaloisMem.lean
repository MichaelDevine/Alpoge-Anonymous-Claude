import Proofs.CoreArithmetic.CoreArithmeticNs2194CoreArithmeticMem
import Proofs.CoreArithmetic.CoreArithmeticNs2194CoreArithmeticExists

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V Polynomial TensorProduct
open scoped Classical Polynomial.Bivariate

namespace CoreArithmeticNs2194
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem artin_galois_mem_lem_720 {R : Subring K} (c : ComplexAnalyticNs64 K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ gen R {c.φ, c.z} := by
  rw [ComplexAnalyticNs64.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem (witt_subspace_mem_lem_370 (by simp)) _)
  rw [Algebra.smul_def]
  exact mul_mem (core_arithmetic_iff_lem_466 (hp i j)) (pow_mem (witt_subspace_mem_lem_370 (by simp)) _)

theorem core_arithmetic_mem_lem_728 {R : Subring K} {s t : Set L} {h : L} (hh : h ∈ gen R s)
    (ht : ∀ y ∈ t, ∃ n : ℕ, h ^ n * y ∈ gen R s) : ∀ y ∈ gen R t, ∃ n : ℕ, h ^ n * y ∈ gen R s := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, by simpa using core_arithmetic_iff_lem_466 ha⟩
    · exact ht x hx
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert add_mem (mul_mem (pow_mem hh k) hn) (mul_mem (pow_mem hh n) hk) using 1; ring⟩
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert mul_mem hn hk using 1; ring⟩

end CoreArithmeticNs2194
open CoreArithmeticNs2194

theorem core_arithmetic_eq_zero_lem_568 (h : CoreArithmeticStruct242) : CoreArithmeticNs48 := by
  intro K L _ _ _ _ _ _
  refine ⟨core_arithmetic_exists_lem_676, fun m Q d k Δ => ⟨core_arithmetic_eq_lem_3054 Q d k Δ, fun R R' G le _ H => ?_⟩⟩
  have part : ∀ b z, mul H (Set.range fun i => Δ.e i / Δ.u b) z = 0 → z = 0 := fun b z hz => by
    obtain ⟨β, hβ, e⟩ := G.cover b
    have l : ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, gen R {c.φ, c.z} ≤ Δ.ring R b := fun c hc => by
      obtain ⟨e, -, hz, -⟩ := G.artin_galois_eq_lem_7100 b c hc
      exact ideal_eventually_lem.2 ⟨fun _ => core_arithmetic_iff_lem_466, Set.pair_subset (e ▸ (G.mem b).2) hz⟩
    have hh : ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.val c.h ∈ Δ.ring R b := fun c hc =>
      l c hc (artin_galois_mem_lem_720 c fun i j => ((G.artin_galois_eq_lem_7100 b c hc).2.1.coeff i j).2)
    refine complex_analytic_eq_zero_of_mvpoly_poly_lem_26 (Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b).attach (fun c => 1 ⊗ₜ ⟨β c, hβ c⟩) (fun c => 1 ⊗ₜ ⟨_, hh c c.2⟩) ?_ z ?_
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [← tmul_sum, Algebra.TensorProduct.one_def]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_attach (Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b)]
      rfl
    · rintro ⟨c, hc⟩ -
      obtain ⟨-, g, -, he, -⟩ := G.artin_galois_eq_lem_7100 b c hc
      obtain ⟨-, -, -, f, f'⟩ := h.absDef_38 K L m Q R c g
      exact (core_arithmetic_exists_lem_1080 H (t := {c.φ, c.z, (c.val c.h)⁻¹}) (ideal_eventually_lem.2 ⟨fun _ => core_arithmetic_iff_lem_466, Set.range_subset_iff.2 he⟩)
        ⟨_, hh c hc⟩ g.ne (witt_subspace_mem_lem_370 (by simp)) fun y hy => ((f y).1 hy).imp fun _ a => l c hc a).1
        ((core_arithmetic_iff_lem_300 H _).1 (f' R' le H)) z hz
  rintro s (rfl | rfl | rfl) <;> rw [core_arithmetic_iff_lem_300 H]
  · exact part false
  · exact part true
  · have linear_recurrence_eq_lem_96 : Δ.f ≠ 0 := fun e => G.tr (e ▸ isAlgebraic_zero)
    have l : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2) := fun b =>
      matrix_linear_eq_lem_1564 le_rfl (Set.range_subset_iff.2 fun i => ⟨(i, b), rfl⟩)
    refine (core_arithmetic_exists_lem_1080 H (l false) ⟨Δ.f, (G.mem false).2⟩ linear_recurrence_eq_lem_96 (l true (G.mem true).2)
      (core_arithmetic_mem_lem_728 (G.mem false).2 ?_)).2 (part false)
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact ⟨0, witt_subspace_mem_lem_370 ⟨i, by simp⟩⟩
    · refine ⟨2, witt_subspace_mem_lem_370 ⟨i, ?_⟩⟩
      change Δ.e i / Δ.η = Δ.f ^ 2 * (Δ.e i / (Δ.η * Δ.f ^ 2))
      rw [← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 linear_recurrence_eq_lem_96)]

end Arithmetic2.CoreArithmeticNs50
