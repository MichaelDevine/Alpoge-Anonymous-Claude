module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

private def idealDef_236 (A L : Type) [CommRing A] [Field L] [Algebra A L] (z : L) :
    Ideal A :=
  Submodule.comap (LinearMap.toSpanSingleton A L z) (LinearMap.range (Algebra.linearMap A L))

private theorem matrix_linear_iff_lem_528 {A L : Type} [CommRing A] [Field L] [Algebra A L] {z : L}
    {r : A} : r ∈ idealDef_236 A L z ↔ ∃ w, algebraMap A L r * z = algebraMap A L w := by
  simp [idealDef_236, Algebra.smul_def, eq_comm]

theorem matrix_linear_eq_lem_8540 : IsMatrixLinearEqPred160 := by
  intro h_mem_hyp_2074 R K _ _ _ g F k _ ρ L _ _ _ z hz
  set J := idealDef_236 ρ.Red L z
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ i E, ρ.red (F.den i) * ρ.red (F.minor E) ∈ J.radical := by
    intro i E
    by_cases hE : ρ.red (F.minor E) = 0
    · simp [hE]
    obtain ⟨n, w, hw⟩ := hz i E hE
    exact ⟨n, matrix_linear_iff_lem_528.2 ⟨w, by simpa [map_pow] using hw⟩⟩
  have hden : ∀ i, ∃ N, ρ.red (F.den i) ^ N ∈ J := by
    intro i
    obtain ⟨m, hm⟩ := h_mem_hyp_2074 R K g F i
    have hmul : ∀ x ∈ Ideal.span (Set.range F.minor), ρ.red (F.den i) * ρ.red x ∈ J.radical := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨E, rfl⟩ := hx
        exact mvpoly_poly_tot_deg_le_lem_206 i E
      | zero => simp
      | add x y _ _ hx hy => simpa [mul_add] using add_mem hx hy
      | smul a x _ hx =>
        simpa [mul_left_comm] using J.radical.mul_mem_left (ρ.red a) hx
    have key := hmul _ hm
    rw [map_pow, ← pow_succ'] at key
    obtain ⟨N, hN⟩ := key
    exact ⟨(m + 1) * N, by rwa [pow_mul]⟩
  obtain ⟨u, v, core_arithmetic_eq_lem_15176, rfl⟩ := IsFractionRing.div_surjective (A := ρ.Red) z
  have abs_sum_le_lem_246 : v ≠ 0 := nonZeroDivisors.ne_zero core_arithmetic_eq_lem_15176
  have h_step_hyp_16782 : algebraMap ρ.Red L v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors core_arithmetic_eq_lem_15176
  obtain ⟨c, rfl⟩ : v ∣ u := by
    refine ρ.matrix_linear_mem_of_val_lem u v abs_sum_le_lem_246 fun i => ?_
    obtain ⟨N, hN⟩ := hden i
    obtain ⟨w, hw⟩ := matrix_linear_iff_lem_528.1 hN
    refine ⟨N, w, IsFractionRing.injective ρ.Red L ?_⟩
    rw [map_mul, map_mul, ← hw]
    field_simp
  exact ⟨c, by rw [map_mul]; field_simp⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
