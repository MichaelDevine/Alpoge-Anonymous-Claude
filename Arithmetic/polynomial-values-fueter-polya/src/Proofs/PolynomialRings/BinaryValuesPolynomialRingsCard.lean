module
public import Proofs.PolynomialRings.BinaryValuesPolynomialRings846

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial Filter Topology
open scoped Polynomial

namespace PolynomialRingsNs862

open Classical in
theorem polynomial_rings_prop_of_card_abs_lem_2 {f H : BinaryPolynomial} {S : Set (ℚ × ℚ)} {δ C C' : ℝ} {L : Finset (ℚ[X] × ℚ[X])}
    (hSp : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
      val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N ^ (1 - δ))
    (h_step_hyp_40454 : ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ, (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ,
      val H z = 0 ∧ val f z = r ∧ ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) →
      (T.card : ℝ) ≤ C' * N ^ (1 / 2 : ℝ))
    (core_arithmetic_eq_lem_7230 : ∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n)
    (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f S L n).card : ℝ) ≤
      C * (N : ℝ) ^ (1 - δ) + C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
  choose z h_step_hyp_3496 hzf using core_arithmetic_eq_lem_7230
  set M := (Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f S L n with hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : ∀ n ∈ M, |((val f (z n) : ℚ) : ℝ)| ≤ N := fun n hn => by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    rw [hzf n, Rat.cast_natCast, Nat.abs_cast]
    exact_mod_cast Nat.lt_succ_iff.mp h
  have hA : ((M.filter fun n => ¬ val H (z n) = 0).card : ℝ) ≤ C * (N : ℝ) ^ (1 - δ) := by
    have hinj : Set.InjOn z (M.filter fun n => ¬ val H (z n) = 0) := fun a _ b _ hab => by
      have h := (hzf a).symm.trans ((congrArg (val f) hab).trans (hzf b))
      exact_mod_cast h
    rw [← Finset.card_image_of_injOn hinj]
    refine hSp N hN' _ fun w hw => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h_le_hyp_11278, hH⟩ := Finset.mem_filter.mp hn
    exact ⟨h_step_hyp_3496 n, hH, hle n h_le_hyp_11278⟩
  have hB : ((M.filter fun n => val H (z n) = 0).card : ℝ) ≤ C' * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have e := Finset.card_image_of_injective (M.filter fun n => val H (z n) = 0)
      (Nat.cast_injective (R := ℚ))
    rw [← e]
    refine h_step_hyp_40454 N hN' _ fun r hr => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h_le_hyp_11278, hH⟩ := Finset.mem_filter.mp hn
    refine ⟨?_, z n, hH, hzf n, fun l hl heq =>
      (Finset.mem_filter.mp h_le_hyp_11278).2 ⟨l, hl, z n, h_step_hyp_3496 n, hzf n, heq⟩⟩
    simpa [hzf n] using hle n h_le_hyp_11278
  have e := Finset.card_filter_add_card_filter_not (s := M) (fun n => val H (z n) = 0)
  rw [← e]
  push_cast
  linarith

theorem polynomial_rings_le_lem_716 (C C' δ P : ℝ) (hδ : 0 < δ) (hP : 0 < P) : ∃ x₀ : ℝ, ∀ N : ℝ, x₀ ≤ N →
    1 ≤ N → C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ) < N / P := by
  have ht : Tendsto (fun x : ℝ => |C| * x ^ (-δ) + |C'| * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ).const_mul |C|).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |C'|)
    simpa using h
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (inv_pos.mpr hP)))
  refine ⟨x₀, fun N hN h1 => ?_⟩
  have h_le_hyp_1950 : 0 < N := by linarith
  have e1 : N ^ (1 - δ) = N * N ^ (-δ) := by
    rw [sub_eq_add_neg, Real.rpow_add h_le_hyp_1950, Real.rpow_one]
  have e2 : N ^ (1 / 2 : ℝ) = N * N ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_one_add' h_le_hyp_1950.le (by norm_num)]
    norm_num
  calc C * N ^ (1 - δ) + C' * N ^ (1 / 2 : ℝ)
      ≤ |C| * N ^ (1 - δ) + |C'| * N ^ (1 / 2 : ℝ) := by
        gcongr <;> exact le_abs_self _
    _ = N * (|C| * N ^ (-δ) + |C'| * N ^ (-(1 / 2 : ℝ))) := by rw [e1, e2]; ring
    _ < N * P⁻¹ := mul_lt_mul_of_pos_left (hx₀ N hN) h_le_hyp_1950
    _ = N / P := (div_eq_mul_inv N P).symm

end PolynomialRingsNs862

open PolynomialRingsNs862 in
theorem polynomial_rings_eq_lem_3816 : IsPolynomialRingsEqPred1322 := by
  classical
  intro h_step_hyp_40454 f S hS hSp core_arithmetic_eq_lem_7230
  obtain ⟨H, δ, C, hH, hδ, h_step_hyp_9092⟩ := hSp
  obtain ⟨L, C', hL, h_step_hyp_47908⟩ := h_step_hyp_40454 f H hH
  obtain ⟨D, n₁, hD, hper⟩ := polynomial_rings_iff_of_poly_lem_4 hS hL
  refine ⟨L, ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m, hm, h_step_hyp_49642⟩ : ∃ m, n₁ + 1 ≤ m ∧ ¬ IsPolyIffPred6 f S L m := by
    by_contra h
    exact coeff_ne_zero_of_val_lem ⟨n₁ + 1, fun n hn => by_contra fun h' => h ⟨n, hn, h'⟩⟩
  obtain ⟨x₀, hx₀⟩ := polynomial_rings_le_lem_716 C C' δ ((m : ℝ) + D) hδ (by positivity)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈x₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, h_le_hyp_9864⟩ : ∃ N : ℕ, N = m + k * D := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hbound := polynomial_rings_prop_of_card_abs_lem_2 h_step_hyp_9092 h_step_hyp_47908 core_arithmetic_eq_lem_7230 N hN1
  have hcard : k + 1 ≤ ((Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f S L n).card := by
    have h := Finset.card_le_card_of_injOn (s := Finset.range (k + 1))
      (t := (Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f S L n) (fun j => m + j * D)
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ?_, fun h => h_step_hyp_49642 ((hper m (by omega) j).mpr h)⟩
        have : j * D ≤ k * D := Nat.mul_le_mul_right _ (by omega)
        change m + j * D < N + 1
        omega)
      (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hD (by simpa using hab))
    simpa using h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (N : ℝ) / ((m : ℝ) + D) ≤ k + 1 := by
    rw [div_le_iff₀ (by positivity), h_le_hyp_9864]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m),
      (Nat.cast_nonneg (α := ℝ) D)]
  have hx : x₀ ≤ N := by
    have h1 : x₀ ≤ k := hk ▸ Nat.le_ceil x₀
    have h2 : k ≤ N := by
      rw [h_le_hyp_9864]
      exact le_add_left (Nat.le_mul_of_pos_right k hD)
    exact h1.trans (by exact_mod_cast h2)
  have h_step_hyp_47216 := hx₀ N hx (by exact_mod_cast hN1)
  have h_card_le_hyp_198 :
      ((k : ℝ) + 1) ≤ (((Finset.range (N + 1)).filter fun n => ¬ IsPolyIffPred6 f S L n).card : ℝ) := by
    exact_mod_cast hcard
  linarith

end Arithmetic2.Deduction.BinaryValues
