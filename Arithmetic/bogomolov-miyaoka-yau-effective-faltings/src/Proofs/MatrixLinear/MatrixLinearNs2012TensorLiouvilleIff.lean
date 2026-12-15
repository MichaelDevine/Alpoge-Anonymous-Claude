import Proofs.MatrixLinear.MatrixLinearNs2524CoeffEqZero

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V Module WithZero MatrixLinearNs2524
open scoped Classical LaurentSeries

namespace MatrixLinearNs562
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] {W : ValuationSubring K}
  {f : L} {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L}

theorem tensor_liouville_iff_of_prime_lem (h : WittSubspaceStruct88) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : ArtinGaloisNs3152 W f Q) (ht : ν.ConvexMeasureAlgebraNs) (i : Fin m)
    {J : L →ₐ[K] K⸨X⸩} (matrix_eq_zero_lem_168 : ArtinGaloisNs134 (Q i) (convexMeasureDef_242 (Q i) f) J) {d : Derivation K L L} {C : CoreArithmeticNs1746 K L} (hd : d ≠ 0)
    (hC : SchemesCurvesNs732 d C) {n : ℕ} (hn : 2 * genus K L ≤ n + 1) {φ : L} (hφ : φ ∈ matrixDef_200 C) (h0 : φ ≠ 0) : ∃ j : Fin n, ∀ l,
      W.valuation ((J (φ / d f)).coeff l) ≤ W.valuation ((J (φ / d f)).coeff j) := by
  obtain ⟨-, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, -⟩ := h.val_fld_1552 K L W hW f m Q ν ht i
  have linear_recurrence_eq_lem_96 := schemes_curves_ne_zero_lem_158 hd ν.tr
  obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 (ν.core_arithmetic_eq_lem_14220 i).1).2.1 (φ / d f)
  have a0 : a ≠ 0 := by rintro rfl; simp [h0, linear_recurrence_eq_lem_96] at ha
  obtain ⟨z, hz⟩ : ∃ z, φ / d f = a • z := ⟨a⁻¹ • (φ / d f), by rw [smul_inv_smul₀ a0]⟩
  have matrix_linear_mem_lem_1776 : (ν.core_arithmetic_eq_lem_14220 i).1.V.valuation z = 1 := by
    rwa [hz, Algebra.smul_def, map_mul, mul_eq_left₀ (by simpa using a0)] at ha
  have deriv_norm_eq_zero_of_supp_lem : z ∈ matrixDef_200 (C + val_iff_lem_160 K (d f)) := by
    rw [← Submodule.smul_mem_iff _ a0, ← hz, div_eq_mul_inv]
    refine artin_galois_mem_lem_690 hφ ((artin_galois_iff_lem_658 (inv_ne_zero linear_recurrence_eq_lem_96)).2 ?_)
    rw [← witt_subspace_ne_zero_lem_262 (inv_ne_zero linear_recurrence_eq_lem_96) linear_recurrence_eq_lem_96, inv_mul_cancel₀ linear_recurrence_eq_lem_96, artin_galois_iff_lem_718.2 ⟨1, map_one _⟩]
  have CoreArithmeticNs646 : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → (C + val_iff_lem_160 K (d f)) P = 0 := fun P hP => by
    have := (schemes_curves_ne_zero_lem_194 hd P (matrix_linear_le_lem_512 P hP).1).2
    rw [map_sub, d.map_algebraMap, sub_zero] at this
    rw [Finsupp.add_apply, hC P, supp_eq_lem_4, CoreArithmeticNs226.nat_deg_exists_lem, CoreArithmeticNs226.nat_deg_exists_lem, this, neg_add_cancel]
  have c := h.val_fld_3944 K L W hW f m Q ν ht i _ z deriv_norm_eq_zero_of_supp_lem matrix_linear_mem_lem_1776 CoreArithmeticNs646
  rw [map_add, deriv_deg_le_of_mvpoly_poly_lem, (hC.abelianHeightsDef_12 hd).deg_ne_lem.1] at c
  have r : ∀ P, IsConvexMeasureEventuallyPred28 ν i P → P.1 z ≤ exp 0 := fun P hP => CoreArithmeticNs646 P hP ▸ artin_galois_iff_lem_392.1 deriv_norm_eq_zero_of_supp_lem P
  obtain ⟨c1, c2⟩ := h.val_fld_6208 K L W hW f m Q ν ht i J matrix_eq_zero_lem_168 z
    ((core_arithmetic_ne_zero_lem_70 z).2 ⟨((ν.core_arithmetic_eq_lem_14220 i).1.V.valuation_le_one_iff z).1 matrix_linear_mem_lem_1776.le, r⟩)
  have : ¬ ∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1 := by
    rw [c2, CoreArithmeticNs226.sum_eq_zero_lem_206 _ ((ν.core_arithmetic_eq_lem_14220 i).1.val_iff_lem_198.2 matrix_linear_mem_lem_1776), exp_le_exp]
    omega
  push Not at this
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := this
  have ideal_zmod_eventually_lem : 0 ≤ j := by
    by_contra t
    rw [(((h.val_fld_4066 K L _ _).2 J matrix_eq_zero_lem_168 z).1 0).1 (r _ (ν.centre i).symm) j (by omega)] at core_arithmetic_eq_lem_9840
    simp at core_arithmetic_eq_lem_9840
  refine ⟨⟨j.toNat, by omega⟩, fun l => ?_⟩
  rw [hz, coeff_eq_zero_lem, coeff_eq_zero_lem, map_mul, map_mul, Int.toNat_of_nonneg ideal_zmod_eventually_lem]
  exact mul_le_mul_right (((W.valuation_le_one_iff _).2 (c1 l)).trans core_arithmetic_eq_lem_9840) _

end MatrixLinearNs562

theorem coeff_abs_eq_lem_10 (h : WittSubspaceStruct88) : MatrixLinearNs2012.MatrixLinearDefsNs := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J matrix_eq_zero_lem_168 k hk
  rcases k with _ | n
  · refine ⟨1, artin_galois_iff_lem_392.2 fun P => by simp, by simp, fun l _ => ?_⟩
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    exacts [W.one_mem, W.zero_mem]
  obtain ⟨t, t1, t2⟩ := card_dvd_lem (k := K) (F := L)
  obtain ⟨d, d1⟩ := polynomial_rings_eq_lem_6832 t1
  have hd : d ≠ 0 := by rintro rfl; simp at d1
  obtain ⟨C, hC⟩ := schemes_curves_exists_lem_208 hd
  obtain ⟨a, a1, a2⟩ := h.val_fld_6532 K (matrixDef_200 C) W n (coeff_eq_lem_6 J (d f) C n) (fun j => coeff_eq_lem_6 J (d f) C j) fun φ => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact .inl (map_zero _)
    · exact .inr ((MatrixLinearNs562.tensor_liouville_iff_of_prime_lem h hW ν ht i matrix_eq_zero_lem_168 hd hC hk φ.2 (by simpa using h0)).imp fun _ t => t n)
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := h.val_fld_506 K L _ _ J matrix_eq_zero_lem_168 d C hd hC (n + 1) (Fin.snoc (fun j => -a j) 1) fun φ hφ => by
    have := LinearMap.congr_fun a2 ⟨φ, hφ⟩
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, submodule_prime_coeff_iff_lem, smul_eq_mul] at this
    rw [map_sub, d.map_algebraMap, sub_zero, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, one_mul, this, neg_mul,
      Finset.sum_neg_distrib, neg_add_cancel]
  have matrix_linear_mem_lem_616 : ∀ j : Fin (n + 1), (J z).coeff (-j - 1) ∈ W := fun j => by
    rw [matrix_linear_ne_zero_lem_38]
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact W.one_mem
    | cast j => rw [Fin.snoc_castSucc]; exact neg_mem (a1 j)
  refine ⟨z - algebraMap K L ((J z).coeff 0), sub_mem matrix_linear_mem_lem_1776 (artin_galois_iff_lem_392.2 fun P => (abs_le_lem_1042 P _).trans ?_), ?_,
    fun l hl => ?_⟩
  · rw [← exp_zero, exp_le_exp]
    exact (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) (n + 1) : (0 : CoreArithmeticNs1746 K L) ≤ _) P
  · have := matrix_linear_ne_zero_lem_38 (Fin.last n)
    rw [Fin.snoc_last, Fin.val_last] at this
    rw [map_sub, coeff_eq_zero_lem_184, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, ← this]
    congr 1
    omega
  · rw [map_sub, coeff_eq_zero_lem_184, HahnSeries.coeff_sub]
    rcases hl.eq_or_lt with rfl | hl
    · simp
    rw [HahnSeries.coeff_single_of_ne hl.ne, sub_zero]
    rcases lt_or_ge l (-(n + 1 : ℕ)) with t | t
    · rw [(((h.val_fld_4066 K L _ _).2 J matrix_eq_zero_lem_168 z).1 _).1 (by simpa using artin_galois_iff_lem_392.1 matrix_linear_mem_lem_1776 (Q i)) l t]
      exact W.zero_mem
    · have := matrix_linear_mem_lem_616 ⟨(-l - 1).toNat, by omega⟩
      rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin (n + 1)) : ℕ) : ℤ) - 1 = l by simp only; omega] at this

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
