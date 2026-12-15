import Proofs.MatrixLinear.TArtinGaloisNs2926
import Proofs.WittSubspace.ProjectiveVarietiesArtinGaloisNs40
import Proofs.MatrixLinear.MatrixLinearNs1854FinrankExists56

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854.T
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem artin_galois_exists_lem_390 (h3 : ArtinGaloisNs1838) (coreArithmeticDef_2204 : IsArtinGaloisExistsPred34) (linear_recurrence_eq_lem_476 : MatrixLinearNs790.CoreArithmeticNs98) {σ} {τ₁ τ₁' : ArtinGaloisNs1088 g} {v} (m₁ : SchemesCurvesNs244 σ τ₁ τ₁' v) {t : AbelianHeightsNs14 g ℤ}
    (p : MatrixLinearNs946 ⊤ t τ₁) (hs : PolynomialRingsNs660 t) : ∃ t', PolynomialRingsNs660 t' ∧ MatrixLinearNs946 ⊤ t' τ₁' ∧ (t' * t').trace = (t * t).trace := by
  obtain ⟨v', -, core_arithmetic_eq_lem_15176⟩ := (coreArithmeticDef_2204 g σ τ₁ τ₁' v m₁).1
  obtain ⟨t', -, polynomial_rings_prop_lem_1164⟩ := core_arithmetic_eq_of_matrix_zmod_lem coreArithmeticDef_2204 m₁ (p.2 _ p.1 rfl)
  have core_arithmetic_le_lem_4728 : ∀ N, 0 < N → zmodZmodDef N (v' N) * zmodZmodDef N (v N) = 1 := fun N hN => by
    rw [← map_mul, matrix_eq_lem_1104.1 (core_arithmetic_eq_lem_15176 N hN), map_one]
  have core_arithmetic_le_lem_2850 := fun N hN => mul_eq_one_comm.1 (core_arithmetic_le_lem_4728 N hN)
  have matrix_linear_prop_lem_1382 := fun N hN => matrix_eq_lem_1104.1 (polynomial_rings_prop_lem_1164 N hN)
  simp only [map_mul] at matrix_linear_prop_lem_1382
  have combinatoricsGraphDef_634 : CombinatoricsGraphNs26 v' (matrix_linear_le_lem_32 ⊤) (matrix_linear_le_lem_32 ⊤) := fun N hN A _ => ⟨v' N * A * v N, trivial, matrix_eq_lem_1104.2 (by
    simp only [map_mul, mul_assoc, core_arithmetic_le_lem_2850 N hN, mul_one])⟩
  refine ⟨t', Matrix.ext fun i j => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (?_ : ((Int.natAbs _).succ : ℤ) ∣ _)
    (Nat.lt_succ_self _), ⟨trivial,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (matrix_linear_dvd_lem_14 (core_arithmetic_eq_lem_15176 _ (Nat.succ_pos _))
      (polynomial_rings_prop_lem_1164 _ (Nat.succ_pos _)) (matrix_eq_lem_1104.2 ?_)) (Nat.lt_succ_self _))⟩
  · generalize Int.natAbs _ = n
    obtain ⟨k, -, hk⟩ := m₁.mul _ n.succ_pos
    have tr : ∀ A : AbelianHeightsNs14 g ℤ, zmodZmodDef n.succ Aᵀ = (zmodZmodDef n.succ A)ᵀ := fun _ => rfl
    have ideal_zmod_eventually_lem := congrArg (zmodZmodDef n.succ) hs
    have core_arithmetic_eq_lem_9840 := core_arithmetic_le_lem_2850 _ n.succ_pos
    have prop_fld_68 := matrix_linear_prop_lem_1382 _ n.succ_pos
    have prop_fld_1064 := congrArg transpose core_arithmetic_eq_lem_9840
    have h_eq_hyp_8928 := congrArg transpose prop_fld_68
    rw [← sub_zero (_ + _)]
    refine matrix_eq_lem_1104.2 ?_ i j
    simp only [matrix_eq_lem_1104, map_mul, map_add, map_zsmul, map_zero, tr, transpose_mul, transpose_one] at hk ideal_zmod_eventually_lem prop_fld_1064 h_eq_hyp_8928 ⊢
    generalize zmodZmodDef _ (v _) = a, zmodZmodDef _ (v' _) = a', zmodZmodDef _ t = s, zmodZmodDef _ t' = s', zmodZmodDef _ (J _ ℤ) = w at *
    have : aᵀ * (s'ᵀ * w + w * s') * a = 0 := by
      rw [mul_add, add_mul, ← mul_assoc, ← h_eq_hyp_8928, ← mul_assoc, mul_assoc _ s', ← prop_fld_68, ← mul_assoc, hk, mul_assoc sᵀ,
        mul_assoc sᵀ, hk, mul_smul_comm, smul_mul_assoc, ← smul_add, ideal_zmod_eventually_lem, smul_zero]
    rw [← mul_one (_ + _), ← one_mul (_ + _), ← core_arithmetic_eq_lem_9840]
    nth_rw 1 [core_arithmetic_eq_lem_9840, ← prop_fld_1064]
    rw [← mul_assoc, mul_assoc a'ᵀ, mul_assoc a'ᵀ, this, mul_zero, zero_mul]
  · obtain ⟨c, A', hc, e1⟩ := tensorLiouvilleDef_6 A
    refine ((matrixDef_710 τ₁').smul_mem_iff hc).1 (e1 ▸ (linear_recurrence_eq_lem_476 (artinGaloisDef_1040 g)).2 (matrixDef_710 τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := sum_ne_zero_of_abs_lem h3 linear_recurrence_eq_lem_476 ⊤ t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := combinatoricsGraphDef_634 _ hp A' trivial
    obtain ⟨A₀, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := H N B hB (by
      have matrix_linear_eq_lem_9940 := congrArg (zmodZmodDef (e * N)) (core_arithmetic_exists_lem_626 (A := A' * t') (B := t' * A') (by
        rw [matrix_eq_lem_772, matrix_eq_lem_772, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have mvpolyPolyDef_950 := core_arithmetic_le_lem_4728 _ hp
      have core_arithmetic_eq_lem_9840 := core_arithmetic_le_lem_2850 _ hp
      have prop_fld_68 := matrix_linear_prop_lem_1382 _ hp
      simp only [matrix_eq_lem_1104, map_mul] at e2 matrix_linear_eq_lem_9940 ⊢
      generalize zmodZmodDef (e * N) (v _) = a, zmodZmodDef (e * N) (v' _) = a', zmodZmodDef (e * N) t = s, zmodZmodDef (e * N) t' = s',
        zmodZmodDef (e * N) B = b, zmodZmodDef (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, mvpolyPolyDef_950, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← prop_fld_68, ← mul_assoc, mvpolyPolyDef_950, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * core_arithmetic_eq_lem_9840 * b' - b' * core_arithmetic_eq_lem_9840 * s' - matrix_linear_eq_lem_9940) * a)
    obtain ⟨ψ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := core_arithmetic_eq_of_matrix_zmod_lem coreArithmeticDef_2204 m₁ (p.2 _ n1 (by rw [← matrix_eq_lem_772, polynomial_rings_not_lem_24, matrix_eq_lem_772]))
    refine ⟨ψ, witt_subspace_eq_lem_336, matrix_eq_lem_1104.2 ?_⟩
    have f1 := matrix_linear_exists_lem_720 e2
    have f2 := matrix_linear_exists_lem_720 (core_arithmetic_exists_lem_182 _ hp)
    have linear_recurrence_eq_lem_228 := matrix_linear_exists_lem_720 (core_arithmetic_eq_lem_15176 _ hp)
    simp only [matrix_eq_lem_1104, map_mul, map_one] at f1 f2 linear_recurrence_eq_lem_228 convexMeasureDef_106
    rw [← one_mul (zmodZmodDef N A'), ← mul_eq_one_comm.1 linear_recurrence_eq_lem_228, mul_assoc, f1, convexMeasureDef_106, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 linear_recurrence_eq_lem_228, mul_one]
  · rw [map_mul, map_mul, ← mul_one (zmodZmodDef _ t'), ← core_arithmetic_le_lem_2850 _ (Nat.succ_pos _), ← mul_assoc (zmodZmodDef _ t'),
      ← matrix_linear_prop_lem_1382 _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, core_arithmetic_le_lem_4728 _ (Nat.succ_pos _), one_mul]

theorem matrix_iff_lem_6 {t : AbelianHeightsNs14 g ℤ} : PolynomialRingsNs660 (matrixMatrixDef_80 t) ↔ PolynomialRingsNs660 t := by
  rw [PolynomialRingsNs660, PolynomialRingsNs660, ← matrix_abs_lt_lem_42, ← abs_lt_lem_476, core_arithmetic_eq_lem_9436, show (matrixMatrixDef_80 t)ᵀ = matrixMatrixDef_80 tᵀ from rfl, ← matrix_eq_lem_2440, ← matrix_eq_lem_2440, ← Matrix.ext_iff,
    ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [matrixMatrixDef_80, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]; norm_cast

theorem artin_galois_eq_lem_3380 (A : AbelianHeightsNs14 g ℤ) : (matrixMatrixDef_80 A * matrixMatrixDef_80 A).trace = (A * A).trace := by
  rw [← matrix_eq_lem_2440, ← core_arithmetic_eq_lem_9436, matrix_linear_mem_lem_1104, matrix_linear_eq_lem_4956, Rat.cast_intCast]

def poly_eq_lem_2 (t : AbelianHeightsNs14 g ℚ) : Lie g := { Submodule.span ℚ {t} with
  lie_mem' := fun hx hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp }

theorem submodule_card_abs_eq_zero_lem {t : AbelianHeightsNs14 g ℤ} {X : ℝ} (h : ∀ i j, |(t i j : ℝ)| ≤ X) : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 (poly_eq_lem_2 (combinatoricsGraphDef_32 t))) X :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, t, rfl, h⟩)

theorem card_abs_le_lem_102 (h1 : coefficientNorm) {W : AbelianHeightsNs14 g ℝ} {τ : ArtinGaloisNs1088 g} (s : PolynomialRingsNs660 W) (f : IsMatrixLinearEqZeroPred28 W τ) {D b : ℝ} (hD : 1 ≤ D) {i j : artinGaloisDef_1040 g}
    (linear_recurrence_eq_lem_486 : ((D • single j i 1 - W) * artinGaloisDef_132 τ).trace = 0) (linear_recurrence_eq_lem_320 : ∀ a c, |W a c| ≤ b) :
    |artinGaloisDef_132 τ i j| ≤ Fintype.card (artinGaloisDef_1040 g) + Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (b * b)) := by
  have linear_recurrence_eq_lem_500 := artin_galois_le_lem_1308 h1 s f
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, trace_single_mul, one_smul, smul_eq_mul, trace_mul_comm,
    sub_eq_zero] at linear_recurrence_eq_lem_486
  rw [← linear_recurrence_eq_lem_486, abs_mul, abs_of_pos (one_pos.trans_le hD)] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_844 : |(W * W).trace| ≤ Fintype.card (artinGaloisDef_1040 g) * (Fintype.card (artinGaloisDef_1040 g) * (b * b)) :=
    (Finset.abs_sum_le_sum_abs (fun a => (W * W) a a) Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      ArtinGaloisNs298.ProjectiveVarieties.abs_le_of_matrix_lem_44 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_320 a a).trans_eq (nsmul_eq_mul _ _))
  linarith [le_mul_of_one_le_left (abs_nonneg (artinGaloisDef_132 τ i j)) hD, neg_abs_le (W * W).trace, abs_nonneg (artinGaloisDef_132 τ i j)]

theorem log_le_lem_380 {R d N : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (h : d ≤ CoreArithmeticNs1418.E 9 R) (h' : (N : ℝ) ≤ CoreArithmeticNs1418.E 16 R) :
    (d * Real.log (3 * N) + 2 : ℝ) ^ R ≤ CoreArithmeticNs1418.E 17 R := by
  refine le_trans (b := (d * (3 * N) + 2 : ℝ) ^ R) ?_
    (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 16) hR (by have := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 16 R; have := CoreArithmeticNs1418.up (k := 16) h; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  clear h h'
  have := Real.log_natCast_nonneg (3 * N)
  push_cast at this
  gcongr
  exact Real.log_le_self (by positivity)

variable (f : Frame)
include f

theorem abs_exists_lem_268 {M R : ℕ} (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R) : ∀ t : AbelianHeightsNs14 g ℤ, ∀ τ ∈ absDef_314 g, PolynomialRingsNs660 t → MatrixLinearNs946 ⊤ t τ → |(t * t).trace| ≤ R → ∃ (γ : IsMultiplicativeSpectrumPoint g) (t' : AbelianHeightsNs14 g ℤ),
      CombinatoricsGraphNs10 (1 / N.zmodZmodDef g) (arithmeticAction γ.1 τ) ∧ PolynomialRingsNs660 t' ∧ MatrixLinearNs946 ⊤ t' (arithmeticAction γ.1 τ) ∧ ∀ i j, |(t' i j : ℝ)| ≤ CoreArithmeticNs1418.E 8 R := by
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, -, -, mvpoly_poly_eq_lem_1066, c0, hcR, B, red, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  obtain ⟨c', h_le_hyp_11092, c1, witt_subspace_eq_lem_3180⟩ := combinatorics_graph_eq_lem_3918 g c c0 R hR hκ hcR
  obtain ⟨C, h_le_hyp_1686, witt_subspace_le_lem_560⟩ := matrix_abs_le_of_card_lem (κ := artinGaloisDef_1040 g) c1 (hR.E 2) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)) h_le_hyp_11092
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_1686
  rw [← mvpoly_poly_eq_lem_1066]
  · skip
    intro t τ h hs p hY
    obtain ⟨γ, r⟩ := red τ h
    have p' := matrix_linear_prop_lem_784 f.hL2 (γ := γ) (h_step_hyp_27536 := ⊤) (fun _ => Iff.rfl) h p
    have s' : PolynomialRingsNs660 (matrixMatrixDef_80 (γ.1 * t * γ⁻¹.1)) := by rw [matrix_eq_lem_2440, matrix_eq_lem_2440]; exact matrix_linear_eq_lem_10682 γ (matrix_iff_lem_6.2 hs)
    refine ⟨γ, _, r, matrix_iff_lem_6.1 s', p', fun i j => (witt_subspace_le_lem_560 _ _ _ (-1) (R + 1) (witt_subspace_eq_lem_3180 _ r).1 (by positivity) ?_ ?_ i j).trans
      (CoreArithmeticNs1418.core_arithmetic_le_lem_5758 (k := 7) hR (CoreArithmeticNs1418.core_arithmetic_le_lem_6560 h_le_hyp_1686) (by positivity) (by have := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 7 R; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))⟩
    · have := p'.2 _ trivial rfl
      rw [core_arithmetic_eq_lem_9436] at this
      rw [PolynomialRingsNs660] at s'
      rw [matrixMatrixDef_250, neg_one_smul]
      linear_combination (norm := noncomm_ring) -s' * artinGaloisDef_132 (arithmeticAction γ.1 τ) - J (Fin g) ℝ * this
    · rw [artin_galois_eq_lem_3380, mul_assoc, ← mul_assoc γ⁻¹.1, ← mul_assoc γ⁻¹.1, core_arithmetic_eq_lem_44, one_mul, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, core_arithmetic_eq_lem_44, one_mul]
      exact_mod_cast (by have := abs_le.1 hY; omega)

theorem finrank_exists_of_abs_lem {M R : ℕ} (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R) {t : AbelianHeightsNs14 g ℤ} {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g)
    (hs : PolynomialRingsNs660 t) (p : MatrixLinearNs946 ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, ArtinGaloisNs846 M k τ ∧ Module.finrank ℚ k ≤ CoreArithmeticNs1418.E 9 R := by
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, -, -, -, c0, hcR, B, red, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  have hM := G.polynomial_rings_prop_lem_952.1
  have d1 := core_arithmetic_prop_lem_3652.val_fld_3866 f.val_fld_5668 f.val_fld_4032 (core_arithmetic_prop_lem_3652.hD1 f.val_fld_5668)
  have artin_galois_eq_lem_4184 := matrix_linear_exists_lem_66 f.val_fld_2330 (matrix_linear_eq_lem_13904 f.val_fld_5668 f.val_fld_2330)
  have mv := abs_exists_lem_268 f G
  obtain ⟨S, S1, CoreArithmeticNs2740⟩ := count_2 (CoreArithmeticNs1418.E 8 R) (fun (d : artinGaloisDef_1040 g × artinGaloisDef_1040 g → ℤ) (q : ArtinGaloisNs1088 g) =>
    q ∈ absDef_314 g ∧ MatrixLinearNs946 ⊤ (of fun i j => d (i, j)) q) fun d p q a b => by
      obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (f.val_fld_1586 g).2.2.2.1 {combinatoricsGraphDef_32 (of fun i j => d (i, j))}
      exact matrix_linear_eq_lem_4754 f.val_fld_5668 b.1 a.1 (matrix_linear_eq_lem_8956 (fun A hA => b.2.2 A trivial ((matrix_linear_mem_lem_1776 A).1 hA _ rfl))
        ((matrix_linear_ne_zero_lem_38 _).2 fun B hB => hB ▸ a.2.2 _ trivial rfl))
  obtain ⟨C₄, h_card_le_hyp_254, matrix_linear_lt_lem_352⟩ := combinatorics_graph_lt_lem_716 f.hL2 d1 (core_arithmetic_prop_lem_3652.val_fld_1424 core_arithmetic_prop_lem_3652.val_fld_5610) g M c _ B hM R hR G.le.1 G.le.2
  have z := artin_galois_eq_lem_1596 hM
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
  obtain ⟨k, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_linear_lt_lem_352 τ _ S (IntermediateField.adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184)
    (IntermediateField.mem_adjoin_simple_self _ _) fun σ _ => by
      obtain ⟨τ', u, m, -⟩ := G.galois_mem_lem_4 σ τ h
      obtain ⟨t', a1, a2, a3⟩ := artin_galois_exists_lem_390 f.val_fld_4420 f.val_fld_5600 (core_arithmetic_prop_lem_3652.hK0 core_arithmetic_prop_lem_3652.hR1) m p hs
      obtain ⟨γ, t'', r, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := mv t' τ' m.tgt a1 a2 (a3 ▸ hY)
      exact ⟨τ', u, γ, m, CoreArithmeticNs2740 (fun q => t'' q.1 q.2) _ (fun q => polynomial_rings_eq_lem_4406 _ _) ⟨r.1, mvpoly_poly_eq_lem_1986⟩⟩
  rw [IntermediateField.adjoin.finrank core_arithmetic_eq_of_matrix_lem_184, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity),
    Polynomial.natDegree_cyclotomic] at core_arithmetic_le_lem_2850
  replace core_arithmetic_le_lem_2850 := (core_arithmetic_le_lem_2850.trans (Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_left _ S1))).trans (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 8) hR (by
    have := le_refl (CoreArithmeticNs1418.E 8 R); have := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 8 G.le.1; have := CoreArithmeticNs1418.up (k := 8) h_card_le_hyp_254; have := CoreArithmeticNs1418.up (k := 8) (CoreArithmeticNs1418.card_abs_le_lem_42 hR hκ); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  exact ⟨k, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩

theorem finrank_exists_of_abs_lem_2 {M R : ℕ} (G : CoreArithmeticNs1418.CoreArithmeticNs3170 g M R) (H : CoreArithmeticNs1418.PolynomialRingsNs1464 g M R) {t : AbelianHeightsNs14 g ℤ} {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g)
    (hs : PolynomialRingsNs660 t) (p : MatrixLinearNs946 ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, ArtinGaloisNs846 M k τ ∧ Module.finrank ℚ k ≤ CoreArithmeticNs1418.E 9 R ∧ PolynomialRingsNs56 M k τ (CoreArithmeticNs1418.E 17 R) := by
  obtain ⟨hR, hκ⟩ := CoreArithmeticNs1418.core_arithmetic_le_lem_2772 G
  obtain ⟨c, -, -, mvpoly_poly_eq_lem_1066, c0, hcR, B, red, -⟩ := CoreArithmeticNs1418.exp_norm_sum_exists_lem G
  have hM := G.polynomial_rings_prop_lem_952.1
  have d1 := core_arithmetic_prop_lem_3652.val_fld_3866 f.val_fld_5668 f.val_fld_4032 (core_arithmetic_prop_lem_3652.hD1 f.val_fld_5668)
  have artin_galois_eq_lem_4184 := matrix_linear_exists_lem_66 f.val_fld_2330 (matrix_linear_eq_lem_13904 f.val_fld_5668 f.val_fld_2330)
  have mv := abs_exists_lem_268 f G
  rw [← mvpoly_poly_eq_lem_1066] at mv
  obtain ⟨k, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := finrank_exists_of_abs_lem f G h hs p hY
  refine ⟨k, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, ?_⟩
  obtain ⟨γ, t', r, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := mv t τ h hs p hY
  obtain ⟨κ, h_finrank_hyp_72, h_step_hyp_35490⟩ := artin_galois_eq_lem_4184 g c c0 R hR hκ hcR
  obtain ⟨a, h_le_hyp_7128, cn⟩ := combinatorics_graph_exists_lem_88 f.val_fld_5668 f.val_fld_4420 f.val_fld_1586 d1 matrix_linear_eq_lem_6040 artin_galois_eq_lem_4184 c0 hR hκ hcR
  have m0 : combinatoricsGraphDef_32 t' ∈ poly_eq_lem_2 (combinatoricsGraphDef_32 t') := Submodule.mem_span_singleton_self _
  have sq : PolynomialRingsNs660 (combinatoricsGraphDef_32 t') := by
    have := congrArg combinatoricsGraphDef_32 matrix_linear_eq_lem_4104
    rwa [matrix_linear_eq_lem_6060, matrix_eq_lem_772, matrix_eq_lem_772, abs_lt_lem_476, show combinatoricsGraphDef_32 0 = 0 from Matrix.map_zero _ Int.cast_zero] at this
  have n0 : ArtinGaloisNs1668 (poly_eq_lem_2 (combinatoricsGraphDef_32 t')) (arithmeticAction γ.1 τ) := ⟨r.1, fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [PolynomialRingsNs660, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ = _ from sq, smul_zero],
    fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [mvpoly_poly_eq_lem_1986.2 _ trivial (by simp), sub_self]; exact zero_mem _⟩
  obtain ⟨X, x1, core_arithmetic_le_lem_5742⟩ := (h_step_hyp_35490 _ _ n0).2 _ (Nat.cast_nonneg _) (submodule_card_abs_eq_zero_lem polynomial_rings_eq_lem_4406)
  obtain ⟨𝔶, D, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := cn _ _ X _ le_rfl r n0 x1
  obtain ⟨𝔷, N, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ := cn _ _ D _ le_rfl r core_arithmetic_le_lem_1694 IsWittSubspaceLtPred50
  have q := ((f.val_fld_4420 g).2.2 𝔶).2.1
  have matrixLinearDef_184 : ∀ A ∈ 𝔷, ∀ B ∈ 𝔷, A * B = B * A := fun A hA => matrix_linear_ne_zero_lem_38 A ((q A).1 (h_val_hyp_172 _ (matrix_linear_eq_lem_11096 matrix_linear_mem_lem_1776.2.1 (matrix_linear_iff_lem_1258 hA)) fun B hB => by
    rw [← matrix_eq_lem_766, ← matrix_eq_lem_766, matrix_linear_ne_zero_lem_38 B ((q B).1 (h_val_hyp_172 _ (matrix_linear_eq_lem_11096 n0.2.1 (matrix_linear_iff_lem_1258 hB)) fun B' hB' => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hB'
      rw [← matrix_eq_lem_766, ← matrix_eq_lem_766, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a])) A hA]))
  have ad := matrix_linear_mem_lem_616 _ ((f.val_fld_5668 g).1 _ r.1).2.1 fun A hA => mvpoly_poly_eq_lem_1986.2 A trivial (y2 _ m0 A hA).symm
  have artin_galois_eq_lem_10278 := core_arithmetic_prop_lem_3652.val_fld_2790 f.hL2 f.val_fld_5648 g
  have core_arithmetic_le_lem_3670 := ((artin_galois_eq_lem_10278 γ τ).2 M c _ k B hM core_arithmetic_le_lem_4728).1
  replace core_arithmetic_le_lem_5742 := core_arithmetic_le_lem_5742.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 13) hR (by have := CoreArithmeticNs1418.up (k := 13) (le_refl (CoreArithmeticNs1418.E 8 R)); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  replace h_eventually_hyp_96 := h_eventually_hyp_96.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 14) hR (by repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  replace h_step_hyp_15942 := h_step_hyp_15942.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 15) hR (by have := CoreArithmeticNs1418.up (k := 15) h_le_hyp_7128; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  obtain ⟨val_fld_3528, s, s0, hs⟩ | ⟨𝔫, -, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, -⟩ := H _ k N core_arithmetic_le_lem_3670 ⟨𝔷, ⟨⟨r.1, matrix_linear_mem_lem_1776.2.1, ad⟩, fun A hA B hB => by
    rw [matrixLinearDef_184 A hA B hB, sub_self]; exact zero_mem _⟩, polynomialRingsDef_754⟩
  · refine matrix_linear_eq_lem_4446 f.hL2 γ h ▸ ((artin_galois_eq_lem_10278 γ⁻¹ _).2 M c _ k B hM core_arithmetic_le_lem_3670).2 _ ⟨Nat.cast_nonneg _, s, s0, fun i =>
      ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 (log_le_lem_380 hR core_arithmetic_le_lem_2850 h_step_hyp_15942))⟩⟩
  · have := convexMeasureDef_106.trans (((f.val_fld_1586 g).2.2.2.2 _ r.1).2 𝔷 ad)
    refine absurd (le_bot_iff.1 fun A hA => (Submodule.span_le (p := ⊥)).2 ?_ (polynomial_rings_not_lem_24 hA)) n1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_eq_zero.2 (matrixLinearDef_184 x (this hx) y (this hy))

theorem abs_le_lem_908 {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g}
    (a3 : ConvexMeasureNs1540 𝔩 τ) (r' : CombinatoricsGraphNs10 c τ) {D : ℕ} (e : SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) D) (e' : (D : ℝ) ≤ CoreArithmeticNs1418.E 17 R)
    (p' : ∀ A ∈ 𝔩, artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ) (i j) : |artinGaloisDef_132 τ i j| ≤ CoreArithmeticNs1418.E 21 R := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_eq_lem_13904 f.val_fld_5668 f.val_fld_2330 g c R hR hκ c0 hcR 𝔩 _ D r' ((f.val_fld_4274 g _).2.1 _ a3).1 e
  obtain ⟨wittMvpolyPolyDef_84, u4⟩ := core_arithmetic_eq_lem_20322 (single j i 1)
  have linear_recurrence_eq_lem_486 := matrix_linear_eq_zero_lem_1620 (Z := toR _) (fun A hA => by rw [← matrix_eq_lem_766, matrix_linear_mem_lem_1104, u4 A hA, Rat.cast_zero]) a3.2.2
  have linear_recurrence_eq_lem_320 : ∀ a b, |toR (combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 u (single j i 1))) a b| ≤ CoreArithmeticNs1418.E 12 R * D ^ 2 := fun a b => by
    rw [core_arithmetic_eq_lem_9436, matrixMatrixDef_80, Matrix.map_apply]; rw [show matrix_linear_exists_lem_20 u (single j i 1) a b = _ from matrix_linear_eq_lem_8856 u (a, b) (j, i)]; exact u1 _ _
  rw [matrix_eq_lem_1460, matrix_linear_eq_zero_lem_526, Rat.cast_natCast, show toR (combinatoricsGraphDef_32 (single j i 1)) = single j i 1 by
    ext; simp only [toR, combinatoricsGraphDef_32, Matrix.map_apply, single, of_apply]; split_ifs <;> simp] at linear_recurrence_eq_lem_486
  refine (card_abs_le_lem_102 f.val_fld_5668 (matrix_linear_eq_lem_11096 a3.2.1 (matrix_linear_iff_lem_1258 wittMvpolyPolyDef_84)) ⟨r'.1, p' _ wittMvpolyPolyDef_84⟩
    (Nat.one_le_cast.2 e.1) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 20) hR ?_)
  replace e' := CoreArithmeticNs1418.core_arithmetic_le_lem_6560 (k := 20) e'
  have h_card_le_hyp_254 := CoreArithmeticNs1418.up (k := 20) (le_refl (CoreArithmeticNs1418.E 12 R))
  have io := CoreArithmeticNs1418.up (k := 20) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)
  clear * - e' h_card_le_hyp_254 io
  generalize CoreArithmeticNs1418.E 12 R = x, CoreArithmeticNs1418.E 20 R = y, Fintype.card (artinGaloisDef_1040 g) = z at *
  repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14

theorem ArtinGaloisStruct12 {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g}
    (h : ConvexMeasureNs1540 𝔥 τ) (r : CombinatoricsGraphNs10 c τ) (matrix_linear_le_lem_2338 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔥) R) : ∃ τ₁, ConvexMeasureNs1540 𝔥 τ₁ ∧ ∀ γ : IsMultiplicativeSpectrumPoint g,
      CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ₁) → ∀ i j, |artinGaloisDef_132 (arithmeticAction γ.1 τ₁) i j| ≤ CoreArithmeticNs1418.E 21 R := by
  have inj_eq_lem_382 := matrix_linear_eq_lem_13904 f.val_fld_5668 f.val_fld_2330 g c R hR hκ c0 hcR
  obtain ⟨κ, h_le_hyp_11092, artin_galois_eq_lem_4184⟩ := matrix_linear_exists_lem_66 f.val_fld_2330 (matrix_linear_eq_lem_13904 f.val_fld_5668 f.val_fld_2330) g c c0 R hR hκ hcR
  obtain ⟨b, h_le_hyp_1686, Z⟩ := matrix_linear_eq_lem_6040 (artinGaloisDef_1040 g) _ (hR.E 1) (CoreArithmeticNs1418.card_abs_le_lem_14 hR hκ)
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at h_le_hyp_1686
  have h_card_le_hyp_254 := le_refl (CoreArithmeticNs1418.E 12 R)
  have n := ((f.val_fld_4274 g τ).2.1 𝔥 h).1
  obtain ⟨N, d, d'⟩ := (artin_galois_eq_lem_4184 𝔥 τ n).2 _ (Nat.cast_nonneg _) matrix_linear_le_lem_2338
  replace d' := d'.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 13) hR (by have := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 13 R; clear * - this h_le_hyp_11092; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  obtain ⟨v, v1, v2⟩ := inj_eq_lem_382 𝔥 τ N r n d
  obtain ⟨τ₁, w, p⟩ := lin_indep_iff_of_mvpoly_poly_lem f.val_fld_5668 f.val_fld_4420 f.val_fld_2330 f.val_fld_2546 f.val_fld_3896 f.val_fld_4714 f.val_fld_5750 g 𝔥 τ N _ n d.1 (v2 _).1 (v2 _).2
  have ht : ∀ i j, |((matrix_linear_exists_lem_20 v (J (Fin g) ℤ) i j : ℤ) : ℝ)| ≤ CoreArithmeticNs1418.E 15 R := fun i j => by
    rw [matrix_linear_exists_lem_20, of_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (CoreArithmeticNs1418.E 12 R * N ^ 2 : ℝ) fun q _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (v1 (i, j) q))).trans ?_)
    · obtain ⟨i | i, j | j⟩ := q <;> simp [J, one_apply] <;> split_ifs <;> simp
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 14) hR (by clear * - d' h_card_le_hyp_254 hR hκ; have := CoreArithmeticNs1418.up (k := 14) h_card_le_hyp_254; have := CoreArithmeticNs1418.up (k := 14) (CoreArithmeticNs1418.card_abs_le_lem_42 hR hκ); repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  generalize matrix_linear_exists_lem_20 v (J (Fin g) ℤ) = t at p ht
  obtain ⟨𝔷, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (f.val_fld_1586 g).2.2.2.1 (matrix_linear_le_lem_32 (poly_eq_lem_2 (combinatoricsGraphDef_32 t)))
  have m0 : combinatoricsGraphDef_32 t ∈ poly_eq_lem_2 (combinatoricsGraphDef_32 t) := Submodule.mem_span_singleton_self _
  have a1 : artinGaloisDef_132 τ₁ ∈ matrixLinearDef_666 𝔥 := sub_add_cancel (artinGaloisDef_132 τ₁) (artinGaloisDef_132 τ) ▸ add_mem w.2 h.2.2
  have a2 : ConvexMeasureNs1540 (𝔥 ⊓ 𝔷) τ₁ := ⟨w.1, fun A hA => h.2.1 A hA.1, (submodule_eq_lem_226 f.val_fld_1586 _ _).ge ⟨a1, (matrix_linear_ne_zero_lem_38 _).2 fun B hB => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact p.2 _ (𝔥.smul_mem a p.1) (by simp)⟩⟩
  have s1 : MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔷) ((CoreArithmeticNs1418.E 15 R + 2) ^ b) := by
    convert ((Z _ (Nat.cast_nonneg (CoreArithmeticNs1418.E 15 R))).2.2 (poly_eq_lem_2 (combinatoricsGraphDef_32 t)).toSubmodule ⊥ (submodule_card_abs_eq_zero_lem ht)
      fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (matrix_linear_mem_lem_1776 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have s2 : (CoreArithmeticNs1418.E 15 R + 2 : ℝ) ^ b ≤ CoreArithmeticNs1418.E 16 R :=
    CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 15) hR (by clear * - h_le_hyp_1686; have := le_refl (CoreArithmeticNs1418.E 15 R); have := CoreArithmeticNs1418.up (k := 15) h_le_hyp_1686; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)
  have witt_subspace_eq_lem_2272 := ((Z _ (Nat.cast_nonneg (CoreArithmeticNs1418.E 16 R))).2.2 𝔥.toSubmodule 𝔷.toSubmodule
    ((Z _ R.cast_nonneg).1 _ _ (Nat.cast_le.2 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 16 R)) matrix_linear_le_lem_2338)
    ((Z _ (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)).1 _ _ s2 s1)).2.1
  obtain ⟨D, e, e'⟩ := (artin_galois_eq_lem_4184 _ τ₁ ((f.val_fld_4274 g τ₁).2.1 _ a2).1).2 _
    (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _) witt_subspace_eq_lem_2272
  replace e' := e'.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_968 (k := 16) hR (by clear * - h_le_hyp_11092 h_le_hyp_1686; have := le_refl (CoreArithmeticNs1418.E 16 R); have := CoreArithmeticNs1418.up (k := 16) h_le_hyp_11092; have := CoreArithmeticNs1418.up (k := 16) h_le_hyp_1686; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14))
  refine ⟨τ₁, ⟨w.1, h.2.1, a1⟩, fun γ r' i j => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := f.val_fld_5648 g _ ((f.hL2 g).2.1 γ).1
  obtain ⟨𝔩, val_lt_lem_128⟩ := mvpoly_poly_eq_lem_1986 (𝔥 ⊓ 𝔷)
  have a3 := ((polynomial_rings_eq_lem_4406 _ _ val_lt_lem_128).2.2 τ₁ w.1).2.2.1 a2
  rw [← (f.hL2 g).1] at a3
  have z0 : combinatoricsGraphDef_32 (0 : AbelianHeightsNs14 g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have p' := (matrix_linear_prop_lem_784 f.hL2 val_lt_lem_128 (t := 0) w.1 ⟨z0 ▸ zero_mem _, fun A hA _ => p.2 A hA.1 ((matrix_linear_mem_lem_1776 A).1 hA.2 _ m0)⟩).2
  exact abs_le_lem_908 f c0 hR hκ hcR a3 r' ((polynomial_rings_eq_lem_4406 _ _ val_lt_lem_128).2.1 γ rfl D e) e' (fun A hA => p' A hA (by
    rw [mul_zero, zero_mul, z0, mul_zero, zero_mul])) i j

end MatrixLinearNs2372.MatrixLinearNs1854.T
