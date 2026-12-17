module

public import Proofs.Polynomial.PolyMatrixDetIff2
public import Proofs.Polynomial.PolyMatrixFinset5

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_10033
namespace AuxNs777
open AuxStruct26.Sub aux_sym_3844
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M) (Λ : AuxNs1460 K)

theorem sum_eq_lem_200 (e : ℕ) : aux_sym_6360 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, aux_sym_6360 (𝔟.b (aux_sym_272 Λ.q r e)) := sum_eq_lem_807 Λ.q_pos 𝔟.b e

theorem aux_eq_lem_14117 (e : ℕ) :
    aux_sym_6360 ((𝔟.pull Λ).b (e + 1)) - aux_sym_6360 ((𝔟.pull Λ).b e) = aux_sym_6360 (𝔟.b (e / Λ.q + 1)) - aux_sym_6360 (𝔟.b (e / Λ.q)) := by
  rw [sum_eq_lem_200, sum_eq_lem_200, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (aux_ne_lem_223 Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(aux_ne_lem_223 Λ.q_pos r e).2 hr, sub_self]

theorem aux_eq_lem_5849 : (𝔟.pull Λ).aux_sym_332 = 𝔟.aux_sym_332 := by
  simp only [AuxNs4727.aux_sym_332, aux_eq_lem_14117]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => aux_sym_6360 (𝔟.b (m + 1)) - aux_sym_6360 (𝔟.b m)

theorem aux_lem_25378 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).aux_sym_332 - aux_sym_6360 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.aux_sym_332 - aux_sym_6360 (𝔟.b m)) := by
  rw [aux_eq_lem_5849, sum_eq_lem_200, Finset.sum_congr rfl fun r _ => by rw [aux_lem_20336 r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem aux_iff_lem_494 : (𝔟.pull Λ).AuxNs586 ↔ 𝔟.AuxNs586 := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← aux_lem_25378]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).aux_mono_lem_150 (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (aux_lem_25378 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem aux_lem_3952 : (𝔟.pull Λ).aux_sym_92 = Λ.q * 𝔟.aux_sym_92 := by
  by_cases h : 𝔟.AuxNs586
  · have h' := ((aux_iff_lem_494 𝔟 Λ).2 h).tendsto_nhds_lem_8.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (aux_lem_25378 𝔟 Λ)) (h.tendsto_nhds_lem_8.const_mul _)
  · rw [AuxNs4727.aux_sym_92, AuxNs4727.aux_sym_92, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (aux_iff_lem_494 𝔟 Λ).1 h), mul_zero]

theorem aux_lem_27306 (p : K × K) (e : ℕ) (r : Fin Λ.q) : (aux_sym_8762 p e).submatrix id (aux_sym_204 e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (aux_sym_272 Λ.q r e - 1))) • aux_sym_8762 (Λ.φ p.1, Λ.φ p.2) (aux_sym_272 Λ.q r e) := by
  ext _ j
  have h := (aux_iff_lem_1999 r.2).1 (show aux_sym_272 Λ.q r e - 1 < aux_sym_272 Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, aux_sym_272 Λ.q r e - 1 = j + d := ⟨aux_sym_272 Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, aux_sym_8762, aux_sym_204, Matrix.smul_apply, Λ.aux_sym_5963, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem aux_eq_lem_13029 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).aux_sym_347 p = 𝔟.aux_sym_347 (Λ.φ p.1, Λ.φ p.2) := by
  refine aux_eq_lem_4652 (iSup_le fun e => ?_) ?_
  · refine (congrArg (AuxStruct26.Sub.map _) (aux_eq_lem_641 𝔟.b e)).trans_le
      (le_of_matrix_lem_168 (aux_bijective_lem_26 Λ.q_pos e) fun r => ?_)
    rw [aux_lem_27306]
    exact (aux_le_lem_6595 _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (aux_sym_8762 (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [AuxNs4727.aux_sym_5305 _ hp, AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_1080 Λ hp), aux_eq_lem_5849]

theorem eq_of_matrix_lem_748 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : polyMatrixDef_9 g i ^ Λ.q = expand K Λ.q (polyMatrixDef_9 (g.map Λ.φ) i) :=
  aux_eq_lem_12900 Λ (g i 0) (g i 1)

theorem matrix_coeff_lem (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * matrixDef_277 g (Λ.q * m)).submatrix (aux_sym_204 n r') (aux_sym_204 _ r) =
      (polyMatrixDef_9 g 0 ^ (r : ℕ) * polyMatrixDef_9 g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (aux_sym_272 Λ.q r' n) (aux_sym_272 Λ.q r (Λ.q * m)) * matrixDef_277 (g.map Λ.φ) (aux_sym_272 Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [aux_lem_10940, aux_lem_10940]
  refine coeff_eq_of_poly_lem_41 (f := fun j => polyMatrixDef_9 g 0 ^ (aux_sym_204 _ r j : ℕ) * polyMatrixDef_9 g 1 ^ (Λ.q * m - 1 - aux_sym_204 _ r j))
    (poly_lt_of_matrix_lem g r) (fun j => ?_) n r'
  have hm := aux_lem_20336 r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : aux_sym_272 Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [aux_sym_204, h₁, h₂, map_mul, _root_.map_pow, ← eq_of_matrix_lem_748, ← pow_mul, pow_add]
  ring

theorem aux_eq_lem_2784 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).aux_sym_3864 g n = AuxStruct302.pull Λ.q (𝔟.aux_sym_3864 (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine aux_eq_lem_4652 (iSup_le fun e => ?_) ?_
  · refine (aux_mono_lem_33 (aux_sym_7565 _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (AuxStruct26.Sub.map _) (aux_eq_lem_1918 hg _)).trans (AuxStruct26.Sub.aux_eq_lem_195 _ _ _)).trans_le ?_
    refine aux_le_lem_3067 Λ.q_pos fun r' r => ?_
    rw [matrix_coeff_lem, ← Matrix.inv_eq_left_inv hinv]
    refine (aux_le_lem_6595 _ _ _).trans ?_
    rw [← AuxStruct26.Sub.aux_eq_lem_195, ← aux_eq_lem_1918 hg']
    exact le_iSup (fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [sum_eq_lem_807 Λ.q_pos, aux_eq_lem_8157 _ hg, aux_eq_lem_8157 _ hg', aux_eq_lem_5849, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_lem_53 Λ.q_pos, le_refl]

theorem aux_eq_lem_7872 (s : OnePoint K) : aux_sym_439 (Λ.up 1 s) = (aux_sym_439 s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [aux_sym_439, AuxNs1460.up]

end AuxNs777
end aux_sym_10033
end aux_sym_4249
