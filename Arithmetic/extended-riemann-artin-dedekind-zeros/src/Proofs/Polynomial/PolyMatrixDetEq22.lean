module
public import Proofs.Polynomial.PolyMatrixDetIff7
public import Proofs.Polynomial.PolyMatrixFinset14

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

theorem sum_eq_lem_200 (e : ℕ) : aux_sym_6360 ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, aux_sym_6360 (𝔟.b (aux_sym_272 Λ.q r e)) :=
  sum_eq_lem_807 Λ.q_pos 𝔟.b e

theorem aux_eq_lem_14117 (e : ℕ) :
    aux_sym_6360 ((𝔟.pull Λ).b (e + 1)) - aux_sym_6360 ((𝔟.pull Λ).b e) = aux_sym_6360 (𝔟.b (e / Λ.q + 1)) - aux_sym_6360 (𝔟.b (e / Λ.q)) := by
  rw [sum_eq_lem_200, sum_eq_lem_200, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (Finset.mem_univ _)]
  · obtain ⟨h₁, h₂⟩ := (aux_ne_lem_223 Λ.q_pos ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ e).1 rfl
    rw [h₁, h₂]
  · intro r _ hr
    rw [(aux_ne_lem_223 Λ.q_pos r e).2 hr, sub_self]

theorem aux_eq_lem_5849 : (𝔟.pull Λ).aux_sym_332 = 𝔟.aux_sym_332 := by
  have hs : Function.Surjective (· / Λ.q) := fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩
  unfold AuxNs4727.aux_sym_332
  simp only [aux_eq_lem_14117]
  exact hs.iSup_comp fun m => aux_sym_6360 (𝔟.b (m + 1)) - aux_sym_6360 (𝔟.b m)

theorem aux_lem_25378 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).aux_sym_332 - aux_sym_6360 ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.aux_sym_332 - aux_sym_6360 (𝔟.b m)) := by
  rw [aux_eq_lem_5849, sum_eq_lem_200, Finset.sum_congr rfl fun r _ => by rw [aux_lem_20336 r.2 m]]
  simp
  ring

theorem aux_iff_lem_494 : (𝔟.pull Λ).AuxNs586 ↔ 𝔟.AuxNs586 := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C / Λ.q, ?_⟩
    rintro _ ⟨m, rfl⟩
    rw [le_div_iff₀ hq, mul_comm, ← aux_lem_25378]
    exact hC ⟨_, rfl⟩
  · rintro ⟨C, hC⟩
    refine ⟨Λ.q * C, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact ((𝔟.pull Λ).aux_mono_lem_150 (Nat.le_mul_of_pos_left e Λ.q_pos)).trans <|
      (aux_lem_25378 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hC ⟨e, rfl⟩) hq.le)

theorem aux_lem_3952 : (𝔟.pull Λ).aux_sym_92 = Λ.q * 𝔟.aux_sym_92 := by
  by_cases h : 𝔟.AuxNs586
  · exact tendsto_nhds_unique ((((aux_iff_lem_494 𝔟 Λ).2 h).tendsto_nhds_lem_8.comp
      (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)).congr (aux_lem_25378 𝔟 Λ))
      (h.tendsto_nhds_lem_8.const_mul _)
  · unfold AuxNs4727.aux_sym_92
    rw [Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (aux_iff_lem_494 𝔟 Λ).1 h), mul_zero]

theorem aux_lem_27306 (p : K × K) (e : ℕ) (r : Fin Λ.q) : (aux_sym_8762 p e).submatrix id (aux_sym_204 e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (aux_sym_272 Λ.q r e - 1))) • aux_sym_8762 (Λ.φ p.1, Λ.φ p.2) (aux_sym_272 Λ.q r e) := by
  ext u j
  have hj : (j : ℕ) < aux_sym_272 Λ.q r e := j.2
  have hlast : Λ.q * (aux_sym_272 Λ.q r e - 1) + r < e := (aux_iff_lem_1999 r.2).1 (by omega)
  have hmul : Λ.q * (j : ℕ) ≤ Λ.q * (aux_sym_272 Λ.q r e - 1) := Nat.mul_le_mul_left _ (by omega)
  have e₂ : e - 1 - (Λ.q * (j : ℕ) + r) = (e - 1 - r - Λ.q * (aux_sym_272 Λ.q r e - 1)) + Λ.q * (aux_sym_272 Λ.q r e - 1 - j) := by
    rw [Nat.mul_sub_left_distrib _ _ (j : ℕ)]
    omega
  simp only [Matrix.submatrix_apply, aux_sym_8762, aux_sym_204, Matrix.smul_apply, smul_eq_mul, Λ.aux_sym_5963]
  rw [e₂, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem aux_eq_lem_13029 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).aux_sym_347 p = 𝔟.aux_sym_347 (Λ.φ p.1, Λ.φ p.2) := by
  refine aux_eq_lem_4652 ?_ (le_of_eq (by rw [AuxNs4727.aux_sym_5305 _ hp, AuxNs4727.aux_sym_5305 _ (aux_ne_zero_lem_1080 Λ hp), aux_eq_lem_5849]))
  refine iSup_le fun e => ?_
  rw [show (𝔟.pull Λ).b e = _ from aux_eq_lem_641 𝔟.b e]
  refine le_of_matrix_lem_168 (aux_bijective_lem_26 Λ.q_pos e) fun r => ?_
  rw [aux_lem_27306]
  exact (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans (le_iSup_of_le _ le_rfl)

theorem eq_of_matrix_lem_748 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : polyMatrixDef_9 g i ^ Λ.q = expand K Λ.q (polyMatrixDef_9 (g.map Λ.φ) i) := by
  simpa [polyMatrixDef_9] using aux_eq_lem_12900 Λ _ _

theorem matrix_coeff_lem (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * matrixDef_277 g (Λ.q * m)).submatrix (aux_sym_204 n r') (aux_sym_204 _ r) =
      (polyMatrixDef_9 g 0 ^ (r : ℕ) * polyMatrixDef_9 g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (aux_sym_272 Λ.q r' n) (aux_sym_272 Λ.q r (Λ.q * m)) * matrixDef_277 (g.map Λ.φ) (aux_sym_272 Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  have hL : aux_sym_272 Λ.q r (Λ.q * m) = m := aux_lem_20336 r.2 m
  have aux_sym_8921 : (polyMatrixDef_9 g 0 ^ (r : ℕ) * polyMatrixDef_9 g 1 ^ (Λ.q - 1 - r)).natDegree < Λ.q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le _ (poly_le_lem_183 ..))
      (natDegree_pow_le_of_le _ (poly_le_lem_183 ..))).trans_lt ?_
    have := r.2
    omega
  have hf : ∀ j : Fin (aux_sym_272 Λ.q r (Λ.q * m)),
      polyMatrixDef_9 g 0 ^ (Λ.q * (j : ℕ) + r) * polyMatrixDef_9 g 1 ^ (Λ.q * m - 1 - (Λ.q * j + r)) =
        (polyMatrixDef_9 g 0 ^ (r : ℕ) * polyMatrixDef_9 g 1 ^ (Λ.q - 1 - r)) * expand K Λ.q
          (polyMatrixDef_9 (g.map Λ.φ) 0 ^ (j : ℕ) * polyMatrixDef_9 (g.map Λ.φ) 1 ^ (aux_sym_272 Λ.q r (Λ.q * m) - 1 - j)) := by
    intro j
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (j.2.trans_eq hL)
    have hm := congrArg (Λ.q * ·) hk
    have := r.2
    simp only [Nat.mul_add, Nat.mul_one] at hm
    have e₁ : Λ.q * m - 1 - (Λ.q * j + r) = (Λ.q - 1 - r) + Λ.q * k := by omega
    have e₂ : aux_sym_272 Λ.q r (Λ.q * m) - 1 - j = k := by omega
    simp only [_root_.map_mul, _root_.map_pow, ← eq_of_matrix_lem_748]
    rw [e₁, e₂, pow_add, pow_add, ← pow_mul, ← pow_mul]
    ring
  rw [aux_lem_10940, aux_lem_10940]
  exact coeff_eq_of_poly_lem_41 aux_sym_8921 hf n r'

theorem aux_eq_lem_2784 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).aux_sym_3864 g n = AuxStruct302.pull Λ.q (𝔟.aux_sym_3864 (g.map Λ.φ)) n := by
  have h_step_45203 : (g.map Λ.φ).det ≠ 0 := (RingEquiv.map_det Λ.φ g).symm.trans_ne ((_root_.map_ne_zero _).2 hg)
  have hinv : (g.map Λ.φ)⁻¹ = g⁻¹.map Λ.φ := Matrix.inv_eq_left_inv <| by
    simp [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)]
  refine aux_eq_lem_4652 ?_ (le_of_eq ?_)
  · rw [aux_eq_lem_641]
    refine iSup_le fun e => ?_
    refine le_trans (aux_mono_lem_33 (aux_sym_7565 (𝔟.pull Λ) hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)) ?_
    change (((𝔟.pull Λ).b (Λ.q * e)).aux_sym_254 (matrixDef_277 g (Λ.q * e))).map (trunc K n (Λ.q * e)) ≤ _
    rw [aux_eq_lem_1918 hg, AuxStruct26.Sub.aux_eq_lem_195, show (𝔟.pull Λ).b (Λ.q * e) = _ from aux_eq_lem_641 𝔟.b _]
    refine le_of_matrix_lem_168 (aux_bijective_lem_26 Λ.q_pos _) fun r => ?_
    refine le_of_matrix_lem_88 (aux_sym_204 n) fun r' => ?_
    rw [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, matrix_coeff_lem]
    refine (AuxStruct26.Sub.aux_le_lem_6595 _ _ _).trans (le_iSup_of_le (aux_sym_272 Λ.q r (Λ.q * e)) (le_of_eq ?_))
    rw [aux_eq_lem_1918 h_step_45203, AuxStruct26.Sub.aux_eq_lem_195, hinv]
  · rw [sum_eq_lem_807 Λ.q_pos, aux_eq_lem_8157 _ hg, aux_eq_lem_5849]
    simp only [aux_eq_lem_8157 𝔟 h_step_45203, ← Finset.sum_mul, ← Nat.cast_sum, sum_lem_53 Λ.q_pos]

theorem aux_eq_lem_7872 (s : OnePoint K) : aux_sym_439 (Λ.up 1 s) = (aux_sym_439 s).map Λ.φ := by
  induction s using OnePoint.rec <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [aux_sym_439, AuxNs1460.up]

end AuxNs777
end aux_sym_10033
end aux_sym_4249
