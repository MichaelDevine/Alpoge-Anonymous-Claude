import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.Matrix.MatrixFinsetCardIff2
import Proofs.Matrix.MatrixDetTraceLe10
import Proofs.Matrix.MatrixTraceSubmoduleEq13
import Proofs.Matrix.MatrixTraceSubmoduleEq4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B
open Matrix aux_sym_6671 aux_sym_6671.L
open aux_sym_2281 (aux_sym_280)
open aux_sym_2281.B (aux_sym_3178 aux_sym_10856 aux_eq_lem_9621 aux_injective_lem_357 aux_eq_lem_9753 aux_lem_13279 aux_lem_23420 aux_eq_lem_799 aux_eq_lem_15426)
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_822 toR matrixDef_73 aux_sym_2941 aux_lem_18853 aux_lem_29848)
open aux_sym_3620 (aux_sym_6058 E Le)
open aux_sym_10278 (aux_sym_8639 aux_decl_777)
variable {D : AuxStruct54} {g m R : ℕ} (c : aux_sym_280 D.L D.y₀ g m) {y v : aux_sym_3583 D.n ℝ} {σ : aux_sym_3628 g}
section
variable (K : Type) [Field K] [CharZero K]
def aux_sym_6746 : aux_sym_5046 D.n K := of fun i j => ((c.ρ i * c.ρ j).trace : ℚ)
def aux_sym_165 : aux_sym_5046 D.n K := (aux_sym_9261 D.L K)⁻¹ * aux_sym_6746 c K
variable {K}
theorem aux_eq_lem_12492 (x x' : aux_sym_3583 D.n K) : x ⬝ᵥ aux_sym_6746 c K *ᵥ x' = (aux_sym_3178 K c x * aux_sym_3178 K c x').trace := by
  rw [aux_sym_2281.B.aux_eq_lem_11820, aux_sym_2281.B.aux_eq_lem_11820, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, Finset.mul_sum, aux_sym_6746,
    of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (c.ρ i).map (Rat.cast : ℚ → K) * (c.ρ j).map Rat.cast = (c.ρ i * c.ρ j).map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom K)).symm, show ((c.ρ i * c.ρ j).map (Rat.cast : ℚ → K)).trace = ((c.ρ i * c.ρ j).trace : ℚ) from
    (AddMonoidHom.map_trace (Rat.castHom K) _).symm]
  ring
theorem aux_eq_lem_11998 : (aux_sym_6746 c K)ᵀ = aux_sym_6746 c K := Matrix.ext fun i j => congrArg Rat.cast (trace_mul_comm _ _)
theorem aux_lem_19374 (x : aux_sym_3583 D.n K) : (ad D.L K x)ᵀ * aux_sym_6746 c K = -(aux_sym_6746 c K * ad D.L K x) := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, aux_eq_lem_12492, aux_eq_lem_12492, aux_eq_lem_9621, aux_eq_lem_9621,
    sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (aux_sym_3178 K c u) (aux_sym_3178 K c v)]
theorem aux_eq_lem_11670 : aux_sym_9261 D.L K * aux_sym_165 c K = aux_sym_6746 c K := mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_7 D.mem).isUnit
theorem aux_eq_lem_8699 {A B : aux_sym_5046 D.n K} (h : aux_sym_9261 D.L K * A = aux_sym_9261 D.L K * B) : A = B :=
  ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_7 D.mem).isUnit).mul_left_cancel h
theorem aux_eq_lem_10978 (x : aux_sym_3583 D.n K) : aux_sym_165 c K * ad D.L K x = ad D.L K x * aux_sym_165 c K := aux_eq_lem_8699 (by
  linear_combination (norm := noncomm_ring) aux_eq_lem_11670 (K := K) c * ad D.L K x + aux_lem_19374 c x - aux_eq_lem_351 (L := D.L) x * aux_sym_165 c K +
    (ad D.L K x)ᵀ * aux_eq_lem_11670 (K := K) c)
theorem aux_eq_lem_5204 {e : aux_sym_5046 D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) (x : aux_sym_3583 D.n K) : ad D.L K (e *ᵥ x) = e * ad D.L K x :=
  mulVec_injective (funext fun z => by
    change _ *ᵥ z = _ *ᵥ z
    rw [aux_eq_lem_10312, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_10312 z, mulVec_neg, neg_neg])
theorem aux_eq_lem_4474 {e : aux_sym_5046 D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) : eᵀ * aux_sym_9261 D.L K = aux_sym_9261 D.L K * e := aux_lem_10768 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, trace_eq_lem_82, trace_eq_lem_82, aux_eq_lem_5204 h, aux_eq_lem_5204 h, h, mul_assoc]
end
theorem aux_eq_lem_678 : aux_sym_4062 (aux_sym_165 c ℚ) = aux_sym_165 c ℝ := aux_eq_lem_8699 (by
  rw [aux_eq_lem_11670, show aux_sym_9261 D.L ℝ = aux_sym_4062 (aux_sym_9261 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← aux_eq_lem_15563, aux_eq_lem_11670]; rfl)
theorem aux_eq_lem_1321 (y : aux_sym_3583 D.n ℝ) : (aux_sym_165 c ℝ)ᵀ * aux_sym_9137 D.L y = aux_sym_9137 D.L y * aux_sym_165 c ℝ := by
  rw [aux_sym_9137, aux_sym_2332]
  linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -aux_eq_lem_4474 (aux_eq_lem_10978 (K := ℝ) c) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) -
    (2 : ℝ) • (aux_sym_9261 D.L ℝ * (aux_eq_lem_10978 c y * ad D.L ℝ y + ad D.L ℝ y * aux_eq_lem_10978 c y))
theorem trace_eq_lem_12 (h : y ∈ D.X) (v : aux_sym_3583 D.n ℝ) : v ⬝ᵥ (aux_sym_9137 D.L y * aux_sym_165 c ℝ) *ᵥ v = -(aux_sym_3178 ℝ c (aux_sym_2332 D.L y *ᵥ v) * aux_sym_3178 ℝ c v).trace := by
  rw [aux_sym_9137, ← aux_eq_lem_3989 (aux_sym_10142 h), neg_mul, mul_assoc, aux_eq_lem_11670, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose, aux_eq_lem_12492]
open scoped MatrixOrder in
theorem aux_sym_10015 {ι : Type} [Fintype ι] [DecidableEq ι] {P N : Matrix ι ι ℝ} (p : P.PosSemidef) (n : N.PosSemidef) : 0 ≤ (N * P).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (p.mul_mul_conjTranspose_same A).trace_nonneg
theorem aux_lem_11230 (v : aux_sym_3583 D.n ℝ) : aux_sym_2941 (aux_sym_3178 ℝ c v) := by simpa using aux_sym_2281.U.aux_sym_251 (c := c) aux_lem_29848 v 0
theorem aux_lem_15164 (h : y ∈ D.X) (o : c.aux_sym_9773 σ y) : (aux_sym_9137 D.L y * aux_sym_165 c ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, show (aux_sym_9137 D.L y)ᵀ = _ from (aux_lem_13689 (aux_sym_10142 h)).1, aux_eq_lem_1321]
  have p := ((aux_lem_18853 g).1 σ o.1.1).2.2.1
  have := aux_sym_10015 p.inv.transpose.posSemidef (p.posSemidef.conjTranspose_mul_mul_same (aux_sym_3178 ℝ c v))
  rw [mul_assoc _ _ (aux_sym_3178 ℝ c v), mul_assoc, conjTranspose_eq_transpose_of_trivial, aux_sym_9078.aux_sym_7320.T.aux_decl_76 aux_lem_18853 o.1.1 (aux_lem_11230 c v),
    aux_sym_2281.U.aux_sym_5344 aux_lem_18853 o, neg_mul, trace_neg] at this
  rwa [star_trivial, trace_eq_lem_12 c h]
theorem card_le_lem_27 (b : aux_sym_6058 R) (h : g ≤ R) : Fintype.card (aux_sym_6975 g) ≤ E 1 R := aux_sym_3620.aux_sym_10407 b (by
  simpa using (Le.add (.aux_decl_256 h) (.aux_decl_256 h) : Le 99 R _))
theorem AuxNs643.aux_sym_79 {ι : Type} [Fintype ι] {j : ℕ} {A : Matrix ι ι ℚ} (b : aux_sym_6058 R) (l : Fintype.card ι ≤ R) (h : AuxNs643 j R A) :
    aux_sym_3383 (j + 3) R A.trace := aux_sym_3383.aux_sym_39 b (.aux_decl_256 l) fun i => h i i
variable {c}
theorem aux_lem_5120 (lin : aux_sym_556) (n : aux_sym_7087 D R) (s : auxDef_11244 c R) : AuxNs643 11 (E 2 R) (aux_sym_165 c ℚ) := by
  obtain ⟨b, ⟨n1, aux_sym_6544⟩, -⟩ := n
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  have k : ∀ i, AuxNs643 0 R ((D.L.c i).map (Int.cast : ℤ → ℚ)) := fun i x y => .aux_decl_256 (aux_lem_20228 (aux_sym_6544 i x y) (lt_of_lt_of_le (by norm_num) b)) le_rfl
  obtain ⟨G, g1, g2⟩ := lin _ _ (E 1 R) (aux_sym_9261 D.L ℚ) (b.E 1) (aux_sym_3620.aux_sym_8093 1 l) (aux_sym_3620.aux_sym_8093 1 l) fun i j => by
    convert aux_sym_3383.aux_sym_302 (k := 0) b (((k i).mul b l (k j)).aux_sym_79 b l) using 1
    simp [aux_sym_9261, trace, mul_apply]
  have u := (det_ne_zero_lem_7 (R := ℚ) D.mem).isUnit
  rw [aux_sym_3620.aux_eq_lem_9873] at g2
  rw [aux_sym_165, inv_eq_left_inv (B := G) (aux_eq_lem_8699 (by rw [← mul_assoc, g1, mul_one]))]
  have r : ∀ i, AuxNs643 0 (E 2 R) (c.ρ i) := fun i x y => .aux_decl_256 (s.2.2.1 i x y) (aux_sym_3620.aux_le_lem_6896 _ _)
  exact AuxNs643.mul (b.E 2) (aux_sym_3620.aux_sym_8093 2 l) (fun i j => .aux_decl_256 (g2 i j) le_rfl) fun i j =>
    ((r i).mul (b.E 2) (aux_sym_3620.up (card_le_lem_27 b s.1)) (r j)).aux_sym_79 (b.E 2) (aux_sym_3620.up (card_le_lem_27 b s.1))
theorem aux_lem_18148 (b : aux_sym_6058 R) (h : g ≤ R) {A : AuxNs196 g ℚ} (a : ∀ i j, aux_sym_4554 R (A i j)) : aux_sym_10278.aux_sym_9049 (E 2 R) A :=
  ⟨∏ p : aux_sym_6975 g × aux_sym_6975 g, (A p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, (Finset.prod_le_pow_card _ _ R fun p _ => (a _ _).2).trans
    (aux_sym_3620.aux_sym_302 b (by
      rw [Finset.card_univ, Fintype.card_prod]
      exact Le.pow (.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 _ _)) (.mul (.aux_decl_256 (card_le_lem_27 b h)) (.aux_decl_256 (card_le_lem_27 b h))))),
    fun i j => Finset.dvd_prod_of_mem (fun p : aux_sym_6975 g × aux_sym_6975 g => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩

theorem aux_sym_680 : auxDef_5414 := fun lin D g m c R n s q τ q0 bal aux_sym_4565 => by
  have b := n.1
  have aux_sym_6691 := b.E 2
  have aux_sym_1247 := aux_sym_3620.up (k := 2) (card_le_lem_27 b s.1)
  choose d d0 d1 d2 using fun k => aux_lem_18148 b s.1 (s.2.2.2 k)
  choose Z aux_sym_5944 using fun k => aux_sym_10278.T.clear (d2 k)
  have aux_sym_3459 : ∀ k, matrixDef_73 (Z k) = aux_sym_10856 ℝ c (Pi.single k (d k)) := fun k => by
    rw [← aux_sym_9078.aux_sym_7320.T.aux_eq_lem_6066, show aux_sym_9078.aux_sym_345 (Z k) = _ from aux_sym_5944 k, aux_sym_9078.aux_sym_7320.T.aux_eq_lem_5416, aux_sym_10856, Fintype.linearCombination_apply_single, Rat.cast_natCast]
    rfl
  refine ⟨_, le_rfl, ⟨⟨by simp, rfl, fun x => by simp, fun y hy => by rwa [show Matrix.map _ _ = _ from aux_eq_lem_4667, one_mulVec]⟩, mul_one _,
    ⟨1, one_pos, le_trans (by norm_num) (b.E 3), fun i j => by rw [one_apply]; split_ifs <;> simp⟩,
    fun k => (aux_lem_18148 b s.1 (s.2.2.1 k)).imp fun _ h => ⟨h.1, aux_sym_3620.up h.2.1, h.2.2⟩, by exact_mod_cast q0⟩,
    fun x x' _ _ => ⟨aux_lem_11230 c x, (aux_eq_lem_9621 c x x').symm⟩, ⟨aux_sym_10856 ℝ c c.t, Set.range Z, ?_, ?_, fun y hy => ⟨(aux_sym_4565 y hy.1).1.1, (aux_sym_4565 y hy.1).2⟩⟩,
    fun y hy v _ => ⟨fun p => by rw [aux_sym_10278.R.aux_eq_lem_15162 hy.1 p, Rat.cast_natCast]; exact bal y hy.1 v p, fun e => ?_⟩⟩
  · rw [← Finset.univ_sum_single c.t, map_sum]
    refine sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (c.t k / d k) (Submodule.subset_span ⟨_, ⟨k, rfl⟩, aux_sym_3459 k⟩))
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 k).ne')]
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, aux_sym_10278.R.aux_iff_lem_1934.1 (by simpa [aux_sym_3459] using aux_sym_2281.U.aux_sym_251 (c := c) aux_lem_29848 0 _), ?_, fun x _ => by rw [aux_sym_3459]; exact aux_lem_13279 c _ x⟩
    · have a : AuxNs643 1 (E 2 R) (aux_sym_9078.aux_sym_345 (Z k)) := (show aux_sym_9078.aux_sym_345 (Z k) = _ from aux_sym_5944 k) ▸ AuxNs643.smul (.aux_decl_256 (B := d k) ⟨by simp, d0 k⟩ (d1 k))
        fun i j => .aux_decl_256 (s.2.2.2 k i j) (aux_sym_3620.aux_le_lem_6896 _ _)
      have j : AuxNs643 1 (E 2 R) (J (Fin g) ℚ) := by
        rintro (i | i) (j | j)
        exacts [aux_sym_3383.aux_lem_591 False .aux_sym_62, (AuxNs643.aux_sym_62 i j).aux_sym_191, AuxNs643.aux_sym_62 i j, aux_sym_3383.aux_lem_591 False .aux_sym_62]
      have := (neg_le_abs _).trans (aux_le_lem_797 (aux_sym_3383.aux_sym_302 b ((((j.mul aux_sym_6691 aux_sym_1247 fun x y => a y x).mul aux_sym_6691 aux_sym_1247 j.mono).mul aux_sym_6691 aux_sym_1247 a.mono).aux_sym_79 aux_sym_6691 aux_sym_1247)))
      rw [← Int.cast_le (R := ℚ), aux_decl_777, Int.cast_neg, ← aux_sym_9078.aux_sym_7320.T.trace_eq_lem_29, aux_sym_9078.aux_sym_7320.T.aux_sym_2869, aux_sym_9078.aux_sym_7320.T.aux_sym_2869, aux_sym_9078.aux_sym_7320.T.aux_sym_2869,
        aux_sym_9078.aux_sym_7320.T.aux_sym_9508, Int.cast_natCast]
      exact this
    · rintro _ ⟨k', rfl⟩
      exact aux_sym_10278.R.eq_of_matrix_lem_735 (by rw [aux_sym_9078.aux_sym_7320.T.aux_eq_lem_13430, aux_sym_9078.aux_sym_7320.T.aux_eq_lem_13430, aux_sym_3459, aux_sym_3459]; exact aux_lem_23420 c _ _)
  · have p := aux_lem_13689 (aux_sym_10142 hy.1)
    have := aux_sym_10278.R.aux_sym_1026 p (aux_lem_15164 c hy.1 (aux_sym_4565 y hy.1)) v
    rw [trace_eq_lem_12 c hy.1, aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero, ← sq,
      nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit, ← aux_eq_lem_678,
      show (aux_sym_4062 (aux_sym_165 c ℚ)).trace = ((aux_sym_165 c ℚ).trace : ℚ) from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_abs_self _).trans (aux_le_lem_797 (aux_sym_3383.aux_sym_302 b
      ((aux_lem_5120 lin n s).aux_sym_79 aux_sym_6691 (aux_sym_3620.aux_sym_8093 2 (by simpa using n.2.1.1)))))) (aux_sym_10278.R.aux_le_lem_5219 hy.1 v))

end aux_sym_4729.B
