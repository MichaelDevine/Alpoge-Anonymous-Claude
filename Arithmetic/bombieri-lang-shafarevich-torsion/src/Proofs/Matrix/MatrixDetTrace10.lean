import Proofs.Matrix.MatrixDetTraceNeZero
import Proofs.IntermediateField.IntermediateFieldMatrixFinrank
import Proofs.Matrix.MatrixSubmoduleLinearMapLe4
import Proofs.Matrix.MatrixSubmoduleLinearMap35
import Proofs.Matrix.MatrixDetTraceIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_2859
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]


theorem aux_lem_20217 : matrixSubmoduleCardDef_2 := by
  refine fun ι _ _ R₀ hR hκ => ⟨Fintype.card ι ^ 3 + 2, aux_sym_3620.aux_sym_10407 hR (by repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), fun E J W X aux_sym_5331 hE aux_sym_5952 r st => ?_⟩
  clear hκ hR
  obtain ⟨P, p1, p2⟩ := matrix_of_submodule_lem_2 aux_sym_5331 r st
  obtain ⟨f1, f2⟩ := aux_sym_5331.aux_sym_198
  have fix : ∀ x ∈ W, aux_sym_4062 P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (aux_sym_5331.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, aux_sym_165 E x y = x ⬝ᵥ aux_sym_4062 (aux_sym_3395 E) *ᵥ y := fun x y => by
    rw [aux_sym_165]
    congr 2
  have sk : (aux_sym_4062 (aux_sym_3395 E))ᵀ = -aux_sym_4062 (aux_sym_3395 E) := (congrArg (fun x => aux_sym_4062 (aux_sym_3395 x)) aux_sym_5331.aux_sym_3752).trans (map_neg (aux_sym_8297.comp aux_sym_1763) E)
  have sq : aux_sym_4062 (aux_sym_3395 E) * aux_sym_4062 (aux_sym_3395 E) = -1 := by
    rw [← aux_eq_lem_15563, ← aux_eq_lem_7136, hE.1]
    exact (map_neg (aux_sym_8297.comp aux_sym_1763) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |aux_sym_4062 (aux_sym_3395 E) i j| ≤ 1 := fun i j => by
    simp only [aux_sym_4062, aux_sym_3395, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * aux_sym_4062 P = aux_sym_4062 P * J ∧ ∀ i j, |aux_sym_4062 P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize aux_sym_4062 (aux_sym_3395 E) = e at *
  generalize aux_sym_4062 P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have aux_sym_6438 : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], aux_sym_6438, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have aux_sym_6135 : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← aux_sym_6438, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [aux_sym_6135, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, aux_sym_6135, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := card_le_of_matrix_lem_8 (card_le_of_matrix_lem_8 aux_sym_5952 b) (le_of_matrix_lem_18 s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (card_le_of_matrix_lem_8 b aux_sym_5952 l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, aux_sym_5331.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have aux_sym_2679 := (abs_nonneg _).trans (aux_sym_5952 i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (aux_le_lem_4037 (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

theorem aux_lem_15840 (P : intermediateFieldMatrixFinrankDef_2) (aux_sym_6133 : aux_sym_8961) : auxDef_844 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, aux_sym_8407, P⟩ := P (ι × ι) _ (hR.E 1) (aux_sym_3620.aux_sym_10582 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_8407
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, aux_sym_3620.aux_sym_302 (k := 3) hR (by have := aux_sym_3620.up (k := 3) aux_sym_8407; have := aux_sym_3620.aux_sym_8093 3 hκ; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), ?_⟩
  clear aux_sym_8407 hκ hR
  intro E J θ k _ η X C 𝒪 N' T D hE aux_sym_2679 aux_sym_5952 env aux_sym_3759 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_5940 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, h_step_35953⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => aux_sym_5049 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (aux_sym_6133 ι E J θ).2.2.2.1 T
    have ne : aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (aux_sym_5049 (2 • 1)) W T' ((aux_sym_6133 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨aux_sym_5049 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N aux_sym_3759 => by
        obtain ⟨u, aux_sym_1945, hu⟩ := G σ hσ N aux_sym_3759
        refine ⟨_, (aux_sym_6133 ι E J θ).2.2.2.2.2 N σ u aux_sym_1945, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((aux_eq_lem_1134 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z) →
        Dual (aux_sym_2926 E) (𝒪.map φ) (aux_sym_5049 (aux_sym_4062 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = aux_sym_5049 (2 • a) from rfl, eq_of_matrix_lem_848, trace_eq_of_matrix_lem_18 aux_sym_6133, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.aux_sym_5331.pos (aux_sym_529 (aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((aux_sym_5049 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_card_le_lem_17 aux_sym_6133 hE aux_sym_5952
      have aux_sym_6544 := aux_le_lem_4037 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize aux_sym_1914 (aux_sym_2926 E) (aux_sym_2926 J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right aux_sym_6544 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 aux_sym_2679, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) aux_sym_5940, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((h_step_35953 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((h_step_35953 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [trace_eq_of_matrix_lem_18 aux_sym_6133] at hz
      exact ⟨z, by exact_mod_cast hz⟩

theorem aux_lem_24671 (aux_sym_6133 : aux_sym_8961) (r1 : aux_sym_6736) : matrixTraceLinearMapDef_2 := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨c, aux_sym_8407, e1⟩ := aux_lem_20217 (ι × ι) _ (hR.E 1) (aux_sym_3620.aux_sym_10582 hR hκ)
  rw [aux_sym_3620.aux_eq_lem_9873] at aux_sym_8407
  refine ⟨c, aux_sym_3620.up aux_sym_8407, fun E J X C aux_sym_5331 hE aux_sym_2679 aux_sym_5952 env => ?_⟩
  obtain ⟨W, ⟨⟨aux_sym_3055, aux_sym_2416, -⟩, -⟩, h_step_35953⟩ := env.least
  obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := e1 _ _ W X ((aux_sym_6133 ι E J 0).2.1 aux_sym_5331) ((aux_sym_6133 ι E J 0).2.2.1 hE) (fun p q => by
    rw [aux_sym_2926, blockDiagonal_apply]
    split_ifs
    exacts [aux_sym_5952 _ _, abs_zero.trans_le aux_sym_2679]) aux_sym_3055 aux_sym_2416
  obtain ⟨e, Q, e0, hQ⟩ := aux_lem_18546 P
  have fix : ∀ x ∈ C, AuxNs283 P x = x := fun x hx => aux_lem_5426 (Matrix.ext fun i j =>
    congrFun ((eq_of_matrix_lem_357 P x).trans (p2 _ ((h_step_35953 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • AuxNs283 P (aux_sym_3395 z) = aux_sym_3395 (AuxNs283 Q z) := fun z => by rw [eq_of_matrix_lem_607, ← hQ, aux_eq_lem_1749]
  refine ⟨AuxNs283 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((h_step_35953 _).1 (eq_of_matrix_lem_357 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := aux_sym_838 (aux_sym_5049 (aux_sym_4062 x)) (aux_sym_5049 (aux_sym_4062 y))
    rw [← eq_of_matrix_lem_357, ← eq_of_matrix_lem_357, trace_eq_of_matrix_lem_18 aux_sym_6133, trace_eq_of_matrix_lem_18 aux_sym_6133] at this
    exact_mod_cast this
  · convert aux_sym_7726 (a, b) (i, j)
    simp [AuxNs283, aux_sym_5049, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : aux_sym_2926 J * aux_sym_4062 (aux_sym_3395 Q) = aux_sym_4062 (aux_sym_3395 Q) * aux_sym_2926 J := by
      have : aux_sym_4062 (aux_sym_3395 Q) = (e : ℝ) • aux_sym_4062 P := by
        rw [← hQ]
        ext p q
        simp [aux_sym_4062]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show aux_sym_2926 J * aux_sym_4062 P = _ from aux_sym_2364]
    have aux_sym_1323 : AuxNs283 Q 1 = (e : ℤ) • 1 := aux_lem_3805 (by rw [← int, aux_sym_7850, aux_sym_1308, fix 1 C.one_mem, Int.cast_natCast])
    have aux_sym_3308 : ∀ i j, (e : ℤ) * N ∣ (AuxNs283 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * aux_sym_3452 Q j l) i l := by
        rw [show (e : ℤ) • u = u * AuxNs283 Q 1 by rw [aux_sym_1323, Matrix.mul_smul, mul_one], mul_apply]
        simp only [sum_eq_of_matrix_lem_62, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, sum_eq_of_matrix_lem_62, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (aux_sym_3452 Q j l) (eq_of_matrix_lem_351 c1 j l) i l)
    choose m hm using aux_sym_3308
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← aux_sym_7850]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

theorem aux_lem_16636 (c0 : AuxNs195) (aux_sym_7014 : matrixSubmoduleCardDef_4) (aux_sym_619 : matrixSubmoduleCardDef_5) (aux_sym_9989 : aux_sym_3620.matrixDetTraceDef_7) (e2 : AuxNs119) (aux_sym_7858 : auxDef_844) (aux_sym_755 : matrixTraceLinearMapDef_2) : intermediateFieldMatrixFinrankDef := by
  intro ι _ _ R₀ hR hκ
  obtain ⟨a1, h_step_39726, aux_sym_7014⟩ := aux_sym_7014 ι R₀ hR hκ
  obtain ⟨a2, h_step_6302, aux_sym_619⟩ := aux_sym_619 ι R₀ hR hκ
  obtain ⟨c, h_step_31829, aux_sym_9989⟩ := aux_sym_9989 ι R₀ hR hκ
  obtain ⟨a3, h_step_31205, aux_sym_7858⟩ := aux_sym_7858 ι R₀ hR hκ
  obtain ⟨aux_sym_6438, h_step_55954, aux_sym_755⟩ := aux_sym_755 ι R₀ hR hκ
  refine ⟨(a3 + aux_sym_6438 + 2) * a2 + (c.factorial + (a3 + (a3 + aux_sym_6438 + 2) * a1)) * c, aux_sym_3620.aux_sym_302 (k := 4) hR (by have := aux_sym_3620.up (k := 4) h_step_31829; have := aux_sym_3620.up (k := 4) h_step_39726; have := aux_sym_3620.up (k := 4) h_step_6302; have := aux_sym_3620.up (k := 4) h_step_55954; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | exact aux_sym_3620.AuxNs1116.aux_lem_156 (by with_reducible assumption) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373), ?_⟩
  clear h_step_31829 h_step_39726 h_step_6302 h_step_31205 h_step_55954 hκ hR
  intro E J θ k _ η X 𝔫 q T D hE aux_sym_2679 aux_sym_5952 pf mt aux_sym_9054 G
  obtain ⟨C, env⟩ := e2 ι E J T.aux_sym_5331
  obtain ⟨pr, e, e0, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, aux_sym_8362, aux_sym_4723⟩ := aux_sym_755 E J X C T.aux_sym_5331 hE aux_sym_2679 aux_sym_5952 env
  have q0 := aux_sym_9054.1
  obtain ⟨𝒰, hU⟩ : ∃ 𝒰 : Set (Matrix ι ι ℤ), ∀ u, u ∈ 𝒰 ↔ (IsCoprime u.det q ∧
    matrixDef_115 (𝔫 : Set (Matrix ι ι ℚ)) q u) ∧ matrixDef_165 J (e * (e * q)) u := ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨δ, δ0, hδ, H⟩ := aux_sym_7858 E J θ k η X C (AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m)) (e * q)
    T D hE aux_sym_2679 aux_sym_5952 env (by positivity) (fun z => AddSubgroup.subset_closure (.inr ⟨z, rfl⟩))
    (AddSubgroup.subset_closure (.inl ((hU 1).2 ⟨⟨by simp [isCoprime_one_left], fun x hx =>
      ⟨x, hx, fun i j => by simp⟩⟩, fun ψ _ i j => by simp⟩))) fun σ hσ N aux_sym_3759 => by
      have p : 0 < e * (e * q) := by positivity
      obtain ⟨u, aux_sym_1945, u1, aux_sym_8753⟩ := G σ hσ (N * (e * (e * q))) (by positivity)
      have d1 : (e * (e * q) : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
      have d2 : (q : ℤ) ∣ ((N * (e * (e * q)) : ℕ) : ℤ) := ⟨N * e * e, by push_cast; ring⟩
      have u0 := ((c0 ι E θ σ u _ (by positivity)).2 T.aux_sym_5331.aux_sym_3790 aux_sym_1945).of_isCoprime_of_dvd_right
        ((d2.pow two_ne_zero).mul_left 2)
      refine ⟨u, (c0 ι E θ σ u N aux_sym_3759).1 _ p aux_sym_1945, fun a ha => ?_⟩
      refine (AddSubgroup.mem_comap (f := AddMonoidHom.mulLeft u)).1 ((AddSubgroup.closure_le _).2 ?_ ha)
      rintro v (aux_sym_6589 | ⟨m, rfl⟩)
      · obtain ⟨⟨v0, v1⟩, v2⟩ := (hU v).1 aux_sym_6589
        refine AddSubgroup.subset_closure (.inl ((hU (u * v)).2 ⟨⟨det_mul u v ▸ u0.mul_left v0, fun x hx => ?_⟩,
          fun ψ h => aux_sym_10034 (v2 ψ h) fun i j => d1.trans (u1 ψ h i j)⟩))
        obtain ⟨y, hy, h1⟩ := v1 x hx
        obtain ⟨z, hz, h2⟩ := aux_sym_8753 y hy
        exact ⟨z, hz, aux_sym_10034 h1 fun i j => d2.trans (h2 i j)⟩
      · exact AddSubgroup.subset_closure (.inr ⟨u * m, (Matrix.mul_smul u _ m).symm⟩)
  clear aux_sym_7858 aux_sym_755 G
  have K : ∀ (l : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (lᵀ * E * u).trace) →
      ∀ a ∈ AddSubgroup.closure (𝒰 ∪ Set.range fun m => (e * q) • m),
        ∃ z : ℤ, ((pr ((r : ℚ)⁻¹ • aux_sym_3395 l))ᵀ * aux_sym_3395 E * aux_sym_3395 a).trace = z := fun l r aux_sym_816 hl => trace_eq_of_matrix_lem_22 fun a ha => by
    have aux_sym_6612 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aux_sym_816 q0).ne'
    have h_step_15723 : (r : ℤ) ∣ q := by exact_mod_cast aux_sym_816
    obtain ⟨b, hb, z, hz⟩ : ∃ b, pr (aux_sym_3395 a) = aux_sym_3395 b ∧ (r : ℤ) ∣ (lᵀ * E * b).trace := by
      obtain ha | ⟨m, rfl⟩ := ha
      · obtain ⟨m, hm⟩ := aux_sym_4723 _ a ((hU a).1 ha).2
        refine ⟨_, hm, ?_⟩
        rw [mul_add, trace_add, Matrix.mul_smul, trace_smul]
        exact (hl a ha).add ((h_step_15723.mul_left _).mul_right _)
      · obtain ⟨z, hz⟩ := aux_sym_8362 m
        refine ⟨(q : ℤ) • z, ?_, ?_⟩
        · beta_reduce
          rw [← natCast_zsmul, aux_sym_7850, aux_sym_7850, map_smul, ← hz, smul_smul]
          push_cast
          rw [mul_comm]
        · rw [Matrix.mul_smul, trace_smul]
          exact h_step_15723.mul_right _
    refine ⟨z, ?_⟩
    rw [aux_sym_9946, hb, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, show (aux_sym_3395 l)ᵀ = aux_sym_3395 lᵀ from rfl,
      ← aux_eq_lem_7136, ← aux_eq_lem_7136, aux_eq_lem_14840, hz, smul_eq_mul]
    push_cast
    field_simp
  replace H : ∀ (x : Matrix ι ι ℤ) (r : ℕ), r ∣ q → (∀ u ∈ 𝒰, (r : ℤ) ∣ (u * x).trace) → ∀ y,
      ∃ z : ℤ, δ * (aux_sym_3395 x * pr (aux_sym_3395 y)).trace = r * z := fun x r aux_sym_816 hx y => by
    have aux_sym_6612 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos aux_sym_816 q0).ne'
    have ex : (-(x * E))ᵀᵀ * E = x := by rw [transpose_transpose, neg_mul, mul_assoc, hE.1, mul_neg, mul_one, neg_neg]
    obtain ⟨z, hz⟩ := H _ (m1 _) _ (m1 _) (K (-(x * E))ᵀ r aux_sym_816 fun u hu => by
      rw [ex, trace_mul_comm]
      exact hx u hu) (K y 1 (one_dvd q) fun u _ => by simp)
    refine ⟨z, ?_⟩
    rw [aux_sym_9946, aux_sym_1112 _ (m1 _), transpose_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      show (aux_sym_3395 (-(x * E))ᵀ)ᵀ = aux_sym_3395 (-(x * E))ᵀᵀ from rfl, ← aux_eq_lem_7136, ex, Nat.cast_one, inv_one, one_smul,
      smul_eq_mul] at hz
    rw [← hz]
    field_simp
  clear K
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_5940 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  have aux_sym_861 : X + 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  generalize Module.finrank ℚ k + η + X + 2 = p at p2 aux_sym_861 hδ ⊢
  have aux_sym_8766 := aux_lem_2887 (C := Subalgebra.toSubmodule C) (Y := p ^ (a3 + aux_sym_6438)) δ0 m1 aux_sym_1112 (fun i j a b => by
      rw [pow_add]
      exact mul_le_mul hδ ((aux_sym_3185 i j a b).trans (pow_le_pow_left₀ (by linarith) aux_sym_861 _)) (abs_nonneg _) (by positivity))
    fun i j a b => by
      simpa [aux_eq_lem_4315, trace_single_mul] using H (single b a 1) 1 (one_dvd q) (fun u _ => by simp) (single i j 1)
  have aux_sym_9633 : ∀ n, (p ^ (a3 + aux_sym_6438) + 2) ^ n ≤ p ^ ((a3 + aux_sym_6438 + 2) * n) := fun n => by
    have : 1 ≤ p ^ (a3 + aux_sym_6438) := one_le_pow₀ (by linarith)
    rw [pow_mul, pow_add p _ 2]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (p - 2)]) n
  obtain ⟨N, aux_sym_9486, hN⟩ := (aux_sym_7014 _ _ (by positivity) aux_sym_8766).2 env.nd
  have aux_sym_3759 := aux_sym_9486.1
  refine ⟨(aux_sym_619 _ (by positivity)).1 _ _ ((aux_sym_9633 a2).trans (pow_le_pow_right₀ (by linarith) (by omega))) ?_,
    (c.factorial * (δ * N)) ^ c, aux_lem_29958 (U := 𝔫.toSubmodule) aux_sym_9054 (by positivity)
      (aux_sym_9989 𝔫 q _ 𝒰 pf q0 (by positivity) (fun u hu => ((hU u).1 hu).1) fun r aux_sym_816 x hx h i j => ?_), ?_⟩
  · rw [env.aux_sym_5619]
    exact ((aux_sym_619 _ (by positivity)).2.2 _ ⊥ aux_sym_8766 fun x hx => hx ▸ Submodule.zero_mem _).2.2
  · obtain ⟨B, hB, h2⟩ := aux_sym_9486.2 (single j i 1)
    obtain ⟨z, hz⟩ := H x r aux_sym_816 h B
    have := h2 _ (env.mt _ (mt _ hx))
    rw [sub_mul, Matrix.smul_mul, trace_sub, trace_smul, aux_eq_lem_4315, trace_single_mul, sub_eq_zero] at this
    rw [aux_sym_1112 _ hB, trace_mul_comm, ← this] at hz
    simp only [aux_sym_3395, map_apply, smul_eq_mul, one_mul, ← mul_assoc] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · push_cast
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul, pow_add, pow_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul (aux_le_lem_4037 p2 _) (mul_le_mul hδ (hN.trans (aux_sym_9633 a1))
      (by positivity) (by positivity)) (by positivity) (by positivity)) c

end aux_sym_2859
