import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticNs3030
import Proofs.ArtinGalois.CoreArithmeticNs2522PolynomialRingsEq
import Proofs.MatrixLinear.CoreArithmeticNs2488SubmoduleMonoAbsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart34
import Proofs.LinearRecurrence.CoreArithmeticNs2522SumProdLtPart2
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix256
import Proofs.TensorLiouville.CoreArithmeticNs2522TensorLiouvilleEq
import Proofs.ArtinGalois.AbelianHeightsNs338SumExists298

namespace CoreArithmeticNs2522.CoreArithmeticNs120

open Matrix MatrixLinearNs2430

open CoreArithmeticNs2488 Module in
theorem wittPrimeDef : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E N,
    Fintype.card κ ≤ N → MatrixLinearNs54 j E → MatrixLinearNs2098 (blockDiagonal fun _ : Fin 4 => j) N →
    CoreArithmeticNs2872 j E (coreArithmeticDef_1256 N) := by
  intro κ _ _ j E N hN h hF T hT
  obtain ⟨_, hs⟩ := h.core_arithmetic_eq_lem_3128
  let i : matrixMatrixDef_220 j →ₗ[ℤ] Matrix κ κ ℤ := (matrixMatrixDef_220 j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (matrixMatrixDef_220 j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (matrixMatrixDef_220 j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.matrix_linear_prop_lem_2224 h hs).abs_ne_zero_of_finrank_lem (h.core_arithmetic_prop_lem_2532 hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (matrixMatrixDef_220 j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.matrix_eq_fld, trace_mul_comm]

theorem MatrixCardStruct : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) E t,
    Fintype.card κ ≤ t → MatrixLinearNs54 j E → CoreArithmeticNs2872 j E t → ∀ e ∈ matrixMatrixDef_220 j, e * e = e →
      IsMatrixMatrixExistsPred8 j e (IsMatrixLinearLePred68 (t * t)).factorial := by
  intro κ _ _ j E t hκ hE hS e he complexAnalyticDef_42
  obtain ⟨F, adjoint, norm⟩ := hE.euclid_eq_of_matrix_inj_lem
  have abelian_heights_prop_lem_706 : F.AbelianHeightsNs130 (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀,
      (AddSubgroup.mem_map_iff_mem (f := (matrixMatrixDef_220 j).subtype.toAddMonoidHom)
      Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_),
      rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans
      (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := abelian_heights_prop_lem_706.sum_exists_of_finrank_lem
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext complexAnalyticDef_42)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (IsMatrixLinearLePred68 (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul,
      adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy =>
    ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix
      (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc,
      ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

section
open Polynomial Finset

theorem matrix_computable_card_exists_lem : ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : Matrix κ κ ℤ) (P : Matrix κ κ ℝ) (t : ℕ), Fintype.card κ ≤ t → P.PosDef →
    (P * h.map ((↑) : ℤ → ℝ)).PosDef → h.trace ≤ t → ∃ (r : ℕ) (q : Fin r → ℤ[X]),
      r ≤ (abelianHeightsDef_100 t).factorial ∧
      ∑ i, aeval h (q i) * h * aeval h (q i) = (abelianHeightsDef_100 t).factorial ^ 2 • 1 := by
  intro κ _ _ h P t hκ hP hh ht
  unfold abelianHeightsDef_100
  obtain ⟨l, hl, hχ, tr⟩ := sum_prod_lt_of_matrix_lem hP hh
  obtain ⟨n, c, E, O, hE, hO, dvd, sc, v⟩ := MvpolyPolyCoeffStruct68 hl hχ
  have lt (i) : l i ≤ t :=
    (single_le_sum (fun j _ => (hl j).le) (mem_univ i)).trans (tr.ge.trans (by exact_mod_cast ht))
  have IsMvpolyPolyCardExistsPred10 (x : ℝ) (p : 0 < x) (q : x ≤ t + 1) : ∏ i, (x + l i) ≤ ((2 * t + 1) ^ t : ℕ) := by
    refine (prod_le_prod₀ (fun i _ => (add_pos p (hl i)).le) fun i _ =>
      add_le_add q (lt i)).trans ?_
    rw [prod_const, card_univ]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hκ)
  obtain ⟨D, u, D₀, hD, a, ha⟩ :=
    card_exists_of_prod_lem (E := E) (B := (2 * t + 1) ^ t) hχ fun i => by
    obtain ⟨b, hb⟩ := dvd
    have z : aeval (l i) h.charpoly = 0 := by
      rw [← eval_map_algebraMap, hχ, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have e := congrArg (aeval (l i)) hb
    have f := v (l i)
    rw [map_mul, z, zero_mul, map_sub] at e
    rw [map_add] at f
    have := prod_pos fun j (_ : j ∈ univ) => add_pos (hl i) (hl j)
    constructor <;> linarith [IsMvpolyPolyCardExistsPred10 _ (hl i) ((lt i).trans (by linarith))]
  have B₀ : 0 < (2 * t + 1) ^ t := by positivity
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial D₀ (hD.trans (Nat.pow_le_pow_right B₀ (hκ.trans (Nat.le_add_right t 2))))
  let w (x : range n × range n) : ℕ :=
    (if Even x.1.1 then c x.1 else 0) * if Even x.2.1 then 0 else c x.2
  let q (j : Σ x, Fin (w x)) : ℤ[X] := (m : ℤ[X]) * u * X ^ ((j.1.1.1 + j.1.2.1) / 2)
  have e : ∑ j, q j * X * q j = ((m : ℤ[X]) * u) ^ 2 * (E * O) := by
    rw [Fintype.sum_sigma, hE, hO, ← sum_coe_sort (range n), ← sum_coe_sort (range n), sum_mul_sum,
      ← Fintype.sum_prod_type', mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [q, sum_const, card_univ, Fintype.card_fin, w]
    split_ifs with e₁ e₂ e₂
    · simp
    · obtain ⟨i, hi⟩ := e₁.add_odd (Nat.not_even_iff_odd.1 e₂)
      rw [smul_mul_smul_comm, ← pow_add, hi, show (2 * i + 1) / 2 = i by omega, mul_smul_comm]
      congr 1
      ring
    all_goals simp
  refine ⟨_, q ∘ (Fintype.equivFin _).symm, le_trans ?_ (Nat.self_le_factorial _), ?_⟩
  · have s : ∑ k ∈ range n, c k ≤ (2 * t + 1) ^ t :=
      Nat.cast_le (α := ℝ).1 (sc.trans_le (IsMvpolyPolyCardExistsPred10 1 one_pos (by linarith [t.cast_nonneg (α := ℝ)])))
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun x : range n × range n => c x.1 * c x.2) fun x _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [Fintype.sum_prod_type' (f := fun x y : range n => c x * c y), ← sum_mul_sum, sum_coe_sort,
        ← sq]
      exact (Nat.pow_le_pow_left s 2).trans (Nat.pow_le_pow_right B₀ (Nat.le_add_left 2 t))
  · obtain ⟨b, hb⟩ := dvd
    have f : ∑ j, q j * X * q j = ((D * m : ℕ) : ℤ[X]) ^ 2 +
        h.charpoly * ((m : ℤ[X]) ^ 2 * (a * (E * u + D) - u ^ 2 * E * b)) := by
      rw [e]
      push_cast
      linear_combination (m : ℤ[X]) ^ 2 * (E * u + D) * ha - (m : ℤ[X]) ^ 2 * u ^ 2 * E * hb
    have := congrArg (aeval h) f
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_sum, map_pow,
      map_natCast] at this
    simp only [map_mul (aeval h) _ (q _), map_mul (aeval h) (q _), aeval_X] at this
    rw [hm, nsmul_eq_mul, mul_one, Nat.cast_pow, ← this]
    exact Equiv.sum_comp (Fintype.equivFin _).symm fun j => aeval h (q j) * h * aeval h (q j)

end

section
open Polynomial

theorem matrix_le_lem_88 : ∀ (g h t : ℕ) (Λ : AddSubgroup (Fin g → ℂ))
    (W : Matrix (Fin h) (Fin h) ℂ) j Ω, 2 * h ≤ t → MatrixLinearNs2824 Λ W → MatrixLinearNs2484 (matrixMatrixDef_136 W) j →
    CoreArithmeticNs2872 j (-J (Fin h) ℤ) t → CombinatoricsGraphNs90 Λ Ω t.factorial →
      CoreArithmeticNs3030 Ω W (abelianHeightsDef_538 t).factorial := by
  have det_ne_zero_lem_178 := matrix_computable_card_exists_lem
  unfold abelianHeightsDef_538
  generalize abelianHeightsDef_100 = H at det_ne_zero_lem_178 ⊢
  rintro g h t Λ W j' Ω ht ⟨hW, M, Q, h_step_hyp_48642, hQ, hM⟩ p' span ⟨h_step_hyp_61992, N, N₀, h₁, h₂⟩
  obtain ⟨j, p, pr⟩ := matrix_linear_exists_of_matrix_lem_58 h_step_hyp_61992
  obtain ⟨j'', p'', val_fld_4360⟩ := matrix_linear_exists_of_matrix_lem_58 hW
  obtain rfl : j' = j'' := p'.witt_subspace_prop_lem_2 (p'.1.trans p''.1.symm)
  have le : g ≤ h := by simpa [h_step_hyp_48642] using (rank_mul_le_left Q M).trans (rank_le_width Q)
  have card : Fintype.card (Fin g ⊕ Fin g) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have card' : Fintype.card (Fin h ⊕ Fin h) ≤ t := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨A, hA, abelianHeightsDef_64⟩ :=
    MatrixLinearNs2484.matrix_exists_lem_84 p' p (T := N⁻¹ * Q) fun m => matrix_iff_lem_8.1 (h₁ _ (by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u]
    exact hQ _ (matrix_iff_lem_8.2 ⟨m, rfl⟩)))
  obtain ⟨B, hB, h_le_hyp_10052⟩ :=
    MatrixLinearNs2484.matrix_exists_lem_84 p p' (T := M * (t.factorial • N)) fun m => matrix_iff_lem_8.1 (by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hM _).1 (h₂ _ (matrix_iff_lem_8.2 ⟨m, rfl⟩)))
  obtain ⟨r, hr, a, ha, short, free⟩ := pr.artin_galois_exists_lem_144 val_fld_4360 (MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 val_fld_4360 card' span)
    (Nat.factorial_ne_zero _) t.factorial_ne_zero (Nat.mul_le_mul card card') abelianHeightsDef_64 h_le_hyp_10052
      (MatrixLinearNs2484.core_arithmetic_eq_of_matrix_lem_126 p (by
      have c : (t.factorial • (1 : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ)).map ((↑) : ℤ →
        ℂ) = t.factorial • 1 :=
        (map_nsmul (Int.castRingHom ℂ).mapMatrix _ 1).trans (by rw [map_one])
      rw [matrix_linear_eq_of_matrix_lem_536, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, c, ← Matrix.mul_assoc,
        Matrix.mul_assoc N⁻¹,
        ← Matrix.mul_assoc Q, h_step_hyp_48642, Matrix.one_mul, Matrix.mul_smul, nonsing_inv_mul _ u,
          Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]))
  obtain ⟨r', q, hr', hq⟩ := det_ne_zero_lem_178 _ _ _ (computableDef_26 t) (card.trans le_add_self) pr.positive
    (pr.sum_prop_of_matrix_lem_2 val_fld_4360 ha free) (by
      rw [trace_sum, computableDef_26]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => short i).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast le_add_right (Nat.mul_le_mul_right _ hr))
  have mem : ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i ∈ matrixMatrixDef_220 j := matrix_iff_lem_114.1
    (sum_mem fun i _ => tensor_liouville_mem_of_matrix_lem_2 (pr.matrix_linear_mem_lem_506 val_fld_4360 (ha i)) (ha i))
  have pull := pr.sum_eq_of_matrix_lem_298 val_fld_4360.alternating a rfl
  generalize ∑ i, (-J (Fin g) ℤ)⁻¹ * (a i)ᵀ * -J (Fin h) ℤ * a i = s at hq mem pull
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (le_self_add (a := H (computableDef_26 t)) (b := t * t))
  let Φ (x : Fin r' × Fin r) := c • (a x.2 * aeval s (q x.1))
  choose T hT using fun x =>
    p.matrix_eq_lem_2618 p' (a := Φ x) (nsmul_mem (tensor_liouville_mem_of_matrix_lem_2 (ha _)
    (matrix_iff_lem_114.2 (by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem mem i) _))) c)
  refine ⟨r' * r, (Nat.mul_le_mul hr' (hr.trans (Nat.self_le_factorial _))).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)),
    T ∘ finProdFinEquiv.symm, Φ ∘ finProdFinEquiv.symm, fun i => hT _,
    (finProdFinEquiv.symm.sum_comp fun x => (Φ x)ᵀ * J (Fin h) ℤ * Φ x).trans ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Finset.sum_neg_distrib, neg_inj] at pull
  simp only [Φ, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← Finset.smul_sum, pull,
    ← Finset.mul_sum, hq, hc,
    mul_one, smul_smul]
  congr 1
  ring

end

section

theorem MatrixCardStruct10 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (matrixMatrixDef_220 j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
      Fintype.card κ ≤ t →
    Fintype.card G ≤ t → CoreArithmeticNs522 j t.factorial → (∀ s, MatrixLinearNs780 j (E s) t.factorial) →
    (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
    (∀ γ s u (a b : matrixMatrixDef_220 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
      E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
    ∃ (r : ℕ) (y : Fin r → matrixMatrixDef_220 j),
      MatrixLinearNs780 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k))
        (abelianHeightsDef_176 t).factorial := by
  intro κ G _ _ _ _ j α E t hκ hG dual hE tr move
  unfold abelianHeightsDef_176
  classical
  have k₀ := t.factorial_ne_zero
  have G₀ : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  obtain ⟨L, hL⟩ := tensor_liouville_eq_lem_396 (α := α) hE k₀
  obtain ⟨F, adjoint, inner⟩ := sum_exists_lem_64 hE k₀ tr move
  have dim : Module.finrank ℝ (EuclideanSpace ℝ ((G × κ) × G × κ)) ≤ t * t * (t * t) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod]
    gcongr
  have abelian_heights_prop_lem_706 : F.AbelianHeightsNs130 (abelianHeightsDef_196 t) := fun A => by
    obtain ⟨n, n₀, hn⟩ := norm_abs_ne_zero_of_finrank_lem dim MatrixLinearNs50.matrix_linear_eq_lem_202 (by
      positivity) (polynomial_rings_eq_lem_2502 inner hL dual) A
    refine ⟨n, n₀, AddSubgroup.closure_mono (fun b hb => ?_) hn⟩
    refine LE.le.trans (α := ℝ) hb (Nat.cast_le.2 (le_add_right ?_))
    gcongr
  have hε : ∀ s u, (L 1).1 s u = t.factorial • 1 := fun s u => by rw [hL, Pi.one_apply, map_one]
  obtain ⟨r, x, w, hx, hw⟩ :=
    abelian_heights_prop_lem_706.sum_exists_of_finrank_lem_4 (dim.trans (le_add_left le_self_add))
    (mul_ne_zero G₀ k₀) (le_add_left (le_add_left (Nat.mul_le_mul_right _ hG))) (e := L 1)
    (Subtype.ext (Matrix.ext fun s u => by
      rw [Subring.coe_mul, mul_apply, AddSubmonoidClass.coe_nsmul, Matrix.smul_apply]
      simp [hε, mul_assoc]))
  obtain ⟨X, key⟩ := matrix_sum_eq_of_card_lem hE k₀ hε (fun i => adjoint (x i)) hx hw
  exact ⟨r, fun i => (x i).1 1 1, matrix_sum_prop_lem_2 hE (by positivity) key⟩

end

theorem MatrixCardStruct4 : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ MatrixLinearNs726) (χ : G →* MatrixLinearNs726) (E : Matrix κ κ ℤ)
      (t : ℕ),
    Fintype.card κ ≤ t → CoreArithmeticNs522 j t.factorial → MatrixLinearNs780 j E t.factorial →
      MatrixLinearNs512 j ρ χ E →
    (∀ s a, CombinatoricsGraphNs14 j j a → ∃ a', CombinatoricsGraphNs14 j j a' ∧ MatrixLinearNs944 (ρ s) (ρ s) a a') →
    ∃ E', MatrixLinearNs780 j E' (abelianHeightsDef_264 t).factorial ∧ ∀ s,
      MatrixLinearNs1224 (ρ s) (χ s) E' E' := by
  have h := MatrixCardStruct10
  unfold abelianHeightsDef_264
  generalize abelianHeightsDef_176 = H at h ⊢
  intro κ G _ _ _ j ρ χ E t hκ dual matrix_linear_eq_of_mvpoly_poly_lem_274 ⟨conj, keep⟩ lin
  obtain ⟨α, hα⟩ := matrix_eq_lem_1300 lin
  choose F alt pos conj using conj
  have hF s := matrix_linear_iff_lem_462.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (MatrixLinearNs726.discr_finrank_dvd_lem (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : MatrixLinearNs726) = (X.map (↑)).trace := by
      simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul,
      sub_self, mul_zero]
  have adjoint (γ s u) (a b : matrixMatrixDef_220 j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := MatrixLinearNs726.matrix_linear_eq_lem_104 (by
    rw [matrix_linear_eq_of_matrix_lem_366, matrix_linear_eq_of_matrix_lem_366, transpose_map, hα, hα, hF, hF, matrix_linear_eq_of_matrix_lem_1184,
      matrix_linear_eq_of_matrix_lem_1184, ← hF, ← hF,
      ← matrix_linear_eq_of_matrix_lem_888, ← matrix_linear_eq_of_matrix_lem_834, ← transpose_map, ← matrix_linear_eq_of_matrix_lem_366,
        ← matrix_linear_eq_of_matrix_lem_366, e])
  let π : MatrixLinearNs726 →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 :=
    Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := MatrixLinearNs726.matrix_linear_eq_lem_104 (by
    rw [hF, hF, matrix_linear_eq_of_matrix_lem_1184, ← matrix_linear_iff_lem_462.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (matrix_linear_eq_of_mvpoly_poly_lem_274.artin_galois_eq_lem_36 (alt 1) (pos 1) (conj 1)).matrix_linear_eq_of_matrix_zmod_lem_28 t.factorial_ne_zero (trace u)
      (fun a b e => by
        simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by
        decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.polynomial_rings_eq_lem_88 d)
    (by rintro ⟨s⟩; exact (matrix_linear_eq_of_mvpoly_poly_lem_274.artin_galois_eq_lem_36 (alt s) (pos s) (conj s)).polynomial_rings_eq_lem_88 d) (by
      rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => matrix_linear_iff_lem_462.2 ?_⟩
  change (Int.castRingHom MatrixLinearNs726).mapMatrix _ = matrixDef_242 ρ χ γ
    ((Int.castRingHom MatrixLinearNs726).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ =>
    (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → MatrixLinearNs726) =
      matrixDef_242 ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map
        (↑)) := by
    rw [matrix_linear_eq_of_matrix_lem_366, matrix_linear_eq_of_matrix_lem_366, transpose_map, hα, hF, matrix_linear_eq_of_matrix_lem_888,
      matrix_linear_eq_of_matrix_lem_834]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (matrix_linear_eq_of_matrix_lem_1184 ρ χ γ s _).symm).trans (term (γ * s)).symm

end CoreArithmeticNs2522.CoreArithmeticNs120

section

open ExplicitBounds ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs120

open NumberField MatrixLinearNs2430 CoreArithmeticNs2488 Height

def abelianHeightsDef_748 (b n S : ℕ) : ℕ := IsAbelianHeightsNeZeroPred42 b n (abelianHeightsDef_578 b S).factorial
  (abelianHeightsDef_336 b n S (abelianHeightsDef_582 b (abelianHeightsDef_578 b S).factorial))

structure Bounded2 (b n S : ℕ) : Prop where
  abelian_heights_exists_lem_138 : IsDiscrFinrankMatrixLePred b n fun F => ∀ χ, MatrixLinearNs316 χ →
    ∃ P, MatrixLinearNs780 F.complex P (abelianHeightsDef_578 b S).factorial ∧ ∀ s,
      MatrixLinearNs1224 (F.law s) (χ s) P P
  equations : ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K),
    Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    IsArtinGaloisLePred30 b n A → SchemesCurvesNs802 (abelianHeightsDef_748 b n S) (logHeight₁ · ≤ abelianHeightsDef_748 b n S) A
  matrixLinearDef_288 : ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K), 2 ≤ n →
    Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → IsArtinGaloisLePred30 b n A →
      ∃ m, ∃ c : ArtinGaloisNs2698 (schemesCurvesDef_674 A) (abelianHeightsDef_578 b S).factorial m,
        c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (abelianHeightsDef_838 b n S) ∧ c.ArtinGaloisNs138 A
  classes : ∀ g ≤ b, CoreArithmeticNs2442 g (min b n) n (abelianHeightsDef_6 b n S)

def IsAbelianHeightsLePred82 : Prop :=
  ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ b n E, artinGaloisDef_182 e C b ≤ E →
    Bounded2 b n (abelianHeightsDef_378 b n E)

end CoreArithmeticNs2522.CoreArithmeticNs120

end

section

open ExplicitBounds ExplicitBounds.LinearRecurrenceNatNs
namespace CoreArithmeticNs2522.CoreArithmeticNs120

open MatrixLinearNs2430 CoreArithmeticNs2488

attribute [local irreducible] Computable

attribute [local fun_prop] ArtinGaloisNs2628.computable_eq_lem_782 computable_eq_lem_78
    computable_eq_lem_864
  computable_eq_lem_940 computable_eq_lem_726 computable_eq_lem_262 computable_eq_lem_1202

@[fun_prop] theorem computable_eq_lem_736 : Computable abelianHeightsDef_184 :=
  LinearRecurrenceNatNs2.computable_eq_lem_386 (LinearRecurrenceNatNs2.computable_eq_lem_128 computable_eq_lem_1242
    (LinearRecurrenceNatNs2.computable_eq_lem_154 .snd))

@[fun_prop] theorem computable_eq_lem_786 : Computable coreArithmeticDef_1256 := by
  unfold coreArithmeticDef_1256
  fun_prop

@[fun_prop] theorem computable_eq_lem_320 : Computable coreArithmeticDef_1242 := by
  unfold coreArithmeticDef_1242
  fun_prop

@[fun_prop] theorem computable_eq_lem_976 : Computable ArtinGaloisNs2628.IsFinrankNeZeroPred := by
  unfold ArtinGaloisNs2628.IsFinrankNeZeroPred
  fun_prop

@[fun_prop] theorem computable_eq_lem_134 : Computable abelianHeightsDef_206 := by
  unfold abelianHeightsDef_206
  fun_prop

@[fun_prop] theorem computable_eq_lem_84 : Computable abelianHeightsDef_196 := by
  unfold abelianHeightsDef_196
  fun_prop

@[fun_prop] theorem computable_eq_lem_974 : Computable abelianHeightsDef_176 := by
  unfold abelianHeightsDef_176
  fun_prop

@[fun_prop] theorem computable_eq_lem_192 : Computable abelianHeightsDef_100 := by
  unfold abelianHeightsDef_100
  fun_prop

@[fun_prop] theorem computable_eq_lem_214 : Computable abelianHeightsDef_622 := by
  unfold abelianHeightsDef_622
  fun_prop

@[fun_prop] theorem computable_eq_lem_104 : Computable artinGaloisDef_1064 := by
  unfold artinGaloisDef_1064
  fun_prop

@[fun_prop] theorem computable_eq_lem_166 : Computable artinGaloisDef_1252 := by
  unfold artinGaloisDef_1252
  fun_prop

@[fun_prop] theorem computable_eq_lem_1196 : Computable IsFinrankCardExistsPred4 := by
  unfold IsFinrankCardExistsPred4
  fun_prop

@[fun_prop] theorem computable_eq_lem_1094 : Computable abelianHeightsDef_542 := by
  unfold abelianHeightsDef_542
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_eq_lem_954 : Computable fun a => IsDiscrFinrankMatrixExistsPred8 (b a) (S a) := by
  unfold IsDiscrFinrankMatrixExistsPred8
  fun_prop

@[fun_prop] theorem computable_eq_lem_420 : Computable fun a => wittSubspaceDef_174 (b a) (S a) := by
  unfold wittSubspaceDef_174
  fun_prop

@[fun_prop] theorem computable_eq_lem_816 : Computable fun a => abelianHeightsDef_662 (b a) (S a) := by
  unfold abelianHeightsDef_662
  fun_prop

@[fun_prop] theorem computable_eq_lem_834 : Computable fun a => abelianHeightsDef_582 (b a) (S a) := by
  unfold abelianHeightsDef_582
  fun_prop

@[fun_prop] theorem computable_eq_lem_202 :
    Computable fun a => abelianHeightsDef_578 (b a) (S a) := by
  unfold abelianHeightsDef_578 abelianHeightsDef_264
  fun_prop

@[fun_prop] theorem computable_eq_lem_114 (hk : Computable k) :
    Computable fun a => abelianHeightsDef_268 (b a) (S a) (k a) := by
  unfold abelianHeightsDef_268 abelianHeightsDef_538
  fun_prop

@[fun_prop] theorem computable_eq_lem_648 (hk : Computable k) :
    Computable fun a => IsFinrankExistsPred2 (b a) (S a) (k a) := by
  simp only [IsFinrankExistsPred2, ← abelianHeightsDef_184.eq_1]
  fun_prop

@[fun_prop] theorem computable_eq_lem_336 (hk : Computable k) :
    Computable fun a => sumDef_202 (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [sumDef_202, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_eq_lem_64 : Computable fun a => abelianHeightsDef_378 (b a) (n a) (S a) := by
  simp only [abelianHeightsDef_378]
  fun_prop

@[fun_prop] theorem computable_eq_lem_1056 (hk : Computable k) :
    Computable fun a => IsAbelianHeightsNeZeroPred42 (b a) (n a) (k a) (S a) := by
  unfold IsAbelianHeightsNeZeroPred42
  fun_prop

@[fun_prop] theorem computable_eq_lem_1144 (hk : Computable k) :
    Computable fun a => abelianHeightsDef_336 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + abelianHeightsDef_622 B := by
    fun_prop
  have v : Computable fun x : ℕ × ℕ =>
    x.2 + 3 ^ (ArtinGaloisNs2628.towerConst x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by
    fun_prop
  have w : Computable fun a => abelianHeightsDef_268 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [abelianHeightsDef_336] using u.comp (LinearRecurrenceNatNs2.computable_eq_lem_818
    (LinearRecurrenceNatNs2.computable_eq_lem_818 (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_eq_lem_976.comp (LinearRecurrenceNatNs2.computable_eq_lem_818 hb hk))))) w)

theorem computable_eq_lem_1352 : Computable fun a => abelianHeightsDef_748 (b a) (n a) (S a) := by
  unfold abelianHeightsDef_748
  fun_prop

theorem computable_eq_lem_1054 : Computable fun a => abelianHeightsDef_838 (b a) (n a) (S a) := by
  have k := LinearRecurrenceNatNs2.computable_eq_lem_900 (computable_eq_lem_202 hb hS)
  have l := computable_eq_lem_834 hb k
  have B := computable_eq_lem_1144 hb hS hn l
  have D := LinearRecurrenceNatNs2.computable_eq_lem_818 (LinearRecurrenceNatNs2.computable_eq_lem_818
    (computable_eq_lem_1056 hb B hn k)
    (LinearRecurrenceNatNs2.computable_eq_lem_1218 (LinearRecurrenceNatNs2.computable_eq_lem_1218 hn B)
      (LinearRecurrenceNatNs2.computable_eq_lem_1218 (.const 2) (LinearRecurrenceNatNs2.computable_eq_lem_1184 l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [abelianHeightsDef_838] using
    LinearRecurrenceNatNs2.computable_eq_lem_818 (u.comp (LinearRecurrenceNatNs2.computable_eq_lem_1184 (.const 3)
      (LinearRecurrenceNatNs2.computable_eq_lem_1218 D D))) (LinearRecurrenceNatNs2.computable_eq_lem_818
      (LinearRecurrenceNatNs2.computable_eq_lem_818 k D) D)

theorem computable_eq_lem_106 : Computable fun a => abelianHeightsDef_6 (b a) (n a) (S a) := by
  unfold abelianHeightsDef_6
  fun_prop

end CoreArithmeticNs2522.CoreArithmeticNs120

end
