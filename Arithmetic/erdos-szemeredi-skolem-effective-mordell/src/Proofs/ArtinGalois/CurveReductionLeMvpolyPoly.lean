module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisNs118
public import Proofs.ArtinGalois.CurveReductionDegEq80

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K]
  {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem val_le_of_mvpoly_poly_lem_16 (P : CoreArithmeticNs226 k K) (x : K) (q : k[X]) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_of_le_one_of_le ((P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem nat_deg_eq_lem_20 (P : CoreArithmeticNs226 k K) {x : K} (hx : P.1 x = WithZero.exp 1) {q : k[X]}
    (hq : q.Monic) : P.1 (aeval x q) = WithZero.exp (q.natDegree : ℤ) := by
  have hlt : P.1 (aeval x (∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i)) <
      WithZero.exp (q.natDegree : ℤ) := by
    rw [map_sum]
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one]
    refine (mul_le_of_le_one_left' ((P.val_eq_zero_lem_16 _).1 (by rw [P.artin_galois_ne_zero_lem_566]))).trans_lt ?_
    exact WithZero.exp_lt_exp.2 (by have := Finset.mem_range.1 hi; omega)
  conv_lhs => rw [hq.as_sum]
  rw [map_add, Valuation.map_add_eq_of_lt_left] <;>
    rw [map_pow, aeval_X, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  exact hlt

private theorem artin_galois_exists_of_deg_lem_4 {A : CoreArithmeticNs1746 k K} (hA : 2 * (genus k K : ℤ) ≤ A.degree) (Q : CoreArithmeticNs226 k K) :
    ∃ f ∈ matrixDef_200 A, ArtinGaloisNs998 A f Q := by
  have h1 := deg_eq_lem_80 (D := A) (by omega)
  have h2 := deg_eq_lem_80 (D := A - IsConvexMeasureExistsPred2 Q) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at h2
  have hlt : matrixDef_200 (A - IsConvexMeasureExistsPred2 Q) < matrixDef_200 A := Submodule.lt_of_le_of_finrank_lt_finrank
    (artin_galois_le_lem_3462 (sub_le_self _ (by simp))) (by change tensorLiouvilleDef_12 _ < tensorLiouvilleDef_12 _; omega)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  exact ⟨f, hf, matrix_linear_eq_lem_12646 hf hf'⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_lem_844 (D : CoreArithmeticNs1746 k K) (P : CoreArithmeticNs226 k K) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_iff_lem_160 (D : CoreArithmeticNs1746 k K) (P : CoreArithmeticNs226 k K) : D⁺ P = max (D P) 0 := by
  rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem val_iff_lem_4 (P : CoreArithmeticNs226 k K) {f : K} (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.nat_deg_exists_lem f := by
  rw [P.sum_eq_zero_lem_206 hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem ArtinGaloisNs118.factor_zeros_in_closed_ball (h : ArtinGaloisNs118 ξ s π d a) (h_lt_hyp_1032 : η ≠ 0) (hη : η ∈ submoduleDef_316 k ξ w) (i : Fin r)
    (h_step_hyp_30152 : ∀ P : CoreArithmeticNs226 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.nat_deg_exists_lem η + w * submoduleSuppDef k ξ P = 1) {e v : ℕ}
    (core_arithmetic_eq_lem_15176 : 4 * d + 2 ≤ v) {Q : CoreArithmeticNs226 k K} (hQ : Q.nat_deg_exists_lem (aeval ξ π - algebraMap k K (a i)) = e) (he : 0 < e) :
    ∃ T ∈ submoduleDef_316 k ξ v, ∃ D ∈ submoduleDef_316 k ξ (v + e * w), (aeval ξ π - algebraMap k K (a i)) * D = T * η ^ e ∧
      ArtinGaloisNs998 ((v : ℤ) • submoduleSuppDef k ξ) T Q := by
  obtain ⟨h_le_hyp_8702, IsPolyCoeffNatDegLePred6, -, -, -⟩ := h.abs_le_lem_6 (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  have hW := (deg_eq_lem_46 (k := k) h.IsMvpolyPolyExistsPred114).1
  have hg := h.matrix_linear_le_lem_1288
  let E : CoreArithmeticNs1746 k K := (val_iff_lem_160 k τ).mapRange (fun z => max (z - e) 0) (by simp)
  have hE : ∀ P, E P = max (P.nat_deg_exists_lem τ - e) 0 := fun P => by simp [E, supp_eq_lem_4]
  have h_step_hyp_4904 : 0 ≤ E := Finsupp.le_def.2 fun P => by simp [hE]
  have hc : (((8 * genus k K - 8) * d : ℕ) : ℤ) = (8 * (genus k K : ℤ) - 8) * d := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have h_le_hyp_8260 : E.degree ≤ (8 * (genus k K : ℤ) - 8) * d := by
    rw [← hc, ← IsPolyCoeffNatDegLePred6]
    have := ArtinGaloisNs1868.V.MatrixLinearNs398.witt_subspace_le_lem_98 (D := (val_iff_lem_160 k τ)⁺ - E) (Finsupp.le_def.2 fun P => by
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, artin_galois_iff_lem_160, hE, supp_eq_lem_4]
      exact sub_nonneg.2 (max_le_max (by omega) le_rfl))
    rw [map_sub] at this
    omega
  have hv' : (4 * d + 2 : ℤ) ≤ v := by exact_mod_cast core_arithmetic_eq_lem_15176
  have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul_of_nonneg_right hv' (show (0 : ℤ) ≤ 2 * genus k K - 2 by omega)
  obtain ⟨T, hT, h_step_hyp_5246⟩ := artin_galois_exists_of_deg_lem_4 (A := (v : ℤ) • submoduleSuppDef k ξ - E) (by
    rw [map_sub, map_zsmul, hW, smul_eq_mul]
    nlinarith) Q
  have h_le_hyp_1350 : E Q = 0 := by rw [hE, hQ]; simp
  have val_fld_2864 : T ≠ 0 := h_step_hyp_5246.matrix_linear_ne_zero_lem_18
  have hD0 : T * η ^ e / τ ≠ 0 := div_ne_zero (mul_ne_zero val_fld_2864 (pow_ne_zero _ h_lt_hyp_1032)) h_le_hyp_8702
  refine ⟨T, artin_galois_le_lem_3462 (sub_le_self _ h_step_hyp_4904) hT, T * η ^ e / τ, ?_, by field_simp, ?_⟩
  · have val_fld_128 := (artin_galois_iff_lem_798 h_lt_hyp_1032).1 hη
    have hT' := (artin_galois_iff_lem_798 val_fld_2864).1 hT
    refine (artin_galois_iff_lem_798 hD0).2 fun P => ?_
    have h_step_hyp_13450 : P.nat_deg_exists_lem (T * η ^ e / τ) + P.nat_deg_exists_lem τ = P.nat_deg_exists_lem T + e * P.nat_deg_exists_lem η := by
      rw [← P.artin_galois_ne_zero_lem_4 hD0 h_le_hyp_8702, div_mul_cancel₀ _ h_le_hyp_8702, P.artin_galois_ne_zero_lem_4 val_fld_2864 (pow_ne_zero _ h_lt_hyp_1032), ← zpow_natCast,
        P.artin_galois_eq_zero_lem_668]
    have a1 := hT' P
    have a2 := val_fld_128 P
    have a3 := hE P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a1 a2 ⊢
    push_cast
    by_cases hz : P.1 τ < 1
    · have h1 := h_step_hyp_30152 P hz
      have h2 := congrArg ((e : ℤ) * ·) h1
      have h3 : P.nat_deg_exists_lem τ - e ≤ E P := by rw [a3]; exact le_max_left _ _
      linarith
    · have h1 : P.nat_deg_exists_lem τ ≤ 0 := not_lt.1 fun c => hz ((val_iff_lem_4 P h_le_hyp_8702).2 c)
      have h2 : 0 ≤ (e : ℤ) * (P.nat_deg_exists_lem η + w * submoduleSuppDef k ξ P) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ E P := by rw [a3]; exact le_max_right _ _
      linarith
  · unfold ArtinGaloisNs998 at h_step_hyp_5246 ⊢
    rw [h_step_hyp_5246, Finsupp.sub_apply, h_le_hyp_1350, sub_zero]

theorem ArtinGaloisNs118.coeff_sum_eq_zero_of_nat_deg_lem_2 (h : ArtinGaloisNs118 ξ s π d a) (h_lt_hyp_1032 : η ≠ 0) (i : Fin r)
    (h_step_hyp_30152 : ∀ P : CoreArithmeticNs226 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.nat_deg_exists_lem η + w * submoduleSuppDef k ξ P = 1) {c M : ℕ}
    (hc : c = (8 * genus k K - 8) * d) {v b : Fin c → ℕ} {T D : Fin c → K} (hT : ∀ e, T e ∈ submoduleDef_316 k ξ (v e))
    (hD : ∀ e, D e ∈ submoduleDef_316 k ξ (v e + (e.val + 1) * w))
    (hfac : ∀ e, (aeval ξ π - algebraMap k K (a i)) * D e = T e * η ^ (e.val + 1))
    (hex : ∀ (e : Fin c) (Q : CoreArithmeticNs226 k K), Q.nat_deg_exists_lem (aeval ξ π - algebraMap k K (a i)) = e.val + 1 →
      ArtinGaloisNs998 ((v e : ℤ) • submoduleSuppDef k ξ) (T e) Q)
    (hb : ∀ e, 4 * d + 4 ≤ b e) (hM : ∀ e, b e + v e + (v e + (e.val + 1) * w) = 4 * M) :
    ∃ α ∈ submoduleDef_316 k ξ (4 * M), ∃ β : Fin c → K, (∀ e, β e ∈ submoduleDef_316 k ξ (b e)) ∧
      s ^ M = (aeval ξ π - algebraMap k K (a i)) * α + ∑ e, β e * (T e * D e) := by
  classical
  obtain ⟨h_le_hyp_8702, IsPolyCoeffNatDegLePred6, hle, hfin, -⟩ := h.abs_le_lem_6 (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  set W := submoduleSuppDef k ξ with h_eq_hyp_5796
  have hW := (deg_eq_lem_46 (k := k) h.IsMvpolyPolyExistsPred114).1
  have hg := h.matrix_linear_le_lem_1288
  have hs0 := h.ne_zero
  have hq : (π - C (a i)).Monic := h.monic.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]; exact_mod_cast h.pos))
  have h_step_hyp_35594 : aeval ξ (π - C (a i)) = τ := by rw [map_sub, aeval_C]
  have h_step_hyp_9328 : (π - C (a i)).natDegree = d := by rw [natDegree_sub_C, h.natDegree_eq]
  have h_step_hyp_59630 : ∀ P : CoreArithmeticNs226 k K, P.nat_deg_exists_lem ξ = -1 → P.nat_deg_exists_lem τ = -d := fun P hP => by
    have h_ne_zero_hyp_416 : ξ ≠ 0 := by rintro rfl; simp [CoreArithmeticNs226.nat_deg_exists_lem] at hP
    have := nat_deg_eq_lem_20 P (x := ξ) (by rw [P.sum_eq_zero_lem_206 h_ne_zero_hyp_416, hP, neg_neg]) hq
    rw [h_step_hyp_35594, h_step_hyp_9328] at this
    exact matrix_linear_eq_lem_5016 this
  have hreg : ∀ P : CoreArithmeticNs226 k K, 0 ≤ P.nat_deg_exists_lem ξ → 0 ≤ P.nat_deg_exists_lem τ := fun P hP => by
    have := val_le_of_mvpoly_poly_lem_16 P ξ (π - C (a i))
    rw [h_step_hyp_35594, max_eq_left ((P.val_eq_zero_lem_16 _).1 hP), one_pow] at this
    exact (P.val_eq_zero_lem_16 _).2 this
  have hsP : ∀ P : CoreArithmeticNs226 k K, P.nat_deg_exists_lem s + 4 * W P = max (-P.nat_deg_exists_lem ξ) 0 := fun P => by
    have := congrArg (fun D : CoreArithmeticNs1746 k K => D P) h.combinatorics_graph_eq_lem_4602
    simp only [artin_galois_eq_lem_844, Finsupp.add_apply, Finsupp.smul_apply, supp_eq_lem_4, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have h_step_hyp_7810 : ∀ n : ℕ, s ^ n ∈ matrixDef_200 (((4 * n : ℕ) : ℤ) • W) := fun n =>
    (artin_galois_iff_lem_798 (pow_ne_zero _ hs0)).2 fun P => by
      rw [← zpow_natCast, P.artin_galois_eq_zero_lem_668, Finsupp.smul_apply, smul_eq_mul]
      have h1 : -(4 * W P) ≤ P.nat_deg_exists_lem s := by have := hsP P; have := le_max_right (-P.nat_deg_exists_lem ξ) 0; linarith
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
      push_cast; linarith
  set U := τ * s ^ d with h_step_hyp_7584
  have h_le_hyp_6554 : U ≠ 0 := mul_ne_zero h_le_hyp_8702 (pow_ne_zero _ hs0)
  have h_le_hyp_9500 : ∀ P : CoreArithmeticNs226 k K, 0 ≤ P.nat_deg_exists_lem U + 4 * d * W P ∧ (P.nat_deg_exists_lem τ ≤ 0 → P.nat_deg_exists_lem U + 4 * d * W P = 0) := by
    intro P
    have e1 : P.nat_deg_exists_lem U = P.nat_deg_exists_lem τ + d * P.nat_deg_exists_lem s := by
      rw [h_step_hyp_7584, P.artin_galois_ne_zero_lem_4 h_le_hyp_8702 (pow_ne_zero _ hs0), ← zpow_natCast, P.artin_galois_eq_zero_lem_668]
    have e2 := hsP P
    rcases (h.discr_log_prime_le_lem P).eq_or_lt with h1 | h1
    · have matrix_linear_eq_lem_9940 := h_step_hyp_59630 P h1.symm
      have matrix_linear_eq_lem_662 : P.nat_deg_exists_lem s + 4 * W P = 1 := by rw [e2, ← h1]; norm_num
      have matrix_linear_eq_lem_8308 : P.nat_deg_exists_lem U + 4 * d * W P = 0 := by linear_combination e1 + matrix_linear_eq_lem_9940 + (d : ℤ) * matrix_linear_eq_lem_662
      exact ⟨matrix_linear_eq_lem_8308.ge, fun _ => matrix_linear_eq_lem_8308⟩
    · have matrix_linear_eq_lem_9940 := hreg P (by omega)
      have matrix_linear_eq_lem_662 : P.nat_deg_exists_lem s + 4 * W P = 0 := by rw [e2]; exact max_eq_right (by omega)
      have matrix_linear_eq_lem_8308 : P.nat_deg_exists_lem U + 4 * d * W P = P.nat_deg_exists_lem τ := by linear_combination e1 + (d : ℤ) * matrix_linear_eq_lem_662
      exact ⟨by rw [matrix_linear_eq_lem_8308]; exact matrix_linear_eq_lem_9940, fun h' => by rw [matrix_linear_eq_lem_8308]; omega⟩
  have h_mem_hyp_2680 : U ∈ matrixDef_200 (((4 * d : ℕ) : ℤ) • W) := (artin_galois_iff_lem_798 h_le_hyp_6554).2 fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith [(h_le_hyp_9500 P).1]
  let J : Fin c → ℤ := fun e => b e - 4 * d - 2
  let polynomial_rings_eq_lem_2610 : ℤ := 4 * M - 4 * d - 2
  have matrix_eq_zero_lem_168 : ∀ e, ((v e : ℕ) : ℤ) • W + ((v e + (e.val + 1) * w : ℕ) : ℤ) • W + J e • W = polynomial_rings_eq_lem_2610 • W := by
    intro e
    rw [← add_smul, ← add_smul]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℤ) (hM e)
    push_cast at this ⊢
    simp only [J, polynomial_rings_eq_lem_2610]
    linarith
  let φ : ((e : Fin c) → matrixDef_200 (J e • W)) →ₗ[k] K :=
    ∑ e, (LinearMap.mulLeft k (T e * D e)).comp ((matrixDef_200 (J e • W)).subtype.comp (LinearMap.proj e))
  have hφ : ∀ u, φ u = ∑ e, T e * D e * u e := fun u => by simp [φ, mul_assoc]
  have h_le_hyp_7974 : LinearMap.range φ ≤ matrixDef_200 (polynomial_rings_eq_lem_2610 • W) := by
    rintro _ ⟨u, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun e _ => matrix_eq_zero_lem_168 e ▸ artin_galois_mem_lem_690 (artin_galois_mem_lem_690 (hT e) (hD e)) (u e).2
  have hS : {P : CoreArithmeticNs226 k K | P.1 τ < 1}.Finite := Set.finite_coe_iff.1 hfin
  have hnot : ∀ Q ∈ hS.toFinset, ¬LinearMap.range φ ≤ matrixDef_200 (polynomial_rings_eq_lem_2610 • W - IsConvexMeasureExistsPred2 Q) := by
    intro Q hQ hle'
    rw [Set.Finite.mem_toFinset] at hQ
    have hn := (val_iff_lem_4 Q h_le_hyp_8702).1 hQ
    have hnc : Q.nat_deg_exists_lem τ ≤ c := by rw [hc]; exact hle Q
    let e0 : Fin c := ⟨(Q.nat_deg_exists_lem τ - 1).toNat, by omega⟩
    have he0 : Q.nat_deg_exists_lem τ = e0.val + 1 := by simp only [e0]; omega
    have h_step_hyp_5246 := hex e0 Q he0
    have val_fld_2864 := h_step_hyp_5246.matrix_linear_ne_zero_lem_18
    have hD0 : D e0 ≠ 0 := fun h0 => by
      have := hfac e0
      rw [h0, mul_zero] at this
      exact mul_ne_zero val_fld_2864 (pow_ne_zero _ h_lt_hyp_1032) this.symm
    have h_submodule_eq_hyp_14 : ArtinGaloisNs998 (((v e0 + (e0.val + 1) * w : ℕ) : ℤ) • W) (D e0) Q := (artin_galois_iff_lem_682 hD0).2 (by
      have e1 := congrArg Q.nat_deg_exists_lem (hfac e0)
      rw [Q.artin_galois_ne_zero_lem_4 h_le_hyp_8702 hD0, Q.artin_galois_ne_zero_lem_4 val_fld_2864 (pow_ne_zero _ h_lt_hyp_1032), ← zpow_natCast, Q.artin_galois_eq_zero_lem_668] at e1
      have e2 := (artin_galois_iff_lem_682 val_fld_2864).1 h_step_hyp_5246
      have matrix_linear_eq_lem_9940 := h_step_hyp_30152 Q hQ
      simp only [Finsupp.smul_apply, smul_eq_mul] at e2 ⊢
      push_cast at e1 ⊢
      linear_combination e1 - he0 + e2 + ((e0.val : ℤ) + 1) * matrix_linear_eq_lem_9940)
    have hJ2 : 2 ≤ J e0 := by simp only [J]; have := hb e0; omega
    obtain ⟨u0, hu0, h_step_hyp_44506⟩ := artin_galois_exists_of_deg_lem_4 (A := J e0 • W) (by
      rw [map_zsmul, hW, smul_eq_mul]
      nlinarith) Q
    have hx : T e0 * D e0 * u0 ∈ LinearMap.range φ :=
      ⟨Pi.single e0 ⟨u0, hu0⟩, by
        rw [hφ, Finset.sum_eq_single e0 (fun e _ he => by simp [Pi.single_eq_of_ne he]) (by simp),
          Pi.single_eq_same]⟩
    have hxQ := (h_step_hyp_5246.mul h_submodule_eq_hyp_14).mul h_step_hyp_44506
    rw [matrix_eq_zero_lem_168 e0] at hxQ
    exact matrix_linear_prop_lem_816 hxQ (hle' hx)
  obtain ⟨V, hV, h_step_hyp_59904⟩ := matrix_linear_exists_of_submodule_lem_20 h_le_hyp_7974 hS.toFinset hnot
  obtain ⟨P₀, hP₀⟩ : ∃ P : CoreArithmeticNs226 k K, P.1 τ < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h0 : (val_iff_lem_160 k τ)⁺ = 0 := Finsupp.ext fun P => by
      rw [artin_galois_iff_lem_160, Finsupp.zero_apply, supp_eq_lem_4]
      exact max_eq_right (not_lt.1 fun c => (not_lt.2 (hno P)) ((val_iff_lem_4 P h_le_hyp_8702).2 c))
    rw [h0, map_zero] at IsPolyCoeffNatDegLePred6
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) h.pos).ne') IsPolyCoeffNatDegLePred6.symm
  have hV0 : V ≠ 0 := ArtinGaloisNs998.matrix_linear_ne_zero_lem_18 (A := polynomial_rings_eq_lem_2610 • W) (P := P₀)
    (h_step_hyp_59904 P₀ (by rw [Set.Finite.mem_toFinset]; exact hP₀))
  have h_supp_mem_hyp_54 : ∀ P, ArtinGaloisNs998 (((4 * d : ℕ) : ℤ) • W) U P ∨ ArtinGaloisNs998 (polynomial_rings_eq_lem_2610 • W) V P := fun P => by
    by_cases hz : P.1 τ < 1
    · exact .inr (h_step_hyp_59904 P (by rw [Set.Finite.mem_toFinset]; exact hz))
    · refine .inl ((artin_galois_iff_lem_682 h_le_hyp_6554).2 ?_)
      have := (h_le_hyp_9500 P).2 (not_lt.1 fun c => hz ((val_iff_lem_4 P h_le_hyp_8702).2 c))
      rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith
  have hsup := artin_galois_eq_of_deg_lem_14 (D := ((4 * M : ℕ) : ℤ) • W) h_mem_hyp_2680 (h_le_hyp_7974 hV) h_le_hyp_6554 hV0 h_supp_mem_hyp_54 (by
    rw [← sub_smul, ← sub_smul, map_zsmul, hW, smul_eq_mul]
    have : ((4 * M : ℕ) : ℤ) - ((4 * d : ℕ) : ℤ) - polynomial_rings_eq_lem_2610 = 2 := by simp only [polynomial_rings_eq_lem_2610]; push_cast; ring
    rw [this]; omega)
  have h_step_hyp_40234 : s ^ M ∈ matrixDef_200 (((4 * M : ℕ) : ℤ) • W) := h_step_hyp_7810 M
  rw [hsup] at h_step_hyp_40234
  obtain ⟨y, ⟨al, matrix_linear_ne_zero_lem_686, rfl⟩, z, ⟨be, hbe, rfl⟩, hyz⟩ := Submodule.mem_sup.1 h_step_hyp_40234
  obtain ⟨u, rfl⟩ := hV
  refine ⟨s ^ d * al, ?_, fun e => u e * be, fun e => ?_, ?_⟩
  · have := artin_galois_mem_lem_690 (h_step_hyp_7810 d) matrix_linear_ne_zero_lem_686
    rwa [add_sub_cancel] at this
  · have := artin_galois_mem_lem_690 (u e).2 hbe
    refine artin_galois_le_lem_3462 (le_of_eq ?_) this
    rw [← sub_smul, ← add_smul]
    congr 1
    simp only [J, polynomial_rings_eq_lem_2610]; push_cast; ring
  · rw [← hyz, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hφ, Finset.sum_mul, h_step_hyp_7584, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

end Arithmetic2.CurveReduction
