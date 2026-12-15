module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.ArtinGalois.ArtinGaloisNs430ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 MvPolynomial

private theorem sum_mem_lem_590 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  simp

private theorem sum_eq_zero_lem_76 (matrix_linear_eq_lem_5150 : SumStruct56) (Y : ComplexAnalyticNs64) (d : Derivation ℚ Y.K Y.K)
    (hκ : ∀ x ∈ Y.κ, d x = 0) (hT : ∀ i, d (Y.T i) = 0) : d = 0 := by
  rw [matrix_linear_eq_lem_5150 Y.K Y.κ Y.s Y.T Y.D Y.basis ⟨Y.vertical, Y.dual⟩ d hκ]
  simp [hT]

private theorem artin_galois_prop_lem_2226 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize (g + 1) y x := by
  obtain ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6, hsum⟩, hx⟩ := h
  exact ⟨H, hH, ⟨IsPolyCoeffNatDegLePred6.trans (Nat.le_succ g),
    hsum.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g))⟩, hx⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    AlgOfSize (g + 1) y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    omega
  · simp [support_X, Nat.one_le_two_pow]

open Classical in
private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    AlgOfSize (g + 1) y (1 : K) := by
  have coeff_ne_zero_of_val_lem : (Finsupp.single (none : Option τ) 1) ≠ 0 := by simp
  have hsupp : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆
      ({Finsupp.single none 1, 0} : Finset (Option τ →₀ ℕ)) := by
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hm
    rw [coeff_sub, coeff_X, coeff_one, ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), sub_zero]
  refine ⟨X none - 1, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have h0 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at h0
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · refine (Finset.sum_le_sum_of_subset hsupp).trans ?_
    have h2 : 1 + 1 ≤ 2 ^ (g + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (g + 1))
    rw [Finset.sum_pair coeff_ne_zero_of_val_lem]
    simpa [coeff_sub, coeff_X, coeff_one, coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm] using h2

private theorem combinatorics_graph_exists_lem {K : Type} [Field K] {r s : ℕ} (M : Matrix (Fin r) (Fin s) K)
    (hM : LinearIndependent K M) : ∃ N : Matrix (Fin s) (Fin r) K, M * N = 1 := by
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hM).trans (Fintype.card_fin r)
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  have hx : ∀ a : Fin r, ∃ x : Fin s → K, Matrix.mulVec M x = Pi.single a 1 := by
    intro a
    obtain ⟨x, hx⟩ : Pi.single a 1 ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    exact ⟨x, by simpa using hx⟩
  choose x hx using hx
  refine ⟨Matrix.of fun i a => x a i, ?_⟩
  ext b a
  have hb := congrFun (hx a) b
  simp only [Matrix.mulVec, dotProduct] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem polynomial_rings_eq_zero_of_sum_lem_2 {K L : Type} [Field K] [Field L] (j : K →+* L) {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) K) (hM : LinearIndependent K M) (α : Fin r → L)
    (h : ∀ i, ∑ a, α a * j (M a i) = 0) : α = 0 := by
  obtain ⟨N, hN⟩ := combinatorics_graph_exists_lem M hM
  have h1 : M.map j * N.map j = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero j) (map_one j)]
  have h0 : Matrix.vecMul α (M.map j) = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct] using h i
  calc α = Matrix.vecMul α (M.map j * N.map j) := by rw [h1, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

private theorem lin_indep_eq_of_matrix_det_lem (matrix_linear_eq_lem_5150 : SumStruct56) (X : ComplexAnalyticNs64) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (core_arithmetic_eq_lem_15176 : LinearIndependent X.K v) :
    LinearIndependent X.K (fun a i => v a (X.T i)) := by
  rw [Fintype.linearIndependent_iff] at core_arithmetic_eq_lem_15176 ⊢
  intro β hβ
  apply core_arithmetic_eq_lem_15176 β
  apply sum_eq_zero_lem_76 matrix_linear_eq_lem_5150 X
  · intro x hx
    simp [hκ _ x hx]
  · intro i
    have hi := congrFun hβ i
    simpa using hi

private theorem sum_eq_lem_560 {X X' : ComplexAnalyticNs64} (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X') {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hT : ∀ i, u (ε.j (X.T i)) = ∑ a, c a * ε.j (v a (X.T i))) (x : X.K) :
    u (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  let d : X.K →+ X'.K :=
    { toFun := fun x => u (ε.j x) - ∑ a, c a * ε.j (v a x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring }
  have hδ : ∀ x y, ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * ∑ a, c a * ε.j (v a y) + ε.j y * ∑ a, c a * ε.j (v a x) := by
    intro x y
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have hd : ∀ x y, d (x * y) = ε.j x * d y + ε.j y * d x := by
    intro x y
    show u (ε.j (x * y)) - ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * (u (ε.j y) - ∑ a, c a * ε.j (v a y)) + ε.j y * (u (ε.j x) - ∑ a, c a * ε.j (v a x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ]
    ring
  have h_le_hyp_12952 : ∀ x ∈ X.κ, d x = 0 := by
    intro x hx
    show u (ε.j x) - ∑ a, c a * ε.j (v a x) = 0
    simp [hu _ (ε.const x hx), hκ _ x hx]
  have h_step_hyp_60940 : ∀ i, d (X.T i) = 0 := by
    intro i
    show u (ε.j (X.T i)) - ∑ a, c a * ε.j (v a (X.T i)) = 0
    rw [hT, sub_self]
  exact sub_eq_zero.mp (Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.ArtinGaloisNs430.artin_galois_eq_zero_lem_698 ε.j X.κ X.T X.basis hd h_le_hyp_12952 h_step_hyp_60940 x)

private abbrev MatrixLinearStruct266 {X X' : ComplexAnalyticNs64} (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X') : Type :=
  {k : Fin X'.s // ∀ i, ε.e i ≠ k}

private def lift {X X' : ComplexAnalyticNs64} (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ MatrixLinearStruct266 ε → Derivation ℚ X'.K X'.K
  | .inl a => ∑ i : Fin X.s, ε.j (v a (X.T i)) • X'.D (ε.e i)
  | .inr k => X'.D k.1

section Lift
variable {X X' : ComplexAnalyticNs64} (ε : ComplexAnalyticNs64.ArtinGaloisDefsNs X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)

private theorem abs_eq_zero_lem_30 (b : Fin r ⊕ MatrixLinearStruct266 ε) (y : X'.K) (hy : y ∈ X'.κ) : lift ε v b y = 0 := by
  rcases b with a | k
  · simp only [lift]
    rw [sum_mem_lem_590]
    simp [X'.vertical _ y hy]
  · exact X'.vertical _ y hy

private theorem matrix_linear_eq_lem_2276 (a : Fin r) (i : Fin X.s) :
    lift ε v (.inl a) (X'.T (ε.e i)) = ε.j (v a (X.T i)) := by
  simp only [lift]
  rw [sum_mem_lem_590]
  simp [X'.dual, ε.e.injective.eq_iff]

private theorem matrix_linear_eq_zero_lem_1216 (a : Fin r) (k : MatrixLinearStruct266 ε) : lift ε v (.inl a) (X'.T k.1) = 0 := by
  simp only [lift]
  rw [sum_mem_lem_590]
  exact Finset.sum_eq_zero fun i _ => by rw [X'.dual, ite_eq_right (k.2 i), mul_zero]

private theorem matrix_linear_eq_lem_10324 (k : MatrixLinearStruct266 ε) (l : Fin X'.s) :
    lift ε v (.inr k) (X'.T l) = if k.1 = l then 1 else 0 :=
  X'.dual _ _

private theorem matrix_linear_eq_zero_lem_1046 (k : MatrixLinearStruct266 ε) (i : Fin X.s) : lift ε v (.inr k) (X'.T (ε.e i)) = 0 := by
  rw [matrix_linear_eq_lem_10324, ite_eq_right (Ne.symm (k.2 i))]

private theorem matrix_linear_eq_lem_1624 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (a : Fin r) (x : X.K) :
    lift ε v (.inl a) (ε.j x) = ε.j (v a x) := by
  have h := sum_eq_lem_560 ε v hκ (lift ε v (.inl a)) (abs_eq_zero_lem_30 ε v _) (fun a' => if a' = a then 1 else 0)
    (fun i => by
      rw [← ε.coord, matrix_linear_eq_lem_2276]
      simp) x
  simpa using h

private theorem matrix_linear_eq_zero_lem_1498 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (k : MatrixLinearStruct266 ε) (x : X.K) :
    lift ε v (.inr k) (ε.j x) = 0 := by
  have h := sum_eq_lem_560 ε v hκ (lift ε v (.inr k)) (abs_eq_zero_lem_30 ε v _) 0
    (fun i => by
      rw [← ε.coord, matrix_linear_eq_zero_lem_1046]
      simp) x
  simpa using h

private theorem lin_indep_prop_lem_82 (matrix_linear_eq_lem_5150 : SumStruct56) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (core_arithmetic_eq_lem_15176 : LinearIndependent X.K v) : LinearIndependent X'.K (lift ε v) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have zmodDef_48 : ∀ l, ∑ a, β (.inl a) * lift ε v (.inl a) (X'.T l) +
      ∑ k : MatrixLinearStruct266 ε, β (.inr k) * lift ε v (.inr k) (X'.T l) = 0 := by
    intro l
    have h := congrArg (fun d : Derivation ℚ X'.K X'.K => d (X'.T l)) hβ
    simp only [Fintype.sum_sum_type] at h
    simpa using h
  have hnew : ∀ k : MatrixLinearStruct266 ε, β (.inr k) = 0 := by
    intro k
    have h := zmodDef_48 k.1
    simp only [matrix_linear_eq_zero_lem_1216, mul_zero, Finset.sum_const_zero, zero_add, matrix_linear_eq_lem_10324] at h
    rwa [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one] at h
  have tensorLiouvilleDef_128 : (fun a => β (.inl a)) = 0 := by
    refine polynomial_rings_eq_zero_of_sum_lem_2 ε.j _ (lin_indep_eq_of_matrix_det_lem matrix_linear_eq_lem_5150 X v hκ core_arithmetic_eq_lem_15176) _ fun i => ?_
    have h := zmodDef_48 (ε.e i)
    simpa only [matrix_linear_eq_lem_2276, matrix_linear_eq_zero_lem_1046, mul_zero, Finset.sum_const_zero, add_zero] using h
  rintro (a | k)
  · exact congrFun tensorLiouvilleDef_128 a
  · exact hnew k

private theorem matrix_linear_eq_of_sum_lem_20 (matrix_linear_eq_lem_5150 : SumStruct56) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hc : ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    ∑ b : Fin r ⊕ MatrixLinearStruct266 ε, Sum.elim c (fun k : MatrixLinearStruct266 ε => u (X'.T k.1)) b • lift ε v b = u := by
  rw [← sub_eq_zero]
  apply sum_eq_zero_lem_76 matrix_linear_eq_lem_5150 X'
  · intro y hy
    rw [Derivation.sub_apply, sum_mem_lem_590]
    simp [abs_eq_zero_lem_30 ε v _ y hy, hu y hy]
  · intro l
    rw [Derivation.sub_apply, sum_mem_lem_590, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hl : ∃ i, ε.e i = l
    · obtain ⟨i, rfl⟩ := hl
      simp only [matrix_linear_eq_lem_2276, matrix_linear_eq_zero_lem_1046, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ε.coord, hc, sub_self]
    · simp only [not_exists] at hl
      let k : MatrixLinearStruct266 ε := ⟨l, hl⟩
      have h0 : ∀ a, lift ε v (.inl a) (X'.T l) = 0 := fun a => matrix_linear_eq_zero_lem_1216 ε v a k
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, matrix_linear_eq_lem_10324]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by
        rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one]
      exact sub_self _

private theorem matrix_linear_prop_lem_1688 (matrix_linear_eq_lem_5150 : SumStruct56) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) {r' : ℕ}
    (σ : Fin r' ≃ Fin r ⊕ MatrixLinearStruct266 ε) : IsMatrixLinearPropPred90 ε v (lift ε v ∘ σ) := by
  intro u
  rw [σ.surjective.range_comp, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨fun y hy => ?_, fun a => β (.inl a), fun x => ?_⟩
    · rw [sum_mem_lem_590]
      simp [abs_eq_zero_lem_30 ε v _ y hy]
    · rw [sum_mem_lem_590, Fintype.sum_sum_type]
      simp [matrix_linear_eq_lem_1624 ε v hκ, matrix_linear_eq_zero_lem_1498 ε v hκ]
  · rintro ⟨hu, c, hc⟩
    exact ⟨_, matrix_linear_eq_of_sum_lem_20 ε v matrix_linear_eq_lem_5150 u hu c hc⟩

private theorem sum_eq_of_submodule_lem_24 (core_arithmetic_eq_lem_15176 : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v))
    (u h : Derivation ℚ X'.K X'.K)
    (hu' : (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x))
    (hh' : (∀ x ∈ X'.κ, h x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, h (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    (∀ x ∈ X'.κ, ⁅u, h⁆ x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, ⁅u, h⁆ (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  obtain ⟨hu, matrix_linear_eq_lem_2250, hcu⟩ := hu'
  obtain ⟨hh, ch, hch⟩ := hh'
  have hK : ∀ a b, ∃ k : Fin r → X.K, ∀ x, ⁅v a, v b⁆ x = ∑ e, k e * v e x := by
    intro a b
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).mp (core_arithmetic_eq_lem_15176 a b)
    refine ⟨k, fun x => ?_⟩
    rw [← hk]
    simp
  choose K hK using hK
  refine ⟨fun x hx => by simp [Derivation.commutator_apply, hu x hx, hh x hx],
    fun e => u (ch e) - h (matrix_linear_eq_lem_2250 e) + ∑ a, ∑ b, ch a * matrix_linear_eq_lem_2250 b * ε.j (K b a e), fun x => ?_⟩
  have hQ : ∀ a b, ε.j (v b (v a x)) - ε.j (v a (v b x)) = ∑ e, ε.j (K b a e) * ε.j (v e x) := by
    intro a b
    rw [← map_sub, ← Derivation.commutator_apply, hK b a x, map_sum]
    simp only [map_mul]
  have hU : u (h (ε.j x)) = ∑ a, ch a * ∑ b, matrix_linear_eq_lem_2250 b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * u (ch a) := by
    rw [hch x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcu]
  have hH : h (u (ε.j x)) = ∑ a, matrix_linear_eq_lem_2250 a * ∑ b, ch b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * h (matrix_linear_eq_lem_2250 a) := by
    rw [hcu x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hch]
  have h_eq_hyp_6100 : ∑ e, (u (ch e) - h (matrix_linear_eq_lem_2250 e)) * ε.j (v e x) =
      ∑ a, ε.j (v a x) * u (ch a) - ∑ a, ε.j (v a x) * h (matrix_linear_eq_lem_2250 a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_mem_hyp_2252 : ∑ e, (∑ a, ∑ b, ch a * matrix_linear_eq_lem_2250 b * ε.j (K b a e)) * ε.j (v e x) =
      ∑ a, ∑ b, ch a * matrix_linear_eq_lem_2250 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) := by
    simp_rw [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hsplit : ∑ a, ∑ b, ch a * matrix_linear_eq_lem_2250 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) =
      ∑ a, ch a * ∑ b, matrix_linear_eq_lem_2250 b * ε.j (v b (v a x)) - ∑ a, matrix_linear_eq_lem_2250 a * ∑ b, ch b * ε.j (v b (v a x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Derivation.commutator_apply, hU, hH]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h_eq_hyp_6100, h_mem_hyp_2252, hsplit]
  ring

end Lift

theorem matrix_linear_eq_lem_11500 : MatrixLinearBracketNs := by
  intro matrix_linear_eq_lem_5150 _ X X' ε r g v core_arithmetic_eq_lem_15176
  let σ := (Fintype.equivFin (Fin r ⊕ MatrixLinearStruct266 ε)).symm
  have hP := matrix_linear_prop_lem_1688 ε v matrix_linear_eq_lem_5150 core_arithmetic_eq_lem_15176.1 σ
  refine ⟨_, lift ε v ∘ σ, ⟨fun b y hy => abs_eq_zero_lem_30 ε v _ y hy,
    (lin_indep_prop_lem_82 ε v matrix_linear_eq_lem_5150 core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1).comp σ σ.injective, fun b l => ?_⟩, hP, fun c => ?_,
    fun hinv u hu h hh => ?_⟩
  · change AlgOfSize (g + 1) X'.y (lift ε v (σ b) (X'.T l))
    generalize σ b = c
    rcases c with a | k
    · by_cases hl : ∃ i, ε.e i = l
      · obtain ⟨i, rfl⟩ := hl
        rw [matrix_linear_eq_lem_2276]
        exact artin_galois_prop_lem_2226 (ε.size g _ (core_arithmetic_eq_lem_15176.2.2 a i))
      · simp only [not_exists] at hl
        rw [matrix_linear_eq_zero_lem_1216 ε v a ⟨l, hl⟩]
        exact matrix_linear_le_lem_1434 _ g
    · rw [matrix_linear_eq_lem_10324]
      split_ifs
      · exact polynomial_rings_prop_lem_778 _ g
      · exact matrix_linear_le_lem_1434 _ g
  · refine ⟨∑ a, c a • lift ε v (.inl a), (hP _).mpr ⟨fun y hy => ?_, c, fun x => ?_⟩, fun x => ?_⟩ <;>
      rw [sum_mem_lem_590]
    · simp [abs_eq_zero_lem_30 ε v _ y hy]
    · simp [matrix_linear_eq_lem_1624 ε v core_arithmetic_eq_lem_15176.1]
    · simp [matrix_linear_eq_lem_1624 ε v core_arithmetic_eq_lem_15176.1]
  · exact (hP _).mpr (sum_eq_of_submodule_lem_24 ε v hinv.2 u h ((hP u).mp hu) ((hP h).mp hh))

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
