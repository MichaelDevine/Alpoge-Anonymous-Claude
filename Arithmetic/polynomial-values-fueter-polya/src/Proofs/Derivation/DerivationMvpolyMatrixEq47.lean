module
public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.aux_sym_6479.AuxNs370 MvPolynomial

private theorem sum_eq_lem_245 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  simp

private theorem eq_zero_of_derivation_lem_36 (aux_sym_4200 : intermediateFieldDerivationSumDef_2) (Y : AuxStruct121) (d : Derivation ℚ Y.K Y.K)
    (hκ : ∀ x ∈ Y.κ, d x = 0) (hT : ∀ i, d (Y.T i) = 0) : d = 0 := by
  rw [aux_sym_4200 Y.K Y.κ Y.s Y.T Y.D Y.basis ⟨Y.vertical, Y.dual⟩ d hκ]
  simp [hT]

private theorem aux_lem_23838 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (h : aux_sym_9536 g y x) : aux_sym_9536 (g + 1) y x := by
  obtain ⟨H, hH, ⟨aux_sym_8921, hsum⟩, hx⟩ := h
  exact ⟨H, hH, ⟨aux_sym_8921.trans (Nat.le_succ g),
    hsum.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g))⟩, hx⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    aux_sym_9536 (g + 1) y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    omega
  · simp [support_X, Nat.one_le_two_pow]

open Classical in
private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    aux_sym_9536 (g + 1) y (1 : K) := by
  have aux_sym_8036 : (Finsupp.single (none : Option τ) 1) ≠ 0 := by simp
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
    rw [Finset.sum_pair aux_sym_8036]
    simpa [coeff_sub, coeff_X, coeff_one, aux_sym_8036, aux_sym_8036.symm] using h2

private theorem aux_eq_lem_7 {K : Type} [Field K] {r s : ℕ} (M : Matrix (Fin r) (Fin s) K)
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

private theorem eq_zero_of_ring_hom_sum_lem {K L : Type} [Field K] [Field L] (j : K →+* L) {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) K) (hM : LinearIndependent K M) (α : Fin r → L)
    (h : ∀ i, ∑ a, α a * j (M a i) = 0) : α = 0 := by
  obtain ⟨N, hN⟩ := aux_eq_lem_7 M hM
  have h1 : M.map j * N.map j = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero j) (map_one j)]
  have h0 : Matrix.vecMul α (M.map j) = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct] using h i
  calc α = Matrix.vecMul α (M.map j * N.map j) := by rw [h1, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

private theorem lin_indep_lem_37 (aux_sym_4200 : intermediateFieldDerivationSumDef_2) (X : AuxStruct121) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (aux_sym_6589 : LinearIndependent X.K v) :
    LinearIndependent X.K (fun a i => v a (X.T i)) := by
  rw [Fintype.linearIndependent_iff] at aux_sym_6589 ⊢
  intro β hβ
  apply aux_sym_6589 β
  apply eq_zero_of_derivation_lem_36 aux_sym_4200 X
  · intro x hx
    simp [hκ _ x hx]
  · intro i
    have hi := congrFun hβ i
    simpa using hi

private theorem sum_eq_of_derivation_lem_7 {X X' : AuxStruct121} (ε : AuxStruct121.AuxNs447 X X') {r : ℕ}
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
  have h_step_46578 : ∀ x ∈ X.κ, d x = 0 := by
    intro x hx
    show u (ε.j x) - ∑ a, c a * ε.j (v a x) = 0
    simp [hu _ (ε.const x hx), hκ _ x hx]
  have h_step_53920 : ∀ i, d (X.T i) = 0 := by
    intro i
    show u (ε.j (X.T i)) - ∑ a, c a * ε.j (v a (X.T i)) = 0
    rw [hT, sub_self]
  exact sub_eq_zero.mp (aux_sym_5167.V.aux_sym_6479.aux_sym_66.AuxNs1158.aux_eq_zero_lem_1575 ε.j X.κ X.T X.basis hd h_step_46578 h_step_53920 x)

private abbrev auxDef_10266 {X X' : AuxStruct121} (ε : AuxStruct121.AuxNs447 X X') : Type :=
  {k : Fin X'.s // ∀ i, ε.e i ≠ k}

private def lift {X X' : AuxStruct121} (ε : AuxStruct121.AuxNs447 X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ auxDef_10266 ε → Derivation ℚ X'.K X'.K
  | .inl a => ∑ i : Fin X.s, ε.j (v a (X.T i)) • X'.D (ε.e i)
  | .inr k => X'.D k.1

section Lift
variable {X X' : AuxStruct121} (ε : AuxStruct121.AuxNs447 X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)

private theorem aux_eq_zero_lem_276 (b : Fin r ⊕ auxDef_10266 ε) (y : X'.K) (hy : y ∈ X'.κ) : lift ε v b y = 0 := by
  rcases b with a | k
  · simp only [lift]
    rw [sum_eq_lem_245]
    simp [X'.vertical _ y hy]
  · exact X'.vertical _ y hy

private theorem aux_eq_lem_2833 (a : Fin r) (i : Fin X.s) :
    lift ε v (.inl a) (X'.T (ε.e i)) = ε.j (v a (X.T i)) := by
  simp only [lift]
  rw [sum_eq_lem_245]
  simp [X'.dual, ε.e.injective.eq_iff]

private theorem aux_eq_zero_lem_1552 (a : Fin r) (k : auxDef_10266 ε) : lift ε v (.inl a) (X'.T k.1) = 0 := by
  simp only [lift]
  rw [sum_eq_lem_245]
  exact Finset.sum_eq_zero fun i _ => by rw [X'.dual, ite_eq_right (k.2 i), mul_zero]

private theorem aux_eq_lem_12125 (k : auxDef_10266 ε) (l : Fin X'.s) :
    lift ε v (.inr k) (X'.T l) = if k.1 = l then 1 else 0 :=
  X'.dual _ _

private theorem aux_eq_zero_lem_1344 (k : auxDef_10266 ε) (i : Fin X.s) : lift ε v (.inr k) (X'.T (ε.e i)) = 0 := by
  rw [aux_eq_lem_12125, ite_eq_right (Ne.symm (k.2 i))]

private theorem aux_eq_lem_2040 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (a : Fin r) (x : X.K) :
    lift ε v (.inl a) (ε.j x) = ε.j (v a x) := by
  have h := sum_eq_of_derivation_lem_7 ε v hκ (lift ε v (.inl a)) (aux_eq_zero_lem_276 ε v _) (fun a' => if a' = a then 1 else 0)
    (fun i => by
      rw [← ε.coord, aux_eq_lem_2833]
      simp) x
  simpa using h

private theorem aux_eq_zero_lem_1934 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (k : auxDef_10266 ε) (x : X.K) :
    lift ε v (.inr k) (ε.j x) = 0 := by
  have h := sum_eq_of_derivation_lem_7 ε v hκ (lift ε v (.inr k)) (aux_eq_zero_lem_276 ε v _) 0
    (fun i => by
      rw [← ε.coord, aux_eq_zero_lem_1344]
      simp) x
  simpa using h

private theorem lin_indep_lem_58 (aux_sym_4200 : intermediateFieldDerivationSumDef_2) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (aux_sym_6589 : LinearIndependent X.K v) : LinearIndependent X'.K (lift ε v) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have aux_sym_1515 : ∀ l, ∑ a, β (.inl a) * lift ε v (.inl a) (X'.T l) +
      ∑ k : auxDef_10266 ε, β (.inr k) * lift ε v (.inr k) (X'.T l) = 0 := by
    intro l
    have h := congrArg (fun d : Derivation ℚ X'.K X'.K => d (X'.T l)) hβ
    simp only [Fintype.sum_sum_type] at h
    simpa using h
  have hnew : ∀ k : auxDef_10266 ε, β (.inr k) = 0 := by
    intro k
    have h := aux_sym_1515 k.1
    simp only [aux_eq_zero_lem_1552, mul_zero, Finset.sum_const_zero, zero_add, aux_eq_lem_12125] at h
    rwa [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one] at h
  have aux_sym_6193 : (fun a => β (.inl a)) = 0 := by
    refine eq_zero_of_ring_hom_sum_lem ε.j _ (lin_indep_lem_37 aux_sym_4200 X v hκ aux_sym_6589) _ fun i => ?_
    have h := aux_sym_1515 (ε.e i)
    simpa only [aux_eq_lem_2833, aux_eq_zero_lem_1344, mul_zero, Finset.sum_const_zero, add_zero] using h
  rintro (a | k)
  · exact congrFun aux_sym_6193 a
  · exact hnew k

private theorem sum_eq_of_derivation_lem_8 (aux_sym_4200 : intermediateFieldDerivationSumDef_2) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hc : ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    ∑ b : Fin r ⊕ auxDef_10266 ε, Sum.elim c (fun k : auxDef_10266 ε => u (X'.T k.1)) b • lift ε v b = u := by
  rw [← sub_eq_zero]
  apply eq_zero_of_derivation_lem_36 aux_sym_4200 X'
  · intro y hy
    rw [Derivation.sub_apply, sum_eq_lem_245]
    simp [aux_eq_zero_lem_276 ε v _ y hy, hu y hy]
  · intro l
    rw [Derivation.sub_apply, sum_eq_lem_245, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hl : ∃ i, ε.e i = l
    · obtain ⟨i, rfl⟩ := hl
      simp only [aux_eq_lem_2833, aux_eq_zero_lem_1344, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ε.coord, hc, sub_self]
    · simp only [not_exists] at hl
      let k : auxDef_10266 ε := ⟨l, hl⟩
      have h0 : ∀ a, lift ε v (.inl a) (X'.T l) = 0 := fun a => aux_eq_zero_lem_1552 ε v a k
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, aux_eq_lem_12125]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by
        rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one]
      exact sub_self _

private theorem aux_lem_22766 (aux_sym_4200 : intermediateFieldDerivationSumDef_2) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) {r' : ℕ}
    (σ : Fin r' ≃ Fin r ⊕ auxDef_10266 ε) : derivation_submodule_aux ε v (lift ε v ∘ σ) := by
  intro u
  rw [σ.surjective.range_comp, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨fun y hy => ?_, fun a => β (.inl a), fun x => ?_⟩
    · rw [sum_eq_lem_245]
      simp [aux_eq_zero_lem_276 ε v _ y hy]
    · rw [sum_eq_lem_245, Fintype.sum_sum_type]
      simp [aux_eq_lem_2040 ε v hκ, aux_eq_zero_lem_1934 ε v hκ]
  · rintro ⟨hu, c, hc⟩
    exact ⟨_, sum_eq_of_derivation_lem_8 ε v aux_sym_4200 u hu c hc⟩

private theorem sum_eq_zero_of_derivation_submodule_lem (aux_sym_6589 : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v))
    (u h : Derivation ℚ X'.K X'.K)
    (hu' : (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x))
    (hh' : (∀ x ∈ X'.κ, h x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, h (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    (∀ x ∈ X'.κ, ⁅u, h⁆ x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, ⁅u, h⁆ (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  obtain ⟨hu, aux_sym_1945, hcu⟩ := hu'
  obtain ⟨hh, ch, hch⟩ := hh'
  have hK : ∀ a b, ∃ k : Fin r → X.K, ∀ x, ⁅v a, v b⁆ x = ∑ e, k e * v e x := by
    intro a b
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).mp (aux_sym_6589 a b)
    refine ⟨k, fun x => ?_⟩
    rw [← hk]
    simp
  choose K hK using hK
  refine ⟨fun x hx => by simp [Derivation.commutator_apply, hu x hx, hh x hx],
    fun e => u (ch e) - h (aux_sym_1945 e) + ∑ a, ∑ b, ch a * aux_sym_1945 b * ε.j (K b a e), fun x => ?_⟩
  have hQ : ∀ a b, ε.j (v b (v a x)) - ε.j (v a (v b x)) = ∑ e, ε.j (K b a e) * ε.j (v e x) := by
    intro a b
    rw [← map_sub, ← Derivation.commutator_apply, hK b a x, map_sum]
    simp only [map_mul]
  have hU : u (h (ε.j x)) = ∑ a, ch a * ∑ b, aux_sym_1945 b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * u (ch a) := by
    rw [hch x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcu]
  have hH : h (u (ε.j x)) = ∑ a, aux_sym_1945 a * ∑ b, ch b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * h (aux_sym_1945 a) := by
    rw [hcu x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hch]
  have h_step_35130 : ∑ e, (u (ch e) - h (aux_sym_1945 e)) * ε.j (v e x) =
      ∑ a, ε.j (v a x) * u (ch a) - ∑ a, ε.j (v a x) * h (aux_sym_1945 a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h_step_29447 : ∑ e, (∑ a, ∑ b, ch a * aux_sym_1945 b * ε.j (K b a e)) * ε.j (v e x) =
      ∑ a, ∑ b, ch a * aux_sym_1945 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) := by
    simp_rw [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hsplit : ∑ a, ∑ b, ch a * aux_sym_1945 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) =
      ∑ a, ch a * ∑ b, aux_sym_1945 b * ε.j (v b (v a x)) - ∑ a, aux_sym_1945 a * ∑ b, ch b * ε.j (v b (v a x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Derivation.commutator_apply, hU, hH]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h_step_35130, h_step_29447, hsplit]
  ring

end Lift

theorem aux_lem_27248 : AuxNs1494 := by
  intro aux_sym_4200 _ X X' ε r g v aux_sym_6589
  let σ := (Fintype.equivFin (Fin r ⊕ auxDef_10266 ε)).symm
  have hP := aux_lem_22766 ε v aux_sym_4200 aux_sym_6589.1 σ
  refine ⟨_, lift ε v ∘ σ, ⟨fun b y hy => aux_eq_zero_lem_276 ε v _ y hy,
    (lin_indep_lem_58 ε v aux_sym_4200 aux_sym_6589.1 aux_sym_6589.2.1).comp σ σ.injective, fun b l => ?_⟩, hP, fun c => ?_,
    fun hinv u hu h hh => ?_⟩
  · change aux_sym_9536 (g + 1) X'.y (lift ε v (σ b) (X'.T l))
    generalize σ b = c
    rcases c with a | k
    · by_cases hl : ∃ i, ε.e i = l
      · obtain ⟨i, rfl⟩ := hl
        rw [aux_eq_lem_2833]
        exact aux_lem_23838 (ε.size g _ (aux_sym_6589.2.2 a i))
      · simp only [not_exists] at hl
        rw [aux_eq_zero_lem_1552 ε v a ⟨l, hl⟩]
        exact aux_lem_19447 _ g
    · rw [aux_eq_lem_12125]
      split_ifs
      · exact aux_lem_12297 _ g
      · exact aux_lem_19447 _ g
  · refine ⟨∑ a, c a • lift ε v (.inl a), (hP _).mpr ⟨fun y hy => ?_, c, fun x => ?_⟩, fun x => ?_⟩ <;>
      rw [sum_eq_lem_245]
    · simp [aux_eq_zero_lem_276 ε v _ y hy]
    · simp [aux_eq_lem_2040 ε v aux_sym_6589.1]
    · simp [aux_eq_lem_2040 ε v aux_sym_6589.1]
  · exact (hP _).mpr (sum_eq_zero_of_derivation_submodule_lem ε v hinv.2 u h ((hP u).mp hu) ((hP h).mp hh))

end aux_sym_5167.V.AuxNs1934.aux_sym_66
