module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyDefs2
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq5

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K]
  {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aeval_le_lem_3 (P : aux_sym_360 k K) (x : K) (q : k[X]) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_of_le_one_of_le ((P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem poly_exp_eq_lem (P : aux_sym_360 k K) {x : K} (hx : P.1 x = WithZero.exp 1) {q : k[X]}
    (hq : q.Monic) : P.1 (aeval x q) = WithZero.exp (q.natDegree : ℤ) := by
  have hlt : P.1 (aeval x (∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i)) <
      WithZero.exp (q.natDegree : ℤ) := by
    rw [map_sum]
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one]
    refine (mul_le_of_le_one_left' ((P.aux_lem_29087 _).1 (by rw [P.alg_hom_eq_zero_lem_20]))).trans_lt ?_
    exact WithZero.exp_lt_exp.2 (by have := Finset.mem_range.1 hi; omega)
  conv_lhs => rw [hq.as_sum]
  rw [map_add, Valuation.map_add_eq_of_lt_left] <;>
    rw [map_pow, aeval_X, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  exact hlt

private theorem aux_mem_lem_1967 {A : aux_sym_4569 k K} (hA : 2 * (aux_sym_2928 k K : ℤ) ≤ A.degree) (Q : aux_sym_360 k K) :
    ∃ f ∈ aux_sym_2217 A, AuxNs2323 A f Q := by
  have h1 := aux_eq_lem_11697 (D := A) (by omega)
  have h2 := aux_eq_lem_11697 (D := A - aux_sym_283 Q) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at h2
  have hlt : aux_sym_2217 (A - aux_sym_283 Q) < aux_sym_2217 A := Submodule.lt_of_le_of_finrank_lt_finrank
    (aux_le_lem_9854 (sub_le_self _ (by simp))) (by change aux_sym_284 _ < aux_sym_284 _; omega)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  exact ⟨f, hf, exp_eq_lem_103 hf hf'⟩

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_eq_lem_1485 (D : aux_sym_4569 k K) (P : aux_sym_360 k K) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_eq_lem_3869 (D : aux_sym_4569 k K) (P : aux_sym_360 k K) : D⁺ P = max (D P) 0 := by
  rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [aux_sym_6047 k K] in
private theorem aux_iff_lem_27 (P : aux_sym_360 k K) {f : K} (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.aux_sym_61 f := by
  rw [P.aux_eq_lem_12141 hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem AuxNs538.aux_lem_6728 (h : AuxNs538 ξ s π d a) (h_step_25833 : η ≠ 0) (hη : η ∈ submoduleDef_147 k ξ w) (i : Fin r)
    (h_step_26621 : ∀ P : aux_sym_360 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.aux_sym_61 η + w * aux_sym_10661 k ξ P = 1) {e v : ℕ}
    (aux_sym_6589 : 4 * d + 2 ≤ v) {Q : aux_sym_360 k K} (hQ : Q.aux_sym_61 (aeval ξ π - algebraMap k K (a i)) = e) (he : 0 < e) :
    ∃ T ∈ submoduleDef_147 k ξ v, ∃ D ∈ submoduleDef_147 k ξ (v + e * w), (aeval ξ π - algebraMap k K (a i)) * D = T * η ^ e ∧
      AuxNs2323 ((v : ℤ) • aux_sym_10661 k ξ) T Q := by
  obtain ⟨h_step_31128, aux_sym_8921, -, -, -⟩ := h.aux_sym_124 (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  have hW := (aux_eq_lem_6994 (k := k) h.aux_sym_4098).1
  have hg := h.aux_sym_5899
  let E : aux_sym_4569 k K := (aux_sym_3308 k τ).mapRange (fun z => max (z - e) 0) (by simp)
  have hE : ∀ P, E P = max (P.aux_sym_61 τ - e) 0 := fun P => by simp [E, aux_eq_lem_1001]
  have h_step_4308 : 0 ≤ E := Finsupp.le_def.2 fun P => by simp [hE]
  have hc : (((8 * aux_sym_2928 k K - 8) * d : ℕ) : ℤ) = (8 * (aux_sym_2928 k K : ℤ) - 8) * d := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have h_step_29637 : E.degree ≤ (8 * (aux_sym_2928 k K : ℤ) - 8) * d := by
    rw [← hc, ← aux_sym_8921]
    have := aux_sym_6463.V.IntermediateFieldValuationNs10.aux_le_lem_931 (D := (aux_sym_3308 k τ)⁺ - E) (Finsupp.le_def.2 fun P => by
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, aux_eq_lem_3869, hE, aux_eq_lem_1001]
      exact sub_nonneg.2 (max_le_max (by omega) le_rfl))
    rw [map_sub] at this
    omega
  have hv' : (4 * d + 2 : ℤ) ≤ v := by exact_mod_cast aux_sym_6589
  have aux_sym_8200 := mul_le_mul_of_nonneg_right hv' (show (0 : ℤ) ≤ 2 * aux_sym_2928 k K - 2 by omega)
  obtain ⟨T, hT, h_step_4604⟩ := aux_mem_lem_1967 (A := (v : ℤ) • aux_sym_10661 k ξ - E) (by
    rw [map_sub, map_zsmul, hW, smul_eq_mul]
    nlinarith) Q
  have h_step_4984 : E Q = 0 := by rw [hE, hQ]; simp
  have aux_sym_4786 : T ≠ 0 := h_step_4604.aux_sym_356
  have hD0 : T * η ^ e / τ ≠ 0 := div_ne_zero (mul_ne_zero aux_sym_4786 (pow_ne_zero _ h_step_25833)) h_step_31128
  refine ⟨T, aux_le_lem_9854 (sub_le_self _ h_step_4308) hT, T * η ^ e / τ, ?_, by field_simp, ?_⟩
  · have aux_sym_600 := (aux_iff_lem_1910 h_step_25833).1 hη
    have hT' := (aux_iff_lem_1910 aux_sym_4786).1 hT
    refine (aux_iff_lem_1910 hD0).2 fun P => ?_
    have h_step_11850 : P.aux_sym_61 (T * η ^ e / τ) + P.aux_sym_61 τ = P.aux_sym_61 T + e * P.aux_sym_61 η := by
      rw [← P.aux_lem_136 hD0 h_step_31128, div_mul_cancel₀ _ h_step_31128, P.aux_lem_136 aux_sym_4786 (pow_ne_zero _ h_step_25833), ← zpow_natCast,
        P.aux_eq_lem_11419]
    have a1 := hT' P
    have a2 := aux_sym_600 P
    have a3 := hE P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a1 a2 ⊢
    push_cast
    by_cases hz : P.1 τ < 1
    · have h1 := h_step_26621 P hz
      have h2 := congrArg ((e : ℤ) * ·) h1
      have h3 : P.aux_sym_61 τ - e ≤ E P := by rw [a3]; exact le_max_left _ _
      linarith
    · have h1 : P.aux_sym_61 τ ≤ 0 := not_lt.1 fun c => hz ((aux_iff_lem_27 P h_step_31128).2 c)
      have h2 : 0 ≤ (e : ℤ) * (P.aux_sym_61 η + w * aux_sym_10661 k ξ P) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ E P := by rw [a3]; exact le_max_right _ _
      linarith
  · unfold AuxNs2323 at h_step_4604 ⊢
    rw [h_step_4604, Finsupp.sub_apply, h_step_4984, sub_zero]

theorem AuxNs538.aux_sym_7186 (h : AuxNs538 ξ s π d a) (h_step_25833 : η ≠ 0) (i : Fin r)
    (h_step_26621 : ∀ P : aux_sym_360 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.aux_sym_61 η + w * aux_sym_10661 k ξ P = 1) {c M : ℕ}
    (hc : c = (8 * aux_sym_2928 k K - 8) * d) {v b : Fin c → ℕ} {T D : Fin c → K} (hT : ∀ e, T e ∈ submoduleDef_147 k ξ (v e))
    (hD : ∀ e, D e ∈ submoduleDef_147 k ξ (v e + (e.val + 1) * w))
    (hfac : ∀ e, (aeval ξ π - algebraMap k K (a i)) * D e = T e * η ^ (e.val + 1))
    (hex : ∀ (e : Fin c) (Q : aux_sym_360 k K), Q.aux_sym_61 (aeval ξ π - algebraMap k K (a i)) = e.val + 1 →
      AuxNs2323 ((v e : ℤ) • aux_sym_10661 k ξ) (T e) Q)
    (hb : ∀ e, 4 * d + 4 ≤ b e) (hM : ∀ e, b e + v e + (v e + (e.val + 1) * w) = 4 * M) :
    ∃ α ∈ submoduleDef_147 k ξ (4 * M), ∃ β : Fin c → K, (∀ e, β e ∈ submoduleDef_147 k ξ (b e)) ∧
      s ^ M = (aeval ξ π - algebraMap k K (a i)) * α + ∑ e, β e * (T e * D e) := by
  classical
  obtain ⟨h_step_31128, aux_sym_8921, hle, hfin, -⟩ := h.aux_sym_124 (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  set W := aux_sym_10661 k ξ with h_step_33335
  have hW := (aux_eq_lem_6994 (k := k) h.aux_sym_4098).1
  have hg := h.aux_sym_5899
  have hs0 := h.ne_zero
  have hq : (π - C (a i)).Monic := h.monic.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]; exact_mod_cast h.pos))
  have h_step_31389 : aeval ξ (π - C (a i)) = τ := by rw [map_sub, aeval_C]
  have h_step_8192 : (π - C (a i)).natDegree = d := by rw [natDegree_sub_C, h.natDegree_eq]
  have h_step_52772 : ∀ P : aux_sym_360 k K, P.aux_sym_61 ξ = -1 → P.aux_sym_61 τ = -d := fun P hP => by
    have h_step_12211 : ξ ≠ 0 := by rintro rfl; simp [aux_sym_360.aux_sym_61] at hP
    have := poly_exp_eq_lem P (x := ξ) (by rw [P.aux_eq_lem_12141 h_step_12211, hP, neg_neg]) hq
    rw [h_step_31389, h_step_8192] at this
    exact eq_of_exp_lem_5 this
  have hreg : ∀ P : aux_sym_360 k K, 0 ≤ P.aux_sym_61 ξ → 0 ≤ P.aux_sym_61 τ := fun P hP => by
    have := aeval_le_lem_3 P ξ (π - C (a i))
    rw [h_step_31389, max_eq_left ((P.aux_lem_29087 _).1 hP), one_pow] at this
    exact (P.aux_lem_29087 _).2 this
  have hsP : ∀ P : aux_sym_360 k K, P.aux_sym_61 s + 4 * W P = max (-P.aux_sym_61 ξ) 0 := fun P => by
    have := congrArg (fun D : aux_sym_4569 k K => D P) h.aux_sym_8112
    simp only [aux_eq_lem_1485, Finsupp.add_apply, Finsupp.smul_apply, aux_eq_lem_1001, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have h_step_6874 : ∀ n : ℕ, s ^ n ∈ aux_sym_2217 (((4 * n : ℕ) : ℤ) • W) := fun n =>
    (aux_iff_lem_1910 (pow_ne_zero _ hs0)).2 fun P => by
      rw [← zpow_natCast, P.aux_eq_lem_11419, Finsupp.smul_apply, smul_eq_mul]
      have h1 : -(4 * W P) ≤ P.aux_sym_61 s := by have := hsP P; have := le_max_right (-P.aux_sym_61 ξ) 0; linarith
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
      push_cast; linarith
  set U := τ * s ^ d with h_step_6651
  have h_step_23455 : U ≠ 0 := mul_ne_zero h_step_31128 (pow_ne_zero _ hs0)
  have h_step_33826 : ∀ P : aux_sym_360 k K, 0 ≤ P.aux_sym_61 U + 4 * d * W P ∧ (P.aux_sym_61 τ ≤ 0 → P.aux_sym_61 U + 4 * d * W P = 0) := by
    intro P
    have e1 : P.aux_sym_61 U = P.aux_sym_61 τ + d * P.aux_sym_61 s := by
      rw [h_step_6651, P.aux_lem_136 h_step_31128 (pow_ne_zero _ hs0), ← zpow_natCast, P.aux_eq_lem_11419]
    have e2 := hsP P
    rcases (h.aux_sym_6812 P).eq_or_lt with h1 | h1
    · have aux_sym_7858 := h_step_52772 P h1.symm
      have aux_sym_755 : P.aux_sym_61 s + 4 * W P = 1 := by rw [e2, ← h1]; norm_num
      have aux_sym_6595 : P.aux_sym_61 U + 4 * d * W P = 0 := by linear_combination e1 + aux_sym_7858 + (d : ℤ) * aux_sym_755
      exact ⟨aux_sym_6595.ge, fun _ => aux_sym_6595⟩
    · have aux_sym_7858 := hreg P (by omega)
      have aux_sym_755 : P.aux_sym_61 s + 4 * W P = 0 := by rw [e2]; exact max_eq_right (by omega)
      have aux_sym_6595 : P.aux_sym_61 U + 4 * d * W P = P.aux_sym_61 τ := by linear_combination e1 + (d : ℤ) * aux_sym_755
      exact ⟨by rw [aux_sym_6595]; exact aux_sym_7858, fun h' => by rw [aux_sym_6595]; omega⟩
  have h_step_34530 : U ∈ aux_sym_2217 (((4 * d : ℕ) : ℤ) • W) := (aux_iff_lem_1910 h_step_23455).2 fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith [(h_step_33826 P).1]
  let J : Fin c → ℤ := fun e => b e - 4 * d - 2
  let aux_sym_4028 : ℤ := 4 * M - 4 * d - 2
  have aux_sym_5952 : ∀ e, ((v e : ℕ) : ℤ) • W + ((v e + (e.val + 1) * w : ℕ) : ℤ) • W + J e • W = aux_sym_4028 • W := by
    intro e
    rw [← add_smul, ← add_smul]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℤ) (hM e)
    push_cast at this ⊢
    simp only [J, aux_sym_4028]
    linarith
  let φ : ((e : Fin c) → aux_sym_2217 (J e • W)) →ₗ[k] K :=
    ∑ e, (LinearMap.mulLeft k (T e * D e)).comp ((aux_sym_2217 (J e • W)).subtype.comp (LinearMap.proj e))
  have hφ : ∀ u, φ u = ∑ e, T e * D e * u e := fun u => by simp [φ, mul_assoc]
  have h_step_28595 : LinearMap.range φ ≤ aux_sym_2217 (aux_sym_4028 • W) := by
    rintro _ ⟨u, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun e _ => aux_sym_5952 e ▸ aux_mem_lem_1376 (aux_mem_lem_1376 (hT e) (hD e)) (u e).2
  have hS : {P : aux_sym_360 k K | P.1 τ < 1}.Finite := Set.finite_coe_iff.1 hfin
  have hnot : ∀ Q ∈ hS.toFinset, ¬LinearMap.range φ ≤ aux_sym_2217 (aux_sym_4028 • W - aux_sym_283 Q) := by
    intro Q hQ hle'
    rw [Set.Finite.mem_toFinset] at hQ
    have hn := (aux_iff_lem_27 Q h_step_31128).1 hQ
    have hnc : Q.aux_sym_61 τ ≤ c := by rw [hc]; exact hle Q
    let e0 : Fin c := ⟨(Q.aux_sym_61 τ - 1).toNat, by omega⟩
    have he0 : Q.aux_sym_61 τ = e0.val + 1 := by simp only [e0]; omega
    have h_step_4604 := hex e0 Q he0
    have aux_sym_4786 := h_step_4604.aux_sym_356
    have hD0 : D e0 ≠ 0 := fun h0 => by
      have := hfac e0
      rw [h0, mul_zero] at this
      exact mul_ne_zero aux_sym_4786 (pow_ne_zero _ h_step_25833) this.symm
    have h_step_36950 : AuxNs2323 (((v e0 + (e0.val + 1) * w : ℕ) : ℤ) • W) (D e0) Q := (aux_iff_lem_1670 hD0).2 (by
      have e1 := congrArg Q.aux_sym_61 (hfac e0)
      rw [Q.aux_lem_136 h_step_31128 hD0, Q.aux_lem_136 aux_sym_4786 (pow_ne_zero _ h_step_25833), ← zpow_natCast, Q.aux_eq_lem_11419] at e1
      have e2 := (aux_iff_lem_1670 aux_sym_4786).1 h_step_4604
      have aux_sym_7858 := h_step_26621 Q hQ
      simp only [Finsupp.smul_apply, smul_eq_mul] at e2 ⊢
      push_cast at e1 ⊢
      linear_combination e1 - he0 + e2 + ((e0.val : ℤ) + 1) * aux_sym_7858)
    have hJ2 : 2 ≤ J e0 := by simp only [J]; have := hb e0; omega
    obtain ⟨u0, hu0, h_step_39310⟩ := aux_mem_lem_1967 (A := J e0 • W) (by
      rw [map_zsmul, hW, smul_eq_mul]
      nlinarith) Q
    have hx : T e0 * D e0 * u0 ∈ LinearMap.range φ :=
      ⟨Pi.single e0 ⟨u0, hu0⟩, by
        rw [hφ, Finset.sum_eq_single e0 (fun e _ he => by simp [Pi.single_eq_of_ne he]) (by simp),
          Pi.single_eq_same]⟩
    have hxQ := (h_step_4604.mul h_step_36950).mul h_step_39310
    rw [aux_sym_5952 e0] at hxQ
    exact of_exp_lem_9 hxQ (hle' hx)
  obtain ⟨V, hV, h_step_53020⟩ := exp_eq_of_submodule_finset_lem h_step_28595 hS.toFinset hnot
  obtain ⟨P₀, hP₀⟩ : ∃ P : aux_sym_360 k K, P.1 τ < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h0 : (aux_sym_3308 k τ)⁺ = 0 := Finsupp.ext fun P => by
      rw [aux_eq_lem_3869, Finsupp.zero_apply, aux_eq_lem_1001]
      exact max_eq_right (not_lt.1 fun c => (not_lt.2 (hno P)) ((aux_iff_lem_27 P h_step_31128).2 c))
    rw [h0, map_zero] at aux_sym_8921
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) h.pos).ne') aux_sym_8921.symm
  have hV0 : V ≠ 0 := AuxNs2323.aux_sym_356 (A := aux_sym_4028 • W) (P := P₀)
    (h_step_53020 P₀ (by rw [Set.Finite.mem_toFinset]; exact hP₀))
  have h_step_31574 : ∀ P, AuxNs2323 (((4 * d : ℕ) : ℤ) • W) U P ∨ AuxNs2323 (aux_sym_4028 • W) V P := fun P => by
    by_cases hz : P.1 τ < 1
    · exact .inr (h_step_53020 P (by rw [Set.Finite.mem_toFinset]; exact hz))
    · refine .inl ((aux_iff_lem_1670 h_step_23455).2 ?_)
      have := (h_step_33826 P).2 (not_lt.1 fun c => hz ((aux_iff_lem_27 P h_step_31128).2 c))
      rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith
  have hsup := linear_map_eq_lem_52 (D := ((4 * M : ℕ) : ℤ) • W) h_step_34530 (h_step_28595 hV) h_step_23455 hV0 h_step_31574 (by
    rw [← sub_smul, ← sub_smul, map_zsmul, hW, smul_eq_mul]
    have : ((4 * M : ℕ) : ℤ) - ((4 * d : ℕ) : ℤ) - aux_sym_4028 = 2 := by simp only [aux_sym_4028]; push_cast; ring
    rw [this]; omega)
  have h_step_35520 : s ^ M ∈ aux_sym_2217 (((4 * M : ℕ) : ℤ) • W) := h_step_6874 M
  rw [hsup] at h_step_35520
  obtain ⟨y, ⟨al, aux_sym_8854, rfl⟩, z, ⟨be, hbe, rfl⟩, hyz⟩ := Submodule.mem_sup.1 h_step_35520
  obtain ⟨u, rfl⟩ := hV
  refine ⟨s ^ d * al, ?_, fun e => u e * be, fun e => ?_, ?_⟩
  · have := aux_mem_lem_1376 (h_step_6874 d) aux_sym_8854
    rwa [add_sub_cancel] at this
  · have := aux_mem_lem_1376 (u e).2 hbe
    refine aux_le_lem_9854 (le_of_eq ?_) this
    rw [← sub_smul, ← add_smul]
    congr 1
    simp only [J, aux_sym_4028]; push_cast; ring
  · rw [← hyz, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hφ, Finset.sum_mul, h_step_6651, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

end aux_sym_5167.aux_sym_3096
