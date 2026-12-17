import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs3682
open aux_sym_6463.V Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem poly_aeval_eq_lem_14 (Q : aux_sym_360 K L) {f : L} (hf : 1 < Q.1 f) {p : K[X]} (hp : p ≠ 0) :
    Q.1 (aeval f p) = Q.1 f ^ p.natDegree := by
  have hc : ∀ a : K, a ≠ 0 → Q.1 (algebraMap K L a) = 1 := fun a ha => Q.2.2 a ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ]
  have hlead : Q.1 (p.coeff p.natDegree • f ^ p.natDegree) = Q.1 f ^ p.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, hc _ (by simpa using hp), one_mul]
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hlead]
  rw [hlead]
  by_cases h0 : p.natDegree = 0
  · simp [h0]
  refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))) fun i hi => ?_
  have hi' : i < p.natDegree := Finset.mem_range.1 hi
  rw [Algebra.smul_def, map_mul, map_pow]
  by_cases hci : p.coeff i = 0
  · simp only [hci, map_zero, zero_mul]; exact pow_pos (lt_trans zero_lt_one hf) _
  · rw [hc _ hci, one_mul]; exact pow_lt_pow_right₀ hf hi'

theorem trace_eq_of_intermediate_field_lem {E E' : IntermediateField K L} (h : E = E') (y : L) :
    (Algebra.trace E L y : L) = (Algebra.trace E' L y : L) := by subst h; rfl

theorem aux_eq_lem_1203 (f : L) : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
  (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
  (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))

theorem aux_le_lem_34 {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) (P : X) : D P ≤ D.degree := by
  classical
  by_cases hP : P ∈ D.support
  · rw [Finsupp.degree]; exact Finset.single_le_sum (fun i _ => h i) hP
  · rw [Finsupp.notMem_support_iff.1 hP]; exact aux_sym_6463.V.IntermediateFieldValuationNs10.aux_le_lem_931 h

variable [IsAlgClosed K] [aux_sym_6047 K L]

theorem exp_eq_lem_74 {f : L} (hf : f ≠ 0) (Q : aux_sym_360 K L) : WithZero.exp ((aux_sym_3308 K f)⁻ Q) = max 1 (Q.1 f) :=
  aux_lem_26630 hf Q

theorem aux_mem_lem_2206 {f : L} (hf : f ≠ 0) {x : L} (hx : ∀ Q : aux_sym_360 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) :
    ∃ n : ℕ, x ∈ aux_sym_2217 (n • (aux_sym_3308 K f)⁻) := by
  by_cases x0 : x = 0
  · exact ⟨0, x0 ▸ Submodule.zero_mem _⟩
  refine ⟨((aux_sym_3308 K x)⁻).degree.toNat, exp_iff_lem_10.2 fun P => ?_⟩
  have aux_sym_1930 : 0 ≤ (aux_sym_3308 K f)⁻ := (aux_lem_26630 hf).aux_sym_189
  have hx0 : 0 ≤ (aux_sym_3308 K x)⁻ := (aux_lem_26630 x0).aux_sym_189
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hP0 : 0 ≤ (aux_sym_3308 K f)⁻ P := aux_sym_1930 P
  rcases hP0.lt_or_eq with hP | hP
  · calc P.1 x ≤ max 1 (P.1 x) := le_max_right _ _
      _ = WithZero.exp ((aux_sym_3308 K x)⁻ P) := (exp_eq_lem_74 x0 P).symm
      _ ≤ WithZero.exp (((aux_sym_3308 K x)⁻).degree.toNat * (aux_sym_3308 K f)⁻ P) := by
        refine WithZero.exp_le_exp.2 ((aux_le_lem_34 hx0 P).trans ?_)
        have h1 := aux_sym_6463.V.IntermediateFieldValuationNs10.aux_le_lem_931 hx0
        have h2 : (1 : ℤ) ≤ (aux_sym_3308 K f)⁻ P := hP
        have h3 := Int.self_le_toNat ((aux_sym_3308 K x)⁻).degree
        have h4 : (((aux_sym_3308 K x)⁻).degree.toNat : ℤ) * 1 ≤ ((aux_sym_3308 K x)⁻).degree.toNat * (aux_sym_3308 K f)⁻ P :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  · rw [← hP, mul_zero]
    refine hx P ?_
    have := exp_eq_lem_74 hf P
    rw [← hP, WithZero.exp_zero] at this
    exact (le_max_right _ _).trans this.ge

theorem poly_le_of_subring_lem {f : L} (hf : Transcendental K f)
    (aux_sym_446 : ∀ x, x ∈ aux_sym_2147 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : aux_sym_360 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (aux_sym_6778 : ∀ x ∈ aux_sym_2147 (⊤ : Subring K) f⁻¹, ∃ q : K[X], polyTraceAevalDef f⁻¹ x q)
    {m : ℕ} {x : L} (hx : x ∈ aux_sym_2217 (m • (aux_sym_3308 K f)⁻)) {p : K[X]} (hp : polyTraceAevalDef f x p) : p.natDegree ≤ m := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have p0 : p ≠ 0 := by rintro rfl; simp at hlt
  have aux_sym_1305 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨Q, hQ⟩ := (aux_sym_6463.V.IntermediateFieldValuationNs10.AuxNs4528.mk hf).aux_decl_130.aux_lem_5192 0
  rw [map_zero, sub_zero] at hQ
  have hQf : 1 < Q.1 f := by rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 aux_sym_1305)] at hQ
  set y := (f ^ m)⁻¹ * x with hy
  have hyc : y ∈ aux_sym_2147 (⊤ : Subring K) f⁻¹ := by
    refine (aux_sym_446 y).2 fun Q' hQ' => ?_
    have h1 : 1 ≤ Q'.1 f := by
      rw [map_inv₀] at hQ'
      exact (inv_le_one₀ ((Valuation.pos_iff _).2 aux_sym_1305)).1 hQ'
    have h2 : Q'.1 x ≤ Q'.1 f ^ m := by
      have := (exp_iff_lem_10.1 hx) Q'
      rwa [Finsupp.smul_apply, WithZero.exp_nsmul, exp_eq_lem_74 aux_sym_1305, max_eq_right h1] at this
    rw [hy, map_mul, map_inv₀, map_pow]
    exact inv_mul_le_one_of_le₀ h2 zero_le'
  obtain ⟨q, hq⟩ := aux_sym_6778 y hyc
  have e1 : (Algebra.trace K⟮f⟯ L y : L) = (f ^ m)⁻¹ * aeval f p := by
    have : y = ((AdjoinSimple.gen K f) ^ m)⁻¹ • x := by
      rw [hy, Algebra.smul_def]; simp
    rw [this, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp]
    simp
  rw [polyTraceAevalDef, trace_eq_of_intermediate_field_lem (aux_eq_lem_1203 f), e1] at hq
  have aux_sym_6589 := congrArg Q.1 hq
  rw [map_mul, map_inv₀, map_pow, poly_aeval_eq_lem_14 Q hQf p0] at aux_sym_6589
  have hle : Q.1 (aeval f⁻¹ q) ≤ 1 := aux_sym_6463.V.IntermediateFieldValuationNs10.aeval_lem_30 Q hQ.le q
  rw [← aux_sym_6589] at hle
  have : Q.1 f ^ m < Q.1 f ^ p.natDegree := pow_lt_pow_right₀ hQf hlt
  rw [inv_mul_le_one₀ (pow_pos (lt_trans zero_lt_one hQf) _)] at hle
  exact absurd this (not_lt.2 hle)

end aux_sym_5167.AuxNs99.AuxNs3682
