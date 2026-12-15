import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
open ArtinGaloisNs1868.V Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem nat_deg_eq_lem_90 (Q : CoreArithmeticNs226 K L) {f : L} (hf : 1 < Q.1 f) {p : K[X]} (hp : p ≠ 0) :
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

theorem artin_galois_eq_lem_2318 {E E' : IntermediateField K L} (h : E = E') (y : L) :
    (Algebra.trace E L y : L) = (Algebra.trace E' L y : L) := by subst h; rfl

theorem artin_galois_eq_lem_688 (f : L) : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
  (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
  (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))

theorem artin_galois_le_lem_8 {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) (P : X) : D P ≤ D.degree := by
  classical
  by_cases hP : P ∈ D.support
  · rw [Finsupp.degree]; exact Finset.single_le_sum (fun i _ => h i) hP
  · rw [Finsupp.notMem_support_iff.1 hP]; exact ArtinGaloisNs1868.V.MatrixLinearNs398.witt_subspace_le_lem_98 h

variable [IsAlgClosed K] [CoreArithmeticNs2252 K L]

theorem artin_galois_exists_lem_676 {f : L} (hf : f ≠ 0) (Q : CoreArithmeticNs226 K L) : WithZero.exp ((val_iff_lem_160 K f)⁻ Q) = max 1 (Q.1 f) :=
  deg_le_lem_64 hf Q

theorem artin_galois_mem_lem_1124 {f : L} (hf : f ≠ 0) {x : L} (hx : ∀ Q : CoreArithmeticNs226 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) :
    ∃ n : ℕ, x ∈ matrixDef_200 (n • (val_iff_lem_160 K f)⁻) := by
  by_cases x0 : x = 0
  · exact ⟨0, x0 ▸ Submodule.zero_mem _⟩
  refine ⟨((val_iff_lem_160 K x)⁻).degree.toNat, artin_galois_iff_lem_392.2 fun P => ?_⟩
  have core_arithmetic_le_lem_1142 : 0 ≤ (val_iff_lem_160 K f)⁻ := (deg_le_lem_64 hf).tensor_liouville_le_lem_6
  have hx0 : 0 ≤ (val_iff_lem_160 K x)⁻ := (deg_le_lem_64 x0).tensor_liouville_le_lem_6
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hP0 : 0 ≤ (val_iff_lem_160 K f)⁻ P := core_arithmetic_le_lem_1142 P
  rcases hP0.lt_or_eq with hP | hP
  · calc P.1 x ≤ max 1 (P.1 x) := le_max_right _ _
      _ = WithZero.exp ((val_iff_lem_160 K x)⁻ P) := (artin_galois_exists_lem_676 x0 P).symm
      _ ≤ WithZero.exp (((val_iff_lem_160 K x)⁻).degree.toNat * (val_iff_lem_160 K f)⁻ P) := by
        refine WithZero.exp_le_exp.2 ((artin_galois_le_lem_8 hx0 P).trans ?_)
        have h1 := ArtinGaloisNs1868.V.MatrixLinearNs398.witt_subspace_le_lem_98 hx0
        have h2 : (1 : ℤ) ≤ (val_iff_lem_160 K f)⁻ P := hP
        have h3 := Int.self_le_toNat ((val_iff_lem_160 K x)⁻).degree
        have h4 : (((val_iff_lem_160 K x)⁻).degree.toNat : ℤ) * 1 ≤ ((val_iff_lem_160 K x)⁻).degree.toNat * (val_iff_lem_160 K f)⁻ P :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  · rw [← hP, mul_zero]
    refine hx P ?_
    have := artin_galois_exists_lem_676 hf P
    rw [← hP, WithZero.exp_zero] at this
    exact (le_max_right _ _).trans this.ge

theorem nat_deg_le_lem_224 {f : L} (hf : Transcendental K f)
    (polynomial_rings_eq_lem_148 : ∀ x, x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : CoreArithmeticNs226 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (matrix_linear_mem_lem_1702 : ∀ x ∈ tendsto_eq_lem_112 (⊤ : Subring K) f⁻¹, ∃ q : K[X], IsMatrixLinearEqPred782 f⁻¹ x q)
    {m : ℕ} {x : L} (hx : x ∈ matrixDef_200 (m • (val_iff_lem_160 K f)⁻)) {p : K[X]} (hp : IsMatrixLinearEqPred782 f x p) : p.natDegree ≤ m := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have p0 : p ≠ 0 := by rintro rfl; simp at hlt
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨Q, hQ⟩ := (ArtinGaloisNs1868.V.MatrixLinearNs398.ConvexMeasureNs1422.mk hf).core_arithmetic_eq_lem_90.prime_spectrum_ideal_prop_lem 0
  rw [map_zero, sub_zero] at hQ
  have hQf : 1 < Q.1 f := by rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 linear_recurrence_eq_lem_96)] at hQ
  set y := (f ^ m)⁻¹ * x with hy
  have hyc : y ∈ tendsto_eq_lem_112 (⊤ : Subring K) f⁻¹ := by
    refine (polynomial_rings_eq_lem_148 y).2 fun Q' hQ' => ?_
    have h1 : 1 ≤ Q'.1 f := by
      rw [map_inv₀] at hQ'
      exact (inv_le_one₀ ((Valuation.pos_iff _).2 linear_recurrence_eq_lem_96)).1 hQ'
    have h2 : Q'.1 x ≤ Q'.1 f ^ m := by
      have := (artin_galois_iff_lem_392.1 hx) Q'
      rwa [Finsupp.smul_apply, WithZero.exp_nsmul, artin_galois_exists_lem_676 linear_recurrence_eq_lem_96, max_eq_right h1] at this
    rw [hy, map_mul, map_inv₀, map_pow]
    exact inv_mul_le_one_of_le₀ h2 zero_le'
  obtain ⟨q, hq⟩ := matrix_linear_mem_lem_1702 y hyc
  have e1 : (Algebra.trace K⟮f⟯ L y : L) = (f ^ m)⁻¹ * aeval f p := by
    have : y = ((AdjoinSimple.gen K f) ^ m)⁻¹ • x := by
      rw [hy, Algebra.smul_def]; simp
    rw [this, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp]
    simp
  rw [IsMatrixLinearEqPred782, artin_galois_eq_lem_2318 (artin_galois_eq_lem_688 f), e1] at hq
  have core_arithmetic_eq_lem_15176 := congrArg Q.1 hq
  rw [map_mul, map_inv₀, map_pow, nat_deg_eq_lem_90 Q hQf p0] at core_arithmetic_eq_lem_15176
  have hle : Q.1 (aeval f⁻¹ q) ≤ 1 := ArtinGaloisNs1868.V.MatrixLinearNs398.mvpoly_poly_le_lem_140 Q hQ.le q
  rw [← core_arithmetic_eq_lem_15176] at hle
  have : Q.1 f ^ m < Q.1 f ^ p.natDegree := pow_lt_pow_right₀ hQf hlt
  rw [inv_mul_le_one₀ (pow_pos (lt_trans zero_lt_one hQf) _)] at hle
  exact absurd this (not_lt.2 hle)

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
