import Proofs.WittSubspace.CurvesWittSubspace290
import Proofs.MatrixLinear.ExplicitBoundsPolynomialRingsEq

noncomputable section
namespace ExplicitBounds.Curves
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem witt_subspace_mem_lem_182 {ω : ι → ℝ} {x y : ℝ} {Q : CoreArithmeticNs16 K dep} (h : Q ∈ IsSubmoduleAbsLePred p dep K ω x)
    (hxy : x ≤ y) : Q ∈ IsSubmoduleAbsLePred p dep K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hxy

private theorem supp_coeff_sum_mem_lem_50 (ω : ι → ℝ) (c : K) : (C c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, deg_ne_lem]
  · exact absurd rfl ha

private theorem supp_mem_lem_26 (v : ConvexMeasureNs106 dep) (e : ℕ) :
    (X v ^ e : CoreArithmeticNs16 K dep) ∈ submoduleAbsDef_16 p dep K 1 (e * val_iff_lem_160 p v) := by
  refine supp_iff_lem_32.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {σ : Type} (f : σ → CoreArithmeticNs16 K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ IsSubmoduleAbsLePred p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ IsSubmoduleAbsLePred p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using supp_coeff_sum_mem_lem_50 (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (hf i) _) ih

end degrees

section IsAbsExistsPred204
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_subspace_mem_lem_294 (l : Fin 5) :
    (X (wittSubspaceDef_144 l 0) : CoreArithmeticNs16 K wittPrimeDef_14) ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := supp_mem_lem_26 (p := p) (K := K) (wittSubspaceDef_144 l 0) 1
  refine supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [val_iff_lem_160, wittSubspaceDef_144, wittPrimeDef_14, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem witt_subspace_ne_zero_lem_290 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_2902 :
    IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) = X (wittSubspaceDef_144 0 0) ^ p := by
  simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, wittSubspaceDef_144, WittVector.coeff_mk]

private theorem coeff_mem_of_witt_lem_48 (r : Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_14)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ Arithmetic2.submoduleAbsDef_20 p K 2 k r ∧ (r q).coeff 1 ∈ Arithmetic2.submoduleAbsDef_20 p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : ConvexMeasureNs106 (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * val_iff_lem_160 p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ Arithmetic2.submoduleAbsDef_20 p K 2 k r := by
    intro v e he
    have h := supp_mem_lem_26 (p := p) (K := K) v e
    rw [he] at h
    rw [Arithmetic2.submoduleAbsDef_20, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨supp_iff_lem_72.2 fun a ha => (supp_iff_lem_32.1 h a ha).ge,
      supp_iff_lem_50.2 fun a ha => (supp_iff_lem_32.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [val_iff_lem_160, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [val_iff_lem_160, hp0])

private theorem witt_subspace_mem_of_mvpoly_poly_lem_84 {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (matrix_linear_le_lem_662 : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : CoreArithmeticNs16 K wittPrimeDef_14, X (wittSubspaceDef_144 0 0) ^ i * X (wittSubspaceDef_144 2 0) ^ j =
      a * aeval ![X (wittSubspaceDef_144 0 0), X (wittSubspaceDef_144 2 0)] Δ ^ (p * T) +
        b * IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) ^ (n + 1) ∧
      a ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := ExplicitBounds.mvpoly_poly_eq_lem_1116 (T := p * T)
    (n := p * (n + 1) - 1) hΔ matrix_linear_le_lem_662 ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (wittSubspaceDef_144 0 0), X (wittSubspaceDef_144 2 0)] : Fin 2 → CoreArithmeticNs16 K wittPrimeDef_14) l ∈
      IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact witt_subspace_mem_lem_294 _
  refine ⟨aeval ![X (wittSubspaceDef_144 0 0), X (wittSubspaceDef_144 2 0)] A,
    aeval ![X (wittSubspaceDef_144 0 0), X (wittSubspaceDef_144 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (wittSubspaceDef_144 0 0), X (wittSubspaceDef_144 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] CoreArithmeticNs16 K wittPrimeDef_14) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, witt_subspace_eq_lem_2902, ← pow_mul]
  · exact witt_subspace_ne_zero_lem_290 (p := p) (n + 1) ▸ witt_subspace_mem_of_mvpoly_poly_lem_32 _ hf hA
  · exact witt_subspace_ne_zero_lem_290 (p := p) (T * δ) ▸ witt_subspace_mem_of_mvpoly_poly_lem_32 _ hf hB

private theorem witt_subspace_mem_of_mvpoly_poly_lem_98 {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (matrix_linear_le_lem_662 : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : CoreArithmeticNs16 K wittPrimeDef_14, (X (wittSubspaceDef_144 3 0) * X (wittSubspaceDef_144 0 0) +
        X (wittSubspaceDef_144 4 0) * X (wittSubspaceDef_144 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (wittSubspaceDef_144 0 0), X (wittSubspaceDef_144 2 0)] Δ ^ (p * T) +
        b * IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) ^ (n + 1) ∧
      a ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : CoreArithmeticNs16 K wittPrimeDef_14,
      y = a * aeval ![X (wittSubspaceDef_144 0 0), X (wittSubspaceDef_144 2 0)] Δ ^ (p * T) +
        b * IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) ^ (n + 1) ∧
      a ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := witt_subspace_mem_of_mvpoly_poly_lem_84 (p := p) hΔ matrix_linear_le_lem_662 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : CoreArithmeticNs16 K wittPrimeDef_14) ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 0 := by
      rw [← map_natCast (C : K →+* CoreArithmeticNs16 K wittPrimeDef_14)]
      exact supp_coeff_sum_mem_lem_50 1 _
    have hc := witt_subspace_mem_lem_190 (witt_subspace_mem_lem_190 hch (abs_mem_lem_232 (witt_subspace_mem_lem_294 (p := p) (K := K) 3) i))
      (abs_mem_lem_232 (witt_subspace_mem_lem_294 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', witt_subspace_ne_zero_lem_290] at hc
    refine ⟨_ * a, _ * b, ?_, witt_subspace_mem_lem_190 hc ha, witt_subspace_mem_lem_190 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : CoreArithmeticNs16 K wittPrimeDef_14) *
      X (wittSubspaceDef_144 3 0) ^ i * X (wittSubspaceDef_144 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem sum_mem_lem_558 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ p) ^ i *
      ((X (wittSubspaceDef_144 3 0) * X (wittSubspaceDef_144 0 0) +
        X (wittSubspaceDef_144 4 0) * X (wittSubspaceDef_144 2 0)) ^ p) ^ (L - 1 - i) ∈
      IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (wittSubspaceDef_144 3 0) * X (wittSubspaceDef_144 0 0) +
      X (wittSubspaceDef_144 4 0) * X (wittSubspaceDef_144 2 0) : CoreArithmeticNs16 K wittPrimeDef_14) ∈
      IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 (1 / p + 1 / p) :=
    add_mem (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_294 3) (witt_subspace_mem_lem_294 0))
      (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_294 4) (witt_subspace_mem_lem_294 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ p) ^ i ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact supp_coeff_sum_mem_lem_50 1 _
  refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hm (abs_mem_lem_232 (abs_mem_lem_232 hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end IsAbsExistsPred204

theorem witt_subspace_prop_of_witt_mvpoly_lem_14 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_14)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A PolynomialRingsNs1206 CoreArithmeticNs3744 : CoreArithmeticNs16 K wittPrimeDef_14} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (wittSubspaceDef_144 3 0) *
      MvPolynomial.X (wittSubspaceDef_144 0 0) + MvPolynomial.X (wittSubspaceDef_144 4 0) *
        MvPolynomial.X (wittSubspaceDef_144 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (matrix_linear_le_lem_662 : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 n) (hA : A ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 c)
    (h_step_hyp_4904 : PolynomialRingsNs1206 ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 c) (val_fld_2826 : CoreArithmeticNs3744 ∈ IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (wittSubspaceDef_144 0 0),
        MvPolynomial.X (wittSubspaceDef_144 2 0)] Δ ^ (p * T) * P =
      A * IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (MvPolynomial.X 0) ^ (n + 1) + PolynomialRingsNs1206 * (r 0).coeff 0 ^ p +
        CoreArithmeticNs3744 * (r 0).coeff 1)
    (hk : 1 ≤ k) (matrix_linear_eq_lem_14132 : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ Arithmetic2.submoduleAbsDef_20 p K 2
        k r) *
      IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := witt_subspace_mem_of_mvpoly_poly_lem_98 (p := p) (K := K) (T := T) (n := n) hΔ matrix_linear_le_lem_662
  have hg := sum_mem_lem_558 (p := p) m (T * δ + n + 1)
  set η : CoreArithmeticNs16 K wittPrimeDef_14 := X (wittSubspaceDef_144 3 0) * X (wittSubspaceDef_144 0 0) +
    X (wittSubspaceDef_144 4 0) * X (wittSubspaceDef_144 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have matrix_linear_eq_lem_5150 : (C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ p) (η ^ p) (T * δ + n + 1)
  have coreArithmeticDef_2274 : (C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ (p * (T * δ + n + 1)) * P =
      IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * PolynomialRingsNs1206) +
        (r 0).coeff 1 * (a * CoreArithmeticNs3744) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * matrix_linear_eq_lem_5150 + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at matrix_linear_eq_lem_14132
    exact_mod_cast matrix_linear_eq_lem_14132
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := coeff_mem_of_witt_lem_48 r hk 0
  have hmem : (C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {IsPolynomialRingsExistsPred102 p wittPrimeDef_14 K (X 0) ^ (n + 1)} ⊔ Arithmetic2.submoduleAbsDef_20 p K 2 k r) *
        IsSubmoduleAbsLePred p wittPrimeDef_14 K 1 k := by
    rw [coreArithmeticDef_2274]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha hA) ?_) (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha h_step_hyp_4904) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 ha val_fld_2826) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_mem_of_witt_lem_48 r hk 1).1)
        (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : CoreArithmeticNs16 K wittPrimeDef_14) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end ExplicitBounds.Curves
