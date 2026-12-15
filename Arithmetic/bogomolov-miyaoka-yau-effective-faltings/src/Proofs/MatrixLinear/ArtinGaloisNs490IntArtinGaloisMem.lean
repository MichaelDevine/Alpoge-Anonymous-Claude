import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus


namespace MatrixLinearIntNs
section PolynomialRingsNs1928
variable {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)

def artin_galois_mem_lem_1148 (c : K) (hc : IsArtinGaloisExistsPred56 j c) : regularOff j := ⟨j c, Algebra.subset_adjoin ⟨c, hc, rfl⟩⟩

lemma matrix_linear_eq_lem_1212 {a b : K} (ha : IsArtinGaloisExistsPred56 j a) (hb : IsArtinGaloisExistsPred56 j b) : IsArtinGaloisExistsPred56 j (a + b) :=
  fun P h1 h2 => add_mem (ha P h1 h2) (hb P h1 h2)

lemma matrix_linear_eq_lem_13716 {a b : K} (ha : IsArtinGaloisExistsPred56 j a) (hb : IsArtinGaloisExistsPred56 j b) : IsArtinGaloisExistsPred56 j (a * b) :=
  fun P h1 h2 => mul_mem (ha P h1 h2) (hb P h1 h2)

lemma matrix_linear_eq_lem_2036 (a : k) : IsArtinGaloisExistsPred56 j (algebraMap k K a) := fun _ h1 _ => h1 a

lemma matrix_linear_eq_lem_7624 : IsArtinGaloisExistsPred56 j 1 := by simpa using matrix_linear_eq_lem_2036 j (1 : k)

lemma matrix_linear_eq_lem_8944 {a : K} (ha : IsArtinGaloisExistsPred56 j a) : IsArtinGaloisExistsPred56 j (-a) := fun P h1 h2 => neg_mem (ha P h1 h2)

lemma matrix_linear_eq_lem_12508 {a b : K} (ha : IsArtinGaloisExistsPred56 j a) (hb : IsArtinGaloisExistsPred56 j b) :
    artin_galois_mem_lem_1148 j (a * b) (matrix_linear_eq_lem_13716 j ha hb) = artin_galois_mem_lem_1148 j a ha * artin_galois_mem_lem_1148 j b hb := Subtype.ext (map_mul j a b)

lemma matrix_linear_eq_lem_7410 {a b : K} (ha : IsArtinGaloisExistsPred56 j a) (hb : IsArtinGaloisExistsPred56 j b) :
    artin_galois_mem_lem_1148 j (a + b) (matrix_linear_eq_lem_1212 j ha hb) = artin_galois_mem_lem_1148 j a ha + artin_galois_mem_lem_1148 j b hb := Subtype.ext (map_add j a b)

lemma matrix_linear_eq_lem_10912 (a : k) : artin_galois_mem_lem_1148 j (algebraMap k K a) (matrix_linear_eq_lem_2036 j a) = algebraMap k (regularOff j)
    a :=
  Subtype.ext (j.commutes a)

lemma matrix_linear_eq_lem_12102 {a b : K} (h : a = b) (ha : IsArtinGaloisExistsPred56 j a) (hb : IsArtinGaloisExistsPred56 j b) : artin_galois_mem_lem_1148 j a ha = artin_galois_mem_lem_1148 j b hb
    := by
  subst h; rfl

def Val (χ : regularOff j →+* ℂ) (f : K) (w : ℂ) : Prop :=
  ∃ (c : K) (hc : IsArtinGaloisExistsPred56 j c) (hcf : IsArtinGaloisExistsPred56 j (c * f)), χ (artin_galois_mem_lem_1148 j c hc) ≠ 0 ∧
    χ (artin_galois_mem_lem_1148 j (c * f) hcf) = w * χ (artin_galois_mem_lem_1148 j c hc)

variable {j} {χ : regularOff j →+* ℂ} {σ : k →+* ℂ}

lemma Val.convex_measure_mem_lem_14 {f : K} {w w' : ℂ} (h : Val j χ f w) (h' : Val j χ f w') : w = w' := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := h
  obtain ⟨c', hc', h_le_hyp_13950, h_le_hyp_10988, hw'⟩ := h'
  have e1 := matrix_linear_eq_lem_12508 j hcf hc'
  have e2 := matrix_linear_eq_lem_12508 j h_le_hyp_13950 hc
  have matrix_linear_eq_lem_9940 : artin_galois_mem_lem_1148 j (c * f * c') (matrix_linear_eq_lem_13716 j hcf hc') = artin_galois_mem_lem_1148 j (c' * f * c) (matrix_linear_eq_lem_13716 j h_le_hyp_13950 hc) :=
    matrix_linear_eq_lem_12102 j (by ring) _ _
  rw [e1, e2] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 := congrArg χ matrix_linear_eq_lem_9940
  rw [map_mul, map_mul, hw, hw'] at matrix_linear_eq_lem_662
  have : (w - w') * (χ (artin_galois_mem_lem_1148 j c hc) * χ (artin_galois_mem_lem_1148 j c' hc')) = 0 := by linear_combination matrix_linear_eq_lem_662
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hc0 h_le_hyp_10988)

lemma Val.matrix_linear_eq_lem_8810 {f : K} (hf : IsArtinGaloisExistsPred56 j f) : Val j χ f (χ (artin_galois_mem_lem_1148 j f hf)) := by
  refine ⟨1, matrix_linear_eq_lem_7624 j, by simpa using hf, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_12102 j (map_one (algebraMap k K)).symm (matrix_linear_eq_lem_7624 j) (matrix_linear_eq_lem_2036 j 1), matrix_linear_eq_lem_10912];
      simp
  · rw [matrix_linear_eq_lem_12102 j (map_one (algebraMap k K)).symm (matrix_linear_eq_lem_7624 j) (matrix_linear_eq_lem_2036 j 1), matrix_linear_eq_lem_10912]
    simp only [map_one, mul_one]; exact congrArg χ (matrix_linear_eq_lem_12102 j (one_mul f) _ _)

lemma Val.add {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f + g) (w + v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_le_hyp_10988, core_arithmetic_eq_lem_15176⟩ := hg
  have h1 : IsArtinGaloisExistsPred56 j (c * c' * (f + g)) := by
    convert matrix_linear_eq_lem_1212 j (matrix_linear_eq_lem_13716 j hcf hc') (matrix_linear_eq_lem_13716 j hcg hc) using 1; ring
  refine ⟨c * c', matrix_linear_eq_lem_13716 j hc hc', h1,
    by rw [matrix_linear_eq_lem_12508 j hc hc', map_mul]; exact mul_ne_zero hc0 h_le_hyp_10988, ?_⟩
  rw [matrix_linear_eq_lem_12102 j (show c * c' * (f + g) = c * f * c' + c' * g * c by ring) h1
    (matrix_linear_eq_lem_1212 j (matrix_linear_eq_lem_13716 j hcf hc') (matrix_linear_eq_lem_13716 j hcg hc)), matrix_linear_eq_lem_7410 j (matrix_linear_eq_lem_13716 j hcf hc')
        (matrix_linear_eq_lem_13716 j hcg hc),
    matrix_linear_eq_lem_12508 j hcf hc', matrix_linear_eq_lem_12508 j hcg hc, matrix_linear_eq_lem_12508 j hc hc']
  simp only [map_add, map_mul, hw, core_arithmetic_eq_lem_15176]; ring

lemma Val.mul {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f * g) (w * v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_le_hyp_10988, core_arithmetic_eq_lem_15176⟩ := hg
  have h1 : IsArtinGaloisExistsPred56 j (c * c' * (f * g)) := by
    convert matrix_linear_eq_lem_13716 j hcf hcg using 1; ring
  refine ⟨c * c', matrix_linear_eq_lem_13716 j hc hc', h1,
    by rw [matrix_linear_eq_lem_12508 j hc hc', map_mul]; exact mul_ne_zero hc0 h_le_hyp_10988, ?_⟩
  rw [matrix_linear_eq_lem_12102 j (show c * c' * (f * g) = c * f * (c' * g) by ring) h1 (matrix_linear_eq_lem_13716 j hcf hcg),
      matrix_linear_eq_lem_12508 j hcf hcg,
    matrix_linear_eq_lem_12508 j hc hc']
  simp only [map_mul, hw, core_arithmetic_eq_lem_15176]; ring

lemma Val.const (hχ : χ.comp (algebraMap k (regularOff j)) = σ) (a : k) :
    Val j χ (algebraMap k K a) (σ a) := by
  have := Val.matrix_linear_eq_lem_8810 (χ := χ) (matrix_linear_eq_lem_2036 j a)
  rwa [matrix_linear_eq_lem_10912, ← RingHom.comp_apply, hχ] at this

end PolynomialRingsNs1928
end MatrixLinearIntNs

namespace MatrixLinearIntNs
section h_step_hyp_14192
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {χ : regularOff j →+* ℂ} {σ : k →+* ℂ}

lemma Val.mvpoly_poly_eq_lem (hχ : χ.comp (algebraMap k (regularOff j)) = σ) : Val j χ 1 1 := by
  simpa using Val.const hχ 1

lemma Val.mvpoly_poly_eq_lem_20 (hχ : χ.comp (algebraMap k (regularOff j)) = σ) : Val j χ 0 0 := by
  simpa using Val.const hχ 0

lemma Val.mvpoly_poly_eq_lem_14 (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {f : K} {w : ℂ} (h : Val j χ f w) :
    Val j χ (-f) (-w) := by
  simpa using (Val.const hχ (-1)).mul h

lemma Val.pow {f : K} {w : ℂ} (hχ : χ.comp (algebraMap k (regularOff j)) = σ) (h : Val j χ f w) (n
    : ℕ) :
    Val j χ (f ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using Val.mvpoly_poly_eq_lem hχ
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Val.core_arithmetic_eq_lem_90 {f : K} {w : ℂ} (hf : f ≠ 0) (h : Val j χ f w) (hw : w ≠ 0) : Val j χ f⁻¹ w⁻¹ := by
  obtain ⟨c, hc, hcf, hc0, hw'⟩ := h
  have hb : IsArtinGaloisExistsPred56 j (c * f * f⁻¹) := by rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one]
  refine ⟨c * f, hcf, hb, by rw [hw']; exact mul_ne_zero hw hc0, ?_⟩
  rw [matrix_linear_eq_lem_12102 j (show c * f * f⁻¹ = c by rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]) hb hc, hw']
  field_simp

lemma Val.matrix_linear_ne_zero_lem_206 (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {f : K} {w v : ℂ} (hf : f
    ≠ 0)
    (h : Val j χ f w) (h' : Val j χ f⁻¹ v) : w ≠ 0 := by
  have := h.mul h'
  rw [mul_inv_cancel₀ hf] at this
  have e := this.convex_measure_mem_lem_14 (Val.mvpoly_poly_eq_lem hχ)
  intro hw; rw [hw, zero_mul] at e; exact zero_ne_one e

lemma Val.witt_subspace_eq_of_mvpoly_poly_lem (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {x : K} {z : ℂ} (hx : Val j χ x z)
    (P : k[X]) : Val j χ (aeval x P) ((P.map σ).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (Val.const hχ a).mul (hx.pow hχ n)

lemma Val.matrix_linear_prop_lem_1124 (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {x φ : K} {z T : ℂ} (hx : Val j χ
    x z)
    (hφ : Val j χ φ T) (Q : k[X][X]) :
    Val j χ (Q.eval₂ (aeval x).toRingHom φ) ((Q.map (mapRingHom σ)).evalEval z T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add] using hp.add hq
  | monomial n a =>
    have := (Val.witt_subspace_eq_of_mvpoly_poly_lem hχ hx a).mul (hφ.pow hχ n)
    simpa [← C_mul_X_pow_eq_monomial, evalEval] using this

end h_step_hyp_14192
end MatrixLinearIntNs

namespace MatrixLinearIntNs
section Int
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {φ : K}

lemma matrix_linear_mem_lem_26 (P : ValuationSubring K) (h1 : ∀ a, algebraMap k K a ∈ P) (hφ : φ ∈ P) {f : K}
    (hf : IsIntegral (Algebra.adjoin k {φ}) f) : f ∈ P := by
  let S : Subalgebra k K := { P.toSubring with algebraMap_mem' := h1 }
  have hle : Algebra.adjoin k {φ} ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)
  obtain ⟨p, hm, hp⟩ := hf
  let ι : Algebra.adjoin k {φ} →+* P :=
    { toFun := fun r => ⟨r.1, hle r.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' :=
        rfl,
      map_add' := fun _ _ => rfl }
  have : IsIntegral P f := ⟨p.map ι, hm.map ι, by rw [eval₂_map]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P) (K := K)).1 this
  rw [← hy]; exact y.2

lemma matrix_linear_prop_lem_2126 (hφ : IsArtinGaloisExistsPred56 j φ) {f : K} (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    IsArtinGaloisExistsPred56 j f :=
  fun P h1 h2 => matrix_linear_mem_lem_26 P h1 (hφ P h1 h2) hf

lemma matrix_linear_prop_lem_186 (h_step_hyp_30152 : (j φ).order < 0) {f : K} (hf : IsArtinGaloisExistsPred56 j f) :
    IsIntegral (Algebra.adjoin k {φ}) f := by
  by_contra h
  have hR : f ∉ (integralClosure (Algebra.adjoin k {φ}) K).toSubring := h
  obtain ⟨V, h_subset_hyp_124, h_cont_hyp_40⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine h_cont_hyp_40 (hf V (fun a => h_subset_hyp_124 ?_) ⟨φ, h_subset_hyp_124 ?_, h_step_hyp_30152⟩)
  · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k {φ}) K a]
    exact Subalgebra.algebraMap_mem _ _
  · exact (isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ})))

lemma matrix_linear_exists_lem_192 (hφ : IsArtinGaloisExistsPred56 j φ)
    (polynomial_rings_eq_lem_148 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f))
    {c : K} (hc0 : c ≠ 0) : ∃ P : k[X], P ≠ 0 ∧ ∃ c', IsArtinGaloisExistsPred56 j c' ∧ c * c' = aeval φ P := by
  obtain ⟨d, hd, core_arithmetic_exists_lem_828, hint⟩ := polynomial_rings_eq_lem_148 c⁻¹
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  refine ⟨P, fun h => core_arithmetic_exists_lem_828 (by simp [h]), _, matrix_linear_prop_lem_2126 hφ hint, ?_⟩
  field_simp
  rfl

lemma matrix_linear_exists_lem_56 {σ : k →+* ℂ} (hφ : IsArtinGaloisExistsPred56 j φ)
    (val_fld_2332 : ∀ f : K, ∃ c, c ≠ 0 ∧ IsArtinGaloisExistsPred56 j c ∧ IsArtinGaloisExistsPred56 j (c * f))
    (log_height_le_lem_26 : ∀ c : K, c ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c', IsArtinGaloisExistsPred56 j c' ∧ c * c' = aeval φ P) (f : K) :
    ∃ E : Finset ℂ, ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ →
      χ (artin_galois_mem_lem_1148 j φ hφ) ∉ E → ∃ w, Val j χ f w := by
  obtain ⟨c, hc0, hc, hcf⟩ := val_fld_2332 f
  obtain ⟨P, hP, c', hc', hcc⟩ := log_height_le_lem_26 c hc0
  classical
  refine ⟨(P.map σ).roots.toFinset, fun χ hχ hT => ?_⟩
  have h_step_hyp_23500 : IsArtinGaloisExistsPred56 j (aeval φ P) := hcc ▸ matrix_linear_eq_lem_13716 j hc hc'
  have e1 := (Val.matrix_linear_eq_lem_8810 (χ := χ) h_step_hyp_23500).convex_measure_mem_lem_14 (Val.witt_subspace_eq_of_mvpoly_poly_lem hχ (Val.matrix_linear_eq_lem_8810 hφ) P)
  have e2 : χ (artin_galois_mem_lem_1148 j c hc) * χ (artin_galois_mem_lem_1148 j c' hc') = χ (artin_galois_mem_lem_1148 j (aeval φ P) h_step_hyp_23500) := by
    rw [← map_mul, ← matrix_linear_eq_lem_12508]; exact congrArg χ (matrix_linear_eq_lem_12102 j hcc _ _)
  have coeff_ne_zero_of_val_lem : χ (artin_galois_mem_lem_1148 j (aeval φ P) h_step_hyp_23500) ≠ 0 := by
    rw [e1]; intro h0
    apply hT
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero_iff σ.injective |>.2 hP)]
    exact h0
  refine ⟨χ (artin_galois_mem_lem_1148 j (c * f) hcf) / χ (artin_galois_mem_lem_1148 j c hc), c, hc, hcf, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at e2; exact coeff_ne_zero_of_val_lem e2.symm
  · have : χ (artin_galois_mem_lem_1148 j c hc) ≠ 0 := by intro h0; rw [h0, zero_mul] at e2; exact coeff_ne_zero_of_val_lem e2.symm
    field_simp

end Int
end MatrixLinearIntNs


namespace MatrixLinearIntNs
section Chain
variable {k : Type} [Field k]

def derivDef_58 (Q : k[X][X]) : k[X][X] := ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

lemma deriv_supp_coeff_mem_lem_2 (Q : k[X][X]) (i : ℕ) : (derivDef_58 Q).coeff i = derivative (Q.coeff i) := by
  classical
  simp only [derivDef_58, finsetSum_coeff, coeff_monomial]
  by_cases h : i ∈ Q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h' => absurd h h'), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = i) => h (e ▸ hb))),
      notMem_support_iff.1 h,
      derivative_zero]

lemma deriv_eq_lem_418 (p q : k[X][X]) : derivDef_58 (p + q) = derivDef_58 p + derivDef_58 q := by ext1 i; simp [deriv_supp_coeff_mem_lem_2]

lemma deriv_coeff_lt_lem_16 (n : ℕ) (a : k[X]) : derivDef_58 (monomial n a) = monomial n (derivative a) := by
  ext1 i; simp only [deriv_supp_coeff_mem_lem_2, coeff_monomial]; split_ifs <;> simp

lemma log_card_sum_le_lem (D : Derivation k k⸨X⸩ k⸨X⸩) (u v : k⸨X⸩) (Q : k[X][X]) :
    D (Q.eval₂ (aeval u).toRingHom v) = (derivDef_58 Q).eval₂ (aeval u).toRingHom v * D u +
      (derivative Q).eval₂ (aeval u).toRingHom v * D v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, deriv_eq_lem_418, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eval₂_monomial, deriv_coeff_lt_lem_16, eval₂_monomial, derivative_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, smul_eq_mul, map_mul,
      map_natCast, nsmul_eq_mul]
    ring

lemma map_eval₂ {L : Type} [CommRing L] [Algebra k L] {K : Type} [Field K] [Algebra k K] (j : K
    →ₐ[k] L) (x φ : K) (Q : k[X][X]) :
    j (Q.eval₂ (aeval x).toRingHom φ) = Q.eval₂ (aeval (j x)).toRingHom (j φ) := by
  have h : (j : K →+* L).comp (aeval x).toRingHom = (aeval (j x)).toRingHom :=
    RingHom.ext fun p : k[X] => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact (aeval_algHom_apply j x p).symm
  calc j (Q.eval₂ (aeval x).toRingHom φ) = (j : K →+* L) (Q.eval₂ (aeval x).toRingHom φ) := rfl
    _ = Q.eval₂ ((j : K →+* L).comp (aeval x).toRingHom) (j φ) := hom_eval₂ _ _ _ _
    _ = _ := by rw [h]

end Chain

section Rel
variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev polynomial_rings_eq_of_mvpoly_poly_lem_288 (x ψ : K) (Q : k[X][X]) : K := Q.eval₂ (aeval x).toRingHom ψ

lemma poly_ne_zero_of_mvpoly_lem (x ψ : K) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 x ψ Q = 0 := by
  set d := finrank k⟮x⟯ K
  have hli : ¬ LinearIndependent k⟮x⟯ (fun i : Fin (d + 1) => ψ ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [d] at this
  obtain ⟨g, hg, i0, matrix_linear_eq_zero_lem_1390⟩ := Fintype.not_linearIndependent_iff.1 hli
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (g i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g i : K)).1 (g i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  let c : Fin (d + 1) → k[X] := fun i => r i * ∏ l ∈ Finset.univ.erase i, s l
  let Q : k[X][X] := ∑ i : Fin (d + 1), monomial (i : ℕ) (c i)
  have hS : ∏ l, aeval x (s l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hs l
  have hc : ∀ i, aeval x (c i) = (g i : K) * ∏ l, aeval x (s l) := by
    intro i
    simp only [c, map_mul, map_prod, hrs i, ← Finset.mul_prod_erase Finset.univ (fun l => aeval x
        (s l))
      (Finset.mem_univ i)]
    field_simp [hs i]
  have hcoeff : Q.coeff i0 = c i0 := by
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i0 (fun b _ hb => if_neg (fun e => hb (Fin.ext e))) (by simp), if_pos
        rfl]
  refine ⟨Q, fun h0 => ?_, ?_, ?_⟩
  · have : aeval x (c i0) = 0 := by rw [← hcoeff, h0, coeff_zero, map_zero]
    rw [hc] at this
    rcases mul_eq_zero.1 this with h | h
    · exact matrix_linear_eq_zero_lem_1390 (by exact_mod_cast h)
    · exact hS h
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · simp only [polynomial_rings_eq_of_mvpoly_poly_lem_288, Q, eval₂_finsetSum, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hc]
    have h2 : ∑ i, (g i : K) * ψ ^ (i : ℕ) = 0 := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hg; exact hg
    calc ∑ i, ((g i : K) * ∏ l, aeval x (s l)) * ψ ^ (i : ℕ)
        = (∑ i, (g i : K) * ψ ^ (i : ℕ)) * ∏ l, aeval x (s l) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2, zero_mul]

lemma finrank_deriv_nat_deg_ne_zero_lem [CharZero k] (x ψ : K) (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 x ψ Q = 0 ∧
      polynomial_rings_eq_of_mvpoly_poly_lem_288 x ψ (derivative Q) ≠ 0 := by
  classical
  have hex : ∃ m, ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ polynomial_rings_eq_of_mvpoly_poly_lem_288 x ψ Q = 0 := by
    obtain ⟨Q, hQ, -, he⟩ := poly_ne_zero_of_mvpoly_lem (k := k) x ψ
    exact ⟨_, Q, hQ, rfl, he⟩
  obtain ⟨Q, hQ, IsPolyCoeffNatDegLePred6, he⟩ := Nat.find_spec hex
  obtain ⟨Q', hQ', h_finrank_le_hyp_42, matrix_linear_eq_zero_lem_1192⟩ := poly_ne_zero_of_mvpoly_lem (k := k) x ψ
  refine ⟨Q, hQ, ?_, he, fun hd => ?_⟩
  · rw [IsPolyCoeffNatDegLePred6]; exact (Nat.find_min' hex ⟨Q', hQ', rfl, matrix_linear_eq_zero_lem_1192⟩).trans h_finrank_le_hyp_42
  · have hn : Q.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at he hQ
      simp only [polynomial_rings_eq_of_mvpoly_poly_lem_288, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
      have := (transcendental_iff_injective.1 hx) (he.trans (map_zero (aeval x)).symm)
      exact hQ (by rw [this, C_0])
    have hD : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
    have := natDegree_derivative_lt hn
    rw [IsPolyCoeffNatDegLePred6] at this
    exact absurd (Nat.find_min hex this) (not_not.2 ⟨_, hD, rfl, hd⟩)

end Rel
end MatrixLinearIntNs

namespace MatrixLinearIntNs
section Deriv
variable {k : Type} [Field k]

lemma deriv_ne_zero_lem_22 : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

lemma poly_deriv_ne_zero_of_mvpoly_lem [CharZero k] (f : k⸨X⸩) (h : f.order < 0) : LaurentSeries.derivative k f
    ≠ 0 := by
  intro h0
  have hf : f ≠ 0 := by intro e; rw [e, HahnSeries.order_zero] at h; exact lt_irrefl _ h
  have hc : f.coeff f.order ≠ 0 := fun e => hf (HahnSeries.coeff_order_eq_zero.1 e)
  have := congrArg (fun g : k⸨X⸩ => g.coeff (f.order - 1)) h0
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    Nat.cast_one, sub_add_cancel, Ring.choose_one_right, zsmul_eq_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (Int.cast_eq_zero.1 h1) (ne_of_lt h)
  · exact hc h1

variable {K : Type} [Field K] [Algebra k K]

lemma deriv_ne_zero_lem_18 [CharZero k] (D : Derivation k k⸨X⸩ k⸨X⸩) (hD : ∀ f, D f = LaurentSeries.derivative
    k f)
    (j : K →ₐ[k] k⸨X⸩) (x φ : K) (a : k) (h_step_hyp_34420 : j x = algebraMap k _ a + HahnSeries.single 1 1)
    (hφ : (j φ).order < 0) (Φ : k[X][X]) (h0 : polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ Φ = 0) (hT : polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ) ≠ 0) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ) ≠ 0 ∧ j (-(polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ)) / polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ)) * D (j φ) = 1 := by
  have hc := log_card_sum_le_lem D (j x) (j φ) Φ
  rw [← map_eval₂, ← map_eval₂, ← map_eval₂] at hc
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_288] at h0 hT
  rw [h0, map_zero, map_zero, h_step_hyp_34420, map_add, D.map_algebraMap, zero_add, hD, deriv_ne_zero_lem_22,
      mul_one] at hc
  have h_step_hyp_13790 : D (j φ) ≠ 0 := by rw [hD]; exact poly_deriv_ne_zero_of_mvpoly_lem _ hφ
  have h_step_hyp_26426 : j (polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ)) ≠ 0 := by
    intro e; exact hT ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  have hdx : polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ) ≠ 0 := by
    intro e
    simp only [polynomial_rings_eq_of_mvpoly_poly_lem_288] at e
    rw [e, map_zero, zero_add] at hc
    exact mul_ne_zero h_step_hyp_26426 h_step_hyp_13790 hc.symm
  refine ⟨hdx, ?_⟩
  have h_step_hyp_14274 : j (polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ)) ≠ 0 := by
    intro e; exact hdx ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  rw [map_div₀, map_neg]
  simp only [polynomial_rings_eq_of_mvpoly_poly_lem_288] at h_step_hyp_14274 h_step_hyp_26426 ⊢
  field_simp
  linear_combination hc

end Deriv
end MatrixLinearIntNs

namespace MatrixLinearIntNs
section Count
open scoped ENNReal

lemma count_2 {ι S : Type} (F : ι → ℝ≥0∞) (h : S → ℝ≥0∞) (pr : ι → S) (ρ : ι → ℂ) (q : S → ℂ[X]) (d
    : ℕ)
    (hq : ∀ s, q s ≠ 0 ∧ (q s).natDegree ≤ d) (witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ i, (q (pr i)).IsRoot (ρ i))
    (hinj : ∀ i i', pr i = pr i' → ρ i = ρ i' → i = i') (hF : ∀ i, F i ≤ h (pr i)) :
    ∑' i, F i ≤ d * ∑' s, h s := by
  classical
  let e : ι → Σ s : S, (q s).roots.toFinset := fun i =>
    ⟨pr i, ρ i, by rw [Multiset.mem_toFinset, mem_roots (hq _).1]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 i⟩
  have he : Function.Injective e := by
    intro i i' hii'
    exact hinj i i' (congrArg Sigma.fst hii')
      (congrArg (fun p : Σ s : S, (q s).roots.toFinset => (p.2 : ℂ)) hii')
  calc ∑' i, F i ≤ ∑' i, h (pr i) := ENNReal.tsum_le_tsum hF
    _ = ∑' i, (fun p : Σ s : S, (q s).roots.toFinset => h p.1) (e i) := rfl
    _ ≤ ∑' p : Σ s : S, (q s).roots.toFinset, h p.1 :=
      ENNReal.tsum_comp_le_tsum_of_injective he (fun p => h p.1)
    _ = ∑' s, ∑' _ : (q s).roots.toFinset, h s := ENNReal.tsum_sigma' _
    _ ≤ ∑' s, (d : ℝ≥0∞) * h s := by
      refine ENNReal.tsum_le_tsum fun s => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      gcongr
      rw [Fintype.card_coe]
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hq s).2)
    _ = d * ∑' s, h s := ENNReal.tsum_mul_left

lemma val_mem_lem_90 (P w G A B : ℂ) (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖P / w * (-A / B)‖ₑ ^ (2 : ℝ) = ‖P‖ₑ ^ 2 / ‖G‖ₑ * ‖A / B‖ₑ ^ 2 := by
  rw [ENNReal.rpow_two, ← hw, enorm_pow, neg_div, mul_neg, enorm_neg, enorm_mul, div_eq_mul_inv P,
    enorm_mul, enorm_inv hw0, mul_pow, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv (‖P‖ₑ ^ 2)]

end Count
end MatrixLinearIntNs

namespace MatrixLinearIntNs
section Rep
variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma rep (x α : K) [FiniteDimensional k⟮x⟯ K] (hα : k⟮x⟯⟮α⟯ = ⊤) (g : K) :
    ∃ (Q : k[X][X]) (B : k[X]), aeval x B ≠ 0 ∧ g * aeval x B = polynomial_rings_eq_of_mvpoly_poly_lem_288 x α Q := by
  have hint : IsIntegral k⟮x⟯ α := .of_finite _ _
  have hg : g ∈ Algebra.adjoin k⟮x⟯ {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  have hrep : ∀ i, ∃ r s : k[X], aeval x s ≠ 0 ∧ (P.coeff i : K) = aeval x r / aeval x s := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (P.coeff i : K)).1 (P.coeff
        i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by simp, ?_⟩; rw [hrs, hs, div_zero]; simp
    · exact ⟨r, s, hs, hrs⟩
  choose r s hs hrs using hrep
  classical
  set N := P.natDegree + 1
  refine ⟨∑ i ∈ Finset.range N, monomial i (r i * ∏ l ∈ (Finset.range N).erase i, s l),
    ∏ l ∈ Finset.range N, s l, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun l _ => hs l,
        ?_⟩
  have h1 : (aeval α P : K) = ∑ i ∈ Finset.range N, (P.coeff i : K) * α ^ i := by
    rw [aeval_eq_sum_range]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, N]
  simp only [AlgHom.toRingHom_eq_coe, polynomial_rings_eq_of_mvpoly_poly_lem_288, eval₂_finsetSum, eval₂_monomial, RingHom.coe_coe,
    map_mul, map_prod, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hrs i, ← Finset.mul_prod_erase (Finset.range N) (fun l => aeval x (s l)) hi]
  field_simp [hs i]

end Rep
end MatrixLinearIntNs

namespace MatrixLinearIntNs
section CoreArithmeticNs3032
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {σ : k →+* ℂ} {φ : K}

lemma Val.core_arithmetic_prop_lem_8 {χ : regularOff j →+* ℂ} (hχ : χ.comp (algebraMap k (regularOff j)) = σ) {ι : Type}
    (s : Finset ι) (f : ι → K) (w : ι → ℂ) (h : ∀ i ∈ s, Val j χ (f i) (w i)) :
    Val j χ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Val.mvpoly_poly_eq_lem_20 hχ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma complex_analytic_eq_lem_98 (hφ : IsArtinGaloisExistsPred56 j φ) (h_step_hyp_30152 : (j φ).order < 0)
    (hfin : Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)) :
    ∃ (n : ℕ) (gen : Fin n → K), (∀ l, IsArtinGaloisExistsPred56 j (gen l)) ∧
      ∀ f, IsArtinGaloisExistsPred56 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k {φ})
    (M := integralClosure (Algebra.adjoin k {φ}) K)
  refine ⟨n, fun l => (s l : K), fun l => matrix_linear_prop_lem_2126 hφ (s l).2, fun f hf => ?_⟩
  have hm : (⟨f, matrix_linear_prop_lem_186 h_step_hyp_30152 hf⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
      Submodule.span (Algebra.adjoin k {φ}) (Set.range s) := by rw [hs]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  have hc' : ∀ l, ∃ P : k[X], ((c l : Algebra.adjoin k {φ}) : K) = aeval φ P := by
    intro l
    have : ((c l : Algebra.adjoin k {φ}) : K) ∈ (aeval (R := k) φ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (c l).2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  choose P hP using hc'
  refine ⟨P, ?_⟩
  have := congrArg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hP l, Algebra.smul_def]
  rfl

lemma SurjStruct10 (hφ : IsArtinGaloisExistsPred56 j φ) {n : ℕ} (gen : Fin n → K)
    (hgen : ∀ f, IsArtinGaloisExistsPred56 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l)
    (hPL : ∀ y, y ∈ regularOff j ↔ ∃ f, IsArtinGaloisExistsPred56 j f ∧ j f = y)
    {χ₁ χ₂ : regularOff j →+* ℂ} (h₁ : χ₁.comp (algebraMap k (regularOff j)) = σ)
    (h₂ : χ₂.comp (algebraMap k (regularOff j)) = σ) (hT : χ₁ (artin_galois_mem_lem_1148 j φ hφ) = χ₂ (artin_galois_mem_lem_1148 j φ hφ))
    (v : Fin n → ℂ) (hv₁ : ∀ l, Val j χ₁ (gen l) (v l)) (hv₂ : ∀ l, Val j χ₂ (gen l) (v l)) : χ₁ =
        χ₂ := by
  ext ⟨y, hy⟩
  obtain ⟨f, hf, rfl⟩ := (hPL y).1 hy
  obtain ⟨P, hPf⟩ := hgen f hf
  have key : ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ →
      (∀ l, Val j χ (gen l) (v l)) →
      χ (artin_galois_mem_lem_1148 j f hf) = ∑ l, ((P l).map σ).eval (χ (artin_galois_mem_lem_1148 j φ hφ)) * v l := by
    intro χ hχ core_arithmetic_eq_lem_15176
    have h := Val.core_arithmetic_prop_lem_8 hχ Finset.univ (fun l => aeval φ (P l) * gen l) _
      (fun l _ => (Val.witt_subspace_eq_of_mvpoly_poly_lem hχ (Val.matrix_linear_eq_lem_8810 hφ) (P l)).mul (core_arithmetic_eq_lem_15176 l))
    rw [← hPf] at h
    exact (Val.matrix_linear_eq_lem_8810 hf).convex_measure_mem_lem_14 h
  show χ₁ (artin_galois_mem_lem_1148 j f hf) = χ₂ (artin_galois_mem_lem_1148 j f hf)
  rw [key χ₁ h₁ hv₁, key χ₂ h₂ hv₂, hT]

end CoreArithmeticNs3032
end MatrixLinearIntNs

namespace MatrixLinearIntNs
section Point
open scoped ENNReal
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {σ : k →+* ℂ}

lemma poly_eq_lem_314 (z r : ℂ) (P : ℂ[X][X]) : P.evalEval z r = (P.map (evalRingHom z)).eval
    r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval]

variable (j σ) in
def CoreArithmeticNs3170 (φ : K) (hφ : IsArtinGaloisExistsPred56 j φ) (T : ℂ) (g : K) : Prop :=
  ∀ χ : regularOff j →+* ℂ, χ.comp (algebraMap k (regularOff j)) = σ → χ (artin_galois_mem_lem_1148 j φ hφ) = T → ∃ w,
      Val j χ g w

lemma norm_sum_le_lem_2 (x y φ c f α : K) (hφ : IsArtinGaloisExistsPred56 j φ) (hc : IsArtinGaloisExistsPred56 j c) (hcf : IsArtinGaloisExistsPred56 j (c * f))
    (G p : k[X]) (Φ h_step_hyp_45036 : k[X][X]) (i0 CoreArithmeticNs646 : ℕ) {n : ℕ} (gen : Fin n → K) (h_step_hyp_49378 : Fin n → k[X][X])
    (CoreArithmeticNs1276 : Fin n → k[X]) (h_mem_hyp_4320 : y ^ 2 = aeval x G) (hy0 : y ≠ 0) (val_fld_2864 : polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ) ≠ 0)
    (h_step_hyp_62312 : polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ) ≠ 0) (hc0 : c ≠ 0)
    (hf : f = aeval x p / y * (-(polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ)) / polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ)))
    (hΦ : polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ Φ = 0) (h_step_hyp_19758 : polynomial_rings_eq_of_mvpoly_poly_lem_288 x α h_step_hyp_45036 = 0) (h_step_hyp_19510 : h_step_hyp_45036.natDegree ≤ CoreArithmeticNs646)
    (matrix_linear_eq_zero_lem_1390 : aeval x (h_step_hyp_45036.coeff i0) ≠ 0) (hB0 : ∀ l, aeval x (CoreArithmeticNs1276 l) ≠ 0)
    (hrep : ∀ l, gen l * aeval x (CoreArithmeticNs1276 l) = polynomial_rings_eq_of_mvpoly_poly_lem_288 x α (h_step_hyp_49378 l))
    (hgen : ∀ f, IsArtinGaloisExistsPred56 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l) (h_eq_hyp_8004 : ∀ l, IsArtinGaloisExistsPred56
        j (gen l))
    (hPL : ∀ y, y ∈ regularOff j ↔ ∃ f, IsArtinGaloisExistsPred56 j f ∧ j f = y) (T : ℂ)
    (convexMeasureDef_464 : CoreArithmeticNs3170 j σ φ hφ T x) (gy : CoreArithmeticNs3170 j σ φ hφ T y) (h_step_hyp_30280 : CoreArithmeticNs3170 j σ φ hφ T y⁻¹)
    (artinGaloisDef_1138 : CoreArithmeticNs3170 j σ φ hφ T (polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ))⁻¹) (artin_galois_eq_lem_2576 : CoreArithmeticNs3170 j σ φ hφ T (polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ))⁻¹)
    (gc : CoreArithmeticNs3170 j σ φ hφ T c⁻¹) (h_step_hyp_57498 : CoreArithmeticNs3170 j σ φ hφ T α) (submoduleDef_162 : CoreArithmeticNs3170 j σ φ hφ T (aeval x (h_step_hyp_45036.coeff
        i0))⁻¹)
    (matrix_linear_eq_of_cont_lem_18 : ∀ l, CoreArithmeticNs3170 j σ φ hφ T (aeval x (CoreArithmeticNs1276 l))⁻¹) :
    ∑' χ : {χ : regularOff j →+* ℂ // χ.comp (algebraMap k (regularOff j)) = σ ∧ χ (artin_galois_mem_lem_1148 j φ hφ) =
        T},
      ‖χ.1 (artin_galois_mem_lem_1148 j (c * f) hcf) / χ.1 (artin_galois_mem_lem_1148 j c hc)‖ₑ ^ (2 : ℝ) ≤
    CoreArithmeticNs646 * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
        (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((derivDef_58 Φ).map (mapRingHom
            σ)).evalEval z T ≠ 0},
      ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
        ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
          ((derivDef_58 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
  classical
  let ι := {χ : regularOff j →+* ℂ // χ.comp (algebraMap k (regularOff j)) = σ ∧ χ (artin_galois_mem_lem_1148 j φ hφ) = T}
  choose schemesCurvesDef_654 hz using fun χ : ι => convexMeasureDef_464 χ.1 χ.2.1 χ.2.2
  choose wittSubspaceDef_1018 hwy using fun χ : ι => gy χ.1 χ.2.1 χ.2.2
  choose h_step_hyp_14484 h_step_hyp_34632 using fun χ : ι => h_step_hyp_30280 χ.1 χ.2.1 χ.2.2
  choose h_mem_hyp_3980 h_mem_hyp_3222 using fun χ : ι => artinGaloisDef_1138 χ.1 χ.2.1 χ.2.2
  choose h_step_hyp_16262 h_step_hyp_2376 using fun χ : ι => artin_galois_eq_lem_2576 χ.1 χ.2.1 χ.2.2
  choose cont_eq_lem_72 hwc using fun χ : ι => gc χ.1 χ.2.1 χ.2.2
  choose rα h_step_hyp_29964 using fun χ : ι => h_step_hyp_57498 χ.1 χ.2.1 χ.2.2
  choose matrixLinearDef_1020 hwq using fun χ : ι => submoduleDef_162 χ.1 χ.2.1 χ.2.2
  choose h_step_hyp_51692 hwB using fun (χ : ι) l => matrix_linear_eq_of_cont_lem_18 l χ.1 χ.2.1 χ.2.2
  have h_step_hyp_44198 : ∀ χ : ι, Val j χ.1 φ T := fun χ => by
    have := Val.matrix_linear_eq_lem_8810 (χ := χ.1) hφ; rwa [χ.2.2] at this
  have h_eq_hyp_240 : ∀ χ : ι, (Φ.map (mapRingHom σ)).evalEval (schemesCurvesDef_654 χ) T = 0 := fun χ => by
    have h := Val.matrix_linear_prop_lem_1124 χ.2.1 (hz χ) (h_step_hyp_44198 χ) Φ
    rw [show Φ.eval₂ (aeval x).toRingHom φ = 0 from hΦ] at h
    exact h.convex_measure_mem_lem_14 (Val.mvpoly_poly_eq_lem_20 χ.2.1)
  have h_step_hyp_17190 : ∀ χ : ι, (derivative (Φ.map (mapRingHom σ))).evalEval (schemesCurvesDef_654 χ) T ≠ 0 := fun χ => by
    rw [derivative_map]
    exact Val.matrix_linear_ne_zero_lem_206 χ.2.1 val_fld_2864 (Val.matrix_linear_prop_lem_1124 χ.2.1 (hz χ) (h_step_hyp_44198 χ) _) (h_mem_hyp_3222 χ)
  have h_step_hyp_42100 : ∀ χ : ι, ((derivDef_58 Φ).map (mapRingHom σ)).evalEval (schemesCurvesDef_654 χ) T ≠ 0 := fun χ =>
    Val.matrix_linear_ne_zero_lem_206 χ.2.1 h_step_hyp_62312 (Val.matrix_linear_prop_lem_1124 χ.2.1 (hz χ) (h_step_hyp_44198 χ) _) (h_step_hyp_2376 χ)
  have hw0 : ∀ χ : ι, wittSubspaceDef_1018 χ ≠ 0 := fun χ => Val.matrix_linear_ne_zero_lem_206 χ.2.1 hy0 (hwy χ) (h_step_hyp_34632 χ)
  have hwG : ∀ χ : ι, wittSubspaceDef_1018 χ ^ 2 = (G.map σ).eval (schemesCurvesDef_654 χ) := fun χ => by
    have h := (hwy χ).pow χ.2.1 2
    rw [h_mem_hyp_4320] at h
    exact h.convex_measure_mem_lem_14 (Val.witt_subspace_eq_of_mvpoly_poly_lem χ.2.1 (hz χ) G)
  have hvf : ∀ χ : ι, Val j χ.1 f ((p.map σ).eval (schemesCurvesDef_654 χ) / wittSubspaceDef_1018 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (schemesCurvesDef_654 χ) T) /
        ((derivDef_58 Φ).map (mapRingHom σ)).evalEval (schemesCurvesDef_654 χ) T)) := fun χ => by
    have h1 := Val.matrix_linear_prop_lem_1124 χ.2.1 (hz χ) (h_step_hyp_44198 χ) (derivative Φ)
    have h2 := Val.matrix_linear_prop_lem_1124 χ.2.1 (hz χ) (h_step_hyp_44198 χ) (derivDef_58 Φ)
    have h3 := (Val.witt_subspace_eq_of_mvpoly_poly_lem χ.2.1 (hz χ) p).mul ((hwy χ).core_arithmetic_eq_lem_90 hy0 (hw0 χ))
    have h4 := (h1.mvpoly_poly_eq_lem_14 χ.2.1).mul (h2.core_arithmetic_eq_lem_90 h_step_hyp_62312 (h_step_hyp_42100 χ))
    rw [hf, derivative_map, div_eq_mul_inv, div_eq_mul_inv _ (polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivDef_58 Φ)), div_eq_mul_inv,
      div_eq_mul_inv (-_)]
    exact h3.mul h4
  have h_eq_hyp_4880 : ∀ χ : ι, χ.1 (artin_galois_mem_lem_1148 j (c * f) hcf) / χ.1 (artin_galois_mem_lem_1148 j c hc) = (p.map σ).eval (schemesCurvesDef_654 χ) / wittSubspaceDef_1018 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (schemesCurvesDef_654 χ) T) /
        ((derivDef_58 Φ).map (mapRingHom σ)).evalEval (schemesCurvesDef_654 χ) T) := fun χ => by
    have hc1 := Val.matrix_linear_ne_zero_lem_206 χ.2.1 hc0 (Val.matrix_linear_eq_lem_8810 hc) (hwc χ)
    have e := (Val.matrix_linear_eq_lem_8810 (χ := χ.1) hcf).convex_measure_mem_lem_14 ((Val.matrix_linear_eq_lem_8810 hc).mul (hvf χ))
    rw [e]; field_simp
  let S := {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
    (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((derivDef_58 Φ).map (mapRingHom σ)).evalEval z
        T ≠ 0}
  let CoreArithmeticNs2170 : ℂ → ℂ[X] := fun z => (h_step_hyp_45036.map (mapRingHom σ)).map (evalRingHom z)
  have hPz : ∀ χ : ι, CoreArithmeticNs2170 (schemesCurvesDef_654 χ) ≠ 0 := fun χ => by
    intro h0
    have h := congrArg (fun P : ℂ[X] => P.coeff i0) h0
    simp only [CoreArithmeticNs2170, coeff_map, coeff_zero, coe_evalRingHom, coe_mapRingHom] at h
    exact Val.matrix_linear_ne_zero_lem_206 χ.2.1 matrix_linear_eq_zero_lem_1390 (Val.witt_subspace_eq_of_mvpoly_poly_lem χ.2.1 (hz χ) _) (hwq χ) h
  refine count_2 (ι := ι) (S := S) _ _ (fun χ => ⟨schemesCurvesDef_654 χ, h_eq_hyp_240 χ, h_step_hyp_17190 χ, h_step_hyp_42100 χ⟩) rα
    (fun z => if CoreArithmeticNs2170 z.1 ≠ 0 then CoreArithmeticNs2170 z.1 else 1) CoreArithmeticNs646 (fun z => ?_) (fun χ => ?_) (fun χ χ' h1 h2 =>
        ?_)
    (fun χ => ?_)
  · split_ifs with h
    · exact ⟨h, (natDegree_map_le).trans ((natDegree_map_le).trans h_step_hyp_19510)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · simp only [if_pos (hPz χ)]
    have h := Val.matrix_linear_prop_lem_1124 χ.2.1 (hz χ) (h_step_hyp_29964 χ) h_step_hyp_45036
    rw [show h_step_hyp_45036.eval₂ (aeval x).toRingHom α = 0 from h_step_hyp_19758] at h
    have := h.convex_measure_mem_lem_14 (Val.mvpoly_poly_eq_lem_20 χ.2.1)
    show ((h_step_hyp_45036.map (mapRingHom σ)).map (evalRingHom (schemesCurvesDef_654 χ))).eval (rα χ) = 0
    rw [← poly_eq_lem_314]
    exact this
  · have hz' : schemesCurvesDef_654 χ = schemesCurvesDef_654 χ' := congrArg Subtype.val h1
    have core_arithmetic_eq_lem_15176 : ∀ (ξ : ι), schemesCurvesDef_654 ξ = schemesCurvesDef_654 χ → rα ξ = rα χ → ∀ l, Val j ξ.1 (gen l)
        (((h_step_hyp_49378 l).map (mapRingHom σ)).evalEval (schemesCurvesDef_654 χ) (rα χ) / ((CoreArithmeticNs1276 l).map σ).eval (schemesCurvesDef_654 χ)) := by
      intro ξ e1 e2 l
      have hb := Val.matrix_linear_ne_zero_lem_206 ξ.2.1 (hB0 l) (Val.witt_subspace_eq_of_mvpoly_poly_lem ξ.2.1 (hz ξ) (CoreArithmeticNs1276 l)) (hwB ξ l)
      have h := (Val.matrix_linear_eq_lem_8810 (χ := ξ.1) (h_eq_hyp_8004 l)).mul (Val.witt_subspace_eq_of_mvpoly_poly_lem ξ.2.1 (hz ξ) (CoreArithmeticNs1276 l))
      rw [hrep l] at h
      have e := h.convex_measure_mem_lem_14 (Val.matrix_linear_prop_lem_1124 ξ.2.1 (hz ξ) (h_step_hyp_29964 ξ) (h_step_hyp_49378 l))
      rw [← e1, ← e2, ← e]
      field_simp
      exact Val.matrix_linear_eq_lem_8810 (h_eq_hyp_8004 l)
    exact Subtype.ext (SurjStruct10 hφ gen hgen hPL χ.2.1 χ'.2.1 (χ.2.2.trans χ'.2.2.symm) _
      (core_arithmetic_eq_lem_15176 χ rfl rfl) (core_arithmetic_eq_lem_15176 χ' hz'.symm h2.symm))
  · rw [h_eq_hyp_4880 χ, val_mem_lem_90 _ _ _ _ _ (hwG χ) (hw0 χ)]

end Point
end MatrixLinearIntNs

theorem MatrixLinearIntNs : IsWittSubspaceEqPred1018 := by
  intro val_fld_3536 matrix_deriv_coeff_eq_lem k K _ _ _ g G p x y a b j σ hgen hat hy h_sum_hyp_258
  have : CharZero k := RingHom.charZero σ
  have h_step_hyp_34420 := hat.1
  have h_inj_hyp_82 : Function.Injective j := (j : K →+* k⸨X⸩).injective
  have h_step_hyp_1992 : x ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    have h1 := congrArg (fun s : k⸨X⸩ => s.coeff 1) h_step_hyp_34420
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h1
  obtain ⟨h_step_hyp_19526, h_step_hyp_48654, -⟩ := hgen.2 x h_step_hyp_1992
  have := h_step_hyp_48654
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, h_step_hyp_34420, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  by_cases hη : aeval x p / y = 0
  · refine ⟨0, 0, 1, one_ne_zero, by simp [hη], ?_⟩
    simp
  have hy0 : y ≠ 0 := fun h => hη (by simp [h])
  obtain ⟨φ, hφ, h_step_hyp_30152⟩ := val_fld_3536.val_fld_2594 k K g j hgen ht
  obtain ⟨D, hD⟩ := val_fld_3536.leibniz k
  obtain ⟨Φ, -, h_step_hyp_29972, hΦ, h_mem_hyp_2332⟩ := MatrixLinearIntNs.finrank_deriv_nat_deg_ne_zero_lem x φ h_step_hyp_19526
  obtain ⟨h_diff_hyp_60, sumDef_264⟩ := MatrixLinearIntNs.deriv_ne_zero_lem_18 D hD j x φ a h_step_hyp_34420 h_step_hyp_30152 Φ hΦ h_mem_hyp_2332
  obtain ⟨-, -, val_fld_2332⟩ := val_fld_3536.card_le_of_prime_lem_16 k K g j hgen ht
  have h_step_hyp_27264 : ∀ f : K, ∃ c, c ≠ 0 ∧ IsArtinGaloisExistsPred56 j c ∧ IsArtinGaloisExistsPred56 j (c * f) := fun f => by
    obtain ⟨c, h1, h2, h3⟩ := val_fld_2332 f; exact ⟨c, h1, h2, h3⟩
  set f := aeval x p / y * (-(MatrixLinearIntNs.polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ)) /
    MatrixLinearIntNs.polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (MatrixLinearIntNs.derivDef_58 Φ)) with hf
  obtain ⟨c, hc0, hc, hcf⟩ := h_step_hyp_27264 f
  have h_step_hyp_36236 : φ ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h_step_hyp_30152
    exact lt_irrefl 0 h_step_hyp_30152
  obtain ⟨h_step_hyp_51334, h_supp_eq_hyp_24, -⟩ := hgen.2 φ h_step_hyp_36236
  obtain ⟨h_step_hyp_16660, -, polynomial_rings_eq_lem_148, -, -⟩ := val_fld_3536.closure k K φ h_step_hyp_51334 h_supp_eq_hyp_24
  have log_height_le_lem_26 : ∀ c' : K, c' ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c'', IsArtinGaloisExistsPred56 j c'' ∧ c' * c'' = aeval φ P :=
    fun c' h => MatrixLinearIntNs.matrix_linear_exists_lem_192 hφ polynomial_rings_eq_lem_148 h
  obtain ⟨n, gen, h_eq_hyp_8004, h_step_hyp_46490⟩ := MatrixLinearIntNs.complex_analytic_eq_lem_98 hφ h_step_hyp_30152 h_step_hyp_16660
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k⟮x⟯ K
  choose h_step_hyp_49378 CoreArithmeticNs1276 hB0 hrep using fun l => MatrixLinearIntNs.rep x α hα (gen l)
  obtain ⟨h_step_hyp_45036, h_step_hyp_35944, h_step_hyp_38270, h_step_hyp_19758⟩ := MatrixLinearIntNs.poly_ne_zero_of_mvpoly_lem (k := k) x α
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ : ∃ i, h_step_hyp_45036.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact h_step_hyp_35944 (Polynomial.ext fun i => by simp [h i])
  have h_step_hyp_4400 : aeval x (h_step_hyp_45036.coeff i0) ≠ 0 := fun h =>
    matrix_linear_eq_zero_lem_1390 ((transcendental_iff_injective.1 h_step_hyp_19526) (h.trans (map_zero (aeval x)).symm))
  have hPL := (val_fld_3536.prime_abs_eq_lem k K g j hgen ht).1
  choose E hE using fun g' : K => MatrixLinearIntNs.matrix_linear_exists_lem_56 (σ := σ) hφ h_step_hyp_27264 log_height_le_lem_26 g'
  have good : ∀ g' T, T ∉ E g' → MatrixLinearIntNs.CoreArithmeticNs3170 j σ φ hφ T g' :=
    fun g' T hT χ hχ h_mem_hyp_2666 => hE g' χ hχ (h_mem_hyp_2666 ▸ hT)
  classical
  let h_step_hyp_39144 : Finset ℂ := E x ∪ E y ∪ E y⁻¹ ∪ E (MatrixLinearIntNs.polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (derivative Φ))⁻¹ ∪
    E (MatrixLinearIntNs.polynomial_rings_eq_of_mvpoly_poly_lem_288 x φ (MatrixLinearIntNs.derivDef_58 Φ))⁻¹ ∪ E c⁻¹ ∪ E α ∪ E (aeval x (h_step_hyp_45036.coeff i0))⁻¹ ∪
    Finset.univ.biUnion (fun l => E (aeval x (CoreArithmeticNs1276 l))⁻¹)
  refine ⟨MatrixLinearIntNs.artin_galois_mem_lem_1148 j φ hφ, MatrixLinearIntNs.artin_galois_mem_lem_1148 j (c * f) hcf, MatrixLinearIntNs.artin_galois_mem_lem_1148 j c hc, ?_,
      ?_, ?_⟩
  · intro h; apply hc0; apply h_inj_hyp_82; rw [map_zero]; exact congrArg Subtype.val h
  · show j c * j (aeval x p / y) = j (c * f) * LaurentSeries.derivative k (j φ) ^ 1
    rw [pow_one, ← hD, map_mul, hf, map_mul, mul_assoc, mul_assoc, sumDef_264, mul_one]
  · simp only [Nat.cast_one, div_one]
    set d := finrank k⟮x⟯ K
    have hΨ : ∀ i, ((MatrixLinearIntNs.derivDef_58 Φ).map (mapRingHom σ)).coeff i =
        derivative ((Φ.map (mapRingHom σ)).coeff i) := fun i => by
      simp [coeff_map, MatrixLinearIntNs.deriv_supp_coeff_mem_lem_2, derivative_map]
    have hmeas : Measurable fun z : ℂ => ‖(p.map σ).eval z‖ₑ ^ 2 / ‖(G.map σ).eval z‖ₑ := by
        fun_prop
    have hCA := matrix_deriv_coeff_eq_lem (Φ.map (mapRingHom σ)) ((MatrixLinearIntNs.derivDef_58 Φ).map (mapRingHom σ)) _ hΨ hmeas
    have h_step_hyp_34084 : MeasureTheory.volume (h_step_hyp_39144 : Set ℂ) = 0 := h_step_hyp_39144.finite_toSet.measure_zero _
    calc _ ≤ ∫⁻ T, (d : ℝ≥0∞) * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((MatrixLinearIntNs.derivDef_58 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((MatrixLinearIntNs.derivDef_58 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h_step_hyp_34084] with T hT
          simp only [h_step_hyp_39144, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
            Finset.coe_univ, Set.mem_univ, Finset.mem_coe, not_or, not_exists] at hT
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, core_arithmetic_eq_lem_23628⟩, h7⟩, h_dvd_hyp_98⟩, h_eq_hyp_32⟩ := hT
          exact MatrixLinearIntNs.norm_sum_le_lem_2 x y φ c f α hφ hc hcf G p Φ h_step_hyp_45036 i0 d gen h_step_hyp_49378 CoreArithmeticNs1276 hy hy0 h_mem_hyp_2332
              h_diff_hyp_60 hc0
            hf hΦ h_step_hyp_19758 h_step_hyp_38270 h_step_hyp_4400 hB0 hrep h_step_hyp_46490 h_eq_hyp_8004 hPL T (good _ _ h1) (good _ _ h2) (good _ _ h3)
            (good _ _ h4) (good _ _ h5) (good _ _ core_arithmetic_eq_lem_23628) (good _ _ h7) (good _ _ h_dvd_hyp_98)
            (fun l => good _ _ (h_eq_hyp_32 l trivial))
      _ = d * ∫⁻ T, ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((MatrixLinearIntNs.derivDef_58 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((MatrixLinearIntNs.derivDef_58 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 :=
          MeasureTheory.lintegral_const_mul' _ _ (by simp)
      _ ≤ d * ((Φ.map (mapRingHom σ)).natDegree * mass_2 (p.map σ) (G.map σ)) := by
          gcongr; exact hCA
      _ ≤ d * (d * mass_2 (p.map σ) (G.map σ)) := by
          gcongr; exact_mod_cast (natDegree_map_le).trans h_step_hyp_29972
      _ = (d : ℝ≥0∞) ^ 2 * mass_2 (p.map σ) (G.map σ) := by ring
      _ ≤ 1 := h_sum_hyp_258

end Arithmetic2.MilnorWood.ArtinGaloisNs490
