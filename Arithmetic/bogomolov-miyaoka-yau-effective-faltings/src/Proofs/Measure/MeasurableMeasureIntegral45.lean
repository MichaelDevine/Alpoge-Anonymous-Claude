import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968


namespace AuxNs5011
section aux_sym_9184
variable {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)

def aux_decl_910 (c : K) (hc : laurentAlgHomDef_5 j c) : regularOff_2 j := ⟨j c, Algebra.subset_adjoin ⟨c, hc, rfl⟩⟩

lemma aux_lem_2906 {a b : K} (ha : laurentAlgHomDef_5 j a) (hb : laurentAlgHomDef_5 j b) : laurentAlgHomDef_5 j (a + b) :=
  fun P h1 h2 => add_mem (ha P h1 h2) (hb P h1 h2)

lemma aux_lem_32565 {a b : K} (ha : laurentAlgHomDef_5 j a) (hb : laurentAlgHomDef_5 j b) : laurentAlgHomDef_5 j (a * b) :=
  fun P h1 h2 => mul_mem (ha P h1 h2) (hb P h1 h2)

lemma alg_hom_lem_37 (a : k) : laurentAlgHomDef_5 j (algebraMap k K a) := fun _ h1 _ => h1 a

lemma aux_lem_17853 : laurentAlgHomDef_5 j 1 := by simpa using alg_hom_lem_37 j (1 : k)

lemma aux_lem_21073 {a : K} (ha : laurentAlgHomDef_5 j a) : laurentAlgHomDef_5 j (-a) := fun P h1 h2 => neg_mem (ha P h1 h2)

lemma aux_eq_lem_14759 {a b : K} (ha : laurentAlgHomDef_5 j a) (hb : laurentAlgHomDef_5 j b) :
    aux_decl_910 j (a * b) (aux_lem_32565 j ha hb) = aux_decl_910 j a ha * aux_decl_910 j b hb := Subtype.ext (map_mul j a b)

lemma aux_eq_lem_8642 {a b : K} (ha : laurentAlgHomDef_5 j a) (hb : laurentAlgHomDef_5 j b) :
    aux_decl_910 j (a + b) (aux_lem_2906 j ha hb) = aux_decl_910 j a ha + aux_decl_910 j b hb := Subtype.ext (map_add j a b)

lemma alg_hom_eq_lem_319 (a : k) : aux_decl_910 j (algebraMap k K a) (alg_hom_lem_37 j a) = algebraMap k (regularOff_2 j)
    a :=
  Subtype.ext (j.commutes a)

lemma aux_eq_lem_14307 {a b : K} (h : a = b) (ha : laurentAlgHomDef_5 j a) (hb : laurentAlgHomDef_5 j b) : aux_decl_910 j a ha = aux_decl_910 j b hb
    := by
  subst h; rfl

def Val (χ : regularOff_2 j →+* ℂ) (f : K) (w : ℂ) : Prop :=
  ∃ (c : K) (hc : laurentAlgHomDef_5 j c) (hcf : laurentAlgHomDef_5 j (c * f)), χ (aux_decl_910 j c hc) ≠ 0 ∧
    χ (aux_decl_910 j (c * f) hcf) = w * χ (aux_decl_910 j c hc)

variable {j} {χ : regularOff_2 j →+* ℂ} {σ : k →+* ℂ}

lemma Val.aux_lem_392 {f : K} {w w' : ℂ} (h : Val j χ f w) (h' : Val j χ f w') : w = w' := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := h
  obtain ⟨c', hc', h_step_50498, h_step_39290, hw'⟩ := h'
  have e1 := aux_eq_lem_14759 j hcf hc'
  have e2 := aux_eq_lem_14759 j h_step_50498 hc
  have aux_sym_7858 : aux_decl_910 j (c * f * c') (aux_lem_32565 j hcf hc') = aux_decl_910 j (c' * f * c) (aux_lem_32565 j h_step_50498 hc) :=
    aux_eq_lem_14307 j (by ring) _ _
  rw [e1, e2] at aux_sym_7858
  have aux_sym_755 := congrArg χ aux_sym_7858
  rw [map_mul, map_mul, hw, hw'] at aux_sym_755
  have : (w - w') * (χ (aux_decl_910 j c hc) * χ (aux_decl_910 j c' hc')) = 0 := by linear_combination aux_sym_755
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hc0 h_step_39290)

lemma Val.aux_lem_20695 {f : K} (hf : laurentAlgHomDef_5 j f) : Val j χ f (χ (aux_decl_910 j f hf)) := by
  refine ⟨1, aux_lem_17853 j, by simpa using hf, ?_, ?_⟩
  · rw [aux_eq_lem_14307 j (map_one (algebraMap k K)).symm (aux_lem_17853 j) (alg_hom_lem_37 j 1), alg_hom_eq_lem_319];
      simp
  · rw [aux_eq_lem_14307 j (map_one (algebraMap k K)).symm (aux_lem_17853 j) (alg_hom_lem_37 j 1), alg_hom_eq_lem_319]
    simp only [map_one, mul_one]; exact congrArg χ (aux_eq_lem_14307 j (one_mul f) _ _)

lemma Val.add {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f + g) (w + v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_step_39290, aux_sym_6589⟩ := hg
  have h1 : laurentAlgHomDef_5 j (c * c' * (f + g)) := by
    convert aux_lem_2906 j (aux_lem_32565 j hcf hc') (aux_lem_32565 j hcg hc) using 1; ring
  refine ⟨c * c', aux_lem_32565 j hc hc', h1,
    by rw [aux_eq_lem_14759 j hc hc', map_mul]; exact mul_ne_zero hc0 h_step_39290, ?_⟩
  rw [aux_eq_lem_14307 j (show c * c' * (f + g) = c * f * c' + c' * g * c by ring) h1
    (aux_lem_2906 j (aux_lem_32565 j hcf hc') (aux_lem_32565 j hcg hc)), aux_eq_lem_8642 j (aux_lem_32565 j hcf hc')
        (aux_lem_32565 j hcg hc),
    aux_eq_lem_14759 j hcf hc', aux_eq_lem_14759 j hcg hc, aux_eq_lem_14759 j hc hc']
  simp only [map_add, map_mul, hw, aux_sym_6589]; ring

lemma Val.mul {f g : K} {w v : ℂ} (hf : Val j χ f w) (hg : Val j χ g v) : Val j χ (f * g) (w * v)
    := by
  obtain ⟨c, hc, hcf, hc0, hw⟩ := hf
  obtain ⟨c', hc', hcg, h_step_39290, aux_sym_6589⟩ := hg
  have h1 : laurentAlgHomDef_5 j (c * c' * (f * g)) := by
    convert aux_lem_32565 j hcf hcg using 1; ring
  refine ⟨c * c', aux_lem_32565 j hc hc', h1,
    by rw [aux_eq_lem_14759 j hc hc', map_mul]; exact mul_ne_zero hc0 h_step_39290, ?_⟩
  rw [aux_eq_lem_14307 j (show c * c' * (f * g) = c * f * (c' * g) by ring) h1 (aux_lem_32565 j hcf hcg),
      aux_eq_lem_14759 j hcf hcg,
    aux_eq_lem_14759 j hc hc']
  simp only [map_mul, hw, aux_sym_6589]; ring

lemma Val.const (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) (a : k) :
    Val j χ (algebraMap k K a) (σ a) := by
  have := Val.aux_lem_20695 (χ := χ) (alg_hom_lem_37 j a)
  rwa [alg_hom_eq_lem_319, ← RingHom.comp_apply, hχ] at this

end aux_sym_9184
end AuxNs5011

namespace AuxNs5011
section h_step_12514
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {χ : regularOff_2 j →+* ℂ} {σ : k →+* ℂ}

lemma Val.aux_sym_62 (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) : Val j χ 1 1 := by
  simpa using Val.const hχ 1

lemma Val.aux_sym_256 (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) : Val j χ 0 0 := by
  simpa using Val.const hχ 0

lemma Val.aux_sym_191 (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) {f : K} {w : ℂ} (h : Val j χ f w) :
    Val j χ (-f) (-w) := by
  simpa using (Val.const hχ (-1)).mul h

lemma Val.pow {f : K} {w : ℂ} (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) (h : Val j χ f w) (n
    : ℕ) :
    Val j χ (f ^ n) (w ^ n) := by
  induction n with
  | zero => simpa using Val.aux_sym_62 hχ
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma Val.aux_decl_130 {f : K} {w : ℂ} (hf : f ≠ 0) (h : Val j χ f w) (hw : w ≠ 0) : Val j χ f⁻¹ w⁻¹ := by
  obtain ⟨c, hc, hcf, hc0, hw'⟩ := h
  have hb : laurentAlgHomDef_5 j (c * f * f⁻¹) := by rwa [mul_assoc, mul_inv_cancel₀ hf, mul_one]
  refine ⟨c * f, hcf, hb, by rw [hw']; exact mul_ne_zero hw hc0, ?_⟩
  rw [aux_eq_lem_14307 j (show c * f * f⁻¹ = c by rw [mul_assoc, mul_inv_cancel₀ hf, mul_one]) hb hc, hw']
  field_simp

lemma Val.ne_zero_of_alg_hom_complex_lem_2 (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) {f : K} {w v : ℂ} (hf : f
    ≠ 0)
    (h : Val j χ f w) (h' : Val j χ f⁻¹ v) : w ≠ 0 := by
  have := h.mul h'
  rw [mul_inv_cancel₀ hf] at this
  have e := this.aux_lem_392 (Val.aux_sym_62 hχ)
  intro hw; rw [hw, zero_mul] at e; exact zero_ne_one e

lemma Val.aux_decl_80 (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) {x : K} {z : ℂ} (hx : Val j χ x z)
    (P : k[X]) : Val j χ (aeval x P) ((P.map σ).eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [← C_mul_X_pow_eq_monomial] using (Val.const hχ a).mul (hx.pow hχ n)

lemma Val.aeval_eval_of_poly_lem_3 (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) {x φ : K} {z T : ℂ} (hx : Val j χ
    x z)
    (hφ : Val j χ φ T) (Q : k[X][X]) :
    Val j χ (Q.eval₂ (aeval x).toRingHom φ) ((Q.map (mapRingHom σ)).evalEval z T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simpa [evalEval_add] using hp.add hq
  | monomial n a =>
    have := (Val.aux_decl_80 hχ hx a).mul (hφ.pow hχ n)
    simpa [← C_mul_X_pow_eq_monomial, evalEval] using this

end h_step_12514
end AuxNs5011

namespace AuxNs5011
section Int
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {φ : K}

lemma aux_sym_321 (P : ValuationSubring K) (h1 : ∀ a, algebraMap k K a ∈ P) (hφ : φ ∈ P) {f : K}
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

lemma aux_lem_27931 (hφ : laurentAlgHomDef_5 j φ) {f : K} (hf : IsIntegral (Algebra.adjoin k {φ}) f) :
    laurentAlgHomDef_5 j f :=
  fun P h1 h2 => aux_sym_321 P h1 (hφ P h1 h2) hf

lemma aux_lem_2558 (h_step_26621 : (j φ).order < 0) {f : K} (hf : laurentAlgHomDef_5 j f) :
    IsIntegral (Algebra.adjoin k {φ}) f := by
  by_contra h
  have hR : f ∉ (integralClosure (Algebra.adjoin k {φ}) K).toSubring := h
  obtain ⟨V, h_step_23143, h_step_6581⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hR
  refine h_step_6581 (hf V (fun a => h_step_23143 ?_) ⟨φ, h_step_23143 ?_, h_step_26621⟩)
  · rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k {φ}) K a]
    exact Subalgebra.algebraMap_mem _ _
  · exact (isIntegral_algebraMap (x := (⟨φ, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {φ})))

lemma poly_aeval_ne_zero_lem_6 (hφ : laurentAlgHomDef_5 j φ)
    (aux_sym_446 : ∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f))
    {c : K} (hc0 : c ≠ 0) : ∃ P : k[X], P ≠ 0 ∧ ∃ c', laurentAlgHomDef_5 j c' ∧ c * c' = aeval φ P := by
  obtain ⟨d, hd, aux_sym_6653, hint⟩ := aux_sym_446 c⁻¹
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
  obtain ⟨P, rfl⟩ := hd
  refine ⟨P, fun h => aux_sym_6653 (by simp [h]), _, aux_lem_27931 hφ hint, ?_⟩
  field_simp
  rfl

lemma ring_hom_alg_hom_eq_of_poly_lem {σ : k →+* ℂ} (hφ : laurentAlgHomDef_5 j φ)
    (aux_sym_3898 : ∀ f : K, ∃ c, c ≠ 0 ∧ laurentAlgHomDef_5 j c ∧ laurentAlgHomDef_5 j (c * f))
    (aux_sym_2075 : ∀ c : K, c ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c', laurentAlgHomDef_5 j c' ∧ c * c' = aeval φ P) (f : K) :
    ∃ E : Finset ℂ, ∀ χ : regularOff_2 j →+* ℂ, χ.comp (algebraMap k (regularOff_2 j)) = σ →
      χ (aux_decl_910 j φ hφ) ∉ E → ∃ w, Val j χ f w := by
  obtain ⟨c, hc0, hc, hcf⟩ := aux_sym_3898 f
  obtain ⟨P, hP, c', hc', hcc⟩ := aux_sym_2075 c hc0
  classical
  refine ⟨(P.map σ).roots.toFinset, fun χ hχ hT => ?_⟩
  have h_step_20811 : laurentAlgHomDef_5 j (aeval φ P) := hcc ▸ aux_lem_32565 j hc hc'
  have e1 := (Val.aux_lem_20695 (χ := χ) h_step_20811).aux_lem_392 (Val.aux_decl_80 hχ (Val.aux_lem_20695 hφ) P)
  have e2 : χ (aux_decl_910 j c hc) * χ (aux_decl_910 j c' hc') = χ (aux_decl_910 j (aeval φ P) h_step_20811) := by
    rw [← map_mul, ← aux_eq_lem_14759]; exact congrArg χ (aux_eq_lem_14307 j hcc _ _)
  have aux_sym_8036 : χ (aux_decl_910 j (aeval φ P) h_step_20811) ≠ 0 := by
    rw [e1]; intro h0
    apply hT
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero_iff σ.injective |>.2 hP)]
    exact h0
  refine ⟨χ (aux_decl_910 j (c * f) hcf) / χ (aux_decl_910 j c hc), c, hc, hcf, ?_, ?_⟩
  · intro h0; rw [h0, zero_mul] at e2; exact aux_sym_8036 e2.symm
  · have : χ (aux_decl_910 j c hc) ≠ 0 := by intro h0; rw [h0, zero_mul] at e2; exact aux_sym_8036 e2.symm
    field_simp

end Int
end AuxNs5011


namespace AuxNs5011
section Chain
variable {k : Type} [Field k]

def aux_sym_3501 (Q : k[X][X]) : k[X][X] := ∑ i ∈ Q.support, monomial i (derivative (Q.coeff i))

lemma coeff_eq_of_poly_lem_26 (Q : k[X][X]) (i : ℕ) : (aux_sym_3501 Q).coeff i = derivative (Q.coeff i) := by
  classical
  simp only [aux_sym_3501, finsetSum_coeff, coeff_monomial]
  by_cases h : i ∈ Q.support
  · rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun h' => absurd h h'), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun (e : b = i) => h (e ▸ hb))),
      notMem_support_iff.1 h,
      derivative_zero]

lemma eq_of_poly_lem_130 (p q : k[X][X]) : aux_sym_3501 (p + q) = aux_sym_3501 p + aux_sym_3501 q := by ext1 i; simp [coeff_eq_of_poly_lem_26]

lemma eq_of_poly_lem_313 (n : ℕ) (a : k[X]) : aux_sym_3501 (monomial n a) = monomial n (derivative a) := by
  ext1 i; simp only [coeff_eq_of_poly_lem_26, coeff_monomial]; split_ifs <;> simp

lemma aux_decl_49 (D : Derivation k k⸨X⸩ k⸨X⸩) (u v : k⸨X⸩) (Q : k[X][X]) :
    D (Q.eval₂ (aeval u).toRingHom v) = (aux_sym_3501 Q).eval₂ (aeval u).toRingHom v * D u +
      (derivative Q).eval₂ (aeval u).toRingHom v * D v := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, map_add, hp, hq, eq_of_poly_lem_130, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eval₂_monomial, eq_of_poly_lem_313, eval₂_monomial, derivative_monomial, eval₂_monomial,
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

abbrev aux_sym_2598 (x ψ : K) (Q : k[X][X]) : K := Q.eval₂ (aeval x).toRingHom ψ

lemma poly_ne_zero_lem_6 (x ψ : K) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ aux_sym_2598 x ψ Q = 0 := by
  set d := finrank k⟮x⟯ K
  have hli : ¬ LinearIndependent k⟮x⟯ (fun i : Fin (d + 1) => ψ ^ (i : ℕ)) := by
    intro h; have := h.fintype_card_le_finrank; simp [d] at this
  obtain ⟨g, hg, i0, aux_sym_8999⟩ := Fintype.not_linearIndependent_iff.1 hli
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
    · exact aux_sym_8999 (by exact_mod_cast h)
    · exact hS h
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  · simp only [aux_sym_2598, Q, eval₂_finsetSum, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hc]
    have h2 : ∑ i, (g i : K) * ψ ^ (i : ℕ) = 0 := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at hg; exact hg
    calc ∑ i, ((g i : K) * ∏ l, aeval x (s l)) * ψ ^ (i : ℕ)
        = (∑ i, (g i : K) * ψ ^ (i : ℕ)) * ∏ l, aeval x (s l) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h2, zero_mul]

lemma poly_finrank_ne_zero_lem_2 [CharZero k] (x ψ : K) (hx : Transcendental k x) [FiniteDimensional k⟮x⟯ K] :
    ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree ≤ finrank k⟮x⟯ K ∧ aux_sym_2598 x ψ Q = 0 ∧
      aux_sym_2598 x ψ (derivative Q) ≠ 0 := by
  classical
  have hex : ∃ m, ∃ Q : k[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ aux_sym_2598 x ψ Q = 0 := by
    obtain ⟨Q, hQ, -, he⟩ := poly_ne_zero_lem_6 (k := k) x ψ
    exact ⟨_, Q, hQ, rfl, he⟩
  obtain ⟨Q, hQ, aux_sym_8921, he⟩ := Nat.find_spec hex
  obtain ⟨Q', hQ', h_step_13311, aux_sym_7719⟩ := poly_ne_zero_lem_6 (k := k) x ψ
  refine ⟨Q, hQ, ?_, he, fun hd => ?_⟩
  · rw [aux_sym_8921]; exact (Nat.find_min' hex ⟨Q', hQ', rfl, aux_sym_7719⟩).trans h_step_13311
  · have hn : Q.natDegree ≠ 0 := by
      intro h0
      rw [eq_C_of_natDegree_eq_zero h0] at he hQ
      simp only [aux_sym_2598, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at he
      have := (transcendental_iff_injective.1 hx) (he.trans (map_zero (aeval x)).symm)
      exact hQ (by rw [this, C_0])
    have hD : derivative Q ≠ 0 := fun h => hn (derivative_eq_zero.1 h)
    have := natDegree_derivative_lt hn
    rw [aux_sym_8921] at this
    exact absurd (Nat.find_min hex this) (not_not.2 ⟨_, hD, rfl, hd⟩)

end Rel
end AuxNs5011

namespace AuxNs5011
section Deriv
variable {k : Type} [Field k]

lemma laurent_eq_lem_9 : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

lemma aux_ne_zero_lem_14 [CharZero k] (f : k⸨X⸩) (h : f.order < 0) : LaurentSeries.derivative k f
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

lemma ne_zero_of_derivation_poly_lem_2 [CharZero k] (D : Derivation k k⸨X⸩ k⸨X⸩) (hD : ∀ f, D f = LaurentSeries.derivative
    k f)
    (j : K →ₐ[k] k⸨X⸩) (x φ : K) (a : k) (h_step_30343 : j x = algebraMap k _ a + HahnSeries.single 1 1)
    (hφ : (j φ).order < 0) (Φ : k[X][X]) (h0 : aux_sym_2598 x φ Φ = 0) (hT : aux_sym_2598 x φ (derivative Φ) ≠ 0) :
    aux_sym_2598 x φ (aux_sym_3501 Φ) ≠ 0 ∧ j (-(aux_sym_2598 x φ (derivative Φ)) / aux_sym_2598 x φ (aux_sym_3501 Φ)) * D (j φ) = 1 := by
  have hc := aux_decl_49 D (j x) (j φ) Φ
  rw [← map_eval₂, ← map_eval₂, ← map_eval₂] at hc
  simp only [aux_sym_2598] at h0 hT
  rw [h0, map_zero, map_zero, h_step_30343, map_add, D.map_algebraMap, zero_add, hD, laurent_eq_lem_9,
      mul_one] at hc
  have h_step_12153 : D (j φ) ≠ 0 := by rw [hD]; exact aux_ne_zero_lem_14 _ hφ
  have h_step_23378 : j (aux_sym_2598 x φ (derivative Φ)) ≠ 0 := by
    intro e; exact hT ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  have hdx : aux_sym_2598 x φ (aux_sym_3501 Φ) ≠ 0 := by
    intro e
    simp only [aux_sym_2598] at e
    rw [e, map_zero, zero_add] at hc
    exact mul_ne_zero h_step_23378 h_step_12153 hc.symm
  refine ⟨hdx, ?_⟩
  have h_step_12580 : j (aux_sym_2598 x φ (aux_sym_3501 Φ)) ≠ 0 := by
    intro e; exact hdx ((map_eq_zero_iff j (RingHom.injective (j : K →+* k⸨X⸩))).1 e)
  rw [map_div₀, map_neg]
  simp only [aux_sym_2598] at h_step_12580 h_step_23378 ⊢
  field_simp
  linear_combination hc

end Deriv
end AuxNs5011

namespace AuxNs5011
section Count
open scoped ENNReal

lemma aux_decl_297 {ι S : Type} (F : ι → ℝ≥0∞) (h : S → ℝ≥0∞) (pr : ι → S) (ρ : ι → ℂ) (q : S → ℂ[X]) (d
    : ℕ)
    (hq : ∀ s, q s ≠ 0 ∧ (q s).natDegree ≤ d) (aux_sym_5102 : ∀ i, (q (pr i)).IsRoot (ρ i))
    (hinj : ∀ i i', pr i = pr i' → ρ i = ρ i' → i = i') (hF : ∀ i, F i ≤ h (pr i)) :
    ∑' i, F i ≤ d * ∑' s, h s := by
  classical
  let e : ι → Σ s : S, (q s).roots.toFinset := fun i =>
    ⟨pr i, ρ i, by rw [Multiset.mem_toFinset, mem_roots (hq _).1]; exact aux_sym_5102 i⟩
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

lemma aux_lem_32577 (P w G A B : ℂ) (hw : w ^ 2 = G) (hw0 : w ≠ 0) :
    ‖P / w * (-A / B)‖ₑ ^ (2 : ℝ) = ‖P‖ₑ ^ 2 / ‖G‖ₑ * ‖A / B‖ₑ ^ 2 := by
  rw [ENNReal.rpow_two, ← hw, enorm_pow, neg_div, mul_neg, enorm_neg, enorm_mul, div_eq_mul_inv P,
    enorm_mul, enorm_inv hw0, mul_pow, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv (‖P‖ₑ ^ 2)]

end Count
end AuxNs5011

namespace AuxNs5011
section Rep
variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma rep (x α : K) [FiniteDimensional k⟮x⟯ K] (hα : k⟮x⟯⟮α⟯ = ⊤) (g : K) :
    ∃ (Q : k[X][X]) (B : k[X]), aeval x B ≠ 0 ∧ g * aeval x B = aux_sym_2598 x α Q := by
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
  simp only [AlgHom.toRingHom_eq_coe, aux_sym_2598, eval₂_finsetSum, eval₂_monomial, RingHom.coe_coe,
    map_mul, map_prod, h1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hrs i, ← Finset.mul_prod_erase (Finset.range N) (fun l => aeval x (s l)) hi]
  field_simp [hs i]

end Rep
end AuxNs5011

namespace AuxNs5011
section AuxNs5165
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
  {σ : k →+* ℂ} {φ : K}

lemma Val.aux_sym_39 {χ : regularOff_2 j →+* ℂ} (hχ : χ.comp (algebraMap k (regularOff_2 j)) = σ) {ι : Type}
    (s : Finset ι) (f : ι → K) (w : ι → ℂ) (h : ∀ i ∈ s, Val j χ (f i) (w i)) :
    Val j χ (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Val.aux_sym_256 hχ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma aux_sym_1281 (hφ : laurentAlgHomDef_5 j φ) (h_step_26621 : (j φ).order < 0)
    (hfin : Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)) :
    ∃ (n : ℕ) (gen : Fin n → K), (∀ l, laurentAlgHomDef_5 j (gen l)) ∧
      ∀ f, laurentAlgHomDef_5 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Algebra.adjoin k {φ})
    (M := integralClosure (Algebra.adjoin k {φ}) K)
  refine ⟨n, fun l => (s l : K), fun l => aux_lem_27931 hφ (s l).2, fun f hf => ?_⟩
  have hm : (⟨f, aux_lem_2558 h_step_26621 hf⟩ : integralClosure (Algebra.adjoin k {φ}) K) ∈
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

lemma of_ring_hom_lem_181 (hφ : laurentAlgHomDef_5 j φ) {n : ℕ} (gen : Fin n → K)
    (hgen : ∀ f, laurentAlgHomDef_5 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l)
    (hPL : ∀ y, y ∈ regularOff_2 j ↔ ∃ f, laurentAlgHomDef_5 j f ∧ j f = y)
    {χ₁ χ₂ : regularOff_2 j →+* ℂ} (h₁ : χ₁.comp (algebraMap k (regularOff_2 j)) = σ)
    (h₂ : χ₂.comp (algebraMap k (regularOff_2 j)) = σ) (hT : χ₁ (aux_decl_910 j φ hφ) = χ₂ (aux_decl_910 j φ hφ))
    (v : Fin n → ℂ) (hv₁ : ∀ l, Val j χ₁ (gen l) (v l)) (hv₂ : ∀ l, Val j χ₂ (gen l) (v l)) : χ₁ =
        χ₂ := by
  ext ⟨y, hy⟩
  obtain ⟨f, hf, rfl⟩ := (hPL y).1 hy
  obtain ⟨P, hPf⟩ := hgen f hf
  have key : ∀ χ : regularOff_2 j →+* ℂ, χ.comp (algebraMap k (regularOff_2 j)) = σ →
      (∀ l, Val j χ (gen l) (v l)) →
      χ (aux_decl_910 j f hf) = ∑ l, ((P l).map σ).eval (χ (aux_decl_910 j φ hφ)) * v l := by
    intro χ hχ aux_sym_6589
    have h := Val.aux_sym_39 hχ Finset.univ (fun l => aeval φ (P l) * gen l) _
      (fun l _ => (Val.aux_decl_80 hχ (Val.aux_lem_20695 hφ) (P l)).mul (aux_sym_6589 l))
    rw [← hPf] at h
    exact (Val.aux_lem_20695 hf).aux_lem_392 h
  show χ₁ (aux_decl_910 j f hf) = χ₂ (aux_decl_910 j f hf)
  rw [key χ₁ h₁ hv₁, key χ₂ h₂ hv₂, hT]

end AuxNs5165
end AuxNs5011

namespace AuxNs5011
section Point
open scoped ENNReal
variable {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {σ : k →+* ℂ}

lemma eval_eq_lem_121 (z r : ℂ) (P : ℂ[X][X]) : P.evalEval z r = (P.map (evalRingHom z)).eval
    r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [evalEval_add, hp, hq]
  | monomial n a => simp [evalEval]

variable (j σ) in
def aux_sym_8606 (φ : K) (hφ : laurentAlgHomDef_5 j φ) (T : ℂ) (g : K) : Prop :=
  ∀ χ : regularOff_2 j →+* ℂ, χ.comp (algebraMap k (regularOff_2 j)) = σ → χ (aux_decl_910 j φ hφ) = T → ∃ w,
      Val j χ g w

lemma sum_lem_9 (x y φ c f α : K) (hφ : laurentAlgHomDef_5 j φ) (hc : laurentAlgHomDef_5 j c) (hcf : laurentAlgHomDef_5 j (c * f))
    (G p : k[X]) (Φ h_step_39767 : k[X][X]) (i0 aux_sym_1531 : ℕ) {n : ℕ} (gen : Fin n → K) (h_step_43710 : Fin n → k[X][X])
    (aux_sym_3305 : Fin n → k[X]) (h_step_55440 : y ^ 2 = aeval x G) (hy0 : y ≠ 0) (aux_sym_4786 : aux_sym_2598 x φ (derivative Φ) ≠ 0)
    (h_step_55178 : aux_sym_2598 x φ (aux_sym_3501 Φ) ≠ 0) (hc0 : c ≠ 0)
    (hf : f = aeval x p / y * (-(aux_sym_2598 x φ (derivative Φ)) / aux_sym_2598 x φ (aux_sym_3501 Φ)))
    (hΦ : aux_sym_2598 x φ Φ = 0) (h_step_17494 : aux_sym_2598 x α h_step_39767 = 0) (h_step_17269 : h_step_39767.natDegree ≤ aux_sym_1531)
    (aux_sym_8999 : aeval x (h_step_39767.coeff i0) ≠ 0) (hB0 : ∀ l, aeval x (aux_sym_3305 l) ≠ 0)
    (hrep : ∀ l, gen l * aeval x (aux_sym_3305 l) = aux_sym_2598 x α (h_step_43710 l))
    (hgen : ∀ f, laurentAlgHomDef_5 j f → ∃ P : Fin n → k[X], f = ∑ l, aeval φ (P l) * gen l) (h_step_46016 : ∀ l, laurentAlgHomDef_5
        j (gen l))
    (hPL : ∀ y, y ∈ regularOff_2 j ↔ ∃ f, laurentAlgHomDef_5 j f ∧ j f = y) (T : ℂ)
    (aux_sym_5889 : aux_sym_8606 j σ φ hφ T x) (gy : aux_sym_8606 j σ φ hφ T y) (h_step_26729 : aux_sym_8606 j σ φ hφ T y⁻¹)
    (aux_sym_7642 : aux_sym_8606 j σ φ hφ T (aux_sym_2598 x φ (derivative Φ))⁻¹) (aux_sym_2927 : aux_sym_8606 j σ φ hφ T (aux_sym_2598 x φ (aux_sym_3501 Φ))⁻¹)
    (gc : aux_sym_8606 j σ φ hφ T c⁻¹) (h_step_50890 : aux_sym_8606 j σ φ hφ T α) (aux_sym_5088 : aux_sym_8606 j σ φ hφ T (aeval x (h_step_39767.coeff
        i0))⁻¹)
    (aux_sym_9892 : ∀ l, aux_sym_8606 j σ φ hφ T (aeval x (aux_sym_3305 l))⁻¹) :
    ∑' χ : {χ : regularOff_2 j →+* ℂ // χ.comp (algebraMap k (regularOff_2 j)) = σ ∧ χ (aux_decl_910 j φ hφ) =
        T},
      ‖χ.1 (aux_decl_910 j (c * f) hcf) / χ.1 (aux_decl_910 j c hc)‖ₑ ^ (2 : ℝ) ≤
    aux_sym_1531 * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
        (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((aux_sym_3501 Φ).map (mapRingHom
            σ)).evalEval z T ≠ 0},
      ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
        ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
          ((aux_sym_3501 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
  classical
  let ι := {χ : regularOff_2 j →+* ℂ // χ.comp (algebraMap k (regularOff_2 j)) = σ ∧ χ (aux_decl_910 j φ hφ) = T}
  choose aux_sym_8275 hz using fun χ : ι => aux_sym_5889 χ.1 χ.2.1 χ.2.2
  choose aux_sym_10634 hwy using fun χ : ι => gy χ.1 χ.2.1 χ.2.2
  choose h_step_12776 h_step_30520 using fun χ : ι => h_step_26729 χ.1 χ.2.1 χ.2.2
  choose h_step_51267 h_step_41654 using fun χ : ι => aux_sym_7642 χ.1 χ.2.1 χ.2.2
  choose h_step_14325 h_step_2037 using fun χ : ι => aux_sym_2927 χ.1 χ.2.1 χ.2.2
  choose aux_sym_1733 hwc using fun χ : ι => gc χ.1 χ.2.1 χ.2.2
  choose rα h_step_26456 using fun χ : ι => h_step_50890 χ.1 χ.2.1 χ.2.2
  choose aux_sym_7043 hwq using fun χ : ι => aux_sym_5088 χ.1 χ.2.1 χ.2.2
  choose h_step_45774 hwB using fun (χ : ι) l => aux_sym_9892 l χ.1 χ.2.1 χ.2.2
  have h_step_39044 : ∀ χ : ι, Val j χ.1 φ T := fun χ => by
    have := Val.aux_lem_20695 (χ := χ.1) hφ; rwa [χ.2.2] at this
  have h_step_1519 : ∀ χ : ι, (Φ.map (mapRingHom σ)).evalEval (aux_sym_8275 χ) T = 0 := fun χ => by
    have h := Val.aeval_eval_of_poly_lem_3 χ.2.1 (hz χ) (h_step_39044 χ) Φ
    rw [show Φ.eval₂ (aeval x).toRingHom φ = 0 from hΦ] at h
    exact h.aux_lem_392 (Val.aux_sym_256 χ.2.1)
  have h_step_15173 : ∀ χ : ι, (derivative (Φ.map (mapRingHom σ))).evalEval (aux_sym_8275 χ) T ≠ 0 := fun χ => by
    rw [derivative_map]
    exact Val.ne_zero_of_alg_hom_complex_lem_2 χ.2.1 aux_sym_4786 (Val.aeval_eval_of_poly_lem_3 χ.2.1 (hz χ) (h_step_39044 χ) _) (h_step_41654 χ)
  have h_step_37133 : ∀ χ : ι, ((aux_sym_3501 Φ).map (mapRingHom σ)).evalEval (aux_sym_8275 χ) T ≠ 0 := fun χ =>
    Val.ne_zero_of_alg_hom_complex_lem_2 χ.2.1 h_step_55178 (Val.aeval_eval_of_poly_lem_3 χ.2.1 (hz χ) (h_step_39044 χ) _) (h_step_2037 χ)
  have hw0 : ∀ χ : ι, aux_sym_10634 χ ≠ 0 := fun χ => Val.ne_zero_of_alg_hom_complex_lem_2 χ.2.1 hy0 (hwy χ) (h_step_30520 χ)
  have hwG : ∀ χ : ι, aux_sym_10634 χ ^ 2 = (G.map σ).eval (aux_sym_8275 χ) := fun χ => by
    have h := (hwy χ).pow χ.2.1 2
    rw [h_step_55440] at h
    exact h.aux_lem_392 (Val.aux_decl_80 χ.2.1 (hz χ) G)
  have hvf : ∀ χ : ι, Val j χ.1 f ((p.map σ).eval (aux_sym_8275 χ) / aux_sym_10634 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (aux_sym_8275 χ) T) /
        ((aux_sym_3501 Φ).map (mapRingHom σ)).evalEval (aux_sym_8275 χ) T)) := fun χ => by
    have h1 := Val.aeval_eval_of_poly_lem_3 χ.2.1 (hz χ) (h_step_39044 χ) (derivative Φ)
    have h2 := Val.aeval_eval_of_poly_lem_3 χ.2.1 (hz χ) (h_step_39044 χ) (aux_sym_3501 Φ)
    have h3 := (Val.aux_decl_80 χ.2.1 (hz χ) p).mul ((hwy χ).aux_decl_130 hy0 (hw0 χ))
    have h4 := (h1.aux_sym_191 χ.2.1).mul (h2.aux_decl_130 h_step_55178 (h_step_37133 χ))
    rw [hf, derivative_map, div_eq_mul_inv, div_eq_mul_inv _ (aux_sym_2598 x φ (aux_sym_3501 Φ)), div_eq_mul_inv,
      div_eq_mul_inv (-_)]
    exact h3.mul h4
  have h_step_28292 : ∀ χ : ι, χ.1 (aux_decl_910 j (c * f) hcf) / χ.1 (aux_decl_910 j c hc) = (p.map σ).eval (aux_sym_8275 χ) / aux_sym_10634 χ *
      (-((derivative (Φ.map (mapRingHom σ))).evalEval (aux_sym_8275 χ) T) /
        ((aux_sym_3501 Φ).map (mapRingHom σ)).evalEval (aux_sym_8275 χ) T) := fun χ => by
    have hc1 := Val.ne_zero_of_alg_hom_complex_lem_2 χ.2.1 hc0 (Val.aux_lem_20695 hc) (hwc χ)
    have e := (Val.aux_lem_20695 (χ := χ.1) hcf).aux_lem_392 ((Val.aux_lem_20695 hc).mul (hvf χ))
    rw [e]; field_simp
  let S := {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
    (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧ ((aux_sym_3501 Φ).map (mapRingHom σ)).evalEval z
        T ≠ 0}
  let aux_sym_5771 : ℂ → ℂ[X] := fun z => (h_step_39767.map (mapRingHom σ)).map (evalRingHom z)
  have hPz : ∀ χ : ι, aux_sym_5771 (aux_sym_8275 χ) ≠ 0 := fun χ => by
    intro h0
    have h := congrArg (fun P : ℂ[X] => P.coeff i0) h0
    simp only [aux_sym_5771, coeff_map, coeff_zero, coe_evalRingHom, coe_mapRingHom] at h
    exact Val.ne_zero_of_alg_hom_complex_lem_2 χ.2.1 aux_sym_8999 (Val.aux_decl_80 χ.2.1 (hz χ) _) (hwq χ) h
  refine aux_decl_297 (ι := ι) (S := S) _ _ (fun χ => ⟨aux_sym_8275 χ, h_step_1519 χ, h_step_15173 χ, h_step_37133 χ⟩) rα
    (fun z => if aux_sym_5771 z.1 ≠ 0 then aux_sym_5771 z.1 else 1) aux_sym_1531 (fun z => ?_) (fun χ => ?_) (fun χ χ' h1 h2 =>
        ?_)
    (fun χ => ?_)
  · split_ifs with h
    · exact ⟨h, (natDegree_map_le).trans ((natDegree_map_le).trans h_step_17269)⟩
    · exact ⟨one_ne_zero, by simp⟩
  · simp only [if_pos (hPz χ)]
    have h := Val.aeval_eval_of_poly_lem_3 χ.2.1 (hz χ) (h_step_26456 χ) h_step_39767
    rw [show h_step_39767.eval₂ (aeval x).toRingHom α = 0 from h_step_17494] at h
    have := h.aux_lem_392 (Val.aux_sym_256 χ.2.1)
    show ((h_step_39767.map (mapRingHom σ)).map (evalRingHom (aux_sym_8275 χ))).eval (rα χ) = 0
    rw [← eval_eq_lem_121]
    exact this
  · have hz' : aux_sym_8275 χ = aux_sym_8275 χ' := congrArg Subtype.val h1
    have aux_sym_6589 : ∀ (ξ : ι), aux_sym_8275 ξ = aux_sym_8275 χ → rα ξ = rα χ → ∀ l, Val j ξ.1 (gen l)
        (((h_step_43710 l).map (mapRingHom σ)).evalEval (aux_sym_8275 χ) (rα χ) / ((aux_sym_3305 l).map σ).eval (aux_sym_8275 χ)) := by
      intro ξ e1 e2 l
      have hb := Val.ne_zero_of_alg_hom_complex_lem_2 ξ.2.1 (hB0 l) (Val.aux_decl_80 ξ.2.1 (hz ξ) (aux_sym_3305 l)) (hwB ξ l)
      have h := (Val.aux_lem_20695 (χ := ξ.1) (h_step_46016 l)).mul (Val.aux_decl_80 ξ.2.1 (hz ξ) (aux_sym_3305 l))
      rw [hrep l] at h
      have e := h.aux_lem_392 (Val.aeval_eval_of_poly_lem_3 ξ.2.1 (hz ξ) (h_step_26456 ξ) (h_step_43710 l))
      rw [← e1, ← e2, ← e]
      field_simp
      exact Val.aux_lem_20695 (h_step_46016 l)
    exact Subtype.ext (of_ring_hom_lem_181 hφ gen hgen hPL χ.2.1 χ'.2.1 (χ.2.2.trans χ'.2.2.symm) _
      (aux_sym_6589 χ rfl rfl) (aux_sym_6589 χ' hz'.symm h2.symm))
  · rw [h_step_28292 χ, aux_lem_32577 _ _ _ _ _ (hwG χ) (hw0 χ)]

end Point
end AuxNs5011

theorem AuxNs5011 : auxDef_8995 := by
  intro aux_sym_5945 aux_sym_741 k K _ _ _ g G p x y a b j σ hgen hat hy h_step_42243
  have : CharZero k := RingHom.charZero σ
  have h_step_30343 := hat.1
  have h_step_14177 : Function.Injective j := (j : K →+* k⸨X⸩).injective
  have h_step_1724 : x ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    have h1 := congrArg (fun s : k⸨X⸩ => s.coeff 1) h_step_30343
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply] at h1
  obtain ⟨h_step_17284, h_step_43058, -⟩ := hgen.2 x h_step_1724
  have := h_step_43058
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, h_step_30343, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  by_cases hη : aeval x p / y = 0
  · refine ⟨0, 0, 1, one_ne_zero, by simp [hη], ?_⟩
    simp
  have hy0 : y ≠ 0 := fun h => hη (by simp [h])
  obtain ⟨φ, hφ, h_step_26621⟩ := aux_sym_5945.aux_sym_4383 k K g j hgen ht
  obtain ⟨D, hD⟩ := aux_sym_5945.leibniz k
  obtain ⟨Φ, -, h_step_26462, hΦ, h_step_30361⟩ := AuxNs5011.poly_finrank_ne_zero_lem_2 x φ h_step_17284
  obtain ⟨h_step_34320, aux_sym_4336⟩ := AuxNs5011.ne_zero_of_derivation_poly_lem_2 D hD j x φ a h_step_30343 h_step_26621 Φ hΦ h_step_30361
  obtain ⟨-, -, aux_sym_3898⟩ := aux_sym_5945.aux_sym_7455 k K g j hgen ht
  have h_step_24109 : ∀ f : K, ∃ c, c ≠ 0 ∧ laurentAlgHomDef_5 j c ∧ laurentAlgHomDef_5 j (c * f) := fun f => by
    obtain ⟨c, h1, h2, h3⟩ := aux_sym_3898 f; exact ⟨c, h1, h2, h3⟩
  set f := aeval x p / y * (-(AuxNs5011.aux_sym_2598 x φ (derivative Φ)) /
    AuxNs5011.aux_sym_2598 x φ (AuxNs5011.aux_sym_3501 Φ)) with hf
  obtain ⟨c, hc0, hc, hcf⟩ := h_step_24109 f
  have h_step_31959 : φ ∉ (algebraMap k K).range := by
    rintro ⟨e, rfl⟩
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at h_step_26621
    exact lt_irrefl 0 h_step_26621
  obtain ⟨h_step_45455, h_step_27355, -⟩ := hgen.2 φ h_step_31959
  obtain ⟨h_step_14668, -, aux_sym_446, -, -⟩ := aux_sym_5945.closure k K φ h_step_45455 h_step_27355
  have aux_sym_2075 : ∀ c' : K, c' ≠ 0 → ∃ P : k[X], P ≠ 0 ∧ ∃ c'', laurentAlgHomDef_5 j c'' ∧ c' * c'' = aeval φ P :=
    fun c' h => AuxNs5011.poly_aeval_ne_zero_lem_6 hφ aux_sym_446 h
  obtain ⟨n, gen, h_step_46016, h_step_41060⟩ := AuxNs5011.aux_sym_1281 hφ h_step_26621 h_step_14668
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k⟮x⟯ K
  choose h_step_43710 aux_sym_3305 hB0 hrep using fun l => AuxNs5011.rep x α hα (gen l)
  obtain ⟨h_step_39767, h_step_31710, h_step_33796, h_step_17494⟩ := AuxNs5011.poly_ne_zero_lem_6 (k := k) x α
  obtain ⟨i0, aux_sym_8999⟩ : ∃ i, h_step_39767.coeff i ≠ 0 := by
    by_contra h; push Not at h; exact h_step_31710 (Polynomial.ext fun i => by simp [h i])
  have h_step_3861 : aeval x (h_step_39767.coeff i0) ≠ 0 := fun h =>
    aux_sym_8999 ((transcendental_iff_injective.1 h_step_17284) (h.trans (map_zero (aeval x)).symm))
  have hPL := (aux_sym_5945.aux_sym_2113 k K g j hgen ht).1
  choose E hE using fun g' : K => AuxNs5011.ring_hom_alg_hom_eq_of_poly_lem (σ := σ) hφ h_step_24109 aux_sym_2075 g'
  have good : ∀ g' T, T ∉ E g' → AuxNs5011.aux_sym_8606 j σ φ hφ T g' :=
    fun g' T hT χ hχ h_step_34301 => hE g' χ hχ (h_step_34301 ▸ hT)
  classical
  let h_step_34585 : Finset ℂ := E x ∪ E y ∪ E y⁻¹ ∪ E (AuxNs5011.aux_sym_2598 x φ (derivative Φ))⁻¹ ∪
    E (AuxNs5011.aux_sym_2598 x φ (AuxNs5011.aux_sym_3501 Φ))⁻¹ ∪ E c⁻¹ ∪ E α ∪ E (aeval x (h_step_39767.coeff i0))⁻¹ ∪
    Finset.univ.biUnion (fun l => E (aeval x (aux_sym_3305 l))⁻¹)
  refine ⟨AuxNs5011.aux_decl_910 j φ hφ, AuxNs5011.aux_decl_910 j (c * f) hcf, AuxNs5011.aux_decl_910 j c hc, ?_,
      ?_, ?_⟩
  · intro h; apply hc0; apply h_step_14177; rw [map_zero]; exact congrArg Subtype.val h
  · show j c * j (aeval x p / y) = j (c * f) * LaurentSeries.derivative k (j φ) ^ 1
    rw [pow_one, ← hD, map_mul, hf, map_mul, mul_assoc, mul_assoc, aux_sym_4336, mul_one]
  · simp only [Nat.cast_one, div_one]
    set d := finrank k⟮x⟯ K
    have hΨ : ∀ i, ((AuxNs5011.aux_sym_3501 Φ).map (mapRingHom σ)).coeff i =
        derivative ((Φ.map (mapRingHom σ)).coeff i) := fun i => by
      simp [coeff_map, AuxNs5011.coeff_eq_of_poly_lem_26, derivative_map]
    have hmeas : Measurable fun z : ℂ => ‖(p.map σ).eval z‖ₑ ^ 2 / ‖(G.map σ).eval z‖ₑ := by
        fun_prop
    have hCA := aux_sym_741 (Φ.map (mapRingHom σ)) ((AuxNs5011.aux_sym_3501 Φ).map (mapRingHom σ)) _ hΨ hmeas
    have h_step_30039 : MeasureTheory.volume (h_step_34585 : Set ℂ) = 0 := h_step_34585.finite_toSet.measure_zero _
    calc _ ≤ ∫⁻ T, (d : ℝ≥0∞) * ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((AuxNs5011.aux_sym_3501 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((AuxNs5011.aux_sym_3501 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 := by
          refine MeasureTheory.lintegral_mono_ae ?_
          filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h_step_30039] with T hT
          simp only [h_step_34585, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
            Finset.coe_univ, Set.mem_univ, Finset.mem_coe, not_or, not_exists] at hT
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, aux_sym_10106⟩, h7⟩, h_step_21241⟩, h_step_256⟩ := hT
          exact AuxNs5011.sum_lem_9 x y φ c f α hφ hc hcf G p Φ h_step_39767 i0 d gen h_step_43710 aux_sym_3305 hy hy0 h_step_30361
              h_step_34320 hc0
            hf hΦ h_step_17494 h_step_33796 h_step_3861 hB0 hrep h_step_41060 h_step_46016 hPL T (good _ _ h1) (good _ _ h2) (good _ _ h3)
            (good _ _ h4) (good _ _ h5) (good _ _ aux_sym_10106) (good _ _ h7) (good _ _ h_step_21241)
            (fun l => good _ _ (h_step_256 l trivial))
      _ = d * ∫⁻ T, ∑' z : {z | (Φ.map (mapRingHom σ)).evalEval z T = 0 ∧
            (derivative (Φ.map (mapRingHom σ))).evalEval z T ≠ 0 ∧
            ((AuxNs5011.aux_sym_3501 Φ).map (mapRingHom σ)).evalEval z T ≠ 0},
          ‖(p.map σ).eval z.1‖ₑ ^ 2 / ‖(G.map σ).eval z.1‖ₑ *
            ‖(derivative (Φ.map (mapRingHom σ))).evalEval z.1 T /
              ((AuxNs5011.aux_sym_3501 Φ).map (mapRingHom σ)).evalEval z.1 T‖ₑ ^ 2 :=
          MeasureTheory.lintegral_const_mul' _ _ (by simp)
      _ ≤ d * ((Φ.map (mapRingHom σ)).natDegree * aux_sym_127 (p.map σ) (G.map σ)) := by
          gcongr; exact hCA
      _ ≤ d * (d * aux_sym_127 (p.map σ) (G.map σ)) := by
          gcongr; exact_mod_cast (natDegree_map_le).trans h_step_26462
      _ = (d : ℝ≥0∞) ^ 2 * aux_sym_127 (p.map σ) (G.map σ) := by ring
      _ ≤ 1 := h_step_42243

end aux_sym_5167.aux_sym_7962.AuxNs1254
