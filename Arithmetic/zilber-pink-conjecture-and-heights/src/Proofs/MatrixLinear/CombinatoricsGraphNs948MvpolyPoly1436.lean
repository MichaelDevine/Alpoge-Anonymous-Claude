import Mathlib
import Proofs.ArtinGalois.CombinatoricsGraphNs948MvpolyPolyStruct30

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial

section h_step_hyp_14270
variable {σ : Type} [DecidableEq σ]

def mvpolyPolyDef_1436 (a : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun i => X i + C (a i)

theorem matrix_linear_eq_of_mvpoly_poly_lem_62 (a : σ → ℂ) (p : MvPolynomial σ ℂ) : mvpolyPolyDef_1436 (-a) (mvpolyPolyDef_1436 a p) = p := by
  have h : (mvpolyPolyDef_1436 (-a)).comp (mvpolyPolyDef_1436 a) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, mvpolyPolyDef_1436, aeval_X, map_add, aeval_C, algebraMap_eq, Pi.neg_apply,
      map_neg, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun h p

theorem ideal_mem_of_mvpoly_poly_lem_56 (a b : σ → ℂ) (m : ℕ) (p : MvPolynomial σ ℂ)
    (hp : p ∈ Ideal.span (Set.range fun i => X i - C (a i)) ^ m) :
    mvpolyPolyDef_1436 b p ∈ Ideal.span (Set.range fun i => X i + C (b i) - C (a i)) ^ m := by
  have h1 := Ideal.mem_map_of_mem (mvpolyPolyDef_1436 b) hp
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h1
  convert h1 using 4
  funext i
  simp [mvpolyPolyDef_1436]

theorem mvpoly_poly_ideal_eq_lem_104 (a : σ → ℂ) :
    RingHom.ker (eval a : MvPolynomial σ ℂ →+* ℂ) = Ideal.span (Set.range fun i => X i - C (a i)) := by
  apply le_antisymm
  · intro p hp
    have key : ∀ p : MvPolynomial σ ℂ, p - C (eval a p) ∈ Ideal.span (Set.range fun i => X i - C (a i)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        have : p + q - C (eval a (p + q)) = (p - C (eval a p)) + (q - C (eval a q)) := by
          rw [map_add, map_add]; ring
        rw [this]
        exact add_mem hp hq
      | mul_X p i hp =>
        have : p * X i - C (eval a (p * X i)) = (p - C (eval a p)) * X i + C (eval a p) * (X i - C (a i)) := by
          rw [map_mul, eval_X, map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    have h0 : eval a p = 0 := hp
    simpa [h0] using key p
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

def mvpolyPolyDerivDef_26 (l : List σ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ := l.foldr (fun i Q => pderiv i Q) P

theorem deriv_eq_of_mvpoly_poly_lem_202 (i : σ) (l : List σ) (P : MvPolynomial σ ℂ) :
    mvpolyPolyDerivDef_26 (i :: l) P = pderiv i (mvpolyPolyDerivDef_26 l P) := rfl

theorem coeff_ne_zero_of_mvpoly_poly_lem_18 (Q : MvPolynomial σ ℂ) : ∀ (l : List σ) (ν : σ →₀ ℕ), ∃ n : ℕ, n ≠ 0 ∧
    (mvpolyPolyDerivDef_26 l Q).coeff ν = n * Q.coeff (ν + Multiset.toFinsupp (l : Multiset σ)) := by
  intro l
  induction l with
  | nil => intro ν; exact ⟨1, one_ne_zero, by simp [mvpolyPolyDerivDef_26]⟩
  | cons i l ih =>
    intro ν
    obtain ⟨n, hn, h⟩ := ih (ν + Finsupp.single i 1)
    refine ⟨n * (ν i + 1), by positivity, ?_⟩
    rw [deriv_eq_of_mvpoly_poly_lem_202, coeff_pderiv, h]
    have e : ν + Finsupp.single i 1 + Multiset.toFinsupp (l : Multiset σ) =
        ν + Multiset.toFinsupp ((i :: l : List σ) : Multiset σ) := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_assoc]
    rw [e]
    push_cast
    ring

theorem matrix_linear_eq_of_mvpoly_poly_lem_256 (a : σ → ℂ) (P : MvPolynomial σ ℂ) (l : List σ) :
    mvpolyPolyDerivDef_26 l (mvpolyPolyDef_1436 a P) = mvpolyPolyDef_1436 a (mvpolyPolyDerivDef_26 l P) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [deriv_eq_of_mvpoly_poly_lem_202, deriv_eq_of_mvpoly_poly_lem_202, ih]
    generalize mvpolyPolyDerivDef_26 l P = Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [mvpolyPolyDef_1436]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      have e1 : ∀ p' : MvPolynomial σ ℂ, mvpolyPolyDef_1436 a (p' * X j) = mvpolyPolyDef_1436 a p' * (X j + C (a j)) := by
        intro p'; simp [mvpolyPolyDef_1436]
      rw [e1, pderiv_mul, hp, pderiv_mul]
      by_cases hij : j = i
      · subst hij
        simp only [pderiv_X_self, pderiv_C, add_zero, mul_one, map_add, e1]
      · simp only [pderiv_X_of_ne hij, pderiv_C, add_zero, mul_zero, map_add, e1, map_zero]

theorem mvpoly_poly_abs_eq_zero_lem_12 (a : σ → ℂ) (Q : MvPolynomial σ ℂ) : eval 0 (mvpolyPolyDef_1436 a Q) = eval a Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_1436]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [mvpolyPolyDef_1436]

theorem matrix_linear_mem_of_mvpoly_poly_lem_54 (P : MvPolynomial σ ℂ) (a : σ → ℂ) (k : ℕ)
    (h : ∀ l : List σ, l.length < k → eval a (mvpolyPolyDerivDef_26 l P) = 0) : P ∈ RingHom.ker (eval a) ^ k := by
  have hQ : mvpolyPolyDef_1436 a P ∈ idealOfVars σ ℂ ^ k := by
    rw [mem_pow_idealOfVars_iff']
    intro μ hμ
    let l : List σ := (Finsupp.toMultiset μ).toList
    have hl : Multiset.toFinsupp (l : Multiset σ) = μ := by simp [l]
    have hlen : l.length = μ.degree := by
      simp only [l, Multiset.length_toList, Finsupp.card_toMultiset]
      rw [Finsupp.degree_apply]; rfl
    obtain ⟨n, hn, hc⟩ := coeff_ne_zero_of_mvpoly_poly_lem_18 (mvpolyPolyDef_1436 a P) l 0
    rw [zero_add, hl] at hc
    have h0 : (mvpolyPolyDerivDef_26 l (mvpolyPolyDef_1436 a P)).coeff 0 = 0 := by
      rw [← constantCoeff_eq, ← eval_zero, matrix_linear_eq_of_mvpoly_poly_lem_256, mvpoly_poly_abs_eq_zero_lem_12]
      exact h l (by omega)
    rw [hc] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn)
  have e0 : (Set.range fun i => (X i - C ((0 : σ → ℂ) i) : MvPolynomial σ ℂ)) = Set.range X := by simp
  have h4 := ideal_mem_of_mvpoly_poly_lem_56 (0 : σ → ℂ) (-a) k _ (by rw [e0]; exact hQ)
  rw [matrix_linear_eq_of_mvpoly_poly_lem_62] at h4
  have e1 : (Set.range fun i => (X i + C ((-a) i) - C ((0 : σ → ℂ) i) : MvPolynomial σ ℂ)) =
      Set.range fun i => X i - C (a i) := by
    congr 1
    funext i
    simp [sub_eq_add_neg]
  rw [e1] at h4
  rw [mvpoly_poly_ideal_eq_lem_104]
  exact h4

end h_step_hyp_14270

section h_step_hyp_63190
variable {σ : Type} [DecidableEq σ]

def mvpolyPolyIdealDef_120 (𝔇 : MvPolynomial σ ℂ) : List σ → MvPolynomial σ ℂ → MvPolynomial σ ℂ
  | [], P => P
  | i :: l, P => 𝔇 * pderiv i (mvpolyPolyIdealDef_120 𝔇 l P) - (l.length : MvPolynomial σ ℂ) * pderiv i 𝔇 * mvpolyPolyIdealDef_120 𝔇 l P

def IsMvpolyPolyIdealExistsPred124 (P : MvPolynomial σ ℂ) (n : ℕ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span {Q | ∃ l : List σ, l.length < n ∧ Q = mvpolyPolyDerivDef_26 l P}

theorem mvpoly_poly_ideal_le_lem_28 (P : MvPolynomial σ ℂ) (n : ℕ) : IsMvpolyPolyIdealExistsPred124 P n ≤ IsMvpolyPolyIdealExistsPred124 P (n + 1) :=
  Ideal.span_mono fun _ ⟨l, hl, hQ⟩ => ⟨l, by omega, hQ⟩

theorem mvpoly_poly_ideal_mem_lem_54 (P : MvPolynomial σ ℂ) (l : List σ) : mvpolyPolyDerivDef_26 l P ∈ IsMvpolyPolyIdealExistsPred124 P (l.length + 1) :=
  Ideal.subset_span ⟨l, by omega, rfl⟩

theorem deriv_mem_of_mvpoly_poly_lem_6 (P : MvPolynomial σ ℂ) (n : ℕ) (i : σ) :
    ∀ Q ∈ IsMvpolyPolyIdealExistsPred124 P n, pderiv i Q ∈ IsMvpolyPolyIdealExistsPred124 P (n + 1) := by
  intro Q hQ
  induction hQ using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨l, hl, rfl⟩ := hQ
    exact Ideal.subset_span ⟨i :: l, by simp; omega, rfl⟩
  | zero => simp
  | add Q Q' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c Q hQ h =>
    rw [smul_eq_mul, pderiv_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (mvpoly_poly_ideal_le_lem_28 P n hQ)) (Ideal.mul_mem_left _ _ h)

theorem matrix_linear_mem_of_mvpoly_poly_lem_160 (𝔇 P : MvPolynomial σ ℂ) : ∀ l : List σ,
    mvpolyPolyIdealDef_120 𝔇 l P - 𝔇 ^ l.length * mvpolyPolyDerivDef_26 l P ∈ IsMvpolyPolyIdealExistsPred124 P l.length := by
  intro l
  induction l with
  | nil => simp [mvpolyPolyIdealDef_120, mvpolyPolyDerivDef_26]
  | cons i l ih =>
    obtain ⟨n, hn⟩ : ∃ n, n = l.length := ⟨_, rfl⟩
    rw [← hn] at ih
    obtain ⟨E, hE⟩ : ∃ E, E = mvpolyPolyIdealDef_120 𝔇 l P - 𝔇 ^ n * mvpolyPolyDerivDef_26 l P := ⟨_, rfl⟩
    rw [← hE] at ih
    have key : mvpolyPolyIdealDef_120 𝔇 (i :: l) P - 𝔇 ^ (i :: l).length * mvpolyPolyDerivDef_26 (i :: l) P =
        𝔇 * pderiv i E + ((n : MvPolynomial σ ℂ) * 𝔇 ^ (n - 1) * pderiv i 𝔇 * 𝔇) * mvpolyPolyDerivDef_26 l P
          - (n : MvPolynomial σ ℂ) * pderiv i 𝔇 * mvpolyPolyIdealDef_120 𝔇 l P := by
      rw [hE]
      simp only [mvpolyPolyIdealDef_120, List.length_cons, deriv_eq_of_mvpoly_poly_lem_202, ← hn, map_sub, pderiv_mul, pderiv_pow]
      ring
    rw [key, List.length_cons, ← hn]
    have h_le_hyp_2016 : E ∈ IsMvpolyPolyIdealExistsPred124 P (n + 1) := mvpoly_poly_ideal_le_lem_28 P n ih
    have hdl : mvpolyPolyDerivDef_26 l P ∈ IsMvpolyPolyIdealExistsPred124 P (n + 1) := hn ▸ mvpoly_poly_ideal_mem_lem_54 P l
    have h_eq_hyp_5318 : mvpolyPolyIdealDef_120 𝔇 l P ∈ IsMvpolyPolyIdealExistsPred124 P (n + 1) := by
      have : mvpolyPolyIdealDef_120 𝔇 l P = E + 𝔇 ^ n * mvpolyPolyDerivDef_26 l P := by rw [hE]; ring
      rw [this]
      exact add_mem h_le_hyp_2016 (Ideal.mul_mem_left _ _ hdl)
    exact sub_mem (add_mem (Ideal.mul_mem_left _ _ (deriv_mem_of_mvpoly_poly_lem_6 P n i E ih))
      (Ideal.mul_mem_left _ _ hdl)) (Ideal.mul_mem_left _ _ h_eq_hyp_5318)

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_142 (𝔇 P : MvPolynomial σ ℂ) (a : σ → ℂ) (hD : eval a 𝔇 ≠ 0) (k : ℕ)
    (h : ∀ l : List σ, l.length < k → eval a (mvpolyPolyIdealDef_120 𝔇 l P) = 0) :
    ∀ l : List σ, l.length < k → eval a (mvpolyPolyDerivDef_26 l P) = 0 := by
  suffices H : ∀ n, ∀ l : List σ, l.length = n → n < k → eval a (mvpolyPolyDerivDef_26 l P) = 0 from
    fun l hl => H _ l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hk
    have matrix_eq_zero_lem_168 : IsMvpolyPolyIdealExistsPred124 P n ≤ RingHom.ker (eval a) := by
      rw [IsMvpolyPolyIdealExistsPred124, Ideal.span_le]
      rintro Q ⟨l', hl', rfl⟩
      exact ih _ hl' l' rfl (by omega)
    have h0 := matrix_linear_mem_of_mvpoly_poly_lem_160 𝔇 P l
    rw [hl] at h0
    have h1 : eval a (mvpolyPolyIdealDef_120 𝔇 l P - 𝔇 ^ n * mvpolyPolyDerivDef_26 l P) = 0 := matrix_eq_zero_lem_168 h0
    rw [map_sub, map_mul, map_pow, h l (by omega), zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hD)

theorem deriv_eq_of_mvpoly_poly_lem_164 {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (𝔇 : MvPolynomial σ ℂ)
    (δ : Derivation ℂ R R) (i : σ) (h1 : δ (x i) = aeval x 𝔇) (h2 : ∀ l ≠ i, δ (x l) = 0)
    (Q : MvPolynomial σ ℂ) : δ (aeval x Q) = aeval x (𝔇 * pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_mul]
    by_cases hij : j = i
    · subst hij
      rw [h1, pderiv_X_self]
      simp only [map_mul, map_add, smul_eq_mul, aeval_X, map_one]
      ring
    · rw [h2 j hij, pderiv_X_of_ne hij]
      simp only [map_mul, map_add, smul_eq_mul, aeval_X, map_zero, mul_zero, add_zero]
      ring

theorem matrix_linear_eq_of_mvpoly_poly_lem_348 {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (δ : σ → Derivation ℂ R R)
    (𝔇 : MvPolynomial σ ℂ) (diff_deriv_eq_lem_12 : ∀ i, δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0)
    (P : MvPolynomial σ ℂ) : ∀ l : List σ, CombinatoricsGraphNs300 x δ 𝔇 l (aeval x P) = aeval x (mvpolyPolyIdealDef_120 𝔇 l P) := by
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : CombinatoricsGraphNs300 x δ 𝔇 (i :: l) (aeval x P) = δ i (CombinatoricsGraphNs300 x δ 𝔇 l (aeval x P)) -
        ((l.length : R) * aeval x (pderiv i 𝔇)) * CombinatoricsGraphNs300 x δ 𝔇 l (aeval x P) := rfl
    rw [e, ih, deriv_eq_of_mvpoly_poly_lem_164 x 𝔇 (δ i) i (diff_deriv_eq_lem_12 i).1 (diff_deriv_eq_lem_12 i).2]
    simp only [mvpolyPolyIdealDef_120, map_sub, map_mul, map_natCast]

end h_step_hyp_63190

section h_step_hyp_1220
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R)

theorem matrix_linear_mem_lem_1986 (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    {k : ℕ} {F : R} (hF : F ∈ V k) : ∀ n, F ^ n ∈ V (k * n) := by
  intro n
  induction n with
  | zero => simpa using hV1
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact hmul _ _ _ ih _ hF

theorem sum_prod_mem_lem_90 (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hx : ∀ i, x i ∈ V 1) (μ : σ → ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using hV1
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := matrix_linear_mem_lem_1986 V hV1 hmul (hx j) (μ j)
    rw [one_mul] at this
    exact hmul _ _ _ this _ ih

theorem matrix_linear_mem_of_mvpoly_poly_lem_120 (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hx : ∀ i, x i ∈ V 1) {P : MvPolynomial σ ℂ} {D : ℕ} (hP : P.IsHomogeneous D) : aeval x P ∈ V D := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have IsPolyCoeffNatDegLePred6 : μ.degree = D := by
    by_contra h
    exact (mem_support_iff.1 hμ) (hP.coeff_eq_zero h)
  rw [← IsPolyCoeffNatDegLePred6, Finsupp.degree_apply]
  exact sum_prod_mem_lem_90 V x hV1 hmul hx μ μ.support

theorem mvpoly_poly_abs_le_lem_8 (ev : R →ₐ[ℂ] ℂ) (Q : MvPolynomial σ ℂ) : ev (aeval x Q) = eval (fun i => ev (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem sum_le_lem_916 {M : Type} [AddCommMonoid M] (f : ℕ → M) (c : ℕ) : ∀ B, c ≤ B →
    ∑ D ∈ Finset.range B, (if c ≤ D then f (D - c) else 0) = ∑ D ∈ Finset.range (B - c), f D := by
  intro B
  induction B with
  | zero => intro h; simp [Nat.le_zero.1 h]
  | succ B ih =>
    intro h
    rcases Nat.lt_or_ge B c with hB | hB
    · have hc : c = B + 1 := by omega
      subst hc
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_eq_zero fun D hD => by
        simp only [Finset.mem_range] at hD
        simp [show ¬ (B + 1 ≤ D) by omega]
    · rw [Finset.sum_range_succ, ih hB, if_pos hB, show B + 1 - c = (B - c) + 1 by omega, Finset.sum_range_succ]

theorem sum_mem_of_mvpoly_poly_lem_110 (p : MvPolynomial σ ℂ) (L : ℕ) (h : p.totalDegree < L) :
    ∑ D ∈ Finset.range L, homogeneousComponent D p = p := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show p.totalDegree + 1 ≤ L by omega))
    (fun D _ hD => homogeneousComponent_eq_zero D p (by simp only [Finset.mem_range] at hD; omega))]
  exact sum_homogeneousComponent _

theorem matrix_linear_prop_of_mvpoly_poly_lem_350 [Fintype σ] [IsDomain R] (hxi : Function.Injective (aeval x : MvPolynomial σ ℂ →ₐ[ℂ] R))
    (hV1 : 1 ∈ V 0) (hx : ∀ i, x i ∈ V 1) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0)
    (ν k : ℕ) (F : R) (hF : F ∈ V k) (hF0 : F ≠ 0)
    (hint : ∃ p : Polynomial (MvPolynomial σ ℂ), p.Monic ∧ p.eval₂ (aeval x).toRingHom F = 0)
    (h_mem_hyp_4110 : ∀ f : Fin (ν + 1) → R, ∃ P : Fin (ν + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0) :
    ∃ n, n ≤ ν ∧ ∃ N : MvPolynomial σ ℂ, N ≠ 0 ∧ N.IsHomogeneous (k * n) ∧ ∃ s : R, aeval x N = F * s := by
  classical
  letI : Algebra (MvPolynomial σ ℂ) R := (aeval x).toRingHom.toAlgebra
  have halg : ∀ q, algebraMap (MvPolynomial σ ℂ) R q = aeval x q := fun q => rfl
  have hint' : IsIntegral (MvPolynomial σ ℂ) F := hint
  have : Module.IsTorsionFree (MvPolynomial σ ℂ) R := Module.isTorsionFree_iff_algebraMap_injective.2 hxi
  obtain ⟨μ, h_step_hyp_50600⟩ : ∃ μ, μ = minpoly (MvPolynomial σ ℂ) F := ⟨_, rfl⟩
  have h_step_hyp_18768 : μ.Monic := h_step_hyp_50600 ▸ minpoly.monic hint'
  have h_ne_zero_hyp_366 : Polynomial.aeval F μ = 0 := h_step_hyp_50600 ▸ minpoly.aeval _ _
  obtain ⟨n, hn⟩ : ∃ n, n = μ.natDegree := ⟨_, rfl⟩
  obtain ⟨P, hP0, h_step_hyp_39192⟩ := h_mem_hyp_4110 (fun i => F ^ (i : ℕ))
  let g : Polynomial (MvPolynomial σ ℂ) := ∑ i : Fin (ν + 1), Polynomial.monomial (i : ℕ) (P i)
  have matrix_linear_mem_lem_2216 : ∀ i : Fin (ν + 1), g.coeff i = P i := by
    intro i
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hg0 : g ≠ 0 := by
    intro h0
    apply hP0
    funext i
    rw [← matrix_linear_mem_lem_2216 i, h0, Polynomial.coeff_zero]
    rfl
  have h_nat_deg_le_hyp_24 : g.natDegree ≤ ν := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  have constantH : Polynomial.aeval F g = 0 := by
    simp only [g, map_sum, Polynomial.aeval_monomial, halg]
    exact h_step_hyp_39192
  have hdvd : μ ∣ g := h_step_hyp_50600 ▸ minpoly.isIntegrallyClosed_dvd hint' constantH
  have h_le_hyp_6976 : n ≤ ν := hn ▸ (Polynomial.natDegree_le_of_dvd hdvd hg0).trans h_nat_deg_le_hyp_24
  let a : ℕ → MvPolynomial σ ℂ := fun j => μ.coeff j
  let b : ℕ → MvPolynomial σ ℂ := fun j => homogeneousComponent (k * (n - j)) (a j)
  let μ' : Polynomial (MvPolynomial σ ℂ) := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (b j)
  have h_coeff_hyp_6 : ∀ j, μ'.coeff j = if j ≤ n then b j else 0 := by
    intro j
    simp only [μ', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [Nat.lt_succ_iff]
  obtain ⟨CoreArithmeticNs1920, h_step_hyp_15548⟩ : ∃ CoreArithmeticNs1920, CoreArithmeticNs1920 = ∑ j ∈ Finset.range (n + 1), (a j).totalDegree := ⟨_, rfl⟩
  have h_lt_hyp_1186 : ∀ j ∈ Finset.range (n + 1), (a j).totalDegree ≤ CoreArithmeticNs1920 := fun j hj =>
    h_step_hyp_15548 ▸ Finset.single_le_sum (f := fun j => (a j).totalDegree) (fun _ _ => Nat.zero_le _) hj
  obtain ⟨B, hB⟩ : ∃ B, B = CoreArithmeticNs1920 + k * n + 1 := ⟨_, rfl⟩
  let w : ℕ → R := fun D => ∑ j ∈ Finset.range (n + 1),
    (if k * j ≤ D then aeval x (homogeneousComponent (D - k * j) (a j)) * F ^ j else 0)
  have hw : ∀ D, w D ∈ V D := by
    intro D
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with h
    · have h1 := matrix_linear_mem_of_mvpoly_poly_lem_120 V x hV1 hmul hx (homogeneousComponent_isHomogeneous (D - k * j) (a j))
      have h2 := hmul _ _ _ h1 _ (matrix_linear_mem_lem_1986 V hV1 hmul hF j)
      rwa [Nat.sub_add_cancel h] at h2
    · exact Submodule.zero_mem _
  have hsum : ∑ D ∈ Finset.range B, w D = Polynomial.aeval F μ := by
    simp only [w]
    rw [Finset.sum_comm]
    rw [Polynomial.aeval_eq_sum_range, ← hn]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hkj : k * j ≤ B := by
      have := Finset.mem_range.1 hj
      have : k * j ≤ k * n := Nat.mul_le_mul_left _ (by omega)
      rw [hB]; omega
    rw [sum_le_lem_916 (fun D => aeval x (homogeneousComponent D (a j)) * F ^ j) (k * j) B hkj]
    have matrix_linear_eq_lem_14132 : k * j ≤ k * n := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [← Finset.sum_mul, ← map_sum, sum_mem_of_mvpoly_poly_lem_110 (a j) _ (by have := h_lt_hyp_1186 j hj; omega),
      Algebra.smul_def, halg]
  have h_step_hyp_34528 : w (k * n) = 0 :=
    hind (Finset.range B) w hw (hsum.trans h_ne_zero_hyp_366) (k * n) (Finset.mem_range.2 (by rw [hB]; omega))
  have h_sum_eq_hyp_22 : Polynomial.aeval F μ' = 0 := by
    rw [← h_step_hyp_34528]
    simp only [μ', w, map_sum, Polynomial.aeval_monomial, halg]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [if_pos (Nat.mul_le_mul_left _ hj'), ← Nat.mul_sub]
  have core_arithmetic_prop_lem_3428 : b n = 1 := by
    simp only [b, a, Nat.sub_self, mul_zero, homogeneousComponent_zero]
    rw [hn, ← Polynomial.leadingCoeff, h_step_hyp_18768.leadingCoeff]
    simp
  have h_nat_deg_le_hyp_64 : μ'.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have h_step_hyp_3092 : μ'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h_nat_deg_le_hyp_64 (by rw [h_coeff_hyp_6, if_pos le_rfl, core_arithmetic_prop_lem_3428])
  have h_nat_deg_hyp_72 : μ'.natDegree = n := by
    apply le_antisymm h_nat_deg_le_hyp_64
    apply Polynomial.le_natDegree_of_ne_zero
    rw [h_coeff_hyp_6, if_pos le_rfl, core_arithmetic_prop_lem_3428]
    exact one_ne_zero
  have hc0 : μ'.coeff 0 = b 0 := by rw [h_coeff_hyp_6, if_pos (Nat.zero_le _)]
  refine ⟨n, h_le_hyp_6976, b 0, ?_, ?_, -(Polynomial.aeval F μ'.divX), ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ : Polynomial.X ∣ μ' := Polynomial.X_dvd_iff.2 (by rw [hc0]; exact h0)
    have h_step_hyp_23466 : q.Monic := Polynomial.Monic.of_mul_monic_left Polynomial.monic_X (hq ▸ h_step_hyp_3092)
    have h_eq_hyp_6618 : Polynomial.aeval F q = 0 := by
      have h1 := h_sum_eq_hyp_22
      rw [hq, map_mul, Polynomial.aeval_X] at h1
      exact (mul_eq_zero.1 h1).resolve_left hF0
    have artin_galois_exists_of_submodule_matrix_lem := h_step_hyp_50600 ▸ minpoly.min (MvPolynomial σ ℂ) F h_step_hyp_23466 h_eq_hyp_6618
    have h_step_hyp_9328 : μ'.natDegree = q.natDegree + 1 := by rw [hq, Polynomial.natDegree_X_mul h_step_hyp_23466.ne_zero]
    have := Polynomial.natDegree_le_natDegree artin_galois_exists_of_submodule_matrix_lem
    omega
  · show (homogeneousComponent (k * (n - 0)) (a 0)).IsHomogeneous (k * n)
    rw [Nat.sub_zero]
    exact homogeneousComponent_isHomogeneous _ _
  · have h := congrArg (Polynomial.aeval F) (Polynomial.X_mul_divX_add μ')
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, h_sum_eq_hyp_22, hc0, halg] at h
    rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact h

end h_step_hyp_1220

section h_step_hyp_47084

theorem matrix_linear_eq_lem_13748 : IsArtinGaloisEqPred920 := by
  intro h_step_hyp_46080 h_step_hyp_38290 e
  obtain ⟨c₀, hK⟩ := h_step_hyp_46080 e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d h_le_hyp_3060 A ev O T ν k F hF hJt h_mem_hyp_4110 hk hF0 hT
  classical
  obtain ⟨hai, -, h_step_hyp_12532, h_eq_hyp_5496⟩ := hK R V x δ 𝔇 d h_le_hyp_3060
  have hdom : IsDomain R := h_le_hyp_3060.dom.1
  obtain ⟨hV1, hx, hmul⟩ := h_le_hyp_3060.matrixLinearDef_1292
  have hint : ∃ p : Polynomial (MvPolynomial (Fin (e + 1)) ℂ), p.Monic ∧ p.eval₂ (aeval x).toRingHom F = 0 := by
    obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ : (matrixDetDef_42 x ⊤).IsIntegralElem F := h_le_hyp_3060.dom.2 F
    refine ⟨p.map (MvPolynomial.map (⊤ : Subring ℂ).subtype), matrix_linear_eq_lem_7668.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp using 2
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [matrixDetDef_42]
    · intro i
      simp [matrixDetDef_42]
  have hxi : Function.Injective (aeval x : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] R) := hai
  obtain ⟨n, h_le_hyp_6976, N, val_fld_4070, h_eq_hyp_7904, s, h_supp_mem_hyp_60⟩ := matrix_linear_prop_of_mvpoly_poly_lem_350 V x hxi hV1 hx hmul h_le_hyp_3060.ind ν k F hF hF0 hint
    (fun f => h_mem_hyp_4110 f (fun _ => Set.mem_univ _))
  have h_step_hyp_50254 : aeval x N ∈ V (k * n) := matrix_linear_mem_of_mvpoly_poly_lem_120 V x hV1 hmul hx h_eq_hyp_7904
  have h_step_hyp_9514 : aeval x 𝔇 ∈ V (d + 1) := matrix_linear_mem_of_mvpoly_poly_lem_120 V x hV1 hmul hx h_le_hyp_3060.mvpoly_poly_det_exists_lem_2.1
  have h_mem_hyp_1406 : ∀ b ∈ T, ∀ t : ℂ, t ≠ 0 → N ∈ RingHom.ker (eval fun i => ev b t (x i)) ^ k := by
    intro b hb t ht
    have hD : eval (fun i => ev b t (x i)) 𝔇 ≠ 0 := by
      rw [← mvpoly_poly_abs_le_lem_8 x (ev b t), hJt.hom b t (d + 1) _ h_step_hyp_9514]
      exact mul_ne_zero (pow_ne_zero _ ht) (hT b hb).1
    apply matrix_linear_mem_of_mvpoly_poly_lem_54
    apply matrix_linear_eq_zero_of_mvpoly_poly_lem_142 𝔇 N _ hD k
    intro l hl
    rw [← mvpoly_poly_abs_le_lem_8 x (ev b t), ← matrix_linear_eq_of_mvpoly_poly_lem_348 x δ 𝔇 (fun i => (h_le_hyp_3060.deriv_sum_eq_of_coeff_lem i).2) N l,
      hJt.hom b t _ _ (h_step_hyp_12532 (k * n) l _ h_step_hyp_50254)]
    have hO : aeval x N ∈ O b ((k - l.length - 1 + 1) + l.length) := by
      rw [show k - l.length - 1 + 1 + l.length = k by omega, h_supp_mem_hyp_60]
      exact Ideal.mul_mem_right _ _ (hT b hb).2
    have h1 := (h_eq_hyp_5496 A ev O hJt b (k * n) (k - l.length - 1 + 1) (aeval x N) h_step_hyp_50254).1 l hO
    rw [((hJt.ord b).2 _ _ h1).2, mul_zero]
  obtain ⟨r, hr⟩ : ∃ r, r = (e + 1) * n := ⟨_, rfl⟩
  let matrix_linear_nonempty_lem_12 : A × ℕ → Fin (e + 1) → ℂ := fun q i => ev q.1 ((q.2 : ℂ) + 1) (x i)
  let S : Finset (Fin (e + 1) → ℂ) := (T ×ˢ Finset.range (r + 1)).image matrix_linear_nonempty_lem_12
  have h_nat_deg_le_hyp_108 : N.totalDegree = k * n := h_eq_hyp_7904.totalDegree val_fld_4070
  obtain ⟨Ψ, h_eq_hyp_3550, h_step_hyp_27924, h_step_hyp_54450⟩ := h_step_hyp_38290 (Fin (e + 1)) S N k r val_fld_4070
    (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨polynomial_rings_eq_lem_774, -⟩ := Finset.mem_product.1 hq
      exact h_mem_hyp_1406 q.1 polynomial_rings_eq_lem_774 _ (Nat.cast_add_one_ne_zero q.2))
    (by rw [Fintype.card_fin, h_nat_deg_le_hyp_108, hr]; nlinarith)
  have hcomp : ∀ b ∈ T, ∀ j, ev b 1 (aeval x (homogeneousComponent j Ψ)) = 0 := by
    intro b hb
    let g : Polynomial ℂ := ∑ j ∈ Finset.range (r + 1),
      Polynomial.C (ev b 1 (aeval x (homogeneousComponent j Ψ))) * Polynomial.X ^ j
    have hg : g = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
        (f := fun t : Fin (r + 1) => ((t : ℕ) : ℂ) + 1)
      · intro t t' h
        simp only [add_left_inj, Nat.cast_inj] at h
        exact Fin.ext h
      · intro t
        simp only [g, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have h1 : ∀ j, ev b 1 (aeval x (homogeneousComponent j Ψ)) * (((t : ℕ) : ℂ) + 1) ^ j =
            ev b (((t : ℕ) : ℂ) + 1) (aeval x (homogeneousComponent j Ψ)) := by
          intro j
          rw [hJt.hom b (((t : ℕ) : ℂ) + 1) j _ (matrix_linear_mem_of_mvpoly_poly_lem_120 V x hV1 hmul hx (homogeneousComponent_isHomogeneous j Ψ)),
            mul_comm]
        simp only [h1]
        rw [← map_sum, ← map_sum, sum_mem_of_mvpoly_poly_lem_110 Ψ (r + 1) (by omega), mvpoly_poly_abs_le_lem_8 x]
        exact h_step_hyp_54450 _ (Finset.mem_image.2 ⟨(b, t), Finset.mem_product.2 ⟨hb, Finset.mem_range.2 t.2⟩, rfl⟩)
      · rw [Fintype.card_fin]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)) (Nat.lt_succ_self r)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    intro j
    by_cases hj : j ≤ r
    · have := congrArg (fun p => Polynomial.coeff p j) hg
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      simpa [Finset.sum_ite_eq, Nat.lt_succ_iff.2 hj] using this
    · rw [homogeneousComponent_eq_zero j Ψ (by omega), map_zero, map_zero]
  obtain ⟨j, hj⟩ : ∃ j, homogeneousComponent j Ψ ≠ 0 := by
    by_contra h
    push Not at h
    apply h_eq_hyp_3550
    rw [← sum_homogeneousComponent Ψ]
    exact Finset.sum_eq_zero fun j _ => h j
  have h_le_hyp_10940 : j ≤ r := by
    by_contra h
    exact hj (homogeneousComponent_eq_zero j Ψ (by omega))
  refine ⟨j, ?_, homogeneousComponent j Ψ, hj, homogeneousComponent_isHomogeneous j Ψ, fun b hb => hcomp b hb j⟩
  rw [hr] at h_le_hyp_10940
  exact h_le_hyp_10940.trans (Nat.mul_le_mul_left _ h_le_hyp_6976)

end h_step_hyp_47084

end PureShimura.CombinatoricsGraphNs948
