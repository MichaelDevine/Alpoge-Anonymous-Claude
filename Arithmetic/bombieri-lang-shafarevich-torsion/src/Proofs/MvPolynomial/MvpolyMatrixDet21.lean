module

public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open UniqueFactorizationMonoid Matrix

namespace MvpolyMatrixNs50

variable {A : Type*} [CommRing A] {δ : ℕ}

def aux_sym_4365 (N : Submodule A (Fin δ → A)) : Set A :=
  {μ | ∃ B : Matrix (Fin δ) (Fin δ) A, (∀ k, (fun i => B i k) ∈ N) ∧ B.det = μ}

def auxDef_120 (N : Submodule A (Fin δ → A)) : Prop :=
  ∀ x : Fin δ → A, (∀ π : A, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ N) → x ∈ N

def aux_sym_5622 (q : A) (N : Submodule A (Fin δ → A)) : ℕ :=
  sInf {n | ∃ μ ∈ aux_sym_4365 N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ}

theorem subset_of_submodule_lem {N N' : Submodule A (Fin δ → A)} (h : N ≤ N') : aux_sym_4365 N ⊆ aux_sym_4365 N' :=
  fun _ ⟨B, hB, aux_sym_6395⟩ => ⟨B, fun k => h (hB k), aux_sym_6395⟩

theorem mem_of_matrix_lem_38 {N : Submodule A (Fin δ → A)} {B : Matrix (Fin δ) (Fin δ) A}
    (hB : ∀ k, (fun i => B i k) ∈ N) (c : Fin δ → A) : B *ᵥ c ∈ N := by
  have : B *ᵥ c = ∑ k, c k • fun i => B i k := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => N.smul_mem _ (hB k)

theorem mem_of_submodule_lem_108 {N : Submodule A (Fin δ → A)} {D : A} (hD : ∀ c, D • c ∈ N) : D ^ δ ∈ aux_sym_4365 N :=
  ⟨D • (1 : Matrix (Fin δ) (Fin δ) A), fun k => hD fun i => (1 : Matrix (Fin δ) (Fin δ) A) i k, by
    simp⟩

theorem of_submodule_lem_20 {q μ : A} {N : Submodule A (Fin δ → A)} (hμ : μ ∈ aux_sym_4365 N) : q ^ aux_sym_5622 q N ∣ μ := by
  by_contra h
  have h0 : μ ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have hpos : aux_sym_5622 q N ≠ 0 := by intro h'; rw [h', pow_zero] at h; exact h (one_dvd _)
  have : aux_sym_5622 q N ≤ aux_sym_5622 q N - 1 := Nat.sInf_le ⟨μ, hμ, h0, by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos)]⟩
  omega

variable [IsDomain A] [UniqueFactorizationMonoid A] [NormalizationMonoid A] [DecidableEq A]

theorem aux_le_lem_153 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {k : ℕ} (h : q ^ k ∣ D ^ δ) :
    k ≤ δ * (normalizedFactors D).count q := by
  have h_step_42409 := irreducible_of_normalized_factor q hq
  have h' := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k h_step_42409.ne_zero)
    (pow_ne_zero δ hD0)).1 h
  rw [h_step_42409.normalizedFactors_pow, normalize_normalized_factor q hq, normalizedFactors_pow] at h'
  have := Multiset.le_iff_count.1 h' q
  rwa [Multiset.count_replicate_self, Multiset.count_nsmul] at this

theorem ne_zero_of_submodule_lem_3 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : δ * (normalizedFactors D).count q ∈ {n | ∃ μ ∈ aux_sym_4365 N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ} :=
  ⟨D ^ δ, mem_of_submodule_lem_108 hD, pow_ne_zero δ hD0, fun h => by have := aux_le_lem_153 hD0 hq h; omega⟩

theorem le_of_submodule_lem_19 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : aux_sym_5622 q N ≤ δ * (normalizedFactors D).count q :=
  Nat.sInf_le (ne_zero_of_submodule_lem_3 hD0 hq hD)

theorem le_of_submodule_lem_12 {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N N' : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) (h : N ≤ N') : aux_sym_5622 q N' ≤ aux_sym_5622 q N := by
  obtain ⟨μ, hμ, h0, hdvd⟩ := Nat.sInf_mem ⟨_, ne_zero_of_submodule_lem_3 hD0 hq hD⟩
  exact Nat.sInf_le ⟨μ, subset_of_submodule_lem h hμ, h0, hdvd⟩

theorem lt_of_submodule_lem_2 {D : A} (hD0 : D ≠ 0) {N N' : Submodule A (Fin δ → A)} (hD : ∀ c, D • c ∈ N)
    (h_step_32556 : auxDef_120 N) (hle : N ≤ N') (aux_sym_8036 : ¬N' ≤ N) :
    ∃ q ∈ normalizedFactors D, aux_sym_5622 q N' < aux_sym_5622 q N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, h_step_15462, h_step_14239⟩ := SetLike.not_le_iff_exists.1 aux_sym_8036
  refine h_step_14239 (h_step_32556 x fun π hπ => ?_)
  by_cases h_step_34177 : π ∣ D
  swap
  · exact ⟨D, h_step_34177, hD x⟩
  obtain ⟨q, hq, h_step_14037⟩ := exists_mem_normalizedFactors_of_dvd hD0 hπ.irreducible h_step_34177
  have aux_sym_2439 : q ≠ 0 := (irreducible_of_normalized_factor q hq).ne_zero
  have aux_sym_6589 : aux_sym_5622 q N' = aux_sym_5622 q N := le_antisymm (le_of_submodule_lem_12 hD0 hq hD hle) (hcon q hq)
  obtain ⟨μ, ⟨B, hB, rfl⟩, -, hnd⟩ := Nat.sInf_mem ⟨_, ne_zero_of_submodule_lem_3 hD0 hq hD (N := N)⟩
  have aux_sym_2075 : ∀ k, q ^ aux_sym_5622 q N ∣ cramer B x k := by
    intro k
    rw [cramer_apply, ← aux_sym_6589]
    refine of_submodule_lem_20 ⟨B.updateCol k x, fun l => ?_, rfl⟩
    by_cases hl : l = k
    · subst hl
      convert h_step_15462 using 1
      funext i
      exact updateCol_self
    · convert hle (hB l) using 1
      funext i
      exact updateCol_ne hl
  choose d hd using aux_sym_2075
  obtain ⟨μ₀, hμ₀⟩ : q ^ aux_sym_5622 q N ∣ B.det := by
    rw [← aux_sym_6589]
    exact of_submodule_lem_20 (subset_of_submodule_lem hle ⟨B, hB, rfl⟩)
  refine ⟨μ₀, fun h => hnd ?_, ?_⟩
  · rw [hμ₀, pow_succ]
    exact mul_dvd_mul_left _ (h_step_14037.symm.dvd.trans h)
  · have hc : cramer B x = q ^ aux_sym_5622 q N • d := by
      funext k
      simp [hd k]
    have key : q ^ aux_sym_5622 q N • (μ₀ • x) = q ^ aux_sym_5622 q N • (B *ᵥ d) := by
      rw [smul_smul, ← hμ₀, ← mulVec_cramer, hc, mulVec_smul]
    rw [smul_right_injective (Fin δ → A) (pow_ne_zero _ aux_sym_2439) key]
    exact mem_of_matrix_lem_38 hB d

theorem card_multiset_le_of_submodule_lem {D : A} (hD0 : D ≠ 0) (N : ℕ → Submodule A (Fin δ → A)) (hmono : Monotone N)
    (hD : ∀ j c, D • c ∈ N j) (h_step_32556 : ∀ j, auxDef_120 (N j)) :
    ∃ j ≤ δ * Multiset.card (normalizedFactors D), N (j + 1) ≤ N j := by
  by_contra h
  push Not at h
  obtain ⟨T, hT⟩ : ∃ T, T = (normalizedFactors D).toFinset := ⟨_, rfl⟩
  set K := δ * Multiset.card (normalizedFactors D)
  have step : ∀ j ≤ K + 1, (∑ q ∈ T, aux_sym_5622 q (N j)) + j ≤ ∑ q ∈ T, aux_sym_5622 q (N 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hlt : (∑ q ∈ T, aux_sym_5622 q (N (j + 1))) < ∑ q ∈ T, aux_sym_5622 q (N j) :=
        Finset.sum_lt_sum (fun q hq => le_of_submodule_lem_12 hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD j) (hmono j.le_succ))
          (by
            obtain ⟨q, hq, hlt⟩ := lt_of_submodule_lem_2 hD0 (hD j) (h_step_32556 j) (hmono j.le_succ) (h j (by omega))
            exact ⟨q, hT ▸ Multiset.mem_toFinset.2 hq, hlt⟩)
      have := ih (by omega)
      omega
  have hbound : (∑ q ∈ T, aux_sym_5622 q (N 0)) ≤ K := by
    calc (∑ q ∈ T, aux_sym_5622 q (N 0)) ≤ ∑ q ∈ T, δ * (normalizedFactors D).count q :=
          Finset.sum_le_sum fun q hq => le_of_submodule_lem_19 hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD 0)
      _ = K := by rw [hT, ← Finset.mul_sum, Multiset.toFinset_sum_count_eq]
  have := step (K + 1) le_rfl
  omega

end MvpolyMatrixNs50

open MvPolynomial in
theorem mvpoly_card_le_lem_23 {τ K : Type*} [Field K] [NormalizationMonoid (MvPolynomial τ K)]
    {D : MvPolynomial τ K} (hD0 : D ≠ 0) : Multiset.card (normalizedFactors D) ≤ D.totalDegree := by
  have aux_sym_8921 : ∀ q : MvPolynomial τ K, Irreducible q → 1 ≤ q.totalDegree := by
    intro q hq
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hq.not_isUnit ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc : q.coeff 0 ≠ 0 := fun hc => hq.ne_zero (by rw [h0, hc, C_0])
    rw [h0]
    exact hc.isUnit.map C
  have key : ∀ s : Multiset (MvPolynomial τ K), (∀ q ∈ s, Irreducible q) →
      s.prod ≠ 0 ∧ Multiset.card s ≤ s.prod.totalDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      obtain ⟨h0, hle⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.prod_cons, Multiset.card_cons, totalDegree_mul_of_isDomain ha.ne_zero h0]
      exact ⟨mul_ne_zero ha.ne_zero h0, by have := aux_sym_8921 a ha; omega⟩
  obtain ⟨h0, hle⟩ := key _ fun q hq => irreducible_of_normalized_factor q hq
  obtain ⟨u, hu⟩ := prod_normalizedFactors hD0
  have := totalDegree_mul_of_isDomain h0 u.ne_zero
  rw [hu] at this
  omega

theorem aux_sym_466 : mvpolySubmoduleLinIndepDef := by
  intro τ L _ _ _ δ e D M hinj _ hD0 hmono he aux_sym_2075 h_step_39252
  classical
  let _ : NormalizationMonoid (MvPolynomial τ ℚ) :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid).toNormalizationMonoid
  let φ : (Fin δ → MvPolynomial τ ℚ) →ₗ[MvPolynomial τ ℚ] L :=
    { toFun := fun c => ∑ i, c i • e i
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  have hφ : ∀ c, φ c = ∑ i, c i • e i := fun _ => rfl
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := fun h => hD0 (hinj (h.trans (map_zero _).symm))
  have h_step_36715 : ∀ x y : L, D • x = D • y → x = y := by
    intro x y h
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact mul_left_cancel₀ hD' h
  have hF : ∀ j c, φ c ∈ M j := fun j c =>
    hmono (Nat.zero_le j) (by rw [hφ]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i))
  let N : ℕ → Submodule (MvPolynomial τ ℚ) (Fin δ → MvPolynomial τ ℚ) := fun j =>
    Submodule.comap φ (Submodule.map (D • LinearMap.id) (M j))
  have hN : ∀ j c, c ∈ N j ↔ ∃ x ∈ M j, D • x = φ c := by
    intro j c
    simp [N, Submodule.mem_comap, Submodule.mem_map]
  have h_step_24393 : Monotone N := fun i j hij c hc => by
    obtain ⟨x, hx, h⟩ := (hN i c).1 hc
    exact (hN j c).2 ⟨x, hmono hij hx, h⟩
  have h_step_22190 : ∀ j c, D • c ∈ N j := fun j c => (hN j _).2 ⟨φ c, hF j c, (map_smul φ D c).symm⟩
  have h_step_55553 : ∀ j, MvpolyMatrixNs50.auxDef_120 (N j) := by
    intro j c hc
    set x := (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * φ c
    have hx : D • x = φ c := by
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD', one_mul]
    refine (hN j c).2 ⟨x, aux_sym_2075 j x fun π hπ => ?_, hx⟩
    obtain ⟨a, ha, hac⟩ := hc π hπ
    obtain ⟨y, hy, hya⟩ := (hN j _).1 hac
    refine ⟨a, ha, ?_⟩
    have : y = a • x := h_step_36715 _ _ (by rw [hya, map_smul, ← hx, smul_comm])
    rw [← this]
    exact hy
  obtain ⟨j, hj, hle⟩ := MvpolyMatrixNs50.card_multiset_le_of_submodule_lem hD0 N h_step_24393 h_step_22190 h_step_55553
  refine ⟨j, hj.trans (Nat.mul_le_mul_left δ (mvpoly_card_le_lem_23 hD0)), fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (h_step_39252 (j + 1) x hx)
  obtain ⟨y, hy, hyc⟩ := (hN j c).1 (hle ((hN (j + 1) c).2 ⟨x, hx, by rw [hφ, hc]⟩))
  have hxy : y = x := h_step_36715 _ _ (by rw [hyc, hφ, hc])
  rw [← hxy]
  exact hy

end aux_sym_5167.AuxNs2876
