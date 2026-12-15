import Proofs.WittSubspace.PolynomialRingsNs340SuppLePred2
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private theorem witt_subspace_eq_lem_2814 {σ : Type} (c : σ → ℕ) (a : CombinatoricsGraphNs4 (fun _ : σ => n)) :
    deg_ne_lem p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb =>
    simp only [deg_ne_lem, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [deg_ne_lem, Finsupp.weight_single, val_iff_lem_160, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

private theorem witt_subspace_mem_lem_556 {σ : Type} (c : σ → ℕ) {x : ℤ}
    {Q : CoreArithmeticNs16 K (fun _ : σ => n)}
    (h : Q ∈ (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ IsSubmoduleAbsLePred p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h1
  have h2 : ((Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ)
      ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), witt_subspace_eq_lem_2814]
  exact mul_le_mul_of_nonneg_right h2 hp.le

private theorem witt_subspace_eq_lem_1220 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, Finset.mul_sum, mul_add,
    mul_left_comm]

private theorem witt_subspace_eq_lem_2030 {σ : Type} (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (Finsupp.single w (1 : ℤ)) a = a w := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.single_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h <;> simp_all

variable {ι φ : Type} {s : ℕ}

private def absDef_192 : PolynomialRingsStruct210 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

private theorem witt_subspace_prop_lem_560 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WittJetPolynomials.LinearRecurrenceNs54 (p := p) (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m
      (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
    ← map_intCast (C : K →+* CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n))]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 u _

omit [Fact p.Prime] in
private theorem witt_subspace_eq_lem_3030 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ m (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl l)) :=
  fun j _ => by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittJetPolynomials.mono_mem_lem_14 u (h j hj) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

omit [Fact p.Prime] in
private theorem witt_subspace_prop_lem_268 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(polynomialRingsDef_282, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ m (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [IsWittLtPred2, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittJetPolynomials.mono_mem_lem_14 u (h j hj) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

private theorem witt_subspace_prop_lem_70 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (m j : ℕ)
    (hν : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ j (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n)) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) (((n : ℤ) - 1) * γ) j
      (wittSumDef (ι := ι) (φ := φ) (s := s) p K n m) := by
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((witt_subspace_prop_lem_560 u j _).mul (hν.pow i)).core_arithmetic_eq_lem_216 (zero_add _)).mono (WittJetPolynomials.mono_mem_lem_14 u)
    (mul_le_mul_of_nonneg_right hi' hγ)

private theorem witt_subspace_prop_lem_508
    (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ) (h_step_hyp_60704 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι) (m j : ℕ)
    (hx : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) h_step_hyp_60704 j (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl l)))
    (hν : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ j (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n)) :
    (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl l) * wittSumDef p K n m).coeff j ∈
      (WittJetPolynomials.mvpolyPolyDef_300 K u).F ((h_step_hyp_60704 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (witt_subspace_prop_lem_70 u hγ m j hν)) j le_rfl

private theorem witt_subspace_prop_of_coeff_lem_8 (k : ℕ) (τ : ι → ℝ)
    (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ) (G : ConvexMeasureNs106 (fun _ : ι => n) → ℤ)
    (hG : ∀ v : ConvexMeasureNs106 (fun _ : ι => n), (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl v.1.1) *
      wittSumDef p K n (mvpolyPolyDef_696 n k τ v.1.1)).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (G v))
    (a : CombinatoricsGraphNs4 (fun _ : ι => n)) (c : K) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ (monomial a c) ∈
      (WittJetPolynomials.mvpolyPolyDef_300 K u).F (Finsupp.weight G a) := by
  have hC : ∀ c : K, algebraMap K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) c ∈
      (WittJetPolynomials.mvpolyPolyDef_300 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WittJetPolynomials.polynomial_rings_mem_lem_514 u c
  exact WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 (WittJetPolynomials.mvpolyPolyDef_300 K u) (WittJetPolynomials.mono_mem_lem_14 u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

private theorem witt_subspace_prop_lem_946 (k : ℕ) (τ : ι → ℝ)
    (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(polynomialRingsDef_282, j), hj.2⟩ ≤ 0) (P : CoreArithmeticNs16 K (fun _ : ι => n)) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ P ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have h := witt_subspace_prop_of_coeff_lem_8 (p := p) (K := K) k τ u (fun _ => 0) (fun v =>
    WittJetPolynomials.mono_mem_lem_14 u (le_of_eq (by simp))
      (witt_subspace_prop_lem_508 u 0 le_rfl v.1.1 _ v.1.2
        (witt_subspace_eq_lem_3030 u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (witt_subspace_prop_lem_268 u 0 (fun j hj => (hν j hj).trans (by simp)) _))) a (P.coeff a)
  rwa [show Finsupp.weight (fun _ : ConvexMeasureNs106 (fun _ : ι => n) => (0 : ℤ)) a = 0 by
    simp [Finsupp.weight_apply]] at h

private theorem witt_subspace_prop_lem_792 (k : ℕ) (τ : ι → ℝ) (mvpolyPolyDef_574 : PolynomialRingsStruct210 ι φ s → ℕ)
    (c : ι → ℕ) (g : ℕ) (hc : ∀ l, mvpolyPolyDef_574 (Sum.inl l) ≤ c l) (hg : mvpolyPolyDef_574 polynomialRingsDef_282 ≤ g)
    (a : CombinatoricsGraphNs4 (fun _ : ι => n)) (c₀ : K) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ IsSubmoduleAbsLePred p _ K (fun l => (mvpolyPolyDef_574 l : ℝ))
      (deg_ne_lem p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * deg_ne_lem p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) → ℤ := fun v => ((mvpolyPolyDef_574 v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
    with hu
  have hG : ∀ v : ConvexMeasureNs106 (fun _ : ι => n),
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl v.1.1) *
        wittSumDef p K n (mvpolyPolyDef_696 n k τ v.1.1)).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F
        (((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) + ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) := fun v =>
    WittJetPolynomials.mono_mem_lem_14 u (le_of_eq (by push_cast; ring))
      (witt_subspace_prop_lem_508 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (witt_subspace_eq_lem_3030 u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (witt_subspace_prop_lem_268 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := witt_subspace_mem_lem_556 mvpolyPolyDef_574 (witt_subspace_prop_of_coeff_lem_8 k τ u _ hG a c₀)
  rw [witt_subspace_eq_lem_1220, WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52] at h
  refine supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans (le_of_eq ?_)
  have sumDef_212 := witt_subspace_eq_lem_2814 (p := p) c a
  have IsPolynomialRingsExistsPred178 := witt_subspace_eq_lem_2814 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -sumDef_212 - ((n : ℝ) - 1) * IsPolynomialRingsExistsPred178

private theorem witt_subspace_prop_lem_816 (hn : 0 < n) (m : ℕ) :
    (wittSumDef (ι := ι) (φ := φ) (s := s) p K n m).coeff 0 = 1 := by
  have hν : WittVector.constantCoeff (IsWittLtPred2 (ι := ι) (φ := φ) (s := s) p K n) = 0 := by
    simp [IsWittLtPred2]
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [← WittVector.constantCoeff_apply, wittSumDef, map_sum, Finset.sum_range_succ']
  simp [-WittVector.constantCoeff_apply, hν]

private theorem witt_subspace_prop_lem_562 (k : ℕ) (τ : ι → ℝ) :
    (mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K) =
      (IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct210 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) =
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl l)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : ∀ (σ : Type) (l : σ), (threeSiteGhzOrWittVar p (fun _ : σ => 0) K l).coeff 0 = 0 := by
        simp [threeSiteGhzOrWittVar]
      rw [h0, h0, map_zero]
    · calc mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0)
          _ = mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ (X ⟨(l, 0), hn⟩) := by
            rw [show (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = X ⟨(l, 0), hn⟩ by simp [threeSiteGhzOrWittVar, hn]]
          _ = (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct210 ι φ s => n) K (Sum.inl l) *
              wittSumDef p K n (mvpolyPolyDef_696 n k τ l)).coeff 0 := by
            exact aeval_X _ _
          _ = _ := by rw [WittVector.mul_coeff_zero, witt_subspace_prop_lem_816 hn, mul_one]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow, e]

end

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (k : ℕ)
  (τ : ι → ℝ)

theorem witt_subspace_prop_lem_858 (hn : 0 < n) (P : CoreArithmeticNs16 K (fun _ : ι => n)) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ P ∈
      restrictSupport K {a | a (wittSubspaceDef_796 n hn) = 0} := by
  have h := witt_subspace_prop_lem_946 (s := s) (φ := φ) (p := p) (K := K) k τ
    (Finsupp.single (wittSubspaceDef_796 n hn) 1)
    (fun l j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) => v.1.1) h) Sum.inl_ne_inr).le)
    (fun j hj => (Finsupp.single_apply_eq_zero.2 fun h =>
      absurd (congrArg (fun v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct210 ι φ s => n) => v.1.2) h) hj.1.ne').le) P
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
  rw [witt_subspace_eq_lem_2030] at h1
  change b (wittSubspaceDef_796 n hn) = 0
  omega

theorem witt_subspace_prop_lem_214 (P : CoreArithmeticNs16 K (fun _ : ι => n)) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K absDef_254 0 := by
  have h := witt_subspace_mem_lem_556 (p := p) absDef_192
    (witt_subspace_prop_lem_946 (s := s) (φ := φ) (p := p) (K := K) k τ _
      (fun l j hj => by simp [absDef_192])
      (fun j hj => by simp [absDef_192, polynomialRingsDef_282]) P)
  have hω : ∀ l, absDef_254 (ι := ι) (φ := φ) (s := s) l ≤ (absDef_192 l : ℝ) := by
    rintro (l | _ | _) <;> simp [absDef_254, absDef_192]
  exact supp_iff_lem_50.2 fun b hb => (sum_le_lem_1482 hω b).trans ((supp_iff_lem_50.1 h b hb).trans (by simp))

theorem witt_subspace_prop_lem_418 {P : CoreArithmeticNs16 K (fun _ : ι => n)} {d e : ℝ} (hn : 0 < n)
    (hd : P ∈ IsSubmoduleAbsLePred p _ K 1 d) (he : P ∈ IsSubmoduleAbsLePred p _ K (fun l => (mvpolyPolyDef_696 n k τ l : ℝ)) e) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K (IsSuppLePred2 n k τ) (e + (n - 1) * d) ∧
      mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ P ∈ IsSubmoduleAbsLePred p _ K 1 (n * d) := by
  rw [P.as_sum, map_sum]
  constructor
  · refine sum_mem fun a ha => ?_
    have h := witt_subspace_prop_lem_792 (s := s) (φ := φ) (p := p) (K := K) k τ
      (absDef_540 n k τ) (mvpolyPolyDef_696 n k τ) 1 (fun l => le_rfl)
      (by simp [absDef_540, polynomialRingsDef_282]) a (P.coeff a)
    rw [Nat.cast_one] at h
    have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hn)
    have hω : ∀ l, IsSuppLePred2 (ι := ι) (φ := φ) (s := s) n k τ l ≤
        (absDef_540 n k τ l : ℝ) := by
      rintro (l | _ | _) <;> simp [IsSuppLePred2, absDef_540]
    refine supp_iff_lem_50.2 fun b hb => (sum_le_lem_1482 hω b).trans ((supp_iff_lem_50.1 h b hb).trans ?_)
    exact add_le_add (supp_iff_lem_50.1 he a ha) (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hd a ha) hn1)
  · refine sum_mem fun a ha => ?_
    have h := witt_subspace_prop_lem_792 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun _ => 1) (fun _ => 1) 1 (fun l => le_rfl) le_rfl a (P.coeff a)
    rw [Nat.cast_one] at h
    refine supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans ?_
    calc deg_ne_lem p 1 a + ((n : ℝ) - 1) * deg_ne_lem p 1 a = n * deg_ne_lem p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hd a ha) n.cast_nonneg

theorem witt_subspace_prop_of_mvpoly_poly_lem_24 (U : MvPolynomial ι ℤ) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p K n k τ (IsPolynomialRingsExistsPred102 p _ K (MvPolynomial.map (Int.castRingHom K) U)) =
      IsPolynomialRingsExistsPred102 p _ K (MvPolynomial.map (Int.castRingHom K)
        (rename (Sum.inl : ι → PolynomialRingsStruct210 ι φ s) U)) := by
  rw [map_rename]
  exact AlgHom.congr_fun (witt_subspace_prop_lem_562 k τ) _

end

end ExplicitBounds.PolynomialRingsNs340
