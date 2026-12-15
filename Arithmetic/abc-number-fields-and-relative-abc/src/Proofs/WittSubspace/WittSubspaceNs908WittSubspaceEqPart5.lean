import Proofs.ArtinGalois.WittSubspaceNs908BinomialAbs130
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem witt_subspace_eq_lem_2814 {σ : Type} (c : σ → ℕ) (a : CombinatoricsGraphNs4 (fun _ : σ => n)) :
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

theorem witt_subspace_mem_lem_556 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : CoreArithmeticNs16 K (fun _ : σ => n)}
    (h : Q ∈ (WittJetPolynomials.mvpolyPolyDef_300 K fun v : ConvexMeasureNs106 (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ IsSubmoduleAbsLePred p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h1
  have h2 : ((Finsupp.weight (fun v : ConvexMeasureNs106 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), witt_subspace_eq_lem_2814]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem witt_subspace_eq_lem_1220 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem abs_eq_zero_lem_64 {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem witt_subspace_eq_lem_572 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def absDef_80 : PolynomialRingsStruct44 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem witt_subspace_prop_lem_560 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WittJetPolynomials.LinearRecurrenceNs54 (p := p) (WittJetPolynomials.mvpolyPolyDef_300 K u) 0 m (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n))]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 u _

theorem witt_subspace_eq_lem_3030 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ m (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittJetPolynomials.mono_mem_lem_14 u (h j hj) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

theorem witt_subspace_prop_lem_646 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(coreArithmeticDef_1746, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ m (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [IsWittLtPred4, WittVector.coeff_mk]
  split_ifs with hj
  · exact WittJetPolynomials.mono_mem_lem_14 u (h j hj) (WittJetPolynomials.polynomial_rings_mem_lem_580 u _)
  · exact zero_mem _

theorem witt_subspace_prop_lem_456 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (IsCoreArithmeticLePred110 m : ℕ)
    (hν : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ m (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) (((n : ℤ) - 1) * γ) m (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p K n IsCoreArithmeticLePred110) := by
  unfold wittSumDef_2
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((witt_subspace_prop_lem_560 u m _).mul (hν.pow i)).core_arithmetic_eq_lem_216 (zero_add _)).mono (WittJetPolynomials.mono_mem_lem_14 u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem witt_subspace_prop_lem_820 (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ) (h_step_hyp_60704 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (IsCoreArithmeticLePred110 j : ℕ) (hx : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) h_step_hyp_60704 j (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l)))
    (hν : WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 K u) γ j (IsWittLtPred4 (ι := ι) (φ := φ) (s := s) p K n)) :
    (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) * wittSumDef_2 p K n IsCoreArithmeticLePred110).coeff j ∈
      (WittJetPolynomials.mvpolyPolyDef_300 K u).F ((h_step_hyp_60704 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (witt_subspace_prop_lem_456 u hγ IsCoreArithmeticLePred110 j hν)) j le_rfl

theorem witt_subspace_prop_lem_502 (k : ℕ) (τ : ι → ℝ) :
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ = aeval fun v : ConvexMeasureNs106 (fun _ : ι => n) =>
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl v.1.1) * wittSumDef_2 p K n (ackermannBound n k τ v.1.1)).coeff
          v.1.2 := rfl

theorem witt_subspace_prop_lem_152 (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : ConvexMeasureNs106 (fun _ : ι => n))) =
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l) * wittSumDef_2 p K n (ackermannBound n k τ l)).coeff j :=
  aeval_X _ _

theorem witt_subspace_prop_of_coeff_lem_16 (k : ℕ) (τ : ι → ℝ) (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ)
    (G : ConvexMeasureNs106 (fun _ : ι => n) → ℤ)
    (hG : ∀ v : ConvexMeasureNs106 (fun _ : ι => n), (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl v.1.1) *
      wittSumDef_2 p K n (ackermannBound n k τ v.1.1)).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (G v))
    (a : CombinatoricsGraphNs4 (fun _ : ι => n)) (c : K) :
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F (Finsupp.weight G a) := by
  rw [witt_subspace_prop_lem_502]
  have hC : ∀ c : K, algebraMap K (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) c ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WittJetPolynomials.polynomial_rings_mem_lem_514 u c
  exact WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_le_lem_80 (WittJetPolynomials.mvpolyPolyDef_300 K u) (WittJetPolynomials.mono_mem_lem_14 u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem witt_subspace_prop_lem_468 (k : ℕ) (τ : ι → ℝ) (u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(coreArithmeticDef_1746, j), hj.2⟩ ≤ 0) (P : CoreArithmeticNs16 K (fun _ : ι => n)) :
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ P ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : ConvexMeasureNs106 (fun _ : ι => n), (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl v.1.1) *
      wittSumDef_2 p K n (ackermannBound n k τ v.1.1)).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F ((fun _ => 0) v) := fun v =>
    WittJetPolynomials.mono_mem_lem_14 u (le_of_eq (by simp))
      (witt_subspace_prop_lem_820 u 0 le_rfl v.1.1 _ v.1.2
        (witt_subspace_eq_lem_3030 u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (witt_subspace_prop_lem_646 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := witt_subspace_prop_of_coeff_lem_16 k τ u _ hG a (P.coeff a)
  rwa [abs_eq_zero_lem_64] at h

theorem witt_subspace_prop_lem_168 (k : ℕ) (τ : ι → ℝ) (mvpolyPolyDef_574 : PolynomialRingsStruct44 ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, mvpolyPolyDef_574 (Sum.inl l) ≤ c l) (hg : mvpolyPolyDef_574 coreArithmeticDef_1746 ≤ g) (a : CombinatoricsGraphNs4 (fun _ : ι => n)) (c₀ : K) :
    wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ IsSubmoduleAbsLePred p _ K (fun l => (mvpolyPolyDef_574 l : ℝ))
      (deg_ne_lem p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * deg_ne_lem p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n) → ℤ := fun v => ((mvpolyPolyDef_574 v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : ConvexMeasureNs106 (fun _ : ι => n), (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl v.1.1) *
      wittSumDef_2 p K n (ackermannBound n k τ v.1.1)).coeff v.1.2 ∈ (WittJetPolynomials.mvpolyPolyDef_300 K u).F
        ((fun v : ConvexMeasureNs106 (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WittJetPolynomials.mono_mem_lem_14 u (le_of_eq (by push_cast; ring))
      (witt_subspace_prop_lem_820 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (witt_subspace_eq_lem_3030 u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (witt_subspace_prop_lem_646 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := witt_subspace_mem_lem_556 mvpolyPolyDef_574 (witt_subspace_prop_of_coeff_lem_16 k τ u _ hG a c₀)
  rw [witt_subspace_eq_lem_1220, WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52] at h
  refine supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans (le_of_eq ?_)
  have sumDef_212 := witt_subspace_eq_lem_2814 (p := p) c a
  have IsPolynomialRingsExistsPred178 := witt_subspace_eq_lem_2814 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -sumDef_212 - ((n : ℝ) - 1) * IsPolynomialRingsExistsPred178

theorem witt_coeff_eq_lem_28 (hn : 0 < n) (IsCoreArithmeticLePred110 : ℕ) :
    (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p K n IsCoreArithmeticLePred110).coeff 0 = 1 := by
  let c₀ : WittVector p (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) →+* CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (IsWittLtPred4 p K n) = 0 := by simp [c₀, IsWittLtPred4]
  have e : (wittSumDef_2 (ι := ι) (φ := φ) (s := s) p K n IsCoreArithmeticLePred110).coeff 0 = c₀ (wittSumDef_2 p K n IsCoreArithmeticLePred110) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, wittSumDef_2, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem coeff_eq_lem_822 {σ : Type} (hn : 0 < n) (l : σ) :
    (threeSiteGhzOrWittVar p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : ConvexMeasureNs106 (fun _ : σ => n)) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  exact dif_pos hn

theorem witt_subspace_prop_lem_138 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ).comp (IsPolynomialRingsExistsPred102 p (fun _ : ι => n) K) =
      (IsPolynomialRingsExistsPred102 p (fun _ : PolynomialRingsStruct44 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) =
      (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (coeff_eq_lem_822 hn l)).trans (witt_subspace_prop_lem_152 k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, witt_coeff_eq_lem_28 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem witt_subspace_lt_lem_146 : PrimeStruct134 := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := witt_subspace_prop_lem_468 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = absDef_12 n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
    rw [witt_subspace_eq_lem_572] at h1
    show b (absDef_12 n hn) = 0
    omega
  ·
    have h := witt_subspace_prop_lem_468 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((absDef_80 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [absDef_80])
      (fun j hj => by simp [absDef_80, coreArithmeticDef_1746]) P
    have h' := witt_subspace_mem_lem_556 absDef_80 h
    have hω : ∀ l, absDef_76 (ι := ι) (φ := φ) (s := s) l ≤ (absDef_80 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [absDef_76, absDef_80]
    refine supp_iff_lem_50.2 fun b hb => (sum_le_lem_1482 hω b).trans
        ((supp_iff_lem_50.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, absDef_130 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (absDef_346 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [absDef_130, absDef_346]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ IsSubmoduleAbsLePred p _ K
        (fun l => (absDef_346 n k τ l : ℝ))
        (deg_ne_lem p (fun l => (ackermannBound n k τ l : ℝ)) a + ((n : ℝ) - 1) * deg_ne_lem p 1 a) := by
      have := witt_subspace_prop_lem_168 (s := s) (φ := φ) (p := p) (K := K) k τ (absDef_346 n k τ)
          (ackermannBound n k τ) 1
        (fun l => le_rfl) (by simp [absDef_346, coreArithmeticDef_1746]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine supp_iff_lem_50.2 fun b hb => (sum_le_lem_1482 hω b).trans ((supp_iff_lem_50.1 h b hb).trans ?_)
    exact add_le_add (supp_iff_lem_50.1 he a ha) (mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : wittSubspaceDef_96 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ IsSubmoduleAbsLePred p _ K 1
        (deg_ne_lem p 1 a + ((n : ℝ) - 1) * deg_ne_lem p 1 a) := by
      have := witt_subspace_prop_lem_168 (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 h b hb).trans ?_
    calc deg_ne_lem p 1 a + ((n : ℝ) - 1) * deg_ne_lem p 1 a = n * deg_ne_lem p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (witt_subspace_prop_lem_138 hn k τ) _

end Arithmetic2.E.WittSubspaceNs908

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs1204

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def wittSubspaceDef_618 (v : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s => n)) : ℤ := ((absDef_346 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def schemesCurvesDef_280 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (wittSubspaceDef_618 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : CoreArithmeticNs16 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem witt_subspace_eq_lem_1672 (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct44 ι φ s => n)) :
    Finsupp.weight (wittSubspaceDef_618 p n k τ) a = (IsWittSubspaceLePred124 p n k τ a : ℤ) := by
  rw [IsWittSubspaceLePred124, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [wittSubspaceDef_618]

theorem witt_subspace_mem_lem_80 {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct44 ι φ s => n)} {N : ℕ}
    (h : F ∈ (schemesCurvesDef_280 p K n k τ).F N) : F ∈ IsSubmoduleAbsLtPred p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [IsSubmoduleAbsLtPred, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [witt_subspace_eq_lem_1672] at h'
  exact_mod_cast h'

theorem witt_subspace_mem_lem_192 (l : PolynomialRingsStruct44 ι φ s) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (schemesCurvesDef_280 p K n k τ) (absDef_346 n k τ l) m (threeSiteGhzOrWittVar p (fun _ : PolynomialRingsStruct44 ι φ s => n) K l) := by
  intro j _
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (wittSubspaceDef_618 p n k τ) (⟨(l, j), h⟩ : ConvexMeasureNs106 (fun _ : PolynomialRingsStruct44 ι φ s =>
      n)) using 1
    simp [wittSubspaceDef_618]
  · exact zero_mem _

theorem witt_subspace_prop_lem_286 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (ackermannBound n k τ) a ≤ E) :
    Finsupp.weight (absDef_346 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s)
          (E - Finsupp.weight (ackermannBound n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • ackermannBound n k τ l) + (E - Finsupp.weight (ackermannBound n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem supp_sum_mem_lem_12 (S : PolynomialRingsStruct44 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (absDef_346 n k τ v : ℤ) = (Finsupp.weight (absDef_346 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}

theorem witt_subspace_eq_of_witt_lem_48 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WittJetPolynomials.LinearRecurrenceNs54 Φ (γ v) m (f v)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | insert v t core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end WittSubspaceNs1204

end Arithmetic2.E.WittSubspaceNs908

end

end
