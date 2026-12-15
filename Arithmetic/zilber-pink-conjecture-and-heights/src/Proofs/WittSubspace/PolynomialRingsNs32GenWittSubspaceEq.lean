import Proofs.PolynomialRings.PolynomialRingsNs32MvpolyPolyPrime

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

namespace WittSubspaceGenNs8

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem witt_subspace_eq_lem_1478 (ω₁ ω₂ : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => ω₁ l + ω₂ l) a = deg_ne_lem p ω₁ a + deg_ne_lem p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]; ring
  | single v c => simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem supp_sum_mem_lem_48 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (wittSubspaceDef_564 T) a = (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := witt_subspace_eq_lem_3468 (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

omit [Fact p.Prime] in
theorem matrix_linear_mem_of_coeff_lem_12 {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : ConvexMeasureNs106 dep → ℤ) (z : ArtinGaloisNs1088 p ι S)
    (hz : ∀ v : ConvexMeasureNs106 dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : CombinatoricsGraphNs4 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_eq_lem Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem witt_subspace_mem_of_mvpoly_poly_lem_56 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittJetPolynomials.mvpolyPolyDef_300 K fun v => -(w v : ℤ)).F 0 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp; positivity
end gen

section weights
variable {σ : Type}

theorem witt_subspace_eq_lem_404 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittJetPolynomials.supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem witt_subspace_eq_lem_1368 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittJetPolynomials.supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end weights

section subst
variable {p : ℕ} [Fact p.Prime] {S R σ : Type} [CommRing S] [CommRing R] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}

theorem witt_prop_of_mvpoly_lem_6 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (f a))
    {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (u i))
    {P : MvPolynomial σ R} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : WittJetPolynomials.LinearRecurrenceNs54 Φ (e₀ * γ) m (eval₂ f u P) := by
  rw [eval₂_eq]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ t : Finset σ, WittJetPolynomials.LinearRecurrenceNs54 Φ (((∑ i ∈ t, a i : ℕ) : ℤ) * γ) m (∏ i ∈ t, u i ^ a i) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).core_arithmetic_eq_lem_216 (by push_cast; ring)
  refine ((hf _).mul (mvpoly_poly_tot_deg_le_lem_206 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem witt_subspace_prop_of_witt_mvpoly_lem_90 (hm : Monotone Φ.F) (f : R →+* WittVector p S) (hf : ∀ a, WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (f a))
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (c i))
    (hu : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (u i - c i)) (P : MvPolynomial σ R) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (eval₂ f u P - eval₂ f c P) := by
  have hu0 : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | add P Q hP hQ =>
    have e : eval₂ f u (P + Q) - eval₂ f c (P + Q) = (eval₂ f u P - eval₂ f c P) + (eval₂ f u Q - eval₂ f c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ f u (P * X i) - eval₂ f c (P * X i) =
        (eval₂ f u P - eval₂ f c P) * u i + eval₂ f c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    have h_step_hyp_54798 : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (eval₂ f c P) := by
      simpa using witt_prop_of_mvpoly_lem_6 hm f hf le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).core_arithmetic_eq_lem_216 (add_zero γ)).add ((h_step_hyp_54798.mul (hu i)).core_arithmetic_eq_lem_216 (zero_add γ))
end subst

section polynomialRingsDef_602
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def IsWittSubspaceLePred148 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

omit [Fintype ι] [Fintype κ] in
variable {p} in
theorem witt_subspace_le_lem_984 (hn : 0 < n) (l : CombinatoricsGraphNs618 ι κ Unit s) : absDef_140 ι κ Unit n s l ≤ n := by
  unfold absDef_140; split <;> omega

variable (s) in
def wittMvpolyPolyDef_14 (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) : ArtinGaloisNs1088 p (Bool × κ) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) :=
  fun complexAnalyticDef_134 =>
  if complexAnalyticDef_134.1 then eval₂ (WittVector.map C) (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ complexAnalyticDef_134.2) -
      threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl complexAnalyticDef_134.2))
  else threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl complexAnalyticDef_134.2))

theorem witt_subspace_prop_lem_24 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) 1 m (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l) := by
  have h := witt_subspace_mem_lem_172 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem witt_prop_lem_24 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (m : ℕ) (a : WittSubspaceNs46 p) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) 0 m
      (WittVector.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) a) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ _

theorem witt_subspace_prop_of_mvpoly_poly_lem_84 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (complexAnalyticDef_134 : Bool × κ) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) (k : ℤ) m (wittMvpolyPolyDef_14 s p ρ complexAnalyticDef_134) := by
  have hm : Monotone (wittSubspaceDef_172 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ).F := WittJetPolynomials.mono_mem_lem_14 _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (witt_subspace_prop_lem_24 (τ := CombinatoricsGraphNs618 ι κ Unit s) (dep := absDef_140 ι κ Unit n s) p (.inr (.inl complexAnalyticDef_134.2)) rfl m).mono hm hk'
  unfold wittMvpolyPolyDef_14
  split_ifs
  · have hr := witt_prop_of_mvpoly_lem_6 hm _ (witt_prop_lem_24 p m) zero_le_one
      (fun l => witt_subspace_prop_lem_24 (τ := CombinatoricsGraphNs618 ι κ Unit s) (dep := absDef_140 ι κ Unit n s) p (.inl l) rfl m) (hρ complexAnalyticDef_134.2)
    rw [sub_eq_add_neg]
    exact (hr.core_arithmetic_eq_lem_216 (by ring)).add hy.mvpoly_poly_eq_lem_14
  · exact hy
end polynomialRingsDef_602

section split
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def wittSubspaceDef_88 : Finset (Bool × κ) := Finset.univ.filter fun complexAnalyticDef_134 => complexAnalyticDef_134.1 = false
variable (κ) in
def IsCoeffLtPred2 : Finset (Bool × κ) := Finset.univ.filter fun complexAnalyticDef_134 => complexAnalyticDef_134.1 = true

theorem coeff_eq_lem_294 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 dep) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact dite_eq_left hj

theorem coeff_eq_zero_lem_242 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact dite_eq_right hj

theorem witt_subspace_eq_lem_3110 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (-1) m
      (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_eq_lem_294 p l hj]
    have hw : -1 * (p : ℤ) ^ j = -(IsWittSubspaceLePred124 p n Finset.univ (⟨(l, j), hj⟩ : ConvexMeasureNs106 dep) : ℤ) := by
      simp [IsWittSubspaceLePred124, hl]
    rw [hw]; exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
  · rw [coeff_eq_zero_lem_242 p l hj]; exact zero_mem _

theorem coeff_mem_of_mvpoly_poly_lem_4 (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (v : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n)) :
    (wittMvpolyPolyDef_14 s p ρ v.1.1).coeff v.1.2 ∈
      (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun w : ConvexMeasureNs106 (absDef_140 ι κ Unit n s) =>
        -(IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ)).F (-(IsWittSubspaceLePred124 p n (wittSubspaceDef_88 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < absDef_140 ι κ Unit n s (.inr (.inl c)) := hj
    have hc : (wittMvpolyPolyDef_14 s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : ConvexMeasureNs106 (absDef_140 ι κ Unit n s)) :=
      coeff_eq_lem_294 p (dep := absDef_140 ι κ Unit n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ wittSubspaceDef_88 κ := by simp [wittSubspaceDef_88]
    have h2 : (.inr (.inl c) : CombinatoricsGraphNs618 ι κ Unit s) ∈ absDef_418 (ι := ι) (φ := Unit) (s := s) κ := by simp [absDef_418]
    have hw : (IsWittSubspaceLePred124 p n (wittSubspaceDef_88 κ) (⟨((false, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n)) : ℤ) =
        IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := Unit) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : ConvexMeasureNs106 (absDef_140 ι κ Unit n s)) := by
      simp only [IsWittSubspaceLePred124]; rw [ite_eq_left h1, ite_eq_left h2]; rfl
    rw [hc, hw]; exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
  · have hw : (IsWittSubspaceLePred124 p n (wittSubspaceDef_88 κ) (⟨((true, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n)) : ℤ) = 0 := by
      simp [IsWittSubspaceLePred124, wittSubspaceDef_88]
    rw [hw]; exact witt_subspace_mem_of_mvpoly_poly_lem_56 _ _

theorem mono_prop_lem_22 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : ArtinGaloisNs1088 p τ (MatrixLinearNs370.AlgClosureLoc6 p)) : Monotone (wittSubspaceDef_78 dep (MatrixLinearNs370.AlgClosureLoc6 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittJetPolynomials.mono_mem_lem_14 _ h (AddSubgroup.mem_comap.1 hP))

theorem witt_subspace_mem_lem_286 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : ArtinGaloisNs1088 p τ (MatrixLinearNs370.AlgClosureLoc6 p)) (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) : P ∈ (wittSubspaceDef_78 dep (MatrixLinearNs370.AlgClosureLoc6 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (witt_subspace_mem_of_mvpoly_poly_lem_56 _ _)

theorem witt_subspace_prop_of_witt_lem_102 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : ArtinGaloisNs1088 p τ (MatrixLinearNs370.AlgClosureLoc6 p)) (m : ℕ) (w : WittVector p (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep)) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 dep (MatrixLinearNs370.AlgClosureLoc6 p) n T y) 0 m w := fun j _ => by
  rw [zero_mul]; exact witt_subspace_mem_lem_286 p T y _

omit [Fintype κ] [DecidableEq κ] in
variable {p} in
theorem witt_subspace_prop_of_mvpoly_poly_lem_68 {k : ℕ} (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (v : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k)) (l : CombinatoricsGraphNs618 ι κ Unit s) (hl : absDef_140 ι κ Unit n s l = n) :
    mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl v l = IsAbsMvpolyPolyLePred4 (s := s) (k := k) n z ρ pl v l := by
  simp only [mvpolyPolyDef_328, ArtinGaloisNs1088.convexMeasureDef_12, hl, Nat.sub_self, Function.iterate_zero, id]

variable {p} in
theorem coeff_mem_of_mvpoly_poly_lem_44 {k : ℕ} (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (pl : ℕ → ι)
    (i : Fin s) (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (v : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n)) :
    (wittMvpolyPolyDef_14 s p ρ v.1.1).coeff v.1.2 ∈
      (wittSubspaceDef_78 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)
        (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))).F
        (-(IsWittSubspaceLePred124 p n (IsCoeffLtPred2 κ) v : ℤ)) := by
  set y := mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) with hy
  have h_ne_zero_hyp_884 := mono_prop_lem_22 p (n := n) (dep := absDef_140 ι κ Unit n s) (IsAbsLePred118 (ι := ι) (φ := Unit) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (IsWittSubspaceLePred124 p n (IsCoeffLtPred2 κ) (⟨((false, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n)) : ℤ) = 0 := by
      simp [IsWittSubspaceLePred124, IsCoeffLtPred2]
    rw [hw]; exact witt_subspace_mem_lem_286 p _ _ _
  · have hn : 0 < n := by have : j < n := hj; omega
    have hU : ∀ l : CombinatoricsGraphNs618 ι κ Unit s, l ∈ IsAbsLePred118 (ι := ι) (φ := Unit) κ i → absDef_140 ι κ Unit n s l = n →
        WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
          (threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) l -
            ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) y l) := fun l hl hd => by
      have h := witt_subspace_mem_lem_446 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := absDef_140 ι κ Unit n s) (n := n)
        (IsAbsLePred118 (ι := ι) (φ := Unit) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have h3 : eval₂ (WittVector.map C)
        (fun m => ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) y (.inl m)) (ρ c) =
        ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) y (.inr (.inl c)) := by
      simp only [ArtinGaloisNs1088.map, hy, witt_subspace_prop_of_mvpoly_poly_lem_68 z ρ pl _ (.inl _) rfl,
        witt_subspace_prop_of_mvpoly_poly_lem_68 z ρ pl _ (.inr (.inl c)) rfl, IsAbsMvpolyPolyLePred4, MvPolynomial.eval, coe_eval₂Hom]
      rw [hom_eval₂, RingHom.comp_id]
    have hsub := witt_subspace_prop_of_witt_mvpoly_lem_90 h_ne_zero_hyp_884 (WittVector.map C) (fun _ => witt_subspace_prop_of_witt_lem_102 p _ y _ _) (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) y (.inl m))
      (u := fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m))
      (fun m => witt_subspace_prop_of_witt_lem_102 p _ y _ _)
      (fun m => hU (.inl m) (by simp [IsAbsLePred118]) rfl) (ρ c)
    have hE : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := Unit) κ i) y) (-1) (n - 1)
        (wittMvpolyPolyDef_14 s p ρ (true, c)) := by
      have e : wittMvpolyPolyDef_14 s p ρ (true, c) =
          (eval₂ (WittVector.map C) (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ c) -
            eval₂ (WittVector.map C)
              (fun m => ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) y (.inl m)) (ρ c)) +
          -(threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c)) -
            ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) y (.inr (.inl c))) := by
        show eval₂ (WittVector.map C) (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ c) -
          threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [IsAbsLePred118]) rfl).mvpoly_poly_eq_lem_14
    have hw : (-(IsWittSubspaceLePred124 p n (IsCoeffLtPred2 κ) (⟨((true, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [IsWittSubspaceLePred124, IsCoeffLtPred2, IsWittSubspaceLePred148]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section h_step_hyp_13414
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def suppDef_6 : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n)) := fun c =>
  threeSiteGhzOrWittVar p (IsWittSubspaceLePred148 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (false, c) + threeSiteGhzOrWittVar p (IsWittSubspaceLePred148 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (true, c)

theorem witt_subspace_eq_of_supp_lem_16 (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred148 κ n))
    (ha : a ∈ (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1)).support) :
    Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n) → ℤ) (c : MatrixLinearNs370.AlgClosureLoc6 p),
      algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n)) c ∈ (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c
  apply le_antisymm
  · have hV : ∀ c m, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (IsWittSubspaceLePred148 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) 1 m (suppDef_6 κ n p c) :=
      fun c m => (witt_subspace_prop_lem_24 p (τ := Bool × κ) (dep := IsWittSubspaceLePred148 κ n) (false, c) rfl m).add
        (witt_subspace_prop_lem_24 p (τ := Bool × κ) (dep := IsWittSubspaceLePred148 κ n) (true, c) rfl m)
    have h := matrix_linear_mem_of_coeff_lem_12 (wittSubspaceDef_172 p (IsWittSubspaceLePred148 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) (hK _)
      (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (suppDef_6 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (IsWittSubspaceLePred124 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124]
        rw [e]; exact h1) B
    have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    rw [WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun v : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n) =>
        -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (-1) m (suppDef_6 κ n p c) :=
      fun c m => (witt_subspace_eq_lem_3110 p (τ := Bool × κ) (dep := IsWittSubspaceLePred148 κ n) (false, c) rfl m).add
        (witt_subspace_eq_lem_3110 p (τ := Bool × κ) (dep := IsWittSubspaceLePred148 κ n) (true, c) rfl m)
    have h := matrix_linear_mem_of_coeff_lem_12 (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun v : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n) => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ))
      (hK _) (fun v : ConvexMeasureNs106 (fun _ : κ => n) => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (suppDef_6 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124]
        rw [e]; exact h1) B
    have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    rw [witt_subspace_eq_lem_404, witt_subspace_eq_lem_404] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_72 (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 s p ρ)
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1)) =
      IsCoreArithmeticEqPred10 (κ := κ) (φ := Unit) (s := s) p n (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (mvpolyPolyDef_534 p n ρ) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s) :=
    (ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) :
      CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s))
  let ε : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s) :=
    (IsCoreArithmeticEqPred10 (ι := ι) (κ := κ) (φ := Unit) (s := s) p n :
      CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (threeSiteGhzOrWittVar p (IsWittSubspaceLePred148 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (b, c))) =
      WittVector.truncate n (wittMvpolyPolyDef_14 s p ρ (b, c)) := fun b =>
    witt_eq_lem_228 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) m) =
      threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [coeff_eq_lem_294 p (dep := fun _ : ι => n) m hjm,
        coeff_eq_lem_294 p (dep := absDef_140 ι κ Unit n s) (.inl m) (show j < absDef_140 ι κ Unit n s (.inl m) from hjm)]
      show rename (primeDef_138 (κ := κ) (φ := Unit) (s := s) n)
        (X (⟨(m, j), hjm⟩ : ConvexMeasureNs106 (fun _ : ι => n)) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [coeff_eq_zero_lem_242 p (dep := fun _ : ι => n) m hjm,
        coeff_eq_zero_lem_242 p (dep := absDef_140 ι κ Unit n s) (.inl m) (show ¬ j < absDef_140 ι κ Unit n s (.inl m) from hjm), map_zero]
  have hC : (WittVector.map (p := p) ε).comp
        (WittVector.map (p := p) (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n))) =
      WittVector.map (p := p) (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ Unit n s)) := by
    refine RingHom.ext fun w => WittVector.ext fun j => ?_
    simp only [RingHom.comp_apply, WittVector.map_coeff]
    exact MvPolynomial.algHom_C (IsCoreArithmeticEqPred10 (ι := ι) (κ := κ) (φ := Unit) (s := s) p n) _
  have matrix_linear_mem_lem_1702 : WittVector.truncate n (WittVector.map σ (suppDef_6 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (mvpolyPolyDef_534 p n ρ c)) := by
    rw [mvpolyPolyDef_534, hom_eval₂, hC, funext hε, suppDef_6, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c)) +
      (eval₂ (WittVector.map C) (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ c) -
        threeSiteGhzOrWittVar p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) matrix_linear_mem_lem_1702
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end h_step_hyp_13414

section mono
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem witt_subspace_prop_of_mvpoly_poly_lem_86 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred148 κ n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) (monomial a 1) ∈
      IsSubmoduleAbsLePred p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := matrix_linear_mem_of_coeff_lem_12 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred148 κ n)
    (wittSubspaceDef_172 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c)
    (fun v : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n) => (k : ℤ) * (IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (wittMvpolyPolyDef_14 (n := n) s p ρ) (fun v => by
      have h1 := (witt_subspace_prop_of_mvpoly_poly_lem_84 (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (IsWittSubspaceLePred124 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124, IsWittSubspaceLePred148]
      rw [e]; exact h1) a
  rw [witt_subspace_eq_lem_1368] at h
  refine supp_iff_lem_50.2 fun b hb => ?_
  have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h2
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ Unit s))) b : ℝ) ≤
      k * (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : deg_ne_lem p (1 : CombinatoricsGraphNs618 ι κ Unit s → ℝ) b = deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ Unit s))) b := by
    congr 1; funext l; simp [wittSubspaceDef_564]
  rw [e1, supp_sum_mem_lem_48 (p := p) (dep := absDef_140 ι κ Unit n s) (n := n) (witt_subspace_le_lem_984 hn) Finset.univ b,
    supp_sum_mem_lem_48 (p := p) (dep := IsWittSubspaceLePred148 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ Unit s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ Unit s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
          ring
    _ ≤ k * (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem witt_subspace_prop_of_mvpoly_poly_lem_266 (hn : 0 < n) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p)) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred148 κ n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) (monomial a 1) ∈
      IsSubmoduleAbsLePred4 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := Unit) (s := s) κ))
        (deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a) := by
  have h := matrix_linear_mem_of_coeff_lem_12 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred148 κ n)
    (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun w : ConvexMeasureNs106 (absDef_140 ι κ Unit n s) =>
      -(IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := Unit) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c)
    (fun v : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n) => -(IsWittSubspaceLePred124 p n (wittSubspaceDef_88 κ) v : ℤ)) (wittMvpolyPolyDef_14 (n := n) s p ρ) (coeff_mem_of_mvpoly_poly_lem_4 p ρ) a
  rw [witt_subspace_eq_lem_404] at h
  refine supp_iff_lem_72.2 fun b hb => ?_
  have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
  rw [witt_subspace_eq_lem_404] at h2
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p n (wittSubspaceDef_88 κ)) a : ℝ) ≤
      (Finsupp.weight (IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := Unit) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [supp_sum_mem_lem_48 (p := p) (dep := absDef_140 ι κ Unit n s) (n := n) (witt_subspace_le_lem_984 hn) _ b,
    supp_sum_mem_lem_48 (p := p) (dep := IsWittSubspaceLePred148 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (IsWittSubspaceLePred124 p n (wittSubspaceDef_88 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (IsWittSubspaceLePred124 p n (wittSubspaceDef_88 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem witt_subspace_prop_of_mvpoly_poly_lem_34 (hn : 0 < n) {k : ℕ} (z : ι → WittSubspaceNs46 p) (ρ : κ → MvPolynomial ι (WittSubspaceNs46 p))
    (pl : ℕ → ι) (i : Fin s) (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred148 κ n)) :
    mvpoly_poly_eq_lem_4 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))))
             (ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) (monomial a 1)) ∈
      IsSubmoduleAbsLePred4 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := Unit) κ i))
        (deg_ne_lem p (wittSubspaceDef_564 (IsCoeffLtPred2 κ)) a) := by
  have h := matrix_linear_mem_of_coeff_lem_12 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred148 κ n)
    (wittSubspaceDef_78 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)
      (mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))))
    (fun c => witt_subspace_mem_lem_286 p _ _ _) (fun v : ConvexMeasureNs106 (IsWittSubspaceLePred148 κ n) => -(IsWittSubspaceLePred124 p n (IsCoeffLtPred2 κ) v : ℤ))
    (wittMvpolyPolyDef_14 (n := n) s p ρ) (coeff_mem_of_mvpoly_poly_lem_44 z ρ pl i g) a
  rw [witt_subspace_eq_lem_404] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine supp_iff_lem_72.2 fun b hb => ?_
  have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h' b hb
  rw [witt_subspace_eq_lem_404] at h2
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p n (IsCoeffLtPred2 κ)) a : ℝ) ≤
      (Finsupp.weight (IsWittSubspaceLePred124 p n (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [supp_sum_mem_lem_48 (p := p) (dep := absDef_140 ι κ Unit n s) (n := n) (witt_subspace_le_lem_984 hn) _ b,
    supp_sum_mem_lem_48 (p := p) (dep := IsWittSubspaceLePred148 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (IsWittSubspaceLePred124 p n (IsCoeffLtPred2 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (IsWittSubspaceLePred124 p n (IsCoeffLtPred2 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main

theorem matrix_linear_mem_of_prime_lem {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → WittSubspaceNs46 p) (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 τ V)) (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 τ V)))
    {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (h₀ : q ∈ submoduleAbsDef_22 p dep N y x₀) (h : ∀ x ∈ l, q ∈ submoduleAbsDef_22 p dep N y x) :
    q ∈ submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submoduleAbsDef_22 p dep N y x ⊓ submoduleAbsDef_22 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')⟩

theorem sum_mem_lem_1864 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S] (σ : MvPolynomial τ K →ₐ[K] S)
    (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop) [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show monomial a (G.coeff a) = G.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
end main

end WittSubspaceGenNs8

open WittSubspaceGenNs8 in
theorem matrix_linear_le_lem_1830 : WittSubspaceGenNs8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ _ _ i B A complex_analytic_eq_lem_248 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CombinatoricsGraphNs618 ι κ Unit s)) l, 0 ≤ wittSubspaceDef_564 T l := fun T l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_72 (s := s) p ρ B, sum_mem_lem_1864 _ _ A (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a)]
  set G := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1) with hG
  set σ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred148 κ n) (wittMvpolyPolyDef_14 (n := n) s p ρ) with hσ
  set y := mvpolyPolyDef_328 (s := s) (k := k) n z ρ pl with hy
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ G.support, deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a = deg_ne_lem p 1 B := fun a ha => by
    have e1 : deg_ne_lem p (1 : κ → ℝ) B = deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [wittSubspaceDef_564]
    rw [e1, supp_sum_mem_lem_48 (p := p) (dep := IsWittSubspaceLePred148 κ n) (n := n) (fun _ => le_rfl) _ a,
      supp_sum_mem_lem_48 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, witt_subspace_eq_of_supp_lem_16 p B a ha]
  have h_prod_mem_hyp_44 : ∀ S : Finset (CombinatoricsGraphNs4 (IsWittSubspaceLePred148 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDef_258 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := witt_subspace_prop_of_mvpoly_poly_lem_86 (s := s) p hn hk ρ hρ a
      rw [IsPolyCoeffNatDegLePred6 a (hS ha)] at h1
      have h2 := witt_subspace_mem_lem_190 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact supp_iff_lem_40.2 fun b hb => (supp_iff_lem_50.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inl ()))
          (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := Unit) (s := s) κ)) (artinGaloisDef_1422 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, witt_subspace_le_lem_392]
    refine Submodule.sum_mem _ fun a ha => ?_
    have matrix_linear_eq_lem_2406 := (Finset.mem_filter.1 ha).2
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_266 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ IsSubmoduleAbsLtPred6 p (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := Unit) (s := s) κ)) (artinGaloisDef_1422 k s * N) :=
      supp_iff_lem_16.2 fun b hb => matrix_linear_eq_lem_2406.trans_le (supp_iff_lem_72.1 h1 b hb)
    have h3 := witt_subspace_mem_lem_364 h2 (supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 (hω _) b : A ∈ IsSubmoduleAbsLePred4 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_hyp_31558 : ∀ g : ι → Fin (matrixLinearDef_164 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inr (.inr (i, g))))
          (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)) (2 * artinGaloisDef_1422 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
    have hsplit : deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a =
        deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_88 κ)) a + deg_ne_lem p (wittSubspaceDef_564 (IsCoeffLtPred2 κ)) a := by
      rw [← witt_subspace_eq_lem_1478]; congr 1; funext complexAnalyticDef_134
      rcases complexAnalyticDef_134 with ⟨b, c⟩; cases b <;> simp [wittSubspaceDef_564, wittSubspaceDef_88, IsCoeffLtPred2]
    have hE : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (IsCoeffLtPred2 κ)) a := by
      have := IsPolyCoeffNatDegLePred6 a polynomial_rings_lt_lem_106; push Not at matrix_linear_eq_lem_2406; linarith
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_34 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleDef_36 (absDef_140 ι κ Unit n s) (MatrixLinearNs370.AlgClosureLoc6 p) (y (.inr (.inr (i, g))))
        (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := Unit) κ i)) (2 * artinGaloisDef_1422 k s * N) :=
      Submodule.mem_comap.2 (supp_iff_lem_16.2 fun b hb => hE.trans_le (supp_iff_lem_72.1 h1 b hb))
    have h3 := witt_subspace_mem_lem_166 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsMvpolyPolyPrimeExistsPred58
  refine ⟨add_mem (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)) (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N y (polynomialRingsDef_1168 κ n i) ⊔ submoduleAbsDef_22 p (absDef_140 ι κ Unit n s) N y (absDef_304 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold polynomialRingsDef_1168
  refine matrix_linear_mem_of_prime_lem p _ N y _ _ (h_step_hyp_31558 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_hyp_31558 g

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
