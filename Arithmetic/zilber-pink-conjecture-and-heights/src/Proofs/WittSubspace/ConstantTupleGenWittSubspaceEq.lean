import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2
import Proofs.WittSubspace.WittSubspaceNs738WittEq70Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceGenNs

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem witt_subspace_eq_lem_2420 (ω₁ ω₂ : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => ω₁ l + ω₂ l) a = deg_ne_lem p ω₁ a + deg_ne_lem p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]; ring
  | single v c => simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]; ring

theorem witt_subspace_eq_lem_3214 [DecidableEq ι] {n : ℕ} (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (wittSubspaceDef_564 T) a = (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℝ) * p / (p : ℝ) ^ n := by
  have h := witt_subspace_eq_lem_3468 (p := p) hn T a
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  rw [h]; field_simp

theorem coeff_eq_lem_284 {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : ConvexMeasureNs106 dep → ℤ) (z : ArtinGaloisNs1088 p ι S)
    (hz : ∀ v : ConvexMeasureNs106 dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : CombinatoricsGraphNs4 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_eq_lem Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem witt_subspace_mem_of_mvpoly_poly_lem_56 {σ : Type} (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittJetPolynomials.mvpolyPolyDef_300 K fun v => -(w v : ℤ)).F 0 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a _ => by
  simp only [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonpos fun v _ => by simp [smul_eq_mul]; positivity
end gen

section IsConvexMeasureLtPred44
variable {σ : Type}
theorem witt_subspace_eq_lem_404 (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittJetPolynomials.supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
theorem witt_subspace_eq_lem_1368 (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittJetPolynomials.supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]
end IsConvexMeasureLtPred44

section polynomialRingsDef_1060
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

def IsWittSubspaceLePred10 (κ : Type) (n : ℕ) : Bool × κ → ℕ := fun _ => n

variable {p} in
theorem witt_subspace_le_lem_984 (hn : 0 < n) (l : CombinatoricsGraphNs618 ι κ φ s) : absDef_140 ι κ φ n s l ≤ n := by
  unfold absDef_140; split <;> omega

variable (φ s) in
def mvpolyPolyDef_556 (ρ : κ → MvPolynomial ι ℤ) : ArtinGaloisNs1088 p (Bool × κ) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) := fun complexAnalyticDef_134 =>
  if complexAnalyticDef_134.1 then aeval (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ complexAnalyticDef_134.2) -
      threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl complexAnalyticDef_134.2))
  else threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl complexAnalyticDef_134.2))

theorem witt_subspace_prop_lem_24 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) 1 m (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l) := by
  have h := witt_subspace_mem_lem_172 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := dep) (n := n) Finset.univ l m
  simpa [hl] using h

theorem witt_subspace_prop_of_mvpoly_poly_lem_370 {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (complexAnalyticDef_134 : Bool × κ) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) (k : ℤ) m (mvpolyPolyDef_556 φ s p ρ complexAnalyticDef_134) := by
  have hm : Monotone (wittSubspaceDef_172 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ).F := WittJetPolynomials.mono_mem_lem_14 _
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hy := (witt_subspace_prop_lem_24 (τ := CombinatoricsGraphNs618 ι κ φ s) (dep := absDef_140 ι κ φ n s) p (.inr (.inl complexAnalyticDef_134.2)) rfl m).mono hm hk'
  unfold mvpolyPolyDef_556
  split_ifs
  · have hr := WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_64 hm zero_le_one
      (fun l => witt_subspace_prop_lem_24 (τ := CombinatoricsGraphNs618 ι κ φ s) (dep := absDef_140 ι κ φ n s) p (.inl l) rfl m) (hρ complexAnalyticDef_134.2)
    rw [sub_eq_add_neg]
    exact (hr.core_arithmetic_eq_lem_216 (by ring)).add hy.mvpoly_poly_eq_lem_14
  · exact hy
end polynomialRingsDef_1060

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ) in
def wittSubspaceDef_116 : Finset (Bool × κ) := Finset.univ.filter fun complexAnalyticDef_134 => complexAnalyticDef_134.1 = false
variable (κ) in
def artinGaloisDef_162 : Finset (Bool × κ) := Finset.univ.filter fun complexAnalyticDef_134 => complexAnalyticDef_134.1 = true

theorem coeff_eq_lem_294 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : j < dep l) :
    (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 dep) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact dif_pos hj

theorem coeff_eq_zero_lem_242 {τ : Type} {dep : τ → ℕ} (l : τ) {j : ℕ} (hj : ¬ j < dep l) :
    (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]; exact dif_neg hj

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

theorem coeff_mem_of_mvpoly_poly_lem_54 (ρ : κ → MvPolynomial ι ℤ) (v : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n)) :
    (mvpolyPolyDef_556 φ s p ρ v.1.1).coeff v.1.2 ∈
      (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun w : ConvexMeasureNs106 (absDef_140 ι κ φ n s) =>
        -(IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F (-(IsWittSubspaceLePred124 p n (wittSubspaceDef_116 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hj' : j < absDef_140 ι κ φ n s (.inr (.inl c)) := hj
    have hc : (mvpolyPolyDef_556 φ s p ρ (false, c)).coeff j = X (⟨(.inr (.inl c), j), hj'⟩ : ConvexMeasureNs106 (absDef_140 ι κ φ n s)) :=
      coeff_eq_lem_294 p (dep := absDef_140 ι κ φ n s) (.inr (.inl c)) hj'
    have h1 : (false, c) ∈ wittSubspaceDef_116 κ := by simp [wittSubspaceDef_116]
    have h2 : (.inr (.inl c) : CombinatoricsGraphNs618 ι κ φ s) ∈ absDef_418 (ι := ι) (φ := φ) (s := s) κ := by simp [absDef_418]
    have hw : (IsWittSubspaceLePred124 p n (wittSubspaceDef_116 κ) (⟨((false, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n)) : ℤ) =
        IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := φ) (s := s) κ) (⟨(.inr (.inl c), j), hj'⟩ : ConvexMeasureNs106 (absDef_140 ι κ φ n s)) := by
      simp only [IsWittSubspaceLePred124]; rw [if_pos h1, if_pos h2]; rfl
    rw [hc, hw]; exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
  · have hw : (IsWittSubspaceLePred124 p n (wittSubspaceDef_116 κ) (⟨((true, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n)) : ℤ) = 0 := by simp [IsWittSubspaceLePred124, wittSubspaceDef_116]
    rw [hw]; exact witt_subspace_mem_of_mvpoly_poly_lem_56 _ _

theorem mono_prop_lem_22 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : ArtinGaloisNs1088 p τ (MatrixLinearNs370.AlgClosureLoc6 p)) : Monotone (wittSubspaceDef_78 dep (MatrixLinearNs370.AlgClosureLoc6 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittJetPolynomials.mono_mem_lem_14 _ h (AddSubgroup.mem_comap.1 hP))

theorem witt_subspace_mem_lem_286 {τ : Type} [Fintype τ] [DecidableEq τ] {dep : τ → ℕ} (T : Finset τ)
    (y : ArtinGaloisNs1088 p τ (MatrixLinearNs370.AlgClosureLoc6 p)) (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) : P ∈ (wittSubspaceDef_78 dep (MatrixLinearNs370.AlgClosureLoc6 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (witt_subspace_mem_of_mvpoly_poly_lem_56 _ _)

variable {p} in
theorem coeff_mem_of_mvpoly_poly_lem_70 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (v : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n)) :
    (mvpolyPolyDef_556 φ s p ρ v.1.1).coeff v.1.2 ∈
      (wittSubspaceDef_78 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := φ) κ i)
        (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(IsWittSubspaceLePred124 p n (artinGaloisDef_162 κ) v : ℤ)) := by
  set y := wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) with hy
  have h_ne_zero_hyp_884 := mono_prop_lem_22 p (n := n) (dep := absDef_140 ι κ φ n s) (IsAbsLePred118 (ι := ι) (φ := φ) κ i) y
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  dsimp only
  cases b
  · have hw : (IsWittSubspaceLePred124 p n (artinGaloisDef_162 κ) (⟨((false, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n)) : ℤ) = 0 := by simp [IsWittSubspaceLePred124, artinGaloisDef_162]
    rw [hw]; exact witt_subspace_mem_lem_286 p _ _ _
  · have hU : ∀ l : CombinatoricsGraphNs618 ι κ φ s, l ∈ IsAbsLePred118 (ι := ι) (φ := φ) κ i → absDef_140 ι κ φ n s l = n →
        WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
          (threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) l -
            ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y l) := fun l hl hd => by
      have h := witt_subspace_mem_lem_446 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := absDef_140 ι κ φ n s) (n := n)
        (IsAbsLePred118 (ι := ι) (φ := φ) κ i) y l (m := n - 1) (by rw [hd]; omega)
      simpa [hl, hd] using h
    have mvpoly_poly_coeff_eq_lem_106 : ∀ l, ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y l =
        ((artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) : WittVector p _) := fun l => by
      simp [ArtinGaloisNs1088.map, hy, wittDef_82]
    have h3 : aeval (fun m => ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y (.inl m)) (ρ c) =
        ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y (.inr (.inl c)) := by
      have e1 : (fun m => ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y (.inl m)) =
          wittDef_82 p _ (fun m => artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m)) :=
        funext fun m => mvpoly_poly_coeff_eq_lem_106 (.inl m)
      rw [e1, WittSubspaceNs738.witt_eq_of_mvpoly_poly_lem, mvpoly_poly_coeff_eq_lem_106]
      rfl
    have hsub := WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_2 h_ne_zero_hyp_884 (by norm_num : (-1 : ℤ) ≤ 0)
      (c := fun m => ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y (.inl m))
      (u := fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m))
      (fun m => by rw [mvpoly_poly_coeff_eq_lem_106]; exact WittSubspaceNs738.witt_eq_lem_70 _)
      (fun m => hU (.inl m) (by simp [IsAbsLePred118]) rfl) (ρ c)
    have hE : WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := φ) κ i) y) (-1) (n - 1)
        (mvpolyPolyDef_556 φ s p ρ (true, c)) := by
      have e : mvpolyPolyDef_556 φ s p ρ (true, c) =
          (aeval (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ c) -
            aeval (fun m => ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y (.inl m)) (ρ c)) +
          -(threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c)) -
            ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s)) y (.inr (.inl c))) := by
        show aeval (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ c) -
          threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c)) = _
        rw [h3]; ring
      rw [e]; exact hsub.add (hU _ (by simp [IsAbsLePred118]) rfl).mvpoly_poly_eq_lem_14
    have hw : (-(IsWittSubspaceLePred124 p n (artinGaloisDef_162 κ) (⟨((true, c), j), hj⟩ : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n)) : ℤ)) = -1 * (p : ℤ) ^ j := by
      simp [IsWittSubspaceLePred124, artinGaloisDef_162, IsWittSubspaceLePred10]
    rw [hw]; exact hE j (by have : j < n := hj; omega)
end split

section h_step_hyp_13414
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

variable (κ n) in
def integralDef_36 : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n)) := fun c =>
  threeSiteGhzOrWittVar p (IsWittSubspaceLePred10 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (false, c) + threeSiteGhzOrWittVar p (IsWittSubspaceLePred10 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (true, c)

theorem witt_subspace_eq_of_supp_lem_6 (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred10 κ n))
    (ha : a ∈ (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (integralDef_36 κ n p) (monomial B 1)).support) :
    Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (Bool × κ))) a =
      Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset κ)) B := by
  have hK : ∀ (u : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n) → ℤ) (c : MatrixLinearNs370.AlgClosureLoc6 p),
      algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n)) c ∈ (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) u).F 0 :=
    fun u c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c
  apply le_antisymm
  · have hV : ∀ c m, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p (IsWittSubspaceLePred10 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) 1 m (integralDef_36 κ n p c) :=
      fun c m => (witt_subspace_prop_lem_24 p (τ := Bool × κ) (dep := IsWittSubspaceLePred10 κ n) (false, c) rfl m).add
        (witt_subspace_prop_lem_24 p (τ := Bool × κ) (dep := IsWittSubspaceLePred10 κ n) (true, c) rfl m)
    have h := coeff_eq_lem_284 (wittSubspaceDef_172 p (IsWittSubspaceLePred10 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) (hK _)
      (fun v : ConvexMeasureNs106 (fun _ : κ => n) => (IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (integralDef_36 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : (IsWittSubspaceLePred124 p n Finset.univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124]
        rw [e]; exact h1) B
    have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    rw [WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52] at h2
    exact_mod_cast h2
  · have hV : ∀ c m, WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun v : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n) => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ))
        (-1) m (integralDef_36 κ n p c) :=
      fun c m => (witt_subspace_eq_lem_3110 p (τ := Bool × κ) (dep := IsWittSubspaceLePred10 κ n) (false, c) rfl m).add
        (witt_subspace_eq_lem_3110 p (τ := Bool × κ) (dep := IsWittSubspaceLePred10 κ n) (true, c) rfl m)
    have h := coeff_eq_lem_284 (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun v : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n) => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (hK _)
      (fun v : ConvexMeasureNs106 (fun _ : κ => n) => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (integralDef_36 κ n p) (fun v => by
        have h1 := hV v.1.1 v.1.2 v.1.2 le_rfl
        have e : -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124]
        rw [e]; exact h1) B
    have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    rw [witt_subspace_eq_lem_404, witt_subspace_eq_lem_404] at h2
    exact_mod_cast neg_le_neg_iff.1 h2

theorem witt_subspace_eq_of_mvpoly_poly_lem_378 (ρ : κ → MvPolynomial ι ℤ) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 φ s p ρ) (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (integralDef_36 κ n p) (monomial B 1)) =
      IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n)
        (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s) :=
    (ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 (n := n) φ s p ρ) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s))
  let ε : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s) :=
    (IsCoreArithmeticEqPred10 (ι := ι) (κ := κ) (φ := φ) (s := s) p n : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (absDef_140 ι κ φ n s))
  have hb : ∀ b : Bool, WittVector.truncate n (WittVector.map σ (threeSiteGhzOrWittVar p (IsWittSubspaceLePred10 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (b, c))) =
      WittVector.truncate n (mvpolyPolyDef_556 φ s p ρ (b, c)) := fun b =>
    witt_eq_lem_228 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 (n := n) φ s p ρ) (b, c)
  have hε : ∀ m, WittVector.map ε (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) m) =
      threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    rw [WittVector.map_coeff]
    by_cases hjm : j < n
    · rw [coeff_eq_lem_294 p (dep := fun _ : ι => n) m hjm,
        coeff_eq_lem_294 p (dep := absDef_140 ι κ φ n s) (.inl m) (show j < absDef_140 ι κ φ n s (.inl m) from hjm)]
      show rename (primeDef_138 (κ := κ) (φ := φ) (s := s) n)
        (X (⟨(m, j), hjm⟩ : ConvexMeasureNs106 (fun _ : ι => n)) : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n)) = _
      exact rename_X _ _
    · rw [coeff_eq_zero_lem_242 p (dep := fun _ : ι => n) m hjm,
        coeff_eq_zero_lem_242 p (dep := absDef_140 ι κ φ n s) (.inl m) (show ¬ j < absDef_140 ι κ φ n s (.inl m) from hjm), map_zero]
  have matrix_linear_mem_lem_1702 : WittVector.truncate n (WittVector.map σ (integralDef_36 κ n p c)) =
      WittVector.truncate n (WittVector.map ε (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c))) := by
    rw [WittSubspaceNs738.polynomial_rings_eq_of_mvpoly_poly_lem_142, funext hε, integralDef_36, map_add, map_add, hb, hb, ← map_add]
    congr 1
    show threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c)) +
      (aeval (fun m => threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ c) -
        threeSiteGhzOrWittVar p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c))) = _
    ring
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) matrix_linear_mem_lem_1702
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff, WittVector.map_coeff] at h
  exact h
end h_step_hyp_13414

section mono
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ} (p : ℕ) [Fact p.Prime]

theorem witt_subspace_prop_of_mvpoly_poly_lem_96 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred10 κ n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 (n := n) φ s p ρ) (monomial a 1) ∈
      IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) 1 (k * deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a) := by
  have h := coeff_eq_lem_284 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred10 κ n) (wittSubspaceDef_172 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ)
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c)
    (fun v : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n) => (k : ℤ) * (IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (mvpolyPolyDef_556 (n := n) φ s p ρ) (fun v => by
      have h1 := (witt_subspace_prop_of_mvpoly_poly_lem_370 (φ := φ) (s := s) (n := n) p hk ρ hρ v.1.1 v.1.2) v.1.2 le_rfl
      have e : (k : ℤ) * (IsWittSubspaceLePred124 p n Finset.univ v : ℤ) = (k : ℤ) * (p : ℤ) ^ v.1.2 := by simp [IsWittSubspaceLePred124, IsWittSubspaceLePred10]
      rw [e]; exact h1) a
  rw [witt_subspace_eq_lem_1368] at h
  refine supp_iff_lem_50.2 fun b hb => ?_
  have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h2
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ φ s))) b : ℝ) ≤
      k * (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) := by exact_mod_cast h2
  have e1 : deg_ne_lem p (1 : CombinatoricsGraphNs618 ι κ φ s → ℝ) b = deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ φ s))) b := by
    congr 1; funext l; simp [wittSubspaceDef_564]
  rw [e1, witt_subspace_eq_lem_3214 (p := p) (dep := absDef_140 ι κ φ n s) (n := n) (witt_subspace_le_lem_984 hn) Finset.univ b, witt_subspace_eq_lem_3214 (p := p) (dep := IsWittSubspaceLePred10 κ n) (n := n) (fun _ => le_rfl) Finset.univ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  calc (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ φ s))) b : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (CombinatoricsGraphNs618 ι κ φ s))) b : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ k * (Finsupp.weight (IsWittSubspaceLePred124 p n (Finset.univ : Finset (Bool × κ))) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right h3 hp
    _ = _ := by ring

theorem witt_subspace_prop_of_mvpoly_poly_lem_118 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred10 κ n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 (n := n) φ s p ρ) (monomial a 1) ∈
      IsSubmoduleAbsLePred4 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := φ) (s := s) κ)) (deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a) := by
  have h := coeff_eq_lem_284 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred10 κ n) (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun w : ConvexMeasureNs106 (absDef_140 ι κ φ n s) =>
      -(IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := φ) (s := s) κ) w : ℤ))
    (fun c => by rw [MvPolynomial.algebraMap_eq]; exact WittJetPolynomials.polynomial_rings_mem_lem_514 _ c)
    (fun v : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n) => -(IsWittSubspaceLePred124 p n (wittSubspaceDef_116 κ) v : ℤ)) (mvpolyPolyDef_556 (n := n) φ s p ρ) (coeff_mem_of_mvpoly_poly_lem_54 p ρ) a
  rw [witt_subspace_eq_lem_404] at h
  refine supp_iff_lem_72.2 fun b hb => ?_
  have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
  rw [witt_subspace_eq_lem_404] at h2
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p n (wittSubspaceDef_116 κ)) a : ℝ) ≤
      (Finsupp.weight (IsWittSubspaceLePred124 p n (absDef_418 (ι := ι) (φ := φ) (s := s) κ)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [witt_subspace_eq_lem_3214 (p := p) (dep := absDef_140 ι κ φ n s) (n := n) (witt_subspace_le_lem_984 hn) _ b, witt_subspace_eq_lem_3214 (p := p) (dep := IsWittSubspaceLePred10 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (IsWittSubspaceLePred124 p n (wittSubspaceDef_116 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (IsWittSubspaceLePred124 p n (wittSubspaceDef_116 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring

variable {p} in
theorem witt_subspace_prop_of_mvpoly_poly_lem_312 (hn : 0 < n) {k : ℕ} (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (g : ι → Fin (matrixLinearDef_164 ι n s k + 1)) (a : CombinatoricsGraphNs4 (IsWittSubspaceLePred10 κ n)) :
    mvpoly_poly_eq_lem_4 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 (n := n) φ s p ρ) (monomial a 1)) ∈
      IsSubmoduleAbsLePred4 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := φ) κ i)) (deg_ne_lem p (wittSubspaceDef_564 (artinGaloisDef_162 κ)) a) := by
  have h := coeff_eq_lem_284 (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := IsWittSubspaceLePred10 κ n) (wittSubspaceDef_78 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred118 (ι := ι) (φ := φ) κ i)
      (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))))
    (fun c => witt_subspace_mem_lem_286 p _ _ _) (fun v : ConvexMeasureNs106 (IsWittSubspaceLePred10 κ n) => -(IsWittSubspaceLePred124 p n (artinGaloisDef_162 κ) v : ℤ)) (mvpolyPolyDef_556 (n := n) φ s p ρ)
    (coeff_mem_of_mvpoly_poly_lem_70 hn z ρ u i g) a
  rw [witt_subspace_eq_lem_404] at h
  have h' := AddSubgroup.mem_comap.1 h
  refine supp_iff_lem_72.2 fun b hb => ?_
  have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h' b hb
  rw [witt_subspace_eq_lem_404] at h2
  have h3 : (Finsupp.weight (IsWittSubspaceLePred124 p n (artinGaloisDef_162 κ)) a : ℝ) ≤
      (Finsupp.weight (IsWittSubspaceLePred124 p n (IsAbsLePred118 (ι := ι) (φ := φ) κ i)) b : ℝ) := by
    exact_mod_cast neg_le_neg_iff.1 h2
  rw [witt_subspace_eq_lem_3214 (p := p) (dep := absDef_140 ι κ φ n s) (n := n) (witt_subspace_le_lem_984 hn) _ b, witt_subspace_eq_lem_3214 (p := p) (dep := IsWittSubspaceLePred10 κ n) (n := n) (fun _ => le_rfl) _ a]
  have hp : (0 : ℝ) ≤ (p : ℝ) / (p : ℝ) ^ n := by positivity
  have := mul_le_mul_of_nonneg_right h3 hp
  calc (Finsupp.weight (IsWittSubspaceLePred124 p n (artinGaloisDef_162 κ)) a : ℝ) * p / (p : ℝ) ^ n
        = (Finsupp.weight (IsWittSubspaceLePred124 p n (artinGaloisDef_162 κ)) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by ring
    _ ≤ _ := this
    _ = _ := by ring
end mono

section main
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

theorem witt_subspace_mem_of_prime_lem_42 {τ V : Type} [Fintype τ] [DecidableEq τ] (p : ℕ) [Fact p.Prime] (dep : τ → ℕ) (N : ℝ)
    (y : V → τ → ℤ) (x₀ : ArtinGaloisJoinNs (CoreArithmeticNs2806 τ V)) (l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 τ V)))
    {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (h₀ : q ∈ submoduleAbsDef_12 p dep N y x₀) (h : ∀ x ∈ l, q ∈ submoduleAbsDef_12 p dep N y x) :
    q ∈ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    show q ∈ submoduleAbsDef_12 p dep N y x ⊓ submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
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

end WittSubspaceGenNs

open WittSubspaceGenNs in
theorem matrix_linear_eq_lem_7042 : IsMvpolyPolyPrimeLePred2 := by
  intro h_step_hyp_32908 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ _ _ hcong i B A complex_analytic_eq_lem_248 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (CombinatoricsGraphNs618 ι κ φ s)) l, 0 ≤ wittSubspaceDef_564 T l := fun T l => by unfold wittSubspaceDef_564; split_ifs <;> norm_num
  have absDef_164 : ∀ v l, artinGaloisDef_864 (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ absDef_140 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (witt_subspace_le_lem_984 hn l))
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_378 p ρ B, sum_mem_lem_1864 _ _ A (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a)]
  set G := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (integralDef_36 κ n p) (monomial B 1) with hG
  set σ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (IsWittSubspaceLePred10 κ n) (mvpolyPolyDef_556 (n := n) φ s p ρ) with hσ
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ G.support, deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a = deg_ne_lem p 1 B := fun a ha => by
    have e1 : deg_ne_lem p (1 : κ → ℝ) B = deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [wittSubspaceDef_564]
    rw [e1, witt_subspace_eq_lem_3214 (p := p) (dep := IsWittSubspaceLePred10 κ n) (n := n) (fun _ => le_rfl) _ a,
      witt_subspace_eq_lem_3214 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, witt_subspace_eq_of_supp_lem_6 p B a ha]
  have h_prod_mem_hyp_44 : ∀ S : Finset (CombinatoricsGraphNs4 (IsWittSubspaceLePred10 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDef_258 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := witt_subspace_prop_of_mvpoly_poly_lem_96 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [IsPolyCoeffNatDegLePred6 a (hS ha)] at h1
      have h2 := witt_subspace_mem_lem_190 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact supp_iff_lem_40.2 fun b hb => (supp_iff_lem_50.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y' (.inl ())))
        (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := φ) (s := s) κ)) (artinGaloisDef_1422 k s * N) := by
    refine h_step_hyp_32908 p (absDef_140 ι κ φ n s) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (artinGaloisDef_1422 k s * N)
      (fun l _ => absDef_164 _ l) subset_rfl ?_
    have h0 : wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittDef_82, artinGaloisDef_864]
    rw [h0, witt_subspace_le_lem_392]
    refine Submodule.sum_mem _ fun a ha => ?_
    have matrix_linear_eq_lem_2406 := (Finset.mem_filter.1 ha).2
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_118 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ IsSubmoduleAbsLtPred6 p (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittSubspaceDef_564 (absDef_418 (ι := ι) (φ := φ) (s := s) κ)) (artinGaloisDef_1422 k s * N) :=
      supp_iff_lem_16.2 fun b hb => matrix_linear_eq_lem_2406.trans_le (supp_iff_lem_72.1 h1 b hb)
    have h3 := witt_subspace_mem_lem_364 h2 (supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 (hω _) b : A ∈ IsSubmoduleAbsLePred4 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have h_step_hyp_31558 : ∀ g : ι → Fin (matrixLinearDef_164 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (y' (.inr (.inr (i, g)))))
          (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := φ) κ i)) (2 * artinGaloisDef_1422 k s * N) := by
    intro g
    refine h_step_hyp_32908 p (absDef_140 ι κ φ n s) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * artinGaloisDef_1422 k s * N) (fun l _ => absDef_164 _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
    have hsplit : deg_ne_lem p (wittSubspaceDef_564 (Finset.univ : Finset (Bool × κ))) a =
        deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_116 κ)) a + deg_ne_lem p (wittSubspaceDef_564 (artinGaloisDef_162 κ)) a := by
      rw [← witt_subspace_eq_lem_2420]; congr 1; funext complexAnalyticDef_134
      rcases complexAnalyticDef_134 with ⟨b, c⟩; cases b <;> simp [wittSubspaceDef_564, wittSubspaceDef_116, artinGaloisDef_162]
    have hE : 2 * artinGaloisDef_1422 k s * N < deg_ne_lem p (wittSubspaceDef_564 (artinGaloisDef_162 κ)) a := by
      have := IsPolyCoeffNatDegLePred6 a polynomial_rings_lt_lem_106; push_neg at matrix_linear_eq_lem_2406; linarith
    have h1 := witt_subspace_prop_of_mvpoly_poly_lem_312 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ submoduleDef_36 (absDef_140 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (artinGaloisDef_864 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (wittSubspaceDef_564 (IsAbsLePred118 (ι := ι) (φ := φ) κ i)) (2 * artinGaloisDef_1422 k s * N) :=
      Submodule.mem_comap.2 (supp_iff_lem_16.2 fun b hb => hE.trans_le (supp_iff_lem_72.1 h1 b hb))
    have h3 := witt_subspace_mem_lem_166 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold IsSuppSubsetPred2
  refine ⟨add_mem (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)) (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (polynomialRingsDef_1168 κ n i) ⊔ submoduleAbsDef_12 p (absDef_140 ι κ φ n s) N y' (absDef_304 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold polynomialRingsDef_1168
  refine witt_subspace_mem_of_prime_lem_42 p _ N y' _ _ (h_step_hyp_31558 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_hyp_31558 g

end Arithmetic2.ConstantTuple
