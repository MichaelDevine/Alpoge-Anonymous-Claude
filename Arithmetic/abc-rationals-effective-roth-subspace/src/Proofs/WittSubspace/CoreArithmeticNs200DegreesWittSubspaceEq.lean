import Proofs.MatrixLinear.CoreArithmeticNs200PrimeStruct82
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.CoreArithmetic.CoreArithmeticNs200CoreArithmeticNe

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open scoped BigOperators
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)

private theorem witt_subspace_eq_lem_404 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← WittJetPolynomials.supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem witt_subspace_eq_lem_1368 {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← WittJetPolynomials.supp_sum_mem_lem_52]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem witt_subspace_mem_of_mvpoly_poly_lem_56 {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (WittJetPolynomials.mvpolyPolyDef_300 K fun v => -(w v : ℤ)).F 0 :=
  WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.2 fun a _ => by rw [witt_subspace_eq_lem_404]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem witt_subspace_eq_lem_1478 (ω₁ ω₂ : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => ω₁ l + ω₂ l) a = deg_ne_lem p ω₁ a + deg_ne_lem p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]; ring
  | single v c => simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem matrix_linear_mem_of_coeff_lem_12 {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : ConvexMeasureNs106 dep → ℤ) (z : ArtinGaloisNs1088 p ι S)
    (hz : ∀ v : ConvexMeasureNs106 dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : CombinatoricsGraphNs4 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  WittJetPolynomials.FilteredRingGrading.mvpoly_poly_supp_eq_lem Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem witt_subspace_eq_lem_2946 (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (wittSubspaceDef_564 T) a = Finsupp.weight (IsWittSubspaceLePred124 p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', witt_subspace_eq_lem_3468 hn T a, mul_div_cancel_right₀ _ hp]

private theorem witt_subspace_mem_lem_180 (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : CoreArithmeticNs16 K dep}
    (h : P ∈ (WittJetPolynomials.mvpolyPolyDef_300 K fun v => -(IsWittSubspaceLePred124 p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ IsSubmoduleAbsLePred4 p dep K (wittSubspaceDef_564 T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  supp_iff_lem_72.2 fun b hb => by
    have hb' := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
    rw [witt_subspace_eq_lem_404, neg_le_neg_iff] at hb'
    rw [witt_subspace_eq_lem_2946 hn]
    gcongr
    exact_mod_cast hb'

end degrees

section mvpolyPolyDef_1390
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem coeff_eq_lem_846 (l : τ) {j : ℕ} (hj : j < dep l) :
    (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = X (⟨(l, j), hj⟩ : ConvexMeasureNs106 dep) := by
  simp [threeSiteGhzOrWittVar, hj]
  rfl

private theorem coeff_eq_zero_lem_48 (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l).coeff j = 0 := by
  simp [threeSiteGhzOrWittVar, not_lt.2 hj]

variable [DecidableEq τ]

private theorem mono_prop_lem_22 (T : Finset τ) (y : ArtinGaloisNs1088 p τ (MatrixLinearNs370.AlgClosureLoc6 p)) :
    Monotone (wittSubspaceDef_78 dep (MatrixLinearNs370.AlgClosureLoc6 p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (WittJetPolynomials.mono_mem_lem_14 _ h (AddSubgroup.mem_comap.1 hP))

private theorem witt_subspace_mem_lem_216 (T : Finset τ) (y : ArtinGaloisNs1088 p τ (MatrixLinearNs370.AlgClosureLoc6 p))
    (P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) : P ∈ (wittSubspaceDef_78 dep (MatrixLinearNs370.AlgClosureLoc6 p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (witt_subspace_mem_of_mvpoly_poly_lem_56 _ _)

variable [Fintype τ]

private theorem witt_subspace_prop_lem_822 (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p dep (MatrixLinearNs370.AlgClosureLoc6 p) n Finset.univ) 1 m (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l) := by
  simpa [hl] using witt_subspace_mem_lem_172 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := dep) (n := n) .univ l m

private theorem witt_subspace_eq_lem_3110 (l : τ) (hl : dep l = n) (m : ℕ) :
    WittJetPolynomials.LinearRecurrenceNs54 (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun v : ConvexMeasureNs106 dep => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) (-1) m
      (threeSiteGhzOrWittVar p dep (MatrixLinearNs370.AlgClosureLoc6 p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_eq_lem_846 p l hj, show -1 * (p : ℤ) ^ j = -(IsWittSubspaceLePred124 p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [IsWittSubspaceLePred124, hl]]
    exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
  · rw [coeff_eq_zero_lem_48 p l (not_lt.1 hj)]; exact zero_mem _

end mvpolyPolyDef_1390

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def wittSubspaceDef_434 : Bool × κ → ℕ := fun _ => n

variable (κ) in
def wittSubspaceDef_340 : Finset (Bool × κ) := Finset.univ.filter fun complexAnalyticDef_134 => complexAnalyticDef_134.1 = false

variable (κ) in
def mvpolyPolyDef_1182 : Finset (Bool × κ) := Finset.univ.filter fun complexAnalyticDef_134 => complexAnalyticDef_134.1 = true

variable (φ n s) in
def mvpolyPolyDef_764 (ρ : κ → MvPolynomial ι ℤ) :
    ArtinGaloisNs1088 p (Bool × κ) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s)) := fun complexAnalyticDef_134 =>
  if complexAnalyticDef_134.1 then aeval (fun m => threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ complexAnalyticDef_134.2) -
      threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl complexAnalyticDef_134.2))
  else threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl complexAnalyticDef_134.2))

private theorem coeff_mem_of_mvpoly_poly_lem_24 (ρ : κ → MvPolynomial ι ℤ)
    (v : ConvexMeasureNs106 (wittSubspaceDef_434 κ n)) :
    (mvpolyPolyDef_764 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun w : ConvexMeasureNs106 (primeDef_182 ι κ φ n s) =>
        -(IsWittSubspaceLePred124 p n (absDef_566 (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(IsWittSubspaceLePred124 p n (wittSubspaceDef_340 κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < primeDef_182 ι κ φ n s (.inr (.inl c)) := hj
    have hw : (IsWittSubspaceLePred124 p n (wittSubspaceDef_340 κ) ⟨((false, c), j), hj⟩ : ℤ) =
        IsWittSubspaceLePred124 p n (absDef_566 (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ wittSubspaceDef_340 κ := by simp [wittSubspaceDef_340]
      have h2 : (.inr (.inl c) : PolynomialRingsNs2322 ι κ φ s) ∈ absDef_566 κ := by simp [absDef_566]
      simp only [IsWittSubspaceLePred124, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (mvpolyPolyDef_764 φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      coeff_eq_lem_846 p _ hj']
    exact WittJetPolynomials.polynomial_rings_mem_lem_580 _ _
  · rw [show (IsWittSubspaceLePred124 p n (wittSubspaceDef_340 κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [IsWittSubspaceLePred124, wittSubspaceDef_340]]
    exact witt_subspace_mem_of_mvpoly_poly_lem_56 _ _

private theorem coeff_mem_of_mvpoly_poly_lem_82 (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (wittSubspaceDef_388 ι n s k + 1)) (v : ConvexMeasureNs106 (wittSubspaceDef_434 κ n)) :
    (mvpolyPolyDef_764 φ n s p ρ v.1.1).coeff v.1.2 ∈
      (wittSubspaceDef_78 (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred146 κ i)
        (wittDef_82 p _ (matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(IsWittSubspaceLePred124 p n (mvpolyPolyDef_1182 κ) v : ℤ)) := by
  let y := wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (IsWittSubspaceLePred124 p n (mvpolyPolyDef_1182 κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [IsWittSubspaceLePred124, mvpolyPolyDef_1182]]
    exact witt_subspace_mem_lem_216 p _ _ _
  let ideal_norm_ideal_iff_lem := ArtinGaloisNs1088.map (C : MatrixLinearNs370.AlgClosureLoc6 p →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s)) y
  have hU : ∀ l ∈ IsAbsLePred146 κ i, primeDef_182 ι κ φ n s l = n →
      WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_78 (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n (IsAbsLePred146 κ i) y) (-1) (n - 1)
        (threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) l - ideal_norm_ideal_iff_lem l) := fun l hl hd => by
    exact (witt_subspace_mem_lem_446 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) (dep := primeDef_182 ι κ φ n s) (n := n)
      (IsAbsLePred146 κ i) y l (m := n - 1) (by rw [hd]; omega)).core_arithmetic_eq_lem_216 (by simp [hl, hd])
  have h_mem_hyp_4048 : ∀ l, ideal_norm_ideal_iff_lem l = ((matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have h_mem_hyp_3336 : aeval (fun m => ideal_norm_ideal_iff_lem (.inl m)) (ρ c) = ideal_norm_ideal_iff_lem (.inr (.inl c)) := by
    rw [show (fun m => ideal_norm_ideal_iff_lem (.inl m)) = wittDef_82 p _ fun m =>
      matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => h_mem_hyp_4048 (.inl m), WittSubspaceNs738.witt_eq_of_mvpoly_poly_lem, h_mem_hyp_4048]
    rfl
  have hsub := WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_2 (mono_prop_lem_22 p (IsAbsLePred146 κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => ideal_norm_ideal_iff_lem (.inl m))
    (u := fun m => threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m))
    (fun m => by rw [h_mem_hyp_4048]; exact WittSubspaceNs738.witt_eq_lem_70 _)
    (fun m => hU (.inl m) (by simp [IsAbsLePred146]) rfl) (ρ c)
  have he : mvpolyPolyDef_764 φ n s p ρ (true, c) = (aeval (fun m => threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s)
      (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m)) (ρ c) - aeval (fun m => ideal_norm_ideal_iff_lem (.inl m)) (ρ c)) +
      -(threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inr (.inl c)) - ideal_norm_ideal_iff_lem (.inr (.inl c))) := by
    rw [h_mem_hyp_3336]; simp only [mvpolyPolyDef_764, ↓reduceIte]; ring
  rw [show -(IsWittSubspaceLePred124 p n (mvpolyPolyDef_1182 κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [IsWittSubspaceLePred124, mvpolyPolyDef_1182, wittSubspaceDef_434], he]
  exact (hsub.add (hU _ (by simp [IsAbsLePred146]) rfl).mvpoly_poly_eq_lem_14) j (by have : j < n := hj; omega)

variable (κ n) in
def suppDef_6 : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n)) := fun c =>
  threeSiteGhzOrWittVar p (wittSubspaceDef_434 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (false, c) +
    threeSiteGhzOrWittVar p (wittSubspaceDef_434 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (true, c)

theorem witt_subspace_eq_of_supp_lem_18 (B : CombinatoricsGraphNs4 (fun _ : κ => n)) (a : CombinatoricsGraphNs4 (wittSubspaceDef_434 κ n))
    (ha : a ∈ (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1)).support) :
    Finsupp.weight (IsWittSubspaceLePred124 p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (IsWittSubspaceLePred124 p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := matrix_linear_mem_of_coeff_lem_12 (wittSubspaceDef_172 p (wittSubspaceDef_434 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) n .univ)
      (WittJetPolynomials.polynomial_rings_mem_lem_514 _) (fun v => (IsWittSubspaceLePred124 p n .univ v : ℤ)) (suppDef_6 κ n p) (fun v => by
        rw [show (IsWittSubspaceLePred124 p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [IsWittSubspaceLePred124]]
        exact ((witt_subspace_prop_lem_822 p (dep := wittSubspaceDef_434 κ n) (false, v.1.1) rfl v.1.2).add
          (witt_subspace_prop_lem_822 p (dep := wittSubspaceDef_434 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    rw [WittJetPolynomials.supp_sum_mem_lem_52, WittJetPolynomials.supp_sum_mem_lem_52] at h2
    exact_mod_cast h2
  · have h := matrix_linear_mem_of_coeff_lem_12
      (WittJetPolynomials.mvpolyPolyDef_300 (MatrixLinearNs370.AlgClosureLoc6 p) fun v : ConvexMeasureNs106 (wittSubspaceDef_434 κ n) => -(IsWittSubspaceLePred124 p n .univ v : ℤ))
      (WittJetPolynomials.polynomial_rings_mem_lem_514 _) (fun v => -(IsWittSubspaceLePred124 p n .univ v : ℤ)) (suppDef_6 κ n p) (fun v => by
        rw [show -(IsWittSubspaceLePred124 p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [IsWittSubspaceLePred124]]
        exact ((witt_subspace_eq_lem_3110 p (dep := wittSubspaceDef_434 κ n) (false, v.1.1) rfl v.1.2).add
          (witt_subspace_eq_lem_3110 p (dep := wittSubspaceDef_434 κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
    rw [witt_subspace_eq_lem_404, witt_subspace_eq_lem_404, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem witt_subspace_eq_of_mvpoly_poly_lem_420 (ρ : κ → MvPolynomial ι ℤ) (B : CombinatoricsGraphNs4 (fun _ : κ => n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n) (mvpolyPolyDef_764 φ n s p ρ)
        (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1)) =
      primeDef_264 (κ := κ) (φ := φ) (s := s) p n (ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n)
        (fun c => aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s) :=
    (ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n) (mvpolyPolyDef_764 φ n s p ρ)).toRingHom
  let ε : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => n) →+* CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_182 ι κ φ n s) :=
    (primeDef_264 (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) m) =
      threeSiteGhzOrWittVar p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, coeff_eq_lem_846 p (dep := fun _ : ι => n) m hjm,
        coeff_eq_lem_846 p (dep := primeDef_182 ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [threeSiteGhzOrWittVar, hjm, ε, primeDef_264, primeDef_182]
  have matrix_linear_mem_lem_1702 : WittVector.truncate n (WittVector.map σ (suppDef_6 κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (threeSiteGhzOrWittVar p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (threeSiteGhzOrWittVar p (wittSubspaceDef_434 κ n) (MatrixLinearNs370.AlgClosureLoc6 p) (b, c))) =
        WittVector.truncate n (mvpolyPolyDef_764 φ n s p ρ (b, c)) := fun b =>
      witt_eq_lem_228 (dep := wittSubspaceDef_434 κ n) (mvpolyPolyDef_764 φ n s p ρ) (b, c)
    rw [WittSubspaceNs738.polynomial_rings_eq_of_mvpoly_poly_lem_142, funext hε, suppDef_6, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [mvpolyPolyDef_764]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) matrix_linear_mem_lem_1702
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem witt_subspace_mem_of_mvpoly_poly_lem_6 (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : CombinatoricsGraphNs4 (wittSubspaceDef_434 κ n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n) (mvpolyPolyDef_764 φ n s p ρ) (monomial a 1) ∈
      IsSubmoduleAbsLePred p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 .univ) (k * deg_ne_lem p (wittSubspaceDef_564 .univ) a) := by
  have hm : Monotone (wittSubspaceDef_172 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n .univ).F :=
    WittJetPolynomials.mono_mem_lem_14 _
  have hw : ∀ l : PolynomialRingsNs2322 ι κ φ s, primeDef_182 ι κ φ n s l = n → ∀ m, WittJetPolynomials.LinearRecurrenceNs54
      (wittSubspaceDef_172 p _ (MatrixLinearNs370.AlgClosureLoc6 p) n .univ) 1 m (threeSiteGhzOrWittVar p _ (MatrixLinearNs370.AlgClosureLoc6 p) l) :=
    fun l hl m => witt_subspace_prop_lem_822 p l hl m
  have hsplit : ∀ complexAnalyticDef_134 m, WittJetPolynomials.LinearRecurrenceNs54 (wittSubspaceDef_172 p _ (MatrixLinearNs370.AlgClosureLoc6 p) n .univ) k m
      (mvpolyPolyDef_764 φ n s p ρ complexAnalyticDef_134) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := WittSubspaceNs738.witt_subspace_prop_of_witt_mvpoly_lem_64 hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change WittJetPolynomials.LinearRecurrenceNs54 _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.core_arithmetic_eq_lem_216 (by ring)).add hy.mvpoly_poly_eq_lem_14
  have h := matrix_linear_mem_of_coeff_lem_12 (wittSubspaceDef_172 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) n .univ)
    (WittJetPolynomials.polynomial_rings_mem_lem_514 _)
    (fun v => (k : ℤ) * (IsWittSubspaceLePred124 p n .univ v : ℤ)) (mvpolyPolyDef_764 φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (IsWittSubspaceLePred124 p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [IsWittSubspaceLePred124, wittSubspaceDef_434]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [witt_subspace_eq_lem_1368] at h
  refine supp_iff_lem_50.2 fun b hb => ?_
  have h2 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h b hb
  rw [WittJetPolynomials.supp_sum_mem_lem_52] at h2
  rw [witt_subspace_eq_lem_2946 (core_arithmetic_le_lem_6654 hn), witt_subspace_eq_lem_2946 (dep := wittSubspaceDef_434 κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem witt_subspace_mem_of_mvpoly_poly_lem_116 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : CombinatoricsGraphNs4 (wittSubspaceDef_434 κ n)) :
    ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n) (mvpolyPolyDef_764 φ n s p ρ) (monomial a 1) ∈
      IsSubmoduleAbsLePred4 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 (absDef_566 κ))
        (deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_340 κ)) a) := by
  have h := matrix_linear_mem_of_coeff_lem_12 (K := MatrixLinearNs370.AlgClosureLoc6 p) _
    (WittJetPolynomials.polynomial_rings_mem_lem_514 _)
    _ (mvpolyPolyDef_764 φ n s p ρ) (coeff_mem_of_mvpoly_poly_lem_24 p ρ) a
  rw [witt_subspace_eq_lem_404] at h
  rw [witt_subspace_eq_lem_2946 (dep := wittSubspaceDef_434 κ n) (fun _ => le_rfl)]
  exact witt_subspace_mem_lem_180 (core_arithmetic_le_lem_6654 hn) _ h

theorem witt_subspace_prop_of_mvpoly_poly_lem_260 (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (wittSubspaceDef_388 ι n s k + 1)) (a : CombinatoricsGraphNs4 (wittSubspaceDef_434 κ n)) :
    mvpoly_poly_eq_lem_4 (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
             (wittDef_82 p _ (matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n) (mvpolyPolyDef_764 φ n s p ρ) (monomial a 1)) ∈
      IsSubmoduleAbsLePred4 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_564 (IsAbsLePred146 κ i))
        (deg_ne_lem p (wittSubspaceDef_564 (mvpolyPolyDef_1182 κ)) a) := by
  have h := matrix_linear_mem_of_coeff_lem_12 (K := MatrixLinearNs370.AlgClosureLoc6 p) _ (fun _ => witt_subspace_mem_lem_216 p _ _ _) _
    (mvpolyPolyDef_764 φ n s p ρ)
    (coeff_mem_of_mvpoly_poly_lem_82 p hn z ρ u i g) a
  rw [witt_subspace_eq_lem_404] at h
  rw [witt_subspace_eq_lem_2946 (dep := wittSubspaceDef_434 κ n) (fun _ => le_rfl)]
  exact witt_subspace_mem_lem_180 (core_arithmetic_le_lem_6654 hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem witt_subspace_mem_lem_14 (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 τ V)) (l : List (ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 τ
        V)))
    {q : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N} (h₀ : q ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y x) :
    q ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y x ⊓ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y (ArtinGaloisJoinNs.coreArithmeticDef_30 x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem supp_coeff_mem_of_mvpoly_poly_lem_54 {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem matrix_linear_eq_lem_13896 : IsMvpolyPolyPrimeLePred52 := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A complex_analytic_eq_lem_248 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (PolynomialRingsNs2322 ι κ φ s)) l, 0 ≤ wittSubspaceDef_564 T l := fun T l => by
    unfold wittSubspaceDef_564; split_ifs <;> norm_num
  have absDef_164 : ∀ v l, matrixDef_224 (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ primeDef_182 ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (core_arithmetic_le_lem_6654 hn l))
  rw [← witt_subspace_eq_of_mvpoly_poly_lem_420 p ρ B,
    supp_coeff_mem_of_mvpoly_poly_lem_54 _ _ A (fun a => polynomialRingsDef_56 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_340 κ)) a)]
  set G := ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) (suppDef_6 κ n p) (monomial B 1)
  set σ := ev (MatrixLinearNs370.AlgClosureLoc6 p) (wittSubspaceDef_434 κ n) (mvpolyPolyDef_764 φ n s p ρ)
  have IsPolyCoeffNatDegLePred6 : ∀ a ∈ G.support, deg_ne_lem p (wittSubspaceDef_564 .univ) a = deg_ne_lem p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = wittSubspaceDef_564 .univ from funext fun l => by simp [wittSubspaceDef_564],
      witt_subspace_eq_lem_2946 (dep := wittSubspaceDef_434 κ n) (fun _ => le_rfl),
      witt_subspace_eq_lem_2946 (dep := fun _ : κ => n) (fun _ => le_rfl),
      witt_subspace_eq_of_supp_lem_18 p B a ha]
  have h_prod_mem_hyp_44 : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      submoduleDef_258 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := witt_subspace_mem_of_mvpoly_poly_lem_6 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [IsPolyCoeffNatDegLePred6 a (hS ha), show (wittSubspaceDef_564 .univ : PolynomialRingsNs2322 ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [wittSubspaceDef_564]] at h1
      have h2 := witt_subspace_mem_lem_190 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact supp_iff_lem_40.2 fun b hb => (supp_iff_lem_50.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => polynomialRingsDef_56 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_340 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p _ (y' (.inl ())))
          (wittSubspaceDef_564 (absDef_566 κ)) (polynomialRingsDef_56 k s * N) := by
    refine hmono p _ (matrixDef_224 (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => absDef_164 _ l) subset_rfl ?_
    rw [show wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) (matrixDef_224 (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [wittDef_82, matrixDef_224], witt_subspace_le_lem_392]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ IsSubmoduleAbsLtPred6 p (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittSubspaceDef_564 (absDef_566 κ)) (polynomialRingsDef_56 k s * N) :=
      supp_iff_lem_16.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (supp_iff_lem_72.1 (witt_subspace_mem_of_mvpoly_poly_lem_116 (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := witt_subspace_mem_lem_364 h1 (supp_iff_lem_72.2 fun b _ => witt_subspace_le_lem_98 (hω _) b : A ∈ IsSubmoduleAbsLePred4 p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have h_step_hyp_31558 : ∀ g : ι → Fin (wittSubspaceDef_388 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ polynomialRingsDef_56 k s * N < deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_340 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDef_36 (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p) (wittDef_82 p _ (y' (.inr (.inr (i, g)))))
          (wittSubspaceDef_564 (IsAbsLePred146 κ i)) (2 * polynomialRingsDef_56 k s * N) := fun g => by
    refine hmono p _ (matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => absDef_164 _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := Finset.mem_filter.1 ha
    have hsplit : deg_ne_lem p (wittSubspaceDef_564 .univ) a =
        deg_ne_lem p (wittSubspaceDef_564 (wittSubspaceDef_340 κ)) a + deg_ne_lem p (wittSubspaceDef_564 (mvpolyPolyDef_1182 κ)) a := by
      rw [← witt_subspace_eq_lem_1478]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [wittSubspaceDef_564, wittSubspaceDef_340, mvpolyPolyDef_1182]
    have hE : 2 * polynomialRingsDef_56 k s * N < deg_ne_lem p (wittSubspaceDef_564 (mvpolyPolyDef_1182 κ)) a := by
      have := IsPolyCoeffNatDegLePred6 a polynomial_rings_lt_lem_106; have := not_lt.1 matrix_linear_eq_lem_2406; linarith
    have h1 : σ (monomial a 1) ∈ submoduleDef_36 (primeDef_182 ι κ φ n s) (MatrixLinearNs370.AlgClosureLoc6 p)
        (wittDef_82 p _ (matrixDef_224 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (wittSubspaceDef_564 (IsAbsLePred146 κ i)) (2 * polynomialRingsDef_56 k s * N) :=
      Submodule.mem_comap.2 (supp_iff_lem_16.2 fun b hb =>
        hE.trans_le (supp_iff_lem_72.1 (witt_subspace_prop_of_mvpoly_poly_lem_260 p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (witt_subspace_mem_lem_166 (hω _) h1 A)
  refine ⟨add_mem (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)) (h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ Arithmetic2.ConstantTuple.submoduleAbsDef_12 p (primeDef_182 ι κ φ n s) N y' (polynomialRingsDef_216 κ n i) ⊔
    Arithmetic2.ConstantTuple.submoduleAbsDef_12 p (primeDef_182 ι κ φ n s) N y' (mvpolyPolyAbsDef_40 κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_prod_mem_hyp_44 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine witt_subspace_mem_lem_14 p _ N y' _ _ (h_step_hyp_31558 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_step_hyp_31558 g

end ExplicitBounds.CoreArithmeticNs200
