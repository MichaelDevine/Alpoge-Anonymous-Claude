module
public import Proofs.WittSubspace.WittSubspaceNs738PolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
open MvPolynomial WittJetPolynomials

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section primeDef_188
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : FilteredRingGrading S} {m : ℕ} {σ : Type}

theorem witt_eq_lem_70 (c : ℤ) : LinearRecurrenceNs54 Φ 0 m (c : WittVector p S) := by
  induction c using Int.induction_on with
  | zero => simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | succ k ih => simpa using ih.add LinearRecurrenceNs54.mvpoly_poly_eq_lem
  | pred k ih => simpa [sub_eq_add_neg] using ih.add LinearRecurrenceNs54.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14

theorem witt_subspace_prop_of_witt_mvpoly_lem_64 (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ)
    (hu : ∀ i, LinearRecurrenceNs54 Φ γ m (u i)) {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) :
    LinearRecurrenceNs54 Φ (e₀ * γ) m (aeval u P) := by
  classical
  rw [P.as_sum, map_sum]
  refine LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have key (s : Finset σ) : LinearRecurrenceNs54 Φ ((∑ i ∈ s, a i : ℕ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    refine Finset.induction_on s (by simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem) fun i s hi ih => ?_
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
    exact ((hu i).pow _).mul ih
  rw [aeval_monomial, algebraMap_int_eq, eq_intCast, Finsupp.prod]
  exact ((witt_eq_lem_70 _).mul (key _)).mono hm <| (zero_add _).trans_le <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast (le_totalDegree ha).trans hP) hγ

theorem witt_subspace_prop_of_witt_mvpoly_lem_2 (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, LinearRecurrenceNs54 Φ 0 m (c i)) (hu : ∀ i, LinearRecurrenceNs54 Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    LinearRecurrenceNs54 Φ γ m (aeval u P - aeval c P) := by
  have hu0 (i : σ) : LinearRecurrenceNs54 Φ 0 m (u i) := by simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | add P Q hP hQ => simpa only [map_add, add_sub_add_comm] using hP.add hQ
  | mul_X P i hP =>
    have h_step_hyp_54798 := (witt_subspace_prop_of_witt_mvpoly_lem_64 hm le_rfl hc (le_refl P.totalDegree)).core_arithmetic_eq_lem_216 (mul_zero _)
    have h := ((hP.mul (hu0 i)).core_arithmetic_eq_lem_216 (add_zero γ)).add ((h_step_hyp_54798.mul (hu i)).core_arithmetic_eq_lem_216 (zero_add γ))
    convert h using 1
    simp only [map_mul, aeval_X]; ring

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A)
    (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

theorem witt_eq_of_mvpoly_poly_lem (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (wittDef_82 p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  rw [← eq_intCast (Int.castRingHom (WittVector p S)), ← aeval_eq_eval, polynomial_rings_eq_of_mvpoly_poly_lem_142]
  rfl

theorem witt_subspace_eq_lem_1906 {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : ArtinGaloisNs1088.convexMeasureDef_12 k (wittDef_82 p S z) = wittDef_82 p S z :=
  funext fun l => Function.iterate_fixed (map_intCast _ (z l)) (k l)

theorem coeff_eq_lem_872 {ι : Type} (k : ι → ℕ) (x y : ArtinGaloisNs1088 p ι S) :
    ArtinGaloisNs1088.convexMeasureDef_12 k (x - y) = ArtinGaloisNs1088.convexMeasureDef_12 k x - ArtinGaloisNs1088.convexMeasureDef_12 k y :=
  funext fun l => iterate_map_sub _ (k l) (x l) (y l)

theorem coeff_eq_lem_784 [CharP S p] {ι : Type} (k : ι → ℕ) (x : ArtinGaloisNs1088 p ι S) (l : ι) (j : ℕ) :
    (ArtinGaloisNs1088.convexMeasureDef_12 k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff (x l) (k l) j

theorem coeff_mem_lem_80 [CharP S p] {ι : Type} (k : ι → ℕ) (x : ArtinGaloisNs1088 p ι S) (l : ι) {γ : ℤ}
    (h : LinearRecurrenceNs54 Φ γ m (x l)) {j : ℕ} (hj : j ≤ m) :
    (ArtinGaloisNs1088.convexMeasureDef_12 k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [coeff_eq_lem_784, show γ * (p : ℤ) ^ k l * (p : ℤ) ^ j = ((p ^ k l : ℕ) : ℤ) * (γ * (p : ℤ) ^ j) by
    push_cast; ring]
  exact Φ.pow (h j hj) _
end primeDef_188

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def IsMvpolyPolyMvpolyLePred2 (Ξ : ι → MvPolynomial (Fin d) ℤ) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : Fin d => n) :=
  ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => aeval (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem witt_subspace_eq_lem_308 (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : CoreArithmeticNs16 K dep) :
    ev K _ (wittDef_82 p K z) (ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R) =
      ev K dep (wittDef_82 p K fun l => eval z (Ξ l)) R := by
  have h_step_hyp_60028 (l : ι) : WittVector.truncate n
      (WittVector.map (ev K (fun _ : Fin d => n) (wittDef_82 p K z) : _ →+* K)
        (aeval (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l))) =
      WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K) := by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142, ← witt_eq_of_mvpoly_poly_lem, polynomial_rings_eq_of_mvpoly_poly_lem_142]
    congr 2
    funext i
    exact witt_eq_lem_228 (K := K) (dep := fun _ : Fin d => n) (wittDef_82 p K z) i
  rw [witt_eq_lem_238, ← witt_subspace_eq_lem_1906 fun l => n - dep l]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => TruncatedWittVector.ext fun j => ?_) R
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) (h_step_hyp_60028 l)
  simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittDef_82] at hj
  simp only [WittVector.coeff_truncate, IsMvpolyPolyMvpolyLePred2, ArtinGaloisNs1088.map, WittVector.map_coeff, coeff_eq_lem_784, map_pow,
    wittDef_82, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem sum_eq_lem_1752 (hn : ∀ l, dep l ≤ n) (a : CombinatoricsGraphNs4 dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (absDef_436 p a l : ℤ) : ℤ) : ℝ) * p = deg_ne_lem p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_eq_lem_1924]
  push_cast
  simp only [Finset.sum_mul, Pi.one_apply, one_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [pow_sub₀ _ hp (hn l)]; field_simp

theorem witt_subspace_eq_lem_370 (a : CombinatoricsGraphNs4 fun _ : Fin d => n) :
    ((Finsupp.weight (IsWittSubspaceLePred124 p n Finset.univ) a : ℕ) : ℝ) * p = deg_ne_lem p 1 a * (p : ℝ) ^ n := by
  simpa [witt_subspace_eq_lem_980] using
    witt_subspace_eq_lem_3468 (p := p) (dep := fun _ : Fin d => n) (fun _ => le_rfl) Finset.univ a

theorem witt_subspace_mem_of_tot_deg_lem_2 (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (h_step_hyp_60028 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ}
    {R : CoreArithmeticNs16 K dep} (hR : R ∈ IsSubmoduleAbsLePred p dep K 1 N) :
    ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R ∈ IsSubmoduleAbsLePred p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F := mono_mem_lem_14 _
  have hw (j : ℕ) (i : Fin d) : LinearRecurrenceNs54 (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ) 1 j
      (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K i) := by
    simpa using witt_subspace_mem_lem_172 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
  have hΦ : ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R ∈
      (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine witt_subspace_mem_of_mono_supp_lem _ hm (fun c => polynomial_rings_mem_lem_514 _ c)
      (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => coeff_mem_lem_80 (fun l => n - dep l) (fun l => aeval (threeSiteGhzOrWittVar p _ K) (Ξ l)) l
        (witt_subspace_prop_of_witt_mvpoly_lem_64 hm zero_le_one (hw j) (h_step_hyp_60028 l)) le_rfl) fun a ha => ?_
    have e : ((∑ l, (e₀ : ℤ) * 1 * (p : ℤ) ^ (n - dep l) * (absDef_436 p a l : ℤ) : ℤ) : ℝ) * p =
        e₀ * (deg_ne_lem p 1 a * (p : ℝ) ^ n) := by
      rw [← sum_eq_lem_1752 hn a]; push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Int.le_floor, le_div_iff₀ hp, e, mul_assoc]
    gcongr
    exact supp_iff_lem_50.1 hR a ha
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := supp_iff_of_mvpoly_poly_lem_8.1 hΦ a ha
  rw [supp_sum_mem_lem_52, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, witt_subspace_eq_lem_370] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem witt_subspace_mem_lem_210 (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : CoreArithmeticNs16 K dep}
    (hR : R ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := wittSubspaceDef_78 (fun _ : Fin d => n) K n Finset.univ (wittDef_82 p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => mono_mem_lem_14 _ hxy hQ
  have hK (c : K) : algebraMap K _ c ∈ Φ.F 0 := by
    change mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K ω) (algebraMap K _ c) ∈ (mvpolyPolyDef_300 K _).F 0
    rw [AlgHom.commutes]; exact polynomial_rings_mem_lem_514 _ c
  set η : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : Fin d => n) := ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l)
    ((fun l => aeval (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)) - wittDef_82 p _ fun l => eval ω (Ξ l))
    with hη
  have e : IsMvpolyPolyMvpolyLePred2 p n K dep Ξ = ArtinGaloisNs1088.map (algebraMap K _) (wittDef_82 p K fun l => eval ω (Ξ l)) + η := by
    rw [IsMvpolyPolyMvpolyLePred2, hη, coeff_eq_lem_872, witt_subspace_eq_lem_1906, ArtinGaloisNs1088.witt_eq_lem_34, add_sub_cancel]
  have h : ev K dep η (mvpoly_poly_eq_lem_4 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine witt_subspace_mem_of_mono_supp_lem Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l)) (fun l j hj => ?_)
      fun a ha => ?_
    · rw [hη]
      refine coeff_mem_lem_80 (fun l => n - dep l) _ l ?_ le_rfl
      rw [Pi.sub_apply, wittDef_82, ← witt_eq_of_mvpoly_poly_lem]
      refine witt_subspace_prop_of_witt_mvpoly_lem_2 hm (by norm_num) (fun i => witt_eq_lem_70 _) (fun i => ?_) _
      have hi := witt_subspace_mem_lem_446 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n)
        Finset.univ (wittDef_82 p K ω) i (hj.trans_le (hn l))
      rwa [ArtinGaloisNs1088.witt_eq_lem_34, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at hi
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_eq_lem_1752 hn]
      gcongr
      exact supp_iff_lem_16.1 hR a ha
  rw [witt_subspace_eq_lem_2376, ← e] at h
  refine supp_iff_lem_16.2 fun a ha => ?_
  have h1 := supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  have h2 : Finsupp.weight (fun v => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (IsWittSubspaceLePred124 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← supp_sum_mem_lem_52]; simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
    witt_subspace_eq_lem_370] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
