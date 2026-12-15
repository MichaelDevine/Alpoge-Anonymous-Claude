module
public import Proofs.WittSubspace.WittSubspaceNs738PolynomialRingsEq

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
open MvPolynomial WittJetPolynomials

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

section primeDef_188
variable {S S' : Type} [CommRing S] [CommRing S'] {Φ : FilteredRingGrading S} {m : ℕ} {σ : Type}

theorem witt_eq_lem_70 (c : ℤ) : LinearRecurrenceNs54 Φ 0 m (c : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (Int.castRingHom S)), WittVector.map_coeff, zero_mul]
  exact Φ.combinatorics_graph_eq_lem_22 _

theorem witt_subspace_prop_of_witt_mvpoly_lem_64 (hm : Monotone Φ.F) {u : σ → WittVector p S} {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, LinearRecurrenceNs54 Φ γ m (u i))
    {P : MvPolynomial σ ℤ} {e₀ : ℕ} (hP : P.totalDegree ≤ e₀) : LinearRecurrenceNs54 Φ (e₀ * γ) m (aeval u P) := by
  rw [aeval_def, eval₂_eq]
  refine LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset σ, LinearRecurrenceNs54 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).core_arithmetic_eq_lem_216 (by push_cast; ring)
  refine ((witt_eq_lem_70 _).mul (mvpoly_poly_tot_deg_le_lem_206 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem witt_subspace_prop_of_witt_mvpoly_lem_2 (hm : Monotone Φ.F) {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, LinearRecurrenceNs54 Φ 0 m (c i)) (hu : ∀ i, LinearRecurrenceNs54 Φ γ m (u i - c i)) (P : MvPolynomial σ ℤ) :
    LinearRecurrenceNs54 Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, LinearRecurrenceNs54 Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) = (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have h_step_hyp_54798 : LinearRecurrenceNs54 Φ 0 m (aeval c P) := by simpa using witt_subspace_prop_of_witt_mvpoly_lem_64 hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).core_arithmetic_eq_lem_216 (add_zero γ)).add ((h_step_hyp_54798.mul (hu i)).core_arithmetic_eq_lem_216 (zero_add γ))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : σ → A) (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]

theorem witt_eq_of_mvpoly_poly_lem (z : σ → ℤ) (P : MvPolynomial σ ℤ) :
    aeval (wittDef_82 p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  have := polynomial_rings_eq_of_mvpoly_poly_lem_142 (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at this
  exact this.symm

theorem witt_subspace_eq_lem_1906 {ι : Type} (k : ι → ℕ) (z : ι → ℤ) : ArtinGaloisNs1088.convexMeasureDef_12 k (wittDef_82 p S z) = wittDef_82 p S z := by
  funext l
  exact Function.iterate_fixed (map_intCast _ _) _

theorem coeff_eq_lem_872 {ι : Type} (k : ι → ℕ) (x y : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088.convexMeasureDef_12 k (x - y) = ArtinGaloisNs1088.convexMeasureDef_12 k x - ArtinGaloisNs1088.convexMeasureDef_12 k y := by
  funext l
  exact iterate_map_sub _ _ _ _

theorem coeff_eq_lem_784 [CharP S p] {ι : Type} (k : ι → ℕ) (x : ArtinGaloisNs1088 p ι S) (l : ι) (j : ℕ) :
    (ArtinGaloisNs1088.convexMeasureDef_12 k x l).coeff j = (x l).coeff j ^ p ^ k l :=
  WittVector.iterate_frobenius_coeff _ _ _

theorem coeff_mem_lem_80 [CharP S p] {ι : Type} (k : ι → ℕ) (x : ArtinGaloisNs1088 p ι S) (l : ι) {γ : ℤ} (h : LinearRecurrenceNs54 Φ γ m (x l))
    {j : ℕ} (hj : j ≤ m) : (ArtinGaloisNs1088.convexMeasureDef_12 k x l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ k l * (p : ℤ) ^ j) := by
  rw [coeff_eq_lem_784]
  convert Φ.pow (h j hj) (p ^ k l) using 2
  push_cast
  ring
end primeDef_188

variable {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p n K dep) in
def IsMvpolyPolyMvpolyLePred2 (Ξ : ι → MvPolynomial (Fin d) ℤ) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : Fin d => n) :=
  ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => aeval (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)

variable [CharP K p] {Ξ : ι → MvPolynomial (Fin d) ℤ}

theorem witt_subspace_eq_lem_308 (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ) (R : CoreArithmeticNs16 K dep) :
    ev K _ (wittDef_82 p K z) (ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R) = ev K dep (wittDef_82 p K fun l => eval z (Ξ l)) R := by
  rw [witt_eq_lem_238, ← witt_subspace_eq_lem_1906 fun l => n - dep l]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) (wittDef_82 p K z) : _ →+* K)
      (aeval (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (wittDef_82 p K (fun l => eval z (Ξ l)) l) := by
    rw [wittDef_82, ← witt_eq_of_mvpoly_poly_lem, polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142, polynomial_rings_eq_of_mvpoly_poly_lem_142]
    congr 2
    funext i
    exact witt_eq_lem_228 (K := K) (dep := fun _ : Fin d => n) (wittDef_82 p K z) i
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, coeff_eq_lem_784, ArtinGaloisNs1088.map, WittVector.map_coeff, IsMvpolyPolyMvpolyLePred2,
    coeff_eq_lem_784, map_pow, hj]

variable [Fintype ι] [DecidableEq ι]

omit [CharP K p] in
theorem sum_eq_lem_1752 (hn : ∀ l, dep l ≤ n) (a : CombinatoricsGraphNs4 dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (absDef_436 p a l : ℤ) : ℤ) : ℝ) * p = deg_ne_lem p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sum_eq_lem_1924]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ hp (hn l), Pi.one_apply]
  field_simp

theorem witt_subspace_eq_lem_370 (a : CombinatoricsGraphNs4 fun _ : Fin d => n) :
    ((Finsupp.weight (IsWittSubspaceLePred124 p n Finset.univ) a : ℕ) : ℝ) * p = deg_ne_lem p 1 a * (p : ℝ) ^ n := by
  rw [← witt_subspace_eq_lem_980]
  exact witt_subspace_eq_lem_3468 (fun _ => le_rfl) _ a

theorem witt_subspace_mem_of_tot_deg_lem_2 (hn : ∀ l, dep l ≤ n) {e₀ : ℕ} (h_step_hyp_60028 : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ} {R : CoreArithmeticNs16 K dep}
    (hR : R ∈ IsSubmoduleAbsLePred p dep K 1 N) : ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R ∈ IsSubmoduleAbsLePred p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F := mono_mem_lem_14 _
  have h : ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R ∈
      (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine witt_subspace_mem_of_mono_supp_lem _ hm (fun c => polynomial_rings_mem_lem_514 _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeff_mem_lem_80 (fun l => n - dep l) (fun l => aeval (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)) l
        (witt_subspace_prop_of_witt_mvpoly_lem_64 hm zero_le_one (fun i => ?_) (h_step_hyp_60028 l)) (le_refl j)
      simpa using witt_subspace_mem_lem_172 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_eq_lem_1752 hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (supp_iff_lem_50.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  rw [supp_sum_mem_lem_52, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, witt_subspace_eq_lem_370] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem witt_subspace_mem_lem_210 (hn : ∀ l, dep l ≤ n) (ω : Fin d → ℤ) {θ : ℝ} {R : CoreArithmeticNs16 K dep}
    (hR : R ∈ submoduleDef_36 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (IsMvpolyPolyMvpolyLePred2 p n K dep Ξ) R ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := wittSubspaceDef_78 (fun _ : Fin d => n) K n Finset.univ (wittDef_82 p K ω) with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => mono_mem_lem_14 _ hxy hQ
  have hK : ∀ c : K, algebraMap K _ c ∈ Φ.F 0 := fun c => by
    change mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K ω) (algebraMap K _ c) ∈ (mvpolyPolyDef_300 K _).F 0
    rw [AlgHom.commutes]
    exact polynomial_rings_mem_lem_514 _ c
  set η : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : Fin d => n) := ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l)
    ((fun l => aeval (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)) - wittDef_82 p _ fun l => eval ω (Ξ l)) with hη
  have e : IsMvpolyPolyMvpolyLePred2 p n K dep Ξ = ArtinGaloisNs1088.map (algebraMap K _) (wittDef_82 p K fun l => eval ω (Ξ l)) + η := by
    rw [hη, coeff_eq_lem_872, witt_subspace_eq_lem_1906, ArtinGaloisNs1088.witt_eq_lem_34, IsMvpolyPolyMvpolyLePred2, add_sub_cancel]
  have h : ev K dep η (mvpoly_poly_eq_lem_4 dep K (wittDef_82 p K fun l => eval ω (Ξ l)) R) ∈ Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine witt_subspace_mem_of_mono_supp_lem Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeff_mem_lem_80 (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply, wittDef_82, ← witt_eq_of_mvpoly_poly_lem]
      refine witt_subspace_prop_of_witt_mvpoly_lem_2 hm (by norm_num) (fun i => witt_eq_lem_70 _) (fun i => ?_) _
      have := witt_subspace_mem_lem_446 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ (wittDef_82 p K ω) i
        (hj.trans_le (hn l))
      rwa [ArtinGaloisNs1088.witt_eq_lem_34, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_eq_lem_1752 hn]
      exact mul_lt_mul_of_pos_right (supp_iff_lem_16.1 hR a ha) (by positivity)
  rw [witt_subspace_eq_lem_2376, ← e] at h
  refine supp_iff_lem_16.2 fun a ha => ?_
  have h1 := supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  have h2 : Finsupp.weight (fun v => -(IsWittSubspaceLePred124 p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (IsWittSubspaceLePred124 p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← supp_sum_mem_lem_52]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, witt_subspace_eq_lem_370] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738
