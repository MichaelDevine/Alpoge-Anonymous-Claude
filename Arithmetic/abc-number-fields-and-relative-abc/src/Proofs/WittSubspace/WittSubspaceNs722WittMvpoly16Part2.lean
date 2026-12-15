import Proofs.WittSubspace.PolynomialRingsNs32ValuesSubmoduleAbsSubmodulePart2
import Proofs.WittSubspace.WittSubspaceNs738WittEq70
import Proofs.PolynomialRings.ConstantTupleMvpolyPolyNePart2
import Proofs.CoreArithmetic.PolynomialRingsNs1992CoreArithmetic22Part4

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def wittMvpolyDef_16 (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : Fin d => n) :=
  ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)

def IsWittMvpolyPolyLePred14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : CoreArithmeticNs16 K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (wittMvpolyDef_16 p n K dep Ξ) R) =
      ev K dep (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def IsWittMvpolyPolyLePred54 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : CoreArithmeticNs16 K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ IsSubmoduleAbsLePred p dep K 1 N →
    ev K dep (wittMvpolyDef_16 p n K dep Ξ) R ∈ IsSubmoduleAbsLePred p (fun _ : Fin d => n) K 1 (e₀ * N)

def IsWittMvpolyPolyLePred16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : CoreArithmeticNs16 K dep),
    (∀ l, dep l ≤ n) → R ∈ submoduleDef_36 dep K (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (wittMvpolyDef_16 p n K dep Ξ) R ∈ submoduleDef_36 (fun _ : Fin d => n) K y 1 θ

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs40

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_eq_of_mvpoly_lem_62 {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : CoreArithmeticNs16 K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : CoreArithmeticNs16 K (fun _ : Fin d => n) →+* K)
        (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem witt_eq_of_mvpoly_lem_36 {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end WittSubspaceNs40

open WittSubspaceNs40 in
theorem witt_eq_lem_180 : IsWittMvpolyPolyLePred14 := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [witt_eq_lem_238]
  refine DFunLike.congr_fun (combinatorics_graph_eq_of_supp_zmod_lem_2 fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_eq_of_mvpoly_lem_62]
    exact witt_eq_of_mvpoly_lem_36 (fun i => witt_eq_lem_228 (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, ArtinGaloisNs1088.convexMeasureDef_12,
      WittVector.iterate_frobenius_coeff, ArtinGaloisNs1088.map,
    WittVector.map_coeff, wittMvpolyDef_16, ArtinGaloisNs1088.convexMeasureDef_12, WittVector.iterate_frobenius_coeff, map_pow, hj]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace ConvexMeasureNs62
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WittJetPolynomials.FilteredRingGrading S} {m : ℕ}
  {σ : Type}

theorem witt_prop_of_mvpoly_lem_6 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WittJetPolynomials.LinearRecurrenceNs54 Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WittJetPolynomials.LinearRecurrenceNs54.core_arithmetic_prop_lem_8 fun a ha => ?_
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s : Finset σ, WittJetPolynomials.LinearRecurrenceNs54 Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).core_arithmetic_eq_lem_216 (by push_cast; ring)
  have hc : WittJetPolynomials.LinearRecurrenceNs54 Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (mvpoly_poly_tot_deg_le_lem_206 a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_1202 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : CombinatoricsGraphNs4 dep) :
    Finsupp.weight (fun v => (IsWittSubspaceLePred124 p n T v : ℤ)) a = (Finsupp.weight (IsWittSubspaceLePred124 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end ConvexMeasureNs62

open ConvexMeasureNs62 WittSubspaceNs738 in
theorem witt_subspace_lt_lem_130 : IsWittMvpolyPolyLePred54 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_step_hyp_60028 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F := WittJetPolynomials.mono_mem_lem_14 _
  have h : ev K dep (wittMvpolyDef_16 p n K dep Ξ) R ∈
      (wittSubspaceDef_172 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine witt_subspace_mem_of_mono_supp_lem _ hm (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeff_mem_lem_80 (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)) l
        (witt_prop_of_mvpoly_lem_6 hm (fun c => WittJetPolynomials.polynomial_rings_mem_lem_514 _ c) zero_le_one (fun i => ?_) (h_step_hyp_60028 l)) (le_refl j)
      simpa using witt_subspace_mem_lem_172 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_eq_lem_1752 hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (supp_iff_lem_50.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine supp_iff_lem_50.2 fun a ha => ?_
  have h1 := WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 h a ha
  rw [witt_subspace_eq_lem_1202, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, witt_subspace_eq_lem_370] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722

end

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738 MvPolynomial WittJetPolynomials

namespace WittSubspaceNs16

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : FilteredRingGrading S} {m : ℕ}
  {σ : Type}

theorem witt_prop_of_mvpoly_lem_6 {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, LinearRecurrenceNs54 Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    LinearRecurrenceNs54 Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).core_arithmetic_eq_lem_216 (add_zero 0)

theorem witt_subspace_prop_of_witt_mvpoly_lem_90 (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, LinearRecurrenceNs54 Φ 0 m (c i)) (hu : ∀ i, LinearRecurrenceNs54 Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    LinearRecurrenceNs54 Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, LinearRecurrenceNs54 Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).core_arithmetic_eq_lem_216 (add_zero γ)).add
        (((witt_prop_of_mvpoly_lem_6 hf hc P).mul (hu i)).core_arithmetic_eq_lem_216 (zero_add γ))
end primeDef_188

theorem witt_subspace_eq_of_prime_lem_144 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088.convexMeasureDef_12 k (ArtinGaloisNs1088.map f z) =
        ArtinGaloisNs1088.map f (ArtinGaloisNs1088.convexMeasureDef_12 k z) := by
  funext l
  ext j
  simp only [coeff_eq_lem_784, ArtinGaloisNs1088.map, WittVector.map_coeff, map_pow]

theorem witt_eq_of_mvpoly_lem_64 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (ArtinGaloisNs1088.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end WittSubspaceNs16

open WittSubspaceNs16 in
theorem witt_subspace_lt_lem_128 : IsWittMvpolyPolyLePred16 := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := wittSubspaceDef_78 (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => mono_mem_lem_14 _ hxy hQ
  have hK : ∀ c : K, algebraMap K (CoreArithmeticNs16 K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change mvpoly_poly_eq_lem_4 _ K y (algebraMap K _ c) ∈ (mvpolyPolyDef_300 K _).F 0
    rw [AlgHom.commutes]
    exact polynomial_rings_mem_lem_514 _ c
  have hC : ∀ c : K, (C c : CoreArithmeticNs16 K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K fun _ : Fin d => n) := ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (ArtinGaloisNs1088.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (ArtinGaloisNs1088.map C y) (Ξ l)) =
      ArtinGaloisNs1088.map (algebraMap K (CoreArithmeticNs16 K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [witt_eq_of_mvpoly_lem_64]
    rfl
  have e : wittMvpolyDef_16 p n K dep Ξ =
      ArtinGaloisNs1088.map (algebraMap K _) (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, coeff_eq_lem_872, e1, witt_subspace_eq_of_prime_lem_144, add_sub_cancel]
    rfl
  have h : ev K dep η (mvpoly_poly_eq_lem_4 dep K (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine witt_subspace_mem_of_mono_supp_lem Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeff_mem_lem_80 (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine witt_subspace_prop_of_witt_mvpoly_lem_90 hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [ArtinGaloisNs1088.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := witt_subspace_mem_lem_446 (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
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
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      witt_subspace_eq_lem_370] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722

end

section

open MvPolynomial
noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 ConstantTuple

theorem polynomial_rings_prop_of_prime_lem_2 (h₁ : WittSubspaceNs722.IsWittMvpolyPolyLePred14) (h₂ : WittSubspaceNs722.IsWittMvpolyPolyLePred54) (h₃ : WittSubspaceNs722.IsWittMvpolyPolyLePred16)
    {B : ℕ → ℕ → ℕ → ℕ}
    (measurableDef_6 : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ IsSubmoduleAbsLePred p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ submoduleDef_36 _ _ (wittDef_82 p _ ω) 1 θ) → Q = 0) :
    IsMvpolyPolyPrimeLePred12 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_hyp_60028 hθ hN hQ hω z
  refine witt_subspace_eq_zero_lem_66.2 fun I _ => ?_
  have IsPolyCoeffNatDegLePred6 : D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈ IsSubmoduleAbsLePred p dep (MatrixLinearNs370.AlgClosureLoc6 p) 1 N := supp_iff_lem_50.2 fun a ha =>
    (supp_iff_lem_50.1 (witt_subspace_mem_lem_516 I hQ) a ha).trans (sub_le_self _ (witt_subspace_le_lem_98 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (MatrixLinearNs370.AlgClosureLoc6 p) I Q ∈ submoduleDef_36 dep (MatrixLinearNs370.AlgClosureLoc6 p)
        (ArtinGaloisNs1088.convexMeasureDef_12 (fun l => n - dep l) fun l => eval (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ω) (Ξ l)) 1 θ :=
    fun ω h => supp_iff_lem_16.2 fun a ha => by
      have h1 := supp_iff_lem_16.1 (witt_subspace_mem_lem_36 I (hω ω h)) a ha
      have h2 : deg_ne_lem p (wittSubspaceDef_564 T) a ≤ deg_ne_lem p 1 a :=
          sum_le_lem_1482 (fun l => by unfold wittSubspaceDef_564; split_ifs <;> simp) a
      linarith
  have h0 := measurableDef_6 d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_step_hyp_60028 IsPolyCoeffNatDegLePred6)
    fun ω h => h₃ p _ ι dep d n Ξ (wittDef_82 p (MatrixLinearNs370.AlgClosureLoc6 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32

end

end

namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 in
theorem abs_eq_lem_1520 : IsMvpolyPolyPrimeLePred12 fun d n M =>
    min (PolynomialRingsNs1992.abelianHeightsDef_770 d n M) (ConstantTuple.mvpolyPolyDef_666 d n M) := by
  refine polynomial_rings_prop_of_prime_lem_2 WittSubspaceNs722.witt_eq_lem_180 WittSubspaceNs722.witt_subspace_lt_lem_130 WittSubspaceNs722.witt_subspace_lt_lem_128 fun d n M p _ => ?_
  rcases le_total (PolynomialRingsNs1992.abelianHeightsDef_770 d n M) (ConstantTuple.mvpolyPolyDef_666 d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => PolynomialRingsNs1992.core_arithmetic_eq_lem_21602 d n M p hp _ θ Q hθ
      (supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple.prime_eq_zero_lem_36 d n M p hp _

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32
