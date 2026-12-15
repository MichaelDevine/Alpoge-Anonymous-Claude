import Proofs.WittSubspace.WittSubspaceNs722WittMvpoly16
import Proofs.WittSubspace.WittSubspaceNs738WittEq70Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs738 MvPolynomial WittJetPolynomials

namespace WittSubspaceNs16

section primeDef_188
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : FilteredRingGrading S} {m : ℕ} {σ : Type}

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

theorem witt_subspace_prop_of_witt_mvpoly_lem_90 (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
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
    exact ((hP.mul (hu0 i)).core_arithmetic_eq_lem_216 (add_zero γ)).add (((witt_prop_of_mvpoly_lem_6 hf hc P).mul (hu i)).core_arithmetic_eq_lem_216 (zero_add γ))
end primeDef_188

theorem witt_subspace_eq_of_prime_lem_144 {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : ArtinGaloisNs1088 p ι S) : ArtinGaloisNs1088.convexMeasureDef_12 k (ArtinGaloisNs1088.map f z) = ArtinGaloisNs1088.map f (ArtinGaloisNs1088.convexMeasureDef_12 k z) := by
  funext l
  ext j
  simp only [coeff_eq_lem_784, ArtinGaloisNs1088.map, WittVector.map_coeff, map_pow]

theorem witt_eq_of_mvpoly_lem_64 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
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
      · have := witt_subspace_mem_lem_446 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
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
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, witt_subspace_eq_lem_370] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Arithmetic2.AllDegreesForm.PolynomialRingsNs32.WittSubspaceNs722
