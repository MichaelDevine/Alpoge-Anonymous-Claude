import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspacePred14
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

noncomputable section

namespace ExplicitBounds.WittSubspaceWeightsNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section primeDef_202

def primeDef_202 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : ConvexMeasureNs106 dep) : ℤ := (p : ℤ) ^ v.1.2

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem polynomial_rings_le_lem_840 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    0 ≤ Finsupp.weight (primeDef_202 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [primeDef_202, nsmul_eq_mul]; positivity

theorem polynomial_rings_le_lem_228 {ι : Type} {dep : ι → ℕ} {a : CombinatoricsGraphNs4 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (primeDef_202 p) a := by
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Finsupp.support_nonempty_iff.2 ha
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine le_trans ?_ (Finset.single_le_sum (fun w _ => ?_) core_arithmetic_eq_lem_15176)
  · simp only [primeDef_202, nsmul_eq_mul]
    have h1 : (1 : ℤ) ≤ a v :=
      mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 core_arithmetic_eq_lem_15176)
    have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (mod_cast (Fact.out : p.Prime).one_lt.le)
    nlinarith
  · simp only [primeDef_202, nsmul_eq_mul]; positivity

omit [Fact p.Prime] in
theorem sum_eq_lem_894 {κ : Type} [Fintype κ] [DecidableEq κ] {dep : κ → ℕ}
    (J : CombinatoricsGraphNs4 dep) : Finsupp.weight (primeDef_202 p) J = ∑ l, (absDef_436 p J l : ℤ) := by
  induction J using Finsupp.induction_linear with
  | zero => simp [absDef_436]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [absDef_436, map_add, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [absDef_436, primeDef_202, Finsupp.weight_single]
    · intro l _ hl
      simp [absDef_436, Finsupp.weight_single, Ne.symm hl]
    · simp

theorem witt_subspace_eq_of_prime_lem_90 {ι : Type} (n : ℕ) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a * (p : ℝ) ^ n = p * (Finsupp.weight (primeDef_202 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, val_iff_lem_160]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem witt_subspace_iff_lem_6 {ι : Type} {n : ℕ} (hn : 0 < n) (a : CombinatoricsGraphNs4 fun _ : ι => n) (k : ℝ) :
    deg_ne_lem p 1 a ≤ k ↔ (Finsupp.weight (primeDef_202 p) a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (Finsupp.weight (primeDef_202 p) a : ℝ) = deg_ne_lem p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← witt_subspace_eq_of_prime_lem_90, pow_succ]; ring)
  rw [Nat.add_sub_cancel, e]
  exact (mul_le_mul_iff_of_pos_right (pow_pos hp m)).symm

theorem polynomial_rings_mem_lem_290 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : WittSubspaceNs940.WittMvpolyPolyStruct12 K n ι} {x : ℤ} {c : ℕ} (hf : f ∈ (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_202 p)).F x)
    (hx : x ≤ c * (p : ℤ) ^ (n - 1)) : f ∈ IsSubmoduleAbsLePred p _ K 1 c := by
  refine supp_iff_lem_50.2 fun a ha => (witt_subspace_iff_lem_6 hn a c).2 ?_
  exact_mod_cast (WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hf a ha).trans hx

end primeDef_202

section mvpolyPolyDef_1098
variable {σ S : Type} [CommRing S]

def mvpolyPolyDef_1098 (Φ : WittJetPolynomials.FilteredRingGrading S) (w : (σ →₀ ℕ) →+ ℤ) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ S) where
  F x :=
    { carrier := {P | ∀ J, P.coeff J ∈ Φ.F (x + w J)}
      add_mem' := fun {a b} ha hb J => add_mem (ha J) (hb J)
      zero_mem' := fun J => zero_mem _
      neg_mem' := fun {a} ha J => by rw [coeff_neg]; exact neg_mem (ha J) }
  one J := by
    classical
    change (1 : MvPolynomial σ S).coeff J ∈ Φ.F (0 + w J)
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using Φ.one
    · exact zero_mem _
  mul {x y a b} ha hb J := by
    classical
    change (a * b).coeff J ∈ Φ.F (x + y + w J)
    rw [coeff_mul]
    refine sum_mem fun e he => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at he
    have hxy : x + y + w J = x + w e.1 + (y + w e.2) := by rw [← he, map_add]; ring
    rw [hxy]
    exact Φ.mul (ha e.1) (hb e.2)

theorem coeff_iff_of_mvpoly_poly_lem {Φ : WittJetPolynomials.FilteredRingGrading S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} {P : MvPolynomial σ S} :
    P ∈ (mvpolyPolyDef_1098 Φ w).F x ↔ ∀ J, P.coeff J ∈ Φ.F (x + w J) := Iff.rfl

theorem mono_prop_lem_14 {Φ : WittJetPolynomials.FilteredRingGrading S} (hΦ : Monotone Φ.F) (w : (σ →₀ ℕ) →+ ℤ) :
    Monotone (mvpolyPolyDef_1098 Φ w).F := fun _ _ h _ hP J =>
  hΦ (by linarith) ((coeff_iff_of_mvpoly_poly_lem.1 hP) J)

theorem combinatorics_graph_mem_lem_356 {Φ : WittJetPolynomials.FilteredRingGrading S} (w : (σ →₀ ℕ) →+ ℤ) {z : S} {x : ℤ} (hz : z ∈ Φ.F x) :
    (C z : MvPolynomial σ S) ∈ (mvpolyPolyDef_1098 Φ w).F x := by
  classical
  intro J
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hz
  · exact zero_mem _

theorem combinatorics_graph_mem_lem_132 {Φ : WittJetPolynomials.FilteredRingGrading S} {w : (σ →₀ ℕ) →+ ℤ} {x : ℤ} (v : σ)
    (h1 : x + w (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ S) ∈ (mvpolyPolyDef_1098 Φ w).F x := by
  classical
  intro J
  rw [coeff_X]
  split_ifs with h
  · subst h; rw [h1]; exact Φ.one
  · exact zero_mem _

end mvpolyPolyDef_1098

section evaluation
variable {p : ℕ} [Fact p.Prime]

theorem witt_iff_lem {A : Type} [CommRing A] {n : ℕ} {a b : WittVector p A} :
    WittSubspaceNs940.IsCoeffWittLtPred n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h i hi => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨i, hi⟩) h

theorem mvpoly_poly_eq_lem_2270 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : ArtinGaloisNs1088 p ι S) (Q : CoreArithmeticNs16 K dep) :
    ev K dep (ArtinGaloisNs1088.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (witt_eq_lem_238 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable {K : Type} [Field K]

theorem witt_subspace_eq_lem_452 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : CombinatoricsGraphNs4 dep) : ev K dep (threeSiteGhzOrWittVar p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := witt_subspace_eq_lem_1172 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_eq_lem_798 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : ArtinGaloisNs1088 p ι B) (R : CoreArithmeticNs16 K dep) (I : CombinatoricsGraphNs4 dep) :
    (ev K dep (ArtinGaloisNs1088.map (C : B →+* CoreArithmeticNs16 B dep) x + threeSiteGhzOrWittVar p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C x) (threeSiteGhzOrWittVar p dep B) R (s := insert I (core_arithmetic_eq_of_prime_lem_4 p dep K R).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single I]
  · simp [mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_452, coeff_C_mul]
  · intro J _ matrix_eq_zero_lem_168
    simp [mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_452, coeff_C_mul, coeff_monomial, matrix_eq_zero_lem_168]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

omit [Fact p.Prime] in
theorem witt_subspace_eq_lem_2724 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 R dep)) {γ : ℤ}
    (l : ι) (m : ℕ) (h : ∀ v : ConvexMeasureNs106 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (threeSiteGhzOrWittVar p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [threeSiteGhzOrWittVar, hj] using h ⟨(l, j), hj⟩ rfl
  · simp [threeSiteGhzOrWittVar, hj]

omit [Fact p.Prime] in
theorem matrix_linear_mem_of_coeff_lem_12 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S)
    (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : ArtinGaloisNs1088 p ι S} {γ : ℤ}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 Φ γ (n - 1) (z l)) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (primeDef_202 p) a) := by
  refine Φ.mvpoly_poly_supp_le_lem_80 hm hK (fun v => γ * primeDef_202 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact (Finset.sum_congr rfl fun _ _ => by ring).le

end evaluation

end ExplicitBounds.WittSubspaceWeightsNs12
