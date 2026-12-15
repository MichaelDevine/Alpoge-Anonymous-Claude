module
public import Proofs.WittSubspace.WittSubspaceNs48WittSubspacePred52
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646Part2
public import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEqPart2
public import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354Part2
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLtPart2
public import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEqPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48.PolynomialRingsWeightsNs2
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166)

section weights

def primeDef_202 (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : ConvexMeasureNs106 dep) : ℤ := (p : ℤ) ^ v.1.2

theorem witt_subspace_eq_lem_3412 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem polynomial_rings_le_lem_840 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) :
    0 ≤ Finsupp.weight (primeDef_202 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [primeDef_202, nsmul_eq_mul]; positivity

theorem polynomial_rings_le_lem_228 {ι : Type} {dep : ι → ℕ} {a : CombinatoricsGraphNs4 dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (primeDef_202 p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have core_arithmetic_eq_lem_15176 := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • primeDef_202 p w := fun w _ => by
    simp only [primeDef_202, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [primeDef_202, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 core_arithmetic_eq_lem_15176
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem witt_subspace_eq_of_prime_lem_90 {ι : Type} {n : ℕ} (hn : 0 < n) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (primeDef_202 p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [deg_ne_lem]
  | add a b ha hb => rw [witt_subspace_le_lem_1044, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [deg_ne_lem, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, val_iff_lem_160, primeDef_202, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem polynomial_rings_le_lem_922 {ι : Type} {n : ℕ} (hn : 0 < n) {a : CombinatoricsGraphNs4 fun _ : ι => n} {c : ℕ}
    (h : deg_ne_lem p 1 a ≤ c) : Finsupp.weight (primeDef_202 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := witt_subspace_eq_of_prime_lem_90 (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (primeDef_202 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem polynomial_rings_le_lem_1220 {ι : Type} {n : ℕ} (hn : 0 < n) {a : CombinatoricsGraphNs4 fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (primeDef_202 p) a ≤ c * (p : ℤ) ^ (n - 1)) : deg_ne_lem p 1 a ≤ c := by
  have h1 := witt_subspace_eq_of_prime_lem_90 (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (primeDef_202 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem polynomial_rings_mem_lem_290 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n) {f : MatrixLinearNs166 K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WittJetPolynomials.mvpolyPolyDef_300 K (primeDef_202 p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ IsSubmoduleAbsLePred p _ K 1 c :=
  supp_iff_lem_50.2 fun a ha => polynomial_rings_le_lem_1220 hn ((WittJetPolynomials.supp_iff_of_mvpoly_poly_lem_8.1 hf a ha).trans hx)

end weights

section mvpolyPolyDef_1098
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def mvpolyPolyDef_1098 : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WittJetPolynomials.mvpolyPolyDef_300 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WittJetPolynomials.mvpolyPolyDef_300 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b = (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WittJetPolynomials.mvpolyPolyDef_300 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem mono_prop_lem_14 : Monotone (mvpolyPolyDef_1098 K wz ws).F := by
  intro x y hxy f hf b
  exact WittJetPolynomials.mono_mem_lem_14 wz (sub_le_sub_right hxy _) (hf b)

theorem combinatorics_graph_mem_lem_356 {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WittJetPolynomials.mvpolyPolyDef_300 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvpolyPolyDef_1098 K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem combinatorics_graph_mem_lem_132 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvpolyPolyDef_1098 K wz ws).F (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WittJetPolynomials.mvpolyPolyDef_300 K wz).one
  · exact zero_mem _

end mvpolyPolyDef_1098

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mvpoly_poly_eq_lem_2270 {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : ArtinGaloisNs1088 p ι B)
    (R : CoreArithmeticNs16 K dep) : ev K dep (ArtinGaloisNs1088.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := witt_eq_lem_238 (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem witt_subspace_eq_lem_452 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (I : CombinatoricsGraphNs4 dep) :
    ev K dep (threeSiteGhzOrWittVar p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := witt_subspace_eq_lem_1172 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_eq_lem_798 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : ArtinGaloisNs1088 p ι B)
    (R : CoreArithmeticNs16 K dep) (I : CombinatoricsGraphNs4 dep) :
    (ev K dep (ArtinGaloisNs1088.map (C : B →+* CoreArithmeticNs16 B dep) x + threeSiteGhzOrWittVar p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C x) (threeSiteGhzOrWittVar p dep B) R (s := insert I (core_arithmetic_eq_of_prime_lem_4 p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_452, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ matrix_eq_zero_lem_168
    rw [mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_452, coeff_C_mul, coeff_monomial, if_neg matrix_eq_zero_lem_168, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem witt_subspace_eq_lem_2724 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 R dep)) {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : ConvexMeasureNs106 dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittJetPolynomials.LinearRecurrenceNs54 Φ γ m (threeSiteGhzOrWittVar p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (threeSiteGhzOrWittVar p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [threeSiteGhzOrWittVar, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (threeSiteGhzOrWittVar p dep R l).coeff j = 0 := by simp [threeSiteGhzOrWittVar, hj]
    rw [hc]
    exact zero_mem _

theorem matrix_linear_mem_of_coeff_lem_12 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S) (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : ArtinGaloisNs1088 p ι S} {γ : ℤ} (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 Φ γ (n - 1) (z l))
    (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (primeDef_202 p) a) := by
  unfold ev
  refine Φ.mvpoly_poly_supp_le_lem_80 hm hK (fun v => γ * primeDef_202 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), witt_subspace_eq_lem_3412]

end taylor

end Arithmetic2.V.WittSubspaceNs48.PolynomialRingsWeightsNs2
