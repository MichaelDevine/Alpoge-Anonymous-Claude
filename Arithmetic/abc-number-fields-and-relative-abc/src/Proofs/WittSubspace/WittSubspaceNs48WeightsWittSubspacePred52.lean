import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76Part2
import Proofs.WittSubspace.CoreCoreArithmeticInjPart2
import Proofs.WittSubspace.PolynomialRingsNs1992TensorLiouvilleEq
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54)

def IsWittSubspacePropPred52 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : ArtinGaloisNs80 γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (abelianHeightsDef_36 c T 𝓜.dl) ∧ mvpolyPolyDef_1352 c T Θ 𝓜.W = 0 ∧ ∀ f, abelianHeightsDef_36 c T 𝓜.dl * v f =
        mvpolyPolyDef_1352 c T Θ (𝓜.el f)

def ComplexAnalyticNs4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : WittJetPolynomials.FilteredRingGrading S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WittJetPolynomials.LinearRecurrenceNs54 Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : ArtinGaloisNs1088 p ν (CoreArithmeticNs16 S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ IsSubmoduleAbsLePred4 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (absDef_436 p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (threeSiteGhzOrWittVar p _ S)) (N i)).coeff j ∈ IsSubmoduleAbsLePred4 p _ S 1 t

def WittSubspaceNs704 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → PolynomialRingsNs1582 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ PolynomialRingsNs1582 n θ' θ

def IsWittPrimeCoeffExistsPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : MatrixLinearNs166 K n ζ), 0 < n → R ∈ IsSubmoduleAbsLePred p _ K 1 k → ∃ R' : MatrixLinearNs166 K n (Option ζ),
      R' ∈ submoduleAbsDef_16 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : ArtinGaloisNs1088 p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def IsWittSubspaceEqPred86 : Prop := PolynomialRingsNs54 → IsWittPrimeCoeffExistsPred2

end Arithmetic2.V.WittSubspaceNs48

end

end

section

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
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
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
  have h2 : (Finsupp.weight (primeDef_202 p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem polynomial_rings_mem_lem_290 {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : MatrixLinearNs166 K n ι} {x : ℤ}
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
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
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

theorem combinatorics_graph_mem_lem_132 (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (mvpolyPolyDef_1098 K wz ws).F
    (ws v) := by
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

theorem witt_subspace_eq_lem_452 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : CombinatoricsGraphNs4 dep) :
    ev K dep (threeSiteGhzOrWittVar p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := witt_subspace_eq_lem_1172 (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_eq_lem_798 {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : ArtinGaloisNs1088 p ι B)
    (R : CoreArithmeticNs16 K dep) (I : CombinatoricsGraphNs4 dep) :
    (ev K dep (ArtinGaloisNs1088.map (C : B →+* CoreArithmeticNs16 B dep) x + threeSiteGhzOrWittVar p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [deriv_sum_eq_of_mvpoly_poly_lem_4 (ArtinGaloisNs1088.map C x) (threeSiteGhzOrWittVar p dep B) R (s := insert I (core_arithmetic_eq_of_prime_lem_4 p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_452, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ matrix_eq_zero_lem_168
    rw [mvpoly_poly_eq_lem_2270, witt_subspace_eq_lem_452, coeff_C_mul, coeff_monomial, if_neg matrix_eq_zero_lem_168, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem witt_subspace_eq_lem_2724 {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 R dep))
    {γ : ℤ} (l : ι)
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

theorem matrix_linear_mem_of_coeff_lem_12 {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittJetPolynomials.FilteredRingGrading S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : ArtinGaloisNs1088 p ι S} {γ : ℤ}
    (hz : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 Φ γ (n - 1) (z l))
    (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (primeDef_202 p) a) := by
  unfold ev
  refine Φ.mvpoly_poly_supp_le_lem_80 hm hK (fun v => γ * primeDef_202 p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), witt_subspace_eq_lem_3412]

end taylor

end Arithmetic2.V.WittSubspaceNs48.PolynomialRingsWeightsNs2

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
namespace WittSubspaceNs704

open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem witt_iff_lem {n : ℕ} {a b : WittVector p A} :
    PolynomialRingsNs1582 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem witt_subspace_prop_of_witt_poly_lem_16 (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : PolynomialRingsNs1582 m a b) :
    PolynomialRingsNs1582 m (f.eval a) (f.eval b) := by
  rw [witt_iff_lem] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem witt_eq_of_prime_lem_18 (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]

theorem witt_coeff_eq_lem_120 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

theorem witt_prop_of_poly_lem (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, witt_eq_of_prime_lem_18, witt_eq_of_prime_lem_18,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def matrix_linear_eq_lem_192 (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem witt_subspace_prop_of_witt_poly_lem_4 [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : PolynomialRingsNs1582 j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    PolynomialRingsNs1582 (j + 1) (g.eval (matrix_linear_eq_lem_192 g j θ)) 0 ∧ PolynomialRingsNs1582 j (matrix_linear_eq_lem_192 g j θ) θ := by
  have h_deriv_hyp_28 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := witt_prop_of_poly_lem g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) h_deriv_hyp_28
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [matrix_linear_eq_lem_192, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, witt_coeff_eq_lem_120,
            witt_coeff_eq_lem_120,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : PolynomialRingsNs1582 j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [witt_iff_lem] at hz ⊢
    rw [matrix_linear_eq_lem_192, map_add, hz, map_zero, add_zero]

def abs_le_lem_10 (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => matrix_linear_eq_lem_192 g (n + k) (abs_le_lem_10 g n θ k)

theorem poly_deriv_eq_of_witt_lem [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : PolynomialRingsNs1582 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    PolynomialRingsNs1582 (n + k) (g.eval (abs_le_lem_10 g n θ k)) 0 ∧ PolynomialRingsNs1582 n (abs_le_lem_10 g n θ k) θ ∧
      ((Polynomial.derivative g).eval (abs_le_lem_10 g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := witt_subspace_prop_of_witt_poly_lem_4 g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact witt_subspace_prop_of_witt_poly_lem_16 (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem witt_subspace_prop_of_witt_poly_lem_12 [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : PolynomialRingsNs1582 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (artin_galois_exists_lem_838 : k ≤ l) : PolynomialRingsNs1582 (n + k) (abs_le_lem_10 g n θ l) (abs_le_lem_10 g n θ k) := by
  induction l, artin_galois_exists_lem_838 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l artin_galois_exists_lem_838 ih =>
    have s := (witt_subspace_prop_of_witt_poly_lem_4 g (j := n + l) (by omega) (poly_deriv_eq_of_witt_lem g hn h0 hu l).1
      ((poly_deriv_eq_of_witt_lem g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem nat_deg_eq_lem_72 : Arithmetic2.V.WittSubspaceNs48.WittSubspaceNs704 := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (abs_le_lem_10 g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, PolynomialRingsNs1582 (m + 1) (WittVector.mk p fun i => (abs_le_lem_10 g n θ (i + 1)).coeff i)
        (abs_le_lem_10 g n θ (m + 1)) :=
      fun m i hi => ((witt_subspace_prop_of_witt_poly_lem_12 g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [witt_subspace_prop_of_witt_poly_lem_16 g (hθ i) i (Nat.lt_succ_self i), (poly_deriv_eq_of_witt_lem g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (poly_deriv_eq_of_witt_lem g hn h0 hu (i + 1)).2.1 i hi

end WittSubspaceNs704
end Arithmetic2.V.WittSubspaceNs48

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 PolynomialRingsNs54 IsMvpolyPolyLogHeightExistsPred)

theorem witt_subspace_eq_lem_3210 : IsWittSubspaceEqPred86 := by
  intro core_arithmetic_eq_lem_14920 p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', IsPolyCoeffNatDegLePred6, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (core_arithmetic_eq_lem_14920 p K n).2.2.2.2 k R hn hR
  refine ⟨R', IsPolyCoeffNatDegLePred6, ?_⟩
  let u : ArtinGaloisNs1088 p (Option ζ) (MatrixLinearNs166 K n (Option ζ)) := threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K
  let Y : ArtinGaloisNs1088 p ζ (MatrixLinearNs166 K n (Option ζ)) := fun w => u (some w)
  let x' : ArtinGaloisNs1088 p (Option ζ) (MatrixLinearNs166 K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : ConvexMeasureNs106 fun _ : Option ζ => n) := by
    simp [u, threeSiteGhzOrWittVar, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (MatrixLinearNs166 K n (Option ζ))) :=
      ((algebraMap (MatrixLinearNs166 K n (Option ζ)) (FractionRing (MatrixLinearNs166 K n (Option ζ)))).comp
        (algebraMap K (MatrixLinearNs166 K n (Option ζ)))).toAlgebra
    let φ : MatrixLinearNs166 K n (Option ζ) →ₐ[K] FractionRing (MatrixLinearNs166 K n (Option ζ)) :=
      { algebraMap (MatrixLinearNs166 K n (Option ζ)) (FractionRing (MatrixLinearNs166 K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (MatrixLinearNs166 K n (Option ζ)) (FractionRing (MatrixLinearNs166 K n (Option ζ))) h
    have e0 :
        (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x'
        (some w) =
        ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) x' none *
          ArtinGaloisNs1088.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) (x' none) *
          WittVector.map (φ : MatrixLinearNs166 K n (Option ζ) →+* FractionRing (MatrixLinearNs166 K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [witt_eq_lem_238, matrix_linear_eq_of_mvpoly_poly_lem_12 _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, witt_eq_lem_238]
  intro S _ _ x y
  let z : ArtinGaloisNs1088 p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact witt_eq_lem_228 (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [witt_eq_lem_238, map_mul, map_pow, map_pow, witt_eq_lem_238] at h1
  have e1 : ev K _ (ArtinGaloisNs1088.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : MatrixLinearNs166 K n (Option ζ) →ₐ[K] S => f R') (combinatorics_graph_eq_of_supp_zmod_lem_2 fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (ArtinGaloisNs1088.map (ψ : MatrixLinearNs166 K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : MatrixLinearNs166 K n ζ →ₐ[K] S => f R) (combinatorics_graph_eq_of_supp_zmod_lem_2 fun w => hu (some w))
  have matrix_linear_eq_lem_9940 : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ideal_eq_lem_354 z _
  rw [e1, e2, matrix_linear_eq_lem_9940] at h1
  exact h1

end Arithmetic2.V.WittSubspaceNs48

end

end
