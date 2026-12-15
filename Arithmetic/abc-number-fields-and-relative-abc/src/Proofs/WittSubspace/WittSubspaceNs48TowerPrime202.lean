import Proofs.WittSubspace.WittSubspaceNs48WeightsWittSubspacePred52
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354
import Proofs.WittSubspace.WittSubspaceNs882WittSubspace22
import Foundations.WittJets.WittJetPolynomialsPolynomialRingsEq
import Foundations.WittJets.WittJetPolynomialsWittSubspaceEq

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

namespace WittSubspaceTowerNs

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) (κ : WittSubspaceNs76 Φ B s)

end Tower

section Weight
variable (p : ℕ)

def primeDef_202 {ι : Type} {dep : ι → ℕ} (a : CombinatoricsGraphNs4 dep) : ℤ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 dep => (p : ℤ) ^ v.1.2) a

theorem witt_subspace_eq_lem_686 {ι : Type} {dep : ι → ℕ} (a b : CombinatoricsGraphNs4 dep) :
    primeDef_202 p (a + b) = primeDef_202 p a + primeDef_202 p b := map_add _ _ _

theorem prime_eq_zero_lem_2 {ι : Type} {dep : ι → ℕ} : primeDef_202 p (0 : CombinatoricsGraphNs4 dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem witt_subspace_eq_of_prime_lem_90 {ι : Type} (n : ℕ) (a : CombinatoricsGraphNs4 fun _ : ι => n) :
    deg_ne_lem p 1 a * (p : ℝ) ^ n = p * (primeDef_202 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, primeDef_202, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, val_iff_lem_160]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem witt_subspace_iff_lem_6 {ι : Type} {n : ℕ} (hn : 0 < n) (a : CombinatoricsGraphNs4 fun _ : ι => n) (k : ℝ) :
    deg_ne_lem p 1 a ≤ k ↔ (primeDef_202 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := witt_subspace_eq_of_prime_lem_90 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (primeDef_202 p a : ℝ) = deg_ne_lem p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem prime_supp_coeff_mem_lem {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K 1 0 := by
  classical
  rw [supp_iff_lem_50]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def wittSubspaceDef_656 (x : ℤ) : AddSubgroup (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J) ∧
    (x < primeDef_202 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem witt_subspace_mem_lem_282 {h : CoreArithmeticNs16 K fun _ : Φ => n} (hh : h ∈ IsSubmoduleAbsLePred p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ wittSubspaceDef_656 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with matrix_eq_zero_lem_168
  · rw [coeff_C]
    split_ifs with ha
    · subst matrix_eq_zero_lem_168 ha
      refine ⟨by simpa [deg_ne_lem] using hh, fun h => ?_⟩
      rw [prime_eq_zero_lem_2] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem mvpoly_poly_mem_of_coeff_lem {P : CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ IsSubmoduleAbsLePred p _ K 1 (N * deg_ne_lem p 1 J)) :
    (MvPolynomial.map C P : CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ wittSubspaceDef_656 p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [prime_eq_zero_lem_2]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem witt_subspace_mem_lem_64 (v : ConvexMeasureNs106 fun _ : ι => n) :
    (C (X v) : CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ wittSubspaceDef_656 p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with matrix_eq_zero_lem_168
  · subst matrix_eq_zero_lem_168
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [deg_ne_lem] using prime_supp_coeff_mem_lem p (1 : K),
        fun h => absurd h (by subst ha; simp [primeDef_202, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def wittSubspaceDef_642 : WittJetPolynomials.FilteredRingGrading (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := wittSubspaceDef_656 p n N
  one := by simpa using witt_subspace_mem_lem_282 (ι := ι) (κ := κ) (N := N) (prime_supp_coeff_mem_lem p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have matrix_eq_zero_lem_168 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := witt_subspace_mem_lem_190 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← witt_subspace_le_lem_1044, matrix_eq_zero_lem_168] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, witt_subspace_eq_lem_686] at h
      rcases lt_or_ge x (primeDef_202 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem mono_mem_lem_12 : Monotone (wittSubspaceDef_642 (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem witt_subspace_mem_lem_334 (c : K) :
    algebraMap K (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (wittSubspaceDef_642 p n N).F 0 := by
  have : algebraMap K (CoreArithmeticNs16 (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact witt_subspace_mem_lem_282 (prime_supp_coeff_mem_lem p c) le_rfl

theorem prime_abs_mem_lem_2 {S : Type} [CommRing S] (Ψ : WittJetPolynomials.FilteredRingGrading S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)
  (κ : WittSubspaceNs76 Φ B s) (n : ℕ)

end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : ArtinGaloisNs80 γ s Φ B) (κ : WittSubspaceNs76 Φ B s)

end Clear

end WittSubspaceTowerNs
end Arithmetic2.V.WittSubspaceNs48

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs48
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80 PolynomialRingsNs1582)

namespace WittSubspaceMainNs2
open WittSubspaceTowerNs

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B)

theorem witt_subspace_eq_lem_3208 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsWittSubspacePropPred52 𝓜 c T Θ v) :
    IsWittSubspacePropPred52 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, abelianHeightsDef_36 (fun g => f (c g)) (fun i => f (T i)) P = f (abelianHeightsDef_36 c T P) := fun P => by
    rw [abelianHeightsDef_36, abelianHeightsDef_36, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, mvpolyPolyDef_1352 (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (mvpolyPolyDef_1352 c T Θ a) :=
      fun a => by
    rw [mvpolyPolyDef_1352, mvpolyPolyDef_1352, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem witt_subspace_eq_of_mvpoly_poly_lem_422 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : MatrixLinearNs402 I c) : MatrixLinearNs402 I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem mvpoly_poly_eq_lem_1914 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : CoreArithmeticNs16 K dep) :
    ev K dep (threeSiteGhzOrWittVar p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (threeSiteGhzOrWittVar p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ideal_eq_lem_354, WittSubspaceNs882.witt_coeff_le_lem_6 (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem mvpoly_poly_eq_lem_2270 {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : ArtinGaloisNs1088 p ι S)
    (Q : CoreArithmeticNs16 K dep) : ev K dep (ArtinGaloisNs1088.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (witt_eq_lem_238 (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def IsIdealAbsLePred : Ideal (CoreArithmeticNs16 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ deg_ne_lem p 1 J})

abbrev WittSubspaceStruct114 : Type := CoreArithmeticNs16 S (fun _ : Fin s => n) ⧸ IsIdealAbsLePred p S s n t

def wittIdealDef : ArtinGaloisNs1088 p (Fin s) (WittSubspaceStruct114 p S s n t) := ArtinGaloisNs1088.map (Ideal.Quotient.mk _) (threeSiteGhzOrWittVar p _ S)

def wittMvpolyPolyDef_54 : WittVector p S →+* WittVector p (WittSubspaceStruct114 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem mvpoly_poly_ideal_eq_lem_140 {K : Type} [CommRing K] [Algebra K S] (Q : CoreArithmeticNs16 K fun _ : Fin s => n) :
    ev K _ (wittIdealDef p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← mvpoly_poly_eq_lem_1914 p]
  exact (witt_eq_lem_238 (Ideal.Quotient.mkₐ K (IsIdealAbsLePred p S s n t)) (threeSiteGhzOrWittVar p _ S) Q).symm

theorem ideal_coeff_le_lem (x : S) : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t) (C x) =
    algebraMap S (WittSubspaceStruct114 p S s n t) x := rfl

theorem coeff_eq_of_ideal_lem_2 {P P' : CoreArithmeticNs16 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (IsIdealAbsLePred p S s n t) P = Ideal.Quotient.mk _ P')
    {J : CombinatoricsGraphNs4 fun _ : Fin s => n}
    (matrix_eq_zero_lem_168 : deg_ne_lem p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, IsIdealAbsLePred, mem_ideal_span_monomial_image] at h
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  have : deg_ne_lem p 1 J' ≤ deg_ne_lem p 1 J := by
    rw [← add_tsub_cancel_of_le hle, witt_subspace_le_lem_1044]
    exact le_add_of_nonneg_right (witt_subspace_le_lem_98 (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ deg_ne_lem p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ArtinGaloisNs80 γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : WittSubspaceNs76 Φ B s)

def wittSubspaceDef_896 {A : Type} [CommRing A] [Algebra K A]
    (ρ : ArtinGaloisNs1088 p Φ (CoreArithmeticNs16 (CoreArithmeticNs16 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : ArtinGaloisNs1088 p Φ A) (ε : ArtinGaloisNs1088 p (Fin s) A) : ArtinGaloisNs1088 p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : ConvexMeasureNs106 (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end WittSubspaceMainNs2

end Arithmetic2.V.WittSubspaceNs48

end

end
