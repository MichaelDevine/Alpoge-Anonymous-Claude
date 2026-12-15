module
public import Proofs.CombinatoricsGraph.CurveReductionDivisionCoeffNatDeg
public import Proofs.CombinatoricsGraph.CurveReductionCoeffEq530
public import Proofs.PolynomialRings.CurveReductionMvpolyPolySupp
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3424

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def WittSubspaceNs516 (ν : IsSubadditiveTensorNorm R) (s : ℕ) (π : R →+* A) (φ : R →+* B) : Prop := ∀ r, ν.size r ≤ s → φ r = 0 → π r = 0

private def IsCoeffSumLtPred (n : ℕ) (P : R[X]) : R[X] := X ^ n + ∑ j ∈ Finset.range n, C (P.coeff j) * X ^ j

private theorem coeff_lt_lem_22 (n k : ℕ) (P : R[X]) :
    (IsCoeffSumLtPred n P).coeff k = (if k = n then 1 else 0) + if k < n then P.coeff k else 0 := by
  simp only [IsCoeffSumLtPred, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem coeff_nat_deg_ne_lem_2 (n : ℕ) (P : R[X]) : CoreArithmeticNs3424 n (IsCoeffSumLtPred n P) := by
  refine ⟨by simp [coeff_lt_lem_22], ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [coeff_lt_lem_22, show k ≠ n by omega, show ¬k < n by omega]

private theorem polynomial_rings_eq_lem_650 {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]} (hm : CoreArithmeticNs3424 n (P.map f)) :
    (IsCoeffSumLtPred n P).map f = P.map f := by
  ext k
  rw [coeff_map, coeff_lt_lem_22, coeff_map]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [hk, hk.ne]
  · rw [← coeff_map, hm.1]
    simp
  · rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt hk)]
    simp [hk.ne', show ¬k < n by omega]

private theorem sum_eq_lem_1454 {S : Type} [CommRing S] (f : R →+* S) {d : ℕ} (L : CoreArithmeticStruct2 d → R)
    (u : R[X][Y]) : ∑ q, f (L q) * coeffDef_94 d (u.map (mapRingHom f)) q = f (∑ q, L q * coeffDef_94 d u q) := by
  simp [coeffDef_94, coeff_map, map_sum]

private theorem polynomial_rings_eq_lem_42 {S : Type} [CommRing S] (f : R →+* S) (p : Prop) [Decidable p] :
    f (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

namespace WittSubspaceNs516

variable {ν : IsSubadditiveTensorNorm R} {π : R →+* A} {φ : R →+* B}

theorem mono {s s' : ℕ} (h : WittSubspaceNs516 ν s π φ) (hs : s' ≤ s) : WittSubspaceNs516 ν s' π φ := fun r hr => h r (hr.trans hs)

variable {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b n : ℕ}
include hG

theorem ideal_prime_eq_zero_lem (h : WittSubspaceNs516 ν (G^[j] b) π φ) (hij : i ≤ j) : WittSubspaceNs516 ν (G^[i] b) π φ :=
  h.mono (hG.core_arithmetic_le_lem_2330 hij le_rfl)

theorem eq (h : WittSubspaceNs516 ν (G^[i + 1] b) π φ) {x y : R} (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b)
    (hxy : φ x = φ y) : π x = π y := by
  have hxy' := h (x - y) (ν.combinatorics_graph_le_lem_32 hG hx hy) (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at hxy'

theorem witt_subspace_eq_of_mvpoly_poly_lem (h : WittSubspaceNs516 ν (G^[i + 1] b) π φ) : WittSubspaceNs516 ν.witt_subspace_eq_of_mvpoly_poly_lem (G^[i] b) (mapRingHom π) (mapRingHom φ) := by
  intro p hp hφ
  ext k
  rw [coe_mapRingHom, coeff_map, coeff_zero]
  refine h _ (ν.coeff_abs_le_of_finrank_lem hG hp k) ?_
  have hk := congrArg (fun r : B[X] => r.coeff k) hφ
  simpa [coeff_map] using hk

theorem polynomial_rings_eq_lem_2114 (h : WittSubspaceNs516 ν (G^[i + 2] b) π φ) {p q : R[X]} (hp : ν.witt_subspace_eq_of_mvpoly_poly_lem.size p ≤ G^[i] b)
    (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) (hpq : p.map φ = q.map φ) : p.map π = q.map π := by
  have hk := (h.witt_subspace_eq_of_mvpoly_poly_lem hG (i := i + 1)).eq hG hp hq (by simpa using hpq)
  simpa using hk

theorem nat_deg_abs_le_lem_2 (h : WittSubspaceNs516 ν (G^[i + 1] b) π φ) {q : R[X]} (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b)
    (hn : (q.map φ).natDegree ≤ n) : (q.map π).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hn ⊢
  intro N hN
  rw [coeff_map]
  refine h _ (ν.coeff_abs_le_of_finrank_lem hG hq N) ?_
  rw [← coeff_map]
  exact hn N hN

theorem polynomial_rings_prop_lem_1958 (h : WittSubspaceNs516 ν (G^[i + 2] b) π φ) {q : R[X]} (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b)
    (hn : CoreArithmeticNs3424 n (q.map φ)) : CoreArithmeticNs3424 n (q.map π) := by
  refine ⟨?_, (h.ideal_prime_eq_zero_lem hG (i := i + 1) (by omega)).nat_deg_abs_le_lem_2 hG hq hn.2⟩
  have hk := h.eq hG (i := i + 1) (ν.coeff_abs_le_of_finrank_lem hG hq n) (ν.matrix_linear_le_lem_14 hG) (by rw [← coeff_map, hn.1, map_one])
  rw [coeff_map, hk, map_one]

theorem polynomial_rings_prop_lem_1514 (h : WittSubspaceNs516 ν (G^[i + 3] b) π φ) {l q : R[X]} (hl : ν.witt_subspace_eq_of_mvpoly_poly_lem.size l ≤ G^[i] b)
    (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) (hn : CoreArithmeticNs3932 n (l.map φ) (q.map φ)) :
    CoreArithmeticNs3932 n (l.map π) (q.map π) := by
  unfold CoreArithmeticNs3932 at hn ⊢
  rw [← Polynomial.map_mul, coeff_map] at hn ⊢
  have hk := h.eq hG (i := i + 2) (ν.coeff_abs_le_of_finrank_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG hl hq) n) (ν.matrix_linear_le_lem_14 hG) (by rw [hn, map_one])
  rw [hk, map_one]

theorem polynomial_rings_dvd_lem_12 (h : WittSubspaceNs516 ν (G^[i + 9] b) π φ) {P E : R[X]} (hm : P.Monic) (hP : ν.witt_subspace_eq_of_mvpoly_poly_lem.size P ≤ G^[i] b)
    (hE : ν.witt_subspace_eq_of_mvpoly_poly_lem.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) : P.map π ∣ E.map π := by
  have hk := h.witt_subspace_eq_of_mvpoly_poly_lem hG (i := i + 8) (E %ₘ P) (ν.combinatorics_graph_le_lem_2078 hG hE hP) (by
    rw [coe_mapRingHom, map_modByMonic _ hm]
    exact (modByMonic_eq_zero_iff_dvd (hm.map _)).2 hd)
  rw [coe_mapRingHom, map_modByMonic _ hm] at hk
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).1 hk

theorem polynomial_rings_dvd_lem_30 (h : WittSubspaceNs516 ν (G^[i + 14] b) π φ) {P E : R[X]} (hm : CoreArithmeticNs3424 n (P.map φ)) (hn : n ≤ G^[i] b)
    (hP : ν.witt_subspace_eq_of_mvpoly_poly_lem.size P ≤ G^[i] b) (hE : ν.witt_subspace_eq_of_mvpoly_poly_lem.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) :
    P.map π ∣ E.map π := by
  have hπ : CoreArithmeticNs3424 n (P.map π) := (h.ideal_prime_eq_zero_lem hG (i := i + 2) (by omega)).polynomial_rings_prop_lem_1958 hG hP hm
  have hP' : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (IsCoeffSumLtPred n P) ≤ G^[i + 2] b := by
    refine ν.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG (i := i + 1) ((coeff_nat_deg_ne_lem_2 n P).2.trans (hG.up hn (by omega))) fun k => ?_
    rw [coeff_lt_lem_22]
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk, hk.ne] using ν.coeff_abs_le_of_finrank_lem hG hP k
    · simp
    · simp [hk.ne', show ¬k < n by omega]
  have hd' := (h.ideal_prime_eq_zero_lem hG (i := i + 11) (by omega)).polynomial_rings_dvd_lem_12 hG (i := i + 2) (coeff_nat_deg_ne_lem_2 n P).coeff_le_lem_2 hP'
    (hG.up hE (by omega)) (by rwa [polynomial_rings_eq_lem_650 φ hm])
  rwa [polynomial_rings_eq_lem_650 π hπ] at hd'

theorem polynomial_rings_dvd_lem_2 (h : WittSubspaceNs516 ν (G^[i + 10] b) π φ) {P E : R[X][Y]} (hm : P.Monic) (hP : ν.CombinatoricsGraphNs350.size P ≤ G^[i] b)
    (hE : ν.CombinatoricsGraphNs350.size E ≤ G^[i] b) (hd : P.map (mapRingHom φ) ∣ E.map (mapRingHom φ)) :
    P.map (mapRingHom π) ∣ E.map (mapRingHom π) := by
  exact (h.witt_subspace_eq_of_mvpoly_poly_lem hG (i := i + 9)).polynomial_rings_dvd_lem_12 hG hm hP hE hd

theorem polynomial_rings_eq_lem_80 (h : WittSubspaceNs516 ν (G^[i + 6] b) π φ) {α : Type} [DecidableEq α] {d : ℕ} {L : α → CoreArithmeticStruct2 d → R}
    {v : α → R[X][Y]} (hd : d ≤ G^[i] b) (hL : ∀ a t, ν.size (L a t) ≤ G^[i] b)
    (core_arithmetic_eq_lem_15176 : ∀ a, ν.CombinatoricsGraphNs350.size (v a) ≤ G^[i] b)
    (hφ : CoreArithmeticNs2890 (fun a t => φ (L a t)) fun a => (v a).map (mapRingHom φ)) :
    CoreArithmeticNs2890 (fun a t => π (L a t)) fun a => (v a).map (mapRingHom π) := by
  intro a c
  have hcard : (Finset.univ : Finset (CoreArithmeticStruct2 d)).card ≤ G^[i + 4] b :=
    hG.up (hG.card_le_lem_1088 (hG.card_le_lem_222 hd)) (by omega)
  have hx : ν.size (∑ q, L a q * coeffDef_94 d (v c) q) ≤ G^[i + 5] b :=
    ν.log_card_sum_le_lem_2 hG (i := i + 4) hcard fun q _ => ν.tensor_liouville_le_lem_8 hG (i := i + 3) (hG.up (hL a q) (by omega))
      (hG.up (ν.combinatorics_graph_le_lem_2622 hG (core_arithmetic_eq_lem_15176 c) q) (by omega))
  have hy : ν.size (if a = c then (1 : R) else 0) ≤ G^[i + 5] b := ν.combinatorics_graph_le_lem_2024 hG (ν.matrix_linear_le_lem_14 hG) (ν.convex_measure_le_lem_52 hG)
  have hxy := h.eq hG (i := i + 5) hx hy (by rw [← sum_eq_lem_1454, polynomial_rings_eq_lem_42]; exact hφ a c)
  show ∑ q, π (L a q) * coeffDef_94 d ((v c).map (mapRingHom π)) q = if a = c then 1 else 0
  rw [sum_eq_lem_1454, hxy, polynomial_rings_eq_lem_42]

end WittSubspaceNs516

section Relations
variable {ι : Type} (t : ι → B) (s : ℕ)

def IsMvpolyPolyIdealEqZeroPred14 : Set (MvPolynomial ι ℤ) := {q | Bounded2 s q ∧ MvPolynomial.aeval t q = 0}

theorem mvpoly_poly_ideal_eq_zero_lem_8 : ∀ q ∈ Ideal.span (IsMvpolyPolyIdealEqZeroPred14 t s), MvPolynomial.aeval t q = 0 := by
  intro q hq
  have hle : Ideal.span (IsMvpolyPolyIdealEqZeroPred14 t s) ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B) :=
    Ideal.span_le.2 fun r hr => RingHom.mem_ker.2 hr.2
  exact RingHom.mem_ker.1 (hle hq)

theorem mvpoly_poly_ideal_prop_lem : WittSubspaceNs516 (mvpolyPolyDef_364 ι) s (Ideal.Quotient.mk (Ideal.span (IsMvpolyPolyIdealEqZeroPred14 t s)))
    (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom := by
  intro r hr hφ
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨polynomial_rings_iff_of_mvpoly_poly_lem_112.1 hr, hφ⟩)

end Relations

end Arithmetic2.CurveReduction
