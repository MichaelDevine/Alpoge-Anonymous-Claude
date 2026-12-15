module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisCoeff
public import Proofs.ArtinGalois.CurveReductionMatrixLinearNe
public import Proofs.ArtinGalois.CurveReductionNatDegEq
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart16

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

section Closed

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem CoreArithmeticNs226.sum_prod_ne_zero_lem_10 (P : CoreArithmeticNs226 k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : P.nat_deg_exists_lem (f / g) = P.nat_deg_exists_lem f - P.nat_deg_exists_lem g := by
  rw [div_eq_mul_inv, P.artin_galois_ne_zero_lem_4 hf (inv_ne_zero hg), ← zpow_neg_one, CoreArithmeticNs226.artin_galois_eq_zero_lem_668]
  ring

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem CoreArithmeticNs226.artin_galois_eq_lem_18 (P : CoreArithmeticNs226 k L) (f : L) (m : ℕ) : P.nat_deg_exists_lem (f ^ m) = m * P.nat_deg_exists_lem f := by
  rw [← zpow_natCast, CoreArithmeticNs226.artin_galois_eq_zero_lem_668]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem deg_le_lem_6 {D : CoreArithmeticNs1746 k L} (hD : 0 ≤ D) (P : CoreArithmeticNs226 k L) : D P ≤ D.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => hD Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => hD Q

theorem deg_le_lem_24 {D : CoreArithmeticNs1746 k L} (hD : 0 ≤ D) {f : L} (hf : f ≠ 0) (h : f ∈ matrixDef_200 D) (P : CoreArithmeticNs226 k L) :
    P.nat_deg_exists_lem f ≤ D.degree := by
  have h0 := deg_le_lem_6 ((artin_galois_iff_lem_658 hf).1 h) P
  rw [map_add, deriv_deg_le_of_mvpoly_poly_lem, zero_add, Finsupp.add_apply, supp_eq_lem_4] at h0
  have h1 : 0 ≤ D P := by simpa using hD P
  linarith

theorem finrank_le_lem_266 {x y : L} (hx : Transcendental k x) (hy : y ∈ matrixDef_200 (val_iff_lem_160 k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : ArtinGaloisNs2758 m q) (h0 : aevalAeval x y q ≠ 0) (P : CoreArithmeticNs226 k L) :
    P.nat_deg_exists_lem (aevalAeval x y q) ≤ m * finrank k⟮x⟯ L := by
  have h := deg_le_lem_24 (smul_nonneg (Int.natCast_nonneg m) (negPart_nonneg _)) h0
    (artin_galois_mem_lem_1054 hx.ne_zero hy hq) P
  rwa [map_zsmul, finrank_deg_eq_lem_2 hx, smul_eq_mul] at h

theorem deriv_eq_lem_196 {A : CoreArithmeticNs1746 k L} {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : ArtinGaloisNs2528 A s G)
    (h' : ArtinGaloisNs2528 A s' G') {P : CoreArithmeticNs226 k L} (hP : ArtinGaloisNs3078 (artinGaloisDef_278 s) (artinGaloisDef_1564 s) G P)
    (hP' : ArtinGaloisNs3078 (artinGaloisDef_278 s') (artinGaloisDef_1564 s') G' P) :
    P.1 (aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (derivative G) *
      (s' 0 / s 0 * aevalAeval (artinGaloisDef_278 s) (artinGaloisDef_1564 s) (derivative G)) ^ 2 * matrixLinearDef_196 k (artinGaloisDef_278 s) (artinGaloisDef_278 s')) = 1 := by
  have e0 := (h.artin_galois_iff_lem_610 P).1 hP.1
  have h_step_hyp_14926 := (h'.artin_galois_iff_lem_610 P).1 hP'.1
  have hr : P.1 (s' 0 / s 0) = 1 := by
    rw [map_div₀, e0, h_step_hyp_14926]
    exact div_self WithZero.exp_ne_zero
  have hsep := h.IsMvpolyPolyExistsPred114
  have h_step_hyp_61926 := h'.IsMvpolyPolyExistsPred114
  have matrix_linear_le_lem_2040 := hP.artin_galois_eq_zero_lem_84 h.CombinatoricsGraphNs350.monic h.CombinatoricsGraphNs350.aeval_eq_zero h.CombinatoricsGraphNs350.artin_galois_eq_lem_5068
  have polynomial_rings_le_lem_1078 := hP'.artin_galois_eq_zero_lem_84 h'.CombinatoricsGraphNs350.monic h'.CombinatoricsGraphNs350.aeval_eq_zero h'.CombinatoricsGraphNs350.artin_galois_eq_lem_5068
  have u1 := right_ne_zero_of_mul_eq_one (artin_galois_eq_lem_4702 hsep P)
  have core_arithmetic_eq_lem_20322 := right_ne_zero_of_mul_eq_one (artin_galois_eq_lem_4702 h_step_hyp_61926 P)
  have hc := artin_galois_eq_lem_5720 (artin_galois_exists_lem_894 P) hsep (artinGaloisDef_278 s')
  have coeff_ne_zero_of_val_lem : matrixLinearDef_196 k (artinGaloisDef_278 s) (artinGaloisDef_278 s') ≠ 0 := fun h0 => core_arithmetic_eq_lem_20322 (by rw [hc, h0, mul_zero])
  have ho := P.artin_galois_ne_zero_lem_4 u1 coeff_ne_zero_of_val_lem
  rw [← hc] at ho
  unfold artinGaloisDef_216 at matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  have hd : P.1 (matrixLinearDef_196 k (artinGaloisDef_278 s) (artinGaloisDef_278 s')) = 1 := by
    rw [P.sum_eq_zero_lem_206 coeff_ne_zero_of_val_lem, show P.nat_deg_exists_lem (matrixLinearDef_196 k (artinGaloisDef_278 s) (artinGaloisDef_278 s')) = 0 by omega, neg_zero, WithZero.exp_zero]
  rw [map_mul, map_mul, map_pow, map_mul, hP.2, hr, hd]
  simp

end Closed

section Descent

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

private theorem artin_galois_prop_of_coeff_lem {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (core_arithmetic_eq_lem_15176 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, injDef_100⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at core_arithmetic_eq_lem_15176
  exact isIntegral_trans v ⟨q, injDef_100, core_arithmetic_eq_lem_15176⟩

theorem artin_galois_prop_lem_1258 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : CoreArithmeticNs226 k L, 0 ≤ P.nat_deg_exists_lem (algebraMap K L z) → 0 ≤ P.nat_deg_exists_lem (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set R := Algebra.adjoin F {z}
  have hR : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral R y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := R) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : R))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (witt_subspace_iff_lem (artin_galois_eq_lem_8542 k L hz) _).2 h
  have hu : IsIntegral R (algebraMap K L u) :=
    artin_galois_prop_of_coeff_lem
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hR (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hu

end Descent

end Arithmetic2.CurveReduction
