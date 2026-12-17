module
public import Proofs.Galois.GaloisIntermediateFieldDerivation4
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankNeZero2
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq11
public import Proofs.IntermediateField.IntermediateFieldPolyExpEq2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section Closed

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem aux_sym_360.aux_eq_lem_10546 (P : aux_sym_360 k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : P.aux_sym_61 (f / g) = P.aux_sym_61 f - P.aux_sym_61 g := by
  rw [div_eq_mul_inv, P.aux_lem_136 hf (inv_ne_zero hg), ← zpow_neg_one, aux_sym_360.aux_eq_lem_11419]
  ring

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem aux_sym_360.aux_lem_108 (P : aux_sym_360 k L) (f : L) (m : ℕ) : P.aux_sym_61 (f ^ m) = m * P.aux_sym_61 f := by
  rw [← zpow_natCast, aux_sym_360.aux_eq_lem_11419]

omit [IsAlgClosed k] [aux_sym_6047 k L] in
theorem aux_le_lem_438 {D : aux_sym_4569 k L} (hD : 0 ≤ D) (P : aux_sym_360 k L) : D P ≤ D.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => hD Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => hD Q

theorem aux_le_lem_3018 {D : aux_sym_4569 k L} (hD : 0 ≤ D) {f : L} (hf : f ≠ 0) (h : f ∈ aux_sym_2217 D) (P : aux_sym_360 k L) :
    P.aux_sym_61 f ≤ D.degree := by
  have h0 := aux_le_lem_438 ((aux_iff_lem_1617 hf).1 h) P
  rw [map_add, aux_lem_19154, zero_add, Finsupp.add_apply, aux_eq_lem_1001] at h0
  have h1 : 0 ≤ D P := by simpa using hD P
  linarith

theorem finrank_le_of_poly_lem_2 {x y : L} (hx : Transcendental k x) (hy : y ∈ aux_sym_2217 (aux_sym_3308 k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : AuxNs5989 m q) (h0 : aevalAeval x y q ≠ 0) (P : aux_sym_360 k L) :
    P.aux_sym_61 (aevalAeval x y q) ≤ m * finrank k⟮x⟯ L := by
  have h := aux_le_lem_3018 (smul_nonneg (Int.natCast_nonneg m) (negPart_nonneg _)) h0
    (mem_of_poly_lem_23 hx.ne_zero hy hq) P
  rwa [map_zsmul, finrank_eq_lem_58 hx, smul_eq_mul] at h

theorem eq_of_poly_lem_49 {A : aux_sym_4569 k L} {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : AuxNs5568 A s G)
    (h' : AuxNs5568 A s' G') {P : aux_sym_360 k L} (hP : AuxNs6688 (auxDef_2065 s) (auxDef_13601 s) G P)
    (hP' : AuxNs6688 (auxDef_2065 s') (auxDef_13601 s') G' P) :
    P.1 (aevalAeval (auxDef_2065 s) (auxDef_13601 s) (derivative G) *
      (s' 0 / s 0 * aevalAeval (auxDef_2065 s) (auxDef_13601 s) (derivative G)) ^ 2 * aux_sym_1376 k (auxDef_2065 s) (auxDef_2065 s')) = 1 := by
  have e0 := (h.aux_iff_lem_1540 P).1 hP.1
  have h_step_13168 := (h'.aux_iff_lem_1540 P).1 hP'.1
  have hr : P.1 (s' 0 / s 0) = 1 := by
    rw [map_div₀, e0, h_step_13168]
    exact div_self WithZero.exp_ne_zero
  have hsep := h.aux_sym_4098
  have h_step_54826 := h'.aux_sym_4098
  have aux_sym_9003 := hP.eq_zero_of_poly_lem_6 h.aux_sym_3472.monic h.aux_sym_3472.aeval_eq_zero h.aux_sym_3472.aux_sym_5582
  have aux_sym_6212 := hP'.eq_zero_of_poly_lem_6 h'.aux_sym_3472.monic h'.aux_sym_3472.aeval_eq_zero h'.aux_sym_3472.aux_sym_5582
  have u1 := right_ne_zero_of_mul_eq_one (aux_eq_lem_7588 hsep P)
  have aux_sym_8753 := right_ne_zero_of_mul_eq_one (aux_eq_lem_7588 h_step_54826 P)
  have hc := aux_eq_lem_9095 (aux_lem_28459 P) hsep (auxDef_2065 s')
  have aux_sym_8036 : aux_sym_1376 k (auxDef_2065 s) (auxDef_2065 s') ≠ 0 := fun h0 => aux_sym_8753 (by rw [hc, h0, mul_zero])
  have ho := P.aux_lem_136 u1 aux_sym_8036
  rw [← hc] at ho
  unfold auxDef_1521 at aux_sym_9003 aux_sym_6212
  have hd : P.1 (aux_sym_1376 k (auxDef_2065 s) (auxDef_2065 s')) = 1 := by
    rw [P.aux_eq_lem_12141 aux_sym_8036, show P.aux_sym_61 (aux_sym_1376 k (auxDef_2065 s) (auxDef_2065 s')) = 0 by omega, neg_zero, WithZero.exp_zero]
  rw [map_mul, map_mul, map_pow, map_mul, hP.2, hr, hd]
  simp

end Closed

section Descent

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [aux_sym_6047 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

private theorem of_poly_coeff_lem_13 {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (aux_sym_6589 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, aux_sym_7848⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at aux_sym_6589
  exact isIntegral_trans v ⟨q, aux_sym_7848, aux_sym_6589⟩

theorem of_alg_hom_lem_92 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : aux_sym_360 k L, 0 ≤ P.aux_sym_61 (algebraMap K L z) → 0 ≤ P.aux_sym_61 (algebraMap K L u)) :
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
  obtain ⟨p, pm, hp⟩ := (aux_iff_lem_56 (alg_hom_lem_174 k L hz) _).2 h
  have hu : IsIntegral R (algebraMap K L u) :=
    of_poly_coeff_lem_13
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hR (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hu

end Descent

end aux_sym_5167.aux_sym_3096
