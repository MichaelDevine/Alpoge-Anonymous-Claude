import Proofs.Polynomial.PolyLaurentFilter2
import Proofs.Polynomial.PolyLaurentMatrixEq2
import Proofs.Polynomial.PolyLaurentMatrixEq8

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

section
variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {J : Type} [Fintype J] {φ : A} {b h : Fin k → A} {v : J → A}
  {M : Matrix (Fin k) (Fin k) ℂ[X]}

theorem AuxNs146.poly_det_eq_of_complex_lem (hb : AuxNs146 φ b)
    (hs : ∀ y, ∃ (r : J → ℂ) (q : Fin k → ℂ[X]), y = ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a)
    (hi : ∀ (r : J → ℂ) (q : Fin k → ℂ[X]), ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a = 0 → r = 0)
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') (aux_sym_6395 : M.det ≠ 0) : M.det.natDegree = Fintype.card J := by
  let L : (Fin k → ℂ[X]) →ₗ[ℂ] A :=
    ∑ a, LinearMap.mulRight ℂ (h a) ∘ₗ (aeval φ).toLinearMap ∘ₗ LinearMap.proj a
  have hL : ∀ q, L q = ∑ a, aeval φ (q a) * h a := fun q => by simp [L]
  have hr := hb.poly_det_eq_of_matrix_lem hM aux_sym_6395 (LinearMap.range L) fun y => by simp only [LinearMap.mem_range, hL, eq_comm]
  have hbij : Function.Bijective ((LinearMap.range L).mkQ ∘ₗ Fintype.linearCombination ℂ v) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun z => ?_⟩
    · obtain ⟨q, hq⟩ := (Submodule.Quotient.mk_eq_zero _).1 hr
      refine hi r (-q) ?_
      rw [← hL, map_neg, hq, Fintype.linearCombination_apply, add_neg_cancel]
    · obtain ⟨y, rfl⟩ := (LinearMap.range L).mkQ_surjective z
      obtain ⟨r, q, e⟩ := hs y
      refine ⟨r, ((Submodule.Quotient.eq _).2 (LinearMap.mem_range.2 ⟨q, ?_⟩)).symm⟩
      rw [hL, e, Fintype.linearCombination_apply, add_sub_cancel_left]
  rw [← (LinearEquiv.ofBijective _ hbij).rank_eq, rank_fun'] at hr
  exact Nat.cast_injective hr.symm

theorem det_complex_ne_of_poly_lem [DecidableEq J] {N : Matrix J J ℂ} {Q : J → Fin k → ℂ[X]} (hb : AuxNs146 φ b)
    (hs : ∀ y, ∃ (r : J → ℂ) (q : Fin k → ℂ[X]), y = ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a)
    (hi : ∀ (r : J → ℂ) (q : Fin k → ℂ[X]), ∑ j, r j • v j + ∑ a, aeval φ (q a) * h a = 0 → r = 0)
    (hN : ∀ j, φ * v j = ∑ i, N j i • v i + ∑ a, aeval φ (Q j a) * h a)
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : ∃ c ≠ (0 : ℂ), M.det = C c * N.charpoly := by
  choose P hP using fun j => (hb (v j)).exists
  choose U V hUV using fun a => hs (b a)
  have hcomp : ∀ {I : Type} [Fintype I] (r : I → ℂ[X]) (Z : I → Fin k → ℂ[X]), ∑ i, aeval φ (r i) *
      ∑ a, aeval φ (Z i a) * b a = ∑ a, aeval φ (∑ i, r i * Z i a) * b a := fun r Z => by
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have aux_sym_6589 : ∀ r : J → ℂ[X], ∑ a, aeval φ (∑ i, r i * P i a) * b a = ∑ i, aeval φ (r i) * v i := fun r => by
    rw [← hcomp]
    exact Finset.sum_congr rfl fun i _ => by rw [← hP]
  have hh : ∀ r : Fin k → ℂ[X], ∑ a, aeval φ (∑ i, r i * M i a) * b a = ∑ i, aeval φ (r i) * h i := fun r => by
    rw [← hcomp r M]
    exact Finset.sum_congr rfl fun i _ => by rw [← hM]
  have hC : ∀ (c : ℂ) (y : A), aeval φ (C c) * y = c • y := fun c y => by rw [aeval_C, Algebra.smul_def]
  have h₁ : N.charmatrix * Matrix.of P = Matrix.of Q * M := funext fun j => hb.aux_eq_lem_1891 <| by
    simp only [Matrix.mul_apply, Matrix.of_apply, aux_sym_6589, hh]
    simp only [Matrix.charmatrix_apply, map_sub, sub_mul, Finset.sum_sub_distrib, hC]
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [Matrix.diagonal_apply_ne' _ hij]) (by simp),
      Matrix.diagonal_apply_eq, aeval_X, hN, add_sub_cancel_left]
  have h₂ : (Matrix.of U).map C * Matrix.of P + Matrix.of V * M = 1 := funext fun a => hb.aux_eq_lem_1891 <| by
    simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib, Matrix.mul_apply, Matrix.map_apply,
      Matrix.of_apply, aux_sym_6589, hh, hC]
    rw [← hUV, Finset.sum_eq_single a (fun i _ hij => by simp [Matrix.one_apply_ne' hij]) (by simp)]
    simp
  have hdvd : M.det ∣ N.charpoly := det_of_matrix_lem_5 h₁ h₂
  have aux_sym_8036 := N.charpoly_monic.ne_zero
  have aux_sym_8921 := hb.poly_det_eq_of_complex_lem hs hi hM (ne_zero_of_dvd_ne_zero aux_sym_8036 hdvd)
  obtain ⟨u, hu⟩ := (associated_of_dvd_of_natDegree_le hdvd aux_sym_8036
    (by rw [aux_sym_8921, Matrix.charpoly_natDegree_eq_dim])).symm
  obtain ⟨c, hc, e⟩ := Polynomial.isUnit_iff.1 u.isUnit
  exact ⟨c, hc.ne_zero, by rw [← hu, e, mul_comm]⟩

end

theorem poly_det_ne_of_matrix_lem (hL : AuxNs2638) {g k : ℕ} {C : AuxStruct209 ℂ g} (hC : C.AuxNs91) (hk : 0 < k) {φ : C.ring}
    (hm : AuxNs2916 k φ.1) {N : Matrix (AuxNs1402 g C.aux_sym_7455) (AuxNs1402 g C.aux_sym_7455) ℂ} {Q : AuxNs1402 g C.aux_sym_7455 → Fin k → ℂ[X]}
    (hN : ∀ j : AuxNs1402 g C.aux_sym_7455, φ.1 * C.f j.1 = ∑ i, N j i • C.f i.1 + ∑ a, aeval φ.1 (Q j a) * C.f (2 * g + a))
    {b : Fin k → C.ring} (hb : AuxNs146 φ b) {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a : Fin k, C.f (2 * g + a) = ∑ a', aeval φ.1 (M a a') * (b a').1) :
    ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * N.charpoly := by
  let v : AuxNs1402 g C.aux_sym_7455 → C.ring := fun j => ⟨C.f j.1, aux_mem_lem_286 C _⟩
  let h : Fin k → C.ring := fun a => ⟨C.f (2 * g + a), aux_mem_lem_286 C _⟩
  have hcoe : ∀ (r : AuxNs1402 g C.aux_sym_7455 → ℂ) (q : Fin k → ℂ[X]), (∑ j, r j • v j + ∑ a, aeval φ (q a) * h a).1 =
      ∑ j, r j • C.f j.1 + ∑ a, aeval φ.1 (q a) * C.f (2 * g + a) := fun r q => by
    simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, laurent_eq_of_subalgebra_lem, Subalgebra.coe_mul, aeval_eq_lem_38, v, h]
  refine det_complex_ne_of_poly_lem (v := v) (h := h) (Q := Q) hb (fun y => ?_) (fun r q e => ?_)
    (fun j => Subtype.ext ((hN j).trans (hcoe _ _).symm)) fun a => Subtype.ext ?_
  · obtain ⟨r, q, e⟩ := poly_aeval_eq_of_laurent_lem_2 hL hC hk φ.2 hm y.2
    exact ⟨r, q, Subtype.ext (e.trans (hcoe r q).symm)⟩
  · exact (eq_zero_of_poly_aeval_lem_4 hL hC hm ((hcoe r q).symm.trans (congrArg Subtype.val e))).1
  · simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, aeval_eq_lem_38] using hM a

end aux_sym_5167.aux_sym_7962.AuxNs5282
