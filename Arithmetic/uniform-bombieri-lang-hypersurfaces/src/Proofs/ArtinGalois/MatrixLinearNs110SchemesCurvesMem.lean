import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma schemes_curves_mem_of_prime_lem_18 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ IsIdealAbsPrimeExistsPred A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma schemes_curves_mem_of_prime_lem {A : Subalgebra k K} {q : PrimeSpectrum A} {x x' : K}
    (hx : x ∈ IsIdealAbsPrimeExistsPred A q) (hx' : x' ∈ IsIdealAbsPrimeExistsPred A q) : x * x' ∈ IsIdealAbsPrimeExistsPred A q := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨s', hs', h'⟩ := hx'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
  rw [e]
  exact A.mul_mem h h'

private lemma artin_galois_mem_of_prime_lem_64 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K}
    (hx : x ∈ IsIdealAbsPrimeExistsPred A q) (m : ℕ) : x ^ m ∈ IsIdealAbsPrimeExistsPred A q := by
  induction m with
  | zero => simpa using schemes_curves_mem_of_prime_lem_18 (q := q) A.one_mem
  | succ m ih => rw [pow_succ]; exact schemes_curves_mem_of_prime_lem ih hx

private lemma sum_mem_lem_476 {R : Type} [CommRing R] {m : ℕ} (c : R) (y : Fin m → R) :
    abelian_heights_eq_lem_3072 (fun i => c * y i) = c ^ (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) * abelian_heights_eq_lem_3072 y := by
  simp only [abelian_heights_eq_lem_3072, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_eq_sum_ones,
    Finset.prod_pow_eq_pow_sum]

private def artinGaloisDef_1614 (m d : ℕ) : Fin ((m + 1) * (d + 1) - 1 + 1) ≃ Fin (m + 1) × Fin (d + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans finProdFinEquiv.symm

private lemma inj_eq_zero_lem_14 (m d : ℕ) : artinGaloisDef_1614 m d 0 = (0, 0) :=
  (Equiv.eq_symm_apply _).mp (Fin.ext (by simp [artinGaloisDef_1614, finProdFinEquiv]))

private def injDef_128 (W : ArtinGaloisNs80 k K) {d : ℕ} (y : Fin (d + 2) → K) (hy : Function.Injective y)
    (h0 : y 0 = 0) (h1 : y 1 = 1) : ArtinGaloisNs80 k K where
  M := (W.M + 1) * (d + 1) - 1
  x j := W.x (artinGaloisDef_1614 W.M d j).1 * y (artinGaloisDef_1614 W.M d j).2.succ
  x_zero := by simp [inj_eq_zero_lem_14, W.x_zero, h1]
  x_ne j := mul_ne_zero (W.x_ne _) fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  adjoin_x := by
    rw [eq_top_iff, ← W.adjoin_x, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(artinGaloisDef_1614 W.M d).symm (a, 0), by simp [h1]⟩

private def polynomialRingsDef_902 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    MvPolynomial (Fin ((m + 1) * (d + 1) - 1 + 1)) k :=
  Fin.cases 0 (fun i' => X ((artinGaloisDef_1614 m d).symm (a, i'))) i

private lemma artin_galois_prop_lem_1758 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    (polynomialRingsDef_902 (k := k) m d a i).IsHomogeneous 1 := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i => exact isHomogeneous_X _ _

theorem artin_galois_eq_lem_5082 : IsCoreArithmeticEqPred292 := by
  intro diff_on_diff_exists_lem_8 k K _ _ _ _ n d y ⟨W⟩ matrix_linear_mem_lem_1702 hy h0 h1
  let Y₀ := injDef_128 W y hy h0 h1
  let D : ℕ := ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, 1
  let g : Fin (W.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun a => abelian_heights_eq_lem_3072 (polynomialRingsDef_902 W.M d a)
  have hx : ∀ a i, Y₀.x ((artinGaloisDef_1614 W.M d).symm (a, i)) = W.x a * y i.succ := fun a i => by
    simp [Y₀, injDef_128]
  have core_arithmetic_eq_lem_15176 : ∀ a i, aeval Y₀.x (polynomialRingsDef_902 W.M d a i) = W.x a * y i := fun a i => by
    cases i using Fin.cases with
    | zero => simp only [polynomialRingsDef_902, Fin.cases_zero, h0, mul_zero]; exact map_zero _
    | succ i => simp only [polynomialRingsDef_902, Fin.cases_succ]; exact (aeval_X (R := k) Y₀.x _).trans (hx a i)
  have zmodDef_48 : ∀ a, aeval Y₀.x (g a) = W.x a ^ D * abelian_heights_eq_lem_3072 y := fun a => by
    rw [← sum_mem_lem_476]
    simp only [g, abelian_heights_eq_lem_3072, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← core_arithmetic_eq_lem_15176 a i, ← core_arithmetic_eq_lem_15176 a j]
    exact map_sub _ _ _
  have val_fld_2332 : abelian_heights_eq_lem_3072 y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
  have hhom : ∀ a, (g a).IsHomogeneous D := fun a =>
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (artin_galois_prop_lem_1758 _ _ _ _).sub (artin_galois_prop_lem_1758 _ _ _ _)
  obtain ⟨Y, hY⟩ := diff_on_diff_exists_lem_8 k K Y₀ n (W.M + 1) D g matrix_linear_mem_lem_1702 hhom
    ⟨0, by rw [zmodDef_48]; exact mul_ne_zero (pow_ne_zero _ (W.x_ne _)) val_fld_2332⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, e, c, hz, h_mem_hyp_2074, -, mvpoly_poly_ideal_exists_lem_42, h_step_hyp_8128⟩ := hb q hq
  set p := artinGaloisDef_1614 W.M d b₀
  have hxb : Y₀.x b₀ = W.x p.1 * y p.2.succ := by
    rw [← hx]; exact congrArg Y₀.x ((artinGaloisDef_1614 W.M d).symm_apply_apply b₀).symm
  have artin_galois_eq_lem_3756 : y p.2.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  have hsub : ∀ j, Y₀.x j / Y₀.x b₀ ∈ IsIdealAbsPrimeExistsPred (Y.artin_galois_eq_lem_7100 b) q := fun j =>
    schemes_curves_mem_of_prime_lem_18 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
  have h_eq_hyp_4880 : ∀ j, y j / y p.2.succ ∈ IsIdealAbsPrimeExistsPred (Y.artin_galois_eq_lem_7100 b) q := fun j => by
    cases j using Fin.cases with
    | zero => rw [h0, zero_div]; exact schemes_curves_mem_of_prime_lem_18 (Subalgebra.zero_mem _)
    | succ j =>
      have := hsub ((artinGaloisDef_1614 W.M d).symm (p.1, j))
      rwa [hx, hxb, mul_div_mul_left _ _ (W.x_ne _)] at this
  have hw : ∀ a, W.x a / W.x p.1 ∈ IsIdealAbsPrimeExistsPred (Y.artin_galois_eq_lem_7100 b) q := fun a => by
    have := hsub ((artinGaloisDef_1614 W.M d).symm (a, p.2))
    rwa [hx, hxb, mul_div_mul_right _ _ artin_galois_eq_lem_3756] at this
  have nat_deg_eq_of_mvpoly_poly_lem_12 : abelian_heights_eq_lem_3072 (fun j => y j / y p.2.succ) = (y p.2.succ)⁻¹ ^ D * abelian_heights_eq_lem_3072 y := by
    rw [← sum_mem_lem_476]; simp [div_eq_inv_mul]
  have h_step_hyp_27264 : abelian_heights_eq_lem_3072 (fun j => y j / y p.2.succ) ≠ 0 := by
    rw [nat_deg_eq_of_mvpoly_poly_lem_12]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero artin_galois_eq_lem_3756)) val_fld_2332
  have hG : ∀ a, aeval Y₀.x (g a) / Y₀.x b₀ ^ D = (W.x a / W.x p.1) ^ D * abelian_heights_eq_lem_3072 (fun j => y j / y p.2.succ) :=
    fun a => by
      rw [zmodDef_48, hxb, nat_deg_eq_of_mvpoly_poly_lem_12, div_pow, inv_pow, mul_pow]
      field_simp [W.x_ne a, W.x_ne p.1, artin_galois_eq_lem_3756]
  refine ⟨z, e, fun i => ⟨(hz i).1, (hz i).2.1⟩, h_mem_hyp_2074, fun i => (hz i).2.2, p.2.succ, artin_galois_eq_lem_3756, h_eq_hyp_4880, ?_, ?_⟩
  · have := h_step_hyp_8128 p.1
    rwa [hG, div_self (W.x_ne _), one_pow, one_mul] at this
  · have := schemes_curves_mem_of_prime_lem mvpoly_poly_ideal_exists_lem_42 (artin_galois_mem_of_prime_lem_64 (hw c) D)
    rw [hG] at this
    convert this using 1
    field_simp [W.x_ne c, W.x_ne p.1, h_step_hyp_27264]

end Arithmetic2.MilnorWood.MatrixLinearNs110
