import Proofs.General.AuxLemmas941

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma aux_mem_lem_2414 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ subalgebraDef_22 A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma aux_mem_lem_218 {A : Subalgebra k K} {q : PrimeSpectrum A} {x x' : K}
    (hx : x ∈ subalgebraDef_22 A q) (hx' : x' ∈ subalgebraDef_22 A q) : x * x' ∈ subalgebraDef_22 A q := by
  obtain ⟨s, hs, h⟩ := hx
  obtain ⟨s', hs', h'⟩ := hx'
  refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
  have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
  rw [e]
  exact A.mul_mem h h'

private lemma mem_of_subalgebra_lem_29 {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K}
    (hx : x ∈ subalgebraDef_22 A q) (m : ℕ) : x ^ m ∈ subalgebraDef_22 A q := by
  induction m with
  | zero => simpa using aux_mem_lem_2414 (q := q) A.one_mem
  | succ m ih => rw [pow_succ]; exact aux_mem_lem_218 ih hx

private lemma finset_sum_eq_lem_40 {R : Type} [CommRing R] {m : ℕ} (c : R) (y : Fin m → R) :
    aux_sym_10411 (fun i => c * y i) = c ^ (∑ i : Fin m, ∑ _j ∈ Finset.univ.erase i, 1) * aux_sym_10411 y := by
  simp only [aux_sym_10411, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, ← Finset.card_eq_sum_ones,
    Finset.prod_pow_eq_pow_sum]

private def auxDef_14224 (m d : ℕ) : Fin ((m + 1) * (d + 1) - 1 + 1) ≃ Fin (m + 1) × Fin (d + 1) :=
  (finCongr (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity)))).trans finProdFinEquiv.symm

private lemma aux_eq_lem_5319 (m d : ℕ) : auxDef_14224 m d 0 = (0, 0) :=
  (Equiv.eq_symm_apply _).mp (Fin.ext (by simp [auxDef_14224, finProdFinEquiv]))

private def intermediateFieldDef_69 (W : AuxNs400 k K) {d : ℕ} (y : Fin (d + 2) → K) (hy : Function.Injective y)
    (h0 : y 0 = 0) (h1 : y 1 = 1) : AuxNs400 k K where
  M := (W.M + 1) * (d + 1) - 1
  x j := W.x (auxDef_14224 W.M d j).1 * y (auxDef_14224 W.M d j).2.succ
  x_zero := by simp [aux_eq_lem_5319, W.x_zero, h1]
  x_ne j := mul_ne_zero (W.x_ne _) fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  intermediate_field_fld_3 := by
    rw [eq_top_iff, ← W.intermediate_field_fld_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    exact ⟨(auxDef_14224 W.M d).symm (a, 0), by simp [h1]⟩

private def auxDef_9973 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    MvPolynomial (Fin ((m + 1) * (d + 1) - 1 + 1)) k :=
  Fin.cases 0 (fun i' => X ((auxDef_14224 m d).symm (a, i'))) i

private lemma aux_lem_18558 (m d : ℕ) (a : Fin (m + 1)) (i : Fin (d + 2)) :
    (auxDef_9973 (k := k) m d a i).IsHomogeneous 1 := by
  cases i using Fin.cases with
  | zero => exact isHomogeneous_zero _ _ _
  | succ i => exact isHomogeneous_X _ _

theorem aux_lem_16400 : auxDef_1548 := by
  intro aux_sym_5417 k K _ _ _ _ n d y ⟨W⟩ aux_sym_6778 hy h0 h1
  let Y₀ := intermediateFieldDef_69 W y hy h0 h1
  let D : ℕ := ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, 1
  let g : Fin (W.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun a => aux_sym_10411 (auxDef_9973 W.M d a)
  have hx : ∀ a i, Y₀.x ((auxDef_14224 W.M d).symm (a, i)) = W.x a * y i.succ := fun a i => by
    simp [Y₀, intermediateFieldDef_69]
  have aux_sym_6589 : ∀ a i, aeval Y₀.x (auxDef_9973 W.M d a i) = W.x a * y i := fun a i => by
    cases i using Fin.cases with
    | zero => simp only [auxDef_9973, Fin.cases_zero, h0, mul_zero]; exact map_zero _
    | succ i => simp only [auxDef_9973, Fin.cases_succ]; exact (aeval_X (R := k) Y₀.x _).trans (hx a i)
  have aux_sym_1515 : ∀ a, aeval Y₀.x (g a) = W.x a ^ D * aux_sym_10411 y := fun a => by
    rw [← finset_sum_eq_lem_40]
    simp only [g, aux_sym_10411, map_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [← aux_sym_6589 a i, ← aux_sym_6589 a j]
    exact map_sub _ _ _
  have aux_sym_3898 : aux_sym_10411 y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr
    fun j hj => sub_ne_zero.mpr (hy.ne (Finset.ne_of_mem_erase hj).symm)
  have hhom : ∀ a, (g a).IsHomogeneous D := fun a =>
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (aux_lem_18558 _ _ _ _).sub (aux_lem_18558 _ _ _ _)
  obtain ⟨Y, hY⟩ := aux_sym_5417 k K Y₀ n (W.M + 1) D g aux_sym_6778 hhom
    ⟨0, by rw [aux_sym_1515]; exact mul_ne_zero (pow_ne_zero _ (W.x_ne _)) aux_sym_3898⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, e, c, hz, h_step_26873, -, aux_sym_10764, h_step_7145⟩ := hb q hq
  set p := auxDef_14224 W.M d b₀
  have hxb : Y₀.x b₀ = W.x p.1 * y p.2.succ := by
    rw [← hx]; exact congrArg Y₀.x ((auxDef_14224 W.M d).symm_apply_apply b₀).symm
  have aux_sym_4173 : y p.2.succ ≠ 0 := fun h => Fin.succ_ne_zero _ (hy (h.trans h0.symm))
  have hsub : ∀ j, Y₀.x j / Y₀.x b₀ ∈ subalgebraDef_22 (Y.aux_sym_7565 b) q := fun j =>
    aux_mem_lem_2414 (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
  have h_step_28292 : ∀ j, y j / y p.2.succ ∈ subalgebraDef_22 (Y.aux_sym_7565 b) q := fun j => by
    cases j using Fin.cases with
    | zero => rw [h0, zero_div]; exact aux_mem_lem_2414 (Subalgebra.zero_mem _)
    | succ j =>
      have := hsub ((auxDef_14224 W.M d).symm (p.1, j))
      rwa [hx, hxb, mul_div_mul_left _ _ (W.x_ne _)] at this
  have hw : ∀ a, W.x a / W.x p.1 ∈ subalgebraDef_22 (Y.aux_sym_7565 b) q := fun a => by
    have := hsub ((auxDef_14224 W.M d).symm (a, p.2))
    rwa [hx, hxb, mul_div_mul_right _ _ aux_sym_4173] at this
  have aux_sym_3318 : aux_sym_10411 (fun j => y j / y p.2.succ) = (y p.2.succ)⁻¹ ^ D * aux_sym_10411 y := by
    rw [← finset_sum_eq_lem_40]; simp [div_eq_inv_mul]
  have h_step_24109 : aux_sym_10411 (fun j => y j / y p.2.succ) ≠ 0 := by
    rw [aux_sym_3318]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero aux_sym_4173)) aux_sym_3898
  have hG : ∀ a, aeval Y₀.x (g a) / Y₀.x b₀ ^ D = (W.x a / W.x p.1) ^ D * aux_sym_10411 (fun j => y j / y p.2.succ) :=
    fun a => by
      rw [aux_sym_1515, hxb, aux_sym_3318, div_pow, inv_pow, mul_pow]
      field_simp [W.x_ne a, W.x_ne p.1, aux_sym_4173]
  refine ⟨z, e, fun i => ⟨(hz i).1, (hz i).2.1⟩, h_step_26873, fun i => (hz i).2.2, p.2.succ, aux_sym_4173, h_step_28292, ?_, ?_⟩
  · have := h_step_7145 p.1
    rwa [hG, div_self (W.x_ne _), one_pow, one_mul] at this
  · have := aux_mem_lem_218 aux_sym_10764 (mem_of_subalgebra_lem_29 (hw c) D)
    rw [hG] at this
    convert this using 1
    field_simp [W.x_ne c, W.x_ne p.1, h_step_24109]

end aux_sym_5167.aux_sym_7962.aux_sym_279
