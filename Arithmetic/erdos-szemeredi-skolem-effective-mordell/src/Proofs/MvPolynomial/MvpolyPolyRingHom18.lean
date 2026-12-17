module

public import Proofs.WittVector.WittMvpolyPoly35

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private def finsetOptionDef_8 {ι : Type} [DecidableEq ι] (T : Finset ι) {i : ι} (hi : i ∈ T) :
    Option (T.erase i) ≃ T where
  toFun o := o.elim ⟨i, hi⟩ fun l => ⟨l, Finset.mem_of_mem_erase l.2⟩
  invFun l := if h : l.1 = i then none else some ⟨l, Finset.mem_erase.2 ⟨h, l.2⟩⟩
  left_inv o := by
    rcases o with _ | ⟨l, hl⟩
    · simp
    · simp [Finset.ne_of_mem_erase hl]
  right_inv l := by
    by_cases h : l.1 = i
    · simp [h, Subtype.ext_iff]
    · simp [h]

private theorem aux_sym_10023 {σ σ' : Type} {g : ℕ} {f : σ → σ'} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem of_mvpoly_option_lem_19 {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : aux_sym_388 g P) : AuxNs4315 g (optionEquivLeft ℤ σ P) := by
  classical
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := P) (i := k)).trans hP.1, ?_⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree P none).trans hP.1
  · set c := (optionEquivLeft ℤ σ P).coeff k
    have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k := fun a b h =>
      Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (some x)
    calc ∑ d ∈ c.support, (c.coeff d).natAbs
        = ∑ d ∈ c.support.image fun d => d.optionElim k, (P.coeff d).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => hinj h]
          exact Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
      _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
          refine Finset.sum_le_sum_of_subset fun d hd => ?_
          obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
          exact (mem_support_coeff_optionEquivLeft ℤ).1 hd'
      _ ≤ 2 ^ g := hP.2

private theorem aeval_eq_of_mvpoly_option_lem_10 {σ R : Type} [CommRing R] (w : σ → R) (x : R)
    (P : MvPolynomial (Option σ) ℤ) :
    mvpolyPolyAlgHomDef_9 w x (optionEquivLeft ℤ σ P) = aeval (fun o => o.elim x w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [mvpolyPolyAlgHomDef_9, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => simp only [mvpolyPolyAlgHomDef_9, map_add, Polynomial.eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    simp only [mvpolyPolyAlgHomDef_9, map_mul, Polynomial.eval₂_mul] at hp ⊢
    rw [hp]
    rcases o with _ | s <;> simp

private theorem AuxNs4833.aux_lem_181 {τ τ' R : Type} [CommRing R] {g : ℕ} {f : τ → τ'}
    (hf : Function.Injective f) {w : τ' → R} {x : R} (h : AuxNs4833 g (w ∘ f) x) :
    AuxNs4833 g w x := by
  obtain ⟨ν, ⟨hd, hb⟩, ⟨k, hk⟩, h0⟩ := h
  refine ⟨ν.map (rename f).toRingHom, ⟨Polynomial.natDegree_map_le.trans hd, fun j => ?_⟩,
    ⟨k, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]
    exact aux_sym_10023 hf (hb j)
  · rwa [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
  · rw [mvpolyPolyAlgHomDef_9, Polynomial.eval₂_map, ← h0, mvpolyPolyAlgHomDef_9]
    congr 1
    exact RingHom.ext fun p => aeval_rename f w p

theorem aux_lem_3746 : finsetDef_8 := by
  intro ι F _ _ _ g T t hT
  induction T using Finset.strongInduction with
  | H T ih =>
  obtain ⟨H, hH, hb, h0⟩ := hT
  rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [eq_C_of_isEmpty H, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at h0
    exact absurd (by rw [eq_C_of_isEmpty H, h0, map_zero]) hH
  set e := finsetOptionDef_8 T hi
  set ν := optionEquivLeft ℤ _ (rename e.symm H)
  have h_step_37846 : AuxNs4315 g ν := of_mvpoly_option_lem_19 (aux_sym_10023 e.symm.injective hb)
  have hν : mvpolyPolyAlgHomDef_9 (fun l : T.erase i => t l) (t i) ν = 0 := by
    rw [aeval_eq_of_mvpoly_option_lem_10, aeval_rename, ← h0]
    congr 2
    funext l
    by_cases h : l.1 = i <;> simp [e, finsetOptionDef_8, h]
  by_cases hk : ∃ k, aeval (fun l : T.erase i => t l) (ν.coeff k) ≠ 0
  · exact ⟨i, hi, ν, h_step_37846, hk, hν⟩
  push Not at hk
  obtain ⟨k, aux_sym_6142⟩ : ∃ k, ν.coeff k ≠ 0 := by
    by_contra! h
    have h_step_12390 : ν = 0 := Polynomial.ext fun k => by rw [h, Polynomial.coeff_zero]
    exact hH (rename_injective _ e.symm.injective
      ((optionEquivLeft ℤ _).injective (h_step_12390.trans (map_zero _).symm) |>.trans (map_zero _).symm))
  obtain ⟨j, hj, aux_sym_5102⟩ := ih _ (Finset.erase_ssubset hi) ⟨ν.coeff k, aux_sym_6142, h_step_37846.2 k, hk k⟩
  refine ⟨j, Finset.mem_of_mem_erase hj, AuxNs4833.aux_lem_181
    (f := fun l : (T.erase i).erase j => (⟨l, Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase l.2,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase l.2)⟩⟩ : T.erase j))
    (fun a b h => Subtype.ext (congrArg Subtype.val h :)) aux_sym_5102⟩

end aux_sym_5167.aux_sym_3096.aux_sym_7037
