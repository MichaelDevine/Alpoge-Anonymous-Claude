import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.IntermediateFieldValuationNs53

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {r s : ℕ}

def auxDef_7062 (e : Fin r → V) (e' : Fin s → V') : Fin (r + s) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun j => (0, e' j))

theorem sum_lem_21 (e : Fin r → V) (e' : Fin s → V') (a : Fin (r + s) → Ω) :
    ∑ k, a k • auxDef_7062 e e' k =
      (∑ i, a (Fin.castAdd s i) • e i, ∑ j, a (Fin.natAdd r j) • e' j) := by
  rw [Fin.sum_univ_add]
  simp [auxDef_7062, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem finset_eq_of_nnreal_lem_3 (f : Fin (r + s) → ℝ≥0) :
    Finset.univ.sup f = (Finset.univ.sup fun i => f (Fin.castAdd s i)) ⊔
      Finset.univ.sup fun j => f (Fin.natAdd r j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (Fin.castAdd s i)) (Finset.mem_univ i))
    | right j => exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (Fin.natAdd r j)) (Finset.mem_univ j))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))

theorem of_valuation_nnreal_lem_9 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {e : Fin r → V}
    {e' : Fin s → V'} (he : AuxNs3290 b ν e) (aux_sym_7719 : AuxNs3290 b ν' e') :
    AuxNs3290 b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (auxDef_7062 e e') := by
  intro a
  rw [sum_lem_21, finset_eq_of_nnreal_lem_3]
  exact congrArg₂ (· ⊔ ·) (he _) (aux_sym_7719 _)

theorem lin_indep_lem_19 {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e)
    (aux_sym_7719 : LinearIndependent Ω e') : LinearIndependent Ω (auxDef_7062 e e') := by
  rw [Fintype.linearIndependent_iff] at he aux_sym_7719 ⊢
  intro g hg k
  rw [sum_lem_21, Prod.mk_eq_zero] at hg
  induction k using Fin.addCases with
  | left i => exact he _ hg.1 i
  | right j => exact aux_sym_7719 _ hg.2 j

theorem submodule_prod_eq_lem {e : Fin r → V} {e' : Fin s → V'} {W : Submodule Ω V} {W' : Submodule Ω V'}
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    Submodule.span Ω (Set.range (auxDef_7062 e e')) = W.prod W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod]
    induction k using Fin.addCases with
    | left i =>
      rw [auxDef_7062, Fin.append_left, ← hs]
      exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem _⟩
    | right j =>
      rw [auxDef_7062, Fin.append_right, ← hs']
      exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_range_self j)⟩
  · rintro ⟨x, y⟩ hp
    rw [Submodule.mem_prod, ← hs, ← hs'] at hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.2
    have h := sum_lem_21 e e' (Fin.append a a')
    simp only [Fin.append_left, Fin.append_right, ha, ha'] at h
    rw [← h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem aux_lem_4458 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : AuxNs420 b ν W)
    {n : ℕ} {e : Fin n → V} (he : LinearIndependent Ω e) (hs : Submodule.span Ω (Set.range e) = W) :
    ∃ (f : Fin n → V) (g : Matrix (Fin n) (Fin n) Ω), AuxNs3290 b ν f ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • f j := by
  obtain ⟨m, f, hf, h_step_2341⟩ := hW
  have hm : m = n := by
    rw [← AuxNs420.finrank_eq_lem h_step_2341 hf, ← hs, finrank_span_eq_card he, Fintype.card_fin]
  subst hm
  have hmem : ∀ i, ∃ c : Fin m → Ω, e i = ∑ j, c j • f j := fun i => by
    have hi : e i ∈ Submodule.span Ω (Set.range f) := by
      rw [hf, ← hs]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hi
    exact ⟨c, hc.symm⟩
  choose g hg using hmem
  refine ⟨f, Matrix.of g, h_step_2341, fun h0 => ?_, funext hg⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc0
  have hsum : ∑ i, c i • e i = ∑ j, (Matrix.vecMul c (Matrix.of g)) j • f j := by
    simp only [hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hc] at hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
  exact funext (Fintype.linearIndependent_iff.mp he c hsum)

theorem of_valuation_submodule_lem_4 (hN : valuationNnrealDef_6) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    {W : Submodule Ω V} {W' : Submodule Ω V'} (hW : AuxNs420 b ν W) (hW' : AuxNs420 b ν' W')
    {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e) (aux_sym_7719 : LinearIndependent Ω e')
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    aux_sym_6360 (aux_sym_10069 Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) (auxDef_7062 e e')) =
      aux_sym_6360 (aux_sym_10069 Ω ν e) + aux_sym_6360 (aux_sym_10069 Ω ν' e') := by
  obtain ⟨f, g, hf, hg, rfl⟩ := aux_lem_4458 hW he hs
  obtain ⟨f', g', hf', hg', rfl⟩ := aux_lem_4458 hW' aux_sym_7719 hs'
  set G : Matrix (Fin (r + s)) (Fin (r + s)) Ω :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g') with h_step_15761
  have hG : auxDef_7062 (fun i => ∑ j, g i j • f j) (fun i => ∑ j, g' i j • f' j) =
      fun k => ∑ l, G k l • auxDef_7062 f f' l := by
    funext k
    rw [sum_lem_21]
    induction k using Fin.addCases with
    | left i => simp [h_step_15761, auxDef_7062]
    | right j => simp [h_step_15761, auxDef_7062]
  rw [hG, (hN Ω (V × V') V b).aux_sym_3275 _ _ _ G (of_valuation_nnreal_lem_9 hf hf'),
    (hN Ω V V b).aux_sym_3275 _ _ _ g hf, (hN Ω V' V' b).aux_sym_3275 _ _ _ g' hf', h_step_15761,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, map_mul,
    aux_lem_10854 ((Valuation.ne_zero_iff b).mpr hg) ((Valuation.ne_zero_iff b).mpr hg')]

end Local

section auxDef_12271

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {r s : ℕ}

theorem of_nnreal_lem_235 {N N' : AuxNs345 L t} (h : N.1 ≤ N'.1) {ν : aux_sym_3292 L t → V → ℝ≥0} {e : Fin r → V}
    (hr : aux_sym_309 N ν e) : aux_sym_309 N' ν e := by
  intro γ b b' hm a
  exact hr (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, h x.2⟩) b b' hm a

theorem of_nnreal_lem_303 {N : AuxNs345 L t} {ν : aux_sym_3292 L t → V → ℝ≥0} {ν' : aux_sym_3292 L t → V' → ℝ≥0}
    {e : Fin r → V} {e' : Fin s → V'} (h : aux_sym_309 N ν e) (h' : aux_sym_309 N ν' e') :
    aux_sym_309 N (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (auxDef_7062 e e') := by
  intro γ b b' hm a
  rw [sum_lem_21, sum_lem_21]
  exact congrArg₂ (· ⊔ ·) (h γ b b' hm _) (h' γ b b' hm _)

end auxDef_12271

end IntermediateFieldValuationNs53

open IntermediateFieldValuationNs53 in
theorem aux_lem_9480 : auxDef_3753 := by
  intro hN hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W W' hν hν'
  have hML := hM L Ω t hb
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have : FiniteDimensional Ω W' := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, aux_sym_2720⟩ := submodule_lin_indep_eq_lem_5 W
  obtain ⟨hi', h_step_33386⟩ := submodule_lin_indep_eq_lem_5 W'
  obtain ⟨hs1, aux_sym_1538, ⟨N₁, hr1⟩, h_step_6791⟩ :=
    hB L Ω t hb V V' V'' ν _ (aux_sym_363 W) (by rw [aux_sym_2720]; exact hν) hi
  obtain ⟨aux_sym_4074, aux_sym_5488, ⟨N₂, aux_sym_4352⟩, h_step_38745⟩ :=
    hB L Ω t hb V' V' V'' ν' _ (aux_sym_363 W') (by rw [h_step_33386]; exact hν') hi'
  rw [aux_sym_2720] at aux_sym_1538
  rw [h_step_33386] at aux_sym_5488
  have h_step_26873 := submodule_prod_eq_lem aux_sym_2720 h_step_33386
  have hA : AuxNs1126 (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') := by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨r, e, hs, he⟩ := hν.1 b
      obtain ⟨r', e', hs', aux_sym_7719⟩ := hν'.1 b
      exact ⟨r + r', auxDef_7062 e e', submodule_prod_eq_lem hs hs', of_valuation_nnreal_lem_9 he aux_sym_7719⟩
    · have := N₁.2
      have := N₂.2
      let N : AuxNs345 L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      refine ⟨N, _, auxDef_7062 (aux_sym_363 W) (aux_sym_363 W'), h_step_26873,
        of_nnreal_lem_303 (of_nnreal_lem_235 (N' := N) le_sup_left hr1)
          (of_nnreal_lem_235 (N' := N) le_sup_right aux_sym_4352), ?_⟩
      obtain ⟨a, ha, hp⟩ := hML.both _ _ h_step_6791 h_step_38745
      exact ⟨a, ha, fun b hb => of_valuation_nnreal_lem_9 (hp b hb).1 (hp b hb).2⟩
  refine ⟨hA, ?_⟩
  obtain ⟨-, h_step_56180, -, -⟩ := hB L Ω t hb (V × V') V' V'' _ _ (auxDef_7062 (aux_sym_363 W) (aux_sym_363 W'))
    (by rw [h_step_26873]; exact hA) (lin_indep_lem_19 hi hi')
  rw [h_step_26873] at h_step_56180
  rw [h_step_56180, aux_sym_1538, aux_sym_5488, ← hML.fld_1035.add _ _ hs1 aux_sym_4074]
  congr 1
  funext b
  exact of_valuation_submodule_lem_4 hN (hν.1 b) (hν'.1 b) hi hi' aux_sym_2720 h_step_33386

end aux_sym_5167.AuxNs6291
