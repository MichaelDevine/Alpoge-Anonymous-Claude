module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField4
public import Proofs.IntermediateField.IntermediateFieldKaehler
public import Proofs.IntermediateField.IntermediateFieldKaehlerMvpolyEq2
public import Proofs.Kaehler.KaehlerLinearMapAlgHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module MvPolynomial aux_sym_5167.V.aux_sym_7037 AuxNs4306

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_13398 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, aux_sym_388 g P :=
  ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs,
    ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩⟩

private def intermediateFieldMvpolyAevalDef_5 {τ K : Type} [Field K] [CharZero K] (w : τ → K) :
    IntermediateField ℚ K where
  carrier := {x | ∃ a b : MvPolynomial τ ℤ, aeval w b ≠ 0 ∧ aeval w b * x = aeval w a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * b' + a' * b, b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' := by
    intro q
    refine ⟨C q.num, C (q.den : ℤ), ?_, ?_⟩
    · simp
    · have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
      simp only [map_natCast, eq_ratCast, Rat.cast_def, eq_intCast, map_intCast]
      field_simp
  inv_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    by_cases h0 : x = 0
    · subst h0
      exact ⟨0, 1, by simp, by simp⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← hx]
        exact mul_ne_zero hb h0
      · rw [← hx]
        field_simp

theorem aux_exists_lem_41 {τ K : Type} [Field K] [CharZero K] {w : τ → K}
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (x : K) : ∃ g, AuxNs6360 g w x := by
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ intermediateFieldMvpolyAevalDef_5 w := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  obtain ⟨a, b, hb, hab⟩ : x ∈ intermediateFieldMvpolyAevalDef_5 w := hle (hw ▸ IntermediateField.mem_top)
  obtain ⟨ga, hga⟩ := aux_lem_13398 a
  obtain ⟨gb, hgb⟩ := aux_lem_13398 b
  exact ⟨max ga gb, a, b, aux_sym_6714 (le_max_left _ _) hga,
    aux_sym_6714 (le_max_right _ _) hgb, hb, hab⟩

theorem eq_of_number_field_lem_72 {k : Type} [Field k] [NumberField k] (V : AuxNs4306 k)
    (θ : 𝓞 k) (i : Fin (V.M + 1)) : V.aux_sym_3969 θ (auxDef_9682 i) = V.coord i / V.coord 0 := by
  have h2 : (2 * (i : ℕ)) % 2 = 0 := Nat.mul_mod_right 2 _
  have h3 : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = i := Fin.ext (by simp)
  simp only [AuxNs4306.aux_sym_3969, numberFieldAlgHomDef_18, auxDef_9682, h2, pow_zero, mul_one]
  rw [h3]


private theorem aux_lem_23290 {ι ι' F E : Type} [Field F] [Field E]
    [Algebra F E] {x : ι → E} {y : ι' → E} (hx : IsTranscendenceBasis F x)
    (e : ι' → ι) (he : Function.Bijective e) (hy : y = x ∘ e) : IsTranscendenceBasis F y := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  have hr : Set.range y = Set.range x := by rw [hy, he.surjective.range_comp]
  refine ⟨hy ▸ hx.1.comp e he.injective, ?_⟩
  rw [hr]
  exact hx.isAlgebraic

theorem kaehler_submodule_eq_of_intermediate_field_lem (hK : auxDef_12092) {k : Type} [Field k]
    [NumberField k] (V : AuxNs4306 k) (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) = ⊤) :
    ∃ T : Fin V.dim → Fin (V.M + 1),
      AlgebraicIndependent ℚ (fun l => V.aux_sym_3969 θ (auxDef_9682 (T l))) ∧
      (∀ b, ∃ g, aux_sym_9536 g (fun l => V.aux_sym_3969 θ (auxDef_9682 (T l))) (V.aux_sym_3969 θ b)) ∧
      Submodule.span V.K (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) = ⊤ := by
  set S : Set V.K := Set.range fun i : Fin (V.M + 1) => V.coord i / V.coord 0
  have hgen : IntermediateField.adjoin k S = ⊤ := by
    have hle : IntermediateField.adjoin ℚ (Set.range (V.aux_sym_3969 θ)) ≤
        (IntermediateField.adjoin k S).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      change V.aux_sym_3969 θ j ∈ IntermediateField.adjoin k S
      exact mul_mem (IntermediateField.subset_adjoin k S ⟨_, rfl⟩)
        (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    rw [eq_top_iff]
    intro x _
    exact hle (hθ ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k S := hgen ▸ IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k S))
  obtain ⟨t, htS, aux_sym_8993⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have htf : t.Finite := (Set.finite_range _).subset htS
  have := htf.fintype
  set g := Fintype.card t
  let e : t ≃ Fin g := Fintype.equivFin t
  let x : Fin g → V.K := fun j => (e.symm j : V.K)
  have hxb : IsTranscendenceBasis k x :=
    aux_lem_23290 aux_sym_8993 e.symm e.symm.bijective rfl
  have hsep : aux_sym_5167.aux_sym_6953.intermediateFieldDef_77 k x := by
    refine ⟨hxb, ?_⟩
    have := hxb.isAlgebraic_field
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, aux_sym_2720⟩ := aux_sym_5167.aux_sym_6953.aux_lem_10977 aux_sym_5167.aux_sym_6953.aux_lem_1769
    aux_sym_5167.aux_sym_6953.aux_lem_26021 k V.K g x hsep
  have hg : g = V.dim := by
    have h1 := rank_eq_card_basis (Basis.mk hli aux_sym_2720.ge)
    rw [hK k V, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  choose aux_sym_8380 aux_sym_4786 using fun j => htS (e.symm j).2
  have hy : (fun l => V.aux_sym_3969 θ (auxDef_9682 (aux_sym_8380 (Fin.cast hg.symm l)))) =
      x ∘ Fin.cast hg.symm := by
    funext l
    rw [eq_of_number_field_lem_72]
    exact aux_sym_4786 _
  have hyb : IsTranscendenceBasis k
      (fun l => V.aux_sym_3969 θ (auxDef_9682 (aux_sym_8380 (Fin.cast hg.symm l)))) :=
    aux_lem_23290 hxb _ (finCongr hg.symm).bijective hy
  have h_step_49566 := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hyb
  refine ⟨fun l => aux_sym_8380 (Fin.cast hg.symm l), h_step_49566.1, ?_, ?_⟩
  · intro b
    have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin V.dim) => o.elim (V.aux_sym_3969 θ b)
        (fun l => V.aux_sym_3969 θ (auxDef_9682 (aux_sym_8380 (Fin.cast hg.symm l))))) := by
      intro h
      have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
      exact (AlgebraicIndependent.option_iff.1 (h.extendScalars ℚ)).2
        (h_step_49566.isAlgebraic.isAlgebraic _)
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨H, h_step_8519, h_step_34586⟩ := hnot
    obtain ⟨g', hg'⟩ := aux_lem_13398 H
    exact ⟨g', H, h_step_34586, hg', h_step_8519⟩
  · have hr : (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (aux_sym_8380 (Fin.cast hg.symm l)) / V.coord 0)) =
        Set.range fun j => KaehlerDifferential.D k V.K (x j) := by
      rw [← ((finCongr hg.symm).bijective).surjective.range_comp
        (fun j => KaehlerDifferential.D k V.K (x j))]
      congr 1
      funext l
      exact congrArg _ (aux_sym_4786 _)
    rw [hr]
    exact aux_sym_2720

end aux_sym_5167.V.aux_sym_956
