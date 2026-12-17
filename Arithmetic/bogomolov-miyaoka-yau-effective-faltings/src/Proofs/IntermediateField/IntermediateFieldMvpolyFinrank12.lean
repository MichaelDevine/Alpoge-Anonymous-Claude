module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8
public import Proofs.Derivation.DerivationMvpolyAlgHomEq5
public import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleEqZero3
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly78

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5171
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem lin_indep_lem_62 {L : Type} [Field L] {m g : ℕ} {e : Fin m → Fin g → L}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent L e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem lin_indep_alg_hom_lem_5 {L : Type} [Field L] [Algebra k L] {n g : ℕ} {e : Fin n → Fin g → k}
    (he : LinearIndependent k e) : LinearIndependent L fun i a => algebraMap k L (e i a) := by
  classical
  obtain ⟨m, e', σ, aux_sym_7719, hδ, aux_sym_2720⟩ := IntermediateFieldDerivationNs38.aux_lem_4888 (Submodule.span k (Set.range e))
  have hli : LinearIndependent k e' := lin_indep_lem_62 hδ
  have h_step_26873 : Submodule.span k (Set.range e') = Submodule.span k (Set.range e) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨s, rfl⟩
      exact aux_sym_7719 s
    · rintro _ ⟨i, rfl⟩
      rw [aux_sym_2720 _ (Submodule.subset_span ⟨i, rfl⟩)]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hmn : m = n := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card he
    rw [h_step_26873, h2] at h1
    simpa using h1.symm
  have h_step_21558 : LinearIndependent L fun s a => algebraMap k L (e' s a) :=
    lin_indep_lem_62 (σ := σ) fun s s' => by rw [hδ]; split_ifs <;> simp
  have hN : Submodule.span L (Set.range fun s a => algebraMap k L (e' s a)) ≤
      Submodule.span L (Set.range fun i a => algebraMap k L (e i a)) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (aux_sym_7719 s)
    have : (fun a => algebraMap k L (e' s a)) = ∑ i, algebraMap k L (c i) • fun a => algebraMap k L (e i a) := by
      rw [← hc]
      funext a
      simp [Finset.sum_apply, Algebra.smul_def]
    show (fun a => algebraMap k L (e' s a)) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  refine le_antisymm ?_ ((finrank_range_le_card _).trans (by simp))
  calc n = m := hmn.symm
    _ = Module.finrank L (Submodule.span L (Set.range fun s a => algebraMap k L (e' s a))) := by
      rw [finrank_span_eq_card h_step_21558, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono hN

theorem aux_lem_25460 (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l) := by
  have h : ∀ i l, ∃ p, aeval (fun j => ξ j / ξ b) p = Φ.D i (ξ l / ξ b) := fun i l => by
    have := Φ.regular b hb i l
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose d hd using h
  exact ⟨d, fun i l => (hd i l).symm⟩

theorem aeval_sum_eq_zero_of_mvpoly_lem (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅)
    (h_step_29888 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (i : Fin Φ.n) (a : Fin ω.g) :
    aeval (fun j => ξ j / ξ b) (∑ l, ω.c a b l * d i l - C (Φ.e i a)) = 0 := by
  have h := (AuxNs3590.aeval_sum_mem_of_derivation_lem hρ Φ.aux_sym_9201 h_step_29888 a (Φ.D i)).symm.trans (Φ.aux_sym_2154 i a)
  simp only [hb, Finset.notMem_empty, if_false, hd] at h
  simp [map_sub, map_sum, map_mul, h]

theorem lin_indep_aeval_of_mvpoly_lem (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_step_29888 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : AuxNs2546 k (fun j => ξ j / ξ b) x) :
    LinearIndependent L fun i l => aeval x (d i l) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hl : ∀ l, ∑ i, α i * aeval x (d i l) = 0 := fun l => by
    have := congrFun hα l
    simpa [Finset.sum_apply] using this
  have key : ∑ i, α i • (fun a => algebraMap k L (Φ.e i a)) = 0 := by
    funext a
    have hx' : ∀ i, algebraMap k L (Φ.e i a) = ∑ l, aeval x (ω.c a b l) * aeval x (d i l) := fun i => by
      have := hx _ (aeval_sum_eq_zero_of_mvpoly_lem hρ Φ hb h_step_29888 hd i a)
      simp only [map_sub, map_sum, map_mul, aeval_C, sub_eq_zero] at this
      exact this.symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hx', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    calc ∑ i, α i * (aeval x (ω.c a b l) * aeval x (d i l))
        = aeval x (ω.c a b l) * ∑ i, α i * aeval x (d i l) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hl l, mul_zero]
  have hind : LinearIndependent L fun i a => algebraMap k L (Φ.e i a) :=
    lin_indep_alg_hom_lem_5 (L := L) Φ.independent
  exact Fintype.linearIndependent_iff.1 hind α key

theorem intermediate_field_le_of_mvpoly_ideal_lem [CharZero k] (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_step_29888 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (aux_sym_5952 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    (Φ.n : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range (aux_sym_174 J))) := by
  have hx : AuxNs2546 k (fun j => ξ j / ξ b) (aux_sym_174 J) := fun q hq =>
    (aeval_iff_of_mvpoly_lem_13 J q).2 (aux_sym_5952 (RingHom.mem_ker.2 hq))
  have h := intermediate_field_card_le_of_mvpoly_lem J (fun i l => aeval (aux_sym_174 J) (d i l))
    (lin_indep_aeval_of_mvpoly_lem hρ Φ hb h_step_29888 hd hx) fun i s hs => by
      have := (aeval_iff_of_mvpoly_lem_13 J _).2 (hst i s hs)
      simpa [map_sum, map_mul, mul_comm] using this
  simpa using h

theorem ring_hom_alg_hom_le_of_mvpoly_lem [CharZero k] (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_step_29888 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (aux_sym_5952 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    J ≤ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
  classical
  obtain ⟨t, y', hy'⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := K) Φ.adjoin
  obtain ⟨b', -⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := K) hy'
  have aux_sym_1982 : t = Φ.n := by
    have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
    simpa using this
  have h_step_52872 : ξ o = 1 := Φ.aux_sym_9201.2.1
  have h_step_53221 : IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b) = ⊤ := by
    refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
      rw [h_step_52872]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have ht : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b)) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (aux_sym_174 J))) := by
    rw [h_step_53221, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin, aux_sym_1982]
    exact intermediate_field_le_of_mvpoly_ideal_lem hρ Φ hb h_step_29888 hd J aux_sym_5952 hst
  intro q hq
  exact RingHom.mem_ker.2 (AuxNs6160.aeval_eq_zero_of_intermediate_field_mvpoly_lem _ _
    (fun q' hq' => (aeval_iff_of_mvpoly_lem_13 J q').2 (aux_sym_5952 (RingHom.mem_ker.2 hq'))) ht q
    ((aeval_iff_of_mvpoly_lem_13 J q).2 hq))

end AuxNs3019.AuxNs3294.AuxNs5171
