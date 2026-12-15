module
public import Proofs.WittSubspace.LogCotangentSchemesCurvesNs168
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart2
public import Proofs.PolynomialRings.MatrixLinearNs2620PolynomialRingsEq
public import Proofs.ArtinGalois.MatrixLinearNs2124CoreArithmeticNs1350

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs2124
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

private theorem lin_indep_prop_lem_88 {L : Type} [Field L] {m g : ℕ} {e : Fin m → Fin g → L}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent L e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem lin_indep_eq_lem_96 {L : Type} [Field L] [Algebra k L] {n g : ℕ} {e : Fin n → Fin g → k}
    (he : LinearIndependent k e) : LinearIndependent L fun i a => algebraMap k L (e i a) := by
  classical
  obtain ⟨m, e', σ, matrix_linear_eq_zero_lem_1192, hδ, mvpoly_poly_submodule_exists_lem_6⟩ := MatrixLinearNs1930.submodule_exists_lem_8 (Submodule.span k (Set.range e))
  have hli : LinearIndependent k e' := lin_indep_prop_lem_88 hδ
  have h_mem_hyp_2074 : Submodule.span k (Set.range e') = Submodule.span k (Set.range e) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨s, rfl⟩
      exact matrix_linear_eq_zero_lem_1192 s
    · rintro _ ⟨i, rfl⟩
      rw [mvpoly_poly_submodule_exists_lem_6 _ (Submodule.subset_span ⟨i, rfl⟩)]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hmn : m = n := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card he
    rw [h_mem_hyp_2074, h2] at h1
    simpa using h1.symm
  have h_lin_indep_hyp_58 : LinearIndependent L fun s a => algebraMap k L (e' s a) :=
    lin_indep_prop_lem_88 (σ := σ) fun s s' => by rw [hδ]; split_ifs <;> simp
  have hN : Submodule.span L (Set.range fun s a => algebraMap k L (e' s a)) ≤
      Submodule.span L (Set.range fun i a => algebraMap k L (e i a)) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (matrix_linear_eq_zero_lem_1192 s)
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
      rw [finrank_span_eq_card h_lin_indep_hyp_58, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono hN

theorem abelian_heights_exists_of_prime_spectrum_lem_2 (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l) := by
  have h : ∀ i l, ∃ p, aeval (fun j => ξ j / ξ b) p = Φ.D i (ξ l / ξ b) := fun i l => by
    have := Φ.regular b hb i l
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose d hd using h
  exact ⟨d, fun i l => (hd i l).symm⟩

theorem sum_eq_zero_of_mvpoly_poly_lem_8 (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅)
    (h_mem_hyp_2296 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (i : Fin Φ.n) (a : Fin ω.g) :
    aeval (fun j => ξ j / ξ b) (∑ l, ω.c a b l * d i l - C (Φ.e i a)) = 0 := by
  have h := (PolynomialRingsNs1216.sum_mem_lem_1618 hρ Φ.mvpolyPolyCardDef_18 h_mem_hyp_2296 a (Φ.D i)).symm.trans (Φ.tensor_liouville_eq_lem_180 i a)
  simp only [hb, Finset.notMem_empty, if_false, hd] at h
  simp [map_sub, map_sum, map_mul, h]

theorem lin_indep_eq_of_mvpoly_poly_lem (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_hyp_2296 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) {L : Type} [Field L] [Algebra k L]
    {x : Fin (r + 1) → L} (hx : PolynomialRingsNs808 k (fun j => ξ j / ξ b) x) :
    LinearIndependent L fun i l => aeval x (d i l) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα
  have hl : ∀ l, ∑ i, α i * aeval x (d i l) = 0 := fun l => by
    have := congrFun hα l
    simpa [Finset.sum_apply] using this
  have key : ∑ i, α i • (fun a => algebraMap k L (Φ.e i a)) = 0 := by
    funext a
    have hx' : ∀ i, algebraMap k L (Φ.e i a) = ∑ l, aeval x (ω.c a b l) * aeval x (d i l) := fun i => by
      have := hx _ (sum_eq_zero_of_mvpoly_poly_lem_8 hρ Φ hb h_mem_hyp_2296 hd i a)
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
    lin_indep_eq_lem_96 (L := L) Φ.independent
  exact Fintype.linearIndependent_iff.1 hind α key

theorem matrix_linear_le_of_mvpoly_poly_lem_50 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_hyp_2296 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (matrix_eq_zero_lem_168 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    (Φ.n : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range (mvpolyPolyDef_30 J))) := by
  have hx : PolynomialRingsNs808 k (fun j => ξ j / ξ b) (mvpolyPolyDef_30 J) := fun q hq =>
    (artin_galois_iff_of_mvpoly_poly_lem_32 J q).2 (matrix_eq_zero_lem_168 (RingHom.mem_ker.2 hq))
  have h := card_le_of_lin_indep_deriv_lem J (fun i l => aeval (mvpolyPolyDef_30 J) (d i l))
    (lin_indep_eq_of_mvpoly_poly_lem hρ Φ hb h_mem_hyp_2296 hd hx) fun i s hs => by
      have := (artin_galois_iff_of_mvpoly_poly_lem_32 J _).2 (hst i s hs)
      simpa [map_sum, map_mul, mul_comm] using this
  simpa using h

theorem matrix_linear_prop_of_mvpoly_poly_lem_156 [CharZero k] (hρ : Homogeneous2 ρ) (Φ : ω.SchemesCurvesNs168 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_mem_hyp_2296 : ξ b ≠ 0) {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l))
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]
    (matrix_eq_zero_lem_168 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ J)
    (hst : ∀ i, ∀ s ∈ J, ∑ l, d i l * pderiv l s ∈ J) :
    J ≤ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
  classical
  obtain ⟨t, y', hy'⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := K) Φ.adjoin
  obtain ⟨b', -⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (K := K) hy'
  have core_arithmetic_eq_lem_4152 : t = Φ.n := by
    have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
    simpa using this
  have h_step_hyp_59752 : ξ o = 1 := Φ.mvpolyPolyCardDef_18.2.1
  have h_step_hyp_60118 : IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b) = ⊤ := by
    refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨l, rfl⟩
    have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
      rw [h_step_hyp_59752]
      field_simp
    rw [hl]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)
  have ht : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => ξ j / ξ b)) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (mvpolyPolyDef_30 J))) := by
    rw [h_step_hyp_60118, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin, core_arithmetic_eq_lem_4152]
    exact matrix_linear_le_of_mvpoly_poly_lem_50 hρ Φ hb h_mem_hyp_2296 hd J matrix_eq_zero_lem_168 hst
  intro q hq
  exact RingHom.mem_ker.2 (MatrixLinearNs2620.polynomial_rings_eq_zero_of_mvpoly_poly_lem_162 _ _
    (fun q' hq' => (artin_galois_iff_of_mvpoly_poly_lem_32 J q').2 (matrix_eq_zero_lem_168 (RingHom.mem_ker.2 hq'))) ht q
    ((artin_galois_iff_of_mvpoly_poly_lem_32 J q).2 hq))

end Corollaries.LogCotangent.MatrixLinearNs2124
