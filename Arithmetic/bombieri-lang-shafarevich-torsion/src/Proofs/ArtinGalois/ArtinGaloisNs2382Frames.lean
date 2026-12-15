import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.MatrixLinear.ValIff160
import Proofs.ArtinGalois.ArtinGaloisNs352MatrixLinearLe
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs2382
section
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Set Filter UniformBounds

theorem frames {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Finite ι] (D : σ → Derivation k K K)
    {m : ℕ} (hm : 0 < m) (g : ι → K) (i₀ : ι) (h0 : g i₀ ≠ 0) (h : ∀ i O, Over k O → ArtinGaloisNs1958 D O m (g i) 1) :
    ∃ U : Finset (σ → K), (∀ u ∈ U, IsDerivExistsPred14 D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧ ∀ O : ValuationSubring K, Over k O →
      ∃ u ∈ U, (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / IsDerivExistsPred14 D u ^ m ∈ O := by
  classical
  obtain ⟨U, hU⟩ := MatrixLinearNs2160.Val.matrix_linear_exists_lem_198 (k := k) (fun (u : σ → K) (O : ValuationSubring K) => (IsDerivExistsPred14 D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧
    (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / IsDerivExistsPred14 D u ^ m ∈ O) fun O hO => by
      have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i₁, h1⟩ := Finite.exists_max fun i => O.valuation (g i)
      obtain ⟨u, hu, hg⟩ := h i₁ O hO
      rw [one_mul] at hg
      let u' : σ → K := fun j => if O.valuation (u j) = 1 then u j else 1 + u j
      have e : IsDerivExistsPred14 D u' = IsDerivExistsPred14 D u := congrArg Matrix.det (Matrix.ext fun a b => by
        simp only [Matrix.of_apply, u']
        split_ifs <;> simp)
      have v : ∀ j, O.valuation (u' j) = 1 := fun j => by
        simp only [u']
        split_ifs with hj
        · exact hj
        · exact O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hu j)) hj)
      have ideal_zmod_eventually_lem : IsDerivExistsPred14 D u ≠ 0 := fun z => h0 (by
        have := (h1 i₀).trans hg
        rwa [z, map_zero, zero_pow hm.ne', le_zero_iff, map_eq_zero] at this)
      refine ⟨u', range u' ∪ range (fun j => (u' j)⁻¹) ∪ range fun i => g i / IsDerivExistsPred14 D u' ^ m,
        ((finite_range _).union (finite_range _)).union (finite_range _), ?_, fun O' hT => ⟨⟨e ▸ ideal_zmod_eventually_lem, fun j z => ?_⟩,
          fun j => ⟨hT (.inl (.inl ⟨j, rfl⟩)), hT (.inl (.inr ⟨j, rfl⟩))⟩, fun i => hT (.inr ⟨i, rfl⟩)⟩⟩
      · rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) <;> refine (O.valuation_le_one_iff _).1 ?_
        · exact (v j).le
        · rw [map_inv₀, v j, inv_one]
        · rw [map_div₀, map_pow, e]
          exact div_le_one_of_le₀ ((h1 i).trans hg) zero_le
      · have := v j
        rw [z, map_zero] at this
        exact zero_ne_one this
  refine ⟨U.filter fun u => IsDerivExistsPred14 D u ≠ 0 ∧ ∀ j, u j ≠ 0, fun u hu => (Finset.mem_filter.1 hu).2, fun O hO => ?_⟩
  obtain ⟨u, hu, h1, h2⟩ := hU O hO
  exact ⟨u, Finset.mem_filter.2 ⟨hu, h1⟩, h2⟩

theorem prod_eq_lem_252 {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (D : Fin n → Derivation k L L) (u : Fin n → L) :
    SmoothHypersurfaces.EffectiveForm.matrix_linear_eq_lem_128 u (fun a i => D a (u i)) = (∏ i, (u i)⁻¹) * IsDerivExistsPred14 D u := by
  rw [IsDerivExistsPred14, ← Matrix.det_mul_row]
  exact congrArg Matrix.det (Matrix.ext fun a b => div_eq_inv_mul _ _)

theorem tac_step_4 {k L : Type} [Field k] [Field L] [Algebra k L] {n m : ℕ} {D : Fin n → Derivation k L L} {g : L} (h : Regular2 D m g) :
    ArtinGaloisNs636 D m (fun _ => 1) g := fun O d => by
  obtain ⟨a, u, rfl⟩ := h O d.1 d.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [map_mul, map_pow]
  exact mul_le_mul' (O.valuation_le_one a) le_rfl
end

theorem artin_galois_eq_lem_88 (artin_galois_mem_lem_1100 : UniformBounds.IsMatrixLinearEqPred1546) (sz : SmoothHypersurfaces.EffectiveForm.Sized2) (cc : SmoothHypersurfaces.EffectiveForm.ValStruct66) : UniformPoints2.MatrixLinearNs748 := by
  rintro E W _ _ ⟨fg, p, z, D, m, g, tb, du, m0, matrixLinearDef_936, abelianHeightsDef_526, r1⟩ matrixLinearDef_900
  refine tb.isEmpty_iff_isAlgebraic.1 ⟨fun i₀ => ?_⟩
  have h_step_hyp_4438 : ∀ a b, D a (z b) = if a = b then 1 else 0 := fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply
  have z0 : ∀ a, z a ≠ 0 := tb.1.ne_zero
  obtain ⟨U, hU, hO⟩ := frames D m0 (fun i : Option (Fin p) => g * i.elim 1 z) none (mul_ne_zero matrixLinearDef_936 one_ne_zero) fun i O o =>
    artin_galois_mem_lem_1100 ℚ W fg (Fin p) z D ⟨fg, tb, h_step_hyp_4438⟩ m m0 _ (tac_step_4 (by cases i; exacts [(mul_one g).symm ▸ abelianHeightsDef_526, r1 _])) O o
  obtain ⟨c, u, -, finrank_exists_lem_34⟩ := U.finite_toSet.fin_param
  have mu := fun j => hU (u j) (finrank_exists_lem_34.le ⟨j, rfl⟩)
  have e1 := Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i =>
    ((sz (Fin p) W z (u j i)).2 (tb.isAlgebraic_field.isAlgebraic _)).2 D h_step_hyp_4438
  have e2 := cc Unit _ W c (fun _ => 0) (fun j => SmoothHypersurfaces.EffectiveForm.matrix_linear_mem_of_mvpoly_poly_lem_134 (SmoothHypersurfaces.EffectiveForm.matrix_linear_eq_lem_128 (u j) (fun a i => D a (u j i)) ^ m / g) z (u j) 1) (fun _ _ => 0)
    fun O o _ => by
      obtain ⟨_, mv, a, b⟩ := hO O o
      obtain ⟨j, rfl⟩ := finrank_exists_lem_34.ge mv
      refine ⟨j, fun k _ => ?_⟩
      rw [prod_eq_lem_252]
      exact ArtinGaloisNs352.abelianHeightsDef_4 (mu j).2 (mu j).1 matrixLinearDef_936 z0 a b k
  obtain ⟨b, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (Filter.eventually_ge_atTop (p + c + m))).exists
  exact matrixLinearDef_900 b m p c z u g ⟨i₀.pos, by omega, by omega, by omega, fun P _ => ArtinGaloisNs352.ncard_supp_eq_zero_of_lin_indep_lem tb.1 P, matrixLinearDef_936, z0, fun j a i => D a (u j i),
    fun j => ⟨(prod_eq_lem_252 D (u j)).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((mu j).2 i)) (mu j).1), h1 j⟩, h2⟩

end UniformPoints2.ArtinGaloisNs2382
