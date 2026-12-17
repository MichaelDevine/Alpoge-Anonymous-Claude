import Proofs.Derivation.DerivationMvpolyPolyEq34

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs5598

open MvPolynomial V.aux_sym_956 AuxNs1926

theorem mvpoly_lem_77 {ι : Type} [Countable ι] : Countable (MvPolynomial ι ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem aux_lem_15610 {σ : Type} (g : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ g' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) g' = C (d : ℚ) * g := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (S := ℚ) g.coeffs
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
  have : C ((b : ℤ) : ℚ) * g ∈ Set.range (map (σ := σ) (algebraMap ℤ ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    by_cases h0 : g.coeff m = 0
    · rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
    · obtain ⟨y, hy⟩ := hb _ (coeff_mem_coeffs m h0)
      exact ⟨y, by rw [hy, Algebra.smul_def]; rfl⟩
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

theorem aeval_eq_zero_of_mvpoly_complex_lem_6 {N : ℕ} {η x : ℕ → ℂ} (hB : AuxNs1162 N η x) (g : MvPolynomial (Fin N) ℚ)
    (hg : aeval (fun i : Fin N => η i) g = 0) : aeval (fun i : Fin N => x i) g = 0 := by
  obtain ⟨d, hd, g', hg'⟩ := aux_lem_15610 g
  have e : ∀ v : Fin N → ℂ, aeval v g' = d * aeval v g := by
    intro v
    rw [← aeval_map_algebraMap (A := ℚ), hg', map_mul, aeval_C]
    simp
  have := hB g' (by rw [e, hg, mul_zero])
  rw [e] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd)

theorem aux_lem_13605 (hC : mvpolyCoeffMultisetDef) (T : List ℕ) (η : ℕ → ℂ) (q : AuxNs44) (a : ℂ)
    (h : AuxNs1551 q a (aux_sym_357 T η)) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))) a := by
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have hmem : ∀ l, aux_sym_357 T η l ∈ R₀ := by
    intro l
    by_cases hl : l < T.length
    · have hp : aux_sym_357 T η l = η (T.get ⟨l, hl⟩) := by simp [aux_sym_357, hl]
      rw [hp]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hp : aux_sym_357 T η l = 0 := by simp [aux_sym_357, hl]
      rw [hp]
      exact R₀.zero_mem
  let v : ℕ → R₀ := fun l => ⟨aux_sym_357 T η l, hmem l⟩
  have hk : ∀ p : MvPolynomial ℕ ℤ, (Polynomial.aeval a).toRingHom
      (aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (v l)) p) = aeval (aux_decl_83 a (aux_sym_357 T η)) p := by
    intro p
    have hf : (⇑(Polynomial.aeval a).toRingHom ∘ fun l => Polynomial.C (v l)) = aux_sym_357 T η := by
      funext l
      simp [v]
    rw [aeval_eq_of_mvpoly_ring_hom_lem_31, aux_eq_lem_199, hf]
    simp
  refine ⟨aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (v l)) (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) q), fun hP => ?_, ?_⟩
  · have := congrArg (fun r => (Polynomial.aeval a).toRingHom (Polynomial.derivative r)) hP
    simp only [mvpoly_poly_lem_52, hk, map_zero] at this
    apply h.2
    rw [aux_lem_611 hC, mvpoly_eq_lem_141 hC]
    exact this
  · exact (hk _).trans ((aux_lem_611 hC _ q).symm.trans h.1)

theorem of_complex_lem_747 (hC : mvpolyCoeffMultisetDef) (q : AuxNs44) (u : ℕ → ℂ) :
    {a | AuxNs1551 q a u}.Finite := by
  let P : Polynomial ℂ := aeval (aux_decl_83 Polynomial.X fun l => Polynomial.C (u l)) (AuxNs44.val (X : ℕ → MvPolynomial ℕ ℤ) q)
  have aux_sym_6589 : ∀ a, q.val (aux_decl_83 a u) = P.eval a := fun a => by rw [aux_lem_611 hC, poly_aeval_eq_of_mvpoly_lem_25]
  have hd : ∀ a, (q.aux_decl_81 0).val (aux_decl_83 a u) = (Polynomial.derivative P).eval a := fun a => by
    rw [aux_lem_611 hC, mvpoly_eq_lem_141 hC, mvpoly_poly_lem_52, poly_aeval_eq_of_mvpoly_lem_25]
  by_cases hP : P = 0
  · refine Set.finite_empty.subset fun a ha => ?_
    apply ha.2
    rw [hd, hP]
    simp
  · exact (Polynomial.finite_setOfPred_isRoot hP).subset fun a ha => by
      simpa [Polynomial.IsRoot, aux_sym_6589] using ha.1

end aux_sym_5167.AuxNs5782.AuxNs5598
