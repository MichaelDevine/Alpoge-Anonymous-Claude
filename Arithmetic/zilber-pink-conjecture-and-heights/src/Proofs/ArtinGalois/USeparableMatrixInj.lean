import Proofs.PolynomialRings.ULe234

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
open MatrixLinearNs2372.CoreArithmeticNs3844 (artin_galois_ne_zero_lem_688)

theorem separable_prop_of_matrix_inj_lem (artin_galois_eq_lem_6502 : IsPolynomialRingsExistsPred170) (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (fr : ConvexMeasureStruct12) : IsMvpolyPolyPrimeEqPred2 := fun D C ζ z m n _ => ⟨0, by
  intro L _ _ _ I T ξ x S X Z ev N Y J g R 𝒮 Γ m₀ l Y' Λ G dt IsNormLePred22 WittSubspaceNs1126 ok O matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 ι ι' ne
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  obtain ⟨N₁, MatrixLinearNs996, -, fr⟩ := fr l Y' Λ WittSubspaceNs1126
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := dt.mod.basis.isAlgebraic_field
  have : IsAlgClosure (CoreArithmeticNs98 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[CoreArithmeticNs98 T] L, ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have mvpolyPolyMvpolyDef_106 : ∀ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ a ∈ mvpolyPolyDef_588 T, σ a ∈ mvpolyPolyDef_588 T := fun σ a => abs_lt_lem_94 (σ : L →+* L) (artin_galois_eq_lem_5568 σ)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ mvpolyPolyDef_588 T, v a ≤ 1 := fun a h => (core_arithmetic_eq_lem_15176 a).trans_le ((O.valuation_le_one_iff _).2 (artin_galois_mem_lem_256.1 (mvpolyPolyMvpolyDef_106 σ₂ a h) O matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078))
  have normDef_18 : v N₁ = 1 := artin_galois_ne_zero_lem_688 v (le _ (natCast_mem _ _)) (le _ (mvpoly_poly_mem_lem_24 T (N₁ : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne'), map_one])
  have h_mem_hyp_1798 := IsNormLePred22.bas.2
  have w : v (T 0 * mvpolyPolyDef_146 T J) = 1 :=
    (core_arithmetic_eq_lem_15176 _).trans ((congrArg _ (σ₂.commutes ⟨_, mul_mem (artin_galois_mem_lem_278 T 0) (artin_galois_mem_of_mvpoly_poly_lem_90 (CoreArithmeticNs98 T) (artin_galois_mem_lem_278 T) J)⟩)).trans core_arithmetic_le_lem_1400)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true), a ∈ mvpolyPolyDef_588 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (mvpolyPolyMvpolyDef_106 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← core_arithmetic_eq_lem_15176]; exact e)
  have h_step_hyp_50782 : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, k, polynomial_rings_eq_lem_4406⟩ := IsNormLePred22.sep σ i e
    have x := lt _ (.inl (.inl ⟨i, rfl⟩)) (h_mem_hyp_1798 i)
    exact x.ne (artin_galois_ne_zero_lem_688 v x.le (le b mvpoly_poly_eq_lem_1986) (by rw [polynomial_rings_eq_lem_4406, map_pow, w, one_pow]))
  have artinGaloisDef_1328 := card_le_of_mvpoly_poly_lem_20 dt.mod.basis
  obtain ⟨s, hs⟩ := MatrixLinearNs2372.CoreArithmeticNs1376.artin_galois_eq_lem_6674 aut G.j (G.j.comp (σ : L →+* L))
  obtain ⟨W, hW⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_eq_lem_3026 G.j (O.comap (σ₂ : L →+* L))
  have abelianHeightsDef_260 : ∀ a, W.valuation (G.j a) < 1 ↔ v a < 1 := fun a => by rw [← val_iff_lem_312, hW, val_iff_lem_312, core_arithmetic_eq_lem_15176]; rfl
  have complexAnalyticDef_38 : ∀ a ∈ mvpolyPolyDef_588 T, G.j a ∈ W := fun a h => by
    rw [← ValuationSubring.mem_comap, hW]; exact artin_galois_mem_lem_256.1 (mvpolyPolyMvpolyDef_106 σ₂ a h) O matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  have complexAnalyticDef_128 : ∀ a ∈ mvpolyPolyDef_588 T, v a = 1 → W.valuation (G.j a) = 1 := fun a h e =>
    le_antisymm ((W.valuation_le_one_iff _).2 (complexAnalyticDef_38 a h)) (not_lt.1 fun c => ((abelianHeightsDef_260 a).1 c).ne e)
  obtain ⟨P, -, hP⟩ := dt.div
  have coeffDef_70 : v (ξ I.z) = 1 := artin_galois_ne_zero_lem_688 v (le _ (h_mem_hyp_1798 _)) (le _ (artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 T) h_mem_hyp_1798 P))
    (hP ▸ artin_galois_ne_zero_lem_688 v (le _ (artin_galois_mem_lem_198 T 0)) (le _ (artin_galois_mem_of_mvpoly_poly_lem_90 (mvpolyPolyDef_588 T) (artin_galois_mem_lem_198 T) J)) w)
  obtain ⟨Q, q, A, -, -, hQ⟩ := dt.ty.1
  have fU : ∀ j a, σ (G.U j a) = G.U j a := fun j a => by
    obtain ⟨x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := ok.1.2 j
    obtain ⟨g, hg⟩ := polynomial_rings_exists_lem_210 artin_galois_eq_lem_6502 z ok (s := s) (fun i => (hs _).trans (congrArg G.j (h_step_hyp_50782 i))) j
    replace hg : ∀ a, σ (G.U j a) = G.U j (a.1, g.1 a.2) := fun a => G.j.injective ((hs _).symm.trans (hg a))
    have pm : ∏ c ∈ Q, ξ (I.u j c) ∈ mvpolyPolyDef_588 T := prod_mem fun c _ => h_mem_hyp_1798 _
    rw [hg, fr _ x1 _ W core_arithmetic_le_lem_5742 (by simpa using complexAnalyticDef_128 _ (natCast_mem _ N₁) normDef_18) (fun c => by rw [← core_arithmetic_le_lem_5916 c]; exact complexAnalyticDef_38 _ (h_mem_hyp_1798 _)) ⟨Q, q, by
      simpa only [map_prod G.j, ← core_arithmetic_le_lem_5916] using complexAnalyticDef_128 _ pm (artin_galois_ne_zero_lem_688 v (le _ pm) (le _ (h_mem_hyp_1798 (I.χ j))) (by
        rw [mul_comm, hQ, map_pow, coeffDef_70, one_pow]))⟩ (g.1 a.2) a.2 fun b => by
      rw [← ok.2 j, ← ok.2 j, ← map_sub, abelianHeightsDef_260, ← hg (b, a.2)]
      exact lt _ (by cases j; exacts [.inl (.inr ⟨_, rfl⟩), .inr ⟨_, rfl⟩]) (polynomial_rings_le_lem_1832 h_mem_hyp_1798 (convex_measure_mem_lem_134 ok j _))]
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [h_step_hyp_50782 i, fU _ a, fU _ a]⟩

variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {ζ : ℂ} {m n m₀ l Y P X Z N : ℕ} {I : CoreArithmeticNs30 C m} {Λ : CoreArithmeticNs428 C ζ m₀ l Y} {L : Type} [Field L]
  [CharZero L] [IsAlgClosed L] {G : CoreArithmeticNs3620 Λ L} {ξ : Fin m → L} {T : Fin (n + 1) → L} {ev : mvpolyPolyDef_588 T →+* ℂ} {S : Fin m → ℂ}
theorem artin_galois_lt_lem_884 (val_lt_lem_128 : ArtinGaloisStruct128) {x v v'} {w : ValuationSubring ℂ} (mvpolyPolyDef_182 : ArtinGaloisNs80 S X Z T ξ ev N) (ok : G.ConvexMeasureSitesNs2 I ξ) (hto : G.IsArtinGaloisEqPred476 I (val ev) x)
    [fd : FiniteDimensional (CoreArithmeticNs98 T) (G.K T ξ)] (finrank_log_ne_zero_of_inf_place_lem : w.valuation (N : ℂ) = 1)
    (rel : ∀ f : MvPolynomial (Fin m) ℤ, MatrixLinearNs1270 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) (t : Bool) (hM : CoreArithmeticNs3660 I Λ v v' P x S w t) :
    ∃ E : IntermediateField (CoreArithmeticNs98 T) L, FiniteDimensional (CoreArithmeticNs98 T) E ∧ G.K T ξ ≤ E ∧ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) →
      IsArtinGaloisPropPred116 T E ev w O → (t → ∃ g, MatrixLinearNs100 Λ G.U O g) → CoreArithmeticNs170 Λ v v' ξ G.U O t := by
  have le := polynomial_rings_le_lem_1832 (MatrixLinearNs2372.ComplexAnalyticNs108.I.artin_galois_mem_lem_56 mvpolyPolyDef_182)
  have hN := fun i => (mvpolyPolyDef_182.hs i).1
  have monoAbsDef : ∀ E O (k : ℕ), IsArtinGaloisPropPred116 T E ev w O → ∀ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ, a ∈ E → N ^ k * a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T → O.valuation (N ^ k * a) < 1 →
      w.valuation (val ev a) < 1 := fun E O k mvpolyPolyDef_720 a h1 h2 h3 h4 => by
    have := mvpolyPolyDef_720 _ h3 (mul_mem (pow_mem (natCast_mem E N) k) h2) h4
    rwa [artin_galois_mem_lem_24 ev (pow_mem (natCast_mem _ N) k) (le h1), artin_galois_eq_zero_lem_8 ev (natCast_mem _ N), sum_mem_lem, map_mul, map_pow, finrank_log_ne_zero_of_inf_place_lem,
      one_pow, one_mul] at this
  cases t
  swap
  · refine ⟨_, fd, le_rfl, fun O _ mvpolyPolyDef_720 h => (h rfl).imp fun g r => ⟨r, hM g fun a => ?_⟩⟩
    have b := convex_measure_mem_lem_134 ok false a
    have b' := convex_measure_mem_lem_134 ok true (a.1, g.1 a.2)
    obtain ⟨k, hk⟩ := polynomial_rings_exists_lem_814 hN (sub_mem b b')
    have := monoAbsDef _ O k mvpolyPolyDef_720 _ (sub_mem b b') (sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨_, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr ⟨_, rfl⟩))) hk (by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O N) k))) (r a))
    rwa [artin_galois_mem_lem_14 ev (le b) (le b'), hto, hto] at this
  have al : Algebra.IsAlgebraic (CoreArithmeticNs98 T) L := mvpolyPolyDef_182.basis.isAlgebraic_field
  have v0 : ∀ a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ, val (ev.comp (Subring.inclusion le)) a = val ev a := fun a h => (artin_galois_eq_lem_2930 _ h).trans (artin_galois_eq_lem_2930 ev (le h)).symm
  obtain ⟨s, hs⟩ := hM L ξ G (ev.comp (Subring.inclusion le)) ok (fun j a => (v0 _ (convex_measure_mem_lem_134 ok j a)).trans (hto j a))
    (fun i => (v0 _ (artin_galois_mem_lem_346 ξ i)).trans (mvpolyPolyDef_182.mvpoly_poly_eq_lem_994 i)) rel
  have artinGaloisDef_1580 := (s.finite_toSet.biUnion fun a _ => (minpoly (CoreArithmeticNs98 T) (a : L)).rootSet_finite L).to_subtype
  have artinGaloisDef_1418 := IntermediateField.finiteDimensional_adjoin (K := CoreArithmeticNs98 T)
    (S := ⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (CoreArithmeticNs98 T) (a : L)).rootSet L) fun a _ => (al.isAlgebraic a).isIntegral
  have submodule_iff_lem_122 : ∀ τ : L ≃ₐ[CoreArithmeticNs98 T] L, ∀ a ∈ s, τ a ∈ IntermediateField.adjoin (CoreArithmeticNs98 T)
      (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (CoreArithmeticNs98 T) (a : L)).rootSet L) := fun τ a h =>
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion h ((Polynomial.mem_rootSet_of_ne
      (minpoly.ne_zero (al.isAlgebraic _).isIntegral)).2 (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])))
  generalize IntermediateField.adjoin (CoreArithmeticNs98 T) (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (CoreArithmeticNs98 T) (a : L)).rootSet L) = E at artinGaloisDef_1418 submodule_iff_lem_122
  refine ⟨G.K T ξ ⊔ E, inferInstance, le_sup_left, fun O hO mvpolyPolyDef_720 _ g polynomial_rings_le_lem_456 => ?_⟩
  obtain ⟨τ, E₀, h1, h2⟩ := mvpoly_poly_eq_lem_926 mvpolyPolyDef_182.basis (x := Sum.elim ξ (G.U false)) (x' := Sum.elim ξ (Λ.absDef_436 g (G.U false)))
    (fun i => let ⟨P, _, e⟩ := mvpolyPolyDef_182.poly i
      ⟨MvPolynomial.rename Sum.inl P, by rw [MvPolynomial.aeval_rename]; exact e, by rw [MvPolynomial.aeval_rename]; exact e⟩)
    fun P => (polynomial_rings_le_lem_456 P 1).1
  let ψ := (IsLocalRing.residue O).comp ((polynomial_rings_mem_of_mvpoly_poly_lem_112 T).subtype.codRestrict O fun a => artin_galois_iff_lem_48.1 a.2 O hO)
  have eqv : ∀ a b : polynomial_rings_mem_of_mvpoly_poly_lem_112 T, ψ a = ψ b ↔ O.valuation ((a : L) - b) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  obtain ⟨ρ, r1, r2⟩ := val_lt_lem_128 _ L _ T E₀ (ψ.comp ((τ : L →+* L).restrict (polynomial_rings_mem_of_mvpoly_poly_lem_112 T) (polynomial_rings_mem_of_mvpoly_poly_lem_112 T) fun a h => abs_lt_lem_536 _ (artin_galois_eq_lem_5568 τ) h)) ψ mvpolyPolyDef_182.basis
    fun a ha => (eqv _ _).2 (by
      obtain ⟨P, Q, e⟩ := h2 a ha
      have := (polynomial_rings_le_lem_456 P Q).2 (e ▸ artin_galois_iff_lem_48.1 a.2 O hO)
      rwa [← (h1 P).1, ← (h1 Q).1, ← map_div₀, ← e] at this)
  have fx : ∀ i, ρ.trans τ (Sum.elim ξ (G.U false) i) = Sum.elim ξ (Λ.absDef_436 g (G.U false)) i := fun i => by
    have := h1 (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at this
    rw [AlgEquiv.trans_apply, r1 _ this.2, this.1]
  refine hs (ρ.trans τ).toRingEquiv g (fun i => fx (.inl i)) (fun a ha => ?_) fun a => fx (.inr a)
  obtain ⟨k, hk⟩ := polynomial_rings_exists_lem_814 hN a.2
  have b : ρ.trans τ a - a ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 ξ := sub_mem (abs_lt_lem_536 (ρ.trans τ : L →+* L) (fun i => fx (.inl i)) a.2) a.2
  have e : (N : L) ^ k * (ρ.trans τ a - a) = ρ.trans τ (N ^ k * a) - N ^ k * a := by rw [map_mul, map_pow, map_natCast, mul_sub]
  refine (congrArg w.valuation (v0 _ b)).trans_lt (monoAbsDef _ O k mvpolyPolyDef_720 _ b (le_sup_right (a := G.K T ξ) (sub_mem (submodule_iff_lem_122 _ a ha) (submodule_iff_lem_122 1 a ha)))
    (e ▸ sub_mem (abs_lt_lem_536 (ρ.trans τ : L →+* L) (artin_galois_eq_lem_5568 _) hk) hk) ?_)
  rw [e]
  have r := r2 _ hk
  rw [artin_galois_eq_lem_2930 _ (show ρ (N ^ k * a) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T from abs_lt_lem_536 (ρ : L →+* L) (artin_galois_eq_lem_5568 ρ) hk), artin_galois_eq_lem_2930 _ hk] at r
  exact (eqv _ _).1 r

end PureShimura.H.U
