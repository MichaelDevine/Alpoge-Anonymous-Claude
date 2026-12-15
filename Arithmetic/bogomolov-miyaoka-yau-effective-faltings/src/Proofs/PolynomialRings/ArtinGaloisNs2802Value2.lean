module
public import Proofs.ArtinGalois.ArtinGaloisNs2802ArtinGalois62
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open MvPolynomial Module AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def value_2 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def IsCardCardNeZeroPred (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := value_2 W (T₀.equivFin.symm s)

private theorem artin_galois_eq_of_card_lem_2 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    combinatorics_graph_eq_of_finrank_lem W (polynomialRingsDef_90 T₀ s) = IsCardCardNeZeroPred W T₀ s :=
  Subtype.ext (by simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42, polynomialRingsDef_90, IsCardCardNeZeroPred, value_2, artinGaloisDef_62, h0 (T₀.equivFin.symm s)])

private theorem artin_galois_prop_lem_2012 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (IsCardCardNeZeroPred W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem polynomial_rings_mem_lem_40 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (value_2 W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (value_2 W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact z.2
  obtain ⟨z', hz', h_eq_hyp_7932⟩ := hz
  exact (Subtype.ext h_eq_hyp_7932 : z' = z) ▸ hz'

private theorem polynomial_rings_prop_lem_2052 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (IsCardCardNeZeroPred W T₀))) (value_2 W i) := by
  have h_inj_hyp_40 := hind.comp _ T₀.equivFin.symm.injective
  have hC : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((fun t : T₀ => W t) ∘ T₀.equivFin.symm))) (W i) := by
    rw [EquivLike.range_comp]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (halg i)
  have prop_fld_2238 : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) =>
      o.elim (W i) ((fun t : T₀ => W t) ∘ T₀.equivFin.symm) := by
    rw [h_inj_hyp_40.option_iff_transcendental]
    exact fun h => h hC
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) => o.elim (value_2 W i) (IsCardCardNeZeroPred W T₀) := by
    intro h
    refine prop_fld_2238 ?_
    have h' := h.map' (f := (gen W).val) Subtype.val_injective
    convert h' using 1
    funext o
    cases o <;> rfl
  rw [(artin_galois_prop_lem_2012 W T₀ hind).option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem polynomial_rings_prop_lem_994 (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    IsTranscendenceBasis ℚ (IsCardCardNeZeroPred W T₀) := by
  refine (artin_galois_prop_lem_2012 W T₀ hind).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set K := IntermediateField.adjoin ℚ (Set.range (IsCardCardNeZeroPred W T₀))
  have hgen : IntermediateField.adjoin K (Set.range (value_2 W)) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : IntermediateField.adjoin ℚ (Set.range (value_2 W)) ≤
        (IntermediateField.adjoin K (Set.range (value_2 W))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
    rw [polynomial_rings_mem_lem_40] at hle
    exact hle (show z ∈ (⊤ : IntermediateField ℚ (gen W)) from trivial)
  have hA := IntermediateField.isAlgebraic_adjoin (K := K) (S := Set.range (value_2 W)) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (polynomial_rings_prop_lem_2052 W T₀ hind halg i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField K (gen W)).val⟩

theorem polynomial_rings_eq_lem_2502 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    ∃ deriv_sum_eq_of_coeff_lem : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)),
      CoreArithmeticNs3310.IsWittSubspaceEqPred632 (polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem) (polynomialRingsDef_90 T₀) := by
  classical
  obtain ⟨b, hb⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (E := ℚ) (C := gen W) (K := gen W)
    (polynomial_rings_prop_lem_994 W T₀ hind halg)
  refine ⟨b, fun i j => ?_⟩
  refine (congrArg (b j) (artin_galois_eq_of_card_lem_2 W T₀ (fun t => hind.ne_zero t) i)).trans ((hb j i).trans ?_)
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.symm h₂ | exact absurd h₂.symm h₁

private theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize g y 1 := by
  have hL := combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded2 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem mvpoly_poly_mem_lem_304 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem artin_galois_prop_lem_834 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (ideal_iff_lem_88 : m ≤ g) (i : ι)
    (h : AlgOfSize m (fun t : T₀ => W t) (W i)) : AlgOfSize g (IsCardCardNeZeroPred W T₀) (value_2 W i) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_ne_zero_hyp_280 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (combinatorics_graph_eq_lem_6106 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 ideal_iff_lem_88
      ((combinatorics_graph_eq_lem_6106 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_step_hyp_60686 _)
  · apply Subtype.val_injective
    rw [aeval_rename, mvpoly_poly_mem_lem_304]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [IsCardCardNeZeroPred, value_2]

private theorem artin_galois_prop_of_card_lem_52 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (ideal_iff_lem_88 : m ≤ g) (hg : 2 ≤ g)
    (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => W t) (W i)) (b : Fin (Fintype.card ι + 1)) :
    AlgOfSize g (IsCardCardNeZeroPred W T₀) (combinatorics_graph_eq_of_finrank_lem W b) := by
  induction b using Fin.cases with
  | zero =>
    have h1 : combinatorics_graph_eq_of_finrank_lem W 0 = 1 := Subtype.ext (by simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42])
    rw [h1]
    exact polynomial_rings_prop_lem_778 _ hg
  | succ b =>
    by_cases hi : W ((Fintype.equivFin ι).symm b) = 0
    · have h1 : combinatorics_graph_eq_of_finrank_lem W b.succ = 1 := Subtype.ext (by simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42, artinGaloisDef_62, hi])
      rw [h1]
      exact polynomial_rings_prop_lem_778 _ hg
    · have h1 : combinatorics_graph_eq_of_finrank_lem W b.succ = value_2 W ((Fintype.equivFin ι).symm b) :=
        Subtype.ext (by simp [combinatorics_graph_eq_of_finrank_lem, cardDef_42, artinGaloisDef_62, hi, value_2])
      rw [h1]
      exact artin_galois_prop_lem_834 W T₀ ideal_iff_lem_88 _ (log_height_finrank_log_le_lem_8 _)

theorem polynomial_rings_prop_of_card_lem_20 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) (W : ι → C) (T₀ : Finset ι)
    (deriv_sum_eq_of_coeff_lem : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W))) (m : ℕ) (hm : Fintype.card ι + 2 ≤ m)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) (log_height_finrank_log_le_lem_8 : ∀ i, AlgOfSize m (fun t : T₀ => W t) (W i)) :
    IsWittSubspaceLePred70 (G m) (polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem) (polynomialRingsDef_90 T₀) := by
  have hx : (polynomial_rings_eq_lem_1972 W deriv_sum_eq_of_coeff_lem).x ∘ polynomialRingsDef_90 T₀ = IsCardCardNeZeroPred W T₀ :=
    funext (artin_galois_eq_of_card_lem_2 W T₀ fun t => hind.ne_zero t)
  have h_le_hyp_11988 : m ≤ G m := (Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 m))
  refine ⟨show Fintype.card ι + 1 ≤ G m by omega, hx ▸ artin_galois_prop_lem_2012 W T₀ hind,
    fun b => hx ▸ artin_galois_prop_of_card_lem_52 W T₀ h_le_hyp_11988 (by omega) log_height_finrank_log_le_lem_8 b, fun _ => ?_⟩
  show Bounded2 (G m) (1 : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ)
  simpa using (combinatorics_graph_eq_lem_6106 (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) (G m) (G m) 0 0).2.2.2.1 1
    (by simpa using Nat.one_le_two_pow)

end Corollaries.LogCotangent.ArtinGaloisNs2802
