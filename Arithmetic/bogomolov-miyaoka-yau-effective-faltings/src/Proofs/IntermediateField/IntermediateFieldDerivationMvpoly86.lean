module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly106
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6077
open MvPolynomial Module aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

variable {C : Type} [Field C] [CharZero C] {ι : Type} [Fintype ι]

private def aux_sym_42 (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private def finsetCardDef_17 (W : ι → C) (T₀ : Finset ι) (s : Fin T₀.card) : gen W := aux_sym_42 W (T₀.equivFin.symm s)

private theorem eq_of_finset_card_lem_6 (W : ι → C) (T₀ : Finset ι) (h0 : ∀ t : T₀, W t ≠ 0) (s : Fin T₀.card) :
    aux_sym_313 W (auxDef_812 T₀ s) = finsetCardDef_17 W T₀ s :=
  Subtype.ext (by simp [aux_sym_313, cardDef_55, auxDef_812, finsetCardDef_17, aux_sym_42, auxDef_271, h0 (T₀.equivFin.symm s)])

private theorem of_finset_lem_252 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) :
    AlgebraicIndependent ℚ (finsetCardDef_17 W T₀) :=
  AlgebraicIndependent.of_comp (gen W).val (hind.comp _ T₀.equivFin.symm.injective)

private theorem intermediate_field_eq_lem_2 (W : ι → C) : IntermediateField.adjoin ℚ (Set.range (aux_sym_42 W)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hz : (z : C) ∈ (IntermediateField.adjoin ℚ (Set.range (aux_sym_42 W))).map (gen W).val := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact z.2
  obtain ⟨z', hz', h_step_45611⟩ := hz
  exact (Subtype.ext h_step_45611 : z' = z) ▸ hz'

private theorem of_intermediate_field_finset_lem_4 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) (i : ι) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (finsetCardDef_17 W T₀))) (aux_sym_42 W i) := by
  have h_step_5858 := hind.comp _ T₀.equivFin.symm.injective
  have hC : IsAlgebraic (Algebra.adjoin ℚ (Set.range ((fun t : T₀ => W t) ∘ T₀.equivFin.symm))) (W i) := by
    rw [EquivLike.range_comp]
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (halg i)
  have aux_sym_10309 : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) =>
      o.elim (W i) ((fun t : T₀ => W t) ∘ T₀.equivFin.symm) := by
    rw [h_step_5858.option_iff_transcendental]
    exact fun h => h hC
  have hn : ¬AlgebraicIndependent ℚ fun o : Option (Fin T₀.card) => o.elim (aux_sym_42 W i) (finsetCardDef_17 W T₀) := by
    intro h
    refine aux_sym_10309 ?_
    have h' := h.map' (f := (gen W).val) Subtype.val_injective
    convert h' using 1
    funext o
    cases o <;> rfl
  rw [(of_finset_lem_252 W T₀ hind).option_iff_transcendental] at hn
  by_contra h
  exact hn h

private theorem of_intermediate_field_finset_lem_2 (W : ι → C) (T₀ : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    IsTranscendenceBasis ℚ (finsetCardDef_17 W T₀) := by
  refine (of_finset_lem_252 W T₀ hind).isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set K := IntermediateField.adjoin ℚ (Set.range (finsetCardDef_17 W T₀))
  have hgen : IntermediateField.adjoin K (Set.range (aux_sym_42 W)) = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    have hle : IntermediateField.adjoin ℚ (Set.range (aux_sym_42 W)) ≤
        (IntermediateField.adjoin K (Set.range (aux_sym_42 W))).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
    rw [intermediate_field_eq_lem_2] at hle
    exact hle (show z ∈ (⊤ : IntermediateField ℚ (gen W)) from trivial)
  have hA := IntermediateField.isAlgebraic_adjoin (K := K) (S := Set.range (aux_sym_42 W)) (by
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.isAlgebraic_adjoin_iff.2 (of_intermediate_field_finset_lem_4 W T₀ hind halg i)).isIntegral)
  rw [hgen] at hA
  exact ⟨fun z => (hA.isAlgebraic ⟨z, trivial⟩).algHom (⊤ : IntermediateField K (gen W)).val⟩

theorem aux_lem_11435 (W : ι → C) (T₀ : Finset ι) (hind : AlgebraicIndependent ℚ fun t : T₀ => W t)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i)) :
    ∃ aux_sym_1508 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W)),
      aux_sym_8946.auxDef_5423 (aux_decl_605 W aux_sym_1508) (auxDef_812 T₀) := by
  classical
  obtain ⟨b, hb⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := ℚ) (C := gen W) (K := gen W)
    (of_intermediate_field_finset_lem_2 W T₀ hind halg)
  refine ⟨b, fun i j => ?_⟩
  refine (congrArg (b j) (eq_of_finset_card_lem_6 W T₀ (fun t => hind.ne_zero t) i)).trans ((hb j i).trans ?_)
  split_ifs with h₁ h₂ h₂ <;> first | rfl | exact absurd h₁.symm h₂ | exact absurd h₂.symm h₁

private theorem aux_lem_12297 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : aux_sym_9536 g y 1 := by
  have hL := aux_lem_31905 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : aux_sym_388 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (aux_lem_31905 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem aux_sym_10227 (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem of_finset_lem_93 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (aux_sym_6613 : m ≤ g) (i : ι)
    (h : aux_sym_9536 m (fun t : T₀ => W t) (W i)) : aux_sym_9536 g (finsetCardDef_17 W T₀) (aux_sym_42 W i) := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (Option.map T₀.equivFin) H, fun h0 => h_step_8519 ?_, ?_, ?_⟩
  · exact rename_injective _ (Option.map_injective T₀.equivFin.injective) (by rw [h0, map_zero])
  · exact (aux_lem_31905 (Option (Fin T₀.card)) (Option (Fin T₀.card)) m g _ 0).1 aux_sym_6613
      ((aux_lem_31905 (Option T₀) (Option (Fin T₀.card)) m m H 0).2.2.2.2.2.2.2.2.2.1 h_step_53716 _)
  · apply Subtype.val_injective
    rw [aeval_rename, aux_sym_10227]
    refine (congrArg (fun f => aeval f H) (funext fun o => ?_)).trans (hH.trans rfl)
    cases o <;> simp [finsetCardDef_17, aux_sym_42]

private theorem of_card_lem_59 (W : ι → C) (T₀ : Finset ι) {m g : ℕ} (aux_sym_6613 : m ≤ g) (hg : 2 ≤ g)
    (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => W t) (W i)) (b : Fin (Fintype.card ι + 1)) :
    aux_sym_9536 g (finsetCardDef_17 W T₀) (aux_sym_313 W b) := by
  induction b using Fin.cases with
  | zero =>
    have h1 : aux_sym_313 W 0 = 1 := Subtype.ext (by simp [aux_sym_313, cardDef_55])
    rw [h1]
    exact aux_lem_12297 _ hg
  | succ b =>
    by_cases hi : W ((Fintype.equivFin ι).symm b) = 0
    · have h1 : aux_sym_313 W b.succ = 1 := Subtype.ext (by simp [aux_sym_313, cardDef_55, auxDef_271, hi])
      rw [h1]
      exact aux_lem_12297 _ hg
    · have h1 : aux_sym_313 W b.succ = aux_sym_42 W ((Fintype.equivFin ι).symm b) :=
        Subtype.ext (by simp [aux_sym_313, cardDef_55, auxDef_271, hi, aux_sym_42])
      rw [h1]
      exact of_finset_lem_93 W T₀ aux_sym_6613 _ (aux_sym_2965 _)

theorem of_derivation_finset_lem_3 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) (hG : aux_sym_8606 G) (W : ι → C) (T₀ : Finset ι)
    (aux_sym_1508 : Basis (Fin T₀.card) (gen W) (Derivation ℚ (gen W) (gen W))) (m : ℕ) (hm : Fintype.card ι + 2 ≤ m)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => W t) (aux_sym_2965 : ∀ i, aux_sym_9536 m (fun t : T₀ => W t) (W i)) :
    auxDef_4018 (G m) (aux_decl_605 W aux_sym_1508) (auxDef_812 T₀) := by
  have hx : (aux_decl_605 W aux_sym_1508).x ∘ auxDef_812 T₀ = finsetCardDef_17 W T₀ :=
    funext (eq_of_finset_card_lem_6 W T₀ fun t => hind.ne_zero t)
  have h_step_43070 : m ≤ G m := (Nat.le_add_right m 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 m))
  refine ⟨show Fintype.card ι + 1 ≤ G m by omega, hx ▸ of_finset_lem_252 W T₀ hind,
    fun b => hx ▸ of_card_lem_59 W T₀ h_step_43070 (by omega) aux_sym_2965 b, fun _ => ?_⟩
  show aux_sym_388 (G m) (1 : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ)
  simpa using (aux_lem_31905 (Fin (Fintype.card ι + 1)) (Fin (Fintype.card ι + 1)) (G m) (G m) 0 0).2.2.2.1 1
    (by simpa using Nat.one_le_two_pow)

end AuxNs3019.AuxNs3294.AuxNs6077
