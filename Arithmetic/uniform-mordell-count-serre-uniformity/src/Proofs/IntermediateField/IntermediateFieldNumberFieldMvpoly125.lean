module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs6735
open Fintype (card)

namespace AuxNs3016

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, aux_sym_6714 h hb, he⟩

theorem aux_sym_6781 {τ K : Type} [Field K] [CharZero K] {y : τ → K} {x : K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hx : aux_sym_9536 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, he⟩ := hx
  by_contra hT
  have hi : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    AlgebraicIndependent.option_iff.mpr ⟨hy, hT⟩
  have hz : aeval (fun o : Option τ => o.elim x y) (map (algebraMap ℤ ℚ) H) = 0 := by
    rw [aeval_map_algebraMap]
    exact he
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (by
    rw [algebraicIndependent_iff.mp hi _ hz, map_zero]))

theorem aux_lem_31877 {τ ι K : Type} [Field K] [CharZero K] {y : τ → K} {b : ι → K} {g : ℕ}
    (hy : AlgebraicIndependent ℚ y) (hb : IsTranscendenceBasis ℚ b) (hbs : ∀ i, aux_sym_9536 g y (b i)) :
    IsTranscendenceBasis ℚ y := by
  rw [hy.isTranscendenceBasis_iff_isAlgebraic, hb.isAlgebraic_iff]
  exact fun i => aux_sym_6781 hy (hbs i)

theorem aux_lem_13589 {G : ℕ → ℕ} (hD : AuxNs32.auxDef_230 G) (E : AuxNs1828) {ι : Type} [Fintype ι] {b : ι → E.K}
    (hb : IsTranscendenceBasis ℚ b) {g : ℕ} {t : E.K} (hτ : card E.τ ≤ g) (hι : card ι + 1 ≤ g)
    (ht : aux_sym_9536 g E.y t) (hbs : ∀ i, aux_sym_9536 g E.y (b i)) : aux_sym_9536 (G g) b t := by
  refine hD E g (Option ι) (fun o => o.elim t b) ⟨hτ, by simpa using hι, ?_⟩ ?_
  · rintro (_ | i)
    exacts [ht, hbs i]
  · intro hi
    have := hb.isAlgebraic
    exact (AlgebraicIndependent.option_iff.mp hi).2 (Algebra.IsAlgebraic.isAlgebraic t)

theorem aux_lem_44 (X : AuxStruct16) {γ : Type} [Fintype γ] (c : γ → X.K) (hc : X.κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ), m ≤ card γ ∧ IsTranscendenceBasis ℚ (Sum.elim X.T (c ∘ j)) := by
  have hmem : ∀ k, c k ∈ X.κ := fun k => hc ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let f : γ → X.κ := fun k => ⟨c k, hmem k⟩
  have aux_sym_3246 : ∀ z : X.κ, z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    intro z
    have aux_sym_5060 : (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val = gen c := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    have hz : (z : X.K) ∈ (IntermediateField.adjoin ℚ (Set.range f)).map X.κ.val := by
      rw [aux_sym_5060, ← hc]
      exact z.2
    obtain ⟨u, hu, he⟩ := (IntermediateField.mem_map _).mp hz
    rwa [show u = z from Subtype.ext he] at hu
  have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range f)) X.κ :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, aux_sym_3246 z⟩ : IntermediateField.adjoin ℚ (Set.range f))⟩
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range f)
  choose j₀ aux_sym_1391 using fun z : t => aux_sym_1270 z.2
  have hinj : Function.Injective j₀ := fun a a' h => Subtype.ext (by rw [← aux_sym_1391 a, ← aux_sym_1391 a', h])
  have : Finite t := Finite.of_injective j₀ hinj
  let e := Finite.equivFin t
  refine ⟨Nat.card t, j₀ ∘ e.symm, ?_, ?_⟩
  · rw [← Fintype.card_fin (Nat.card t)]
    exact Fintype.card_le_of_injective _ (hinj.comp e.symm.injective)
  · have hb := (ht.comp_equiv e.symm).sumElim_comp X.basis
    convert hb using 2
    funext k
    simp only [Function.comp_apply, IntermediateField.algebraMap_apply]
    rw [← aux_sym_1391 (e.symm k)]

end AuxNs3016

open AuxNs3016 in
theorem aux_lem_8913 : AuxNs3016 := by
  intro G G' hGG' hL g X τ γ ι _ _ _ y c w D hS h_step_3241 h_step_24382 x hx
  obtain ⟨h_step_32240, -, h_step_29959, -, -, -, -, h_step_10585, -⟩ := hL
  obtain ⟨hG, hG'⟩ := hGG'
  have h_step_47766 : ∀ n, n + 1 ≤ G n := fun n => by
    have := Nat.le_self_pow (by omega : n + 2 ≠ 0) (n + 2)
    have := hG.2 n
    omega
  obtain ⟨m, j, hm, hb⟩ := aux_lem_44 X c hS.base
  have hcard := hS.card_le
  let E₀ : AuxNs1828 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  let E₁ : AuxNs1828 := { K := X.K, τ := Fin X.s ⊕ Fin m, y := Sum.elim X.T (c ∘ j), indep := hb.1 }
  have hc₁ : card E₁.τ = X.s + m := by simp [E₁]
  have h₁ := h_step_47766 g
  have h₂ := h_step_47766 (G g)
  have h₃ := h_step_47766 (G (G g))
  have hbs : ∀ i, aux_sym_9536 g y (E₁.y i) := by
    rintro (i | k)
    exacts [hS.size.2.2 i, hS.size.1 (j k)]
  have hy : ∀ i, aux_sym_9536 (G g) y (y i) := fun i => (h_step_32240 E₀ g x x hx hx).2.2.2.2.1 i
  have up : ∀ t, aux_sym_9536 (G g) y t → aux_sym_9536 (G (G g)) E₁.y t := fun t ht =>
    aux_lem_13589 h_step_29959 E₀ hb (by change card τ ≤ G g; omega) (by simp; omega) ht
      fun i => aux_sym_10705 (by omega) (hbs i)
  have h_step_14152 : aux_sym_9536 (G (G (G g))) E₁.y (D x) := by
    refine h_step_10585 E₁ (G (G g)) D x ⟨by omega, by omega, ?_⟩ (up x (aux_sym_10705 (by omega) hx))
    rintro (i | k)
    exacts [up _ (aux_sym_10705 (by omega) (h_step_24382 i)), up _ (aux_sym_10705 (by omega) (h_step_3241 (j k)))]
  have h_step_17361 : IsTranscendenceBasis ℚ y := aux_lem_31877 hS.indep hb hbs
  have h_step_14939 : aux_sym_9536 (G (G (G (G g)))) y (D x) :=
    aux_lem_13589 h_step_29959 E₁ h_step_17361 (by omega) (by omega) h_step_14152 fun i => aux_sym_10705 (by omega) (up _ (hy i))
  refine aux_sym_10705 ?_ h_step_14939
  have aux_sym_8526 : id ≤ G := fun n => by have := h_step_47766 n; simp only [id]; omega
  have h_step_19285 := Function.id_le_iterate_of_id_le aux_sym_8526 95 (G^[4] g)
  rw [id, ← Function.iterate_add_apply] at h_step_19285
  exact h_step_19285.trans (hG' g)

end aux_sym_5167.V.aux_sym_7037.Field
