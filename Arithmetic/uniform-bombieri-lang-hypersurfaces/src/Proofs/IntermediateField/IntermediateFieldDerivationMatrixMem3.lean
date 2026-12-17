module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq10
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
open aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934.AuxNs228 aux_sym_5167.V.AuxNs289

theorem mem_of_derivation_alg_hom_lem_3 {G : ℕ → ℕ} (alg : auxDef_4300 G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)}
    (h_step_39657 : IsTranscendenceBasis ℚ (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x ∘ T))
    (O : ValuationSubring P.K) (O' : ValuationSubring (AlgebraicClosure P.K))
    (h_step_27837 : ∀ a : P.K, algebraMap P.K _ a ∈ O' ↔ a ∈ O) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) {g : ℕ}
    (hn : P.n ≤ g) (hM : P.M + 1 ≤ g) (hx : ∀ l, aux_sym_9536 g (P.x ∘ T) (P.x l))
    (θ : Derivation ℚ P.K P.K) (hθ : ∀ a, aux_sym_9536 (G g) (P.x ∘ T) a → θ a / a ∈ O)
    (D : Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K))
    (hD : ∀ a, D (algebraMap P.K _ a) = algebraMap P.K _ (θ a)) (z : AlgebraicClosure P.K)
    (hz : aux_sym_9536 g (algebraMap P.K _ ∘ P.x ∘ T) z) : D z / z ∈ O' := by
  let E : AuxNs1828 := ⟨AlgebraicClosure P.K, Fin P.n, algebraMap P.K _ ∘ P.x ∘ T, h_step_39657.1⟩
  have : IsAlgClosed E.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure P.K))
  have hQ' : ∀ q : ℚ, (q : E.K) ∈ O' := fun q => by
    rw [show (q : E.K) = algebraMap P.K _ q from (map_ratCast _ q).symm, h_step_27837]
    exact hQ q
  have aux_sym_10797 : E.AuxStruct302 g (algebraMap P.K E.K ∘ P.x) := by
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩
    exact (AuxNs2660.AuxNs3507.alg_hom_iff_lem_59 _ _ _).2 (hx l)
  have hB : derivationDef_5 E O' False D (gen (algebraMap P.K E.K ∘ P.x)) (G g) := by
    intro a ha hs
    obtain ⟨a₀, rfl⟩ := AuxNs2660.AuxNs3507.alg_hom_eq_lem_128 P ha
    refine ⟨?_, fun h => h.elim⟩
    rw [hD, ← map_div₀, O'.valuation_le_one_iff, h_step_27837]
    exact hθ a₀ ((AuxNs2660.AuxNs3507.alg_hom_iff_lem_59 _ _ _).1 hs)
  have h := (alg E O' g (Fin (P.M + 1)) (algebraMap P.K E.K ∘ P.x) hQ' aux_sym_10797 False D hB z
    (AuxNs2660.AuxNs3507.aux_lem_23924 P z) hz).1
  exact (O'.valuation_le_one_iff _).1 h

theorem of_subalgebra_lem_32 {M : Type} [Field M] [CharZero M] {s : ℕ} {y : Fin s → M}
    (hy : IsTranscendenceBasis ℚ y) (R : Subalgebra ℚ M) (hR : ∀ c, y c ∈ R ∨ (y c)⁻¹ ∈ R)
    (x : M) : IsAlgebraic R x := by
  set F := IntermediateField.adjoin ℚ (R : Set M)
  have aux_sym_8175 : ∀ c, y c ∈ F := by
    intro c
    rcases hR c with h | h
    · exact IntermediateField.subset_adjoin ℚ _ h
    · simpa using F.inv_mem (IntermediateField.subset_adjoin ℚ (R : Set M) h)
  have hle : IntermediateField.adjoin ℚ (Set.range y) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 aux_sym_8175)
  have h₁ := hy.isAlgebraic_field
  let : Algebra (IntermediateField.adjoin ℚ (Set.range y)) F :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (IntermediateField.adjoin ℚ (Set.range y)) F M :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h₂ : Algebra.IsAlgebraic F M :=
    Algebra.IsAlgebraic.tower_top (K := IntermediateField.adjoin ℚ (Set.range y)) F
  have h₃ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (R : Set M)) M :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 h₂
  rw [Algebra.adjoin_eq] at h₃
  exact h₃.isAlgebraic x

theorem aux_eq_lem_5867 {M ι κ : Type} [Field M] [CharZero M] [Fintype ι] [Fintype κ]
    {x : ι → M} {y : κ → M} (hx : IsTranscendenceBasis ℚ x) (hy : IsTranscendenceBasis ℚ y) :
    Fintype.card ι = Fintype.card κ := by
  have h := hx.cardinalMk_eq hy
  simpa [Cardinal.mk_fintype] using h

theorem det_lem_55 {M : Type} [Field M] (O : ValuationSubring M) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M) (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  let B : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨_, h i j⟩
  have hB : A = O.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

theorem det_of_matrix_lem_3 {M : Type} [Field M] [CharZero M] (R : Subalgebra ℚ M) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) M) (h : ∀ i j, IsIntegral R (A i j)) : IsIntegral R A.det := by
  let S := integralClosure R M
  let B : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨_, h i j⟩
  have hB : A = S.val.toRingHom.mapMatrix B := by
    ext i j
    rfl
  rw [hB, ← RingHom.map_det]
  exact (Matrix.det B).2

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093
