module
public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs223
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L}

open Classical in
theorem alg_hom_finset_of_zmod_lem_2 (P : Nat.Primes) {n : ℕ} {a a' : aux_sym_4209 L} (ha : ∀ τ, AuxNs5949 n (a τ))
    (ha' : ∀ τ, AuxNs5949 n (a' τ)) (E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 fun o i => E i o) :
    (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P n ((a + a') p.2) (E p)) =
      (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P n (a p.2) (E p)) ⊞₂
        (aux_sym_4518 Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.aux_sym_345.aux_decl_194 P n (a' p.2) (E p)) := by
  have hu : ∀ p, AuxNs2909 (E p) := ((aux_iff_lem_1763 (E := E)).1 hE).1
  simp only [Pi.add_apply]
  unfold aux_sym_9833.AuxNs1686.aux_decl_194
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.aux_sym_345.sys P h7).eq_zero_of_zmod_lem_25 (n := n) (E := E) hE
    have hx : ∀ p : Unit × (L ≃ₐ[ℚ] L), zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (aux_sym_9833.Cone.aux_sym_6999 _ (ha p.2))
    have hx' : ∀ p : Unit × (L ≃ₐ[ℚ] L), zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a' p.2) (E p) ∈ ℒ :=
      fun p => hmem p _ (aux_sym_9833.Cone.aux_sym_6999 _ (ha' p.2))
    have aux_sym_1264 : ∀ p : Unit × (L ≃ₐ[ℚ] L), zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a p.2 + a' p.2) (E p) =
        zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a p.2) (E p) ⊞₂ zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a' p.2) (E p) :=
      fun p => aux_sym_9833.Cone.aux_eq_lem_14879 _ (ha p.2) (ha' p.2) (hu p)
    have e1 := aux_sym_9833.Core.eq_of_finset_lem_235 (w.aux_sym_345.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a p.2 + a' p.2) (E p)
    have e2 := aux_sym_9833.Core.eq_of_finset_lem_235 (w.aux_sym_345.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a p.2) (E p)
    have aux_sym_7858 := aux_sym_9833.Core.eq_of_finset_lem_235 (w.aux_sym_345.core P) Finset.univ
      fun p : Unit × (L ≃ₐ[ℚ] L) => zmodPrimeNnrealDef_6 (w.aux_sym_345.sys P h7) n (a' p.2) (E p)
    rw [← e1, ← e2, ← aux_sym_7858, ← (w.aux_sym_345.core P).aux_eq_lem_1073, aux_sym_9833.aux_eq_lem_3692 hfl _ hx hx']
    simp only [aux_sym_1264]
  · simp only [dif_neg h7, aux_sym_9833.eq_zero_of_finset_lem_21, aux_sym_10020.aux_sym_4274]

end aux_sym_10207.AuxNs205.MeasureGaloisNs223
