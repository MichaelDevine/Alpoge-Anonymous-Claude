module

public import Proofs.Measure.MeasureGaloisNumberField163
public import Proofs.Measure.MeasureZmodNnrealEq
public import Proofs.Measure.MeasureIntegrableIntegralEq42
public import Proofs.Matrix.MatrixDetFinsetMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_10207.AuxNs214.AuxNs6437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs214

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_lem_5656 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 (-a) (AuxNs829.aux_sym_8814 a v) = v := by
  simp only [AuxNs829.aux_sym_8814, Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, neg_add_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

theorem aux_eq_lem_5719 {R : Type} [CommRing R] {r : ℕ} (a : R) (v : Fin (r + 1) → R) :
    AuxNs829.aux_sym_8814 a (AuxNs829.aux_sym_8814 (-a) v) = v := by
  simp only [AuxNs829.aux_sym_8814, Matrix.mulVec_mulVec, AuxNs829.aux_eq_lem_11843, add_neg_cancel, AuxNs829.aux_eq_lem_9915, Matrix.one_mulVec]

def auxDef_12346 {R : Type} [CommRing R] {ι G : Type} {r : ℕ} (s : G → R) :
    ((ι × Fin (r + 1)) × G → R) ≃ ((ι × Fin (r + 1)) × G → R) where
  toFun V ν := AuxNs829.aux_sym_8814 (s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  invFun V ν := AuxNs829.aux_sym_8814 (-s ν.2) (fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  left_inv V := by
    funext ν
    exact congrFun (aux_eq_lem_5656 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2
  right_inv V := by
    funext ν
    exact congrFun (aux_eq_lem_5719 (s ν.2) fun i => V ((ν.1.1, i), ν.2)) ν.1.2

open Classical in
theorem alg_hom_of_zmod_lem_2 {P : Nat.Primes} {n : ℕ} {κ : Type} [Fintype κ] {r : ℕ}
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 (fun o i => E i o)) :
    AuxNs2909 (fun o (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      AuxNs829.aux_sym_8814 (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) :=
  aux_sym_1069.aux_lem_17925 hE (auxDef_12346 s)

set_option maxHeartbeats 800000 in
open Classical in
theorem eq_of_alg_hom_zmod_lem_5 (w : AuxNs1686 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, AuxNs5949 n (A β i)) (t : ℝ≥0)
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 (fun o i => E i o)) :
    algHomZmodNnrealDef w P n (fun β i => t • A β i) s E = t • algHomZmodNnrealDef w P n A s E := by
  have h := w.aux_sym_345.eq_of_nnreal_lem_142 P h7 (a := fun ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A ν.1.1 ν.1.2)
    (fun ν => hA ν.1.1 ν.1.2) t (alg_hom_of_zmod_lem_2 s E hE)
  unfold algHomZmodNnrealDef
  exact h

set_option maxHeartbeats 800000 in
open Classical in
theorem eq_zero_of_alg_hom_zmod_lem (w : AuxNs1686 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ β i, AuxNs5949 n (A β i))
    (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
    (hE : AuxNs2909 (fun o i => E i o)) :
    (algHomZmodNnrealDef w P n A s E).aux_sym_181 = 0 := by
  have h := w.aux_sym_345.eq_zero_of_zmod_nnreal_lem_6 P h7 (fun ν => hA ν.1.1 ν.1.2) (alg_hom_of_zmod_lem_2 s E hE)
  unfold algHomZmodNnrealDef
  exact h

theorem dist_eq_lem_125 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (x y : M.F) (t : ℝ≥0) :
    dist (t • x) (t • y) = t * dist x y :=
  aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem t x y

end aux_sym_10207.AuxNs214.AuxNs6437
