module
public import Proofs.Measure.MeasurableMeasureZmod72
public import Proofs.Measure.MeasurableMeasureZmod70
public import Proofs.Measure.MeasurableMeasureZmodLe27
public import Proofs.Measure.MeasurableMeasureZmodSubset2
public import Proofs.Measure.MeasureZmodPrime153
public import Proofs.Measure.MeasureMatrixDetEqZero8
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasurableMeasureZmod62
public import Proofs.ZMod.AlgHomZmodPrime4
public import Proofs.Topology.ZmodPrimeFilter22
public import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs4253

def matrixDef_176 (v : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(v : ℤ); 0, 1]

theorem det_log_ne_zero_lem :
    (∀ v : Fin 3, (matrixDef_176 (aux_sym_1186 v)).det = 1) ∧
      (Pairwise fun v v' : Fin 3 => matrixDef_176 (aux_sym_1186 v) 0 0 * matrixDef_176 (aux_sym_1186 v') 0 1 -
        matrixDef_176 (aux_sym_1186 v) 0 1 * matrixDef_176 (aux_sym_1186 v') 0 0 ≠ 0) ∧
      (∀ v : Fin 3, aux_sym_109 (matrixDef_176 (aux_sym_1186 v)) ≤ 6) ∧ IsCoprime ((6, 1) : ℤ × ℤ).1 ((6, 1) : ℤ × ℤ).2 ∧
      (∀ v : Fin 3, matrixDef_176 (aux_sym_1186 v) 0 0 * ((6, 1) : ℤ × ℤ).1 + matrixDef_176 (aux_sym_1186 v) 0 1 * ((6, 1) : ℤ × ℤ).2 ≠ 0) ∧
      ht ((6, 1) : ℤ × ℤ) ≤ Real.log ((6 : ℕ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [matrixDef_176, aux_sym_1186, Matrix.det_fin_two]
  · intro v v' h_step_51869
    fin_cases v <;> fin_cases v' <;> simp_all [matrixDef_176, aux_sym_1186]
  · intro v
    unfold aux_sym_109
    apply Finset.sup_le
    rintro ⟨i, j⟩ -
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_176, aux_sym_1186]
  · exact isCoprime_one_right
  · intro v
    fin_cases v <;> simp [matrixDef_176, aux_sym_1186]
  · unfold ht
    norm_num

theorem aux_lem_21294 {R : Type} [CommRing R] [Fintype R] {A B : aux_sym_1797 → R} (h : AuxNs2909 (aux_sym_352 A B))
    (c : R) : AuxNs2909 fun ω => A ω + c * B ω := by
  let e : R × R ≃ R × R :=
    { toFun := fun x => (x.1 + c * x.2, x.2)
      invFun := fun x => (x.1 - c * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h2 : AuxNs2909 fun ω => e (aux_sym_352 A B ω) := h.comp (aux_lem_18682 e)
  exact AuxNs2909.aux_decl_90 (E' := B) (by simpa [e, aux_sym_352] using h2)

open Classical in
theorem finset_lem_57 {A : aux_sym_279} (P : Nat.Primes) (y : Fin 3 → (A.res P).M.F)
    (z : OnePoint (aux_sym_7243 P) → (A.res P).M.F)
    (hz : ∀ v, z ((((aux_sym_1186 v : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = y v) :
    aux_sym_10283 (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((aux_sym_1186 v : ℕ) : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) z
        (((6 : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) =
      aux_sym_5944 (P : ℕ) (fun i => ((aux_sym_1186 i : ℕ) : ℤ)) y 6 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [aux_sym_5838.eq_of_zmod_lem_11 (w := fun x => z (aux_sym_138 (P : ℕ) x)) (fun i => by rw [aux_sym_5838.aux_eq_lem_10342]; exact hz i) 6,
    ← aux_sym_4249.AuxNs4096.AuxNs396.eq_of_zmod_finset_lem_2, aux_sym_5838.aux_eq_lem_10342]
  congr 1
  ext x
  simp [aux_sym_5838.aux_decl_114, aux_sym_5838.aux_eq_lem_10342]

end AuxNs4253

end aux_sym_9833
