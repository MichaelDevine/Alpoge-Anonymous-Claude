import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open Module CoreArithmeticNs3662

namespace MatrixLinearNs876

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]

theorem submodule_eq_lem_432 (L : LinearRecurrenceNs64) : matrixDef_200 k (0 : SchemesCurvesNs8 k K) = Submodule.span k {(1 : K)} := by
  apply le_antisymm
  · intro f hf
    rw [L.val_fld_2362 k K] at hf
    obtain ⟨c, rfl⟩ := L.val_fld_4084 k K f fun P => by simpa using hf P
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using matrix_linear_mem_lem_2804 (F := K) L.val_fld_2362 L.val_fld_270 (1 : k)

theorem finrank_eq_lem_6 (L : LinearRecurrenceNs64) : finrank k (matrixDef_200 k (0 : SchemesCurvesNs8 k K)) = 1 := by
  rw [submodule_eq_lem_432 L]
  exact finrank_span_singleton one_ne_zero

end MatrixLinearNs876

open MatrixLinearNs876 in
theorem artin_galois_eq_lem_1318 : IsMatrixLinearEqPred1602 := by
  intro L k K _ _ _ _ X w hg
  have hK : X.K.deg_ne_lem = 2 * (genus k K : ℤ) - 2 := L.val_fld_2456 k K X
  refine ⟨?_, ?_, ?_⟩
  · exact L.val_fld_3990 k K _
  · rintro rfl
    have h := L.val_fld_1850 k K X X.K
    rw [sub_self, finrank_eq_lem_6 L, hK] at h
    have h1 : finrank k (matrixDef_200 k X.K) = genus k K := by omega
    unfold Frame.R
    have e : ((1 : ℕ) : ℤ) • X.K + 0 = X.K := by
      ext P
      simp
    rw [e]
    exact h1
  · intro hw
    have IsPolyCoeffNatDegLePred6 : ((w : ℤ) • X.K + 0).deg_ne_lem = w * (2 * (genus k K : ℤ) - 2) := by
      rw [add_zero, SchemesCurvesNs8.matrix_linear_le_lem_708, hK]
    have hlt : 2 * (genus k K : ℤ) - 2 < ((w : ℤ) • X.K + 0).deg_ne_lem := by
      rw [IsPolyCoeffNatDegLePred6]
      have hg' : (2 : ℤ) ≤ genus k K := by exact_mod_cast hg
      have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    have h := L.val_fld_3828 k K _ hlt
    rw [IsPolyCoeffNatDegLePred6] at h
    unfold Frame.R
    have e : ((dim (genus k K) w : ℕ) : ℤ) = (2 * w - 1) * (genus k K - 1) := by
      unfold dim
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * w), Nat.cast_sub (by omega : 1 ≤ genus k K)]
      ring
    have : (finrank k (matrixDef_200 k ((w : ℤ) • X.K + 0)) : ℤ) = (dim (genus k K) w : ℕ) := by
      rw [h, e]
      ring
    exact_mod_cast this

end Arithmetic2.Parshin.CoreArithmeticNs48
