import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly102
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs96

open Module AuxNs6291

namespace FinrankSubmoduleNs7

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]

theorem submodule_eq_lem_58 (L : AuxNs2638) : aux_sym_2217 k (0 : AuxNs84 k K) = Submodule.span k {(1 : K)} := by
  apply le_antisymm
  · intro f hf
    rw [L.aux_sym_3971 k K] at hf
    obtain ⟨c, rfl⟩ := L.fld_1799 k K f fun P => by simpa using hf P
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using alg_hom_mem_lem_73 (F := K) L.aux_sym_3971 L.fld_124 (1 : k)

theorem finrank_eq_lem_5 (L : AuxNs2638) : finrank k (aux_sym_2217 k (0 : AuxNs84 k K)) = 1 := by
  rw [submodule_eq_lem_58 L]
  exact finrank_span_singleton one_ne_zero

end FinrankSubmoduleNs7

open FinrankSubmoduleNs7 in
theorem aux_lem_4427 : auxDef_11395 := by
  intro L k K _ _ _ _ X w hg
  have hK : X.K.aux_sym_377 = 2 * (aux_sym_2928 k K : ℤ) - 2 := L.fld_1093 k K X
  refine ⟨?_, ?_, ?_⟩
  · exact L.fld_1753 k K _
  · rintro rfl
    have h := L.aux_sym_3234 k K X X.K
    rw [sub_self, finrank_eq_lem_5 L, hK] at h
    have h1 : finrank k (aux_sym_2217 k X.K) = aux_sym_2928 k K := by omega
    unfold Frame.R
    have e : ((1 : ℕ) : ℤ) • X.K + 0 = X.K := by
      ext P
      simp
    rw [e]
    exact h1
  · intro hw
    have aux_sym_8921 : ((w : ℤ) • X.K + 0).aux_sym_377 = w * (2 * (aux_sym_2928 k K : ℤ) - 2) := by
      rw [add_zero, AuxNs84.aux_lem_9692, hK]
    have hlt : 2 * (aux_sym_2928 k K : ℤ) - 2 < ((w : ℤ) • X.K + 0).aux_sym_377 := by
      rw [aux_sym_8921]
      have hg' : (2 : ℤ) ≤ aux_sym_2928 k K := by exact_mod_cast hg
      have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    have h := L.fld_1690 k K _ hlt
    rw [aux_sym_8921] at h
    unfold Frame.R
    have e : ((dim (aux_sym_2928 k K) w : ℕ) : ℤ) = (2 * w - 1) * (aux_sym_2928 k K - 1) := by
      unfold dim
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * w), Nat.cast_sub (by omega : 1 ≤ aux_sym_2928 k K)]
      ring
    have : (finrank k (aux_sym_2217 k ((w : ℤ) • X.K + 0)) : ℤ) = (dim (aux_sym_2928 k K) w : ℕ) := by
      rw [h, e]
      ring
    exact_mod_cast this

end aux_sym_5167.AuxNs6225.AuxNs96
