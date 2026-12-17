import Proofs.Topology.ZmodEventuallyFilter2
import Proofs.Submodule.SubmoduleNnrealFinsetEq

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1880
open aux_sym_1256

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem aux_lem_7899 (ok : AuxNs149 p (aux_sym_9676 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    AuxNs3846 (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m))) ∧
      AuxNs6681 {aux_sym_6593 p m ι l} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m))) := by
  have e : aux_sym_251 (aux_sym_253 l : aux_sym_7019 p m) = AuxNs4096.aux_decl_292 (aux_sym_253 l) (m + 1) := by simp [aux_sym_251, AuxNs4096.aux_decl_292]
  have aux_sym_2841 := S.aux_sym_10068 ok.pf (le_refl (m + 1))
  rw [e, S.aux_eq_lem_9022 (aux_lem_21026 _ _), S.aux_eq_lem_15536 ok.pf aux_lem_29658 le_rfl]
  exact ⟨aux_sym_2841.aux_sym_3123 _ aux_lem_19671,
    (aux_sym_2841.eqv.aux_sym_35 (aux_lem_19671 (ι := ι) (l := l))).aux_sym_7447 (of_finset_lem_47 (Finset.mem_singleton_self _))⟩

theorem aux_lem_763 (hU : IsOpen U) (hI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : AuxNs3846 (S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l)) ∧
      AuxNs6681 {aux_sym_6593 p m ι l} (S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l)) :=
  ⟨(S.aux_exists_lem_338 ok (.inr (aux_lem_33376 1 l))).1, (aux_sym_948 p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem of_finset_lem_360 {I I' : Finset aux_sym_247} (hd : Disjoint I I') (N : AuxNs5727 W.M) (hu : AuxNs6681 I N.up)
    (hd' : AuxNs6681 I N.aux_sym_9054) {z : W.M.F} (hz : AuxNs3846 z) (on : AuxNs6681 I' z) : aux_sym_6440.AuxNs5301 N.up N.aux_sym_9054 z := by
  rw [N.aux_sym_2786.aux_sym_6701, eq_zero_of_finset_lem_24 hd.symm hz on hu, eq_zero_of_finset_lem_24 hd.symm hz on hd', add_zero]

end AuxNs1880

open aux_sym_1256 AuxNs1880 in
theorem aux_lem_27668 : AuxNs1880 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({aux_sym_6593 p m ι 1} : Finset aux_sym_247) {aux_sym_6593 p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := aux_lem_7899 S ok m ι 1
  have aux_sym_2926 := aux_lem_763 S hU hI ok m ι 1
  have h_step_13529 := aux_lem_7899 S ok o ι 0
  have aux_sym_6964 := aux_lem_763 S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.aux_sym_2786, N.aux_sym_2786]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.aux_sym_2786.aux_sym_5519, N'.aux_sym_2786.aux_lem_6816⟩
    · exact ⟨of_finset_lem_360 ne.symm N' h_step_13529.2 aux_sym_6964.2 bu.1 bu.2, of_finset_lem_360 ne.symm N' h_step_13529.2 aux_sym_6964.2 aux_sym_2926.1 aux_sym_2926.2⟩
    · exact ⟨of_finset_lem_360 ne N bu.2 aux_sym_2926.2 h_step_13529.1 h_step_13529.2, of_finset_lem_360 ne N bu.2 aux_sym_2926.2 aux_sym_6964.1 aux_sym_6964.2⟩
    · exact ⟨N.aux_sym_2786.aux_sym_5519, N.aux_sym_2786.aux_lem_6816⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129
