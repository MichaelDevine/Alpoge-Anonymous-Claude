module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Submodule.SubmoduleZmodPrime8
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413)

namespace AuxNs5755

theorem aux_eq_lem_8815 {L : Type} [aux_sym_7861 L] {x y : aux_sym_6440 L} (h : aux_sym_7087 x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end AuxNs5755

theorem aux_lem_4005 : AuxNs5755 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk aux_sym_10934 h
  obtain ⟨o₁, aux_sym_6252, -, h_step_6862, h_step_9302⟩ := S.aux_le_lem_3198 (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, aux_sym_4422, -, h_step_24966, -⟩ := S.aux_le_lem_3198 (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_decl_292 (aux_sym_253 i : aux_sym_7019 p m) j) = S.G (aux_sym_9676 U) (m + 1) j (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) :=
    fun j hj => (S.aux_eq_lem_9022 (aux_lem_21026 _ _)).trans (S.aux_eq_lem_15536 ok.pf aux_lem_29658 hj)
  have h_step_19418 : ∀ j ≤ m + 1, aux_sym_1256.AuxNs6681 {aux_sym_6593 p m ι i} (S.G (aux_sym_9676 U) (m + 1) j (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m))) := by
    intro j hj
    have := ((S.aux_sym_10068 ok.pf hj).eqv.aux_sym_35 (aux_lem_19671 (ι := ι) (l := i))).on aux_lem_10693.ge
    simpa [aux_sym_1256.aux_sym_788.aux_sym_7508, aux_sym_1256.aux_sym_788.aux_decl_51] using this
  have top : S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (aux_sym_253 i : aux_sym_7019 p m)) = S.G (aux_sym_9676 U) (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) :=
    (congrArg _ (aux_eq_lem_2083 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : AuxNs5727 W.M := ⟨_, o₁, aux_sym_6252⟩
  let n₂ : AuxNs5727 W.M := ⟨_, o₂, aux_sym_4422⟩
  obtain ⟨x₁, y₁⟩ := aux_sym_10934 n₁ (h_step_19418 _ le_rfl) h_step_6862
  obtain ⟨x₂, y₂⟩ := aux_sym_10934 n₂ (h_step_19418 _ hk) h_step_24966
  have base : aux_sym_7087 (x ⊞₂ S.G (aux_sym_9676 U) (m + 1) k (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) ⊞₂ S.G (aux_sym_9676 U) (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 i)))
      (y ⊞₂ S.G (aux_sym_9676 U) (m + 1) k (aux_sym_4243 ι (aux_sym_253 i : aux_sym_7019 p m)) ⊞₂ S.G (aux_sym_9676 U) (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 i))) 0 := by
    rw [h]
    exact aux_sym_7087.aux_sym_169 _ le_rfl
  have aux_sym_6609 := aux_sym_7087.aux_lem_114 aux_sym_6252 (aux_sym_6252.aux_lem_29127 x₁ (h_step_9302 k hk)) (aux_sym_6252.aux_lem_29127 y₁ (h_step_9302 k hk)) base
  exact AuxNs5755.aux_eq_lem_8815 (aux_sym_6609.aux_lem_114 aux_sym_4422 x₂ y₂)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
