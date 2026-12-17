module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Submodule.SubmoduleLinearMapIdealEq2
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasureZmodPrime104
public import Proofs.Measure.MeasureSubmodulePrime2
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs5817

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem finsupp_lem_71 {N : aux_sym_10453 p m} (h : AuxNs6004 1 0 N) : AuxNs5223 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using SubmoduleLinearMapNs7.finsupp_lem_19 (N' := ⊥) le bot_le 1
  · have line : aux_sym_251 (aux_sym_253 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ aux_sym_251 (aux_sym_253 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (SubmoduleLinearMapNs7.aux_lem_27577 (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact SubmoduleLinearMapNs7.finsupp_lem_19 inf_le_left le_rfl 1

theorem aux_lem_20718 {x : Ω.F} (hx : X.Over {N | AuxNs6004 1 0 N} x) : (X.aux_sym_1545 0).AuxNs5301 x := by
  have aux_sym_10934 := hx Ω (AuxStruct26.Hom.aux_decl_6 Ω.toAuxStruct26) (aux_sym_3844.AuxNs2400.aux_decl_6 Ω) (X.aux_sym_1545 0) fun N hN =>
    X.aux_lem_28082 hN.aux_sym_2611 (finsupp_lem_71 hN)
  have aux_sym_1626 : aux_sym_2222 (aux_sym_3844.AuxNs2400.aux_decl_6 Ω) x = x := aux_sym_6440.ext rfl
  rwa [aux_sym_1626] at aux_sym_10934

theorem aux_lem_21999 (k : ℕ) : (X.aux_sym_1545 0).AuxNs5301 (X.ζ (aux_decl_292 (aux_sym_253 0) k)) := by
  have aux_sym_5556 := SubmoduleLinearMapNs7.finsupp_lem_19 (p := p) (m := m) (N := ⊥) bot_le (SubmoduleLinearMapNs7.aux_le_lem_8723 (aux_sym_253 0) k) 1
  rw [bot_sup_eq] at aux_sym_5556
  exact X.aux_lem_28082 (.inl (aux_lem_21026 _ _)) aux_sym_5556

end AuxNs5817

open AuxNs5817 in
theorem aux_lem_10283 : AuxNs5817 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : aux_sym_6440.aux_sym_9799 (X.ζ (aux_sym_251 (aux_sym_253 0))) (X.aux_sym_1545 0).aux_sym_9054 := X.aux_eq_lem_13061 0 ▸ (X.aux_sym_1545 0).aux_sym_2786
  have aux_sym_4535 := (X.aux_sym_1545 0).aux_sym_2786.aux_lem_29127 (aux_lem_20718 hx) (aux_lem_21999 k)
  have aux_sym_8226 := (X.aux_sym_1545 0).aux_sym_2786.aux_lem_29127 (aux_lem_20718 hy) (aux_lem_21999 k)
  rw [X.aux_eq_lem_13061 0] at aux_sym_4535 aux_sym_8226
  have aux_sym_3679 := h.aux_lem_114 hz aux_sym_4535 aux_sym_8226
  have sup : (⊥ : aux_sym_10453 p m) ⊔ aux_decl_292 (aux_sym_1256.aux_sym_53 1 0) k = aux_decl_292 (aux_sym_253 0) k := bot_sup_eq _
  rw [← sup] at aux_sym_3679
  have h_step_51741 := AuxNs2134.aux_lem_6169 (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy aux_sym_3679
  simpa [X.aux_sym_8186.bot, aux_sym_4274] using h_step_51741

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
