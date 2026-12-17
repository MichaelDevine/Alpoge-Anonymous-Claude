module

public import Proofs.WittVector.WittPrimeFilter3
public import Proofs.Submodule.SubmoduleFilterFinsetEq
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Submodule.SubmoduleZmodPrime5

@[expose] public section

open Filter
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs846

variable {p m : ℕ}

theorem aux_lem_1251 {s : aux_sym_2902 p m} {i a : ℕ} (hs : auxDef_2442 s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (aux_sym_253 a) = aux_sym_253 a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem aux_eq_lem_7398 {s : aux_sym_2902 p m} {i a : ℕ} (hs : auxDef_2442 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    aux_sym_192 s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [aux_eq_lem_875, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (aux_sym_253 _) = aux_sym_253 l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ}

theorem aux_eq_lem_9609 (X : AuxNs2134 m Ω κ) {s : aux_sym_2902 p m} {i a : ℕ} (hs : auxDef_2442 s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.auxDef_9838 s (X.aux_sym_1545 a) = X.aux_sym_1545 a := by
  refine AuxNs5727.ext ?_ ?_
  · change X.act.aux_sym_4638 s (X.aux_sym_1545 a).up = (X.aux_sym_1545 a).up
    rw [X.aux_eq_lem_13061, X.aux_sym_2144 s _ (.inl (Submodule.fg_span_singleton _)), aux_sym_251, aux_eq_lem_332, Set.image_singleton,
      aux_lem_1251 hs ha0 hai]
  · change X.act.aux_sym_4638 s (X.aux_sym_1545 a).aux_sym_9054 = (X.aux_sym_1545 a).aux_sym_9054
    rw [X.aux_eq_lem_3632, X.aux_sym_2144 s _ (.inr (SubmoduleFilterNs.aux_lem_3249 a)), aux_eq_lem_7398 hs ha0 hai]

end AuxNs846

open AuxNs846 in
theorem aux_lem_16565 : AuxNs846 := by
  intro h_step_10567 p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y =
      auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y := fun D => by
    rw [smul_smul, X.aux_eq_lem_7418, aux_eq_lem_9609 X hs ha0 hai, mul_smul, hy]
  have hT' : eventuallyFilterDef_6 p (fun D => auxDef_4375 ((X.aux_sym_1545 a).tor p D (auxDef_10369 D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((h_step_10567 p Ω _).2.1 _ _ hT hT').symm

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
