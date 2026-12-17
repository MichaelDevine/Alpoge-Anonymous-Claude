module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureZmodPrime104
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Submodule.SubmoduleZmodPrime5
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253)

namespace AuxNs5275

variable {p : ℕ} {m : ℕ} {s : aux_sym_2902 p m} {i : ℕ}

theorem aux_lem_28597 (hs : auxDef_2442 s i) (l : ℕ) : aux_sym_1256.aux_sym_53 s l = aux_sym_1256.aux_sym_53 1 (Equiv.swap 0 i l) := by
  simp only [aux_sym_1256.aux_sym_53, hs l]
  rfl

theorem aux_eq_lem_2447 (hs : auxDef_2442 s i) : s.1 (aux_sym_253 0) = aux_sym_253 i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem aux_eq_lem_16416 (hs : auxDef_2442 s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (aux_lem_28597 hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [aux_lem_28597 hs, Equiv.swap_apply_self]

theorem of_prime_lem_123 [Fact p.Prime] (hs : auxDef_2442 s i) {N : aux_sym_10453 p m} (h : AuxNs6004 1 0 N) : AuxNs6004 1 i (aux_sym_192 s N) := by
  have aux_sym_864 := h.aux_sym_192 s
  rw [mul_one] at aux_sym_864
  unfold AuxNs6004 at aux_sym_864 ⊢
  rw [aux_eq_lem_16416 hs, aux_lem_28597 hs, Equiv.swap_apply_left] at aux_sym_864
  exact aux_sym_864

variable [Fact p.Prime] {Ω : aux_sym_3844.{0} (aux_sym_7932 p)} {κ : ℝ} {X : AuxNs2134 m Ω κ}

theorem aux_eq_lem_3574 (g : aux_sym_2902 p m) {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Φ : Ω.toAuxStruct26.Hom M.toAuxStruct26} (h : aux_sym_3844.AuxNs2400 Φ) (x : Ω.F) :
    aux_sym_2222 h (X.a g • x) = aux_sym_2222 ((X.act.aux_lem_29522 g).comp h) x :=
  aux_sym_6440.ext (funext fun _ => rfl)

theorem aux_lem_6430 (hs : auxDef_2442 s i) {y : Ω.F} (hy : X.Over {N | AuxNs6004 1 0 N} y) :
    X.Over {N | AuxNs6004 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [aux_eq_lem_3574]
  refine hy M _ _ n fun N hN => ?_
  rw [← aux_eq_lem_3574, X.aux_eq_lem_3935 s (AuxNs6004.aux_sym_2611 hN)]
  exact hn _ (of_prime_lem_123 hs hN)

end AuxNs5275

open AuxNs5275 in
theorem aux_lem_12129 : AuxNs5275 := by
  intro p _ m Ω κ X Λ s i v j hs aux_sym_10642 h_step_41242 aux_sym_6589 hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j aux_sym_10642 h_step_41242 aux_sym_6589 hj hs
  refine ⟨fix ▸ aux_lem_6430 hs (Λ.aux_sym_1635 v j aux_sym_10642 aux_sym_6589 hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.aux_sym_4634 v j aux_sym_10642 aux_sym_6589 hj)
  simp only [AuxNs723.aux_sym_7451] at law
  rwa [fix, X.aux_eq_lem_3935 s (.inl (aux_lem_21026 (aux_sym_253 0) (m + 1 - j))),
    X.aux_eq_lem_3935 s (.inl (Submodule.fg_span_singleton (aux_sym_253 0 : aux_sym_7019 p m))), aux_eq_lem_5195, aux_eq_lem_332, Set.image_singleton,
    aux_eq_lem_2447 hs] at law

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
