import Proofs.General.AuxDefs36

namespace aux_sym_5167.AuxNs2369.aux_sym_126
open CategoryTheory AlgebraicGeometry AuxNs409 AuxStruct314 Filter

namespace AuxNs2287
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem aux_decl_448 (h : AuxNs5534 y f) (h' : AuxNs5534 y g) : AuxNs5534 y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem mul (h : AuxNs5534 y f) (h' : AuxNs5534 y g) : AuxNs5534 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

end AuxNs2287
open AuxNs2287

theorem AuxNs2287 : auxDef_3496 := by
  intro b Φ
  have l := b.fld_1671 Φ.X
  have co : auxDef_7880 Φ.f := fun y => by
    obtain ⟨U, h, a, m, -, u⟩ := Φ.aux_sym_4716 y
    filter_upwards [U.1.2.mem_nhds m, (l.1 _).2.1.mem_nhds (u y m)] with z hz e
    have := aux_decl_448 (u z hz) e
    rwa [div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 (u y m).1).1] at this
  refine ⟨co, fun y => ?_, fun y => ?_⟩
  · filter_upwards [co y, (b.fld_2580 Φ.toAuxStruct314 y).2.1] with z e e'
    have := aux_decl_448 e' e
    rwa [div_div_div_comm] at this
  obtain ⟨U, h, a, m, k, u⟩ := Φ.aux_sym_4716 y
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 (u y m).1
  obtain ⟨r, r'⟩ := l.2.2 U h a y m
  refine ⟨?_, ?_⟩
  · have := mul_mem r (u y m).2.2
    rwa [← div_eq_mul_inv, div_div_cancel₀ n] at this
  · have s : y ∈ Set.range Φ.z ↔ y ∉ Φ.X.basicOpen a := by
      rw [← Φ.z.isClosedEmbedding.isClosed_range.closure_eq, ← Φ.z.support_ker, SetLike.mem_coe,
        Scheme.IdealSheafData.mem_support_iff_of_mem m, k, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
      rfl
    rw [s, not_not, ← r']
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := mul (u y m) e
      rwa [div_mul_cancel₀ _ n'] at this
    · have := aux_decl_448 e (u y m)
      rwa [div_div_cancel₀ n] at this

end aux_sym_5167.AuxNs2369.aux_sym_126
