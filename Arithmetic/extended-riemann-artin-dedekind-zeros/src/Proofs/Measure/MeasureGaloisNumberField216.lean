module
public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.ZMod.ZmodCardInjective2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs1752
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_16860 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
    (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 fun ω => (Ê ω, H ω)) :
    AuxNs2909 (fun ω => zmodDef_268 (E.w.aux_decl_33 1) E.top (E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H ω)) ∧
      ∀ ω, E.w.algHomDef_175 1 (fun ω => zmodDef_268 (E.w.aux_decl_33 1) E.top
          (E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H ω)) ω =
        E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H ω := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hm : E.P ^ r * E.auxDef_6353 r = E.top := by
    simp only [AuxNs3964.auxDef_6353, AuxNs3964.top, ← pow_add, Nat.add_sub_cancel' hr]
  have hrep : ∀ ω j, (E.w.aux_decl_33 1).repr (aux_sym_1850 (E.w.aux_decl_33 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (H ω)) j =
      (((Ê ω j).val + E.P ^ r * (H ω j).val : ℕ) : ℤ) := by
    intro ω j
    rw [map_add, Finsupp.add_apply, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, aux_eq_lem_9834, aux_eq_lem_9834]
    push_cast
    simp [nsmul_eq_mul]
  have h_step_2030 : ∀ ω, zmodDef_268 (E.w.aux_decl_33 1) E.top (aux_sym_1850 (E.w.aux_decl_33 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (H ω)) =
      AuxNs1938.zmodDef_87 (E.P ^ r) (E.auxDef_6353 r) E.top hm (Ê ω, H ω) := by
    intro ω
    funext j
    rw [AuxNs1938.zmod_eq_lem_221]
    simp only [zmodDef_268, hrep ω j, Int.cast_natCast]
  refine ⟨?_, fun ω => ?_⟩
  · have hU := aux_sym_1069.aux_lem_17925 h (AuxNs1938.zmodDef_87 (E.P ^ r) (E.auxDef_6353 r) E.top hm)
    convert hU using 1
    funext ω
    exact h_step_2030 ω
  · show aux_sym_1850 (E.w.aux_decl_33 1) (zmodDef_268 (E.w.aux_decl_33 1) E.top (aux_sym_1850 (E.w.aux_decl_33 1) (Ê ω) +
        ((E.P ^ r : ℕ) : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (H ω))) =
      aux_sym_1850 (E.w.aux_decl_33 1) (Ê ω) + ((E.P ^ r : ℕ) : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (H ω)
    apply (E.w.aux_decl_33 1).repr.injective
    ext j
    rw [aux_eq_lem_9834]
    simp only [zmodDef_268]
    rw [hrep ω j, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have h1 := ZMod.val_lt (Ê ω j)
    have h2 := ZMod.val_lt (H ω j)
    rw [← hm]
    calc (Ê ω j).val + E.P ^ r * (H ω j).val < E.P ^ r + E.P ^ r * (H ω j).val := Nat.add_lt_add_right h1 _
      _ = E.P ^ r * ((H ω j).val + 1) := by ring
      _ ≤ E.P ^ r * E.auxDef_6353 r := Nat.mul_le_mul_left _ h2

end aux_sym_10207.AuxNs1752

end
