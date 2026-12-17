module
public import Proofs.Galois.GaloisNumberFieldAlgHom37
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.Measure.MeasureLinIndepZmodEq3
public import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6897
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)

def auxDef_10612 (θ : h_step_39495) : aux_sym_8728 w.D (aux_sym_4014 (.inr aux_sym_7877.j)) :=
  open Classical in if h : ∃ o, aux_sym_7877.T₁ o = θ then aux_sym_7877.U (.inr aux_sym_7877.j) h.choose else 0

theorem aux_eq_lem_2224 (o : aux_sym_1797) : auxDef_10612 aux_sym_7877 (aux_sym_7877.T₁ o) = aux_sym_7877.U (.inr aux_sym_7877.j) o := by
  have h : ∃ o', aux_sym_7877.T₁ o' = aux_sym_7877.T₁ o := ⟨o, rfl⟩
  unfold auxDef_10612
  rw [dif_pos h]
  exact aux_sym_7877.fld_1194 aux_sym_7877.j _ _ h.choose_spec

def auxDef_9750 (v : ℤ) (θ : h_step_41925 × h_step_39495) : aux_sym_8728 w.D N :=
  zmodDef_268 (w.aux_decl_33 1) N ((v : 𝓞 L) * aux_sym_1850 (w.aux_decl_33 1) (auxDef_10612 aux_sym_7877 θ.2))

theorem aux_eq_lem_4888 (v : ℤ) : aux_sym_3073 aux_sym_7877 v = fun o => aux_sym_7877.X o + auxDef_9750 aux_sym_7877 v (aux_sym_7877.T₀ o, aux_sym_7877.T₁ o) := by
  funext o
  simp only [aux_sym_3073, AuxNs1686.auxDef_6287, auxDef_3892, auxDef_9750, AuxNs1686.algHomDef_175, aux_eq_lem_2224]

theorem aux_lem_10075 (v : ℤ) : AuxNs2909 (aux_sym_3073 aux_sym_7877 v) := by
  have h : AuxNs2909 (aux_sym_352 aux_sym_7877.X fun o => (aux_sym_7877.T₀ o, aux_sym_7877.T₁ o)) := aux_sym_7877.aux_sym_4795
  rw [aux_eq_lem_4888]
  exact (h.aux_lem_5600 (auxDef_9750 aux_sym_7877 v)).aux_decl_90

theorem aux_le_lem_6498 {D O : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (v : ℤ) {k : ℕ} (aux_sym_6589 : |v| ≤ (k : ℤ) + 2) (x : aux_sym_8728 D q) :
    finsetDef_86 b ((v : O) * aux_sym_1850 b x) ≤ (k + 2) * q := by
  unfold finsetDef_86
  refine Finset.sup_le fun i _ => ?_
  have hrep : b.repr ((v : O) * aux_sym_1850 b x) i = v * ((x i).val : ℤ) := by
    rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul, aux_sym_1850, b.repr_sum_self]
  rw [hrep, Int.natAbs_mul, Int.natAbs_natCast]
  have h0 : (v.natAbs : ℤ) ≤ k + 2 := by rw [Int.natCast_natAbs]; exact aux_sym_6589
  have h1 : v.natAbs ≤ k + 2 := by omega
  have h2 : (x i).val ≤ q := (ZMod.val_lt (x i)).le
  exact Nat.mul_le_mul h1 h2

theorem card_le_lem_367 (v : ℤ) {k : ℕ} (aux_sym_6589 : |v| ≤ (k : ℤ) + 2) :
    aux_sym_297 (fun o => w.algHomDef_175 1 (aux_sym_3073 aux_sym_7877 v) o ≠ w.algHomDef_175 1 aux_sym_7877.X o + (v : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤
      Fintype.card w.D * ((((k + 2) * aux_sym_4014 (.inr aux_sym_7877.j) : ℕ)) : ℝ) / N := by
  have h : AuxNs2909 (aux_sym_352 aux_sym_7877.X fun o => (aux_sym_7877.T₀ o, aux_sym_7877.T₁ o)) := aux_sym_7877.aux_sym_4795
  have hi : Indep aux_sym_7877.X fun o => (v : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o := by
    refine AuxNs325.aux_lem_22720 h.aux_lem_150 fun o o' h_step_49727 => ?_
    have h1 : aux_sym_7877.T₁ o = aux_sym_7877.T₁ o' := congrArg Prod.snd h_step_49727
    have h2 := aux_sym_7877.fld_1194 aux_sym_7877.j o o' h1
    simp only [AuxNs1686.algHomDef_175, h2]
  exact card_le_lem_85 (w.aux_decl_33 1) h.aux_decl_90 hi fun o => aux_le_lem_6498 (w.aux_decl_33 1) v aux_sym_6589 _

end aux_sym_9833.Field.AuxNs305.AuxNs6897
