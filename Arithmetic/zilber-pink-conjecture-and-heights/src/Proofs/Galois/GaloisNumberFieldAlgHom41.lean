module
public import Proofs.Galois.GaloisNumberFieldAlgHom44
import Proofs.Measure.MeasureFinsetCard2
import Proofs.NumberField.NumberFieldZmodFinsuppEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace aux_sym_9833.Field.AuxNs6046.GaloisNumberFieldNs36
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_lem_5798 {Γ₁ Γ₂ h_step_42516 h_step_13683 : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype h_step_42516] [Fintype h_step_13683]
    [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup h_step_42516] [AddCommGroup h_step_13683] {N : ℕ}
    (A : aux_sym_1797 → Γ₁) (B : aux_sym_1797 → Γ₂) (C : aux_sym_1797 → h_step_42516) (aux_sym_491 : ℕ → aux_sym_1797 → h_step_42516) (aux_sym_1100 : ℕ → aux_sym_1797 → h_step_13683)
    (h : AuxNs2909 fun ω => (A ω, B ω, C ω, fun i : Fin N => (aux_sym_491 i ω, aux_sym_1100 i ω))) (j : ℕ) (hj : j < N) :
    AuxNs2909 fun ω => (A ω, B ω, aux_sym_491 j ω, fun i : Fin 0 => (aux_sym_491 i ω, aux_sym_1100 i ω)) := by
  let f := AddMonoidHom.mk' (fun x : Γ₁ × Γ₂ × h_step_42516 × (Fin N → h_step_42516 × h_step_13683) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) : Γ₁ × Γ₂ × h_step_42516 × (Fin 0 → h_step_42516 × h_step_13683)))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (aux_lem_30302 f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

end aux_sym_9833.Field.AuxNs6046.GaloisNumberFieldNs36

namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_lem_830 (j : ℕ) (hj : j < G.N) :
    AuxNs2909 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.aux_sym_491 j ω, fun i : Fin 0 => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω)) :=
  GaloisNumberFieldNs36.aux_lem_5798 _ G.Z G.R G.aux_sym_491 G.aux_sym_1100 G.aux_sym_4795 j hj

def aux_decl_747 (j : ℕ) (hj : j < G.N) : AuxNs6046 b c where
  q₀ := G.q₀
  e := G.e
  n := G.n
  N := 0
  B₀ := G.B₀
  R' := G.R'
  h_step_7268 := G.h_step_7268
  h_step_50835 := G.h_step_50835
  π := G.π
  aux_sym_2665 := G.aux_sym_2665
  law := G.law
  aux_sym_5529 := G.aux_sym_5529
  fld_2980 := G.fld_2980
  aux_sym_7599 := G.aux_sym_7599
  le_u := G.le_u
  fld_2301 := G.fld_2301
  fld_2047 := G.fld_2047
  X := G.X
  Z := G.Z
  R := G.aux_sym_491 j
  aux_sym_491 := G.aux_sym_491
  aux_sym_1100 := G.aux_sym_1100
  aux_sym_4795 := G.aux_lem_830 j hj

theorem aux_lem_26877 {k : ℕ} (hk : k < G.n) : AuxNs2909 (G.X k) :=
  NumberFieldZmodNs3.aux_lem_26675 G hk

end aux_sym_9833.Field.AuxNs6046

namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs1035.aux_decl_747 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065} {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503}
    {p₀ : aux_sym_360 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (j : ℕ) (hj : j < G.N) :
    (G.aux_decl_747 j hj).AuxNs1035 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ :=
  ⟨h.aux_sym_7415, h.fld_14, h.fld_2202, h.fld_2985, h.aux_sym_9024, h.card_le, h.fld_2973, h.fld_1346, h.aux_sym_1041, h.aux_sym_7128, h.size_le, h.fld_2091,
    h.share, h.fld_2645, h.fld_5, h.log_fld_12, h.fld_440, h.card_fld_8, h.card_fld_4⟩

end aux_sym_9833.Field.AuxNs6046
