module
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Measure.MeasureGaloisNumberField309
public import Proofs.Galois.GaloisNumberFieldAlgHom34
public import Proofs.NumberField.NumberFieldFinsetSumDefs

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs6046
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) {sc : AuxStruct286} (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def aux_sym_6969 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.aux_sym_10933 k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 => (J (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y (G.X h_step_11866.1)

def finsetDef_81 (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  aux_sym_4518 (Finset.range G.n ×ˢ Finset.univ) fun h_step_11866 =>
    (J (G.n - h_step_11866.1) h_step_11866.1 h_step_11866.2).Y fun o => zmodDef_268 (w.aux_decl_33 1) (G.M h_step_11866.1) (G.aux_sym_7269 h_step_11866.1 o)

structure AuxNs1035 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (p₀ : aux_sym_360 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  aux_sym_7415 : w.AuxNs3444 c sc g
  fld_14 : p₀.1.P = G.q₀
  fld_2202 : ∀ k < G.n, p₀.1.ι (algHomDef_267 G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  fld_2985 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  aux_sym_9024 : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  fld_2973 : sc.T ^ c ≤ (G.u : ℝ)
  fld_1346 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  aux_sym_1041 : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.aux_sym_447 : ℝ) ≤ sc.τ / 8
  aux_sym_7128 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.aux_sym_447 : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) ≤ sc.T
  fld_2091 : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  fld_2645 : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  fld_5 : 1 ≤ G₀
  log_fld_12 : Real.log (G₀ / e₀) ≤ sc.T
  fld_440 : 50 * w.aux_sym_9065 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  card_fld_8 : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  card_fld_4 : (50 * w.aux_sym_9065 * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end aux_sym_9833.Field.AuxNs6046
