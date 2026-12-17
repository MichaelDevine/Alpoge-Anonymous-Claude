module
public import Proofs.NumberField.NumberFieldDerivationMatrix
import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs5360
open aux_sym_4157 NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
  aux_sym_5167.V.aux_sym_956 AuxNs4790

variable {k : Type} [Field k] [NumberField k] {V : AuxNs4790 k} {q s : ℕ}

omit [NumberField k] in
theorem aux_ne_zero_lem_90 {D : V.AuxNs84} {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1)
    (hf : D.auxDef_9563 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

theorem aux_mem_lem_1119 {A : V.AuxNs84} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.auxDef_3255 m σ) (𝒜 : V.AuxStruct20 q s) {i : Fin (q + 1)} {a : V.K}
    (ha : A.auxDef_9563 (𝒜.U i) a) (O : ValuationSubring V.K)
    (hO : AuxNs711 O (𝒜.t i)) (l : Fin (V.dim + 1)) : σ l * a ^ m ∈ O := by
  refine hO.aux_mem_lem_2063 (((𝒜.aux_sym_9165 i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.aux_ne_zero_lem_859 x
  have hsplit : σ l * a ^ m = σ l * A.eqn x ^ m * (a / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (aux_sym_5398 x).mul_mem (hA.2.2.1 l x) ((aux_sym_5398 x).pow_mem (ha x hx).2.1 m)

theorem aux_lem_10897 {A : V.AuxNs84} {m : ℕ} {σ : Fin (V.dim + 1) → V.K}
    (hA : A.auxDef_3255 m σ) : AlgebraicIndependent ℚ fun l : Fin V.dim => σ l.succ / σ 0 := by
  exact hA.2.2.2.restrictScalars (algebraMap ℚ k).injective

end aux_sym_5167.AuxNs416.AuxNs5360
