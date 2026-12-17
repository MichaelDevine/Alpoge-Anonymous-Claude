import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def aux_decl_803 (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def auxDef_3067 (M : AuxNs400 K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * aux_decl_803 A - aux_decl_803 M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C
        (derivative M.R) * C M.Δ * A

def listDef_19 (M : AuxNs400 K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (auxDef_3067 M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def listDef_69 (M : AuxNs400 K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  listDef_19 M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end aux_sym_4781.AuxNs4211
