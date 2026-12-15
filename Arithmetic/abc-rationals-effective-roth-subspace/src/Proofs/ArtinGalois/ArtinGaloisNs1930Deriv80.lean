import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ}

def derivDef_80 (P : (𝓞 K)[X][X]) : (𝓞 K)[X][X] := P.sum fun j p => monomial j (derivative p)

def derivDef_42 (M : ArtinGaloisNs80 K δ Λ) (e c k : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  (e : (𝓞 K)[X][X]) * C M.R * (C M.Δ * derivDef_80 A - derivDef_80 M.g * M.B * derivative A -
    ((k + 1 : ℕ) : (𝓞 K)[X][X]) * C (derivative M.Δ) * A) + (c : (𝓞 K)[X][X]) * C
        (derivative M.R) * C M.Δ * A

def artinGaloisDef_312 (M : ArtinGaloisNs80 K δ Λ) (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) : (𝓞 K)[X][X] :=
  (l.foldl (fun q p => (derivDef_42 M p.1 p.2 q.2 q.1, q.2 + 1)) (A, k)).1

def artinGaloisDef_1128 (M : ArtinGaloisNs80 K δ Λ) (N m : ℕ) (A : (𝓞 K)[X][X]) : (𝓞 K)[X][X] :=
  artinGaloisDef_312 M ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)) A 0

end ExplicitBounds.ArtinGaloisNs1930
