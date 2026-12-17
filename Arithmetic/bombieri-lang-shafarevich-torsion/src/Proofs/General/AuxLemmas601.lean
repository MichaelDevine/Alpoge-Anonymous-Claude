module
public import Proofs.WittVector.WittGaloisNumberField
public import Proofs.Galois.GaloisNumberFieldMvpoly3

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.AuxNs239
open aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472

def auxDef_4750 (size : ℕ → ℕ) : Prop :=
  ∀ (aux_sym_10288 : ℕ → ℕ) (aux_sym_7575 : ℕ → ℕ → ℕ), AuxNs3934 aux_sym_10288 aux_sym_7575 → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, aux_sym_10288 (size b) ≤ G b) →
    numberFieldSumDef_15 d G fun b m => 2 * auxDef_7485 size aux_sym_7575 b m

theorem aux_lem_30701 {aux_sym_10288 size G : ℕ → ℕ} {aux_sym_7575 : ℕ → ℕ → ℕ} (hV : AuxNs3934 aux_sym_10288 aux_sym_7575) (hF : auxDef_4750 size)
    (hS : AuxNs1150) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, aux_sym_10288 (size b) ≤ G b)
    (hD : AuxNs3049 G) (aux_sym_5944 : numberFieldFinrankLogDef_69 G) (hH : numberFieldFinrankLogDef_93 G) (hA : galoisNumberFieldMatrixDef G) (hP : AuxNs4039)
    (hX : numberFieldAlgHomDef_10) (hM : auxDef_6122) (d n : ℕ) :
    aux_sym_4157.SharpInequalityAtInternal d (1 / (n + 1)) (auxDef_10187 G (fun b m => 2 * auxDef_7485 size aux_sym_7575 b m) d n) :=
  hS d G _ hG h₅ hD aux_sym_5944 hH hA (hF aux_sym_10288 aux_sym_7575 hV d G hk) hP hX hM n

end aux_sym_5167.aux_sym_10678.AuxNs239
