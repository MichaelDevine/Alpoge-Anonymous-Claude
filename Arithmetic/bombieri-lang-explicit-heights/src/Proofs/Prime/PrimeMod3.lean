module
public import Proofs.WittVector.WittMvpolyFinrank

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem aux_lem_21226 (hN : ennrealDef_4 p) (hU : ennrealFinsuppDef p) (hL : AuxNs1757 p) : ennrealFinsuppDef_2 p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, aux_sym_8036, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, aux_sym_8036, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem aux_lem_32905 (hB : wittFinsetCoeffDef p) (hT : mvpolyRingHomEvalDef_12) (hTop : auxDef_13113 p)
    (hC : auxDef_2362 p K) (hH : AuxNs1111 p K) (hE : auxDef_6112 p K) (hLog : ringHomCoeffEvalDef p K)
    (aux_sym_5944 : wittSubmoduleRingHomDef p K) (hN : ennrealDef_4 p) (hU : ennrealFinsuppDef p) (hL : AuxNs1757 p)
    (h_step_2179 : auxDef_2119 p) (hK : finrankSubmoduleLinearMapDef_8 K) (hX : wittAlgHomCoeffDef p K) (hA : auxDef_6085 p K) :
    AuxNs2379 p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog aux_sym_5944 (h_step_2179 (aux_lem_21226 p hN hU hL)) hK hX

end aux_sym_5167.aux_sym_10678.AuxNs27
