module
public import Proofs.Polynomial.PolyMatrixIdealNeZero

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

def auxDef_5548 (c : AuxStruct209 M) : AuxStruct209 R where
  step a := Z.auxDef_10034 (c.step a)
  fin := by
    have : (Set.range fun a => Z.auxDef_10034 (c.step a)) = Z.auxDef_10034 '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.aux_le_lem_5633 (c.deg a)).1
  anti _ _ h := Z.aux_le_lem_1163 (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.aux_eq_lem_1563, Z.aux_sym_8649]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.aux_eq_lem_1563, Z.aux_eq_lem_8812]⟩

def aux_sym_6016 (c : AuxStruct209 M) (p : aux_sym_7243 P × aux_sym_7243 P) : R.F := (Z.auxDef_5548 c).aux_sym_347 p

def aux_sym_3935 (𝔟 : AuxNs4727 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) : R.Sub (Fin q) :=
  ⨆ e, (Z.auxDef_9907 𝔟 e).map (matrixDef_76 (aux_sym_439 x) q e)

def aux_sym_61 (𝔟 : AuxNs4727 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) : ℝ := q * 𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (Z.aux_sym_3935 𝔟 x q)

def aux_sym_83 (c : AuxStruct209 M) (x : OnePoint (aux_sym_7243 P)) (q : ℕ) : ℝ := ∫ a, Z.aux_sym_61 (c.step a) x q

end aux_sym_5890

end aux_sym_9833.Field
