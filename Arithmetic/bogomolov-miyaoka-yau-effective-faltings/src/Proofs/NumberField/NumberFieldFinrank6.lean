module
public import Proofs.NumberField.NumberFieldMvpolyPoly48

@[expose] public section

namespace aux_sym_5167.V.aux_sym_388.AuxNs3439

open aux_sym_4157 NumberField Height Module aux_sym_5167.V.aux_sym_7037

def auxDef_10526 (d b : ℕ) : ℕ := 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d

def aux_decl_968 (G : ℕ → ℕ) : ℕ → ℕ := aux_sym_1727 (aux_sym_1727^[3] G)

def auxDef_570 (G : ℕ → ℕ) : ℕ → ℕ := (aux_decl_968 G)^[99]

def auxDef_2557 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := d * (E g * B + E (g + d) * (1 + Δ))

def aux_decl_530 (E : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := (auxDef_10526 d (auxDef_2557 E g d Δ B) + 1) ^ (g + 1)

def aux_sym_6235 (G : ℕ → ℕ) (g d Δ B : ℕ) : ℕ := aux_decl_530 (auxDef_570 G) g d Δ B

def numberFieldFinrankDef_4 (E : ℕ → ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : AuxNs6103.aux_sym_280 P m 0 f),
    auxDef_4018 g P T → auxDef_12278 g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, AuxNs6360 g P.x (f i / f 0)) → ∀ (d Δ B : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      |(discr F : ℝ)| ≤ Δ →
      {y : Fin (P.M + 1) → F | AuxNs3351 P.x y ∧ ¬ aux_sym_6190 (E g) (y ∘ T) ∧ P.logSumDef_13 y ≤ B}.Finite ∧
      {y : Fin (P.M + 1) → F | AuxNs3351 P.x y ∧ ¬ aux_sym_6190 (E g) (y ∘ T) ∧ P.logSumDef_13 y ≤ B}.ncard ≤
        K g d Δ B

end aux_sym_5167.V.aux_sym_388.AuxNs3439
