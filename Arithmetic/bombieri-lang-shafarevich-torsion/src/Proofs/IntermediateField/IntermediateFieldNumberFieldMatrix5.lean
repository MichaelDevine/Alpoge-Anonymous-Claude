import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank11
import Proofs.MvPolynomial.MvpolyMatrixCard

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs NumberField IntermediateField

def AuxNs1056 {p g : ℕ} [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) (y : aux_sym_6119 (Fin g) 9 → aux_sym_4014) : Prop :=
  ∀ a b : aux_sym_6119 (Fin g) 9, ∃ b' t, aux_sym_6445.up b' = aux_sym_6445.up b + 3 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

def AuxNs234 {p g : ℕ} [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) (θ : aux_sym_1701.aux_sym_9092 (Fin g) → aux_sym_4014) (a₀ : aux_sym_1701.aux_sym_9092 (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ aux_sym_1701.AuxStruct291 (Fin g) ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def auxDef_10164 {K : AuxStruct297} (A : AuxNs4256 K) : Prop := ∀ e g (F : AuxNs4899 A e g), ∃ k, ∃ X : aux_sym_280 g k _ _, F.AuxNs151 X

structure AuxNs5881.AuxStruct145 {g k m : ℕ} (c : AuxNs5881 g k m) (K : AuxStruct297) (δ : aux_sym_4014) : Prop where
  aux_sym_5199 : ∀ l, aux_sym_6445.up l = 0 → ∀ a b : aux_sym_6119 (Fin g) (16 * k), (∃ t, aux_sym_6445.up a = (16 * k / 9) • t) →
    (∃ t, aux_sym_6445.up b = (16 * k / 9) • t) →
      ringHomPrimeNormDef_3 δ (c.table l a) (c.table l '' {b' | ∃ t, aux_sym_6445.up b' = aux_sym_6445.up b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, aux_sym_6445.up l = (16 * aux_sym_608 g k / 3) • (aux_sym_6445.up a + k • t) →
    ∀ i j, ringHomPrimeNormDef_5 K δ (c.value i l / c.value j l)

def numberFieldFinrankComputableDef (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : AuxStruct297) [NumberField K] n (A : AuxNs4256 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → auxDef_3244 (β n) n A →
    ∃ k m, ∃ c : AuxNs5881 (dim A) k m, 9 ∣ k ∧ c.AuxNs91 K n ∧ c.aux_sym_270 (H n) ∧ c.AuxNs566 A

def computableListDef_4 : Prop := ∀ [Primcodable aux_sym_4014], computableDef_38 →
  ∃ R : ((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ → List listDef_93, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : AuxNs5881 g k m, 9 ∣ k ∧ c.AuxNs91 ℚ⟮α⟯ n ∧ c.aux_decl_507 ℚ⟮α⟯ (2 * δ) ∧
      c.AuxStruct145 ℚ⟮α⟯ (3 * δ) ∧ ∀ A : AuxNs4256 ℚ⟮α⟯, c.AuxNs566 A → AuxNs5676 x A) ∧
    ∀ k m (c : AuxNs5881 g k m), 9 ∣ k → c.AuxNs91 ℚ⟮α⟯ n → c.aux_decl_507 ℚ⟮α⟯ (2 * δ) → c.AuxStruct145 ℚ⟮α⟯ (3 * δ) →
      c.aux_sym_270 H → ∃ x ∈ R (((α, δ), n), g, H), ∀ A : AuxNs4256 ℚ⟮α⟯, c.AuxNs566 A → AuxNs5676 x A

end AuxNs4304
