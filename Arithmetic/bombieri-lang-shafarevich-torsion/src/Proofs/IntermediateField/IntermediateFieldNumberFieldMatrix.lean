import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank14
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs NumberField IntermediateField

def ringHomPrimeNormDef_3 (δ u : aux_sym_4014) (v : Set aux_sym_4014) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def ringHomPrimeNormDef_5 (K : AuxStruct297) (δ z : aux_sym_4014) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : aux_sym_4014 →+* PadicAlgCl p) (γ : AuxNs181 K),
  ‖ι δ‖ = 1 → ringHomPrimeNormDef_7 ι 1 γ.1 → γ.1 z = z

structure AuxNs5881.aux_decl_507 {g k m : ℕ} (c : AuxNs5881 g k m) (K : AuxStruct297) (δ : aux_sym_4014) : Prop where
  aux_sym_5199 : ∀ a b : aux_sym_6119 (Fin g) 8, ringHomPrimeNormDef_3 δ (c.aux_sym_1156 a) (c.aux_sym_1156 '' {b' | ∃ t, aux_sym_6445.up b' = aux_sym_6445.up b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, aux_sym_6445.up l = (4 * aux_sym_608 g k) • (aux_sym_6445.up a + k • t) →
    ∀ i j, ringHomPrimeNormDef_5 K δ (c.value i l / c.value j l)

def computableListDef_5 : Prop := ∀ [Primcodable aux_sym_4014], computableDef_38 →
  ∃ R : ((aux_sym_4014 × aux_sym_4014) × ℕ) × ℕ × ℕ → List listDef_93, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : AuxNs5881 g k m, c.AuxNs91 ℚ⟮α⟯ n ∧ c.aux_decl_507 ℚ⟮α⟯ δ ∧
      ∀ A : AuxNs4256 ℚ⟮α⟯, c.AuxNs566 A → AuxNs5676 x A) ∧
    ∀ k m (c : AuxNs5881 g k m), c.AuxNs91 ℚ⟮α⟯ n → c.aux_decl_507 ℚ⟮α⟯ δ → c.aux_sym_270 H →
      ∃ x ∈ R (((α, δ), n), g, H), ∀ A : AuxNs4256 ℚ⟮α⟯, c.AuxNs566 A → AuxNs5676 x A

end AuxNs4304
