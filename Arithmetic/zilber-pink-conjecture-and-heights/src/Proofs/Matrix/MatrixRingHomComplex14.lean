import Proofs.MvPolynomial.MvpolyRingHomComplex14

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218
open aux_sym_4729 (aux_sym_6058 aux_sym_1701 aux_sym_7604 aux_sym_2788)
open aux_sym_9078 (aux_sym_5591)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_566 : Prop := ∀ (D D' : AuxStruct54) R, aux_sym_2788 D R → aux_sym_2788 D' R → ∃ (E : AuxStruct54) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n), aux_sym_2902.auxDef_688 e ∧ aux_sym_2788 E (F R)
def ringHomComplexDef_37 : Prop := aux_sym_7508 S 8 fun _ _ a _ R => ∀ σ : ℂ ≃+* ℂ, (∀ z, aux_sym_1701 (F R) z → σ z = z) → ∀ x x', aux_sym_9078.F.AuxNs39 (a.B.X a.r) (a.θ S) σ x x' →
  ∃ u, (S.C a.B.E).AuxNs1714 σ (a.B.aux_decl_311 x) (a.B.aux_decl_311 x') u
def auxDef_2329 : Prop := ∀ g r R, aux_sym_6058 R → g + r ≤ R → ∀ (𝔮 𝔫 h_step_15204 : aux_sym_9078.Lie (g + r)) (𝔲 aux_sym_2540 : aux_sym_2832.Sub r) T T', aux_sym_2832.aux_sym_7288.aux_sym_9860 𝔲 → aux_sym_2832.aux_sym_7288.aux_sym_9860 aux_sym_2540 →
  aux_sym_2832.AuxNs386 𝔮 𝔫 h_step_15204 aux_sym_2540 → aux_sym_2832.aux_decl_215 g 𝔲 ≤ 𝔫 → aux_sym_2832.aux_sym_7570 𝔮 T → aux_sym_2832.aux_sym_5787 𝔫 T → T' ∈ aux_sym_2832.aux_sym_179 𝔫 T → aux_sym_2832.aux_sym_7570 h_step_15204 T' → aux_sym_2832.aux_sym_179 𝔫 T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_sym_2974 𝔲 T) T →
  aux_sym_2832.aux_sym_1601 𝔫 R → aux_sym_2832.aux_sym_7288.auxDef_12950 aux_sym_2540 R T' →
    ∃ 𝔪, aux_sym_2832.aux_sym_5787 𝔪 T ∧ aux_sym_2832.aux_decl_215 g 𝔲 ≤ 𝔪 ∧ aux_sym_2832.aux_sym_179 𝔪 T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_sym_2974 𝔲 T) T ∧ aux_sym_2832.aux_sym_5355 𝔫 T < aux_sym_2832.aux_sym_5355 𝔪 T ∧ aux_sym_2832.aux_sym_1601 𝔪 (F R)
def auxDef_9422 : Prop := ∀ (D : AuxStruct54) R, aux_sym_2788 D R → ∀ (U V : aux_sym_5898 D.n) y, D.aux_sym_5787 U y → D.aux_sym_5787 V y → D.aux_sym_5787 (U ⊔ V) y →
  (∃ n ≤ R, D.AuxNs313 U n) → (∃ n ≤ R, D.AuxNs313 V n) → ∃ n ≤ F R, D.AuxNs313 (U ⊔ V) n
structure Sc {g r : ℕ} {B : AuxNs6218 g} {E' E₂ : AuxStruct54} {e' : Fin B.aux_sym_9779.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : aux_sym_2902.auxDef_688 e') (e₂ : Fin B.E.n ⊕ Fin E'.n ≃ Fin E₂.n)
    (l : B.L r) (𝔮 h_step_15204 : aux_sym_9078.Lie (g + r)) (aux_sym_2540 : aux_sym_2832.Sub r) (t : aux_sym_3583 B.E.n ℤ) (b : ℕ) : Prop where
  sl : aux_sym_2832.AuxNs386 𝔮 l.1 h_step_15204 aux_sym_2540
  aux_sym_6069 : ∀ y, B.E.aux_sym_5787 l.2 y → ∃ y' ∈ B.E.aux_sym_179 l.2 y, aux_sym_2902.AuxNs2409 B.E l.2 t y'
  sz : aux_sym_1601 l b
  two : ∃ 𝔥 G, aux_sym_2832.aux_sym_1601 𝔥 b ∧ (∃ n ≤ b, E₂.AuxNs313 G n) ∧ (∀ Y, aux_sym_2832.aux_sym_7570 𝔥 Y ↔ ∃ T T', Y = aux_sym_2832.aux_sym_2836 T T' ∧ aux_sym_2832.aux_sym_7570 𝔮 T ∧ aux_sym_2832.aux_sym_7570 h_step_15204 T' ∧ T' ∈ aux_sym_2832.aux_sym_179 l.1 T) ∧
    ∀ z z', AuxNs21 B (B.up h) e₂ 𝔥 G z z' ↔ aux_sym_2832.aux_sym_7570 𝔮 z.1 ∧ aux_sym_9112 l h_step_15204 t z z'
def auxDef_11797 : Prop := aux_sym_7508 S 6 fun g M a _ R => ∀ (E' E₂ : AuxStruct54) e' (h : aux_sym_2902.auxDef_688 (E := E') e') e₂, aux_sym_2902.auxDef_688 (E := E₂) e₂ → aux_sym_2788 E' R → aux_sym_2788 E₂ R →
  ∀ (l : a.B.L a.r) x, aux_sym_5787 l x → aux_sym_2832.aux_decl_215 g a.𝔲 ≤ l.1 → aux_sym_1601 l R → ∃ 𝔟 𝔮 h_step_15204 aux_sym_2540, ∃ (aux_sym_993 : aux_sym_2832.AuxNs462 g a.r M aux_sym_2540), ∃ t, aux_sym_2832.aux_sym_7570 𝔮 x.1 ∧ aux_sym_2832.aux_decl_215 g a.𝔲 ≤ 𝔟 ∧
    aux_sym_2832.aux_sym_179 𝔟 x.1 = aux_sym_2832.aux_sym_179 l.1 x.1 ∧ AuxNs893.AuxNs2627 aux_sym_993 (F R) ∧ Sc h e₂ (𝔟, l.2) 𝔮 h_step_15204 aux_sym_2540 t (F R)
def auxDef_10561 : Prop := aux_sym_7508 S 9 fun g M a f R => ∀ h_step_2034 (h_step_43268 : aux_sym_2832.AuxNs462 g a.r M h_step_2034) (B' : AuxNs6218 g) (E₂ : AuxStruct54) e₂ 𝔥 (G : aux_sym_5898 E₂.n), aux_sym_9622 ⟨a.r, h_step_2034, h_step_43268, B'⟩ R →
  aux_sym_2902.auxDef_688 (E := E₂) e₂ → aux_sym_2788 E₂ R → aux_sym_2832.aux_sym_1601 𝔥 R → (∃ n ≤ R, E₂.AuxNs313 G n) → (∀ X, aux_sym_2832.aux_sym_7570 𝔥 X → ∃ T T', X = aux_sym_2832.aux_sym_2836 T T') →
  aux_sym_7604 (F R) fun w : (f.aux_sym_251.κ → ℂ) × (Fin h_step_43268.n × Fin ((S.C B'.D).r M) → ℂ) => ∃ z z', AuxNs21 a.B B' e₂ 𝔥 G z z' ∧
    aux_sym_5591 (a.θ S z) w.1 ∧ aux_sym_5591 (aux_sym_6119.θ S ⟨a.r, h_step_2034, h_step_43268, B'⟩ z') w.2
def auxDef_8732 : Prop := aux_sym_10509 (fun F S => auxDef_566 F ∧ complexDef_620 F S) auxDef_10561
def auxDef_13235 : Prop := aux_sym_4729.K.AuxNs3713 → aux_sym_10509 (fun F S => auxDef_566 F ∧ ringHomComplexDef_37 F S ∧ auxDef_2329 F ∧ auxDef_9422 F ∧ auxDef_11797 F S ∧ auxDef_10561 F S ∧ auxDef_14276 F S ∧ auxDef_10423 F S) auxDef_9430
end AuxNs5875
