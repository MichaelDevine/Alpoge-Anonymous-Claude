import Proofs.Matrix.MatrixPrimeCoprime2
import Proofs.MvPolynomial.MvpolyPolyMatrix223
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs2628
open Matrix aux_sym_6671.AuxNs6498

def auxDef_3007 (Q : ∀ (_ : ℕ) {m : ℕ} {R : Type} [CommRing R], (Fin m → Derivation ℤ R R) → Prop) : Prop :=
  ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R) (d : Fin m → Derivation ℤ R R), p.Prime → aux_sym_6522.aux_sym_7723 p t →
    (∀ i j, d i (t j) = if i = j then 1 else 0) → Q p d
def detIdealLocalRingDef : Prop := auxDef_3007 fun p m R _ d => ∀ t : Fin m → R, IsUnit (of fun i j => d i (t j)).det → aux_sym_6522.aux_sym_9612 p t ∧
  ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : R →+* V), IsHausdorff (Ideal.span {(p : V)}) V →
    (∀ f, ¬ IsUnit (x' f - x f)) → (∀ j, x' (t j) = x (t j)) → x' = x
def detIdealSubringDef : Prop := auxDef_3007 fun p m R _ d => ∀ (r : ℕ) (f : Fin r → R) (h : (R ⧸ Ideal.span {(p : R)})ˣ),
  h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) →
  (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale →
    ∃ J : Fin m → Fin r, ¬ (p : R) ∣ (of fun i j => d i (f (J j))).det
def ringHomDef_184 : Prop := aux_sym_5566.AuxNs366 fun H c _ => ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k')
  (g : aux_sym_5046 _ R), IsUnit (c.factorial : R) → Lie.AuxNs120 H.L g → g.map x ∈ aux_sym_5566.G H ⊤ ⊤ → g.map x' ∈ aux_sym_5566.G H ⊤ ⊤

def aux_sym_10369 (D : AuxStruct54) (α : aux_sym_5046 D.n ℚ) : Prop := ∀ a, (∀ y ∈ D.X, aux_sym_2902.aux_sym_8701 D y a) → α *ᵥ a = a
def auxDef_12047 : Prop := ∀ (D : AuxStruct54) (_ : D.AuxNs171), (∀ γ ∈ D.aux_sym_5807 3, aux_sym_10369 D (aux_sym_3395 γ.1)) ∧ ∀ s y E d d' α β, Frame s y E → aux_sym_10430 D D d α → aux_sym_10430 D D d' β →
  aux_sym_10369 D α → aux_sym_10369 D β → E * aux_decl_38 α = E * aux_decl_38 β → α = β
def auxDef_7474 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) p (v : aux_sym_360 p) α, ∀ y ∈ D.X, ∀ γ ∈ D.aux_sym_5807 3, AuxNs6498.aux_sym_2504 v C α (aux_sym_47 γ y) → AuxNs6498.aux_sym_2504 v C (α * aux_sym_3395 γ.1) y
def auxDef_13518 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) p (v : aux_sym_360 p) r m c 𝔱 δ σ u, p.Prime → 3 < p → AuxStruct11 v C r m c 𝔱 δ → aux_sym_10430 D D p δ → v.auxDef_8896 σ →
  aux_sym_79 δ c = c → C.AuxNs1714 σ c c u → aux_sym_10369 D δ ∧ ∀ d α, Nat.Coprime d p → aux_sym_10430 D D d α → ∃ α' β u', aux_sym_10430 D D d α' ∧ C.AuxNs1714 σ (aux_sym_79 α c) (aux_sym_79 α' c) u' ∧
    aux_sym_5838 u u' α α' ∧ β * α = α' * δ ∧ β ∈ aux_sym_6570.aux_decl_241 D p 3 δ ∧ aux_sym_10369 D β
def auxDef_12031 : Prop := ∀ D c 𝔱, aux_sym_6058 D c 𝔱 → ∃ (d : ℕ) (δ₀ : aux_sym_5046 D.n ℚ), aux_sym_10430 D D d δ₀ ∧ aux_sym_79 δ₀ c = c ∧ ∀ p (v : aux_sym_360 p) m δ, p.Prime → ¬ p ∣ d →
  AuxNs104 v 𝔱 m (Complex.I • aux_sym_135 c) δ → aux_sym_79 δ c = c ∧ ∀ (s : AuxNs38) E (k : aux_sym_5046 s.N v.V), Frame s c E → E * aux_decl_38 δ₀ = k.map (↑) * E →
    ∃ g : aux_sym_5046 s.N v.V, (p : ℂ) • (E * aux_decl_38 δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def auxDef_10340 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) p (v : aux_sym_360 p) r m c σ, aux_sym_4776 v → v.auxDef_8896 σ → σ (C.ζ 3) = C.ζ 3 → AuxNs235 v C r m c ⊤ →
  ∀ k h, h.IsHomogeneous k → (∃ y, aux_sym_3254 v C h y) → ∃ (k' : ℕ) (h' : MvPolynomial _ ℤ), h'.IsHomogeneous k' ∧
    (∃ y, aux_sym_3254 v C (h'.map (Int.castRingHom _)) y) ∧ ∀ y, aux_sym_3254 v C (h'.map (Int.castRingHom _)) y → aux_sym_3254 v C h y
def auxDef_3543 : Prop := ∀ (D : AuxStruct54) (s : AuxNs38) l (H : aux_sym_7836.AuxNs4060 s.N l) (p j : ℕ) β y E, s.L = H.L → aux_sym_5566.Std H → p.Prime → 3 < p →
  aux_sym_10430 D D (p ^ j) β → Eqv p 3 β 1 → Frame s y E → ∃ g ∈ aux_sym_5566.G H ⊤ (⊤ : Subring ℂ), E * aux_decl_38 β = g * E
def auxDef_3251 : Prop := aux_sym_6522.idealRingHomPrimeDef_3 → aux_sym_6522.auxDef_10730 → aux_sym_6522.detIdealLocalRingDef_2 → aux_sym_6522.auxDef_11640 → aux_sym_6522.auxDef_4329 → AuxNs64.auxDef_3965 → aux_sym_3000.complexDef_243 → detIdealLocalRingDef → detIdealSubringDef → ringHomDef_184 → auxDef_12047 → auxDef_7474 → auxDef_13518 →
  auxDef_12031 → auxDef_10340 → auxDef_3543 → ∀ S, AuxNs3532.auxDef_5472 S

end aux_sym_6671.AuxNs2628
