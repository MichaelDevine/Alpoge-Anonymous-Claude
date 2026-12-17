import Proofs.MvPolynomial.MvpolyMatrixDet245
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60
import Proofs.MvPolynomial.MvpolyMatrixDet215

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs3530
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 AuxNs475 Filter

def AuxNs4390 {s r : ℕ} (ζ : V s) (b : ℕ) (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, aux_sym_4942 ζ b Q → (eval p Q = 0 ↔ eval p' Q = 0)) → p' ∈ S
def aux_sym_7763 {D : AuxStruct54} (c : aux_sym_298.AuxStruct68 D) {r : ℕ} (θ : aux_sym_3583 D.n ℝ → V r) (k : ℕ) (y : aux_sym_3583 D.n ℝ) (J : Fin (c.N + 1) → Fin r) : ℂ :=
  aux_sym_2902.aux_decl_357 c (fun i x => θ x (J i)) y ^ k
def aux_sym_7899 (D : AuxStruct54) (e Ψ : aux_sym_5046 D.n ℂ) : Prop := e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.aux_sym_905 D.y₀ = 0 ∧
  Ψ * ((aux_sym_9261 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.aux_sym_68 D.y₀)) = 1
structure AuxStruct101 {D : AuxStruct54} (C : D.AuxNs171) (K : aux_sym_2962.AuxStruct76 D) (M : ℕ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop where
  sz : aux_sym_6058 b ∧ aux_sym_270 D.L b ∧ AuxNs34 M b ∧ C.r 3 ≤ b ∧ C.r M ≤ b ∧ aux_sym_2949 D K b
  wr : ∃ k ≤ b, AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k ∧ ∃ (t : ℂ) (Q : _ → MvPolynomial _ ℂ), 1 ≤ b * ‖t‖ ∧ ∀ J,
    (Q J).IsHomogeneous (k * (K.N + 1) + 1) ∧ aux_sym_4942 ζ b (Q J) ∧ ∀ y ∈ D.X, aux_sym_7763 K.toAuxStruct68 (C.θ 3) k y J = t * eval (C.θ 3 y) (Q J)
  ar : aux_sym_3388.normDef_40 b C ∧ aux_sym_3388.normExpDef_2 b C
  co : ∀ γ ∈ D.aux_sym_5807 3, ∃ t, aux_sym_4990 b t ∧ t⁻¹ * γ ∈ D.aux_sym_5807 M
  aux_sym_8744 : AuxNs4390 ζ b {p | ∃ u u', complexDef_366 D.X (C.θ 3) (C.θ M) (u, u') ∧ p = Fin.append u u'}

def auxDef_13267 : Prop := ∀ D : AuxStruct54, ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, aux_sym_228 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ 65536 * aux_sym_228 D y (D.pm y *ᵥ e)
def auxDef_9717 : Prop := ∀ D, ∃ e Ψ, aux_sym_7899 D e Ψ
def auxDef_3169 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) K M s (ζ : V s) b b', AuxStruct101 C K M ζ b → A 3 b ≤ b' → AuxNs573 D M (C.θ M) ζ b'
def mvpolyComplexDef_13 : Prop := ∀ R, aux_sym_6058 R → ∃ (ζ : ℂ) (N : ℕ), aux_sym_1701 (A 1 R) ζ ∧ 0 < N ∧ N ≤ A 2 R ∧
  (∀ r (P : MvPolynomial (Fin r) ℂ), AuxNs30 R P → aux_sym_4942 ![ζ] (A 2 R) ((N : ℂ) • P)) ∧ ∀ r (S : Set (V r)), aux_sym_7604 R (· ∈ S) → AuxNs4390 ![ζ] (A 3 R) S
def mvpolyComplexNormDef_2 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) (c : aux_sym_298.AuxStruct68 D) R b k (t : ℂ) (Q : _ → MvPolynomial _ ℂ), aux_sym_6058 R → R ≤ b → C.r 3 ≤ b → k ≤ b →
  ‖D.y₀‖ ≤ R → auxDef_6426 ℂ R c.B → ‖C.θ 3 D.y₀‖ = 1 → aux_sym_3388.detComplexDerivDef_4 R b C → aux_sym_3388.normExpDef_3 b C →
  (∀ J, AuxNs30 b (Q J) ∧ aux_sym_7763 c (C.θ 3) k D.y₀ J = t * eval (C.θ 3 D.y₀) (Q J)) → 1 ≤ A 6 b * ‖t‖
def auxDef_8044 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M, 0 < M → 3 ∣ M → ∃ K s ζ b, AuxStruct101 C K M (s := s) ζ b

variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_1665 (P : ∀ D : AuxStruct54, D.AuxNs171 → ℕ → ℕ → Prop) : Prop := ∀ D M R, aux_sym_2788 D R → AuxNs34 M R → P D (S.C D) M R
def auxDef_8850 : Prop := ∀ D R, aux_sym_2788 D R → aux_sym_6445.aux_sym_2117 F D R ∧ aux_sym_6445.AuxNs346 F D (aux_sym_6445.aux_decl_960 D) R
def auxDef_663 : Prop := auxDef_1665 S fun D C M R => aux_sym_6445.Val F D R (C.θ M)
def auxDef_1840 : Prop := auxDef_1665 S fun D C M R => ∀ (c : aux_sym_298.AuxStruct68 D), ∀ k ≤ R, aux_sym_2962.AuxStruct50 M k (C.θ M) →
  aux_sym_6445.aux_sym_3715 D (aux_sym_1701 (F R)) (k * (c.N + 1) + 1) (C.θ M) (aux_sym_7763 c (C.θ M) k)
def auxDef_4023 : Prop := auxDef_1665 S fun _ C M R => ∃ K ζ, aux_sym_1701 (F R) ζ ∧ ∃ b ≤ F R, AuxStruct101 C K M ![ζ] b
def aux_decl_964 : Prop := AuxStruct114 F → AuxNs3439 F S → auxDef_663 (aux_sym_8270 F) S
def auxDef_11108 : Prop := AuxStruct114 F → AuxNs3439 F S → aux_sym_6445.complexDef_385 F → auxDef_8850 F → auxDef_663 F S → auxDef_1840 (aux_sym_8270 (aux_sym_8270 F)) S
def auxDef_11621 : Prop := auxDef_13267 → auxDef_9717 → AuxStruct114 F → aux_sym_3388.auxDef_8825 F → aux_sym_3388.auxDef_11976 F → auxDef_4500 (aux_sym_8270 F)
def auxDef_12239 : Prop := mvpolyComplexDef_13 → mvpolyComplexNormDef_2 → AuxStruct114 F → AuxNs3439 F S → auxDef_1840 F S → auxDef_4500 F → auxDef_12687 F → aux_sym_3388.aux_sym_3030 F S → aux_sym_3388.aux_sym_9774 F S → aux_sym_3388.auxDef_6107 F S → aux_sym_3388.aux_sym_2277 F S → auxDef_4023 (aux_sym_8270 F) S
def auxDef_11279 : Prop := AuxNs475.auxDef_6280 → auxDef_2454 → auxDef_3169 → aux_decl_957 F → (∀ D, AuxStruct65 (S.C D)) → auxDef_4500 F → auxDef_4023 F S → auxDef_12687 F → auxDef_8773 (aux_sym_8270 F)
def auxDef_9119 : Prop := AuxNs475.auxDef_6280 → auxDef_3632 → auxDef_3169 → auxDef_12761 → auxDef_8044 → aux_sym_4729.F.auxDef_13711 → aux_sym_6671.auxDef_1901 → auxDef_2017

end aux_sym_4729.AuxNs3530
