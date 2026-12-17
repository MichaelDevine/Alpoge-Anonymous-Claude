import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix60

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial Filter Topology
open aux_sym_9078 (aux_sym_5591)
open W (auxDef_194 aux_sym_8415 aux_decl_190 aux_sym_816 aux_sym_1372)
open aux_sym_10278 (aux_sym_4509 AuxNs5727 Span)
open aux_sym_2962 (aux_sym_8668 AuxStruct76 AuxStruct50 aux_sym_9710 submoduleDef_111 aux_sym_953 complexDef_94 complexEventuallyNhdsDef_25)
variable (F : ℕ → ℕ)

def AuxNs2555 (D : AuxStruct54) (b : ℕ) : Prop := ∃ g ≤ b, ∃ m ≤ b, ∃ c : aux_sym_2281.aux_sym_280 D.L D.y₀ g m,
  (∀ i, AuxNs4330 b (c.ρ i)) ∧ (∀ i, AuxNs4330 b (c.z i)) ∧ ∀ i, aux_sym_1701 b (c.t i)
def auxDef_5586 : Prop := ∀ D R, aux_sym_2788 D R → auxDef_194 D → AuxNs2555 D (F R) ∨
  ∃ D' ι, aux_sym_2788 D' (F R) ∧ auxDef_194 D' ∧ AuxNs4330 (F R) ι ∧ aux_sym_8415 D D' ι (F R) (F R) ∧ aux_sym_6222 F D' (F R)
def auxDef_5516 : Prop := ∀ D R, aux_sym_2788 D R → auxDef_194 D → AuxNs2555 D R → AuxNs1643 F D R

def auxDef_8686 : Prop := ∀ D R e, aux_sym_2788 D R → submoduleDef_111 D e → ∀ i j, aux_sym_1701 (F R) (e i j)
def eventuallyNhdsDef_10 : Prop := ∀ (D : AuxStruct54) α u a, ∀ c ∈ D.X, aux_sym_7106 D c α → complexEventuallyNhdsDef_25 D u c → u c ≠ 0 → (∀ᶠ x in 𝓝[D.X] c, u (aux_sym_816 α x) = a * u x) →
  ∀ᶠ x in 𝓝[D.X] c, u x = u c
def auxDef_8735 : Prop := ∀ (D : AuxStruct54) (K : AuxStruct76 D) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → AuxStruct50 M k θ → ∀ x ∈ D.X,
  Function.Injective (fderiv ℂ (fun p i => K.hat k (θ · i) p) (1, K.cd x)) ∧ (∃ O ∈ 𝓝[D.X] x, ∀ a ∈ O, ∀ b ∈ O, aux_sym_5591 (θ a) (θ b) → a = b) ∧
  ∀ x' ∈ D.X, ∀ θ' : _ → Fin r → ℂ, (∀ i, complexEventuallyNhdsDef_25 D (θ' · i) x') → aux_sym_5591 (θ x) (θ' x') →
    (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) → ∀ᶠ y in 𝓝[D.X] x', eval (θ' y) P = 0) →
    ∃ (ψ : _ → aux_sym_3583 D.n ℝ) (J : _ → ℂ), ψ x' = x ∧ complexEventuallyNhdsDef_25 D J x' ∧ (∀ i, complexEventuallyNhdsDef_25 D (fun y => K.cd (ψ y) i) x') ∧ ∀ᶠ y in 𝓝[D.X] x', ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
def complexCardDef_9 : Prop := auxDef_4654 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j (κ : Type) [Fintype κ] (f : _ → κ → ℂ), AuxNs34 M B →
  w + r + j + Fintype.card κ ≤ B → aux_decl_960 D M w η → Val F D B η → (∀ i, D.AuxStruct153 M (w * j) (f · i)) → aux_sym_9049 D (w * j) f → Val F D B f →
    aux_sym_3715 D (aux_sym_1701 (F^[9] B)) j η f
def auxDef_8036 : Prop := auxDef_4654 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ), AuxNs34 M B → w + r ≤ B → aux_decl_960 D M w η → Val F D B η → ∀ γ ∈ D.aux_sym_5807 3,
  ∃ A : Matrix (Fin r) (Fin r) ℂ, (∀ i j, aux_sym_1701 (F^[9] B) (A i j)) ∧ ∀ y ∈ D.X, ∀ i, aux_sym_10665.aux_sym_120 D γ w (η · i) y = (A *ᵥ η y) i
def aux_sym_8252 (D : AuxStruct54) (M w : ℕ) {r : ℕ} (η : aux_sym_3583 D.n ℝ → Fin r → ℂ) : Prop := AuxStruct50 M w η ∧ ‖η D.y₀‖ = 1
def auxDef_13555 : Prop := auxDef_4654 F fun D R => AuxNs346 F D (aux_decl_960 D) R → AuxNs346 (aux_sym_8270 (aux_sym_8270 F)) D (aux_sym_8252 D) R

def auxDef_12215 : Prop := ∀ (H D : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), auxDef_194 H → (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) →
  ∃ q : ℚ, φᵀ * aux_sym_9261 D.L ℚ * φ = q • aux_sym_9261 H.L ℚ
def AuxNs845 : Prop := ∀ (H D : AuxStruct54) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) z M R, aux_sym_2788 H R → aux_sym_2788 D R → auxDef_194 H → AuxNs34 M R → AuxNs4330 R φ → auxDef_6426 ℝ R z →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → ad D.L ℝ z * aux_sym_4062 φ = 0 → aux_sym_4062 φ *ᵥ H.y₀ + z ∈ D.X → ∃ Γ, AuxNs5727 H Γ (F R) ∧
    ∀ γ ∈ Γ, ∃ γ' ∈ D.aux_sym_5807 M, aux_sym_5088 γ' * φ = φ * aux_sym_5088 γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → aux_sym_5088 γ' *ᵥ t = t
def finsetDef_388 : Prop := auxDef_13530 fun D D' α z M' R => ∃ Γ q k, AuxNs5727 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G, D.aux_sym_8435 G ∧
  (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.AuxStruct153 M' (q * w) f → aux_sym_4509 D Γ 1 (k * w) fun y => G y ^ w * f (aux_sym_4062 α *ᵥ y + z)
def auxDef_1701 : Prop := AuxNs6432 F → AuxNs845 F → (∀ D R, aux_sym_2788 D R → AuxNs346 F D (aux_sym_8252 D) R) → finsetDef_388 (aux_sym_8270 F)
def auxDef_10560 : Prop := auxDef_4654 F fun D R => ∀ B ≥ R, ∀ M w r (θ : _ → Fin r → ℂ), AuxNs34 M B → w + r ≤ B → AuxStruct50 M w θ → Val F D B θ →
  aux_sym_7604 (F^[9] B) fun p => ∃ y ∈ D.X, aux_sym_5591 (θ y) p
def complexDef_138 : Prop := finsetDef_388 F → auxDef_10560 F → auxDef_13530 fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), aux_sym_2117 F D R → AuxNs34 M R →
  w + r + w' + r' ≤ R → AuxStruct50 M w θ → AuxStruct50 M' w' θ' → Val F D R θ → Val F D' R θ' → aux_sym_7604 (aux_sym_8270 F R) (complexDef_366 D.X θ fun y => θ' (aux_sym_4062 α *ᵥ y + z))

def auxDef_1048 : Prop := aux_sym_2962.auxDef_13107 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), ∀ c ∈ D.X, aux_sym_7106 D c α → submoduleDef_111 D e → 0 < N →
  3 ∣ N → AuxStruct50 N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (c i) = c i) → aux_sym_5591 (σ ∘ η c) (η c) → ringHomComplexDef_48 σ η →
  aux_sym_3715 D (fun z => σ z = z) 1 η (aux_sym_7313 D a θ) → aux_sym_3715 D (fun z => σ z = z) 1 η (aux_sym_7313 D a (complexDef_94 D α k θ)) →
    aux_sym_953 σ fun d => K.aux_sym_733 d k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.aux_sym_733 d (k * a) η (t • η)
def auxDef_5290 : Prop := auxDef_4654 F fun D R => AuxNs346 F D (aux_sym_8252 D) R → ∀ K Y, aux_sym_10453 F Y R → ∀ B ≥ R, ∀ N, AuxNs34 N B → ∀ σ, aux_sym_4831 (aux_sym_8270 (aux_sym_8270 F) B) σ →
  aux_sym_953 σ (AuxStruct77 (D := D) K Y N)
def auxDef_12427 : Prop := ∀ D R, aux_sym_2788 D R → aux_sym_2117 F D R ∧ AuxNs346 F D (aux_sym_8252 D) R
def auxDef_13364 : Prop := AuxStruct114 F → auxDef_5586 F → auxDef_5516 F → auxDef_14081 F → AuxNs1962 F → AuxNs6432 F → auxDef_12687 F →
  (∀ G, AuxStruct114 G → (AuxNs1962 G → auxDef_3520 G) ∧ (auxDef_12687 G → auxDef_6276 G) ∧ auxDef_13684 G ∧ auxDef_1957 G ∧ auxDef_13555 G) → auxDef_12427 (aux_sym_8270^[9] F)
def auxDef_6071 : Prop := AuxStruct114 F → aux_sym_2962.auxDef_12067 → aux_sym_2962.auxDef_8715 → auxDef_12427 F → AuxNs6432 F → AuxNs845 F →
  (∀ G, AuxStruct114 G → auxDef_1701 G ∧ auxDef_10560 G ∧ complexDef_138 G ∧ auxDef_5290 G ∧ auxDef_11640 G) → auxDef_11663 (aux_sym_8270^[9] F)

end aux_sym_4729.aux_sym_6445
