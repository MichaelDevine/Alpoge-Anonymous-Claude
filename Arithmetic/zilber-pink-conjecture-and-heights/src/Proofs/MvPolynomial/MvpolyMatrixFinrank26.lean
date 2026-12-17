import Proofs.Complex.ComplexFinsetCard3
import Proofs.Matrix.MatrixSubgroupPrime2
import Proofs.Derivation.DerivationMvpolyMatrix80
import Proofs.Matrix.MatrixSubmoduleLinearMap57
import Proofs.IntermediateField.IntermediateFieldPadicMvpolyEq
import Proofs.Matrix.MatrixRingHomAlgHomDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 Matrix MvPowerSeries
open AuxNs6498 (aux_sym_360 aux_sym_10430 aux_sym_10349 AuxNs104 finrankDef_2 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790 AuxStruct76 aux_sym_5701 aux_sym_3254 AuxNs4222 AuxNs5212 aux_sym_9369 AuxNs235 auxDef_9 CoprimeStruct2 AuxNs38 DerivationMatrixDetStruct AuxNs1678 Frame)
open aux_sym_6570 (aux_decl_241 aux_sym_10649 aux_sym_8003)
open AuxNs3532 (aux_sym_9993 auxDef_10180 CoprimeStruct AuxNs4472)
section
variable (b b' : ℕ) {D : AuxStruct54} (C : D.AuxNs171) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) {T : aux_sym_6157} (o : AuxNs895 T D) (m : T.aux_sym_6412)
def coprimeDef_31 : Prop := (aux_sym_10112 b fun p v => ∀ M ∈ auxDef_501 D.n p, aux_sym_491 v C c 1 1 M 0) ∧
  AuxStruct50 b fun p v => ∀ M j : ℕ, M.Coprime p → aux_sym_491 v C c 1 1 M j ∧ ∀ δ, aux_sym_6522 v c 𝔱 δ → aux_sym_491 v C c p δ M j
def AuxNs3567 : Prop := coprimeDef_31 b C c 𝔱 ∧ AuxStruct50 b fun _ v => aux_sym_5412 v C c
def AuxNs313 (M r : ℕ) : Prop := AuxStruct50 b fun _ v => ∀ Δ x, aux_sym_3000.AuxStruct114 o (aux_sym_9512 D r M) Δ → o.pr x = c → m.aux_sym_3628 v.V x → aux_sym_10647 m v.V Δ x
def auxDef_6134 : Prop := AuxStruct50 b fun p v => ∀ δ x I τ, aux_sym_6522 v c 𝔱 (o.mat δ) → o.pr x = c → m.AuxNs243 aux_sym_4014 x → auxDef_1495 m v.V x I τ → ∃ s Φ,
  aux_sym_10325 m v.V p s δ Φ x I τ ∧ ∀ w, aux_sym_7418 m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.aux_sym_235 j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → aux_sym_7508 m v.V w (m.Γ ⊓ aux_sym_4629 δ m.Γ) y → m.aux_sym_3628 v.V (s • δ • y) ∧ aux_sym_7723 m v.V Φ (m.Γ ⊓ aux_sym_4629 δ m.Γ) y
def submoduleComplexCoeffDef (M r : ℕ) (U : aux_sym_5898 D.n) : Prop := ∀ x, o.pr x = c → aux_sym_2741 m b x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ i, aux_sym_1701 b' (ξ i)) ∧ aux_sym_7815 c o m I U ⊆ Submodule.span ℂ W ∧ AuxStruct50 b' fun _ v => (∀ y ∈ D.aux_sym_179 U c, auxDef_8790 v C y) ∧
    ∀ Δ j j', aux_sym_3000.AuxStruct114 o (auxDef_8318 r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.aux_sym_235 j f → T.aux_sym_235 j' f' →
      (∀ y I τ, auxDef_1495 m v.V y I τ → aux_sym_4592 v.V (τ f) ∧ aux_sym_4592 v.V (τ f')) → AuxNs6466 v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.aux_sym_3628 v.V y → o.pr y ∈ D.aux_sym_179 U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, auxDef_1495 m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
end
variable (F : ℕ → ℕ) (S : aux_sym_10109)
structure Z (R : ℕ) {T : aux_sym_6157} {D : AuxStruct54} (o : AuxNs895 T D) (C : D.AuxNs171) (M : ℕ) (m : T.aux_sym_6412) : Prop extends AuxStruct101 R o 1 C M m where
  eq : C = S.C D
def aux_sym_7398 (P : ∀ D : AuxStruct54, D.AuxNs171 → ℕ → Prop) : Prop := ∀ D C R, C = S.C D → aux_sym_2788 D R → P D C R
def auxDef_7364 (P : ∀ D : AuxStruct54, aux_sym_3583 D.n ℝ → aux_sym_5898 D.n → ℕ → Prop) : Prop := ∀ D c 𝔱 R, aux_sym_3305 D c 𝔱 R → P D c 𝔱 R
def aux_sym_8250 (P : ∀ D : AuxStruct54, D.AuxNs171 → aux_sym_3583 D.n ℝ → aux_sym_5898 D.n → ℕ → Prop) : Prop := ∀ D C c 𝔱 R, C = S.C D → aux_sym_3305 D c 𝔱 R → P D C c 𝔱 R
def aux_sym_6624 (P : ∀ (D : AuxStruct54) (_ : D.AuxNs171) (_ : ℕ) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → ℕ → Prop) : Prop := ∀ D C M T o m R, Z S R o C M m → P D C M T o m R
def auxDef_11845 (P : ∀ (D : AuxStruct54) (𝔱 : aux_sym_5898 D.n) (_ : AuxNs64.aux_sym_9152 D 𝔱) (_ : ℕ) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → ℕ → Prop) : Prop :=
  ∀ D 𝔱 ρ C M T o m R, aux_sym_5292 ρ R → Z S R o C M m → P D 𝔱 ρ M T o m R
def aux_sym_8223 (P : ∀ (D : AuxStruct54) (_ : D.AuxNs171) (_ : aux_sym_3583 D.n ℝ) (_ : aux_sym_5898 D.n) (_ : ℕ) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → ℕ → Prop) : Prop :=
  ∀ D c 𝔱 M T o m R, aux_sym_3305 D c 𝔱 R → Z S R o (S.C D) M m → P D (S.C D) c 𝔱 M T o m R
def aux_sym_8139 (P : ∀ (D : AuxStruct54) (_ : aux_sym_5898 D.n) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → T.X → ℕ → Prop) : Prop :=
  ∀ D 𝔱 T o m x R, aux_sym_3305 D (AuxNs895.pr o x) 𝔱 R → Z S R o (S.C D) 3 m → aux_sym_2741 m R x → P D 𝔱 T o m x R

def AuxNs3205 : Prop := ∀ (D : AuxStruct54) M R, aux_sym_2788 D R → AuxNs34 M R → ∃ (T : aux_sym_6157) (o : AuxNs895 T D) (m : T.aux_sym_6412), Z S (F R) o (S.C D) M m ∧
  AuxStruct23.aux_sym_7418 D M ((S.C D).θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin ((S.C D).r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * (S.C D).θ M y (ε i)
def auxDef_3633 : Prop := aux_sym_6624 S fun D _ _ T o m R => ∀ D₁ C₁ M₁ T₁ (o₁ : AuxNs895 T₁ D₁) m₁ α (z : aux_sym_3583 D.n ℝ), Z S R o₁ C₁ M₁ m₁ → AuxNs4330 R α → auxDef_6426 ℝ R z →
  Top.aux_sym_10258 D₁ D α z → ∃ (T' : aux_sym_6157) (m' : T'.aux_sym_6412) (e : Ext m₁ m') (L : aux_sym_8736 T T'), T'.complexDef_576 ∧ aux_sym_7035 m' R ∧ aux_sym_899 m' (F R) m L ∧ L.b ≤ F R ∧
    (∀ y, o.pr (L.l y) = aux_sym_4062 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.aux_sym_235 j f → D₁.aux_sym_8435 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def aux_sym_10087 : Prop := auxDef_7364 fun D _ 𝔱 R => ∃ e : Module.Basis (Fin D.n) ℂ (aux_sym_3583 D.n ℂ), (∀ i j, aux_sym_1701 (F R) (e i j)) ∧ ∀ i,
  (∀ h ∈ aux_sym_13 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : aux_sym_5046 D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ aux_sym_13 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def auxDef_1136 : Prop := ∀ D 𝔱 R, One D 𝔱 → aux_sym_3305 D D.y₀ 𝔱 R → ∃ ρ : AuxNs64.aux_sym_9152 D 𝔱, aux_sym_5292 ρ (F R)
def auxDef_4967 : Prop := auxDef_7364 fun _ c 𝔱 R => ∀ U, finrankDef_2 c 𝔱 U → ∃ D₁ h_step_7904 φ z, AuxNs3273 c 𝔱 U D₁ h_step_7904 φ z ∧ aux_sym_3305 D₁ D₁.y₀ h_step_7904 (F R) ∧
  AuxNs4330 (F R) (φ.map Int.cast) ∧ auxDef_6426 ℝ (F R) z
def auxDef_3777 : Prop := ∀ D R, aux_sym_2788 D R → (∃ c, D.aux_sym_3590 c ∧ auxDef_6426 ℝ (F R) c) ∧ (Top.auxDef_13952 D → ∃ 𝔱, aux_sym_3305 D D.y₀ 𝔱 (F R))
def aux_sym_6966 : Prop := ∀ D R e, aux_sym_2788 D R → aux_sym_2962.submoduleDef_111 D e → (∀ i j, aux_sym_1701 (F R) (e i j : ℂ)) ∧ ∃ (k : ℕ) (a : Fin k → ℂ) (Y : Fin k → aux_sym_5046 D.n ℤ),
  (∀ i, aux_sym_1701 (F R) (a i)) ∧ (∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) ∧ e.map Complex.ofReal = ∑ i, a i • aux_decl_38 (aux_sym_3395 (Y i))
def aux_sym_8992 : Prop := auxDef_7364 fun _ c 𝔱 R => ∃ d ≤ F R, 0 < d ∧ aux_sym_2295.AuxStruct27 c 𝔱 d
def auxDef_6954 : Prop := auxDef_2177 fun _ m R => Ab (F R) fun _ V => aux_sym_2206.aux_sym_9015.aux_sym_10408 m V
def AuxNs6120 : Prop := aux_sym_7398 S fun D C R => ∀ k : ℕ, (∀ i, D.AuxStruct153 3 k fun y => C.θ 3 y i) → ∀ (σ : ℂ ≃+* ℂ) x x' x'' u u'' α β, (∀ a ∈ aux_sym_10787 (F R), σ a = a) →
  D.AuxNs199 D α → D.AuxNs199 D β → C.AuxNs1714 σ x x' u → C.AuxNs1714 σ (aux_sym_79 α x) x'' u'' → aux_sym_5838 u u'' α β → ∀ i j,
    σ (C.θ 3 (aux_sym_79 α x) i / (D.aux_sym_9256 (aux_decl_38 α) x ^ k * C.θ 3 x j)) = C.θ 3 (aux_sym_79 β x') i / (D.aux_sym_9256 (aux_decl_38 β) x' ^ k * C.θ 3 x' j)
def aux_sym_941 : Prop := aux_sym_7398 S fun _ C R => ∀ M, AuxNs34 M R → AuxStruct196 C M (F R)

def auxDef_5076 : Prop := auxDef_6553 fun _ m R => Ab (F R) fun p V => AuxStruct77 m V p
def auxDef_11869 : Prop := aux_sym_7398 S fun D C R => Ab (F R) fun p V => ∀ h y, aux_sym_7922.aux_sym_9507 C y → auxDef_8790 (p := p) ⟨V, h⟩ C y → ∃ s, ∀ Q ∈ auxDef_501 D.n p, aux_sym_7922.aux_sym_3254 V C Q s y
def auxDef_10502 : Prop := aux_sym_7398 S fun D C R => ∃ q ≤ F R, 0 < q ∧ Ab (F R) fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, aux_sym_7922.aux_sym_7644 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, aux_sym_10430 D D q α ∧ aux_sym_7922.aux_sym_7644 ⟨V, h⟩ C (aux_sym_79 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (auxDef_8790 ⟨V, h⟩ C (aux_sym_79 α y) → auxDef_8790 ⟨V, h⟩ C y)
def auxDef_5530 : Prop := aux_sym_7398 S fun _ C R => ∃ Q ≤ F R, 0 < Q ∧ Ab (F R) fun p V => ∀ h s y, aux_sym_7922.aux_sym_3254 V C Q s y → auxDef_8790 (p := p) ⟨V, h⟩ C y
def complexDef_179 : Prop := aux_sym_6624 S fun D C M T o m R => M = 3 → ∀ (σ : ℂ ≃+* ℂ) y y' u N A, (∀ a ∈ aux_sym_10787 R, σ a = a) → C.AuxNs1714 σ y y' u → 0 < N →
  aux_sym_7922.AuxNs5727 (D' := D) o 1 N A → m.AuxNs34 A → aux_sym_2711 (3 * N) (u (3 * N)) 1 → ∃ Φ, T.AuxNs6449 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    (∀ f ∈ T.aux_sym_35 A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧ ∀ x x' v, C.AuxNs1714 σ (aux_sym_7922.aux_sym_283 o 1 x) (aux_sym_7922.aux_sym_283 o 1 x') v → aux_sym_2711 (3 * N) (v (3 * N)) 1 →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.aux_sym_8306 σ Φ A x x'
def complexDef_243 : Prop := aux_sym_6624 S fun D C M T o m R => (∀ y, D.aux_sym_3590 y → auxDef_6426 ℝ R y → ∃ x, o.pr x = y ∧ aux_sym_2741 m (F R) x) ∧ aux_sym_10112 (F R) fun p v => AuxStruct77 m v.V p ∧
  (∀ x, auxDef_8790 v C (o.pr x) ↔ ∃ t : ℂˣ, m.aux_sym_3628 v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → aux_decl_1001 v o m m.Γ {y | aux_sym_3254 v C h y}) ∧
  (M = 3 → (∀ y y', AuxNs6498.aux_sym_5458 v C 3 0 y y' ↔ ∃ i, AuxStruct76 v C i y ∧ AuxStruct76 v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.aux_sym_235 j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.aux_sym_3628 v.V x → (aux_sym_3254 v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → auxDef_11428 v o (M * N) j A → m.aux_sym_9612 v.V A → AuxNs5212 v C (M * N) j ∧
    (∀ x x', AuxNs6498.aux_sym_5458 v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.aux_sym_2711 v.V A (t • x) (t' • x')) ∧
    ∀ i f, aux_sym_5701 v C (3 * N) i f → aux_decl_1001 v o m A {y | AuxStruct76 v C i y ∧ v.V.valuation (f y) = 1}

def aux_sym_4453 : Prop := ∀ D 𝔱 (ρ : AuxNs64.aux_sym_9152 D 𝔱) M R, aux_sym_2788 D R → aux_sym_5292 ρ R → AuxNs34 M R → Ab (F R) fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* aux_sym_5046 D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.aux_sym_5807 M, μ g = aux_sym_3395 γ.1) → (∀ γ ∈ D.aux_sym_5807 M, aux_sym_3395 γ.1 ∈ Set.range μ) →
      aux_sym_2733 Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → aux_sym_10430 D D d η → η * η' = 1 → Commute η (aux_sym_3395 ρ.ω) →
    AuxNs104 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def auxDef_2600 : Prop := auxDef_11845 S fun _ _ _ _ _ _ m R => Ab (F R) fun _ V => m.auxDef_5809 V
def aux_sym_8862 : Prop := auxDef_11845 S fun D 𝔱 ρ M T o m R => ∃ (d : ℕ) (x : T.X), d ≤ F R ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ aux_sym_2741 m (F R) x ∧ Ab (F R) fun p V => AuxStruct77 m V p ∧ m.auxDef_5809 V ∧ m.aux_sym_3628 V x ∧ (∀ σ, aux_sym_2733 m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    (AuxNs4126 (aux_sym_10787 (F R)) V p → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), AuxNs64.aux_sym_6687 r →
      (∀ j, AuxNs104 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, AuxNs64.AuxStruct302 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) = (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) ^ p)
def auxDef_144 : Prop := auxDef_11845 S fun _ 𝔱 ρ M T o m R => AuxStruct50 (F R) fun r _ => aux_sym_10112 (F r) fun p v => ∀ (δ : Fin T.n → T.G) Δ, aux_sym_3000.AuxStruct114 o (aux_sym_9512 _ r M) Δ →
  (∀ j, AuxNs104 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, AuxNs693.aux_sym_11009 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, aux_sym_3000.AuxNs34 m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ
def AuxNs5946 : Prop := auxDef_11845 S fun D _ _ M _ o m R => AuxStruct50 (F R) fun r _ => AuxNs313 (F r) D.y₀ o m M r

def coprimeDef_10 : Prop := aux_sym_6624 S fun D _ M T o m R => (∀ r N U, ∃ Δ Δ', aux_sym_3000.AuxStruct114 o (aux_sym_9512 D r N) Δ ∧ aux_sym_3000.AuxStruct114 o (auxDef_8318 r N U) Δ') ∧ (aux_sym_10112 (F R) fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, auxDef_11428 v o (M * N) j A ∧ aux_sym_3000.AuxNs34 m A ∧ (j = 0 → N ∈ auxDef_501 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → aux_sym_10430 D D d (o.mat η) → auxDef_11428 v o (M * N * d ^ 2) j A' → A' ≤ aux_sym_4629 η A) ∧
  ∀ c 𝔱, aux_sym_3305 D c 𝔱 R → aux_sym_10112 (F R) fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → auxDef_11428 v o (M * N) j A → aux_sym_6522 v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.aux_sym_35 A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def coprimeDef_20 : Prop := aux_sym_6624 S fun _ C M T o m R => aux_sym_10112 (F R) fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → AuxStruct247 C o m M σ u Ψ →
  N.Coprime p → auxDef_11428 v o (M * N) j A → (∀ f, Ψ f ∈ T.aux_sym_35 A ↔ f ∈ T.aux_sym_35 A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.aux_sym_35 A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → aux_sym_9214 v N j (aux_sym_3395 (u (N * p ^ j)) * o.mat d) (o.mat d' * aux_sym_3395 (u (N * p ^ j)))
def primeDef_125 : Prop := ∀ (D : AuxStruct54) M R, aux_sym_2788 D R → AuxNs34 M R → D.AuxNs458 ⊤ D.y₀ → ∃ N₀ ≤ F R, 0 < N₀ ∧ ∀ p (v : aux_sym_360 p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → aux_sym_10430 D D (p ^ i) δ → AuxNs6498.Eqv p 3 δ 1 → p ≠ 3 → aux_sym_2902.aux_sym_7879 D u u' → (∀ z : aux_sym_5046 D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → aux_sym_2711 N (u N * z) (z * u N)) → (∀ N, 0 < N → aux_sym_8668 v M 1 (N * N₁) 0 δ u → AuxNs6498.Eqv p N δ (aux_sym_3395 (u N))) ∧
    ((∀ j, aux_sym_8668 v M 1 1 j δ u) → ∀ j, aux_sym_10349 v D j δ (aux_sym_3395 (u (p ^ j))))
def coprimeDef_5 : Prop := ∀ D 𝔱 R, One D 𝔱 → aux_sym_3305 D D.y₀ 𝔱 R → AuxStruct50 (F R) fun p _ => ∀ u u' j, aux_sym_2902.aux_sym_7879 D u u' → (∀ a ∈ 𝔱, aux_sym_2902.aux_sym_6097 u a a) →
  ∃ (d : ℕ) (θ : aux_sym_5046 D.n ℚ) (B : aux_sym_5046 D.n ℤ), d.Coprime p ∧ aux_sym_10430 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - aux_sym_3395 (u (p ^ j))) = (p ^ j : ℚ) • aux_sym_3395 B
def coprimeDef_26 : Prop := aux_sym_6624 S fun D C M _ o m R => aux_sym_10112 (F R) fun p v => (∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v C y → auxDef_8790 v C (aux_sym_79 α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ auxDef_501 D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → auxDef_11428 v o (M * N) 0 A → m.aux_sym_9612 v.V A) → ∀ η, aux_sym_10430 D D d (o.mat η) → aux_sym_7328 m v.V (.zpowers η)
def auxDef_8432 : Prop := ∀ D (C : D.AuxNs171) 𝔱 R, One D 𝔱 → C = S.C D → aux_sym_3305 D D.y₀ 𝔱 R → coprimeDef_31 (F R) C D.y₀ 𝔱
def auxDef_14125 : Prop := ∀ D (C : D.AuxNs171) 𝔱 R, One D 𝔱 → C = S.C D → aux_sym_3305 D D.y₀ 𝔱 R → AuxStruct50 (F R) fun _ v => aux_sym_5412 v C D.y₀
def auxDef_3463 : Prop := aux_sym_8250 S fun _ C c 𝔱 R => AuxNs3567 (F R) C c 𝔱
def primeDef_43 : Prop := aux_sym_6624 S fun D C M _ o m R => ∀ c 𝔱 r, aux_sym_3305 D c 𝔱 R → AuxNs3567 R C c 𝔱 → r.Prime → r ≤ R → AuxNs313 R c o m M r → auxDef_6134 (F R) c 𝔱 o m
def auxDef_3265 : Prop := aux_sym_8223 S fun _ C c 𝔱 M _ o m R => AuxStruct50 (F R) fun r _ => ∀ U, finrankDef_2 c 𝔱 U → submoduleComplexCoeffDef r (F r) C c o m M r U
def auxDef_3736 : Prop := aux_sym_8223 S fun _ _ c _ M _ o m R => AuxStruct50 (F R) fun r _ => AuxNs313 (F r) c o m M r
def auxDef_8135 : Prop := aux_sym_8223 S fun _ _ _ _ M _ o m R => AuxStruct50 (F R) fun p v => ∀ (N : ℕ) j A, N.Coprime p → auxDef_11428 v o (M * N) j A → m.aux_sym_9612 v.V A
def auxDef_191 : Prop := auxDef_7364 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → AuxStruct50 (F R) fun r _ => AuxStruct50 (F r) fun p v => (AuxNs235 v (S.C D) r (3 * m) c ⊤ ∧
  ∀ U, finrankDef_2 c 𝔱 U → AuxNs235 v (S.C D) r (3 * m) c U ∧ ∀ y ∈ D.aux_sym_179 U c, auxDef_8790 v (S.C D) y) ∧
    ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ finrankDef_2 c 𝔱 U → auxDef_9 v (S.C D) r (3 * m) (3 * M) c U
def coprimeDef_6 : Prop := auxDef_7364 fun D _ _ R => (aux_sym_10112 (F R) fun p v => ∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧ AuxStruct50 (F R) fun p v => ∀ M j : ℕ,
  M.Coprime p → AuxNs5212 v (S.C D) (3 * M) j ∧ AuxNs4222 v (S.C D) M j ∧ ∀ d : ℕ, d.Coprime p → aux_sym_9369 v (S.C D) (S.C D) (3 * M) j d
def auxDef_13535 : Prop := aux_sym_8223 S fun _ C c 𝔱 M T o m R => M = 3 → AuxStruct50 (F R) fun p v => ∀ s δ Φ x I τ w y, aux_sym_6522 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → aux_sym_10325 m v.V p s δ Φ x I τ → aux_sym_7418 m v.V τ w → m.aux_sym_3628 v.V y → (∀ γ ∈ m.Γ, aux_sym_7508 m v.V w (m.Γ ⊓ aux_sym_4629 δ m.Γ) (γ • y) →
    m.aux_sym_3628 v.V (s • δ • γ • y) ∧ aux_sym_7723 m v.V Φ (m.Γ ⊓ aux_sym_4629 δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, aux_sym_7508 m v.V w (m.Γ ⊓ aux_sym_4629 δ m.Γ) (γ • y) ∧
      AuxNs6498.aux_sym_2504 v C (o.mat (δ * γ)) (o.pr y)
def auxDef_10154 : Prop := auxDef_7364 fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → (aux_sym_10112 (F R) fun p v => ∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
  AuxStruct50 (F R) fun r _ => AuxStruct50 (F r) fun _ v => ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ

def finsetCardDef_5 : Prop := ∀ D c 𝔱 M R, aux_sym_3305 D c 𝔱 R → AuxNs34 M R → AuxStruct50 (F R) fun p v => ∀ δ, aux_sym_6522 v c 𝔱 δ → δ ∈ aux_decl_241 D p M δ ∧
  ∃ S : Finset (aux_sym_5046 D.n ℚ), S.card < 2 * p ^ aux_sym_3558 D.L D.y₀ ∧ ∀ β ∈ aux_decl_241 D p M δ, ∃ t ∈ S, t ∈ aux_decl_241 D p M δ ∧ ∃ γ ∈ D.aux_sym_5807 M, β = t * aux_sym_3395 γ.1
def auxDef_14079 : Prop := aux_sym_6624 S fun D _ M T o m R => ∀ c 𝔱, aux_sym_3305 D c 𝔱 R → AuxStruct50 (F R) fun p v => ∀ δ, aux_sym_6522 v c 𝔱 (o.mat δ) →
  o.mat δ ∈ aux_decl_241 D p M (o.mat δ) ∧ aux_sym_10649 m.Γ (o.mat ⁻¹' aux_decl_241 D p M (o.mat δ)) (2 * p ^ T.n)
def auxDef_13518 : Prop := aux_sym_6624 S fun D C M _ o m R => ∀ c 𝔱, aux_sym_3305 D c 𝔱 R → AuxNs3567 R C c 𝔱 → AuxStruct50 (F R) fun p v => ∀ δ η x (d : ℕ), aux_sym_6522 v c 𝔱 (o.mat δ) →
  o.pr x = c → m.AuxNs243 aux_sym_4014 x → d.Coprime p → aux_sym_10430 D D d (o.mat η) → m.aux_sym_3628 v.V (η • x) → ∃ η', aux_sym_10430 D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ aux_decl_241 D p M (o.mat δ) ∧ aux_sym_8003 m v.V p (η • x) (η' • x)
def auxDef_4493 : Prop := aux_sym_8250 S fun D C c 𝔱 R => AuxStruct50 (F R) fun _ v => ∀ δ, aux_sym_6522 v c 𝔱 δ →
  AuxNs6498.Stab v C 1 {β | ∃ γ ∈ D.aux_sym_5807 3, ∃ γ' ∈ D.aux_sym_5807 3, β = aux_sym_3395 γ'.1 * (δ * aux_sym_3395 γ.1)}
def auxDef_8688 : Prop := aux_sym_8223 S fun _ C c 𝔱 M T o m R => M = 3 → AuxStruct50 (F R) fun p v => ∀ δ x y i, aux_sym_6522 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.aux_sym_3628 v.V y → aux_sym_9823.AuxNs1737 m v.V p δ x y → AuxNs6498.aux_sym_2504 v C (o.mat δ) (o.pr y)
def aux_sym_9228 : Prop := aux_sym_8223 S fun _ C c 𝔱 M _ o m R => M = 3 → AuxStruct50 (F R) fun _ v => ∀ δ, aux_sym_6522 v c 𝔱 (o.mat δ) → aux_sym_6570.aux_sym_4122 v C o m δ
def auxDef_12031 : Prop := auxDef_7364 fun D c 𝔱 R => ∃ (d : ℕ) (δ₀ : aux_sym_5046 D.n ℚ), d ≤ F R ∧ aux_sym_10430 D D d δ₀ ∧ aux_sym_79 δ₀ c = c ∧ ∀ p (v : aux_sym_360 p) m δ, p.Prime → ¬ p ∣ d →
  AuxNs104 v 𝔱 m (Complex.I • aux_sym_135 c) δ → aux_sym_79 δ c = c ∧ ∀ (s : AuxNs38) E (k : aux_sym_5046 s.N v.V), Frame s c E → E * aux_decl_38 δ₀ = k.map (↑) * E →
    ∃ g : aux_sym_5046 s.N v.V, (p : ℂ) • (E * aux_decl_38 δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def auxDef_5472 : Prop := aux_sym_8139 S fun D 𝔱 _ o m x R => ∀ ε, aux_sym_9993 (S.C D) o m ε → ∀ (s : AuxNs38) l (H : aux_sym_6671.aux_sym_7836.AuxNs4060 s.N l) μ N₀ K
  (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), auxDef_10180 s H μ → aux_sym_270 s.L R → ∀ (p : ℕ) [Fact p.Prime], F R < p →
    ∀ (v : aux_sym_360 p) r m₀ δ, CoprimeStruct (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, AuxNs6498.AuxStruct302 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, AuxNs6498.AuxStruct248 v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

def auxDef_1078 : Prop := aux_sym_8139 S fun D 𝔱 _ o m x R => ∀ m₀ : ℕ, 0 < m₀ → m₀ ≤ R → ∃ r ≤ F R, r.Prime ∧ ¬ r ∣ 3 * m₀ ∧ aux_sym_10112 (F R) fun p v =>
  (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
    (AuxNs4126 (aux_sym_10787 (F R)) v.V p → ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ AuxNs4472 o m v.V p δ x)
def aux_sym_10 : Prop := aux_sym_6624 S fun D C M _ o m R => M = 3 → ∀ s K ε (W : aux_sym_2206.aux_sym_1752 D C s K) ψ l (H : aux_sym_6671.aux_sym_7836.AuxNs4060 s.N l) N, aux_sym_2206.aux_sym_5232 o m ε W ψ → aux_sym_10787 (F R) ≤ K →
  aux_sym_2206.aux_sym_6522 (aux_sym_2206.aux_sym_1752.AuxNs5052.act (W := W) (H := H) (N := N)) ∧ aux_sym_2206.aux_sym_6522 (aux_sym_2206.aux_sym_1752.AuxNs5052.aux_sym_10587 (W := W) (H := H) (N := N))
def auxDef_3853 : Prop := ∀ D R, aux_sym_2788 D R → Top.auxDef_13952 D → ∃ c ≤ F R, ∀ y k η, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).AuxNs1714 σ y y u → aux_sym_2711 N (u N) 1

end aux_sym_4729.M
