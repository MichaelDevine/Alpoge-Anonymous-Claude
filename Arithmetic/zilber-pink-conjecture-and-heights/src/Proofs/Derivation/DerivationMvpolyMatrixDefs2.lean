import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly141

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_67
open Matrix MvPolynomial aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157
open aux_sym_9078 (aux_sym_5591)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_sym_3395 aux_decl_38)

structure aux_sym_3344 where
  Y : Type
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [aux_sym_2804 : IsIntegrallyClosed H]
  ev : Y → H →ₐ[ℂ] ℂ
  cm : Set Y
  den : ∀ f, (∀ y ∈ cm, ev y f = 0) → f = 0
  n : ℕ
  d : Fin n → Derivation ℂ H H
  G : Type
  [grp : Group G]
  [act : MulAction G Y]
  π : G →* (H ≃ₐ[ℂ] H)
  aux_sym_2015 : ∀ g f y, ev (g • y) (π g f) = ev y f
  fld_1493 : ∀ g : G, ∀ y ∈ cm, g • y ∈ cm
  j : G → H
  ch : ∀ g, ∃ A : Matrix (Fin n) (Fin n) H, A.det = j g ∧ ∀ f p, d p (π g f) = ∑ q, A p q * π g (d q f)
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
attribute [instance] aux_sym_3344.ring aux_sym_3344.dom aux_sym_3344.alg aux_sym_3344.aux_sym_2804 aux_sym_3344.grp aux_sym_3344.act
namespace aux_sym_3344
variable (a : aux_sym_3344)
def AuxStruct153 (A : Subgroup a.G) (w : ℕ) (f : a.H) : Prop := ∀ g ∈ A, a.j g ^ w * a.π g f = f
def aux_decl_357 (f : Fin (a.n + 1) → a.H) : a.H :=
  (Matrix.of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H).det
structure AuxStruct50 (Γ : Subgroup a.G) (w : ℕ) {κ : Type} (θ : κ → a.H) : Prop where
  op : Γ ∈ a.Op ∧ 0 < w
  full : ∀ i f, a.AuxStruct153 Γ (w * i) f ↔ ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous i ∧ f = aeval θ P
  alg : ∀ y ∈ a.cm, ∀ i l, a.ev y (θ i) / a.ev y (θ l) ∈ aux_sym_4014
  aux_sym_7043 : ∀ I, ∃ Q : MvPolynomial κ aux_sym_4014, Q.IsHomogeneous ((a.n + 1) * w + 1) ∧ a.aux_decl_357 (θ ∘ I) ^ w = aeval θ (map (algebraMap aux_sym_4014 ℂ) Q)
  wz : ∀ y, ∃ I, a.ev y (θ (I 0) * a.aux_decl_357 (θ ∘ I)) ≠ 0
def AuxNs3202 (k : ℕ) : Prop := (∃ (Γ : _) (w r e : ℕ) (θ : Fin r → a.H), a.AuxStruct50 Γ w θ ∧ k = w * (e + 1)) ∧ ∀ A ∈ a.Op,
  (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → a.H), a.AuxStruct50 Γ w θ) ∧ ∀ w (f : Option (Fin (a.n + 1)) → a.H), (∀ o, a.AuxStruct153 A w (f o)) →
    ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0
structure AuxNs5612 (Γ : Subgroup a.G) (w : ℕ) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) : Prop
    extends a.AuxStruct50 Γ w θ where
  idx : ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  aux_sym_6886 : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.AuxStruct153 A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  model : aux_sym_9078.F.AuxNs400 Set.univ (fun y i => a.ev y (θ i)) 𝒯
structure aux_sym_7954 (σ : ℂ ≃+* ℂ) (Γ : ℕ → Subgroup a.G) (ℛ : ℕ → a.Y → a.Y → Prop) : Prop where
  cof : ∀ A ∈ a.Op, ∃ N, 0 < N ∧ Γ N ≤ A
  tot : ∀ N, 0 < N → (∀ y, ∃ y', ℛ N y y') ∧ (∀ y', ∃ y, ℛ N y y') ∧
    ∀ y y', ℛ N y y' → (y ∈ a.cm ↔ y' ∈ a.cm) ∧ ∀ L, L ∣ N → ℛ L y y'
  lin : ∀ N, 0 < N → ∃ (w r : ℕ) (θ : Fin r → a.H) (B : Matrix (Fin r) (Fin r) ℂ), a.AuxStruct50 (Γ N) w θ ∧ B.det ≠ 0 ∧
    ∀ y y', ℛ N y y' → aux_sym_5591 (fun i => σ (a.ev y (θ i))) (B *ᵥ fun i => a.ev y' (θ i))
structure aux_sym_6097 (T : aux_sym_6157) where
  pt : ℂˣ × a.Y ≃ T.X
  g : a.G ≃* T.G
  sc : ∀ (s t : ℂˣ) y, s • pt (t, y) = pt (s * t, y)
  act : ∀ γ y, ∃ s : ℂˣ, pt (1, γ • y) = s • g γ • pt (1, y) ∧ s.1 = a.ev (γ • y) (a.j γ) ^ T.k
  op : ∀ A, A ∈ T.Op ↔ A.comap g.toMonoidHom ∈ a.Op
  can : T.complexDef_576 ∧ T.n = a.n
  aux_sym_5811 : ∀ b, ∃ f, ∀ y, a.ev y f = T.ev (pt (1, y)) b
  aux_sym_4243 : ∀ A ∈ a.Op, ∀ i f, a.AuxStruct153 A (T.k * i) f → ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R),
    (∀ e, T.aux_sym_235 i (b e) ∧ ∀ γ ∈ A, T.ρ (g γ) (b e) = b e) ∧ ∀ y, a.ev y f = ∑ e, c e * T.ev (pt (1, y)) (b e)
  aux_sym_5355 : ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e, a.AuxNs5612 Γ w θ 𝒯 → T.k = w * (e + 1) →
    ∃ (m : T.aux_sym_6412) (ε : m.κ ≃ (Fin (e + 1) → κ)), (∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ) ∧
      (∀ y i, T.ev (pt (1, y)) (m.z i) = ∏ l, a.ev y (θ (ε i l))) ∧ (∀ A ∈ 𝒯, A.card ≤ m.e) ∧
      (∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l) ∧
      ∃ E : Finset aux_sym_4014, ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.aux_sym_7954 σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
        (∀ y y', ℛ 1 y y' → aux_sym_5591 (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.AuxNs6449 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
          ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
            ∃ s : ℂˣ, T.aux_sym_8306 σ Φ A (pt (t, y)) (s • pt (t', y'))
end aux_sym_3344
def auxDef_14011 : Prop := ∀ (a : aux_sym_3344) (k : ℕ), a.AuxNs3202 k → ∃ T : aux_sym_6157, T.k = k ∧ Nonempty (a.aux_sym_6097 T)
def complexEventuallyNhdsDef_7 : Prop := ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (f b : (Fin n → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω → AnalyticOnNhd ℂ f Ω →
  AnalyticOnNhd ℂ b Ω → (∃ v ∈ Ω, b v ≠ 0) → (∀ v ∈ Ω, ∃ C : ℝ, ∀ᶠ u in nhds v, ‖f u‖ ≤ C * ‖b u‖) →
    ∃ h, AnalyticOnNhd ℂ h Ω ∧ ∀ v ∈ Ω, f v = b v * h v
def auxDef_12483 : Prop := ∀ (D D' : AuxStruct54) d α, aux_sym_10430 D D' d α → ∃ j ∈ D.aux_sym_4913, j⁻¹ ∈ D.aux_sym_4913 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ (D = D' → α ≍ (1 : aux_sym_5046 D.n ℚ) → j = 1) ∧
  (∀ f ∈ D'.aux_sym_4913, (fun y => f (aux_sym_79 α y)) ∈ D.aux_sym_4913) ∧ (∀ g g', D.AuxNs199 D g → D'.AuxNs199 D' g' → α * g = g' * α → ∀ y ∈ D.X,
    D'.aux_sym_9256 (aux_decl_38 g') (aux_sym_79 α y) * j y = j (aux_sym_79 g y) * D.aux_sym_9256 (aux_decl_38 g) y) ∧ ∀ (c : aux_sym_298.AuxStruct68 D) (c' : aux_sym_298.AuxStruct68 D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ),
      s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.aux_sym_4913) → ∀ y ∈ D.X, aux_sym_2902.aux_decl_357 c (fun i x => f i (aux_sym_79 α x)) y * j y = s * aux_sym_2902.aux_decl_357 c' (f ∘ Fin.cast e) (aux_sym_79 α y)
def AuxNs3205 : Prop := ∀ (D : AuxStruct54) (C : D.AuxNs171) M, 0 < M → 3 ∣ M → ∃ (T : aux_sym_6157) (o : AuxNs895 T D) (m : T.aux_sym_6412), Is o 1 C M m ∧
  AuxStruct23.aux_sym_7418 D M (C.θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin (C.r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * C.θ M y (ε i)
def auxDef_6873 : Prop := auxDef_14011 → complexEventuallyNhdsDef_7 → auxDef_12483 → auxDef_13342 ∧ AuxNs3205

def complexSumDef_27 : Prop := AuxNs64.auxDef_10322 fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.aux_sym_9612 V A → ∀ h ∈ m.A V ⊤, (∃ x, m.aux_sym_3628 V x ∧ V.valuation (T.ev x h) = 1) →
  ∀ (l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.aux_sym_35 A) →
    (∀ x, m.aux_sym_3628 V x → m.AuxNs243 aux_sym_4014 x → V.valuation (T.ev x h) = 1 → ∑ i, a i * T.ev x (f i) ∈ V) → ∀ c ∈ m.χ,
      ∃ (N r : ℕ) (a' : Fin r → V) (b : Fin r → m.B V A), ∀ x,
        T.ev x (m.aux_sym_176 c) ^ N * ∑ i, a i * T.ev x (f i) = ∑ i, (a' i).1 * T.ev x (b i).1
def auxDef_13838 : Prop := ∀ (T : aux_sym_6157) (D D' : AuxStruct54) (o : AuxNs895 T D) α (C : D'.AuxNs171) M₀ m M w, (∃ d, aux_sym_10430 D D' d α) → 0 < M₀ → 3 ∣ M₀ → Is o α C M₀ m →
  0 < M → 3 ∣ M → AuxStruct23.aux_sym_7418 D' M (C.θ M) w → ∀ A : Subgroup T.G, (∀ g, g ∈ A ↔ ∃ γ ∈ D'.aux_sym_5807 M, α * o.mat g = aux_sym_3395 γ.1 * α) →
    ∃ (b : (Fin T.k → Fin (C.r M)) → T.R) (s : T.X → ℂ),
    (∀ I, T.aux_sym_235 w (b I) ∧ b I ∈ T.aux_sym_35 A ∧ ∀ x, s x ≠ 0 ∧ T.ev x (b I) = s x * ∏ l, C.θ M (aux_sym_79 α (o.pr x)) (I l)) ∧
    ∀ j, ∀ f ∈ T.aux_sym_35 A, T.aux_sym_235 (w * j) f → ∃ P : MvPolynomial _ aux_sym_4014, P.IsHomogeneous j ∧ f = aeval b P

end aux_sym_6671.aux_sym_67
