import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly141

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64
open Matrix MvPowerSeries aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

variable {T : aux_sym_6157} (m m' : T.aux_sym_6412) (V : ValuationSubring ℂ) (p : ℕ) (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[aux_sym_4014] T.R)
def aux_sym_9982 : ℕ := (m'.Γ.comap (MulAut.conj g).toMonoidHom).relIndex m.Γ
structure aux_sym_2857 : Prop where
  aux_sym_1573 : T.complexDef_576 ∧ AuxStruct77 m V p ∧ AuxStruct77 m' V p ∧ m.auxDef_5809 V
  pb : aux_sym_5800 s g Φ ∧ s.1 ∈ aux_sym_4014 ∧ V.valuation (s.1 * p ^ T.k) = 1
  le : aux_sym_9982 m' m g⁻¹ ≤ p + 1
def aux_sym_9112 (x : T.X) : Prop := m.aux_sym_3628 V x ∧ m'.aux_sym_3628 V (s • g • x)
abbrev aux_sym_5578 : Set T.R := .range fun j => Φ (m'.z j)
def auxDef_8308 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) V p s g Φ, aux_sym_2857 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) ∧
  (∀ w, m'.AuxNs417 V (aux_sym_6869 Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) → m.AuxNs417 V w ∧ aux_sym_5128 V fun K π =>
    aux_sym_644 (aux_sym_10258 T K (aux_sym_5578 m' Φ)) (aux_sym_10258 T K (aux_sym_5578 m' Φ ∪ .range m.z)) w p (aux_decl_458 T π) fun i => T.ι (m.z i)) ∧
  ∀ x, aux_sym_9112 m m' V s g x → ∃ w, m'.AuxNs417 V (aux_sym_6869 Φ w) ∧ ∃ i, w.valuation (T.ι (m.z i)) = 1
def auxDef_9282 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) V p s g Φ x, aux_sym_2857 m m' V p s g Φ → aux_sym_9112 m m' V s g x → ∀ N ∈ T.Op,
  (N.subgroupOf m'.Γ).Normal → (∀ γ ∈ N, γ ∈ m'.Γ → g⁻¹ * γ * g ∈ m.Γ) → p ∣ N.relIndex m'.Γ
variable {κ κ' : Type} [Field κ] [Field κ'] {m m' V}
def aux_sym_6687 (r : m.A V ⊤ →+* κ) : Prop := (∀ a, r a = 0 ↔ a ∈ m.aux_sym_251 V ⊤) ∧ ∀ b, ∃ a a', b = r a / r a'
def aux_sym_5491 (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (i : m.κ) : m.A V ⊤ := ⟨m.z i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
variable (r : m.A V ⊤ →+* κ) (r' : m'.A V ⊤ →+* κ') (φ : κ' →+* κ)
def aux_sym_9604 (j : ℕ) (b : κ) : Prop := ∃ (d : ℕ) (a a' : m.A V ⊤), T.aux_sym_235 (d + j) a.1 ∧ T.aux_sym_235 d a'.1 ∧ r a' ≠ 0 ∧ b * r a' = r a
def aux_sym_5586 (τ : T.R →ₐ[aux_sym_4014] AuxNs30 T ℂ) : Prop := ∀ a', aux_sym_4592 V (τ (Φ a'.1)) ∧ ∀ a b, φ (r' a') * r b = r a → aux_sym_10453 V (τ (Φ a'.1 * b.1 - a.1))
def aux_sym_1905 (N : ℕ) : Prop := (∀ j, aux_sym_9604 r 1 (φ (r' (aux_sym_5491 m' V j)))) ∧ AuxNs6552 φ.fieldRange ⊤ N ∧
  φ '' (r' '' {a | a.1 ∈ T.aux_sym_2745 V ⊤}) = r '' {a | a.1 ∈ T.aux_sym_2745 V ⊤}
structure aux_sym_8188 : Prop where
  pb : aux_sym_5800 s g Φ
  aux_sym_734 : ∃ w, m.AuxNs417 V w ∧ m'.AuxNs417 V (aux_sym_6869 Φ w) ∧ ∀ a' a b, φ (r' a') * r b = r a ↔ w.valuation (T.ι (Φ a'.1 * b.1 - a.1)) < 1
  aux_sym_7426 : aux_sym_1905 r r' φ p
  ins : (∀ y, y ^ p ∈ φ.range) ∧ ¬ Function.Surjective φ
  int : ∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))
  reg : ∀ γ ∈ m.Γ, ∀ γ' ∈ m'.Γ, ∀ Φ' x I τ, aux_sym_5800 s (γ' * g * γ) Φ' → auxDef_1495 m V x I τ → m'.aux_sym_3628 V (s • (γ' * g * γ) • x) →
    aux_sym_5586 Φ' r r' φ τ
def auxDef_13107 (P : ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) (V : ValuationSubring ℂ) (_ : ℕ) (κ κ' : Type) [Field κ] [Field κ'],
    (m.A V ⊤ →+* κ) → (m'.A V ⊤ →+* κ') → Prop) : Prop := ∀ T m m' V p (κ κ' : Type) [Field κ] [Field κ'] r r',
  AuxStruct77 m V p → AuxStruct77 m' V p → aux_sym_6687 r → aux_sym_6687 r' → P T m m' V p κ κ' r r'
def auxDef_9754 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) V p s g Φ, aux_sym_2857 m m' V p s g Φ → (∀ i, IsIntegral (m'.A V ⊤) (Φ.symm (m.z i))) →
  ∀ f, T.ι f ∈ aux_sym_10258 T ⊤ (.range m.z ∪ aux_sym_5578 m' Φ) → (∀ w, m'.AuxNs417 V (aux_sym_6869 Φ w) → (∃ i, w.valuation (T.ι (m.z i)) = 1) →
    m.AuxNs417 V w ∧ T.ι f ∈ w ∧ aux_sym_5128 V fun K π => ∀ y ∈ aux_sym_10258 T K (.range m.z ∪ aux_sym_5578 m' Φ), y ∈ w →
      ∃ a ∈ aux_sym_10258 T K (.range m.z), w.valuation (y - a) ≤ w.valuation (aux_decl_458 T π)) →
  ∀ x I τ, auxDef_1495 m V x I τ → m'.aux_sym_3628 V (s • g • x) → aux_sym_4592 V (τ f)
def aux_sym_7729 : Prop := auxDef_13107 fun _ m m' V p _ _ _ _ r r' => ∀ s g Φ s' Φ' x x', aux_sym_2857 m m' V p s g Φ → aux_sym_2857 m' m V p s' g⁻¹ Φ' →
  aux_sym_9112 m m' V s g x → aux_sym_9112 m' m V s' g⁻¹ x' → ∃ φ, aux_sym_8188 p s g Φ r r' φ
def auxDef_10406 : Prop := auxDef_13107 fun T m m' V _ _ κ' _ _ r r' => ∀ (m'' : T.aux_sym_6412) (h_step_54886 : Type) [Field h_step_54886] (r'' : m''.A V ⊤ →+* h_step_54886)
  s g Φ φ x I τ Φ' (φ' : h_step_54886 →+* κ') I' τ', aux_sym_5800 s g Φ → auxDef_1495 m V x I τ → aux_sym_5586 Φ r r' φ τ → auxDef_1495 m' V (s • g • x) I' τ' →
    aux_sym_5586 Φ' r' r'' φ' τ' → aux_sym_5586 (Φ'.trans Φ) r r'' (φ.comp φ') τ
def auxDef_13882 : Prop := auxDef_10322 fun T m V _ => ∀ w, m.AuxNs417 V w → ∀ E : Finset T.R, (∀ f ∈ E, T.ι f ∈ w) → ∃ a : m.A V ⊤,
  a ∉ m.aux_sym_251 V ⊤ ∧ ∀ x, (∀ i, T.ev x (m.z i) ∈ V) → V.valuation (T.ev x a.1) = 1 → ∃ γ ∈ m.Γ, ∀ f ∈ E, T.ev (γ • x) f ∈ V ∧
    (V.valuation (T.ev (γ • x) f) < 1 ↔ w.valuation (T.ι f) < 1)

def aux_decl_266 {σ R : Type} [CommRing R] (i : σ) (F : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun μ => (μ i + 1) * coeff (μ + .single i 1) F
structure aux_sym_10287 (c : m.κ →₀ ℕ) (I : aux_sym_6119 m) (D : Fin (T.n + 1) → Derivation ℤ κ κ) : Prop where
  dual : (of fun i b => D i (r (aux_sym_5491 m V (I b)))) = 1
  span : ∀ (L : Type) [Field L] (χ : κ →+* L) (δ : κ →+ L), (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
    ∀ y, δ y = ∑ i, δ (r (aux_sym_5491 m V (I i))) * χ (D i y)
  jac : ∀ (I' : aux_sym_6119 m) (J J' : m.A V ⊤), J.1 = m.J I → J'.1 = m.J I' → r J' = r J * (of fun i b => D i (r (aux_sym_5491 m V (I' b)))).det ^ T.k
  aux_sym_7523 : ∀ j y, aux_sym_9604 r j y → ∑ i, r (aux_sym_5491 m V (I i)) * D i y = j * y
  ker : ∀ y, (∀ i, D i y = 0) ↔ ∃ y', y = y' ^ p
  reg : ∀ i (a h : m.A V ⊤), h.1 = aux_sym_260 m c I → ∃ (N : ℕ) (b : m.A V ⊤), r h ^ N * D i (r a) = r b ∧ ∀ x τ, T.ev x h.1 ≠ 0 →
    aux_sym_3296 m x I τ → τ h.1 ^ N * aux_decl_266 i (τ a.1) = τ b.1
def derivationLinIndepPrimeDef : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (r : ℕ) (y : Fin r → κ)
  (D : Fin r → Derivation ℤ κ κ), (of fun i b => D i (y b)) = 1 →
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) ∧
    ((∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) → ∀ x, (∀ i, D i x = 0) → ∃ x', x = x' ^ p)
def auxDef_7453 : Prop := auxDef_13107 fun T m _ V p _ _ _ _ r _ => T.complexDef_576 → ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = aux_sym_260 m c I → r h ≠ 0 → ∃ D, aux_sym_10287 p r c I D
def AuxNs6120 : Prop := auxDef_13107 fun _ m _ V _ κ _ _ _ r _ => ∀ c ∈ m.χ, ∀ I (h : m.A V ⊤), h.1 = aux_sym_260 m c I → ∀ b : κ,
  (∀ O : ValuationSubring κ, (∀ a, r a ∈ O) → O.valuation (r h) = 1 → (∀ y ∈ O, ∃ a a', O.valuation (r a') = 1 ∧ y * r a' = r a) →
    b ∈ O) → ∃ (N : ℕ) (a : m.A V ⊤), r h ^ (N + 1) * b = r a
def auxDef_2537 : Prop := auxDef_13107 fun T m m' V _ κ κ' _ _ r r' => T.complexDef_576 → m.auxDef_5809 V → m'.auxDef_5809 V → ∀ χ : κ' →+* κ, aux_sym_1905 r r' χ 1 →
  ∃ θ, θ ≠ 0 ∧ aux_sym_9604 r 0 θ ∧ ∀ j, r.IsIntegralElem (θ * χ (r' (aux_sym_5491 m' V j)))
def auxDef_692 : Prop := auxDef_13107 fun T m m' V p κ κ' _ _ r r' => T.complexDef_576 → m.auxDef_5809 V → m'.auxDef_5809 V → ∀ φ : κ' →+* κ, aux_sym_1905 r r' φ (p ^ T.n) →
  (∀ j l, ∃ y, φ (r' (aux_sym_5491 m' V j) / r' (aux_sym_5491 m' V l)) = y ^ p) → ∃ χ : κ' →+* κ, aux_sym_1905 r r' χ 1 ∧ (∀ y, aux_sym_9604 r' 0 y → χ y ^ p = φ y) ∧
    (∀ j, r.IsIntegralElem (χ (r' (aux_sym_5491 m' V j)))) ∧ ∀ i, (χ.comp r').IsIntegralElem (r (aux_sym_5491 m V i))
def ringHomDef_169 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) K π s, m.AuxNs111 K → ∃ (d : ℕ) (D : T.R), T.aux_sym_235 d D ∧ ∀ K' V p, K ≤ K' → m.AuxNs111 K' →
  m.aux_sym_8606 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), aux_sym_6687 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, aux_sym_9604 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.aux_sym_235 (d + j) a.1 ∧ r D' * b = r a
def complexDef_424 (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (d : ℕ) (S : Set T.X) : Prop :=
  ∀ a : m.A V ⊤, T.aux_sym_235 d a.1 → (∀ x ∈ S, V.valuation (T.ev x a.1) < 1) → a ∈ m.aux_sym_251 V ⊤
def auxDef_3881 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) (d : ℕ) (S : Set T.X), (∀ x ∈ S, m.AuxNs243 aux_sym_4014 x) →
  (∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) →
    ∃ S₀ ⊆ S, S₀.Finite ∧ aux_sym_3372 fun _ V => complexDef_424 m V d S₀ ∧ ∀ x ∈ S₀, m.aux_sym_3628 V x
def aux_sym_3127 (m : T.aux_sym_6412) (x : T.X) (v : Fin T.n → T.R →ₗ[aux_sym_4014] ℂ) : Prop := (∀ i f f', v i (f * f') = T.ev x f * v i f' + T.ev x f' * v i f) ∧
  ∀ (c₀ : ℂ) (c : Fin T.n → ℂ), (∀ j, c₀ * T.ev x (m.z j) + ∑ i, c i * v i (m.z j) = 0) → c = 0
structure AuxStruct302 (r : m.A V ⊤ →+* κ) (x : T.X) (s : Fin T.n → ℂˣ) (δ : Fin T.n → T.G) (Φ : Fin T.n → T.R ≃ₐ[aux_sym_4014] T.R)
    (φ : Fin T.n → κ →+* κ) : Prop where
  pf : ∀ j, aux_sym_8188 p (s j) (δ j) (Φ j) r r (φ j)
  fix : m.aux_sym_3628 V x ∧ ∀ j, s j • δ j • x = x ∧ ∀ i, Commute (δ i) (δ j)
  tg : ∃ (v : _) (l : Fin T.n → Fin T.n → ℂ), aux_sym_3127 m x v ∧ ∀ j i, (∀ f, v i (Φ j f) = l j i * v i f) ∧
    V.valuation (l j i) = if i = j then V.valuation p else 1
def listProdDef : Prop := auxDef_13107 fun T m _ V p _ _ _ _ r _ => T.complexDef_576 → ∀ x s δ Φ φ, AuxStruct302 p r x s δ Φ φ → (∀ i j, Commute (φ i) (φ j)) ∧
  aux_sym_1905 r r (List.ofFn φ).prod (p ^ T.n) ∧ ∀ j l, ∃ y, (List.ofFn φ).prod (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) = y ^ p
def auxDef_8735 : Prop := auxDef_13107 fun T m _ V p _ _ _ _ r _ => T.complexDef_576 → m.auxDef_5809 V → ∀ x s δ Φ φ, AuxStruct302 p r x s δ Φ φ → ∀ (d : ℕ) (D : m.A V ⊤) S,
  r D ≠ 0 → (∀ b, aux_sym_9604 r 1 b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.aux_sym_235 (d + 1) a.1 ∧ r D * b = r a) → complexDef_424 m V (d + 2) S →
  (∀ y ∈ S, m.aux_sym_3628 V y ∧ (∀ i, V.valuation (T.ev y (m.z i) ^ p - T.ev y (m.z i)) < 1) ∧
    ∀ j, ∃ γ ∈ m.Γ, ∃ γ' ∈ m.Γ, s j • (γ' * δ j * γ) • y = y) →
  ∀ j l, (List.ofFn φ).prod (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) = (r (aux_sym_5491 m V j) / r (aux_sym_5491 m V l)) ^ p

end aux_sym_6671.AuxNs64
