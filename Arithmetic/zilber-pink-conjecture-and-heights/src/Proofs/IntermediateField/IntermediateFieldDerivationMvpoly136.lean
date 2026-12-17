import Proofs.MvPolynomial.MvpolyPolyMatrix238

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4702
open Matrix MvPolynomial
open scoped Classical

abbrev aux_sym_4014 := algebraicClosure ℚ ℂ
def aux_sym_10576 {X : Type} [MulAction ℂˣ X] (j : ℕ) (f : X → ℂ) : Prop := ∀ (s : ℂˣ) x, f (s • x) = s.1 ^ j * f x
structure aux_sym_6157 where
  X : Type
  [sc : MulAction ℂˣ X]
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra aux_sym_4014 R]
  [aux_sym_2804 : IsIntegrallyClosed R]
  ev : X → R →ₐ[aux_sym_4014] ℂ
  aux_sym_8744 : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, aux_sym_10576 j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  ind : ∀ s : Set R, LinearIndepOn aux_sym_4014 id s → LinearIndepOn ℂ (fun f x => ev x f) s
  Ω : Type
  [aux_sym_4696 : Field Ω]
  [h_step_42256 : Algebra R Ω]
  [aux_sym_4111 : IsFractionRing R Ω]
  F : Type
  [aux_sym_5389 : Field F]
  φ : F →+* Ω
  aux_sym_1453 : ∀ a, a ∈ φ.range ↔ ∃ (j : ℕ) (f g : R), aux_sym_10576 j (ev · f) ∧ aux_sym_10576 j (ev · g) ∧ a = algebraMap R Ω f / algebraMap R Ω g
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  aux_sym_1126 : ∀ (g : G) (s : ℂˣ) (x : X), g • s • x = s • g • x
  ρ : G →* (R ≃ₐ[aux_sym_4014] R)
  aux_sym_2867 : ∀ g f x, ev (g • x) (ρ g f) = ev x f
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
  aux_sym_10587 : ∀ f, ∃ A ∈ Op, ∀ g ∈ A, ρ g f = f
  n : ℕ
  k : ℕ
  kpos : 0 < k
  d : Module.Basis (Fin n) F (Derivation ℤ F F)
  ν : R
  aux_sym_5277 : ν ≠ 0 ∧ aux_sym_10576 1 (ev · ν)
  h : Fˣ
attribute [instance] aux_sym_6157.sc aux_sym_6157.ring aux_sym_6157.dom aux_sym_6157.alg aux_sym_6157.aux_sym_2804 aux_sym_6157.aux_sym_4696 aux_sym_6157.h_step_42256 aux_sym_6157.aux_sym_4111 aux_sym_6157.aux_sym_5389 aux_sym_6157.grp aux_sym_6157.act
namespace aux_sym_6157
variable (T : aux_sym_6157)
abbrev ι : T.R →+* T.Ω := algebraMap _ _
abbrev aux_sym_235 (j : ℕ) (f : T.R) : Prop := aux_sym_10576 j (T.ev · f)
def aux_sym_10069 (t : Fin T.n → T.F) : T.Ω := T.ι T.ν * T.φ (T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k)
def ext (Φ : T.R ≃+* T.R) : T.Ω ≃+* T.Ω := IsFractionRing.ringEquivOfRingEquiv Φ
def AuxNs6449 (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) : Prop := (∀ (a : aux_sym_4014) x, T.ev x (Φ (algebraMap aux_sym_4014 _ a)) = σ a) ∧
  (∀ j f, T.aux_sym_235 j f → T.aux_sym_235 j (Φ f)) ∧ ∀ t t' : Fin T.n → T.F, (∀ b, T.φ (t' b) = T.ext Φ (T.φ (t b))) → T.aux_sym_10069 t' = T.ext Φ (T.aux_sym_10069 t)
def complexDef_576 : Prop := ∀ g, T.AuxNs6449 (.refl ℂ) (T.ρ g).toRingEquiv
def aux_sym_35 (A : Subgroup T.G) : Set T.R := {f | ∀ g ∈ A, T.ρ g f = f}
def aux_sym_8306 (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) (A : Subgroup T.G) (x x' : T.X) : Prop := ∀ f ∈ T.aux_sym_35 A, T.ev x' (Φ f) = σ (T.ev x f)
def aux_decl_553 (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (τ : T.R →ₐ[aux_sym_4014] MvPowerSeries (Fin T.n) ℂ) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev x f) ∧ τ t₀ = .C (T.ev x t₀) ∧ ∀ b, τ (t b) = .C (T.ev x (t b)) + .X b
structure aux_sym_6412 where
  κ : Type
  [fin : Fintype κ]
  z : κ → T.R
  aux_sym_7014 : ∀ i, T.aux_sym_235 1 (z i)
  Γ : Subgroup T.G
  op : Γ ∈ T.Op ∧ ∀ A ∈ T.Op, A.relIndex Γ ≠ 0
  full : ∀ f, f ∈ T.aux_sym_35 Γ ↔ f ∈ Algebra.adjoin aux_sym_4014 (Set.range z)
  free : ∀ g ∈ Γ, ∀ (x : T.X) (s : ℂˣ), g • x = s • x → g = 1
  sep : ∀ A ∈ T.Op, A ≤ Γ → ∀ x x', T.aux_sym_8306 (.refl ℂ) (.refl _) A x x' → ∃ g ∈ A, x' = g • x
  e : ℕ
  χ : Finset (κ →₀ ℕ)
  aux_sym_9719 : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  aux_sym_8060 : ∀ w : κ → ℂ, (∃ x, w = fun i => T.ev x (z i)) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ aux_sym_4014, aeval z P = 0 → aeval w P = 0
  J : (Fin (T.n + 1) → κ) → T.R
  jac : ∀ I (t : Fin T.n → T.F), (∀ b, T.φ (t b) = T.ι (z (I b.succ)) / T.ι (z (I 0))) →
    T.ι (J I) = T.ι (z (I 0)) ^ (T.k * (T.n + 1)) * T.aux_sym_10069 t
  aux_sym_4195 : ∀ I, J I ∈ T.aux_sym_35 Γ
  aux_sym_8220 : ∀ x, ∃ I, T.ev x (z (I 0) * J I) ≠ 0 ∧ ∃! τ, T.aux_decl_553 x (z (I 0)) (fun b => z (I b.succ)) τ
attribute [instance] aux_sym_6412.fin
variable {T} (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ)
def aux_sym_6412.aux_sym_176 (c : m.κ →₀ ℕ) : T.R := c.prod fun i j => m.z i ^ j
def aux_sym_2745 (T : aux_sym_6157) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring T.R :=
  ((V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap aux_sym_4014 ℂ)).map (algebraMap aux_sym_4014 T.R)
def aux_sym_6412.A : Subring T.R := .closure ((T.aux_sym_2745 V K : Set T.R) ∪ Set.range m.z)
def aux_sym_6412.auxDef_5809 : Prop := ∀ i, ∃ (N : ℕ) (a : (m.κ →₀ ℕ) → m.A V ⊤), m.z i ^ N = ∑ c ∈ m.χ, (a c).1 * m.aux_sym_176 c
def aux_sym_6412.aux_sym_251 : Ideal (m.A V K) := .span {a | ∃ b : aux_sym_4014, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap aux_sym_4014 T.R b}
def aux_sym_6412.B (A : Subgroup T.G) : Subring T.R := .closure {f | f ∈ T.aux_sym_35 A ∧ IsIntegral (m.A V ⊤) f}
def aux_sym_6412.aux_sym_3628 (x : T.X) : Prop := (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, V.valuation (T.ev x (m.aux_sym_176 c)) = 1
def aux_sym_6412.aux_sym_2711 (A : Subgroup T.G) (x x' : T.X) : Prop := m.aux_sym_3628 V x ∧ m.aux_sym_3628 V x' ∧ ∀ f ∈ m.B V A, V.valuation (T.ev x f - T.ev x' f) < 1
def aux_sym_6412.aux_sym_9612 (A : Subgroup T.G) : Prop := ∃ l : m.A V ⊤ ≤ m.B V A, ∀ c ∈ m.χ, ∀ a : m.A V ⊤, a.1 = m.aux_sym_176 c →
  (Localization.awayMap (Subring.inclusion l) a).Etale ∧ (Localization.awayMap (Subring.inclusion l) a).Finite
def aux_sym_6412.AuxNs417 (w : ValuationSubring T.Ω) : Prop := ∀ a : m.A V ⊤, T.ι a.1 ∈ w ∧ (w.valuation (T.ι a.1) < 1 ↔ a ∈ m.aux_sym_251 V ⊤)
def aux_sym_6412.AuxNs111 : Prop := FiniteDimensional ℚ K ∧ ∀ s : Set T.R, s ⊆ m.A ⊤ K → LinearIndepOn (T.aux_sym_2745 ⊤ K) id s → LinearIndepOn aux_sym_4014 id s
def aux_sym_6412.AuxNs243 (x : T.X) : Prop := ∀ i, T.ev x (m.z i) ∈ K
structure aux_sym_6412.aux_sym_8606 (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ) (p : ℕ) : Prop where
  aux_sym_4978 : V.valuation p < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V
  aux_sym_9431 : (m.aux_sym_251 V ⊤).IsPrime
  aux_sym_10448 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.aux_sym_2745 V K' ≤ m.A V K'), a.1 = m.aux_sym_176 c →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth
  gen : (∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K), m.aux_sym_176 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)
  aux_sym_4076 : ∃ x, m.aux_sym_3628 V x
  aux_sym_4369 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.aux_sym_2745 V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
    a.1 = m.aux_sym_176 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale
  aux_sym_2410 : ∃ S, LinearIndepOn aux_sym_4014 id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.aux_sym_2745 V K') S
  aux_sym_9531 : let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    let A₀ := Subring.closure ((T.aux_sym_2745 V K : Set T.R) ∪ Set.range x)
    AlgebraicIndependent aux_sym_4014 x ∧ (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤,
      D.1 = Polynomial.aeval (∑ i, s i • m.z i) (minpoly A₀ (∑ i, s i • m.z i)).derivative →
        D ∉ m.aux_sym_251 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {∑ i, s i • m.z i}
def aux_sym_3372 (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def aux_sym_6412.AuxNs199 (m' : T.aux_sym_6412) (g : T.G) : Prop := (∀ f, T.ρ g f ∈ m'.B V ⊥ ↔ f ∈ m.B V ⊥) ∧ ∀ x, m'.aux_sym_3628 V (g • x) ↔ m.aux_sym_3628 V x
def aux_sym_6412.AuxNs215 (m' : T.aux_sym_6412) (p : ℕ) (g : T.G) (x : T.X) (w : ℤ) : Prop :=
  m.aux_sym_3628 V x ∧ ∃ s : ℂˣ, V.valuation s.1 = V.valuation p ^ (-w) ∧ m'.aux_sym_3628 V (s • g • x)
end aux_sym_6157

structure AuxNs895 (T : aux_sym_6157) (D : AuxStruct54) where
  pr : T.X → aux_sym_3583 D.n ℝ
  mat : T.G →* aux_sym_5046 D.n ℚ
  im : Set.range pr = D.X ∧ ∀ x x', pr x = pr x' ↔ ∃ s : ℂˣ, x' = s • x
  inj : Function.Injective mat ∧ ∀ α, α ∈ Set.range mat ↔ ∃ d, AuxNs6498.aux_sym_10430 D D d α
  eqv : ∀ g x, pr (g • x) = AuxNs6498.aux_sym_79 (mat g) (pr x)
  op : ∀ A, A ∈ T.Op ↔ ∃ M, 0 < M ∧ ∀ g, ∀ γ ∈ D.aux_sym_5807 M, mat g = AuxNs6498.aux_sym_3395 γ.1 → g ∈ A
  can : T.complexDef_576 ∧ T.n = aux_sym_3558 D.L D.y₀
  sec : aux_sym_3583 D.n ℝ → T.X
  sc : ∀ y ∈ D.X, pr (sec y) = y ∧ ∀ g, ∃ s : ℂˣ, sec (AuxNs6498.aux_sym_79 (mat g) y) = s • g • sec y ∧ s.1 = D.aux_sym_9256 (AuxNs6498.aux_decl_38 (mat g)) y ^ T.k
  aux_sym_4243 : ∀ M j (f : aux_sym_3583 D.n ℝ → ℂ), 0 < M → (D.AuxStruct153 M (T.k * j) f ↔ ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R), (∀ i, T.aux_sym_235 j (g i) ∧
    ∀ a, ∀ γ ∈ D.aux_sym_5807 M, mat a = AuxNs6498.aux_sym_3395 γ.1 → T.ρ a (g i) = g i) ∧ ∀ y ∈ D.X, f y = ∑ i, c i * T.ev (sec y) (g i))
structure Is {T : aux_sym_6157} {D D' : AuxStruct54} (o : AuxNs895 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.AuxNs171) (M : ℕ) (m : T.aux_sym_6412) : Prop where
  aux_sym_5807 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D'.aux_sym_5807 M, α * o.mat g = AuxNs6498.aux_sym_3395 γ.1 * α
  aux_sym_7313 : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → Fin (C.r M))), (∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ M (AuxNs6498.aux_sym_79 α (o.pr x)) (e i j)) ∧
    (∀ A ∈ C.𝒯 M, A.card ≤ m.e) ∧ ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, e i j = l
  aux_sym_1274 : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u, σ ζ = ζ → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → ∃ Φ, T.AuxNs6449 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.aux_sym_5807 N, α * o.mat g = AuxNs6498.aux_sym_3395 γ.1 * α → g ∈ A) → ∀ x x' v,
      C.AuxNs1714 σ (AuxNs6498.aux_sym_79 α (o.pr x)) (AuxNs6498.aux_sym_79 α (o.pr x')) v → aux_sym_2711 (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.aux_sym_8306 σ Φ A x (s • x')
def auxDef_13342 : Prop := ∀ (D : AuxStruct54) (l : ℕ) (D' : Fin l → AuxStruct54) (C : ∀ i, (D' i).AuxNs171) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ),
  0 < l → (∀ i, (∃ d, AuxNs6498.aux_sym_10430 D (D' i) d (α i)) ∧ 0 < M i ∧ 3 ∣ M i) → ∃ (T : aux_sym_6157) (o : AuxNs895 T D), ∀ i, ∃ m, Is o (α i) (C i) (M i) m

open aux_sym_6157
def auxDef_7853 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412), ∃ K₀ π s, m.AuxNs111 K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
  m.AuxNs111 K ∧ aux_sym_3372 fun p V => m.aux_sym_8606 V K π s p
def primeCoeffDef_6 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) V K π s (p : ℕ), p.Prime → m.AuxNs111 K → m.aux_sym_8606 V K π s p → ∀ A ∈ T.Op, A ≤ m.Γ →
  (A.subgroupOf m.Γ).Normal → (¬ p ∣ A.relIndex m.Γ ∨ ∃ x I τ, m.aux_sym_3628 V x ∧ m.AuxNs243 aux_sym_4014 x ∧ V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧
    T.aux_decl_553 x (m.z (I 0)) (fun b => m.z (I b.succ)) τ ∧ ∀ f ∈ m.B V A, ∀ a, MvPowerSeries.coeff a (τ f) ∈ V) → m.aux_sym_9612 V A
def primeComplexDef_2 : Prop := ∀ (T : aux_sym_6157) (m m' : T.aux_sym_6412) V K π s π' s' (p : ℕ) g, T.complexDef_576 → p.Prime → m.AuxNs111 K → m'.AuxNs111 K → m.aux_sym_8606 V K π s p →
  m'.aux_sym_8606 V K π' s' p → ∀ A ∈ T.Op, A ≤ m.Γ → A.map (MulAut.conj g).toMonoidHom ≤ m'.Γ → m.aux_sym_9612 V A →
    m'.aux_sym_9612 V (A.map (MulAut.conj g).toMonoidHom) → (∀ x, (∃ s : ℂˣ, m.aux_sym_3628 V (s • x)) ↔ ∃ s : ℂˣ, m'.aux_sym_3628 V (s • g • x)) → m.AuxNs199 V m' g
def auxDef_13077 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) V K π s (p : ℕ), p.Prime → m.AuxNs111 K → m.aux_sym_8606 V K π s p → m.auxDef_5809 V → ∀ A ∈ T.Op, A ≤ m.Γ →
  m.aux_sym_9612 V A → ∀ w w', m.AuxNs417 V w → m.AuxNs417 V w' → ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → w'.valuation (T.ι f) < 1

end aux_sym_6671.aux_sym_4702
