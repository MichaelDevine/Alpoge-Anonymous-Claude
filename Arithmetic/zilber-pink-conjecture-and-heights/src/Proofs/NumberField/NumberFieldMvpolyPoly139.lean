import Proofs.MvPolynomial.MvpolyMatrixFinrank10
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.Matrix.MatrixPrimeCoprime2
import Proofs.Matrix.MatrixSubgroupDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 Matrix MvPolynomial
open AuxNs6498 (aux_sym_360 aux_sym_10430 AuxNs104 aux_sym_3395 aux_sym_79 auxDef_501 auxDef_8790 AuxNs4222 AuxNs5212 aux_sym_9369 CoprimeStruct2)

def aux_sym_10787 (b : ℕ) : aux_sym_6424 := .adjoin ℚ {z | aux_sym_1701 b z}
def aux_sym_10112 (b : ℕ) (P : ∀ p, aux_sym_360 p → Prop) : Prop := Ab b fun p V => ∀ h, P p ⟨V, h⟩
def AuxStruct50 (b : ℕ) (P : ∀ p, aux_sym_360 p → Prop) : Prop := aux_sym_10112 b fun p v => AuxNs4126 (aux_sym_10787 b) v.V p → P p v
section
variable {T : aux_sym_6157} (m : T.aux_sym_6412) (R : ℕ)
def aux_sym_6799 (x : T.X) : m.κ → ℂ := fun i => T.ev x (m.z i)
def aux_sym_5458 (f : T.R) : Prop := ∃ P : MvPolynomial m.κ aux_sym_4014, AuxNs30 R P ∧ f = aeval m.z P
def AuxNs367 (f : T.R) : Prop := ∃ Q : Polynomial T.R, Q.Monic ∧ Q.natDegree ≤ R ∧ (∀ i, aux_sym_5458 m R (Q.coeff i)) ∧ Q.eval f = 0
def aux_sym_67 : Prop := aux_sym_6058 R ∧ Fintype.card m.κ ≤ R ∧ m.e ≤ R ∧ T.n ≤ R ∧ T.k ≤ R ∧ aux_sym_7604 R (· ∈ Set.range (aux_sym_6799 m))
def aux_sym_7035 : Prop := aux_sym_67 m R ∧ ∀ I, aux_sym_5458 m R (m.J I)
def aux_sym_2741 (x : T.X) : Prop := auxDef_6426 ℂ R (aux_sym_6799 m x)
def aux_sym_4881 (m' : T.aux_sym_6412) (g : T.G) : Prop := ∀ j, AuxNs367 m R (T.ρ g⁻¹ (m'.z j))
def AuxStruct27 (ξ : T.X) : Prop := Function.Injective (T.ev ξ)
def aux_sym_899 {T₀ : aux_sym_6157} (m₀ : T₀.aux_sym_6412) (L : aux_sym_8736 T₀ T) : Prop := L.N ≤ R ∧ ∀ a i, AuxNs367 m R (L.lam a (m₀.z i))
end
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_2177 (P : ∀ T : aux_sym_6157, T.aux_sym_6412 → ℕ → Prop) : Prop := ∀ T m R, aux_sym_67 m R → P T m R
def auxDef_6553 (P : ∀ T : aux_sym_6157, T.aux_sym_6412 → ℕ → Prop) : Prop := ∀ T m R, aux_sym_7035 m R → P T m R

def complexDef_498 : Prop := K.aux_sym_7508 ℂ fun α β _ _ R => ∀ (a : α) (b : β) (c : ℂ), aux_sym_9152 ℂ R a b → aux_sym_9152 ℂ R (a, b) c → aux_sym_9152 ℂ (F R) a c
def cardDef : Prop := ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] R (A : Matrix μ ν (MvPolynomial σ aux_sym_4014)), aux_sym_6058 R → Fintype.card σ ≤ R →
  Fintype.card ν ≤ R → (∀ i j, AuxNs30 R (A i j)) → Ab (F R) fun _ V => ∀ L, aux_sym_10787 R ≤ L → ∀ x, (∀ i a, ((A *ᵥ x) i).coeff a ∈ V.comap (algebraMap aux_sym_4014 ℂ) ∧
    (((A *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, A *ᵥ y = A *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L
def auxDef_4192 : Prop := auxDef_2177 fun T m R => (RingHom.ker (aeval m.z : MvPolynomial m.κ aux_sym_4014 →ₐ[aux_sym_4014] T.R) = .span {P | AuxNs30 (F R) P ∧ aeval m.z P = 0}) ∧
  (∃ ξ : T.X, AuxStruct27 ξ) ∧ (∃ x, aux_sym_2741 m (F R) x) ∧ ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ), (∀ i, |s i| ≤ F R ∧ ∀ b, |π b i| ≤ F R) ∧
    let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    AlgebraicIndependent aux_sym_4014 x ∧ ∀ i, IsIntegral (Algebra.adjoin aux_sym_4014 (Set.range x)) (m.z i) ∧ ∃ D ∈ Algebra.adjoin aux_sym_4014 (Set.range x), D ≠ 0 ∧
      D * m.z i ∈ Algebra.adjoin aux_sym_4014 (insert (∑ i, s i • m.z i) (Set.range x))
def complexDef_352 : Prop := auxDef_2177 fun T m R => ∀ f, (∀ ξ, AuxStruct27 ξ → aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (T.ev ξ f) → AuxNs367 m (F R) f) ∧ (AuxNs367 m R f →
  (∀ x, aux_sym_9152 ℂ (F R) (aux_sym_6799 m x) (T.ev x f)) ∧ (Ab R fun _ V => f ∈ m.B V ⊥) ∧ (∀ j ≤ R, T.aux_sym_235 j f → f ∈ T.aux_sym_35 m.Γ → aux_sym_5458 m (F R) f) ∧
    ∃ A, aux_sym_3000.AuxNs34 m A ∧ f ∈ T.aux_sym_35 A ∧ A.relIndex m.Γ ∣ R.factorial)
def auxDef_6583 : Prop := auxDef_2177 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R), Fintype.card ι ≤ R → (∀ i, AuxNs367 m R (u i)) →
  aux_sym_7604 (F R) (· ∈ Set.range fun x => (aux_sym_6799 m x, fun i => T.ev x (u i)))
def aux_sym_789 {T : aux_sym_6157} (m : T.aux_sym_6412) {ι : Type} (a : ι → T.R) (f : T.R) : Prop :=
  ∃ q ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z ∪ Set.range a), q ≠ 0 ∧ q * f ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z ∪ Set.range a)
def auxDef_8165 (P : ∀ (T : aux_sym_6157) (_ : T.aux_sym_6412) (_ : ℕ) (ι : Type) [Fintype ι], (ι → T.R) → Prop) : Prop := auxDef_2177 fun T m R =>
  ∀ (ι : Type) [Fintype ι] (a : ι → T.R), Fintype.card ι ≤ R → (∀ i, AuxNs367 m R (a i) ∧ ∃ j ≤ R, T.aux_sym_235 j (a i)) → P T m R ι a
def finsetCardDef_38 : Prop := auxDef_8165 fun T m R _ _ a => ∃ s : Finset T.R, s.card ≤ F R ∧ (∀ u ∈ s, aux_sym_789 m a u ∧ AuxNs367 m (F R) u ∧ ∃ j ≤ F R, T.aux_sym_235 j u) ∧
  ∀ f, aux_sym_789 m a f → f ∈ Submodule.span (m.A ⊤ ⊤) (s : Set T.R)
def auxDef_6868 : Prop := auxDef_8165 fun T m R ι _ a => ∀ (u : ι → T.R), ∀ j ≤ R, a ≠ 0 → (∀ i, T.aux_sym_235 j (u i) ∧ aux_sym_789 m a (u i) ∧ ∀ l, u i * a l = u l * a i) →
  (∀ x, ∃ i, T.ev x (u i) ≠ 0) → ∃ c : aux_sym_4014, c ≠ 0 ∧ ∀ i, AuxNs367 m (F R) (c • u i)
def auxDef_13631 : Prop := auxDef_2177 fun T m R => ∀ ξ (e : T.Ω →+* ℂ) (t t' : Fin T.n → T.F), AuxStruct27 ξ → (∀ f, e (T.ι f) = T.ev ξ f) →
  aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (fun b => (e (T.φ (t b)), e (T.φ (t' b)))) → aux_sym_9152 ℂ (F R) (aux_sym_6799 m ξ) (e (T.aux_sym_10069 t' / T.aux_sym_10069 t))

def auxDef_7853 : Prop := auxDef_6553 fun T m R => ∃ π s d D, d ≤ F R ∧ T.aux_sym_235 d D ∧ ∀ b, F R ≤ b → m.AuxNs111 (aux_sym_10787 b) ∧ Ab (F b) fun p V => m.aux_sym_8606 V (aux_sym_10787 b) π s p ∧
  ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), AuxNs64.aux_sym_6687 r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧
    ∀ j b, aux_sym_9604 r j b → r.IsIntegralElem b → ∃ a : m.A V ⊤, T.aux_sym_235 (d + j) a.1 ∧ r D' * b = r a
def auxDef_11956 : Prop := auxDef_2177 fun T m R => (∀ m' g, aux_sym_67 m' R → aux_sym_4881 m R m' g → aux_sym_4881 m' (F R) m g⁻¹ ∧ (∀ f, AuxNs367 m' R f → AuxNs367 m (F R) (T.ρ g⁻¹ f)) ∧
  (∀ x, aux_sym_2741 m R x → aux_sym_2741 m' (F R) (g • x)) ∧ Ab (F R) fun _ V => m.AuxNs199 V m' g) ∧ (∀ x, aux_sym_2741 m R x → Ab R fun _ V => m.aux_sym_3628 V x) ∧
    (m.auxDef_5809 ⊤ → Ab (F R) fun _ V => m.auxDef_5809 V)
def auxDef_9806 : Prop := auxDef_2177 fun T m R => ∀ (ι : Type) [Fintype ι] (f : T.R) (u : ι → T.R), Fintype.card ι ≤ R → AuxNs367 m R f → (∀ i, AuxNs367 m R (u i)) →
  ∀ P : ℕ → ValuationSubring ℂ → Prop, (P = fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))) → aux_sym_3372 P → Ab (F R) P
def auxDef_3881 : Prop := auxDef_2177 fun T m R => ∀ d ≤ R, ∀ X : Set T.X, (∀ x ∈ X, aux_sym_2741 m R x) →
  (∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 d f → (∀ x ∈ X, T.ev x f = 0) → f = 0) → Ab (F R) fun _ V => complexDef_424 m V d X
def auxDef_12477 : Prop := auxDef_2177 fun T m R => Ab (F R) fun _ V => ∀ x (k : aux_sym_6424) (σ : ℂ ≃+* ℂ), m.aux_sym_3628 V x → m.AuxNs243 k x →
  (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ a ∈ aux_sym_10787 (F R), σ a = a) → σ ∘ aux_sym_6799 m x = aux_sym_6799 m x →
    ∀ f, AuxNs367 m R f → σ (T.ev x f) = T.ev x f
def auxDef_11408 : Prop := auxDef_2177 fun T₁ m₁ R => ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) (L : aux_sym_8736 T T₁), aux_sym_67 m R → aux_sym_899 m₁ R m L → Ab (F R) fun _ V =>
  (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧ ∀ y, m₁.aux_sym_3628 V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.aux_sym_3628 V (t • L.l y)
def auxDef_1889 : Prop := auxDef_2177 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ w : List T.G, (∀ g ∈ w, g ∈ E) → aux_sym_4881 m (F (R + w.length)) m w.prod) →
  (∀ j, ∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 j f →
    (∀ w : List T.G, w.length ≤ aux_sym_17 (aux_sym_8270 F) R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0

structure AuxStruct101 (R : ℕ) {T : aux_sym_6157} {D D' : AuxStruct54} (o : AuxNs895 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.AuxNs171) (M : ℕ) (m : T.aux_sym_6412) : Prop where
  sz : aux_sym_2788 D R ∧ aux_sym_2788 D' R ∧ AuxNs34 M R ∧ aux_sym_7035 m R ∧ ∃ d, aux_sym_10430 D D' d α
  is : Is o α C M m
  aux_sym_1274 : ∀ σ y y' u, (∀ a ∈ aux_sym_10787 R, σ a = a) → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → ∃ Φ, T.AuxNs6449 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.aux_sym_5807 N, α * o.mat g = aux_sym_3395 γ.1 * α → g ∈ A) → ∀ x x' v,
      C.AuxNs1714 σ (aux_sym_79 α (o.pr x)) (aux_sym_79 α (o.pr x')) v → aux_sym_2711 (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.aux_sym_8306 σ Φ A x (s • x')
def auxDef_13342 : Prop := ∀ (D : AuxStruct54) R (l : ℕ) (D' : Fin l → AuxStruct54) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ), 0 < l → l ≤ R → aux_sym_2788 D R →
  (∀ i, (∃ d, aux_sym_10430 D (D' i) d (α i)) ∧ aux_sym_2788 (D' i) R ∧ AuxNs34 (M i) R) →
    ∃ (T : aux_sym_6157) (o : AuxNs895 T D), ∀ i, ∃ m, AuxStruct101 (F R) o (α i) (S.C (D' i)) (M i) m
def auxDef_5151 : Prop := ∀ R T D D' (o : AuxNs895 T D) α M m, AuxStruct101 R o α (S.C D') M m → (∀ D'' β M' m' g (η : Matrix (Fin (AuxStruct54.n D'')) (Fin (AuxStruct54.n D')) ℚ), AuxStruct101 R o β (S.C D'') M' m' → AuxNs4330 R η →
  η * α = β * o.mat g → aux_sym_4881 m (F R) m' g) ∧ ∀ y, D'.aux_sym_3590 y → auxDef_6426 ℝ R y → ∃ x, aux_sym_79 α (o.pr x) = y ∧ aux_sym_2741 m (F R) x
def auxDef_13530 (P : ∀ (D : AuxStruct54) (_ : ℕ) (T : aux_sym_6157), AuxNs895 T D → T.aux_sym_6412 → ℕ → Prop) : Prop := ∀ D M T o m R, AuxStruct101 R o 1 (S.C D) M m → P D M T o m R
def aux_sym_5292 {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} (ρ : AuxNs64.aux_sym_9152 D 𝔱) (R : ℕ) : Prop := One D 𝔱 ∧ aux_sym_2902.AuxNs4273 𝔱 R ∧ (∀ i, auxDef_6426 ℂ R (ρ.e i)) ∧ AuxNs4330 R (aux_sym_3395 ρ.ω)
def aux_sym_3305 (D : AuxStruct54) (c : aux_sym_3583 D.n ℝ) (𝔱 : aux_sym_5898 D.n) (R : ℕ) : Prop := aux_sym_2788 D R ∧ AuxNs6498.aux_sym_6058 D c 𝔱 ∧ auxDef_6426 ℝ R c ∧ aux_sym_2902.AuxNs4273 𝔱 R
def auxDef_3939 : Prop := auxDef_13530 S fun D _ T o m R => ∀ D₁ M₁ T₁ (o₁ : AuxNs895 T₁ D₁) m₁ α (z : aux_sym_3583 D.n ℝ), AuxStruct101 R o₁ 1 (S.C D₁) M₁ m₁ → AuxNs4330 R α → auxDef_6426 ℝ R z →
  Top.aux_sym_10258 D₁ D α z → aux_sym_3340 D₁ D α z → ∃ (T' : aux_sym_6157) (m' : T'.aux_sym_6412) (e : Ext m₁ m') (L : aux_sym_8736 T T'), T'.complexDef_576 ∧ aux_sym_7035 m' R ∧ aux_sym_899 m' (F R) m L ∧
    (∀ y, o.pr (L.l y) = aux_sym_4062 α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.aux_sym_235 j f → D₁.aux_sym_8435 fun y => T'.ev (e.x.symm (o₁.sec y)) f
def submonoidPrimeDef : Prop := ∀ D 𝔱 (ρ : AuxNs64.aux_sym_9152 D 𝔱) M r (w : aux_sym_360 r) (δ : Fin ρ.r → aux_sym_5046 D.n ℚ) f, One D 𝔱 → 0 < M → 3 ∣ M → r.Prime →
  (∀ σ, AuxNs104 w 𝔱 M (ρ.e (σ, 1)) (δ σ)) → D.aux_sym_8435 f →
  (∀ t ∈ Submonoid.closure (Set.range δ), ∀ γ ∈ D.aux_sym_5807 M, f (aux_sym_79 t (aux_sym_47 γ D.y₀)) = 0) → ∀ y ∈ D.X, f y = 0
def auxDef_13972 : Prop := auxDef_13530 S fun D _ T o m R => ∀ 𝔱 (ρ : AuxNs64.aux_sym_9152 D 𝔱), aux_sym_5292 ρ R → ∃ x, o.pr x = D.y₀ ∧ aux_sym_2741 m (F R) x ∧ ∀ d ≤ R, ∀ f ∈ T.aux_sym_35 m.Γ,
  T.aux_sym_235 d f → (∀ g, AuxNs4330 (F R) (o.mat g) → Commute (o.mat g) (aux_sym_3395 ρ.ω) → T.ev (g • x) f = 0) → f = 0
def auxDef_8050 : Prop := ∀ D c 𝔱 R, aux_sym_3305 D c 𝔱 R → ∃ s : Finset (aux_sym_5046 D.n ℚ), s.card ≤ F R ∧ (∀ a ∈ s, AuxNs4330 (F R) a ∧ ∃ d, aux_sym_10430 D D d a) ∧
  aux_sym_10112 (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → aux_sym_10430 D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * AuxNs6498.aux_decl_38 g⁻¹ * AuxNs6498.aux_decl_38 a * D.pm c +
    (1 - D.pm c) * AuxNs6498.aux_decl_38 g⁻¹ * AuxNs6498.aux_decl_38 a * (1 - D.pm c)).det = 1
def primeDef_67 : Prop := ∀ D c 𝔱 R r (w : aux_sym_360 r) m h δ, aux_sym_3305 D c 𝔱 R → r.Prime → r ≤ R → aux_sym_10430 D D r δ → AuxNs104 w 𝔱 m h δ → AuxNs4330 (F R) δ
def auxDef_5158 : Prop := ∀ (D : AuxStruct54) M R, aux_sym_2788 D R → AuxNs34 M R → D.AuxNs458 ⊤ D.y₀ → ∀ i, ∃ (s : Finset (aux_sym_5527 D.n)) (c : aux_sym_5527 D.n → ℚ),
  (∀ γ ∈ s, γ ∈ D.aux_sym_5807 M ∧ aux_sym_1701 (F R) (c γ)) ∧ ad D.L ℚ (Pi.single i 1) = ∑ γ ∈ s, c γ • aux_sym_5088 γ
open NumberField in
def auxDef_8298 : Prop := ∀ R (L : aux_sym_6424) [NumberField L] [IsTotallyComplex L] (m : ℕ), aux_sym_6058 R → L ≤ aux_sym_10787 R → 0 < m → m ≤ R → AuxStruct50 (F R) fun p _ =>
  ∀ w : Ideal (𝓞 L), w.IsMaximal → (p : 𝓞 L) ∈ w → ∃ a, Ideal.span {a} = w ∧ (m : 𝓞 L) ∣ a - 1
def auxDef_11570 : Prop := ∀ D c 𝔱 m R, aux_sym_3305 D c 𝔱 R → 0 < m → m ≤ R → AuxStruct50 (F R) fun _ v => ∀ h, aux_sym_2428 𝔱 h → ∃ δ, AuxNs104 v 𝔱 m h δ
def AuxNs3461 : Prop := ∀ R, aux_sym_6058 R → (aux_sym_10112 (F R) fun p v => (∀ a ∈ aux_sym_10787 R, v.V.valuation a < 1 → a / p ∈ v.V) ∧
  ∀ σ, aux_sym_3981 v.V 1 σ ∨ (AuxNs4126 (aux_sym_10787 R) v.V p ∧ aux_sym_3981 v.V p σ) → ∀ a ∈ aux_sym_10787 R, σ a = a) ∧ ∃ (r : ℕ) (w : aux_sym_360 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ AuxNs4126 (aux_sym_10787 R) w.V r
def AuxNs3633 : Prop := ∀ (D : AuxStruct54) c M R, aux_sym_2788 D R → AuxNs34 M R → D.aux_sym_3590 c → auxDef_6426 ℝ R c → ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ aux_sym_10787 (F R), σ a = a) →
  σ ((S.C D).ζ 3) = (S.C D).ζ 3 ∧ (∃ u, (S.C D).AuxNs1714 σ c c u) ∧ ∀ u, (S.C D).AuxNs1714 σ c c u → aux_sym_2711 M (u M) 1
def auxDef_881 : Prop := ∀ (D : AuxStruct54) q R β, aux_sym_2788 D R → q ≤ R → aux_sym_10430 D D q β → ∃ γ ∈ D.aux_sym_5807 3, AuxNs4330 (F R) (aux_sym_3395 γ.1 * β)

def auxDef_8567 : Prop := ∀ D D' R, aux_sym_2788 D R → aux_sym_2788 D' R → aux_sym_10112 (F R) fun p v =>
  (∀ M ∈ auxDef_501 D.n p, AuxNs5212 v (S.C D) (3 * M) 0 ∧ ∀ d ∈ auxDef_501 D.n p, aux_sym_9369 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, aux_sym_10430 D D' d α → auxDef_8790 v (S.C D) y → auxDef_8790 v (S.C D') (aux_sym_79 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → auxDef_8790 v (S.C D) y
def auxDef_11148 : Prop := ∀ D c 𝔱 m R, aux_sym_3305 D c 𝔱 R → 0 < m → m ≤ R → (aux_sym_10112 (F R) fun p v => ∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧
  AuxStruct50 (F R) fun r _ => AuxStruct50 (F (R + r)) fun _ v => ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ
open AuxNs6498 in
def auxDef_229 (Z : ∀ {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K N}, ℕ → Set (DerivationMatrixDetStruct C s K N) → Prop) : Prop := ∀ D c 𝔱 m R, aux_sym_3305 D c 𝔱 R → 0 < m → m ≤ R →
  ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_6671.aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ) (r N₀ : ℕ) (K : aux_sym_6424) (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), AuxNs3532.auxDef_10180 s H μ ∧ aux_sym_270 s.L (F R) ∧
    r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ N₀ ≤ F R ∧ K ≤ aux_sym_10787 (F R) ∧ Z (F R) 𝒢 ∧ AuxNs1678 (S.C D) s 𝒢 ∧
    ∀ (p : ℕ) [Fact p.Prime], F R < p → ∀ v : aux_sym_360 p, (∀ M ∈ auxDef_501 D.n p, AuxNs4222 v (S.C D) M 0) ∧ (AuxNs4126 K v.V p →
      ∃ δ, CoprimeStruct2 v (S.C D) r (3 * m) c 𝔱 δ ∧ (aux_sym_2031 v → ∃ 𝒜 Φ, IntermediateFieldIdealRingHomStruct v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end aux_sym_4729.M
