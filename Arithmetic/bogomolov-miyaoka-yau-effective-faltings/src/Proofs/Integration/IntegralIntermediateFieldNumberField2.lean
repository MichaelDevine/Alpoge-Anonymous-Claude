import Proofs.IntermediateField.IntermediateFieldValuationDerivation44
import Proofs.Scheme.SchemeNumberFieldPlace8
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly28

noncomputable section

namespace aux_sym_5167.AuxNs6225

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 MvPolynomial
open scoped Classical

def ht {ι : Type} [Finite ι] (a : ι → aux_sym_7787) : ℝ := aux_decl_136 fun o : Option ι => o.elim 1 a

abbrev up {E : Type} [Field E] [Algebra E aux_sym_7787] (a : E) : aux_sym_7787 := algebraMap E aux_sym_7787 a

def AuxStruct101 (E : Type) [Field E] [Algebra E aux_sym_7787] (a : aux_sym_7787) : Prop := ∃ c : E, up c = a

structure Ext (E : Type) [Field E] [NumberField E] [Algebra E aux_sym_7787] where
  inf : InfinitePlace E → AbsoluteValue aux_sym_7787 ℝ
  fin : FinitePlace E → AbsoluteValue aux_sym_7787 ℝ
  inf_eq : ∀ v (a : E), inf v (up a) = v a
  aux_sym_5051 : ∀ v (a : E), fin v (up a) = v a

def Ext.aux_sym_134 {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (T : Ext E) (φ : AbsoluteValue aux_sym_7787 ℝ → ℝ) : ℝ :=
  ∑ v, v.mult * φ (T.inf v) + ∑ᶠ v, φ (T.fin v)

structure AuxNs1909 (F K : Type) [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] (n : ℕ) where
  ρ : (aux_sym_7787 ≃ₐ[F] aux_sym_7787) →* (K ≃+* K)
  z : Fin 2 → K
  G : MvPolynomial (Fin 2) aux_sym_7787
  aux_sym_1933 : ∀ γ c, ρ γ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c)
  fix : ∀ γ i, ρ γ (z i) = z i
  aux_sym_3472 : AuxNs2369.AuxNs3650 n z G
  rat : ∀ m, AuxStruct101 F (G.coeff m)

variable {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ} (C : AuxNs1909 F K n)

def AuxNs1909.H : ℝ := ht fun m : C.G.support => C.G.coeff m

def AuxNs1909.AuxNs243 (E : Type) [Field E] [Algebra E aux_sym_7787] (φ : K) : Prop := ∀ γ, (∀ a : E, γ (up a) = up a) → C.ρ γ φ = φ

def aux_decl_303 (n₀ n₁ : ℕ) : Finset ℕ := {2, n₀, n₁, 2 * n₀ + n₁ - 1, 2 * n₀ + n₁ + 1}

def AuxNs4866 {s r n' : ℕ} (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → aux_sym_7787) (u : Fin r → Fin s → aux_sym_7787) : Prop :=
  n' + r = s ∧ LinearIndependent aux_sym_7787 u ∧ LinearIndependent aux_sym_7787 (fun j i => aeval b (pderiv i (p j))) ∧
    ∀ j, aeval b (p j) = 0 ∧ ∀ a, ∑ i, u a i * aeval b (pderiv i (p j)) = 0

section

variable (g n₀ n₁ N₀ m : ℕ) (X : Frame aux_sym_7787 K) {s : ℕ} (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K)

def det_aux {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (w : ℕ)
    (f : Fin r → K) (Q : Fin r → aux_sym_9762 k K) : ℝ :=
  v (Matrix.of fun i j => (Q j).val (f i)).det * ∏ j, (⨅ l, v ((Q j).val X.x - b l)) ^ w

structure aux_sym_270 [NumberField F] (A₀ : ℝ) : Prop where
  branch : AuxNs364 X b
  card : aux_sym_377 X + s ≤ N₀
  ne : ∀ i, b i ≠ 0
  aux_sym_940 : ∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) i, ∃ j, γ (b i) = b j
  rat : C.AuxNs243 F X.x ∧ ∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)
  height : ht b ≤ A₀ * (C.H + 1)
  aux_sym_3679 : ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (A₀ * (C.H + 1)) ∧ ∀ v : AbsoluteValue aux_sym_7787 ℝ,
    IsNonarchimedean v → v (N₀.factorial : aux_sym_7787) = 1 → ∀ w ∈ aux_decl_303 n₀ n₁, aux_sym_7087 v X b w (e w) (-Real.log (v M))

def numberFieldFinrankFinsetDef_5 {r : ℕ} (u : Fin r → Fin s → aux_sym_7787) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span aux_sym_7787 (.range f) = X.R m 0 → ∃ Z : Finset aux_sym_7787, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E aux_sym_7787] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue aux_sym_7787 ℝ → ℝ), (∀ a ∈ Z, AuxStruct101 E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ aux_decl_303 n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 X.x) →
    Real.exp (l v) * det_aux v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * aux_sym_308 (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * aux_sym_308 (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : aux_sym_7787) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ),
    0 ≤ θ ∧ AuxNs306 (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) ν u 0 θ ∧
    (2 * g - 2) * (θ + aux_sym_308 (T.fin v) b u r - aux_sym_308 (T.fin v) b u 1) + 3 * ν * aux_sym_358 (T.fin v) (up (q ν)) ≤ y (T.fin v)) →
    T.aux_sym_134 l ≤ m * (m - 1) / 2 * T.aux_sym_134 y + finrank ℚ E * (A + ε * h)

end

def AuxNs326 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n), aux_sym_2928 aux_sym_7787 K = g →
    ∃ (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K), aux_sym_270 C g n₀ n₁ N₀ X b e A₀ ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → aux_sym_7787), AuxNs4866 p b u → ∀ ε > 0,
        numberFieldFinrankFinsetDef_5 g n₀ n₁ N₀ m X b e u ε (A₀ * (C.H + 1) + A m s n' p ε)

section

variable (X : Frame aux_sym_7787 K)

def algHomDef_30 (V : ValuationSubring K) (v : AbsoluteValue aux_sym_7787 ℝ) : Prop := ∀ a, algebraMap aux_sym_7787 K a ∈ V ↔ v a ≤ 1

def auxDef_7111 (A : Set K) (w : ℕ) (φ : K) : Prop := ∃ c ∈ A, ∃ u, φ = c * (X.D u / u) ^ w

def auxDef_2616 [NumberField F] (g : ℕ) (l : FinitePlace F) (ν : ℕ) : Prop := ∃ (G : ∀ w, Fin (dim g w) → K)
  (T : Finset (Set K)), (∀ w ≥ 2, Submodule.span aux_sym_7787 (.range (G w)) = X.R w 0 ∧ ∀ j, C.AuxNs243 F (G w j)) ∧
  ∀ v : AbsoluteValue aux_sym_7787 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → aux_sym_7787) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, algHomDef_30 V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, algHomDef_30 V v → ∃ θ, θ ≠ 0 ∧ auxDef_7111 X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.AuxNs243 F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap aux_sym_7787 K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → auxDef_7111 X V.nonunits 2 (G 2 j))

def integralPolyTraceDef (σ : aux_sym_7787 →+* ℂ) (m : ℕ) (φ : K) : Prop := ∀ (Y : Frame aux_sym_7787 K) (d p : Polynomial aux_sym_7787) (i : ℕ),
  C.AuxNs243 F Y.x → 0 < i → Polynomial.aeval (AdjoinSimple.gen aux_sym_7787 Y.x) p =
    Algebra.trace aux_sym_7787⟮Y.x⟯ K ((φ * (Y.D X.x * Polynomial.aeval Y.x d) ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖d.eval₂ σ T‖ ^ 2) ≤ 1

end

def numberFieldDef_202 : Prop := ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ A : ℝ,
  ∀ (F E K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K]
    [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n) (X : Frame aux_sym_7787 K) (r : FinitePlace F →₀ ℕ) (N : ℕ) (s : Fin N → K)
    (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
    AuxStruct101 F ≤ AuxStruct101 E → finrank ℚ F ≤ d → aux_sym_2928 aux_sym_7787 K = g → C.AuxNs243 F X.x →
    (∀ l, 2 * g - 2 ≤ r l ∨ ∃ ν, auxDef_2616 C X g l ν ∧ 3 * ν ≤ r l) → (∀ j, C.AuxNs243 E (s j)) → LinearIndependent aux_sym_7787 s →
    Submodule.span aux_sym_7787 (.range s) = X.R m 0 →
    (∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : aux_sym_7787 →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) → integralPolyTraceDef C X σ m (∑ j, up (γ v i j) • s j)) →
    (∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue aux_sym_7787 ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
      algHomDef_30 V v' → auxDef_7111 X V m (∑ j, up (γ' v i j) • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
      ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤
        finrank ℚ E * (m ^ 2 / 2 * ((r.sum (fun l k => k * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) +
          (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) / finrank ℚ F + ε * C.H) + A)

end aux_sym_5167.AuxNs6225
