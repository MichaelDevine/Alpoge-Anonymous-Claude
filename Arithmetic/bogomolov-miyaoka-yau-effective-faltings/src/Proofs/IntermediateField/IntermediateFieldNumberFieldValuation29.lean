import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix41

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

def finsetEvalDef : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (L : ℕ) (Λ : Finset ℕ) (p : Polynomial k) (c e : k)
  (t : ℝ), β (L.factorial : k) = 1 → (∀ l ∈ Λ, l ≤ L) → p.natDegree < Λ.card → e ≠ 0 →
    (∀ l ∈ Λ, aux_decl_53 β (p.eval (c + l * e)) ≤ t) → aux_sym_3533 (aux_decl_53 β) p c (β e) ≤ t

def AuxNs315 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0,
  (∀ w' : ℕ, ∀ ψ ∈ X.R w' 0, φ * ψ ∈ X.R (w + w' : ℕ) 0) ∧
  (∀ ψ ∈ X.R w 0, φ * X.D ψ - ψ * X.D φ ∈ X.R (2 * w + 1 : ℕ) 0) ∧
  (∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.aux_decl_218 0 (φ * aux_sym_310 X b ^ w)) ∧
  ∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x → y.val X.x ∉ Set.range b → y.aux_decl_218 0 φ ∧ y.aux_decl_218 0 (X.D φ)

def valuationNnrealIInfDef_2 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), aux_sym_377 X ≤ N →
  β (N.factorial : k) = 1 → ∀ φ ∈ X.R w 0, (φ ≠ 0 → 0 < aux_sym_5630 (aux_decl_53 β) X b w φ) ∧ ∀ y : aux_sym_9762 k K, y.aux_decl_218 0 X.x →
    y.val X.x ∉ Set.range b → aux_decl_53 β (y.val φ) * (⨅ l, aux_decl_53 β (y.val X.x - b l)) ^ w ≤ aux_sym_5630 (aux_decl_53 β) X b w φ

def valuationNnrealIInfDef : Prop := auxDef_7365 fun k K _ _ _ X s b => ∀ (β : Valuation k ℝ≥0) (L w : ℕ), 0 < w → AuxNs3805 X s w L →
  β (L.factorial : k) = 1 → ∀ φ ∈ X.R w 0, ∀ t : ℝ, 0 ≤ t →
    (∀ y ∈ aux_sym_7090 X b L, aux_decl_53 β (y.val φ) * (⨅ l, aux_decl_53 β (y.val X.x - b l)) ^ w ≤ t) → aux_sym_5630 (aux_decl_53 β) X b w φ ≤ t

def auxDef_10050 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ) (_ : Fin s → k)
    (_ _ M : ℕ) (_ : Fin M → aux_sym_9762 k K) (r : ℕ), (Fin r → K) → Prop) : Prop :=
  auxDef_7365 fun k K _ _ _ X s b => ∀ (L w M : ℕ) (Q : Fin M → aux_sym_9762 k K) (r : ℕ) (f : Fin r → K), 0 < w →
    AuxNs3805 X s w L → Set.range Q = aux_sym_7090 X b L → (∀ i, f i ∈ X.R w 0) → p k K X s b L w M Q r f

def AuxNs395 : Prop := auxDef_10050 fun k K _ _ _ X s b L w M Q r f =>
  (LinearIndependent k f → LinearIndependent k (aux_sym_5600 Q f)) ∧
  (∀ (r' : ℕ) (g : Matrix (Fin r') (Fin r) k), aux_sym_5600 Q (fun i => ∑ j, g i j • f j) = g * aux_sym_5600 Q f ∧
    aux_sym_5600 Q (fun i => X.D (∑ j, g i j • f j)) = g * aux_sym_5600 Q fun j => X.D (f j)) ∧
  ∀ v : AbsoluteValue k ℝ, (∀ j, ∃ c, c ≠ 0 ∧ wt v b (fun j => (Q j).val X.x) w j = v c) ∧
    (IsNonarchimedean v → v (L.factorial : k) = 1 → ∀ a,
      aux_sym_5630 v X b w (∑ i, a i • f i) = aux_sym_2804 v (aux_sym_5600 Q f) (wt v b (fun j => (Q j).val X.x) w) a)

def AuxNs170 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ L, ∃ (M : ℕ) (Q : Fin M → aux_sym_9762 k K), Set.range Q = aux_sym_7090 X b L

def AuxNs285 : Prop := auxDef_10050 fun k K _ _ _ X s b L w M Q r f => AuxNs146 X w f →
  (∃ (σ : Fin r → Fin M) (f' : Fin r → K), AuxNs146 X w f' ∧ (aux_sym_5600 Q f').submatrix id σ = 1) ∧
  ∀ (σ : Fin r → Fin M) (f' : Fin r → K), AuxNs146 X w f' → (aux_sym_5600 Q f').submatrix id σ = 1 →
    ((aux_sym_5600 Q f).submatrix id σ).det ≠ 0 ∧ aux_sym_5600 Q f = (aux_sym_5600 Q f).submatrix id σ * aux_sym_5600 Q f' ∧
      ∀ T : Subfield k, (∀ i j, aux_sym_5600 Q f i j ∈ T) → ∀ i j, aux_sym_5600 Q f' i j ∈ T

def auxDef_11229 (p : ∀ (S : AuxNs38) (k K : Type) [Field k] [Field K] [Algebra k K], aux_sym_2482 k K S → Prop) : Prop :=
  ∀ (S : AuxNs38) (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (D : aux_sym_2482 k K S), D.aux_sym_7050 → p S k K D

def auxDef_110 : Prop := auxDef_11229 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ ν : Fin S.g,
  (∀ t, ∃ c, (D.aux_decl_164 ν).auxDef_9817 v ν t = v c) ∧ 0 < detISupProdDef v ((D.aux_decl_164 ν).auxDef_10440 ν) ((D.aux_decl_164 ν).auxDef_9817 v ν) ∧
    ∀ η, η ∈ aux_decl_334 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) ν ↔
      ∃ a, aux_sym_2804 v ((D.aux_decl_164 ν).auxDef_10440 ν) ((D.aux_decl_164 ν).auxDef_9817 v ν) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def auxDef_3403 : Prop := auxDef_11229 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ ν : Fin S.g, 0 ≤ (D.aux_decl_164 ν).delta v (wt v D.b D.aux_sym_373.ξ) ∧ 0 ≤ (D.aux_decl_164 ν).aux_sym_153 v ν ∧
    AuxNs306 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u ((D.aux_decl_164 ν).delta v (wt v D.b D.aux_sym_373.ξ)) ((D.aux_decl_164 ν).aux_sym_153 v ν) ∧
    ∀ θ, 0 ≤ θ → AuxNs306 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ →
      (D.aux_decl_164 ν).delta v (wt v D.b D.aux_sym_373.ξ) = 0 ∧ (D.aux_decl_164 ν).aux_sym_153 v ν ≤ θ

def subfieldDef_7 : Prop := ∀ (S : AuxNs38) (K : Type) [Field K] (A : Subfield K) (z : AuxNs204 K S) (ν : ℕ)
  (ω : AuxNs147 K → ℕ → Fin S.M → ℝ), z.auxDef_76 A → (∀ w j, aux_sym_87 A fun τ => ω τ w j) →
    AuxNs3956 A (fun τ => (z.map τ.φ).aux_sym_153 τ.v ν) ∧ AuxNs3956 A fun τ => (z.map τ.φ).delta τ.v (ω τ)

def subfieldDef_8 : Prop := ∀ (K : Type) [Field K] (A : Subfield K),
  (∀ (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K), (∀ i, b i ∈ A) → (∀ j, ξ j ∈ A) → ∀ j,
    aux_sym_87 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j) ∧
  ∀ (S : AuxNs38) (z : aux_sym_25 K S), z.auxDef_76 A → AuxNs3956 A (fun τ => (z.map τ.φ).aux_sym_4185 τ.v) ∧ AuxNs3956 A fun τ => (z.map τ.φ).aux_sym_5421 τ.v

def AuxNs332 : Prop := ∀ (k : Type) [Field k] (s r n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k)
  (u : Fin r → Fin s → k), (mvpolyLinIndepAevalDef p b u → ∀ d : Derivation ℤ k k, ∃ c : Fin r → k, ∀ i, d (b i) = ∑ a, c a * u a i) ∧
  ∀ (I k' : Type) [Field k'] (U : Filter I) (φ : I → k → k'), AuxNs5148 U (B := fun _ => k') φ →
    ∀ᶠ i in U, mvpolyLinIndepAevalDef p (fun j => φ i (b j)) (fun a j => φ i (u a j)) ↔ mvpolyLinIndepAevalDef p b u

def derivationAlgHomDef_22 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ ∀ c, d (algebraMap L Ω c) = 0

def aux_sym_116 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ t C => ∀ (s N w M r : ℕ) (b : Fin s → Ω) (Q : Fin M → aux_sym_9762 Ω F)
  (f : Fin r → F), AuxNs364 C.X b → 0 < w → AuxNs3805 C.X s w N → Set.range Q = aux_sym_7090 C.X b N → AuxNs146 C.X w f →
  AuxNs1126 (C.ν w) (C.X.R w 0) → ∀ ψ : aux_sym_3292 L t → ℝ,
    (∀ β, ψ β = Real.log (detISupProdDef (aux_sym_7835 β.1) (aux_sym_5600 Q f) (wt (aux_sym_7835 β.1) b (fun j => (Q j).val C.X.x) w))) →
      AuxNs46 ψ ∧ aux_sym_181 ψ = -aux_sym_2348 (C.ν w) (C.X.R w 0)

def AuxStruct92 : Prop := auxDef_11229 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), AuxNs311 L t → linearMapDef_91 S.g S.n₀ S.n₁ S.A → mvpolyLinIndepAevalDef p D.b D.u →
    AuxNs46 (fun β : aux_sym_3292 L t => D.aux_sym_373.aux_sym_4185 (aux_sym_7835 β.1)) → 0 ≤ aux_sym_181 fun β : aux_sym_3292 L t => D.aux_sym_373.aux_sym_5421 (aux_sym_7835 β.1)

def eventuallyDef_10 : Prop := eventuallyDef_20 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (S : AuxNs38) (D : aux_sym_2482 k₀ F₀ S), D.X = X₀ →
  D.aux_sym_7050 → ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (sp i)).aux_sym_7050 ∧ (D.push (X i) (φ i) (Φ i) (sp i)).aux_sym_373 = D.aux_sym_373.map (φ i)

def auxDef_241 {E : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] (T : Ext E) (y : AbsoluteValue aux_sym_7787 ℝ → ℝ) : Prop :=
  (Function.support fun v => y (T.fin v)).Finite

def AuxNs29 : Prop := filterDef_8 fun I U K _ φ κ _ a => ∀ (S : AuxNs38) (F : Type) [Field F] [Algebra K F] [AuxNs699 K F]
  (D : aux_sym_2482 K F S) (n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.aux_sym_7050 →
  linearMapDef_91 S.g S.n₀ S.n₁ S.A → mvpolyLinIndepAevalDef p D.b D.u → D.aux_sym_373.auxDef_76 A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, AuxStruct101 E (φ i c)) →
      auxDef_241 T (fun v => (D.aux_sym_373.map (φ i)).aux_sym_5421 v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.aux_sym_134 fun v => (D.aux_sym_373.map (φ i)).aux_sym_5421 v

def finrankLogSumDef : Prop := AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ v, IsNonarchimedean (T.fin v)) ∧
  (∀ y y', auxDef_241 T y → auxDef_241 T y' → auxDef_241 T (fun v => y v + y' v) ∧ T.aux_sym_134 (fun v => y v + y' v) = T.aux_sym_134 y + T.aux_sym_134 y' ∧
    ∀ c : ℝ, (∀ v, y (T.inf v) ≤ y' (T.inf v) + c) → (∀ v, y (T.fin v) ≤ y' (T.fin v)) →
      T.aux_sym_134 y ≤ T.aux_sym_134 y' + finrank ℚ E * c) ∧
  (∀ y (c : ℝ), auxDef_241 T y → auxDef_241 T (fun v => c * y v) ∧ T.aux_sym_134 (fun v => c * y v) = c * T.aux_sym_134 y) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → AbsoluteValue aux_sym_7787 ℝ → ℝ), (∀ i, auxDef_241 T (y i)) →
    auxDef_241 T (fun v => ∑ i, y i v) ∧ T.aux_sym_134 (fun v => ∑ i, y i v) = ∑ i, T.aux_sym_134 (y i)) ∧
  ∀ a, AuxStruct101 E a → auxDef_241 T (fun v => Real.log (v a)) ∧ T.aux_sym_134 (fun v => Real.log (v a)) = 0

def AuxNs404 : Prop := ∀ (κ : Type) [Fintype κ] (a : κ → aux_sym_7787) (h : ℝ), (∀ t, ht ![a t] ≤ h) → ht a ≤ Fintype.card κ * h

def aux_sym_644 : Prop := ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ (T : Ext E) (s : ℕ) (b : Fin s → aux_sym_7787)
  (i j : Fin s) (l : ℕ) (ξ : aux_sym_7787), s ≤ N → l ≤ N → (∀ i, AuxStruct101 E (b i)) → ξ = b i + l * (b j - b i) → ξ ∉ Set.range b →
    auxDef_241 T (fun v => -Real.log (⨅ l, v (ξ - b l))) ∧
      T.aux_sym_134 (fun v => -Real.log (⨅ l, v (ξ - b l))) ≤ finrank ℚ E * (A * (ht b + 1))

structure number_field_aux {E K : Type} [Field E] [NumberField E] [Algebra E aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] (T : Ext E)
    {S : AuxNs38} (D : aux_sym_2482 aux_sym_7787 K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue aux_sym_7787 ℝ → ℝ) : Prop where
  fs : auxDef_241 T y ∧ auxDef_241 T l
  aux_sym_10069 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → aux_sym_9762 aux_sym_7787 K, (∀ j, (Q j).aux_decl_218 0 D.X.x) →
    Real.exp (l v) * det_aux v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * aux_sym_308 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * aux_sym_308 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : aux_sym_7787) = 1 ∧
    ∃ (ν : Fin S.g) (θ : ℝ), 0 ≤ θ ∧ AuxNs306 (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ ∧ (2 * S.g - 2) *
      (θ + aux_sym_308 (T.fin v) D.b D.u S.r - aux_sym_308 (T.fin v) D.b D.u 1) + 3 * ν * aux_sym_358 (T.fin v) (D.q ν) ≤ y (T.fin v)

def auxDef_2654 : Prop := auxDef_10050 fun k K _ _ _ X s b L w M Q r f => ∀ v : AbsoluteValue k ℝ,
  iSupDef_4 v X b L w f = detISupProdDef v (aux_sym_5600 Q f) (wt v b (fun j => (Q j).val X.x) w)

def finrankLogFinsetDef {K : Type} [Field K] [Algebra aux_sym_7787 K] (X : Frame aux_sym_7787 K) {s g : ℕ} (b : Fin s → aux_sym_7787) (L : ℕ) (f : Fin g → K)
    (Z : Finset aux_sym_7787) (V : ℝ) : Prop := AuxNs146 X 1 f ∧ AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, AuxStruct101 E a) →
  auxDef_241 T (fun v => -Real.log (iSupDef_4 v X b L 1 f)) ∧ T.aux_sym_134 (fun v => -Real.log (iSupDef_4 v X b L 1 f)) = finrank ℚ E * V

def AuxNs345 : Prop := ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K] (X : Frame aux_sym_7787 K) (s g L : ℕ)
  (b : Fin s → aux_sym_7787), AuxNs364 X b → AuxNs3805 X s 1 L → (aux_sym_2928 aux_sym_7787 K = g → 2 ≤ g → ∃ f : Fin g → K, AuxNs146 X 1 f) ∧
    ∀ f : Fin g → K, AuxNs146 X 1 f → ∃ Z V, finrankLogFinsetDef X b L f Z V

def auxDef_11366 : Prop := ∀ g L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]
  (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787) (V : ℝ), AuxNs364 X b → AuxNs3805 X s 1 L → aux_sym_3661 X b g L V →
    V ≤ A * (ht b + 1)

def auxDef_5947 : Prop := AuxNs9.numberFieldDef_25 fun E _ _ _ => ∀ (T : Ext E) (S : AuxNs38) (K : Type) [Field K] [Algebra aux_sym_7787 K]
  [AuxNs699 aux_sym_7787 K] (D : aux_sym_2482 aux_sym_7787 K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.aux_sym_7050 →
  S.L ≤ N → AuxNs146 D.X S.m f → finrankLogFinsetDef D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, AuxStruct101 E a) → (∀ i j, AuxStruct101 E (aux_sym_5600 D.Q' f i j)) →
  (∀ i j, AuxStruct101 E (aux_sym_5600 D.Q₁ f₁ i j)) → number_field_aux T D N f y l → auxDef_241 T (fun v => D.aux_sym_373.aux_sym_5421 v) →
    T.aux_sym_134 (fun v => D.aux_sym_373.aux_sym_5421 v) + T.aux_sym_134 l ≤ S.m * (S.m - 1) / 2 * T.aux_sym_134 y + finrank ℚ E * V

def auxDef_204 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (z : Fin 2 → K),
  adjoin k (Set.range z) = ⊤ → ∃ (j : Fin 2) (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
    X.x = l' + (z j - l)⁻¹ ∧ AuxNs364 X b ∧ AuxNs124 X b ∧ ∀ i, b i ≠ 0

def linearMapDef_100 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (w : ℕ),
  (J.1 : k) ∉ Set.range b → ∃ μ : K →ₗ[k] k, ∀ φ ∈ X.R w 0, μ φ = aux_sym_7527 X z J φ

def auxDef_2983 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w : ℕ), adjoin k (Set.range z) = ⊤ →
  ∀ φ ∈ X.R w 0, (∀ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b → aux_sym_7527 X z J φ = 0) → φ = 0

def auxDef_61 : Prop := auxDef_7365 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w r : ℕ) (f : Fin r → K), AuxNs146 X w f →
  (adjoin k (Set.range z) = ⊤ → ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) ∧
    (Matrix.of fun i j => aux_sym_7527 X z (J j) (f i)).det ≠ 0) ∧
  ∀ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) → (Matrix.of fun i j => aux_sym_7527 X z (J j) (f i)).det ≠ 0 →
    (∃ e : Fin r → K, AuxNs146 X w e ∧ ∀ i j, aux_sym_7527 X z (J j) (e i) = if i = j then 1 else 0) ∧
    (∀ f' : Fin r → K, AuxNs146 X w f' → (Matrix.of fun i j => aux_sym_7527 X z (J j) (f' i)).det ≠ 0) ∧
    ∀ φ ∈ X.R w 0, ∀ ψ ∈ X.R w 0, (∀ j, aux_sym_7527 X z (J j) φ = aux_sym_7527 X z (J j) ψ) → φ = ψ

def AuxNs5869 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (z : Fin 2 → K) (g n₀ n₁ : ℕ),
  adjoin k (Set.range z) = ⊤ → (Frame k K → aux_sym_2928 k K = g) → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N L : ℕ) (X : Frame k K)
    (s : ℕ) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K), AuxNs124 X b ∧ AuxNs177 g n₀ n₁ N L z X b e

def AuxNs450 : Prop := eventuallyDef_20 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), AuxNs177 g n₀ n₁ N L z X₀ b e →
    ∀ᶠ i in U, AuxNs177 g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) fun w j => Φ i (e w j)

def aux_sym_10408 : Prop := auxDef_1403 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (X : ∀ i, Frame k (F i)) (e : ∀ i w, Fin (dim g w) → F i),
  (∀ᶠ i in U, AuxNs177 g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) (e i)) →
    ∃ (X₀ : Frame k₀ F₀) (e₀ : ∀ w, Fin (dim g w) → F₀), AuxNs177 g n₀ n₁ N L z X₀ b e₀ ∧
      ∀ᶠ i in U, (X i).x = Φ i X₀.x ∧ ∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, e i w j = Φ i (e₀ w j)

def numberFieldDef_40 (n : ℕ) (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K],
    AuxNs1909 F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K]
  [AuxNs699 aux_sym_7787 K] (C : AuxNs1909 F K n), p F K C

def aux_sym_309 : Prop := ∀ n, numberFieldDef_40 n fun F K _ _ _ _ _ C => ∀ (g n₀ n₁ N L : ℕ) (X : Frame aux_sym_7787 K) (s : ℕ)
  (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K), AuxNs177 g n₀ n₁ N L C.z X b e → AuxNs124 X b →
    (∀ (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) i, ∃ j, γ (b i) = b j) ∧ C.AuxNs243 F X.x ∧ ∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (e w j)

def AuxNs5183 : Prop := filterDef_8 fun I U' k₀ _ φ κ _ a => ∀ (U : Ultrafilter I) (F₀ : Type) (K : I → Type) [Field F₀]
  [Algebra k₀ F₀] [∀ i, Field (K i)] [∀ i, Algebra aux_sym_7787 (K i)] [AuxNs699 k₀ F₀] [∀ i, AuxNs699 aux_sym_7787 (K i)]
  (Φ : ∀ i, F₀ → K i) (X₀ : Frame k₀ F₀) (X : ∀ i, Frame aux_sym_7787 (K i)) (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), U' = U → AuxNs6770 U φ Φ → (∀ᶠ i in U, (X i).x = Φ i X₀.x) →
  AuxNs177 g n₀ n₁ N L z X₀ b e → ∃ C : ℝ, ∀ᶠ i in U, AuxNs9.numberFieldDef_25 fun F _ _ _ => (∀ t, AuxStruct101 F (φ i (a t))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧ ∀ v : AbsoluteValue aux_sym_7787 ℝ,
      IsNonarchimedean v → v (L.factorial : aux_sym_7787) = 1 → ∀ w ∈ aux_decl_303 n₀ n₁,
        aux_sym_7087 v (X i) (fun j => φ i (b j)) w (fun j => Φ i (e w j)) (-Real.log (v M))

def auxDef_10779 : Prop := ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
  numberFieldDef_40 n fun F K _ _ _ _ _ C => aux_sym_2928 aux_sym_7787 K = g → ∃ (L : ℕ) (X : Frame aux_sym_7787 K) (s : ℕ) (b : Fin s → aux_sym_7787)
    (e : ∀ w, Fin (dim g w) → K), AuxNs177 g n₀ n₁ N L C.z X b e ∧ aux_sym_270 C g n₀ n₁ N X b e A

def auxDef_11112 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g _ _ _ s r _ _ _ : ℕ) (_ : Frame k K)
    (_ : Fin s → k) (_ : ∀ w, Fin (dim g w) → K), (Fin r → Fin s → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (g n₀ n₁ m s r N L L' L₁ : ℕ) (z : Fin 2 → K)
    (X : Frame k K) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K) (u : Fin r → Fin s → k),
    AuxNs177 g n₀ n₁ N L z X b e → 2 ≤ m → AuxNs3805 X s m L' → AuxNs3805 X s 1 L₁ → p k K g n₀ n₁ m s r L L' L₁ X b e u

def AuxNs5669 : Prop := auxDef_11112 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (A : ℕ) (q : Fin g → k)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k), (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ aux_decl_303 n₀ n₁, (c ν w).det ≠ 0) →
    ∃ M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁, aux_sym_2482.aux_sym_7050 (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
      ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩

def AuxNs339 : Prop := auxDef_11112 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (f' : Fin (dim g m) → K)
  (f₁' : Fin g → K), AuxNs146 X m f' → AuxNs146 X 1 f₁' → ∃ Z : Finset k, ∀ T : Subfield k, (∀ a ∈ Z, a ∈ T) →
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k) M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    (∀ ν, q ν ∈ T) → (∀ ν w i j, c ν w i j ∈ T) →
    ∀ D : aux_sym_2482 k K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.aux_sym_7050 →
        D.aux_sym_373.auxDef_76 T ∧ (∀ i j, aux_sym_5600 Q' f' i j ∈ T) ∧ ∀ i j, aux_sym_5600 Q₁ f₁' i j ∈ T

def AuxNs182 : Prop := ∀ (g n n₀ n₁ A N L₁ m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  linearMapDef_91 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, numberFieldDef_40 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame aux_sym_7787 K)
    (b : Fin s → aux_sym_7787) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → aux_sym_7787) (f₁ : Fin g → K) Z V,
      AuxNs177 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → finrankLogFinsetDef X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → AuxNs4866 p b u →
        numberFieldFinrankFinsetDef_5 g n₀ n₁ N m X b e u ε (V + ε * (C.H + 1) + A₂)

def aux_sym_28 : Prop := numberFieldMvpolyDef_16

def auxDef_12542 : Prop := valuationNnrealDef_22 → finsetEvalDef
def auxDef_4578 : Prop := AuxNs2638 → AuxNs6470 → AuxNs315
def auxDef_6910 : Prop := AuxNs2638 → Val.AuxNs263 → AuxNs315 → valuationNnrealIInfDef_2
def auxDef_6000 : Prop := AuxNs2638 → Val.AuxNs263 → algHomEvalSumDef_4 → finsetEvalDef → AuxNs315 → valuationNnrealIInfDef
def auxDef_11719 : Prop := AuxNs2638 → valuationNnrealDef_8 → AuxNs315 → valuationNnrealIInfDef_2 → valuationNnrealIInfDef → AuxNs395
def auxDef_8423 : Prop := AuxNs2638 → AuxNs6470 → AuxNs170
def AuxNs4754 : Prop := AuxNs5479 → AuxNs395 → AuxNs285
def AuxNs1395 : Prop := AuxNs2638 → aux_sym_170.AuxNs263 → AuxNs315 → AuxNs395 → auxDef_110
def auxDef_7305 : Prop := derivationLinearMapDef_4 → aux_sym_170.AuxNs263 → AuxNs395 → auxDef_110 → auxDef_3403
def auxDef_3069 : Prop := aux_sym_170.AuxNs263 → subfieldDef_7
def auxDef_9779 : Prop := aux_sym_170.AuxNs263 → subfieldDef_7 → subfieldDef_8
def auxDef_12884 : Prop := AuxNs5479 → AuxNs332
def auxDef_5824 : Prop := AuxNs2638 → derivationAlgHomDef_22
def auxDef_13507 : Prop := ValuationNormNnrealStruct → auxDef_9735 → aux_sym_170.AuxNs263 → AuxNs395 → aux_sym_116
def auxDef_1472 : Prop := AuxStruct41 → auxDef_12150 → derivationLinearMapDef_4 → linearMapDef_51 → AuxNs1184 → auxDef_3403 → AuxNs332 → derivationAlgHomDef_22 → aux_sym_116 → AuxStruct92
def auxDef_12262 : Prop := AuxNs96.AuxNs263 → eventuallyDef_10
def auxDef_896 : Prop := aux_sym_170.AuxNs263 → AuxNs96.AuxNs263 → subfieldDef_8 → AuxNs332 → AuxStruct92 → eventuallyDef_10 → AuxNs29
def auxDef_4339 : Prop := valuationNnrealDef_8 → AuxNs9.AuxNs1230 → finrankLogSumDef
def auxDef_2368 : Prop := AuxNs9.AuxNs1230 → finrankLogSumDef → AuxNs404
def auxDef_13808 : Prop := AuxNs9.AuxNs1230 → finrankLogSumDef → aux_sym_644
def auxDef_5253 : Prop := AuxNs2638 → AuxNs6470 → AuxNs5479 → auxDef_2654
def auxDef_9135 : Prop := aux_sym_170.AuxNs263 → AuxNs96.AuxNs263 → AuxNs170 → subfieldDef_8 → auxDef_2654 → AuxNs345
def auxDef_3828 : Prop := AuxNs9.AuxNs1230 → AuxNs5479 → AuxNs395 → AuxNs170 → finrankLogSumDef → aux_sym_644 → auxDef_2654 → AuxNs345 → auxDef_11366
def auxDef_10773 : Prop := AuxNs5479 → AuxNs395 → AuxNs285 → auxDef_3403 → finrankLogSumDef → auxDef_2654 → auxDef_5947
def auxDef_11819 : Prop := AuxNs2638 → AuxNs6813.algHomDef_105 → auxDef_204
def auxDef_9506 : Prop := AuxNs2638 → AuxNs6470 → AuxNs315 → linearMapDef_100
def AuxNs5005 : Prop := AuxNs2638 → Val.AuxNs263 → algHomEvalSumDef_4 → AuxNs315 → auxDef_2983
def auxDef_3901 : Prop := AuxNs5479 → linearMapDef_100 → auxDef_2983 → auxDef_61
def auxDef_2660 : Prop := AuxNs96.AuxNs263 → auxDef_204 → auxDef_61 → AuxNs5869
def auxDef_4372 : Prop := AuxNs96.AuxNs263 → AuxNs450
def auxDef_953 : Prop := AuxNs2638 → AuxNs96.AuxNs263 → auxDef_61 → aux_sym_10408
def auxDef_13418 : Prop := AuxNs96.AuxNs263 → auxDef_61 → AuxNs450 → aux_sym_309
def auxDef_2450 : Prop := aux_sym_170.AuxNs263 → AuxNs96.AuxNs263 → AuxNs395 → AuxNs170 → subfieldDef_8 → AuxNs450 → AuxNs5183
def auxDef_9083 : Prop := AuxNs9.AuxNs1230 → aux_sym_170.AuxNs263 → AuxNs96.AuxNs263 → AuxNs5869 → AuxNs450 → aux_sym_309 → AuxNs5183 → auxDef_10779
def auxDef_544 : Prop := AuxNs96.AuxNs263 → AuxNs170 → AuxNs285 → AuxNs5669
def auxDef_6017 : Prop := derivationLinearMapDef_4 → AuxNs96.AuxNs263 → AuxNs395 → AuxNs170 → AuxNs285 → AuxNs339
def auxDef_2520 : Prop := AuxNs9.AuxNs1230 → AuxNs96.AuxNs263 → AuxNs332 → eventuallyDef_10 → AuxNs29 → AuxNs404 → auxDef_5947 → aux_sym_10408 → AuxNs5669 → AuxNs339 →
  AuxNs182
def auxDef_7596 : Prop := linearMapDef_30 → AuxNs345 → auxDef_10779 → AuxNs182 → aux_sym_28
def auxDef_5856 : Prop := AuxNs9.AuxNs1230 → auxDef_11366 → aux_sym_28 → AuxNs326

end aux_sym_5167.AuxNs6225.AuxStruct29
