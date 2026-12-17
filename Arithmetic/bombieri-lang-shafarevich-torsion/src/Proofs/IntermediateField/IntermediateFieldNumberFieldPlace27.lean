import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly6
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank
import Proofs.NumberField.NumberFieldPlacePoly5
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.K
open MvPolynomial Module
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)

variable {N : ℕ}
instance aux_sym_1319 {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) : NumberField (IntermediateField.adjoin ℚ (Set.range x)) :=
  { to_finiteDimensional :=
      IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral }
def aux_decl_70 {ι : Type} [Fintype ι] (x : ι → aux_sym_7787) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
    IntermediateField.adjoin ℚ (Set.range x))) / finrank ℚ (IntermediateField.adjoin ℚ (Set.range x))
def aux_decl_69 (u : aux_sym_7787) : ℝ := aux_decl_70 ![u, 1]
def aux_decl_307 (a : Fin N → aux_sym_7787) : ℝ := aux_decl_70 (aux_sym_41 a)
structure AuxNs4953 (E : IntermediateField ℚ aux_sym_7787) (p₀ D : ℕ) (θ : ℝ) where
  X : Type
  v : X → AbsoluteValue aux_sym_7787 ℝ
  τ : X → aux_sym_7787 ≃+* aux_sym_7787
  M : (X → ℝ) →ₗ[ℝ] ℝ
  aux_sym_2268 : ∀ x, IsNonarchimedean (v x)
  int : ∀ x (n : ℕ), 1 ≤ n → n ≤ p₀ → v x n = 1
  law : ∀ x a, τ x a ∈ E → v x a ≤ 1 → v x (τ x a - a) < 1
  aux_sym_10411 : ∀ x a, (minpoly ℚ a).natDegree ≤ D → v x a < 1 → v x a ≤ Real.exp (-1)
  aux_sym_4795 : ∀ x, ∃ ϖ, v x ϖ = Real.exp (-1)
  one : M 1 = 1
  pos : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → (∃ C, ∀ x, f x ≤ C) → 0 ≤ M f
  aux_sym_7617 : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) aux_sym_7787) (f : X → ℝ), A.det ≠ 0 → (∃ C, ∀ x, |f x| ≤ C) →
    (∀ x, f x ≤ AuxNs604.aux_sym_3781 (v x) A) → θ * M f ≤ ∑ i, aux_decl_70 (A i) + r * Real.log r
def aux_sym_1749 (v : AbsoluteValue aux_sym_7787 ℝ) (u u' : aux_sym_7787) : ℝ :=
  Real.log (max 1 (Real.exp 1 * (v (u - u') / (max (v u) 1 * max (v u') 1))))
variable {E : IntermediateField ℚ aux_sym_7787} {p₀ D : ℕ} {θ : ℝ}
def AuxNs4953.aux_sym_330 (μ : AuxNs4953 E p₀ D θ) (a b : μ.X → aux_sym_7787) : ℝ := μ.M fun x => aux_sym_1749 (μ.v x) (a x) (b x)
def AuxNs4953.aux_sym_246 (μ : AuxNs4953 E p₀ D θ) (c : μ.X → aux_sym_7787) (ψ : (Fin N → aux_sym_7787) → aux_sym_7787) (a b : Fin N → aux_sym_7787) : ℝ :=
  μ.aux_sym_330 (fun x => (μ.τ x).symm (c x * ψ (μ.τ x ∘ a))) fun x => c x * ψ b
def AuxNs790 (E : IntermediateField ℚ aux_sym_7787) (T : ℕ) (ψ : (Fin N → aux_sym_7787) → aux_sym_7787) (B : aux_sym_918 N) : Prop := ∃ A : aux_sym_918 N, aux_sym_9773 E A ∧ aux_sym_9773 E B ∧
  A.totalDegree ≤ T ∧ B.totalDegree ≤ T ∧ ∀ y, eval y B ≠ 0 → ψ y = eval y A / eval y B
def AuxNs4233 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω) (k : ℕ) (P : (Fin N → aux_sym_7787) → (Fin N → aux_sym_7787) → Prop) : Prop :=
  ∀ q : aux_sym_3199 N, q.totalDegree ≤ k → aeval (Sum.elim ξ η) q ≠ 0 → ∃ a b, P a b ∧
    aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) ∧ eval (Sum.elim a b) q ≠ 0
def aux_sym_10453 (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (H : ℝ) (a : Fin N → aux_sym_7787) : Prop := den Φ a ≠ 0 ∧ aux_decl_307 a ≤ H ∧ aux_decl_307 (aux_sym_47 Φ a) ≤ H
def aux_sym_2464 (Φ : AuxNs.aux_sym_328 aux_sym_7787 N) (U : ℝ) (a : Fin N → aux_sym_7787) : Prop := den Φ a ≠ 0 ∧ aux_decl_307 a ≤ aux_decl_307 (aux_sym_47 Φ a) + U
def aux_sym_5955 (f : AuxNs.aux_sym_328 aux_sym_7787 N) (A : aux_sym_918 N) (m : ℕ) (y : Fin N → aux_sym_7787) : aux_sym_7787 := eval y A / den f y ^ m
def AuxNs163 (f : AuxNs.aux_sym_328 aux_sym_7787 N) (n₀ : ℕ) {n : ℕ} (A : Fin n → aux_sym_918 N) (m : ℕ) : Prop := ∀ v : AbsoluteValue aux_sym_7787 ℝ,
  IsNonarchimedean v → (∀ j : ℕ, 1 ≤ j → j ≤ n₀ → v j = 1) → ∀ y y', den f y ≠ 0 → den f y' ≠ 0 → aux_sym_47 f y = aux_sym_47 f y' →
    (∀ i, ∃ u, v (aux_sym_5955 f (A i) m y - u) < v u ∧ v (aux_sym_5955 f (A i) m y' - u) < v u) → y = y'
def Lift {K : Type} [Field K] {e : ℕ} (σ : K →+* aux_sym_7787) (f : aux_sym_328 K N e) (g : AuxNs.aux_sym_328 aux_sym_7787 N) : Prop :=
  g.d = e ∧ ∀ i, g.F i = map σ (f.F i)

structure aux_sym_6097 (L : Type) [Field L] [NumberField L] (p₀ : ℕ) where
  S : Finset (NumberField.FinitePlace L)
  p : NumberField.FinitePlace L → ℕ
  τ : NumberField.FinitePlace L → L ≃+* L
  prime : ∀ w ∈ S, (p w).Prime ∧ p₀ < p w ∧ w (p w : L) < 1
  law : ∀ w ∈ S, ∀ a, w (τ w a) = w a ∧ (w a ≤ 1 → w (τ w a - a) < 1)
def AuxNs5263 {K : Type} [Field K] (σ σ' : K →+* aux_sym_7787) (p₀ : ℕ) (θ : ℝ) : Prop := ∀ Y : Finset aux_sym_7787,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* aux_sym_7787) (s s' : K →+* L), j.comp s = σ ∧ j.comp s' = σ' ∧
    (∀ y ∈ Y, y ∈ j.range) ∧ ∃ Λ : aux_sym_6097 L p₀, (∀ w ∈ Λ.S, ∀ a, Λ.τ w (s a) = s' a) ∧
      θ * finrank ℚ L ≤ ∑ w ∈ Λ.S, -Real.log (w (Λ.p w : L))

def aux_sym_7776 : Prop := (∀ (L ι : Type) [Field L] [NumberField L] [Fintype ι] (j : L →+* aux_sym_7787) (x : ι → L),
    aux_decl_70 (j ∘ x) = Height.logHeight x / finrank ℚ L) ∧
  (∀ N (a : Fin N → aux_sym_7787), 0 ≤ aux_decl_307 a ∧ (∀ l, aux_decl_69 (a l) ≤ aux_decl_307 a) ∧ ∀ H : ℝ, (∀ l, aux_decl_69 (a l) ≤ H) → aux_decl_307 a ≤ N * H) ∧
  ∀ (ι : Type) (s : Finset ι) (u : aux_sym_7787) (t : ι → aux_sym_7787) (H : ℝ), aux_decl_69 u ≤ H → (∀ i ∈ s, aux_decl_69 (t i) ≤ H) →
    aux_decl_69 (∑ i ∈ s, (u - t i)) ≤ s.card * (2 * H + 2)
def auxDef_8634 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* aux_sym_7787) (p₀ D : ℕ) (θ : ℝ)
  (E : IntermediateField ℚ aux_sym_7787) [FiniteDimensional ℚ E], 0 < θ → 1 ≤ D → AuxNs5263 σ σ' p₀ θ → ∃ μ : AuxNs4953 E p₀ D (θ / D), ∀ x a, μ.τ x (σ a) = σ' a
def auxDef_3028 : Prop := ∀ (K : Type) [Field K] (p₀ : ℕ) (θ : ℝ) (σ σ' : K →+* aux_sym_7787), AuxNs5263 σ σ' p₀ θ → AuxNs5263 σ' σ p₀ θ
def auxDef_11107 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ) (K₁ : IntermediateField ℚ K), 0 ≤ θ →
  (∀ σ σ' : K →+* aux_sym_7787, AuxNs5263 σ σ' p₀ θ → ∀ a ∈ K₁, σ a = σ' a) →
    numberFieldLogDef_14 K₁ ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)
def finrankDef_43 : Prop := ∀ E p₀ D θ (μ : AuxNs4953 E p₀ D θ), (∀ a b, μ.aux_sym_330 a b = μ.aux_sym_330 b a) ∧
  (∀ a b c, μ.aux_sym_330 a c ≤ μ.aux_sym_330 a b + μ.aux_sym_330 b c) ∧ ∀ [FiniteDimensional ℚ E],
    finrank ℚ E ^ 2 ≤ D → ∀ u : μ.X → aux_sym_7787, (∀ x, u x ∈ E) → μ.aux_sym_330 (fun x => (μ.τ x).symm (u x)) u = 0
def cardDef_83 : Prop := ∀ E p₀ D θ (μ : AuxNs4953 E p₀ D θ) [FiniteDimensional ℚ E] (M : ℕ), 0 < θ → 1 ≤ M →
  finrank ℚ E ≤ D → ∃ c : Fin (2 * M + 1) → μ.X → aux_sym_7787, (∀ i x, c i x ∈ E) ∧ ∀ (J : Type) (s : Finset J) (u t : J → aux_sym_7787)
    (H ε : ℝ), (∀ j ∈ s, u j ∈ E ∧ u j ≠ 0 ∧ aux_decl_69 (u j) ≤ H ∧ ∀ i, μ.aux_sym_330 (fun x => c i x * u j) (fun x => c i x * t j) ≤ ε) →
    s.card * ((2 * M + 1) * ε + (2 * H + 4) / (θ * M)) < 1 → ∃ x, ∀ j ∈ s, μ.v x (t j - u j) < μ.v x (u j)
def auxDef_11769 : Prop := ∀ N, ∃ c : ℕ, ∀ E p₀ D θ (μ : AuxNs4953 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → aux_sym_7787) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → AuxNs292 ξ → AuxNs790 E R ψ B → aeval η B ≠ 0 →
  AuxNs4233 ξ η (Φ.d ^ c) (fun a b => aux_sym_10453 Φ H a ∧ aux_sym_10453 Φ' H b ∧ μ.aux_sym_246 cc ψ a b ≤ β₀) → ∃ q : aux_sym_3199 N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      aux_sym_10453 Φ H a → aux_sym_10453 Φ' H b → μ.aux_sym_246 cc ψ a b ≤ β₀ + 1 / R
def auxDef_13383 : Prop := ∀ N, ∃ c : ℕ, ∀ (S : Set (aux_sym_3199 N)) (Φ Φ' : AuxNs.aux_sym_328 aux_sym_7787 N) (Ω : Type) [Field Ω] [Algebra aux_sym_7787 Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → AuxNs6552 S R → Top S (Sum.elim ξ η) →
  AuxNs292 ξ → (∀ l, aux_sym_9507 aux_sym_7787 ξ (η l)) →
  AuxNs4233 ξ η (Φ.d ^ c) (fun a b => aux_sym_2464 Φ U a ∧ aux_sym_2464 Φ' U b ∧ aux_decl_307 (aux_sym_47 Φ a) ≤ U ∧ ∀ l, aux_decl_69 (aux_sym_47 Φ' b l) ≤ h₀) →
  ∃ q : aux_sym_3199 N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    aux_sym_407 aux_sym_7787 (Sum.elim ξ η) ≤ aux_sym_407 aux_sym_7787 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → aux_sym_2464 Φ U a → aux_sym_2464 Φ' U b →
      ∀ l, aux_decl_69 (aux_sym_47 Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + aux_decl_307 (aux_sym_47 Φ a))
def auxDef_1129 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : aux_sym_328 K N e) (X Y : Set (auxDef_270 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y → AuxStruct27 (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * aux_decl_307 a ≤ aux_decl_307 (aux_sym_47 g a) + e ^ c * U
def auxDef_13919 : Prop := ∀ N, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : aux_sym_328 K N e) (X Y : Set (auxDef_270 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.AuxNs8 X Y → AuxNs1402 U X → AuxNs1402 U Y → AuxStruct27 (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      AuxNs163 g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • aux_sym_41 a ∈ X → ∀ i,
        aux_decl_69 (aux_sym_5955 g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U

def aux_sym_1032 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N) (j : ℕ) (a : Fin N → Ω) (n : ℕ) : Fin N → Ω :=
  Nat.rec a (fun n b => aux_sym_47 (f (j + n)) b) n
def AuxNs149 {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (f : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N) (j n : ℕ) (a : Fin N → Ω) : Prop :=
  ∀ i < n, den (f (j + i)) (aux_sym_1032 f j a i) ≠ 0
structure AuxNs6111 (N L W c₀ p₀ : ℕ) where
  (D : ℕ) (θ U : ℝ)
  E : IntermediateField ℚ aux_sym_7787
  μ : AuxNs4953 E p₀ D θ
  fin : FiniteDimensional ℚ E
  (f f' : ℕ → AuxNs.aux_sym_328 aux_sym_7787 N)
  Dg : (Fin N → aux_sym_7787) → (Fin N → aux_sym_7787) → Prop
  (n m : ℕ → ℕ)
  A : ∀ j, Fin (n j) → aux_sym_918 N
  finrank_fld_4 : finrank ℚ E ≤ W ∧ finrank ℚ E ^ 2 ≤ D
  hU : 1 ≤ U ∧ U ≤ θ * W ^ c₀
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2 ∧ (f' j).d = (f j).d ∧ ∀ i, aux_sym_9773 E ((f' j).F i)
  cr : ∀ j < L, ∀ a, (den (f j) a ≠ 0 → W * aux_decl_307 a ≤ aux_decl_307 (aux_sym_47 (f j) a) + U) ∧
    (den (f' j) a ≠ 0 → W * aux_decl_307 a ≤ aux_decl_307 (aux_sym_47 (f' j) a) + U)
  aux_sym_3807 : ∀ j < L, n j ≤ W ^ c₀ ∧ m j ≤ W ^ c₀ ∧ AuxNs163 (f' j) (W ^ c₀) (A j) (m j) ∧
    ∀ i, aux_sym_9773 E (A j i) ∧ (A j i).totalDegree ≤ W ^ c₀
  dg : ∀ a b, Dg a b → AuxNs149 f 0 L a ∧ AuxNs149 f' 0 L b ∧ ∀ j ≤ L, aux_decl_307 (aux_sym_1032 f 0 a j) ≤ U ∧ aux_decl_307 (aux_sym_1032 f' 0 b j) ≤ U ∧
    (∀ l, aux_sym_1032 f 0 a j l ∈ E ∧ aux_sym_1032 f' 0 b j l ∈ E) ∧ (∀ x, μ.τ x ∘ aux_sym_1032 f 0 a j = aux_sym_1032 f' 0 b j) ∧
    (j < L → ∀ i, eval (aux_sym_1032 f' 0 b j) (A j i) ≠ 0 ∧ aux_decl_69 (aux_sym_5955 (f' j) (A j i) (m j) (aux_sym_1032 f' 0 b j)) ≤ U)
def auxDef_11668 : Prop := ∀ N c₀, ∃ L k : ℕ, ∀ W, k ≤ W → ∀ w : AuxNs6111 N L W c₀ (W ^ k), ∃ (q q' : aux_sym_918 N) (G : Fin N → aux_sym_918 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
def auxDef_2713 : Prop := aux_sym_10825 → AuxNs2474 → AuxNs539 → auxDef_3800 → AuxNs3028 → auxDef_13858 → auxDef_10392 → auxDef_2625 → auxDef_4593 → aux_sym_7776 → finrankDef_43 → cardDef_83 → auxDef_11769 → auxDef_13383 → auxDef_11668
def aux_decl_906 : Prop := aux_sym_7776 → auxDef_8634 → auxDef_3028 → auxDef_11107 → auxDef_1129 → auxDef_13919 → auxDef_11668 → ∀ N, auxDef_5558 N

end aux_sym_10004.K
