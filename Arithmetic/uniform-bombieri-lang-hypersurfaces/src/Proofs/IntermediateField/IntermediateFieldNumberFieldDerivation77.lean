import Proofs.MvPolynomial.MvpolyMatrixDet136
import Proofs.Scheme.SchemeSheafIntermediateField2

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial NumberField Module Height aux_sym_4157 V.aux_sym_956 V.aux_sym_7037

def aux_sym_343 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K) (z : Fin n → K) : K :=
  (Matrix.of fun i j => δ j (z i)).det

def AuxNs1889 (K : Type) [Field K] [CharZero K] : Prop := ∀ (n : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K)), 0 < n →
  ∃ (m : ℕ) (f : Fin (n + 1) → K), (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧
    ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, aux_sym_343 δ fun a => z e a}

def aux_decl_864 (N : ℕ) (x : ℕ → ℂ) : IntermediateField ℚ ℂ := .adjoin ℚ (x '' Set.Iio N)

def AuxNs1402 (c : ℕ → ℕ) (N : ℕ) (x : ℕ → ℂ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* ℂ) (y : Fin N → F),
  (∀ j, i (y j) = x j) → logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ c (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AuxNs255 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∃ P : (ℕ × List AuxNs44) × ℕ → Prop, REPred P ∧ ∀ N E,
  (∀ s, P ((N, E), s) → ∀ x, auxDef_258 E x → AuxNs1402 (c s) N x) ∧
    ((∀ x, auxDef_258 E x → AuxNs1889 (aux_decl_864 N x)) → ∃ s, P ((N, E), s))

def AuxNs5342 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K),
  P.M + P.r ≤ g → AlgebraicIndependent ℚ (P.x ∘ T) → (∀ b, aux_sym_9536 g (P.x ∘ T) (P.x b)) → (∀ j, aux_sym_388 g (P.g j)) →
  m + (P.n + 1) ≤ g → (∀ i, AuxNs6360 g P.x (f i / P.aux_sym_10671 (P.x ∘ T) ^ m)) → (∃ j, P.g j = 1) →
  (∀ i, P.prodDef_20 m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), AuxNs3351 P.x y → aux_sym_6190 (G g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

abbrev AuxNs5881 : Type := AuxNs44 × List AuxNs44 × List AuxNs44 × ℕ × List (AuxNs44 × AuxNs44) × List AuxNs44 ×
  List (List (ℕ × List (AuxNs44 × List (List ℕ))))

def AuxNs1551 (Q : AuxNs44) (a : ℂ) (t : ℕ → ℂ) : Prop := Q.val (aux_decl_83 a t) = 0 ∧ (Q.aux_decl_81 0).val (aux_decl_83 a t) ≠ 0

namespace AuxNs5881

variable (c : AuxNs5881) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

def aux_sym_271 (j : ℕ) : ℂ := (c.2.1.getD j []).val (aux_decl_83 (1 / c.1.val (aux_sym_357 T η)) (aux_sym_357 (List.range N) η))

def AuxNs336 (l j : ℕ) : ℂ := 0 - ((c.2.2.1.getD j []).aux_decl_81 (l + 1)).val (aux_decl_83 (c.aux_sym_271 N T η j) (aux_sym_357 T η)) /
  ((c.2.2.1.getD j []).aux_decl_81 0).val (aux_decl_83 (c.aux_sym_271 N T η j) (aux_sym_357 T η))

def aux_sym_198 (i : ℕ) : ℂ :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (c.aux_sym_271 N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (c.aux_sym_271 N T η)

def aux_sym_14 (b : ℕ) (I : List ℕ) : ℂ := (Matrix.of fun a l : Fin T.length =>
  (c.AuxNs336 N T η l (I.getD a 0) * c.aux_sym_271 N T η b - c.aux_sym_271 N T η (I.getD a 0) * c.AuxNs336 N T η l b) /
    c.aux_sym_271 N T η b ^ 2).det

def AuxNs91 : Prop := c.1.val (aux_sym_357 T η) ≠ 0 ∧ c.aux_sym_271 N T η 0 = 1 ∧ c.2.2.1.length = c.2.1.length ∧
  (∀ j < c.2.1.length, c.aux_sym_271 N T η j ≠ 0 ∧ AuxNs1551 (c.2.2.1.getD j []) (c.aux_sym_271 N T η j) (aux_sym_357 T η)) ∧
  (∀ i < N, η i = 0 ∨ ∃ j < c.2.1.length, η i = c.aux_sym_271 N T η j) ∧
  (∀ l < T.length, AuxNs1551 (c.2.2.2.2.2.1.getD l []) (aux_sym_357 T η l)
    (aux_sym_357 (List.range T.length) fun i => c.aux_sym_198 N T η (i + 1) / c.aux_sym_198 N T η 0)) ∧
  ∀ i < T.length + 1, ∀ b < c.2.1.length, let e := (c.2.2.2.2.2.2.getD i []).getD b (0, [])
    (e.1 + 1) * c.aux_sym_198 N T η i = (e.2.map fun u => u.1.val (fun j => c.aux_sym_271 N T η j / c.aux_sym_271 N T η b) *
      ((List.range c.2.2.2.1).map fun k => c.aux_sym_14 N T η b (u.2.getD k [])).prod).sum

end AuxNs5881

def AuxNs1162 (N : ℕ) (η x : ℕ → ℂ) : Prop := AuxNs3351 (fun i : Fin N => η i) fun i => x i

def AuxNs2918 (s : ℕ) (T : List ℕ) (x : ℕ → ℂ) : Prop := aux_sym_6190 s fun l : Fin T.length => x (T.get l)

def auxDef_230 (s N r : ℕ) (x : ℕ → ℂ) : Prop := ∀ T : List ℕ, T.length = r → (∀ i ∈ T, i < N) → AuxNs2918 s T x

def AuxNs141 (N : ℕ) (T : List ℕ) (Q : List AuxNs44) (x : ℕ → ℂ) : Prop :=
  ∀ i < N, i ∈ T ∨ AuxNs1551 (Q.getD i []) (x i) (aux_sym_357 T x)

def listDef_83 : Prop := (AuxNs125 fun (a : (ℕ × List ℕ) × AuxNs5881) η => a.2.AuxNs91 a.1.1 a.1.2 η) ∧
  AuxNs125 fun (a : (ℕ × List ℕ) × List AuxNs44) η => AuxNs141 a.1.1 a.1.2 a.2 η

def computableListDef_10 : Prop := ∃ σ : List ℕ × AuxNs5881 → ℕ, Computable σ ∧ ∀ G : ℕ → ℕ, AuxNs5342 G → ∀ N T c η x s,
  (∀ i ∈ T, i < N) → AuxNs4317 T η → AuxNs5881.AuxNs91 c N T η → AuxNs1162 N η x → σ (T, c) ≤ s →
    AuxNs2918 (G s + s) T x ∨ AuxNs1402 (fun d => d * G (s + d)) N x

def auxDef_9857 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K))
  (η : Fin N → K), 0 < n → IntermediateField.adjoin ℚ (Set.range η) = ⊤ → AuxNs1889 K →
    ∃ (M m : ℕ) (x : Fin (M + 1) → K) (f : Fin (n + 1) → K), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ (∀ i, η i = 0 ∨ ∃ j, η i = x j) ∧
      (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧ ∀ i b,
        f i ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
          (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, aux_sym_343 δ fun a => x (I e a) / x b)

def auxDef_13547 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis ℚ t →
  (∃ δ : Basis (Fin n) K (Derivation ℚ K K), ∀ l a, δ l (t a) = if l = a then 1 else 0) ∧ ∀ a : K, ∃ Q : AuxNs44,
    Q.val (aux_decl_83 a ((List.ofFn t).getD · 0)) = 0 ∧ (Q.aux_decl_81 0).val (aux_decl_83 a ((List.ofFn t).getD · 0)) ≠ 0

def auxDef_9353 : Prop := ∀ N T Q η, T ≠ [] → (∀ i ∈ T, i < N) → AuxNs4317 T η → AuxNs141 N T Q η → AuxNs1889 (aux_decl_864 N η) →
  ∃ c : AuxNs5881, c.AuxNs91 N T η

def auxDef_4900 : Prop := ∀ N T Q x, T.Nodup → (∀ i ∈ T, i < N) → AuxNs141 N T Q x →
  ∃ η, AuxNs4317 T η ∧ AuxNs141 N T Q η ∧ AuxNs1162 N η x

def AuxNs4726 : Prop := ∀ N T Q, (∀ i ∈ T, i < N) →
  (∃ Z : Finset (ℕ → ℂ), ∀ η, AuxNs4317 T η → AuxNs141 N T Q η → ∃ ζ ∈ Z, AuxNs1162 N η ζ ∧ AuxNs1162 N ζ η) ∧
    ∀ η x, AuxNs4317 T x → AuxNs141 N T Q η → AuxNs1162 N η x → ∃ σ : ℂ →+* ℂ, ∀ i < N, σ (η i) = x i

def auxDef_2983 : Prop := ∃ l : (ℕ × ℕ) × ℕ → List (List AuxNs44), Computable l ∧ ∀ s N T x, (∀ i ∈ T, i < N) →
  auxDef_230 s N (T.length + 1) x → AuxNs2918 (s * s + s + 1) T x ∨ T.Nodup ∧ ∃ Q ∈ l ((N, T.length), s), AuxNs141 N T Q x

def AuxNs1709 : Prop := ∀ s N x, auxDef_230 s N 1 x → AuxNs1402 (fun d => d * (N * (s + 1))) N x

def AuxStruct203 : Prop := ∃ P : ((ℕ × List AuxNs44) × List ℕ × List AuxNs44) × ℕ → Prop, REPred P ∧ ∀ N E T Q, (∀ i ∈ T, i < N) →
  (∀ s, P (((N, E), T, Q), s) → ∀ G : ℕ → ℕ, AuxNs5342 G → T.Nodup → ∀ x, auxDef_258 E x → AuxNs141 N T Q x →
    AuxNs2918 (G s + s) T x ∨ AuxNs1402 (fun d => d * G (s + d)) N x) ∧
  (T ≠ [] → (∀ x, auxDef_258 E x → AuxNs1889 (aux_decl_864 N x)) → ∃ s₀, ∀ s, s₀ ≤ s → P (((N, E), T, Q), s))

def numberFieldRingHomDef_3 : Prop := (∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    HasTrdeg2 k K n → (0 < n → algHomDef_167 k K n) → AuxNs1889 K) ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L], K ≃+* L → AuxNs1889 K → AuxNs1889 L

def intermediateFieldNumberFieldMvpolyDef_22 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S Δ : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N) (e : ℕ) (h : MvPolynomial (Fin N) k), AuxNs5459.HyperbolicModuloInternal S Δ → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → h.IsHomogeneous e → (∀ x ∈ Δ, aeval x h = 0) → aeval y h ≠ 0 →
      AuxNs1889 (IntermediateField.adjoin k (Set.range y))

def AuxNs5169 : Prop := MvpolyMatrixDetStruct3 → RingHomComplexComputableStruct → MatrixDetComputableStruct → listDef_83

def AuxNs2384 : Prop := mvpolyCoeffMultisetDef → AuxNs3435 → MvpolyMatrixDetStruct3 → matrixDetSumDef_7 → auxDef_13547 → computableListDef_10

def AuxNs1295 : Prop := numberFieldDerivationMatrixDef_2 → algHomDef_266 → auxDef_9857

def AuxNs2554 : Prop := mvpolyCoeffMultisetDef → derivationDef_58 → auxDef_13547

def AuxNs483 : Prop := mvpolyCoeffMultisetDef → auxDef_13547 → auxDef_9857 → auxDef_9353

def AuxNs1926 : Prop := mvpolyCoeffMultisetDef → auxDef_4900

def AuxNs5598 : Prop := mvpolyCoeffMultisetDef → AuxNs4726

def AuxNs5005 : Prop := mvpolyCoeffMultisetDef → AuxNs3435 → MvpolyMatrixDetStruct3 → AuxNs1838 → auxDef_2983

def AuxNs1326 : Prop := mvpolyCoeffMultisetDef → AuxNs3435 → MvpolyMatrixDetStruct3 → AuxNs1838 → RingHomComplexComputableStruct → MatrixDetComputableStruct → auxDef_132 →
  complexComputableListDef → listDef_83 → computableListDef_10 → auxDef_9353 → auxDef_4900 → AuxNs4726 → AuxStruct203

def AuxNs2313 : Prop := (∃ G, Computable G ∧ Monotone G ∧ AuxNs5342 G) → AuxNs3435 → AuxNs1838 → auxDef_2983 →
  AuxNs1709 → AuxStruct203 → AuxNs255

def AuxNs876 : Prop := numberFieldDef_217 → derivationDef_58 → numberFieldDerivationMatrixDef_2 → numberFieldRingHomDef_3

def AuxNs2676 : Prop := AuxNs5459.mvpolyComplexAevalDef_3 → numberFieldRingHomDef_3 → intermediateFieldNumberFieldMvpolyDef_22

end aux_sym_5167.AuxNs5782
