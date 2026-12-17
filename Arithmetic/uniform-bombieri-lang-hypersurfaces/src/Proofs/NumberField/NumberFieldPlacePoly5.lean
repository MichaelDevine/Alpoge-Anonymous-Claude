import Proofs.NumberField.NumberFieldPlacePoly13

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def aux_sym_918 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  (∀ n : ℕ, 1 ≤ n → n < p → w (n : L) = 1) ∧
  ∀ (D : ℕ) (u : L), (minpoly ℚ u).natDegree ≤ D → w u < 1 → w u ^ D ≤ w (p : L)

def aux_sym_3199 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (p : ℕ), p.Prime → w (p : L) < 1 →
  ∀ (ι : Type) [Fintype ι] (a b : ι → L), Fintype.card ι + 1 < p →
    ∃ c : L, ∀ i, w (a i + c * b i) = max (w (a i)) (w (b i))

def aux_sym_7320 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (a b c : L),
  aux_sym_78 w ![a, 1] ![b, 1] = w (a - b) / (max (w a) 1 * max (w b) 1) ∧ aux_sym_78 w ![a, 1] ![b, 1] ≤ 1 ∧
  aux_sym_78 w ![a, 1] ![b, 1] = aux_sym_78 w ![b, 1] ![a, 1] ∧
  aux_sym_78 w ![a, 1] ![c, 1] ≤ max (aux_sym_78 w ![a, 1] ![b, 1]) (aux_sym_78 w ![b, 1] ![c, 1]) ∧
  (w a ≤ 1 → (aux_sym_78 w ![a, 1] ![b, 1] < 1 ↔ w (a - b) < 1))

def place_ring_hom_aux : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D : ℕ) (Λ : aux_sym_5838 s s' p₀)
  (a b c : FinitePlace L → L), (∀ w ∈ Λ.S, 0 < Λ.aux_sym_73 w) ∧ Λ.aux_sym_330 D a b = Λ.aux_sym_330 D b a ∧
    Λ.aux_sym_330 D a c ≤ Λ.aux_sym_330 D a b + Λ.aux_sym_330 D b c ∧ (1 ≤ D → Λ.aux_sym_330 D a a = 0) ∧
    ∑ w ∈ Λ.S.filter (fun w => ¬ aux_sym_78 w ![a w, 1] ![b w, 1] < 1), Λ.aux_sym_73 w ≤ Λ.aux_sym_330 D a b

def aux_decl_683 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ : ℕ) (Λ : aux_sym_5838 s s' p₀),
  ∃ Λ' : aux_sym_5838 s' s p₀, Λ'.wt = Λ.wt

def aux_decl_800 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : AuxStruct10 K L) (τ : AuxNs2911 K L)
  (x : K), S.aux_sym_246 τ (S.aux_sym_92 x) = 0

def aux_sym_2651 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (j : L →+* aux_sym_4014),
  (∀ σ : K →+* aux_sym_4014, ∃ s : K →+* L, j.comp s = σ) → ∀ (w : FinitePlace L) (p : ℕ), (p : ℤ) ∣ discr K → w (p : L) < 1 →
    ∃ s s' : K →+* L, s ≠ s' ∧ ∀ a : K, w (s a) ≤ 1 → w (s' a - s a) < 1

def aux_sym_4887 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log p

def aux_sym_10220 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p₀ : ℕ) (θ : ℝ), 0 ≤ θ →
  (∀ σ σ' : K →+* aux_sym_4014, σ ≠ σ' → ¬ AuxNs5263 σ σ' p₀ θ) →
    Real.log |(discr K : ℝ)| ≤ (finrank ℚ K : ℝ) ^ 2 * ((finrank ℚ K : ℝ) ^ 2 * θ + 2 * p₀)

def aux_sym_7170 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) : ℝ :=
  if IsNonarchimedean v then 0 else 2 * r * Real.log r

def aux_sym_8729 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (S : Matrix (Fin r) (Fin r') L),
  (∀ c, S.mulVec c = 0 → c = 0) → ∃ g : Fin r' ↪ Fin r, (S.submatrix g id).det ≠ 0 ∧
    ∀ l a, v ((S * (S.submatrix g id)⁻¹) l a) ≤ 1

def aux_sym_5471 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (r r' : ℕ) (M M' : Matrix (Fin r) (Fin r) L)
  (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ), M.det ≠ 0 → M'.det ≠ 0 →
  (∀ c, T.mulVec c = 0 → c = 0) → M * S = Matrix.diagonal la * (M * T) → M' * S = Matrix.diagonal la' * (M' * T) →
  0 < a → (∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i)) →
  (∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') →
    Real.log a - Real.log a' ≤ aux_sym_3781 v M + aux_sym_3781 v M' + 2 * aux_sym_7170 v r

def aux_sym_5185 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (M : Matrix (Fin r) (Fin r) L), M.det ≠ 0 →
  (∀ S : Finset (FinitePlace L), ∑ w ∈ S, aux_sym_3781 w.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)) ∧
  ∀ v : InfinitePlace L, aux_sym_3781 v.1 M ≤ ∑ i, logHeight (M i) + finrank ℚ L * (r * Real.log r)

def aux_sym_9015 : Prop := ∀ (L aux_sym_3628 ι : Type) [Field L] [Fintype ι] (V V' : Submodule L (aux_sym_3628 → L)) (g : ι → aux_sym_3628 → L)
  (Z Z' : Finset aux_sym_3628), V' ≤ V → Submodule.span L (Set.range g) = V →
  (∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) →
  ∃ (z z' : Fin (aux_sym_332 V Z) ↪ aux_sym_3628) (c : Fin (aux_sym_332 V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
    (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧ (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
    ∀ (v : AbsoluteValue L ℝ) (s t : aux_sym_3628 → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
      (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
      (∀ I : Finset (Fin (aux_sym_332 V Z)), I.card = aux_sym_332 V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
      (∀ I : Finset (Fin (aux_sym_332 V Z)), I.card = aux_sym_332 V' Z → ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
        Real.log a - Real.log a' ≤ aux_sym_3781 v (Matrix.of fun i l => g (c l) (z i)) +
          aux_sym_3781 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * aux_sym_7170 v (aux_sym_332 V Z)

def aux_sym_6276 : Prop := ∀ (K L : Type) [Field K] [Field L] [NumberField L] (s s' : K →+* L) (p₀ D n k j : ℕ)
  (Λ : aux_sym_5838 s s' p₀) (U : ℝ) (A A' : Set L) (Z Z' : Finset (L × L)) (α β α' β' : FinitePlace L → L),
  (finrank ℚ L : ℝ) ≤ U → AuxNs5479 U n A → AuxNs5479 U n A' → n ^ 2 = k + 1 → j * D ≤ k →
  (∀ z, z ∈ Z ∨ z ∈ Z' → z.1 ∈ A ∧ z.2 ∈ A') →
  (∀ G ∈ box k k, (∀ z ∈ Z, ev G z = 0) ↔ ∀ z ∈ Z', ev G z = 0) → 2 * aux_sym_332 (polySubmoduleDef L k k) Z + 1 ≤ p₀ →
  ∃ T ⊆ Z, ∃ T' ⊆ Z', T.card = aux_sym_332 (polySubmoduleDef L k k) Z ∧ T'.card = aux_sym_332 (polySubmoduleDef L k k) Z ∧
    j * (∑ z ∈ T, Λ.aux_sym_330 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ∑ z ∈ T', Λ.aux_sym_330 D (fun w => α w * z.1 + β w) (fun w => α' w * z.2 + β' w) -
      ((aux_sym_332 (polySubmoduleDef L k k) Z : ℝ) - aux_sym_332 (polySubmoduleDef L (k - j * D) (k - j * D)) Z) * Λ.wt) ≤
        16 * aux_sym_332 (polySubmoduleDef L k k) Z * n * U

def polyFinrankSubmoduleDef : Prop := ∀ (L : Type) [Field L] (p q p' q' : ℕ) (G H : L[X][X]),
  (G ∈ box p q → H ∈ box p' q' → G * H ∈ box (p + p') (q + q')) ∧ (G ∈ box p q → H ∈ box p q → G + H ∈ box p q) ∧
  (∀ c : L, G ∈ box p q → c • G ∈ box p q) ∧ (G ∈ box p q ↔ swap G ∈ box q p) ∧
  (G ≠ 0 → H ≠ 0 → aux_decl_550 (G * H) = aux_decl_550 G + aux_decl_550 H ∧ polyDef_208 (G * H) = polyDef_208 G + polyDef_208 H) ∧
  (G ∈ box p q ↔ G.natDegree ≤ q ∧ ∀ l, (G.coeff l).natDegree ≤ p) ∧
  (∀ z : L × L, ev (swap G) z.swap = ev G z) ∧ aux_decl_550 (swap G) = polyDef_208 G ∧ polyDef_208 (swap G) = aux_decl_550 G ∧
  (∀ m, AuxNs699 m G → AuxNs699 m (swap G)) ∧
  finrank L (Submodule.span L (box p q : Set L[X][X])) = (p + 1) * (q + 1) ∧
  ∀ φ, φ ∈ polySubmoduleDef L p q ↔ ∃ G ∈ box p q, ev G = φ

def polyCardDef_3 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (aux_sym_1797 : L[X][X]) (x : L), AuxNs699 m aux_sym_1797 →
  aux_sym_347 aux_sym_1797 x ≠ 0 ∧ (aux_sym_8060 aux_sym_1797 x).card ≤ polyDef_208 aux_sym_1797 ∧ ∀ y, y ∈ aux_sym_8060 aux_sym_1797 x ↔ ev aux_sym_1797 (x, y) = 0

def finsetCardDef_34 : Prop := ∀ (L : Type) [Field L] (p q : ℕ) (A B : Finset L), p < A.card →
  (q < B.card → (∀ G ∈ box p q, (∀ z ∈ A ×ˢ B, ev G z = 0) → G = 0) ∧ aux_sym_332 (polySubmoduleDef L p q) (A ×ˢ B) = (p + 1) * (q + 1)) ∧
  ∀ y : L, aux_sym_332 (polySubmoduleDef L p q) (A ×ˢ {y}) = p + 1 ∧ ∀ G ∈ box p q, (∀ x ∈ A, ev G (x, y) = 0) → ∀ x, ev G (x, y) = 0

def polySubmoduleEvalDef : Prop := ∀ (L ι : Type) [Field L] (k : ℕ) (g g' : ι → L[X]), Submodule.span L (Set.range g) = degreeLT L (k + 1) →
  Submodule.span L (Set.range g') = degreeLT L (k + 1) →
    Submodule.span L (Set.range fun (a : ι × ι) (z : L × L) => (g a.1).eval z.1 * (g' a.2).eval z.2) = polySubmoduleDef L k k

def AuxNs335 : Prop := ∀ (L W : Type) [Field L] [AddCommGroup W] [Module L W] [FiniteDimensional L W] (aux_sym_1797 : L[X][X]) (p q : ℕ)
  (ψ : W →ₗ[L] L[X][X]), aux_sym_1797 ≠ 0 → aux_decl_550 aux_sym_1797 ≤ p → polyDef_208 aux_sym_1797 ≤ q → (∀ c, ψ c ∈ box p q) →
  (p + 1) * (q + 1) < finrank L W + (p + 1 - aux_decl_550 aux_sym_1797) * (q + 1 - polyDef_208 aux_sym_1797) → ∃ c, c ≠ 0 ∧ aux_sym_1797 ∣ ψ c

def aux_sym_2246 : Prop := ∀ (L : Type) [Field L] (m p q : ℕ) (aux_sym_1797 G : L[X][X]) (Z : Finset (L × L)), AuxNs699 m aux_sym_1797 → G ∈ box p q →
  ¬ aux_sym_1797 ∣ G → (∀ z ∈ Z, ev aux_sym_1797 z = 0 ∧ ev G z = 0) → Z.card ≤ m ^ 2 * (p + q)

def aux_sym_6164 : Prop := ∀ (L : Type) [Field L] (m k : ℕ) (aux_sym_1797 : L[X][X]) (Z : Finset (L × L)), AuxNs699 m aux_sym_1797 → m ≤ k →
  (∀ z ∈ Z, ev aux_sym_1797 z = 0) → 2 * m ^ 2 * k < Z.card →
    aux_sym_332 (polySubmoduleDef L k k) Z + aux_decl_550 aux_sym_1797 * polyDef_208 aux_sym_1797 = (aux_decl_550 aux_sym_1797 + polyDef_208 aux_sym_1797) * (k + 1)

def aux_sym_8862 : Prop := ∀ (L ι κ : Type) [Field L] [NumberField L] [Fintype κ] (row : ι → κ → L) (J : ℝ) (c : κ → L), 0 ≤ J →
  (∀ i, logHeight (row i) ≤ J) → c ≠ 0 → (∀ i, row i ⬝ᵥ c = 0) → ∃ c' : κ → L, c' ≠ 0 ∧ (∀ i, row i ⬝ᵥ c' = 0) ∧
    logHeight c' ≤ Fintype.card κ * J + finrank ℚ L * (Fintype.card κ : ℝ) ^ 2

def aux_sym_11020 : Prop := ∀ (L : Type) [Field L] [NumberField L] (m M : ℕ) (U : ℝ) (aux_sym_1797 : L[X][X]) (Z : Finset (L × L)),
  AuxNs699 m aux_sym_1797 → 2 ≤ M → (finrank ℚ L : ℝ) ≤ U →
  (∀ z ∈ Z, ev aux_sym_1797 z = 0 ∧ logHeight₁ z.1 ≤ 2 * U ∧ logHeight₁ z.2 ≤ 2 * U) → 3 * m ^ 3 * M < Z.card →
  ∃ aux_sym_2678 : Finset (L × L), aux_sym_2678.card ≤ 3 * m ^ 3 * M ∧ ∀ z, ev aux_sym_1797 z = 0 → z ∉ aux_sym_2678 →
    polyDef_208 aux_sym_1797 * (M - 1 : ℝ) * logHeight₁ z.2 ≤ aux_decl_550 aux_sym_1797 * M * logHeight₁ z.1 + 44 * m ^ 4 * M ^ 2 * U

def aux_sym_10324 : Prop := ∀ (L : Type) [Field L] (m E : ℕ) (G : L[X][X]) (B₀ B₁ h_step_53442 B₁' : L[X]), G ∈ box m m →
  B₀.natDegree ≤ E → B₁.natDegree ≤ E → h_step_53442.natDegree ≤ E → B₁'.natDegree ≤ E →
  ∃ H ∈ box (m * E) (m * E), ∀ x y : L, B₁.eval x ≠ 0 → B₁'.eval y ≠ 0 →
    (ev H (x, y) = 0 ↔ ev G (B₀.eval x / B₁.eval x, h_step_53442.eval y / B₁'.eval y) = 0)

def aux_sym_6541 : Prop := ∀ (L : Type) [Field L] (m : ℕ) (aux_sym_4578 : L[X][X]), aux_sym_4578 ≠ 0 → aux_sym_4578 ∈ box m m →
  (∃ F : Finset L[X][X], F.card ≤ 2 * m ∧ (∀ z, ev aux_sym_4578 z = 0 → ∃ aux_sym_1797 ∈ F, ev aux_sym_1797 z = 0) ∧ ∀ aux_sym_1797 ∈ F, aux_sym_1797 ∣ aux_sym_4578 ∧
    ∀ Z : Finset (L × L), (∀ z ∈ Z, ev aux_sym_1797 z = 0) → Set.InjOn Prod.fst (Z : Set (L × L)) →
      Set.InjOn Prod.snd (Z : Set (L × L)) → m < Z.card → AuxNs699 m aux_sym_1797) ∧
  ∃ B : Finset L, B.card ≤ m ∧ ∀ x, x ∉ B → aux_sym_347 aux_sym_4578 x ≠ 0

def aux_sym_2359 : Prop := ∀ (L : Type) [Field L] [CharZero L] (m : ℕ) (aux_sym_1797 : L[X][X]), AuxNs699 m aux_sym_1797 →
  ∃ B : Finset L, B.card ≤ 2 * m ^ 3 + m ∧ ∀ x, x ∉ B → (aux_sym_347 aux_sym_1797 x).Splits → (aux_sym_8060 aux_sym_1797 x).card = polyDef_208 aux_sym_1797

def eval_aux : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]), AuxNs699 m O₁ → AuxNs699 m O₂ →
  ∃ P Q : L[X], P.natDegree ≤ 3 * m ^ 2 ∧ Q.natDegree ≤ 3 * m ^ 2 ∧
    ∀ x, aux_sym_142 O₁ O₂ x → Q.eval x ≠ 0 ∧ P.eval x = Q.eval x * aux_sym_4184 O₁ O₂ x

end AuxNs604.AuxStruct23
