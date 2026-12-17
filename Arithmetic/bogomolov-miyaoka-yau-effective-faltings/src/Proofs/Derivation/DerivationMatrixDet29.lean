import Proofs.Derivation.DerivationMatrixDet31

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

set_option linter.unusedVariables false

def finrankSubmoduleLinIndepDef_2 : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V)
  (W : Submodule L V), AuxNs5071 e ζ T W → ∑ j ∈ range e, aux_sym_199 ζ T W j = finrank L W ∧
  ⨆ j ∈ range e, W ⊓ T.eigenspace (ζ ^ j) = W ∧
  ∀ (ι : Type) [Fintype ι] (v : ι → V) (k : ι → ℕ), LinearIndependent L v → (∀ i, v i ∈ W) →
    (∀ i, T (v i) = ζ ^ k i • v i) → ∑ i, ((k i % e : ℕ) : ℝ) / e ≤ submoduleSumDef e ζ T W ∧
      (Submodule.span L (Set.range v) = W → submoduleSumDef e ζ T W = ∑ i, ((k i % e : ℕ) : ℝ) / e ∧
        aux_sym_8472 e ζ T W = (univ.filter fun i => k i % e ≠ 0).card)

def submoduleLinearMapDef_16 : Prop := ∀ (L V V' : Type) [Field L] [AddCommGroup V] [Module L V] [AddCommGroup V'] [Module L V']
  (e : ℕ) (ζ : L) (T : End L V) (T' : End L V') (W : Submodule L V) (f : V →ₗ[L] V'), AuxNs5071 e ζ T W →
  (∀ v ∈ W, f (T v) = T' (f v)) → AuxNs5071 e ζ T (W ⊓ LinearMap.ker f) ∧ AuxNs5071 e ζ T' (W.map f) ∧
    ∀ j, aux_sym_199 ζ T W j = aux_sym_199 ζ T (W ⊓ LinearMap.ker f) j + aux_sym_199 ζ T' (W.map f) j

def submoduleISupSumDef : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (ζ : L) (T : End L V)
  (W : ι → Submodule L V), iSupIndep W → (∀ i, Module.Finite L (W i)) → (∀ i, ∀ v ∈ W i, T v ∈ W i) →
    ∀ j, aux_sym_199 ζ T (⨆ i, W i) j = ∑ i, aux_sym_199 ζ T (W i) j

def finrankSubmoduleZmodDef : Prop := ∀ (L V : Type) [Field L] [AddCommGroup V] [Module L V] (e : ℕ) (ζ : L) (T : End L V) (o : ℕ)
  (W : ZMod (o + 2) → Submodule L V), AuxNs5071 e ζ T (⨆ i, W i) → o + 2 ∣ e → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (i + 1)) → (finrank L ↥(⨆ i, W i) : ℝ) ≤ 4 * submoduleSumDef e ζ T (⨆ i, W i)

def AuxNs338 : Prop := ∀ (L V ι : Type) [Field L] [AddCommGroup V] [Module L V] [Fintype ι] (e : ℕ) (ζ : L)
  (T : End L V) (W : ι → Submodule L V) (σ : Equiv.Perm ι), AuxNs5071 e ζ T (⨆ i, W i) → σ ^ e = 1 → iSupIndep W →
  (∀ i, ∀ v ∈ W i, T v ∈ W (σ i)) → ∃ B : ℝ, submoduleSumDef e ζ T (⨆ i, W i) = ∑ i with σ i = i, submoduleSumDef e ζ T (W i) + B ∧
    aux_sym_8472 e ζ T (⨆ i, W i) ≤ ∑ i with σ i = i, aux_sym_8472 e ζ T (W i) + 4 * B ∧
    ∑ i with σ i ≠ i, (finrank L (W i) : ℝ) ≤ 4 * B

def AuxNs1888 : Prop := ∀ (L α : Type) [Field L] (e : ℕ) (ζ : L) (E : Finset α) (aux_sym_3399 : α → α) (π : Equiv.Perm α),
  0 < e → IsPrimitiveRoot ζ e → π ^ e = 1 →
  (∀ β ∈ E, π β ∈ E ∧ aux_sym_3399 β ∈ E ∧ aux_sym_3399 β ≠ β ∧ aux_sym_3399 (aux_sym_3399 β) = β ∧ aux_sym_3399 (π β) = π (aux_sym_3399 β)) →
    aux_sym_8472 e ζ (LinearMap.funLeft L L π.symm) (aux_sym_1882 L E aux_sym_3399) ≤
      4 * submoduleSumDef e ζ (LinearMap.funLeft L L π.symm) (aux_sym_1882 L E aux_sym_3399) ∧
    ((E.filter fun β => π β ≠ β ∧ π β ≠ aux_sym_3399 β).card : ℝ) ≤ 8 * submoduleSumDef e ζ (LinearMap.funLeft L L π.symm) (aux_sym_1882 L E aux_sym_3399)

def AuxNs96 : Prop := ∀ (n D : ℕ) (m : ℕ → ℕ), 2 ≤ n → n ≤ 16 * (D + 1) → ∑ i ∈ range n, m i = D →
  (∀ i, 3 * n * m i ≤ 3 * n + 4 * D) → n * ∑ i ∈ Ico 1 n, m i ≤ 2000 * ∑ i ∈ range n, m i * i ∧
    (4000 ≤ D → 2 * n ≤ ∑ i ∈ range n, m i * i)

def finsetCardSumDef_23 : Prop := ∀ (n r d g s : ℕ) (O : Finset ℕ), 0 < r → r < n → 0 < d → d + 2 = 2 * g + s →
  O.card + 1 = d + g → (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) → (∀ j, 1 ≤ j → j < d → j ∈ O) → (g = 1 → 2 ∈ O) →
  (n ≤ d ∨ (∃ o, o ∣ n ∧ n = d + o ∧ 2 ≤ s ∧ s - 1 ∣ n) ∨ (s = 1 ∧ (n ≤ 3 * d ∨ n ≤ 2 * d + 4))) →
    n ≤ r + ∑ j ∈ O, j * r % n ∨ (g = 1 ∧ d = 1 ∧ n ≤ 4 * r + ∑ j ∈ O, j * r % n) ∨
      (n = 3 ∧ s = 4 ∧ d = 2) ∨ (n = 2 ∧ s = 3 ∧ d = 1)

def AuxNs339 : Prop := ∀ (L K K' : Type) [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K'] [AuxNs699 L K]
  [AuxNs699 L K'] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K'), X'.D (φ X.x) ≠ 0 ∧
  (∀ f, X'.D (φ f) = φ (X.D f) * X'.D (φ X.x)) ∧
  ∀ (P : aux_sym_9762 L K) (P' : aux_sym_9762 L K'), P' = P.aux_sym_166 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ →
    (∀ q, q ≠ 0 → P'.aux_sym_61 (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.aux_sym_61 q + 2 * X.K P) ∧
    ∀ q, P.aux_decl_218 (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.aux_sym_350 / X'.D P'.aux_sym_350) ^ 2) = P.val (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2)

def AuxStruct247 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (X : Frame L K),
  (∀ P : aux_sym_9762 L K, aux_sym_47 1 P = P ∧ aux_sym_7321 1 P = 1) ∧ pull X 1 = 1 ∧ ∀ φ ψ : K ≃ₐ[L] K,
    (∀ P, aux_sym_47 (φ * ψ) P = aux_sym_47 φ (aux_sym_47 ψ P)) ∧ pull X (φ * ψ) = pull X φ * pull X ψ ∧
    (∀ n : ℕ, aux_sym_47 (φ ^ n) = (aux_sym_47 φ)^[n] ∧ pull X (φ ^ n) = pull X φ ^ n) ∧ Function.Bijective (aux_sym_47 φ) ∧
    (∀ P f, (aux_sym_47 φ P).aux_sym_61 (φ f) = P.aux_sym_61 f ∧ (aux_sym_47 φ P).val (φ f) = P.val f) ∧
    (IsOfFinOrder φ → ∀ P, 0 < aux_sym_5201 φ P ∧ aux_sym_5201 φ P ∣ orderOf φ) ∧
    ∀ P, aux_sym_47 φ P = P → (∀ f, f ≠ 0 → P.aux_sym_61 (φ f / f) = 0 ∧ P.val (φ f / f) = aux_sym_7321 φ P ^ P.aux_sym_61 f) ∧
      (∀ q, q ≠ 0 → P.aux_sym_61 (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = aux_sym_7321 φ P ^ (P.aux_sym_61 q + 2 * X.K P + 2)) ∧
      (aux_sym_47 ψ P = P → aux_sym_7321 (φ * ψ) P = aux_sym_7321 φ P * aux_sym_7321 ψ P)

def auxDef_70 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (φ : K ≃ₐ[L] K)
  (P : aux_sym_9762 L K), IsOfFinOrder φ → aux_sym_47 φ P = P → IsPrimitiveRoot (aux_sym_7321 φ P) (orderOf φ)

def algHomFinsetSumDef_3 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∃ (h : ℕ) (Z : Finset (aux_sym_9762 L K)), (∀ P, P ∈ Z ↔ aux_sym_5201 φ P ≠ orderOf φ) ∧
    2 * (aux_sym_2928 L K : ℤ) - 2 = orderOf φ * (2 * (h : ℤ) - 2) + ∑ P ∈ Z, (((orderOf φ / aux_sym_5201 φ P : ℕ) : ℤ) - 1)

def AuxNs177 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (φ : K ≃ₐ[L] K),
  IsOfFinOrder φ → ∀ Q, aux_sym_5201 φ Q < orderOf φ → aux_sym_5201 φ Q ≤ 2 * aux_sym_2928 L K + 2 ∧
    ∀ P, aux_sym_47 φ P = P → P ≠ Q → aux_sym_5201 φ Q ≤ 2 * aux_sym_2928 L K + 1

def auxDef_10500 : Prop := algHomDef_62 fun L K _ _ _ _ E φ _ _ d s => ∃ (h : ℕ) (R : Finset (aux_sym_9762 L K)),
  (d : ℤ) = orderOf φ * (2 * (h : ℤ) - 2) + ∑ Q ∈ R, ((orderOf φ : ℤ) - (1 - E Q) * aux_sym_5201 φ Q) ∧
  (s : ℤ) = ∑ Q ∈ R, E Q * aux_sym_5201 φ Q ∧ (∀ Q ∈ R, E Q = 1 ∨ aux_sym_5201 φ Q < orderOf φ) ∧
  ∀ P, E P = 1 → aux_sym_47 φ P = P → P ∈ R

def auxDef_3942 : Prop := algHomDef_62 fun _ _ _ _ _ _ _ φ _ _ d _ => orderOf φ ≤ 16 * d

def auxDef_143 : Prop := algHomDef_62 fun _ _ _ _ _ _ E φ _ _ d s => ∀ P, E P = 1 → aux_sym_47 φ P = P → orderOf φ ≤ d ∨
  (∃ o, o ∣ orderOf φ ∧ orderOf φ = d + o ∧ ∃ Q, E Q = 1 ∧ s = aux_sym_5201 φ Q + 1) ∨
  (s = 1 ∧ (orderOf φ ≤ 3 * d ∨ orderOf φ ≤ 2 * d + 4))

def finrankSubmoduleLinIndepDef : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (P : aux_sym_9762 L K),
  (∀ (ι : Type) (v : ι → K), (∀ i, v i ≠ 0) → (Function.Injective fun i => P.aux_sym_61 (v i)) → LinearIndependent L v) ∧
  ∀ W : Submodule L K, Module.Finite L W →
    ∃ O : Finset ℤ, O.card = finrank L W ∧ ∀ j, j ∈ O ↔ ∃ q ∈ W, q ≠ 0 ∧ P.aux_sym_61 q = j

def finrankDef_30 : Prop := algHomDef_62 fun L K _ _ _ X E φ e ζ d s => AuxNs5071 e ζ (pull X φ) (X.R 2 E) ∧
  finrank L (X.R 2 E) + 1 = d + aux_sym_2928 L K ∧ ((2 : ℤ) • X.K + E).aux_sym_377 + s = 2 * d ∧
  ∀ j, aux_sym_199 ζ (pull X φ) (X.R 2 E) j ≠ 0 → e ∣ j * orderOf φ

def auxDef_9791 : Prop := algHomDef_62 fun L _ _ _ _ X E φ _ ζ _ _ => ∀ j,
  3 * orderOf φ * aux_sym_199 ζ (pull X φ) (X.R 2 E) j ≤ 3 * orderOf φ + 4 * finrank L (X.R 2 E)

def AuxNs6177 : Prop := algHomDef_62 fun _ _ _ _ _ X E φ e ζ d _ =>
  aux_sym_8472 e ζ (pull X φ) (X.R 2 E) ≤ 2000 * submoduleSumDef e ζ (pull X φ) (X.R 2 E) ∧
    (φ ≠ 1 → 5000 ≤ d → 2 ≤ submoduleSumDef e ζ (pull X φ) (X.R 2 E))

def AuxNs6470 : Prop := algHomDef_62 fun L K _ _ _ X E _ _ _ d s => ∀ P, E P = 1 → ∃ O : Finset ℕ,
  O.card + 1 = d + aux_sym_2928 L K ∧ (∀ j ∈ O, 1 ≤ j ∧ j + s ≤ 2 * d + 1) ∧ (∀ j, 1 ≤ j → j < d → j ∈ O) ∧
  (aux_sym_2928 L K = 1 → 2 ∈ O) ∧ ∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.aux_sym_61 q + 2 * X.K P + 2 = j

def AuxNs1114 : Prop := algHomDef_62 fun _ _ _ _ _ X E φ e ζ _ _ => ∀ P k (O : Finset ℕ), aux_sym_47 φ P = P → aux_sym_7321 φ P = ζ ^ k →
  (∀ j ∈ O, ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.aux_sym_61 q + 2 * X.K P + 2 = j) →
    ∑ j ∈ O, ((j * k % e : ℕ) : ℝ) / e ≤ submoduleSumDef e ζ (pull X φ) (X.R 2 E)

def AuxNs364 : Prop := algHomDef_62 fun L K _ _ _ X E φ e ζ d _ => φ ≠ 1 → ∀ P (k : ℕ), E P = 1 → aux_sym_47 φ P = P →
  aux_sym_7321 φ P = ζ ^ k → 1 ≤ (k : ℝ) / e + submoduleSumDef e ζ (pull X φ) (X.R 2 E) ∨
    (aux_sym_2928 L K = 1 ∧ d = 1 ∧ 1 ≤ 4 * ((k : ℝ) / e) + submoduleSumDef e ζ (pull X φ) (X.R 2 E)) ∨
    (1 / 4 ≤ (k : ℝ) / e ∧ ∃ Q, E Q = 1 ∧ aux_sym_5201 φ Q = 3) ∨
    (1 / 2 ≤ (k : ℝ) / e ∧ φ ^ 2 = 1 ∧ ∃ Q, E Q = 1 ∧ aux_sym_5201 φ Q = 2)

def aux_sym_956 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (X : Frame L K)
  (P Q : aux_sym_9762 L K), aux_sym_2928 L K = 0 → P ≠ Q →
  (∀ φ : K ≃ₐ[L] K, (aux_sym_47 φ P = P → aux_sym_47 φ Q = Q → aux_sym_7321 φ P * aux_sym_7321 φ Q = 1) ∧ (aux_sym_47 φ P = Q → aux_sym_47 φ Q = P → φ ^ 2 = 1)) ∧
  ∃ y : K, X.R 2 (.single P 2 + .single Q 2) = L ∙ y ∧ P.val (y * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) = 1 ∧
    Q.val (y * (Q.aux_sym_350 / X.D Q.aux_sym_350) ^ 2) = 1

def auxDef_6197 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [AuxNs699 L K] (X : Frame L K) (E : AuxNs84 L K),
  (∀ P, E P = 0 ∨ E P = 1) → 0 < (X.K + E).aux_sym_377 → ∀ P, E P = 1 →
    ∃ q ∈ X.R 2 (E + .single P 1), P.val (q * (P.aux_sym_350 / X.D P.aux_sym_350) ^ 2) = 1

def auxDef_1432 : Prop := auxDef_11229 fun L _ S G e ζ _ => G.σ ^ e = 1 ∧ G.π ^ e = 1 ∧
  (∀ (k : ℕ) β, ((G.π ^ k) β).1 = (G.σ ^ k) β.1 ∧ (G.π ^ k) (S.aux_sym_2786 β) = S.aux_sym_2786 ((G.π ^ k) β)) ∧
  (∀ β, (G.π β ∈ S.aux_decl_114 ↔ β ∈ S.aux_decl_114) ∧ (G.π β ∈ S.aux_sym_1207 ↔ β ∈ S.aux_sym_1207)) ∧
  (∀ β ∈ S.aux_sym_1207, S.aux_sym_3399 (G.π β) = G.π (S.aux_sym_3399 β)) ∧ (∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.aux_sym_6738 k i φ) ∧
  (∀ k i φ, G.aux_sym_6738 k i φ → (∀ ψ, G.aux_sym_6738 k i ψ → ψ = φ) ∧ (∀ m, G.aux_sym_6738 (k * m) i (φ ^ m)) ∧
    (0 < S.d i → aux_sym_126 (S.X i) (S.aux_sym_5043 i) φ e ζ (S.d i).toNat (S.val i))) ∧ ((∀ i, G.aux_sym_34 i) → G.Φ = 1)

def auxDef_7215 : Prop := auxDef_11229 fun L _ S G e ζ _ => AuxNs5071 e ζ G.T (S.aux_sym_4509 2 0) ∧ G.T ^ e = 1 ∧
  (∀ i, ∀ q ∈ aux_decl_365 S i, G.T q ∈ aux_decl_365 S (G.σ i)) ∧
  (∀ i φ, G.aux_sym_6738 1 i φ → ∀ y, G.T (Pi.single i y) = Pi.single i (pull (S.X i) φ y)) ∧
  ∀ q ∈ S.aux_sym_4509 2 0, ∀ β ∈ S.aux_decl_114,
    (G.π β).2.val (G.T q (G.π β).1 * S.gen (G.π β) ^ (2 : ℤ)) = β.2.val (q β.1 * S.gen β ^ (2 : ℤ))

def aux_sym_5890 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L), S.auxDef_3918 → ∃ f : (∀ i, S.K i) →ₗ[L] (S.aux_sym_10325 → L),
  (∀ q ∈ S.aux_sym_4509 2 0, ∀ β, f q β = if β ∈ S.aux_sym_1207 then β.2.val (q β.1 * S.gen β ^ (2 : ℤ)) else 0) ∧
  S.aux_sym_4509 2 0 ⊓ LinearMap.ker f = ⨆ i, aux_decl_365 S i ∧ (S.aux_sym_4509 2 0).map f = aux_sym_1882 L S.aux_sym_1207 S.aux_sym_3399 ∧
  ∀ i, S.d i = 0 → aux_decl_365 S i = ⊥

def AuxNs5072 : Prop := auxDef_11229 fun L _ S G e ζ _ => aux_sym_8472 e ζ G.T (S.aux_sym_4509 2 0) ≤ 2000 * G.A e ζ ∧
  (∀ i φ, G.aux_sym_6738 1 i φ → 0 < S.d i → submoduleSumDef e ζ (pull (S.X i) φ) ((S.X i).R 2 (S.aux_sym_5043 i)) ≤ G.A e ζ) ∧
  (∀ i, ¬G.aux_sym_34 i → 5000 ≤ S.d i → 2 ≤ G.A e ζ) ∧ (G.aux_sym_864.card : ℝ) ≤ 8 * G.A e ζ

def auxDef_13079 : Prop := auxDef_11229 fun _ _ S G _ ζ lam => ∀ β ∈ S.aux_sym_1207,
  (∀ k φ φ', (G.π ^ k) β = β → G.aux_sym_6738 k β.1 φ → G.aux_sym_6738 k (S.aux_sym_3399 β).1 φ' →
    aux_sym_7321 φ β.2 * aux_sym_7321 φ' (S.aux_sym_3399 β).2 = ζ ^ (k * (lam β + lam (S.aux_sym_3399 β)))) ∧
  ∀ φ, G.π β = S.aux_sym_3399 β → G.aux_sym_6738 2 β.1 φ → aux_sym_7321 φ β.2 = ζ ^ (lam β + lam (S.aux_sym_3399 β))

def AuxNs1833 : Prop := auxDef_11229 fun _ _ S G e _ lam => ∀ β ∈ S.aux_sym_1207,
  (G.aux_sym_34 β.1 → G.aux_sym_34 (S.aux_sym_3399 β).1 → 1 ≤ aux_sym_3447 S e lam β) ∧ (G.aux_sym_34 (S.aux_sym_3399 β).1 → G.π β = β) ∧
  (β ∉ G.aux_sym_864 → (G.aux_sym_34 β.1 ∨ S.d β.1 < 5000) → (G.aux_sym_34 (S.aux_sym_3399 β).1 ∨ S.d (S.aux_sym_3399 β).1 < 5000) →
    1 / 10 ^ 11 ≤ aux_sym_3447 S e lam β)

def auxDef_4667 : Prop := auxDef_11229 fun L _ S G e ζ lam => ∀ β ∈ S.aux_sym_1207, ¬G.aux_sym_34 β.1 → G.aux_sym_34 (S.aux_sym_3399 β).1 →
  1 ≤ aux_sym_3447 S e lam β + G.A e ζ ∨ (aux_sym_2928 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ 1 ≤ 4 * aux_sym_3447 S e lam β + G.A e ζ) ∨
  (1 / 2 ≤ aux_sym_3447 S e lam β ∧ ∃ β' ∈ S.aux_sym_1207, β'.1 = β.1 ∧ (S.aux_sym_3399 β').1 = β.1 ∧ 1 ≤ aux_sym_3447 S e lam β')

def auxDef_104 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L), S.auxDef_3918 → S.AuxNs4271 →
  (∀ s : Set S.ι, (∃ i ∈ s, 0 < S.d i) → (∃ i ∉ s, 0 < S.d i) → ∃ β ∈ S.aux_sym_1207, β.1 ∉ s ∧ (S.aux_sym_3399 β).1 ∈ s) ∧
  (S.aux_decl_114 = ∅ → ∀ i, 0 < S.d i) ∧ (S.aux_decl_114 ≠ ∅ → ∃ β ∈ S.aux_sym_1207, (S.aux_sym_3399 β).1 ≠ β.1 ∨ S.d β.1 = ∑ i, S.d i) ∧
  ∀ c : ℤ, (∀ i, S.d i < c) → c ≤ ∑ i, S.d i → ∑ i, S.d i ≤ c * S.aux_sym_1207.card

def sumDef_238 : Prop := ∀ (L : Type) [Field L] (S : AuxNs5357 L) (l : S.aux_sym_10325 → ℝ) (p : ℝ), S.auxDef_3918 →
  (∀ β ∈ S.aux_sym_1207, 0 ≤ l β ∧ l (S.aux_sym_3399 β) = l β) → (p ≤ 0 ∨ p ≤ (∑ β ∈ S.aux_sym_1207, l β) / 4 ∨
    (∃ β ∈ S.aux_sym_1207, ((S.aux_sym_3399 β).1 ≠ β.1 ∨ 2 ≤ S.d β.1) ∧ p ≤ l β) ∨
    ∃ β ∈ S.aux_sym_1207, ∃ β' ∈ S.aux_sym_1207, (S.aux_sym_3399 β).1 ≠ β.1 ∧ β'.1 = β.1 ∧ (S.aux_sym_3399 β').1 = β.1 ∧ p ≤ l β / 2 + 3 / 4 * l β') →
      AuxNs6799 S l p

def AuxNs94 : Prop := auxDef_11229 fun _ _ S G e ζ lam => 10 ^ 20 ≤ ∑ i, S.d i → (S.aux_decl_114 ≠ ∅ ∨ G.Φ ≠ 1) →
  AuxNs6799 S (aux_sym_3447 S e lam) (1 - G.A e ζ) ∧ (2 ≤ G.A e ζ ∨ ∃ β ∈ S.aux_sym_1207, 1 / 10 ^ 11 ≤ aux_sym_3447 S e lam β)

def auxDef_12746 : Prop := auxDef_3411 fun _ _ _ _ _ _ _ _ _ C b _ M => ∃ N', auxDef_3171 C b M N'

def algHomDef_226 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N N' : AuxNs345 L t) (b : aux_sym_3292 L t), (∃ e u ζ γ, AuxNs5212 N N' b e u ζ γ) ∧ ∀ e u ζ γ, AuxNs5212 N N' b e u ζ γ →
    ∀ (k n : ℕ) (c : Ω), c ≠ 0 → aux_sym_6360 (b.1 c) = n * aux_sym_6360 (b.1 u) →
      b.1 ((γ ^ k) c / c - algebraMap L Ω (ζ ^ (k * n))) < 1

def AuxNs428 : Prop := auxDef_3411 fun _ Ω _ _ _ _ _ _ _ C b S M => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.AuxNs3684 γ b →
  ∃ G : AuxNs120 S, (∀ k, aux_sym_22 M (aux_sym_369 C (γ ^ k)) G k) ∧ ∀ β, M.aux_sym_272 (G.π β) = M.aux_sym_272 β

def algHomDef_220 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (j : AuxNs1877 Ω F F) (G : AuxNs120 S) (k : ℕ),
  aux_sym_22 M j G k → ∀ β ∈ S.aux_decl_114, ∀ φ φ' (c : Ω) (η : L), (G.π ^ k) β = β → (G.π ^ k) (S.aux_sym_2786 β) = S.aux_sym_2786 β →
  G.aux_sym_6738 k β.1 φ → G.aux_sym_6738 k (S.aux_sym_2786 β).1 φ' → M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c →
  b (j.τ c / c - algebraMap L Ω η) < 1 → aux_sym_7321 φ β.2 * aux_sym_7321 φ' (S.aux_sym_2786 β).2 = η

def algHomDef_116 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ (j : AuxNs1877 Ω F F) (G : AuxNs120 S), aux_sym_22 M j G 1 → j.σ X.x = X.x → ∀ q, (∀ i, M.aux_sym_4658 X 2 i q ≤ 1) →
    M.aux_sym_8801 X 2 (j.σ q) = G.T (M.aux_sym_8801 X 2 q)) ∧
  ∀ q (a : Ω) (η : L), (∀ i, M.aux_sym_4658 X 2 i q ≤ 1) → b (a - algebraMap L Ω η) < 1 → M.aux_sym_8801 X 2 (a • q) = η • M.aux_sym_8801 X 2 q

def auxDef_10955 : Prop := valuationNnrealDef_11 fun L Ω F _ _ _ _ _ _ X b S M => S.auxDef_3918 → ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R 2 0 → AuxNs3290 b (aux_sym_5384 X 2 b) q → (∀ j i, M.aux_sym_4658 X 2 i (q j) ≤ 1) ∧
    LinearIndependent L (fun j => M.aux_sym_8801 X 2 (q j)) ∧
    Submodule.span L (Set.range fun j => M.aux_sym_8801 X 2 (q j)) = S.aux_sym_4509 2 0

def algHomDef_58 : Prop := auxDef_3411 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : AuxNs120 S), auxDef_3171 C b M N' →
  AuxNs5212 C.N N' b e u ζ γ → (∀ k, aux_sym_22 M (aux_sym_369 C (γ ^ k)) G k) → (∀ β, M.aux_sym_272 (G.π β) = M.aux_sym_272 β) →
  (∀ β ∈ S.aux_decl_114, ∃ c ∈ N'.1, M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F c) →
    (∃ lam, AuxStruct29 S G e ζ lam ∧ ∀ β ∈ S.aux_sym_1207, M.aux_decl_49 β = aux_sym_3447 S e lam β * b.aux_sym_303 C.N) ∧
      (S.aux_decl_114 = ∅ → G.Φ = 1 → C.aux_sym_8606 b)

def cardSumDef_11 : Prop := auxDef_3411 fun _ Ω F _ _ _ _ _ _ C b S M => ∀ N' e u ζ γ (G : AuxNs120 S) (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), AuxNs5212 C.N N' b e u ζ γ → aux_sym_22 M (aux_sym_369 C γ) G 1 → AuxNs5071 e ζ G.T (S.aux_sym_4509 2 0) → AuxNs464 C b q c →
  (∀ j, c j ∈ N'.1) → G.A e ζ * b.aux_sym_303 C.N = ∑ j, aux_sym_6360 (b.1 (c j)) ∧
    aux_sym_8472 e ζ G.T (S.aux_sym_4509 2 0) = (univ.filter fun j => aux_sym_6360 (b.1 (c j)) ≠ 0).card

def cardSumDef_6 : Prop := auxDef_6787 fun L Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ aux_sym_2928 Ω F → ∀ b (r : ℕ) (q : Fin r → F)
  (c : Fin r → Ω), AuxNs464 C b q c → (∀ p ≤ 0, valuationNnrealSumDef_2 L C.X b.1 p) ∧ 0 ≤ delta L C.X b.1 ∧
    (univ.filter fun j => aux_sym_6360 (b.1 (c j)) ≠ 0).card * b.aux_sym_303 C.N ≤ 2000 * ∑ j, aux_sym_6360 (b.1 (c j)) ∧
    (¬C.aux_sym_8606 b → (∀ p ≤ b.aux_sym_303 C.N - ∑ j, aux_sym_6360 (b.1 (c j)), valuationNnrealSumDef_2 L C.X b.1 p) ∧
      2 * b.aux_sym_303 C.N ≤ ∑ j, aux_sym_6360 (b.1 (c j)) + 10 ^ 12 * delta L C.X b.1)

def auxDef_2763 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b r, r + 3 = 3 * aux_sym_2928 Ω F →
  ∃ (q : Fin r → F) (c : Fin r → Ω), AuxNs464 C b q c

def AuxNs319 : Prop := auxDef_6787 fun _ Ω F _ _ _ _ _ _ _ C => ∀ b (r : ℕ) (q : Fin r → F) (c : Fin r → Ω),
  AuxNs464 C b q c →
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ (univ.filter fun j => aux_sym_6360 (b.1 (c j)) ≠ 0).card * b.aux_sym_303 C.N

def auxDef_852 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ N : AuxNs345 L t,
  AuxNs46 (aux_decl_273 N) ∧ aux_sym_181 (aux_decl_273 N) = N.aux_decl_336

def AuxNs5398 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t → ∀ N : AuxNs345 L t,
  (∀ c, (∀ γ : Ω ≃ₐ[N.1] Ω, γ c = c) → c ∈ N.1) ∧ ∀ d : Derivation ℤ Ω Ω, (d t = 0 ∨ d t = 1) →
    (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
      (∀ c ∈ N.1, d c ∈ N.1) ∧ ∀ (γ : Ω ≃ₐ[N.1] Ω) c, d (γ c) = γ (d c)

def derivationAlgHomDef_28 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), AuxNs311 L t →
  ∀ (N : AuxNs345 L t) (b : aux_sym_3292 L t) (d : Derivation ℤ Ω Ω), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) →
  ∀ w ∈ N.1, aux_sym_6360 (b.1 w) = b.aux_sym_303 N → d w ≠ 0 ∧ aux_sym_6360 (b.1 (d w)) = -aux_decl_273 N b ∧
    ∀ c ∈ N.1, b.1 c ≤ 1 → b.1 (d c) ≤ b.1 (d w)

def AuxNs1001 : Prop := derivationDef_70 fun L _ _ _ _ _ _ _ t C _ d₀ d a₀ a => ∀ b : aux_sym_3292 L t, ∀ w ∈ C.N.1,
  aux_sym_6360 (b.1 w) = b.aux_sym_303 C.N → ∀ q ∈ C.X.R 2 0,
    b.1 ((if C.aux_sym_8606 b then 1 else w) / d₀ w * aux_sym_1211 C.X a₀ q) ≤ C.ν 2 b q ∧
    ∀ i, b.1 (aux_sym_1211 C.X (a i) q - d i w / d₀ w * aux_sym_1211 C.X a₀ q) ≤ C.ν 2 b q

def aux_sym_1891 : Prop := derivationDef_70 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => derivationDef_81 C.X ∧
  (∀ q ∈ C.X.R 2 0, (∀ γ, C.ρ γ q = q) → aux_sym_1211 C.X a₀ q ∈ C.N.1 ∧ ∀ i, aux_sym_1211 C.X (a i) q ∈ C.N.1) ∧
  (∃ f : F →ₗ[Ω] Ω, (∀ q ∈ C.X.R 2 0, f q = aux_sym_1211 C.X a₀ q) ∧ (C.X.R 2 0).map f = ⊤) ∧
  (∃ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0) ∧
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → LinearIndependent Ω e ∧ aux_sym_211 C.X a₀ a e ≠ 0 ∧
    ∀ g : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, aux_sym_211 C.X a₀ a (fun i => ∑ j, g i j • e j) = g.det * aux_sym_211 C.X a₀ a e

def AuxNs5165 : Prop := derivationDef_70 fun _ Ω F _ _ _ _ _ _ C r _ _ a₀ a => ∀ b (q e : Fin (r + 1) → F) (c : Fin (r + 1) → Ω),
  AuxNs464 C b q c → Submodule.span Ω (Set.range e) = C.X.R 2 0 →
    aux_sym_3781 C a₀ a e b ≤ (if C.aux_sym_8606 b then 0 else b.aux_sym_303 C.N) - ∑ j, aux_sym_6360 (b.1 (c j))

def auxDef_11984 : Prop := derivationDef_70 fun L Ω F _ _ _ _ _ _ C r _ _ a₀ a => 10 ^ 20 ≤ aux_sym_2928 Ω F →
  ∀ e : Fin (r + 1) → F, Submodule.span Ω (Set.range e) = C.X.R 2 0 → ∀ b, valuationNnrealSumDef_2 L C.X b.1 (aux_sym_3781 C a₀ a e b) ∧
    drop (C.ν 2 b) (C.hat 2 b) (C.X.R 2 0) ≤ 2000 * (10 ^ 12 * delta L C.X b.1 - 2 * aux_sym_3781 C a₀ a e b) ∧
    ∀ q ∈ C.X.R 2 0, (b.1 (aux_sym_1211 C.X a₀ q) : ℝ) ≤
      Real.exp (aux_decl_273 C.N b + 10 ^ 12 * delta L C.X b.1 - aux_sym_3781 C a₀ a e b) * C.ν 2 b q

def auxDef_277 : Prop := ∀ (L Ω V : Type) [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] (t : Ω),
  AuxNs311 L t → ∀ (ν : aux_sym_3292 L t → V → ℝ≥0) (W : Submodule Ω V) (f : V →ₗ[Ω] Ω) (ψ : aux_sym_3292 L t → ℝ), AuxNs1126 ν W →
  W.map f = ⊤ → AuxNs46 ψ → (∀ b, ∀ v ∈ W, (b.1 (f v) : ℝ) ≤ Real.exp (ψ b) * ν b v) →
    aux_sym_2348 ν W - aux_sym_181 ψ ≤ aux_sym_2348 ν (W ⊓ LinearMap.ker f)

def auxDef_13141 : Prop := finrankSubmoduleLinIndepDef_2
def auxDef_11707 : Prop := finrankSubmoduleLinIndepDef_2 → submoduleLinearMapDef_16
def auxDef_7196 : Prop := submoduleISupSumDef
def auxDef_5284 : Prop := finrankSubmoduleLinIndepDef_2 → finrankSubmoduleZmodDef
def auxDef_12329 : Prop := finrankSubmoduleLinIndepDef_2 → submoduleISupSumDef → finrankSubmoduleZmodDef → AuxNs338
def AuxNs6039 : Prop := finrankSubmoduleLinIndepDef_2 → AuxNs338 → AuxNs1888
def auxDef_13391 : Prop := AuxNs96
def auxDef_3025 : Prop := finsetCardSumDef_23
def auxDef_6017 : Prop := AuxNs2638 → AuxNs339
def auxDef_9649 : Prop := AuxNs2638 → AuxNs339 → AuxStruct247
def auxDef_4986 : Prop := AuxNs2638 → AuxStruct247 → auxDef_70
def auxDef_4922 : Prop := AuxNs2638 → AuxStruct247 → algHomFinsetSumDef_3
def auxDef_9512 : Prop := AuxStruct247 → algHomFinsetSumDef_3 → AuxNs177
def auxDef_3038 : Prop := AuxStruct247 → algHomFinsetSumDef_3 → auxDef_10500
def auxDef_9079 : Prop := AuxStruct247 → AuxNs177 → auxDef_10500 → auxDef_3942
def auxDef_5592 : Prop := AuxStruct247 → AuxNs177 → auxDef_10500 → auxDef_143
def auxDef_10375 : Prop := AuxNs2638 → finrankSubmoduleLinIndepDef
def auxDef_7599 : Prop := AuxNs2638 → AuxNs339 → AuxStruct247 → finrankDef_30
def auxDef_10623 : Prop := AuxNs2638 → AuxNs339 → AuxStruct247 → algHomFinsetSumDef_3 → finrankSubmoduleLinIndepDef → finrankDef_30 → auxDef_9791
def auxDef_1878 : Prop := finrankSubmoduleLinIndepDef_2 → AuxNs96 → auxDef_3942 → finrankDef_30 → auxDef_9791 → AuxNs6177
def auxDef_13066 : Prop := AuxNs2638 → finrankSubmoduleLinIndepDef → finrankDef_30 → AuxNs6470
def auxDef_8260 : Prop := AuxNs2638 → finrankSubmoduleLinIndepDef_2 → AuxStruct247 → finrankSubmoduleLinIndepDef → finrankDef_30 → AuxNs1114
def auxDef_8649 : Prop := finsetCardSumDef_23 → AuxStruct247 → auxDef_70 → auxDef_143 → AuxNs6470 → AuxNs1114 → AuxNs364
def auxDef_9354 : Prop := AuxNs2638 → AuxStruct247 → aux_sym_956
def auxDef_8009 : Prop := AuxNs2638 → auxDef_6197
def auxDef_11248 : Prop := AuxNs2638 → auxDef_11286 → AuxStruct247 → auxDef_1432
def auxDef_2413 : Prop := AuxNs2638 → auxDef_11286 → AuxNs339 → auxDef_1432 → auxDef_7215
def auxDef_4096 : Prop := AuxNs2638 → auxDef_11286 → aux_sym_956 → auxDef_6197 → aux_sym_5890
def auxDef_8668 : Prop := auxDef_11286 → finrankSubmoduleLinIndepDef_2 → submoduleLinearMapDef_16 → AuxNs338 → AuxNs1888 → finrankDef_30 → AuxNs6177 → auxDef_1432 → auxDef_7215 →
  aux_sym_5890 → AuxNs5072
def auxDef_7916 : Prop := auxDef_11286 → AuxStruct247 → aux_sym_956 → auxDef_1432 → auxDef_13079
def auxDef_8544 : Prop := auxDef_11286 → AuxStruct247 → auxDef_70 → auxDef_3942 → auxDef_1432 → auxDef_13079 → AuxNs1833
def auxDef_2641 : Prop := auxDef_11286 → AuxStruct247 → AuxNs364 → auxDef_1432 → AuxNs5072 → auxDef_13079 → AuxNs1833 → auxDef_4667
def auxDef_9351 : Prop := auxDef_11286 → auxDef_104
def auxDef_1329 : Prop := auxDef_11286 → sumDef_238
def auxDef_11927 : Prop := auxDef_11286 → auxDef_1432 → AuxNs5072 → AuxNs1833 → auxDef_4667 → auxDef_104 → sumDef_238 → AuxNs94
def auxDef_7691 : Prop := AuxNs2638 → AuxNs5595 → auxDef_12746
def auxDef_4084 : Prop := ValuationNormNnrealStruct → algHomDef_226
def auxDef_3645 : Prop := AuxNs2638 → AuxNs5595 → AuxNs428
def auxDef_3960 : Prop := AuxNs2638 → AuxNs5595 → AuxStruct247 → algHomDef_220
def auxDef_1849 : Prop := AuxNs2638 → AuxNs5595 → AuxNs5246 → algHomDef_116
def auxDef_5940 : Prop := ValuationNormNnrealStruct → AuxNs5595 → AuxNs5246 → algHomDef_116 → auxDef_10955
def auxDef_6155 : Prop := AuxNs5595 → auxDef_107 → algHomDef_226 → algHomDef_220 → algHomDef_58
def auxDef_11540 : Prop := finrankSubmoduleLinIndepDef_2 → algHomDef_226 → algHomDef_116 → auxDef_10955 → cardSumDef_11
def auxDef_9946 : Prop := ValuationNormNnrealStruct → AuxNs5595 → auxDef_483 → auxDef_13941 → auxDef_7215 → AuxNs5072 → AuxNs94 → auxDef_12746 →
  algHomDef_226 → AuxNs428 → algHomDef_58 → cardSumDef_11 → cardSumDef_6
def auxDef_783 : Prop := AuxNs2638 → ValuationNormNnrealStruct → submoduleLinIndepDef_2 → auxDef_2763
def auxDef_13622 : Prop := ValuationNormNnrealStruct → submoduleLinIndepDef_2 → AuxNs319
def auxDef_4673 : Prop := AuxNs2638 → ValuationNormNnrealStruct → auxDef_852
def auxDef_9515 : Prop := AuxNs2638 → AuxNs5398
def auxDef_13385 : Prop := AuxNs2638 → ValuationNormNnrealStruct → AuxNs5398 → derivationAlgHomDef_28
def auxDef_14272 : Prop := ValuationNormNnrealStruct → auxDef_126 → auxDef_10442 → AuxNs6662 → derivationAlgHomDef_28 → AuxNs1001
def AuxNs6715 : Prop := AuxNs2638 → auxDef_126 → AuxNs5398 → aux_sym_1891
def auxDef_7397 : Prop := ValuationNormNnrealStruct → AuxNs5398 → derivationAlgHomDef_28 → AuxNs1001 → aux_sym_1891 → AuxNs5165
def auxDef_13238 : Prop := ValuationNormNnrealStruct → cardSumDef_6 → auxDef_2763 → AuxNs319 → derivationAlgHomDef_28 → AuxNs1001 → AuxNs5165 → auxDef_11984
def AuxNs2456 : Prop := ValuationNormNnrealStruct → auxDef_277
def auxDef_9069 : Prop := ValuationNormNnrealStruct → submoduleLinIndepDef_2 → auxDef_13941 → AuxNs80 → AuxNs215 → auxDef_852 → AuxNs1001 → aux_sym_1891 → auxDef_11984 →
  auxDef_277 → AuxNs20

end aux_sym_5167.AuxNs6291.AuxNs3879
