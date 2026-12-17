import Proofs.NumberField.NumberFieldDistExpDefs5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section
variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure AuxNs2081 : Prop where
  aux_sym_9259 : ∀ l, 1 ≤ aux_sym_74 K τ l ∧ aux_sym_74 K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ aux_sym_74 K τ l ∧ aux_sym_74 K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  top_mem : ∀ l, aux_sym_74 K τ l ≤ top K τ l ∧ K.r₀ ≤ top K τ l ∧ top K τ l ≤ K.Q ^ 13 + 1 ∧
    (3 * K.x ≤ aux_sym_74 K τ l * K.L → top K τ l = aux_sym_74 K τ l)
  aux_sym_10164 : ∀ β β' i i', i ≤ top K τ (G.aux_sym_788.aux_sym_73 β) → i' ≤ top K τ (G.aux_sym_788.aux_sym_73 β') → aux_decl_713 K dep τ β i = aux_decl_713 K dep τ β' i' →
    β = β' ∧ i = i'
  fld_2405 : ∀ β β' i, aux_decl_713 K dep τ β i ≠ .inr (β', true)
  fld_261 : ∀ x : aux_sym_404 K dep, (x.2 : ℕ) < top K τ (G.aux_sym_788.aux_sym_73 x.1) → aux_decl_713 K dep τ x.1 (top K τ (G.aux_sym_788.aux_sym_73 x.1) - x.2) = .inl x
  fld_470 : ∀ β i (x : aux_sym_404 K dep), i ≤ top K τ (G.aux_sym_788.aux_sym_73 β) → aux_decl_713 K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.aux_sym_788.aux_sym_73 β)
  fld_2521 : ∀ β i, i ≤ top K τ (G.aux_sym_788.aux_sym_73 β) → aux_decl_53 K dep τ (aux_decl_713 K dep τ β i) = K.aux_sym_1296 + i * K.L
  fld_2136 : ∀ β i j, i ≤ top K τ (G.aux_sym_788.aux_sym_73 β) → aux_sym_7430 K dep τ (aux_decl_713 K dep τ β i, j) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) i j
  fld_22 : ∀ β j, aux_decl_275 K dep τ (aux_sym_363 K dep τ (β, false), j) = aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) (top K τ (G.aux_sym_788.aux_sym_73 β)) j
  aux_sym_10025 : ∀ (β : aux_sym_788 dep) i, aux_sym_437 (aux_sym_6278 (n := n) (G.aux_sym_788.aux_decl_404 β) (i + 1)) (aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) i)
  kind : (∀ β i, i < top K τ (G.aux_sym_788.aux_sym_73 β) → AuxNs75.int (aux_decl_713 K dep τ β i) = true) ∧
    ∀ α, AuxNs75.int (aux_sym_363 K dep τ α) = AuxNs75.int α
  aux_sym_11033 : Function.Injective (aux_sym_363 K dep τ)
  fld_2426 : ∀ ω, (∀ α j, nnrealDef_177 K dep τ ω (aux_sym_363 K dep τ α, j) = aux_sym_5344 K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (aux_sym_363 K dep τ) → nnrealDef_177 K dep τ ω x = 0
  card : Fintype.card (aux_sym_6119 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (aux_sym_404 K dep) ≤ K.Q ^ 15 ∧ Fintype.card (AuxStruct196 dep) ≤ K.Q ^ 15
  size : ∀ x, K.AuxNs32 (AuxNs75.int x) (aux_decl_53 K dep τ x) ∧ K.aux_sym_10236 ≤ aux_decl_53 K dep τ x
  sum : ∑ x, (aux_sym_10625 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (aux_sym_7430 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (aux_sym_5344 K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure AuxStruct157 : Prop where
  fld_2201 : ∀ z v, aux_sym_7287 K dep τ z v ∘ Prod.map (aux_sym_363 K dep τ) id = auxDef_1630 K dep z (v ∘ Prod.map (aux_sym_363 K dep τ) id)
  fld_2439 : ∀ y v x c, auxDef_13614 K dep y v (.inl x, c) = v (.inl x, c)
  fld_1804 : ∀ u y v, (∀ l I, I ≠ ∅ → y l I = 0) → finsetDef_372 (aux_sym_3809 K dep τ u) (auxDef_13614 K dep y v) ∘ Prod.map (aux_sym_363 K dep τ) id =
    auxDef_1630 K dep (fun l I => y l I * u ^ top K τ l) (finsetDef_372 (aux_sym_3809 K dep τ u) v ∘ Prod.map (aux_sym_363 K dep τ) id)
  fld_1544 : ∀ u β, ∃ f : (aux_sym_404 K dep → ℤ) → ℤ, ∀ v, aux_sym_3809 K dep τ u v (aux_sym_363 K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ top K τ (G.aux_sym_788.aux_sym_73 β) * v (.inr (β, false))
structure sum_aux_7 : Prop where
  aux_sym_1207 : aux_sym_1573 K.S (aux_decl_275 K dep τ) (aux_sym_7430 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  fld_201 : ∀ ω, aux_sym_1573 K.S (aux_sym_5344 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  nnreal_fld_3 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    aux_sym_1573 K.S (aux_sym_5344 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  nnreal_fld_5 : ∀ (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    aux_sym_1573 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def nnrealDef_206 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → AuxNs2081 K dep τ
def AuxNs1140 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → AuxStruct157 K dep τ
def nnrealDef_226 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → sum_aux_7 K dep τ
def nnrealDef_36 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : aux_sym_6119 K dep × Fin n → ℝ≥0,
    (∀ α j, a (aux_sym_363 K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (aux_sym_363 K dep τ) → a x = 0) ∧
    aux_sym_1573 K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.aux_decl_372 (aux_decl_53 K dep τ ∘ aux_sym_363 K dep τ) (G.wt dep s t) - 2 * K.aux_sym_5656 10 * K.lam * K.J) ≤
      ℓ * aux_decl_973 K.S (fun x => (a x : ℝ)) fun x => (aux_decl_275 K dep τ x : ℝ)
def nnrealDef_192 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → AuxNs38 K dep τ → Nonempty (AuxNs62 K dep τ)
def auxDef_11627 {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n) (q : Nat.Primes) (M : A.AuxStruct4) : Prop :=
  ∀ (u : A.AuxStruct4) (G : ℕ), u ∣ M → aux_sym_4393 (u ^ G) = G * aux_sym_4393 u ∧ G * (aux_sym_4393 u - K.S.aux_sym_8911) ≤ numberFieldFinrankNormDef_9 q (u ^ G)
def AuxNs1157 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (aux_sym_9663 : List (ι → ℝ≥0)) (M : A.AuxStruct4), aux_sym_9663.length ≤ K.Q → M ≠ 0 →
  aux_sym_4393 M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m ∧ auxDef_11627 K q M ∧ ∀ ω ∈ aux_sym_9663, R.AuxNs259 q ω
def AuxNs719 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (q : Nat.Primes) (Z : aux_sym_6119 K dep × K.C → auxDef_263) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ top K τ (G.aux_sym_788.aux_sym_73 β) →
    aux_sym_8306 Z pt (finsetDef_372 (auxDef_2226 (aux_decl_713 K dep τ β (i + 1)) (aux_decl_713 K dep τ β i) u)) p δ) →
  aux_sym_8306 Z pt (finsetDef_372 (aux_sym_3809 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def AuxNs6711 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → R.auxDef_5240 q m ∧
  (∀ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m) ≤ m * (3 * K.aux_sym_5656 60)) ∧
  distLogDef K q (R.aux_sym_283 q m)
def AuxNs4398 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) (g : aux_sym_4202),
  aux_sym_10349 (auxDef_1178 g R.Z) (aux_sym_387 (finsetDef_372 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
  K.S.finsetDef_408 R.I₀ R.I R.F g (10 * K.π) 1
def AuxNs4707 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.aux_sym_68 q).b T (R.aux_sym_283 q m) ≤ K.aux_sym_5656 11 * K.J * aux_sym_2804 T.aux_sym_2728 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def AuxNs6804 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m →
  K.S.AuxNs215 R.I (fun y => -A.logDef_120 q (R.aux_sym_283 q m) y) (fun l : Fin K.j₀ => R.h l) (K.aux_sym_5656 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.aux_sym_5656 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def AuxNs4787 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → auxDef_10952 K q (R.aux_sym_283 q m) R.F
def nnrealDef_116 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → logNnrealDef_2 K q (R.aux_sym_283 q m) R.F (aux_decl_53 K dep τ ∘ aux_sym_363 K dep τ)
def nnrealDef_189 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → distLogDef_3 K q (fun l => m * aux_sym_74 K τ l) (R.aux_sym_283 q m) R.F
def nnrealDef_69 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.AuxNs259 q ω →
  distLogNnrealDef_3 K q (R.aux_sym_283 q m) R.F ω (R.aux_sym_8456 q m ω)
def distLogNnrealDef_7 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : aux_sym_4202),
  (∀ l, ω l ≠ τ l ∨ top K τ l ≠ aux_sym_74 K τ l → z l = 0) →
  aux_sym_10349 (auxDef_1178 g R.Z) (aux_sym_387 (aux_sym_7287 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.aux_sym_8456 q m ω) (R.aux_sym_8456 q m ω) ≤ K.aux_sym_5656 10 * K.J
def logNnrealDef_9 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.AuxNs2514 → AuxNs38 K dep τ → ∀ (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ), aux_sym_8606 R q m → (∀ l, τ l * K.J ≤ (m * aux_sym_74 K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * aux_sym_74 K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → aux_sym_4202, mv 0 = 1 ∧
  ∀ z, expDef_79 K q (fun l => m * aux_sym_74 K τ l) 2 z → (∀ l, top K τ l ≠ aux_sym_74 K τ l → z l = 0) ∧
    aux_sym_10349 (auxDef_1178 (mv z) R.Z) (aux_sym_387 (aux_sym_7287 K dep τ z) R.Z) K.π ∧ aux_sym_10349 (auxDef_1178 (mv z) R.F) (aux_sym_387 (auxDef_1630 K dep z) R.F) K.π
def nnrealListDef_2 : Prop := ∀ {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → AuxNs38 K dep τ → ∀ (aux_sym_9663 : List (ι → ℝ≥0)) (M : A.AuxStruct4), aux_sym_9663.length ≤ K.Q → M ≠ 0 →
  aux_sym_4393 M ≤ K.Q * K.J →
  ∃ a : AuxNs97 K dep τ, auxDef_11627 K a.q M ∧ ∀ ω ∈ aux_sym_9663, (∀ l, ω l = τ l ∨ ω l = 0) → a.nnrealDef_178 ω

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
