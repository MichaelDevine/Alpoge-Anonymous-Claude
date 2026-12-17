import Proofs.Valuation.ValuationDerivationSubalgebra

noncomputable section
namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv

def polySumDef_13 (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def auxDef_3405 : Prop := ∀ (k : Type) [Field k] [CharZero k], polySumDef_13 k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def auxDef_14074 (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, aux_sym_9762 K v → (∃ t, aux_sym_9748 (v t) = 1) → ∀ i, P i (aux_sym_61 v u i)
def auxDef_10555 (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def valuationAlgHomDef_5 (v : Valuation F Γ) : Prop := aux_sym_9762 K v ∧ (∃ t, aux_sym_9748 (v t) ≠ 0) ∧ ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (aux_sym_165 D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : aux_sym_348 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def AuxNs3684 : Prop := ∃ i j, S.aux_sym_6643 (u i) = aux_sym_4 S.aux_sym_6643 u ∧ ∀ c : K, ¬ S.aux_sym_6643 (u j / u i - algebraMap K F c) < 1
def AuxNs336 (d : S.Dir) : ℤ := aux_sym_9748 (aux_sym_5734 D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, AuxNs336 u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, AuxNs336 u S d = 0
def auxDef_11957 (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → aux_sym_8261 D (S.w d) (S.δ d) (q d) u k = aux_sym_5734 D S.aux_sym_6643 S.δ0 u) ∧
  (k ∉ I → ∃ Y, aux_sym_9748 Y = 0 ∧ aux_sym_8261 D (S.w d) (S.δ d) (q d) u k ≤ Y ∧ Y < aux_sym_5734 D S.aux_sym_6643 S.δ0 u)
end

def aux_sym_8690 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), aux_sym_9970 D u → P D u
def auxDef_13489 : Prop := aux_sym_8690 fun {K _} _ _ _ D u => auxDef_7250 D → auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, auxDef_10555 k → ¬ auxDef_14074 K u fun i e => (k i : ℤ) ∣ e
def auxDef_1294 : Prop := aux_sym_8690 fun {K _} _ _ _ D u => auxDef_7250 D → auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ valuationAlgHomDef_5 D u v

def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  aux_sym_8690 fun D u => ∀ w δ q, w 2 < 1 → aux_sym_49 2 w δ → AuxStruct248 w δ q → P D u w δ q
def AuxNs366 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : aux_sym_348 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  aux_sym_8690 fun {K F} _ _ _ D u => ∀ (S : aux_sym_348 2 K F D) q0 q, (∃ t, AuxNs1828 S t) → AuxStruct248 S.aux_sym_6643 S.δ0 q0 →
    (∀ d, AuxStruct248 (S.w d) (S.δ d) (q d)) → P u S q0 q
def auxDef_8836 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    AuxNs2334 D B (fun δ q => finsetDef_285 D δ q u) → Prop) : Prop :=
  aux_sym_8690 fun {K _} _ _ _ D u => auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, aux_sym_363 u ⊆ B →
    ∀ C : AuxNs2334 D B (fun δ q => finsetDef_285 D δ q u), P u C

def derivationDef_87 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : aux_sym_348 2 K (RatFunc K) D), D RatFunc.X = 1 → S.aux_sym_309 → (∃ t, AuxNs1828 S t) ∧ ∀ d, ∃ t, auxDef_7003 (S.w d) t
def valuationDef_18 : Prop := aux_sym_8690 fun {_ F} _ _ _ _ _ => ∀ (w : Valuation F Γ) δ t, w 2 < 1 → aux_sym_49 2 w δ → auxDef_7003 w t →
  ∃ q, AuxStruct248 w δ q
def AuxNs263 : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (aux_sym_198 D δ q (g * g') h - aux_sym_198 D δ q g h - aux_sym_198 D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (aux_sym_198 D δ q (-1) h - aux_sym_165 D h ^ 2) ≤ w 2 * w (aux_sym_165 D h) ^ 2 ∧
  w (aux_sym_198 D δ q h h - aux_sym_165 D h ^ 2) ≤ w 2 * w (aux_sym_165 D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * aux_sym_198 D δ q g (1 + h) - h ^ 2 * aux_sym_198 D δ q g h - h * aux_sym_165 D g * (aux_sym_165 D h - aux_sym_165 D g)) ≤
      w 2 * max (w (aux_sym_4775 D δ g (1 + h))) (w (aux_sym_165 D g)) * w (aux_sym_165 D g))
def AuxNs411 : Prop := Val fun D u w δ q => w (u 3) = aux_sym_4 w u →
  w (u 1 * aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) + u 0 * aux_sym_4775 D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * aux_sym_165 D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * aux_sym_260 D δ q u + u 0 ^ 2 * aux_sym_260 D δ q (u ∘ swap 0 1) - u 0 * u 1 * aux_sym_165 D (u 2 / u 3) * aux_sym_9676 D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * aux_sym_165 D (u 2 / u 3))) ^ 2
def auxDef_9370 : Prop := AuxNs366 fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.aux_sym_6643 (aux_sym_198 D (S.δ d) (q d) g h - aux_sym_198 D S.δ0 q0 g h) ≤ S.aux_sym_6643 2 * size D S.aux_sym_6643 S.δ0 g h ^ 2
def auxDef_180 : Prop := Val fun D u w δ _ => aux_sym_5734 D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4), aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5734 D w δ u) ∧
  (aux_sym_6 D w u < aux_sym_2 D w u → aux_sym_5734 D w δ u = aux_sym_5278 D w δ u)
def auxDef_34 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S _ _ => ∀ d, aux_sym_6360 (aux_sym_5734 D (S.w d) (S.δ d) u) = aux_sym_6360 (aux_sym_5734 D S.aux_sym_6643 S.δ0 u)
def auxDef_8159 : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧ auxDef_4460 D w δ q (u ∘ σ) E) ∧
  ∀ E, auxDef_4460 D w δ q u E → aux_sym_344 w u E ≤ aux_sym_5734 D w δ u ∧ ∀ (σ : Perm (Fin 4)) E', σ 0 = 0 → auxDef_4460 D w δ q (u ∘ σ) E' →
    aux_sym_344 w u (E - E') ≤ w 2 ^ 49 * aux_sym_5734 D w δ u
def AuxNs449 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S q0 q => ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  auxDef_4460 D S.aux_sym_6643 S.δ0 q0 u E → auxDef_4460 D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  aux_sym_344 S.aux_sym_6643 u (E - E') ≤ S.aux_sym_6643 2 ^ 49 * aux_sym_5734 D S.aux_sym_6643 S.δ0 u
def auxDef_4237 : Prop := Val fun D u w δ q => AuxNs1402 D w δ q u → aux_sym_6 D w u < aux_sym_2 D w u →
  aux_sym_6 D w u < aux_sym_43 w u ^ 2 * aux_sym_2 D w u ∧ (¬ aux_sym_7087 D w u → aux_sym_43 w u < 1 ∧ aux_sym_5734 D w δ u = (aux_sym_43 w u * aux_sym_2 D w u) ^ 14) ∧
  (aux_sym_7087 D w u → aux_sym_5734 D w δ u = (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8 ∧ aux_sym_6248 D w δ u < aux_sym_43 w u * aux_sym_2 D w u ∧
    (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 < aux_sym_5734 D w δ u ∧
    ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 < aux_sym_5734 D w δ u)
def auxDef_5057 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S q0 _ => ¬ AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u → Sub u S
def auxDef_12762 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S q0 _ => AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u → ¬ auxDef_5698 D S.aux_sym_6643 u → ¬ auxDef_11970 S.aux_sym_6643 u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ auxDef_5698 D (S.w d) u) ∧ (AuxNs3684 u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def auxDef_6012 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S q0 _ => AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u → ¬ auxDef_5698 D S.aux_sym_6643 u → auxDef_11970 S.aux_sym_6643 u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ auxDef_5698 D (S.w d) u)
def algHomDef_214 : Prop := AuxNs366 fun {K F} _ _ _ {D} u S q0 _ => AuxNs1402 D S.aux_sym_6643 S.δ0 q0 u → aux_sym_6 D S.aux_sym_6643 u < aux_sym_2 D S.aux_sym_6643 u →
  Sub u S ∧ (Flat u S → S.aux_sym_6643 (u 0) = S.aux_sym_6643 (u 1) → S.aux_sym_6643 (u 0) < aux_sym_4 S.aux_sym_6643 u →
    (∀ c : K, ¬ S.aux_sym_6643 (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, aux_sym_9748 (S.w d (aux_sym_165 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def auxDef_11888 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S _ q => ∀ d B, aux_sym_363 u ⊆ B → (S.aux_sym_311 B d → 0 ≤ AuxNs336 u S d) ∧
  (subalgebraDef_14 S (q d) B d → ∀ k, 0 ≤ aux_sym_9748 (aux_sym_8261 D (S.w d) (S.δ d) (q d) u k))
def auxDef_12683 : Prop := aux_sym_8690 fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ), aux_sym_9762 K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → n ≤ aux_sym_9748 (v (D g))) ∧ n - e ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, aux_sym_61 v u i = 0 ∨ a ≤ aux_sym_61 v u i) → (∀ g ∈ aux_sym_10853 D δ u, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ aux_sym_9748 (aux_sym_5734 D w δ u)
def auxDef_13096 : Prop := AuxNs366 fun {K _} _ _ _ {D} u S _ q => auxDef_14074 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  valuationDef_23 S (q d) (finsetDef_285 D (S.δ d) (q d) u) d → aux_sym_8261 D (S.w d) (S.δ d) (q d) u k ≠ 0 →
  0 ≤ aux_sym_9748 (aux_sym_8261 D (S.w d) (S.δ d) (q d) u k) ∧
  (aux_sym_9748 (aux_sym_8261 D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ aux_sym_61 (S.w d) u i)
def auxDef_2509 : Prop := aux_sym_8690 fun D u => ∀ w w' δ q, ((∀ g ∈ aux_sym_10853 D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ aux_sym_10853 D δ u, aux_sym_5734 D w δ u = w g ∧ aux_sym_5734 D w' δ u = w' g) ∧ aux_sym_10853 D δ u ⊆ finsetDef_285 D δ q u ∧
  ((∀ g ∈ finsetDef_285 D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (aux_sym_8261 D w δ q u k = 0 ∧ aux_sym_8261 D w' δ q u k = 0) ∨ ∃ g ∈ finsetDef_285 D δ q u, aux_sym_8261 D w δ q u k = w g ∧ aux_sym_8261 D w' δ q u k = w' g)
def auxDef_9204 : Prop := AuxNs366 fun u S _ _ => Sub u S
def algHomSumDef_8 : Prop := aux_sym_8690 fun {K F} _ _ _ D _ => ∀ (S : aux_sym_348 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  auxDef_7427 S X → S.aux_sym_6643 g = 1 → (∀ a : K, ¬ S.aux_sym_6643 (g - algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.aux_sym_6643 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.aux_sym_6643 (algebraMap K F (c i - c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (aux_sym_9748 (S.w d g) < 0 → (l : ℤ) ∣ aux_sym_9748 (S.w d g)) ∧ ∀ i, 0 < aux_sym_9748 (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ aux_sym_9748 (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def auxDef_13242 : Prop := AuxNs366 fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → auxDef_11957 u S q I → AuxNs3684 u S →
  (∀ d, aux_sym_2 D (S.w d) u ≤ aux_sym_2 D S.aux_sym_6643 u) → ∃ σ : Perm (Fin 4), aux_sym_6 D S.aux_sym_6643 (u ∘ σ) < aux_sym_2 D S.aux_sym_6643 u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def AuxStruct13 : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, valuationAlgHomDef_5 D u v → AuxNs3697 2 K (finsetDef_285 D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * aux_sym_5734 D w δ u < aux_sym_8261 D w δ q u k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : AuxNs2334 D B fun δ q => finsetDef_285 D δ q u)
def AuxNs190 (k : Fin 4 → ℕ) : Prop := ∀ x d, valuationDef_23 (C.S x) (C.q x d) (finsetDef_285 D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ aux_sym_61 ((C.S x).w d) u i
def AuxNs618 (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 u = X) ∧ ∀ x, auxDef_11957 u (C.S x) (C.q x) I
end

def AuxNs5531 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => (∃ I, AuxNs618 u C I) ∧ (AuxNs190 u C (fun _ => 7) ∨ ∀ x d k,
  aux_sym_8261 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * aux_sym_5734 D ((C.S x).w d) ((C.S x).δ d) u)
def auxDef_2556 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => ∀ I, I.Nonempty → AuxNs618 u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  AuxNs3684 u (C.S x) ∧ aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_2 D (C.S x).aux_sym_6643 u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def auxDef_9359 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => AuxNs618 u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  AuxNs3684 u (C.S x) → ¬ aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_2 D (C.S x).aux_sym_6643 u
def auxDef_6203 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x, AuxNs618 u C {σ 0, σ 1} →
  AuxNs3684 u (C.S x) → ¬ aux_sym_6 D (C.S x).aux_sym_6643 (u ∘ σ) < aux_sym_2 D (C.S x).aux_sym_6643 u
def auxDef_3560 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => AuxNs618 u C ∅ → (∃ x, ¬ auxDef_5698 D (C.S x).aux_sym_6643 u) →
  ∀ k, auxDef_10555 k → ¬ AuxNs190 u C k
def auxDef_4361 : Prop := auxDef_8836 fun {_ _} _ _ _ {D} u {_} C => AuxNs618 u C ∅ → (∀ x, auxDef_5698 D (C.S x).aux_sym_6643 u) →
  ∀ k, auxDef_10555 k → ¬ AuxNs190 u C k

def aux_sym_9507 : Prop := valuationDef_18 ∧ AuxNs263 ∧ AuxNs411 ∧ auxDef_9370
def Loc : Prop := aux_sym_9507 ∧ auxDef_180 ∧ auxDef_34 ∧ auxDef_8159 ∧ AuxNs449 ∧ auxDef_4237
def AuxNs1678 : Prop := Loc ∧ auxDef_5057 ∧ auxDef_12762 ∧ auxDef_6012 ∧ algHomDef_214 ∧ auxDef_9204 ∧ auxDef_11888 ∧ auxDef_12683 ∧ auxDef_13096 ∧ auxDef_2509
def auxDef_1047 : Prop := AuxNs263 → AuxNs411
def auxDef_6851 : Prop := aux_sym_9507 → auxDef_180
def auxDef_6589 : Prop := aux_sym_9507 → auxDef_180 → auxDef_34
def auxDef_6213 : Prop := aux_sym_9507 → auxDef_180 → auxDef_8159
def auxDef_9035 : Prop := aux_sym_9507 → auxDef_180 → auxDef_8159 → AuxNs449
def auxDef_10257 : Prop := aux_sym_9507 → auxDef_180 → auxDef_4237
def auxDef_7608 : Prop := auxDef_180 → auxDef_5057 → auxDef_12762 → auxDef_6012 → algHomDef_214 → auxDef_9204
def auxDef_789 : Prop := AuxNs36 → derivationDef_87 → AuxNs1678 → polySumDef_13 (PadicAlgCl 2)
def auxDef_1753 : Prop := polySumDef_13 (PadicAlgCl 2) → auxDef_3405
def auxDef_6392 : Prop := AuxNs5531 → auxDef_2556 → auxDef_9359 → auxDef_6203 → auxDef_3560 → auxDef_4361 → auxDef_2509 → AuxStruct13 → auxDef_13489 ∧ auxDef_1294
def auxDef_10346 : Prop := Loc → auxDef_5057
def auxDef_1295 : Prop := Loc → auxDef_12762
def auxDef_3195 : Prop := Loc → auxDef_6012
def auxDef_11710 : Prop := Loc → algHomDef_214
def auxDef_13296 : Prop := Loc → auxDef_13242
def auxDef_699 : Prop := Loc → AuxStruct13
def auxDef_9979 : Prop := AuxNs1678 → AuxNs5531
def auxDef_4173 : Prop := AuxNs1678 → auxDef_13242 → auxDef_2556
def auxDef_5480 : Prop := AuxNs1678 → auxDef_9359
def auxDef_2918 : Prop := AuxNs1678 → auxDef_6203
def auxDef_13515 : Prop := AuxNs1678 → algHomSumDef_8 → auxDef_3560
def auxDef_10071 : Prop := AuxNs1678 → algHomSumDef_8 → auxDef_4361

theorem aux_lem_28438 (l : AuxNs36) (a1 : derivationDef_87) (a2 : valuationDef_18) (a3 : AuxNs263) (aux_sym_6438 : auxDef_1047) (aux_sym_6135 : auxDef_9370) (aux_sym_8407 : auxDef_6851)
    (aux_sym_6691 : auxDef_6589) (aux_sym_5404 : auxDef_6213) (aux_sym_9087 : auxDef_9035) (aux_sym_7089 : auxDef_10257) (c1 : auxDef_10346) (c2 : auxDef_1295)
    (aux_sym_10146 : auxDef_3195) (aux_sym_10046 : auxDef_11710) (aux_sym_4544 : auxDef_7608) (d1 : auxDef_11888) (d2 : auxDef_12683) (d3 : auxDef_13096)
    (aux_sym_5663 : auxDef_2509) (e1 : auxDef_789) (e2 : auxDef_1753) (f1 : algHomSumDef_8) (f2 : auxDef_13296) (aux_sym_2616 : auxDef_699)
    (g1 : auxDef_9979) (g2 : auxDef_4173) (aux_sym_8244 : auxDef_5480) (aux_sym_10718 : auxDef_2918)
    (aux_sym_1654 : auxDef_13515) (aux_sym_4651 : auxDef_10071) (aux_sym_421 : auxDef_6392) : auxDef_3405 ∧ auxDef_13489 ∧ auxDef_1294 :=
  have A : aux_sym_9507 := ⟨a2, a3, aux_sym_6438 a3, aux_sym_6135⟩
  have L : Loc := ⟨A, aux_sym_8407 A, aux_sym_6691 A (aux_sym_8407 A), aux_sym_5404 A (aux_sym_8407 A), aux_sym_9087 A (aux_sym_8407 A) (aux_sym_5404 A (aux_sym_8407 A)), aux_sym_7089 A (aux_sym_8407 A)⟩
  have G : AuxNs1678 := ⟨L, c1 L, c2 L, aux_sym_10146 L, aux_sym_10046 L, aux_sym_4544 (aux_sym_8407 A) (c1 L) (c2 L) (aux_sym_10146 L) (aux_sym_10046 L), d1, d2, d3, aux_sym_5663⟩
  ⟨e2 (e1 l a1 G), aux_sym_421 (g1 G) (g2 G (f2 L)) (aux_sym_8244 G) (aux_sym_10718 G) (aux_sym_1654 G f1) (aux_sym_4651 G f1) aux_sym_5663 (aux_sym_2616 L)⟩

end aux_sym_5167.aux_sym_6426
