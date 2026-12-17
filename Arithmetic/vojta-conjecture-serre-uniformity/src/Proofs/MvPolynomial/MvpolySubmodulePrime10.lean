import Proofs.MvPolynomial.MvpolySubmoduleAlgHom3

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

def auxDef_11839 : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < aux_sym_5822 d r s l m κ ∧ κ < aux_sym_5822 d r s l m κ ∧ auxDef_13374 r s l m ≤ aux_sym_5822 d r s l m κ

def AuxNs4567 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  aux_sym_2528 p (auxDef_994 r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom _) (rel r j)) ∈ submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k

def AuxNs6052 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k).map (auxDef_2077 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m i).toLinearMap ≤
      submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k ∧
    (∀ f : MvPolynomial (AuxStruct24 r) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p), auxDef_2077 p _ d r m i (aux_sym_2528 p (auxDef_994 r m) _ f) =
      aux_sym_2528 p (auxDef_3531 d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : AuxStruct24 r → ℝ) (x : ℝ) (Q : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)), Q ∈ submoduleDef_45 p (auxDef_994 r m) _ τ x →
      auxDef_2077 p _ d r m i Q ∈ submoduleDef_45 p (auxDef_3531 d r m) _ (fun y => τ y.1) x

def primeDef_53 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ aux_sym_5976 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ aux_sym_3628 : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m),
    ev (p := p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_6950 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m) P =
      (auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246) ^ auxDef_3050 r s l m * aux_sym_3628 ∧
    aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_275}) ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) ∧
    aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_sym_3389}) ((aux_sym_4230 m * (l + s) : ℕ) : ℝ) ∧
    aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_decl_274}) ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 {AuxStruct24.aux_sym_246}) ((aux_sym_4230 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    aux_sym_3628 ∈ submoduleDef_45 p (auxDef_994 r m) _ (aux_sym_5845 ({AuxStruct24.aux_decl_275, AuxStruct24.aux_sym_3389, AuxStruct24.aux_decl_274, AuxStruct24.aux_sym_246}ᶜ)) 0

def submodulePrimeDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)))
  (aux_sym_3628 : AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_994 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → auxDef_13374 r s l m ≤ k →
  P ∈ aux_sym_5976 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (auxDef_6950 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m) P =
      (auxDef_8307 p _ r m AuxStruct24.aux_decl_274 * auxDef_8307 p _ r m AuxStruct24.aux_sym_246) ^ auxDef_3050 r s l m * aux_sym_3628 →
  aux_sym_3628 ∈ (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {auxDef_8307 p _ r m AuxStruct24.aux_sym_18 ^ (aux_sym_4230 m * (l - (2 * s + 1)))} ⊔
    submoduleDef_98 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) r m k) * submoduleDef_45 p (auxDef_994 r m) _ 1 (auxDef_13374 r s l m)

def primeDef_193 : Prop := auxDef_11839 → AuxNs4567 → AuxNs6052 → primeDef_53 → submodulePrimeDef_5 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → aux_sym_5822 d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  aux_sym_2528 p _ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) h ∈ submoduleDef_110 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : AuxStruct24 r → ℝ, (∀ x, 0 ≤ τ x) →
  aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ 0) ∈
    (submodulePrimeAevalDef p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k τ (aux_sym_9676 d r s l m κ τ) (aux_sym_157 d s l m κ) 1 ⊔
      submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k) * submoduleDef_45 p (auxDef_3531 d r m) _ 1 ((aux_sym_5822 d r s l m κ / 2 : ℕ) : ℝ)

def AuxNs629 : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (AuxStruct24 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (AuxStruct24.c, i) ^ δ * X (AuxStruct24.m, i) ^ G =
      aux_sym_4367 K d r h i * Q₁ + X (AuxStruct24.c, i) ^ G * Q₂ + mvpolyDef_315 K d r 4 i * Q₃ + mvpolyDef_315 K d r 5 i * Q₄

def mvpolySubmodulePrimeDef : Prop := AuxNs4567 → AuxNs6052 → AuxNs629 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → aux_sym_5822 d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ (j + 1)) ∈
    (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {(∏ i, aux_sym_2528 p (auxDef_3531 d r m) _ (X (AuxStruct24.c, i))) ^ aux_sym_4202 d κ (j + 1)} ⊔
      submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k ⊔
      Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ j)}) *
    submoduleDef_45 p (auxDef_3531 d r m) _ 1 ((aux_sym_5822 d r s l m κ / 2 : ℕ) : ℝ)

def mvpolyPrimeDef_28 : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : AuxStruct24 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ j) ∈ submoduleDef_45 p (auxDef_3531 d r m) _ 1 (aux_sym_5822 d r s l m κ : ℝ) ∧
  aux_sym_2528 p (auxDef_3531 d r m) _ (mvpolyProdDef_7 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r h κ δ j) ∈
    submoduleDef_45 p (auxDef_3531 d r m) _ (fun x => τ x.1) (aux_sym_9676 d r s l m κ τ j)

def submodulePrimeProdDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k aux_sym_2730 : ℕ) (τ : AuxStruct24 r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → AuxStruct4 (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (auxDef_3531 d r m)), 1 ≤ d → 2 * aux_sym_2730 ≤ k →
  F 0 ∈ (submodulePrimeAevalDef p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k τ γ g 1 ⊔ submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k) *
    submoduleDef_45 p (auxDef_3531 d r m) _ 1 (aux_sym_2730 : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {(∏ i, aux_sym_2528 p (auxDef_3531 d r m) _ (X (AuxStruct24.c, i))) ^ g (j + 1)} ⊔
      submoduleDef_59 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k ⊔ Submodule.span (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) {F j}) * submoduleDef_45 p (auxDef_3531 d r m) _ 1 (aux_sym_2730 : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ submoduleDef_45 p (auxDef_3531 d r m) _ 1 (k : ℝ) ∧ F j ∈ submoduleDef_45 p (auxDef_3531 d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ submodulePrimeAevalDef p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m k τ γ g (d + 1)

def AuxNs4850 : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  mvpolyProdDef_7 K d r h κ δ d = ∏ i, X (AuxStruct24.c, i) ^ finsetSumDef_72 d κ δ i * X (AuxStruct24.m, i) ^ auxDef_1882 d κ i

end aux_sym_5167.A
