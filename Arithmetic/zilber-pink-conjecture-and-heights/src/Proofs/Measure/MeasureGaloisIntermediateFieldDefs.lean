import Proofs.Matrix.MatrixDetSubmodule46

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.W
open Matrix Complex MvPolynomial MeasureTheory
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4014)

section
variable {A κ : Type} (X : Set A)
def Int (K : Set ℂ) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ) : Prop := ∃ P : Polynomial (MvPolynomial κ ℂ), P.Monic ∧
  (∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k) ∧ ∀ μ, (P.coeff m).coeff μ ∈ K) ∧
    ∀ y ∈ X, P.eval₂ (eval (b y)) (a y) = 0
structure aux_sym_10453 (wt : κ → ℕ) (z : A → κ → ℂ) (e Δ Q : ℕ) (B : ℝ) : Prop where
  aux_sym_4779 : ∀ j j' P P', IsWeightedHomogeneous wt P j → IsWeightedHomogeneous wt P' j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0
  deg : ∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, IsWeightedHomogeneous wt (P i) j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e
  aux_sym_8060 : ∃ S ⊆ X, (∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, aux_sym_1830 B (l ^ wt i * z y i)) ∧ ∀ j ≤ Q, ∀ P, IsWeightedHomogeneous wt P j →
    (∀ y ∈ S, eval (z y) P = 0) → ∀ y ∈ X, eval (z y) P = 0
def AuxNs292 (b : A → κ → ℂ) : Prop := ∀ j P, IsHomogeneous P j → (∀ y ∈ X, eval (b y) P = 0) → P = 0
end
def finrankSubmoduleComplexDef_6 : Prop := ∀ (ι κ : Type) [Fintype κ] (a : ι → κ → ℂ) (B : ℝ) (ρ : ℕ), 0 ≤ B → (∀ i j, aux_sym_1830 B (a i j)) →
  (Set.range a).finrank ℂ ≤ ρ → ∀ x : κ → ℂ, (∀ i, a i ⬝ᵥ x = 0) → x ∈ Submodule.span ℂ
    {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, aux_sym_1830 (ρ * (B + ρ)) (v j)}
def complexDef_477 : Prop := ∀ (A κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (B B' : ℝ) (k k' : ℕ) a (b : A → κ → ℂ)
  (c : A → κ' → ℂ), AuxNs188 X B k a b → ((∀ i, AuxNs188 X B' k' (b · i) c) → AuxNs188 X (B + k * B') (k * k') a c) ∧
    AuxNs188 X (k' * B) k (fun y => a y ^ k') (fun y i => b y i ^ k') ∧ AuxNs188 X (k' * B) (k * k') (fun y => a y ^ k') b ∧
    (∀ d, aux_sym_1830 B' d → AuxNs188 X (B + B') k (fun y => d * a y) b) ∧
    ∀ ρ : A → ℂ, AuxNs188 X B k (fun y => ρ y ^ k * a y) fun y => ρ y • b y
def auxDef_3761 : Prop := ∀ e, ∃ c : ℕ, ∀ (A κ : Type) [Fintype κ] (X : Set A) (a : A → ℂ) (b : A → κ → ℂ) (k Δ : ℕ) (B : ℝ),
  0 ≤ B → aux_sym_10453 X (fun o : Option κ => o.elim k fun _ => 1) (fun y o => o.elim (a y) (b y)) e Δ ((Δ + k + 2) ^ c) B →
  (∃ I : Fin (e + 1) → κ, AuxNs292 X fun y => b y ∘ I) → Int X Set.univ k a b → ∃ d, d ≠ 0 ∧
    aux_sym_1830 ((Δ + k + Fintype.card κ + B + 2) ^ c) d ∧ AuxNs188 X ((Δ + k + Fintype.card κ + B + 2) ^ c) k (fun y => d * a y) b

section
variable {e : ℕ} (t : Fin e → ℂ)
def AuxNs789 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ aux_sym_4014) →
  (eval t p ∈ O ↔ ∀ μ, p.coeff μ ∈ O)
def AuxNs6603 (L : ℕ) (C : ℝ) (a : ℂ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧
  ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ aux_sym_4014, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S → ‖φ a‖ ≤ C
def Dual (δ : Fin e → Derivation ℚ ℂ ℂ) : Prop := ∀ i j, δ i (t j) = if i = j then 1 else 0
def aux_decl_203 : Subfield ℂ := aux_sym_4014 ⊔ Subfield.closure (Set.range t)
def derivationSubfieldComplexDef (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, AuxNs789 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def aux_sym_9152 {κ : Type} (Q : ℕ) (x : κ → ℂ) (f : ℂ) : Prop := ∃ R : Polynomial (MvPolynomial κ ℂ), R.map (eval x) ≠ 0 ∧
  R.natDegree ≤ Q ∧ (∀ m, (R.coeff m).totalDegree ≤ Q ∧ ∀ μ, (R.coeff m).coeff μ ∈ aux_sym_4014) ∧ R.eval₂ (eval x) f = 0
def Le {κ : Type} [Fintype κ] (B : ℝ) (w : ℕ) (a : ℂ) (b : κ → ℂ) : Prop :=
  (∀ (O : ValuationSubring ℂ) ρ, (∀ i, ρ * b i ∈ O) → ρ ^ w * a ∈ O) ∧ ∀ φ : ℂ ≃+* ℂ, ‖φ a‖ ≤ Real.exp B * ‖φ ∘ b‖ ^ w
def aux_decl_102 {e : ℕ} (δ : Fin e → Derivation ℚ ℂ ℂ) (f : Fin e → ℂ) : ℂ := (Matrix.of fun i j => δ i (f j) / f j).det
def measureMvpolyComplexDef_4 : Prop := ∀ e, ∃ c : ℝ, ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ), 2 * volume S ≤ 1 →
  (∀ x, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) → ∀ x, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp (c * p.totalDegree) * C
def complexExpDef_21 : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) aux_sym_4014 k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, AuxNs789 t O → a ∈ O) →
  AuxNs6603 t 2 (Real.exp B) a → AuxNs188 (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def complexDef_494 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → derivationSubfieldComplexDef t δ 1 (aux_decl_203 t) ∧ ∀ (E : IntermediateField (aux_decl_203 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (aux_decl_203 t) E → FiniteDimensional E E' → derivationSubfieldComplexDef t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → derivationSubfieldComplexDef t δ (ν * μ) E'.toSubfield
def complexDerivDistDef : Prop := ∃ c : ℝ, ∀ (g : ℂ → ℂ) (r : ℝ) (n : ℕ), 0 < r → DifferentiableOn ℂ g (Metric.ball 0 r) →
  (∀ s ∈ Metric.ball (0 : ℂ) r, g s ≠ 0) → (∀ v, {s ∈ Metric.ball (0 : ℂ) r | g s = v}.encard ≤ n) →
    r * ‖deriv g 0 / g 0‖ ≤ c * n
def measureMvpolyComplexDef : Prop := ∀ e (p : MvPolynomial (Fin e) ℂ) (j : Fin e) (η : ℝ), p ≠ 0 → volume {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧
  ∃ s : ℂ, ‖s‖ ≤ η ∧ eval (x + Pi.single j s) p = 0} ≤ ENNReal.ofReal (4 ^ e * p.totalDegree * η ^ 2)
def auxDef_6554 : Prop := ∀ e, ∃ c : ℕ, ∀ (t : Fin e → ℂ) δ Q L f j, Dual t δ → aux_sym_9152 Q t f → AuxNs6603 t L ((Q + L + 2) ^ c) (δ j f / f)
def complexDef_306 : Prop := ∀ e, ∃ c : ℕ, ∀ (κ : Type) (t : κ → ℂ) (x : Fin e → ℂ) Q f, (∀ i, aux_sym_9152 Q t (x i)) → aux_sym_9152 Q x f →
  aux_sym_9152 ((Q + 2) ^ c) t f

section
variable (D : AuxStruct54)
abbrev aux_decl_190 : ℕ := aux_sym_3558 D.L D.y₀
def AuxStruct50 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) : Prop := LinearIndependent ℂ β ∧ ∀ i, D.pm D.y₀ *ᵥ β i = β i
def aux_decl_266 (v : aux_sym_3583 D.n ℂ) (f : aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ :=
  deriv (fun s : ℂ => f (Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • v))) 0
def aux_decl_357 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (s : aux_sym_3583 D.n ℝ → Fin (aux_decl_190 D + 1) → ℂ) (y : aux_sym_3583 D.n ℝ) : ℂ :=
  (Matrix.of fun j => (Fin.cons (s y j) fun i => aux_decl_266 D (β i) (s · j) y : Fin (aux_decl_190 D + 1) → ℂ)).det
variable {r : ℕ} (M w : ℕ) (z : aux_sym_3583 D.n ℝ → Fin r → ℂ)
structure AuxNs79 (Δ : ℕ) : Prop where
  pos : auxDef_194 D ∧ 0 < M ∧ 3 ∣ M ∧ 0 < w ∧ w + r ≤ Δ
  aux_sym_4243 : ∀ i, D.AuxStruct153 M w (z · i)
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, aux_sym_5591 (z y) (z y') → ∃ γ ∈ D.aux_sym_5807 M, y' = aux_sym_47 γ y
  aux_sym_8220 : ∀ β, AuxStruct50 D β → ∀ y ∈ D.X, ∃ J, aux_decl_357 D β (fun x => z x ∘ J) y ≠ 0
  int : ∀ M' k f, 0 < M' → D.AuxStruct153 M' (w * k) f → Int D.X Set.univ k f z
  dim : ∀ M' k n (f : Fin n → aux_sym_3583 D.n ℝ → ℂ), 0 < M' → (∀ i, D.AuxStruct153 M' k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → n ≤ Δ * M' ^ D.n ^ 2 * (k + 1) ^ aux_decl_190 D
  aux_sym_8427 : ∀ β J, ∀ ε > 0, AuxStruct50 D β → ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ aux_sym_1032 (D.aux_sym_5807 M) K,
    ‖aux_decl_357 D β (fun x => z x ∘ J) y‖ ^ w ≤ ε * ‖z y‖ ^ (w * (aux_decl_190 D + 1) + 1)
  aux_sym_722 : ∀ y ∈ D.X, ∃ a, a ⬝ᵥ z y ≠ 0 ∧ ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ x ∈ D.X \ aux_sym_1032 (D.aux_sym_5807 M) K, ‖a ⬝ᵥ z x‖ ≤ ε * ‖z x‖
  aux_sym_10814 : ∀ k f g φ, D.AuxStruct153 M k f → D.AuxStruct153 M k g → D.aux_sym_8435 φ → (∀ y ∈ D.X, f y = φ y * g y) → (∀ y ∈ D.X, g y = 0) ∨
    ∀ y ∈ D.X, φ y = φ D.y₀
def AuxNs2084 (Q : ℕ) (S : Set (aux_sym_3583 D.n ℝ)) : Prop := S ⊆ D.X ∧ ∀ k ≤ Q, ∀ f, D.AuxStruct153 M k f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0
def aux_sym_2064 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (lam : ℂ) (Q : ℕ) (B : ℝ) : Prop := AuxStruct50 D β ∧ lam ≠ 0 ∧ ∃ S, AuxNs2084 D M Q S ∧ ∀ y ∈ S,
  ∃ l : ℂ, l ≠ 0 ∧ (∀ i, aux_sym_1830 B (l * z y i)) ∧ ∀ J, aux_sym_1830 B (l ^ (w * (aux_decl_190 D + 1) + 1) * (lam * aux_decl_357 D β (fun x => z x ∘ J) y ^ w))
def AuxStruct27 {κ : Type} (u : aux_sym_3583 D.n ℝ → κ → ℂ) (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (y : aux_sym_3583 D.n ℝ)
    (δ : Fin (aux_decl_190 D) → Derivation ℚ ℂ ℂ) : Prop := y ∈ D.X ∧ aux_sym_9078.F.mvpolyComplexCoeffDef_7 u aux_sym_4014 D.X ∧ D.X ⊆ aux_sym_9078.F.aux_decl_367 D.X u aux_sym_4014 y ∧
  ∀ i j k, u y k ≠ 0 → δ i (u y j / u y k) = aux_decl_266 D (β i) (fun x => u x j / u x k) y
def complexDef_436 (β : Fin (aux_decl_190 D) → aux_sym_3583 D.n ℂ) (lam : ℂ) (Δ : ℕ) (B : ℝ) : Prop := ∃ d, d ≠ 0 ∧ aux_sym_1830 B d ∧
  ∃ (J : Fin (aux_decl_190 D) → Fin r) (j₀ : Fin r), ∀ y δ, AuxStruct27 D z β y δ → ∃ n ≤ Δ, ∃ f : Fin n → Fin (aux_decl_190 D) → ℂ,
    (∀ a j, aux_sym_9152 Δ (fun i => z y (J i) / z y j₀) (f a j)) ∧ ∀ i, Le B w (d * z y i / lam) fun a => aux_decl_102 δ (f a)
end
def auxDef_9058 (P : ℕ → ∀ (D : AuxStruct54) {r : ℕ}, ℕ → ℕ → (aux_sym_3583 D.n ℝ → Fin r → ℂ) → ℕ → Prop) : Prop :=
  ∀ n, ∃ c : ℕ, ∀ (D : AuxStruct54) r M w (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ, D.n ≤ n → M ≤ Δ → AuxNs79 D M w z Δ → P c D M w z Δ
def auxDef_3078 : Prop := auxDef_9058 fun c D _ M _ _ Δ => ∀ (k r' n : ℕ) (u : aux_sym_3583 D.n ℝ → Fin r' → ℂ) (h g : aux_sym_3583 D.n ℝ → Fin n → ℂ) (k' : ℕ)
  S (B : ℝ), 0 ≤ B → AuxNs2084 D M (k + k') S → (∀ i, D.AuxStruct153 M k (u · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ j, D.AuxStruct153 M k' (g · j) ∧ ∃ a, ∀ y ∈ D.X, h y j = a ⬝ᵥ u y) → (∀ y ∈ D.X, h y ≠ 0 ∧ ∃ s : ℂ, g y = s • h y) →
  (∃ y ∈ D.X, g y ≠ 0) → (∀ y ∈ S, AuxNs173 B (u y) ∧ (g y ≠ 0 → AuxNs173 B (g y))) → ∃ (lam : ℂ) (a : Fin n → Fin r' → ℂ), lam ≠ 0 ∧
    (∀ j i, aux_sym_1830 ((Δ + k + n + B + 2) ^ c) (a j i)) ∧ ∀ y ∈ D.X, ∀ j, lam * h y j = a j ⬝ᵥ u y
def auxDef_1899 : Prop := auxDef_9058 fun c D _ M w z Δ => ∀ r' (u : aux_sym_3583 D.n ℝ → Fin r' → ℂ) β Q S (B : ℝ), 0 ≤ B → AuxStruct50 D β →
  (Δ + 2) ^ c ≤ Q → AuxNs2084 D M Q S → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.AuxStruct153 M (w * (w * (aux_decl_190 D + 1) + 1)) f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ u y) → (∀ y ∈ S, AuxNs173 B (z y) ∧ AuxNs173 B (u y)) →
    ∃ lam, aux_sym_2064 D M w z β lam Q ((Δ + B + 2) ^ c)
def matrixComplexEventuallyDef_2 : Prop := auxDef_9058 fun _ D r M _ z _ => ∀ β, AuxStruct50 D β → ∀ y ∈ D.X, ∃ A : Matrix (Fin (aux_decl_190 D + 1)) (Fin r) ℂ,
  (∀ i, Int D.X Set.univ 1 (z · i) fun x => A *ᵥ z x) ∧ (∀ x ∈ D.X, aux_sym_5591 (A *ᵥ z x) (A *ᵥ z y) →
    aux_decl_357 D β (fun x => A *ᵥ z x) x ≠ 0) ∧ ∃ K ⊆ D.X, IsCompact K ∧ ∀ᶠ p in nhds (A *ᵥ z y), ∀ x ∈ D.X,
      aux_sym_5591 (A *ᵥ z x) p → x ∈ aux_sym_1032 (D.aux_sym_5807 M) K
def auxDef_11963 : Prop := auxDef_9058 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B →
  ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AuxStruct121 D z Ξ ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ∃ d, d ≠ 0 ∧
    aux_sym_1830 ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c) d ∧ AuxNs188 D.X ((Δ + B + Real.log (1 + Ξ.card) + 2) ^ c)
      (w * (aux_decl_190 D + 1) + 1) (fun y => d * (lam * aux_decl_357 D β s y ^ w)) s
def auxDef_3254 (aux_sym_1588 : Bool) : Prop := auxDef_9058 fun c D _ M w z Δ => (aux_sym_1588 → ∃ K ⊆ D.X, IsCompact K ∧ D.X ⊆ aux_sym_1032 (D.aux_sym_5807 M) K) →
  ∀ β lam (B : ℝ), 0 ≤ B → aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B → complexDef_436 D w z β lam ((Δ + 2) ^ c) ((Δ + B + 2) ^ c)
def mvpolyComplexDerivDef_5 : Prop := ∀ e, ∃ c : ℕ, ∀ (p : MvPolynomial (Fin e) ℂ) (Q : ℕ) (B : ℝ), p ≠ 0 → p.totalDegree ≤ Q → 0 ≤ B →
  (∀ μ, aux_sym_1830 B (p.coeff μ)) → ∃ (U : Matrix (Fin e) (Fin e) ℤ) (q : Fin e → MvPolynomial (Fin e) ℂ), U.det = 1 ∧
    (∀ i j, |U i j| ≤ (Q + 2) ^ c) ∧ (∀ j, q j ≠ 0 ∧ (q j).totalDegree ≤ (Q + 2) ^ c ∧ (∀ i, j < i → (q j).degreeOf i = 0) ∧
      ∀ μ, aux_sym_1830 ((Q + B + 2) ^ c) ((q j).coeff μ)) ∧ ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ (ρ : Fin e → ℂ)
      (ψ : (Fin e → ℂ) → Fin e → ℂ), (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ ψ 0 = x ∧
      DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ (∀ v ∈ Metric.ball 0 1, eval (U.map (Int.cast : ℤ → ℂ) *ᵥ ψ v) p ≠ 0) ∧
      ∏ j, ‖x j - ρ j‖ ≤ (Q + 2) ^ c * ‖(fderiv ℂ ψ 0).det‖

def aux_sym_53 {κ : Type} (x : κ → ℂ) : Subfield ℂ := aux_sym_4014 ⊔ Subfield.closure (Set.range fun p : κ × κ => x p.1 / x p.2)
def AuxNs1361 {A κ κ' : Type} (X : Set A) (a : A → κ → ℂ) (b : A → κ' → ℂ) (ν : ℕ) : Prop :=
  aux_sym_9078.F.mvpolyComplexCoeffDef_7 (fun y (p : κ × κ') => a y p.1 * b y p.2) aux_sym_4014 X ∧ ∀ y ∈ X,
    X ⊆ aux_sym_9078.F.aux_decl_367 X (fun y (p : κ × κ') => a y p.1 * b y p.2) aux_sym_4014 y → ∃ E : IntermediateField (aux_sym_53 (b y)) ℂ,
      FiniteDimensional (aux_sym_53 (b y)) E ∧ IsGalois (aux_sym_53 (b y)) E ∧ Module.finrank (aux_sym_53 (b y)) E ∣ ν ∧ aux_sym_53 (a y) ≤ E.toSubfield
def auxDef_4220 (S : aux_sym_10109) : Prop := ∀ (D D' : AuxStruct54) r r' M M' w w' (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) Δ (N : ℕ), 0 < N →
  AuxNs79 D M w z Δ → AuxNs79 D' M' w' z' Δ → aux_sym_4529 D M w ((S.C D).θ M) z → aux_sym_4529 D' M' w' ((S.C D').θ M') z' →
  ∃ ν, 0 < ν ∧ ν ≤ (N ^ 2 * (aux_sym_9261 D.L ℤ).det.natAbs * (aux_sym_9261 D'.L ℤ).det.natAbs * M * M') ^ D.n ^ 2 ∧ ∀ α, D'.AuxNs199 D α →
    (∀ i k, (α i k).den ∣ N) → AuxNs1361 D'.X (fun y => z (aux_sym_816 α y)) z' ν ∧ AuxNs1361 D'.X z' (fun y => z (aux_sym_816 α y)) ν
def detComplexLogDef : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : AuxStruct54) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_step_53604
  (B : ℝ) (N ν : ℕ), D.n ≤ n → M ≤ Δ → M' ≤ Δ → |(aux_sym_9261 D.L ℤ).det| ≤ Δ → |(aux_sym_9261 D'.L ℤ).det| ≤ Δ → 0 ≤ B → 0 < N → 0 < ν →
  AuxNs79 D M w z Δ → AuxNs79 D' M' w' z' Δ → aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B → aux_sym_2064 D' M' w' z' β' h_step_53604 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ aux_sym_1830 ((Δ + B + Real.log (N * ν) + 2) ^ c) d ∧ ∀ α, D'.AuxNs199 D α → (∀ i k, (α i k).den ∣ N) →
    AuxNs1361 D'.X (fun y => z (aux_sym_816 α y)) z' ν → AuxNs1361 D'.X z' (fun y => z (aux_sym_816 α y)) ν →
      ∃ j, D'.aux_sym_8435 j ∧ AuxNs21 D'.X ((Δ + B + Real.log (N * ν) + 2) ^ c) d w' w (fun y => j y • z (aux_sym_816 α y)) z'
def AuxNs3175 : Prop := auxDef_9058 fun c D _ M _ _ Δ => ∀ (k k' n n' r' : ℕ) (a : aux_sym_3583 D.n ℝ → Fin n → ℂ) (b : aux_sym_3583 D.n ℝ → Fin n' → ℂ)
  (u : aux_sym_3583 D.n ℝ → Fin r' → ℂ) S (B : ℝ), 0 ≤ B → 0 < k → 0 < k' → k + k' + n + n' ≤ Δ → AuxNs2084 D M ((Δ + 2) ^ c) S → (∀ i, D.AuxStruct153 M k (a · i)) →
  (∀ i, D.AuxStruct153 M k' (b · i)) → LinearIndependent ℂ (fun i (y : D.X) => u y i) →
  (∀ f, D.AuxStruct153 M (k * k') f ↔ ∃ x, ∀ y ∈ D.X, f y = x ⬝ᵥ u y) → (∀ i, Int D.X Set.univ k' (u · i) a ∧ Int D.X Set.univ k (u · i) b) →
  (∃ I : Fin (aux_decl_190 D + 1) → _, AuxNs292 D.X fun y => b y ∘ I) → (∀ y ∈ D.X, b y ≠ 0) →
  (∀ y ∈ S, AuxNs173 B (a y) ∧ AuxNs173 B (b y) ∧ AuxNs173 B (u y)) → ∃ d ρ : ℂ, d ≠ 0 ∧ aux_sym_1830 ((Δ + B + 2) ^ c) d ∧
    AuxNs21 D.X ((Δ + B + 2) ^ c) d k' k (fun y => ρ • a y) b
def auxDef_14276 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : AuxStruct54) (X : ℕ), D.n ≤ n → auxDef_194 D → auxDef_194 D' → |(aux_sym_9261 D'.L ℤ).det| ≤ X →
  ∃ (𝓓 : Finset (Σ E : AuxStruct54, Matrix (Fin E.n) (Fin D'.n) ℚ)) (q e : ℕ), 𝓓.card ≤ n ∧ 0 < q ∧ q ≤ (X + 2) ^ c ∧ 0 < e ∧ e ≤ n ∧
    (∀ α N, aux_sym_8415 D' D α N X → (∀ i k, (α i k).den ∣ N) → ∃ p ∈ 𝓓, ∃ η, p.1.AuxNs199 D η ∧ α = η * p.2 ∧ ∀ i k, (η i k).den ∣ q * N) ∧
    ∀ p ∈ 𝓓, auxDef_194 p.1 ∧ p.1.n = D.n ∧ aux_sym_8415 D' p.1 p.2 1 ((X + 2) ^ c) ∧ (∀ t' t B l' y, aux_sym_2678 p.1 p.2 t' t → aux_sym_10258 D' B (t' 0) l' →
      aux_sym_816 l' y = y → aux_sym_5458 D' B y → ∃ l, aux_sym_10258 p.1 ((X + B + 2) ^ c) (t 0) l ∧ aux_sym_816 l (aux_sym_816 p.2 y) = aux_sym_816 p.2 y ∧
        aux_sym_5458 p.1 ((X + B + 2) ^ c) (aux_sym_816 p.2 y)) ∧ ∃ j, D'.aux_sym_8435 j ∧ ∀ M w r (z : _ → Fin r → ℂ) Δ, AuxNs79 p.1 M w z Δ →
        (∀ i, D'.AuxStruct153 M (e * w) fun y => j y ^ w * z (aux_sym_816 p.2 y) i) ∧ ∀ M' k f, 0 < M' → D'.AuxStruct153 M' (e * w * k) f →
          Int D'.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 p.2 y)
def auxDef_4593 : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : AuxStruct54) (X M : ℕ), D.n ≤ n → 2 ≤ aux_decl_190 D → auxDef_194 D → |(aux_sym_9261 D.L ℤ).det| ≤ X → 0 < M →
  3 ∣ M → M ≤ X → ∃ w, w₀ ∣ w ∧ ∀ r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ), LinearIndependent ℂ (fun i (y : D.X) => z y i) →
    (∀ f, D.AuxStruct153 M w f ↔ D.aux_sym_8435 f ∧ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y) → (∀ i, D.AuxStruct153 M w (z · i)) → AuxNs79 D M w z ((X + 2) ^ c)
def auxDef_5508 (S : aux_sym_10109) : Prop := (∀ D₀, auxDef_1415 D₀ → auxDef_194 D₀ → 2 ≤ aux_decl_190 D₀) → auxDef_4593 → linIndepComplexDef_14 S → auxDef_4220 S → complexDef_477 → auxDef_1899 → auxDef_11963 → detComplexLogDef → AuxNs3175 →
  auxDef_14276 → complexLogFinsetDef_2 S

end aux_sym_6671.W
