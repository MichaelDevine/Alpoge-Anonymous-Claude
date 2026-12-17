import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033 aux_sym_4033.aux_sym_7037
open Filter hiding map

namespace aux_sym_7646.E

structure AuxStruct249 where
  (s N n d a b e T : ℕ)
  G : Fin (s + 1) → aux_sym_123 N ℂ
  y : Fin T → ℂ
  g : Matrix (Fin N) (Fin N) ℂ

def AuxStruct249.le (D : AuxStruct249) (σ : ℕ) : Prop := D.s + D.N + D.n + D.d + D.a + D.b + D.e + D.T ≤ σ ∧ ∀ j, (D.G j).totalDegree ≤ σ

def AuxNs416 (P : AuxStruct249 → ℕ → ℕ → Prop) : Prop := ∀ D, ∃ k, ∀ E, P D k E

def AuxNs3287 (P : AuxStruct249 → ℕ → ℕ → Prop) : Prop := ∀ E : ℕ → ℕ → ℕ, Computable₂ E →
  aux_sym_7783 fun σ c => ∀ D : AuxStruct249, D.le σ → ∃ k ≤ c, P D k (E σ k)

def AuxStruct249.AuxStruct92 (D : AuxStruct249) (k : ℕ) : Prop := ∀ e ≤ k, aux_sym_49 D.n D.d D.a D.b e D.G

def detCoeffDef (D : AuxStruct249) (k h_step_56142 : ℕ) : Prop := D.g.det ≠ 0 → (∀ Y, mvpolyMatrixSumDef_6 Y (aux_sym_3187 D.G) = 0 → Y = 0) →
  (∀ α, (aux_sym_3187 D.G).coeff α ∈ aux_sym_6188 D.y) → (∀ α, (aux_sym_6299 D.g (aux_sym_3187 D.G)).coeff α ∈ aux_sym_6188 D.y) → ∀ i j, aux_sym_9507 k D.y (D.g i j)

def auxDef_12402 (D : AuxStruct249) (k h_step_56142 : ℕ) : Prop := D.AuxStruct92 k → (∀ j, AuxStruct101 (aux_sym_6188 D.y) D.d (D.G j)) → auxDef_6866 D.n D.a D.b k D.G D.y

def complexDef_76 (D : AuxStruct249) (k E : ℕ) : Prop := 0 < D.a ∧ D.b = 0 → D.AuxStruct92 k →
  matrixCoeffEvalDef (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e (aux_sym_3187 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, optionDef_24 E k D.y τ ∧ AuxNs3684 k (aux_sym_3187 D.G) D.y τ

def complexDef_476 (D : AuxStruct249) (k E : ℕ) : Prop := 0 < D.a ∧ 0 < D.b → D.AuxStruct92 k →
  matrixCoeffEvalDef (aux_sym_6188 D.y) (D.N - (D.n + 1)) D.e (aux_sym_3187 D.G) →
    ∃ p ≤ k, ∃ τ : Fin p → ℂ, optionSumDef E k D.y τ ∧ AuxNs3684 k (aux_sym_3187 D.G) D.y τ

def computableDef_113 : Prop := ∀ f : ℕ → ℕ, Computable f → ∃ g : ℕ → ℕ, Computable g ∧ Monotone g ∧ f ≤ g

def intermediateFieldEventuallyFilterDef_2 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (p m : ℕ) (y : ι → K) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range y) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, Over ℚ O → derivationSumDef_8 ℚ O {z | (∀ i, y i ∈ O) → O.valuation z = 1} τ π) →
    ∀ᶠ k in atTop, ∀ E, optionSumDef E k y τ

def ringHomDef_22 : Prop := ∀ (ι K L : Type) [Fintype ι] [Field K] [Field L] (φ : K →+* L) (E k p : ℕ) (y : ι → K)
  (τ' : Fin p → L), optionSumDef E k (φ ∘ y) τ' ↔ ∃ τ, τ' = φ ∘ τ ∧ optionSumDef E k y τ

def optionSumDef_6 : Prop := aux_sym_7783 fun σ c => 0 < c ∧ ∀ (k T p q h m : ℕ) (K : Type) [Field K] [CharZero K]
  (y : Fin T → K) (τ : Fin p → K) (z : Fin q → K) (t : Fin h → Fin q → Fin p → K) (π : (Fin m → Fin p) → K)
  (w : AbsoluteValue K ℝ) (v : Fin m → Fin p → K) (aux_sym_6360 : Fin m → Fin q → K) (o : Option (Fin p)), k + q + h + m ≤ σ →
  (∀ l, z l ≠ 0) → (∀ j i a, v i a = ∑ l, t j l a * aux_sym_6360 i l) →
  (AuxNs2555 k (fun _ : Unit => (0 : K)) (fun j (u : Option (Fin p) × (Fin m → Fin q)) =>
      aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t j ∘ u.2))) (fun _ _ => 0) → ∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, w (aux_sym_6360 i l) ≤ Λ) →
    ((∀ N : ℕ, 0 < N → 1 ≤ w N) → w (o.elim 1 τ * aux_decl_828 π v) ≤ c * Λ ^ m) ∧
      (IsNonarchimedean w → w (c * (o.elim 1 τ * aux_decl_828 π v)) ≤ Λ ^ m)) ∧
  (AuxNs2555 k y (fun j => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => aux_decl_695 (u.1.elim 1 τ * aux_decl_828 π (t j ∘ u.2)))
      fun l : Fin q ⊕ Fin q => auxDef_6053 (t j (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) (fun _ _ => 0) →
    IsNonarchimedean w → w c = 1 → (∀ i, w (y i) ≤ 1) → (∀ i l, w (z l) = 1 → w (aux_sym_6360 i l) ≤ 1) →
      w (o.elim 1 τ * aux_decl_828 π v) ≤ 1)

def numberFieldFinrankSumDef_3 : Prop := aux_sym_7783 fun σ c => ∀ (k T : ℕ) (K : Type) [Field K] [NumberField K] (y : Fin T → K) (x : K), k + T ≤ σ →
  auxDef_11332 k y x → Height.logHeight₁ x ≤ c * (finrank ℚ K + ∑ i, Height.logHeight₁ (y i))

def numberFieldFinrankLogDef_72 : Prop := ∃ E : ℕ → ℕ, Computable E ∧ aux_sym_7783 fun σ c => ∀ (k T p M : ℕ) (K : Type) [Field K] [NumberField K]
  (y : Fin T → K) (τ : Fin p → K), k + T + finrank ℚ K ≤ σ → 0 < M → optionSumDef (E σ) k y τ →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → ∀ i, y i ∈ O) → ∀ a, Height.logHeight₁ (τ a) ≤
    c * (1 + Real.log M + Real.log |(discr K : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (σ + 1)

def numberFieldDef_152 (Q : ∀ (_σ _c s N _n _d _a _b : ℕ) (K : Type) [Field K] [NumberField K] (_ : aux_sym_6570 s N K), Prop) : Prop :=
  aux_sym_7783 fun σ c => ∀ (s N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (F : aux_sym_6570 s N K), s + N + n + d + a + b ≤ σ →
    0 < a → AuxNs2921 n d a b F → Q σ c s N n d a b K F

def aux_sym_10349 {K : Type} [Field K] (M : ℕ) (P : ValuationSubring K → Prop) : Prop := ∀ O : ValuationSubring K,
  O.valuation (M : K) = 1 → P O

def numberFieldFinrankIdealDef_21 : Prop := ∃ c, ∀ (K : Type) [Field K] [NumberField K] (D : ℕ), 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) |(discr K : ℝ)| ∧
    AuxNs211 (D * aux_sym_2926 c (finrank ℚ K) |(discr K : ℝ)|) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, AuxNs211 (D * aux_sym_2926 c (finrank ℚ K) |(discr K : ℝ)|) ((y - D * z : 𝓞 K) : K)

def numberFieldMatrixDetDef_24 : Prop := aux_sym_7783 fun σ c => ∀ (μ ν K : Type) [Fintype μ] [DecidableEq μ] [Fintype ν] [Field K] [NumberField K]
  (A : Matrix μ ν K) (M : ℕ) (H : ℝ), Fintype.card μ + Fintype.card ν ≤ σ → 0 < M → 1 ≤ H → (∀ i j, AuxNs32 H (A i j)) →
  (aux_sym_10349 M fun O => (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) → ∃ B : Matrix ν μ K,
    A * B = 1 ∧ ∀ i j, AuxNs32 (aux_sym_2926 c (finrank ℚ K) (H * |(discr K : ℝ)|)) (B i j) ∧ aux_sym_10349 M fun O => B i j ∈ O

def aux_sym_6503 : Prop := ∀ (s N d : ℕ) (k : Type) [Field k] (F : aux_sym_6570 s N k), (d.factorial : k) ≠ 0 → auxDef_4469 d F →
  ((∀ z : aux_sym_384 s N → Fin (d + 1), eval (fun q => ((z q : ℕ) : k)) F = 0) → F = 0) ∧ ∀ β, aux_sym_6351 d F β ∈
    Submodule.span k (Set.range fun z : aux_sym_384 s N → Fin (d + 1) => aux_sym_2944 F fun q => ((z q : ℕ) : k))

def auxDef_1232 : Prop := numberFieldDef_152 fun _ c _ N n d _ _ K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (∀ α, AuxNs32 H (F.coeff α)) →
  (aux_sym_10349 M fun O => AuxNs6688 (N - (n + 1)) d O F) → ∃ e ≤ c, ∃ y : Fin c → K, matrixCoeffEvalDef (aux_sym_6188 y) (N - (n + 1)) e F ∧
    ∀ i, AuxNs32 (aux_sym_2926 c (finrank ℚ K) (H * |(discr K : ℝ)|)) (y i) ∧ aux_sym_10349 (M * d.factorial) fun O => y i ∈ O

def finrankRingHomComplexDef : Prop := numberFieldDef_152 fun σ c _ _ _ _ _ _ K _ _ F => ∀ (k T p : ℕ) (φ : K →+* ℂ) (y : Fin T → K) (τ : Fin p → K)
  (H : ℝ), k ≤ σ → p ≤ σ → 1 ≤ H → AuxNs3684 k (map φ F) (φ ∘ y) (φ ∘ τ) → (∀ i, AuxNs32 H (τ i)) →
    numberFieldFinrankAlgHomDef_6 (c * finrank ℚ K) (aux_sym_2926 c (finrank ℚ K) H) F

def finrankDef_17 : Prop := numberFieldDef_152 fun _ c _ N n d _ b K _ _ F => b = 0 → ∀ M : ℕ, 0 < M →
  (aux_sym_10349 M fun O => AuxNs6688 (N - (n + 1)) d O F) → numberFieldFinrankAlgHomDef_6 (c * finrank ℚ K) (aux_sym_2926 c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

def finrankComputableCoeffDef : Prop := ∀ J : ℕ → ℕ, Computable J → numberFieldDef_152 fun σ c _ N n d _ b K _ _ F => 0 < b → finrank ℚ K ≤ σ →
  ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H → (aux_sym_10349 M fun O => AuxNs6688 (N - (n + 1)) d O F) → (∀ α, AuxNs32 H (F.coeff α)) →
    ∃ c₀ ≤ c, σ ≤ c₀ ∧ ∀ H' : ℝ, 1 ≤ H' → H ≤ H' ^ J c₀ →
      numberFieldFinrankAlgHomDef_6 (c₀ * finrank ℚ K) (aux_sym_2926 c (finrank ℚ K) (M * |(discr K : ℝ)|) * H') F

def detDef_21 : Prop := aux_sym_7783 fun σ c => 0 < c ∧ ∀ (s N n d a b : ℕ) (k : Type) [Field k] (F : aux_sym_6570 s N k), s + N + d ≤ σ →
  (c : k) ≠ 0 → 0 < a → 0 < d → auxDef_4469 d F → F ≠ 0 → AuxNs6188 n d a b (aux_sym_407 d F) → ∃ I, (aux_decl_537 I F).det ≠ 0

def auxDef_9258 : Prop := numberFieldDef_152 fun _ c _ N n d a b _ _ _ F => 0 < c ∧ aux_sym_10349 c fun O => comapDef_7 n d a b O F →
  AuxNs6688 (N - (n + 1)) d O F

def finrankCoeffDef_3 : Prop := numberFieldDef_152 fun _ c _ N _ _ _ _ K _ _ F => ∀ (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (∀ α, AuxNs32 H (F.coeff α) ∧ AuxNs32 H ((aux_sym_6299 g.val F).coeff α)) → ∀ i j, AuxNs32 (aux_sym_2926 c (finrank ℚ K) H) (g.val i j)

def finrankRingHomAlgHomDef_2 : Prop := numberFieldDef_152 fun _ c s N n d a b K _ _ F => ∀ (φ : K →+* ℂ) (H : ℝ), 1 ≤ H → (∀ α, AuxNs211 H (F.coeff α)) →
  ∃ (D k e' : ℕ) (G : Fin (s + 1) → aux_sym_123 N (𝓞 K)) (γ : aux_decl_973 N n a ℂ) (Z : Set ℂ), 0 < D ∧ (D : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) H ∧
    n + 1 ≤ N ∧ (∀ j, (G j).IsHomogeneous d) ∧ gen (aux_sym_10091 (algebraMap (𝓞 K) K) G) = gen (aux_sym_6351 d F) ∧
    (∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α)) ∧ (∀ t ∈ Z, ∃ x : 𝓞 K, φ x = D * t) ∧
    sumDef_141 Z n a b k e' (aux_sym_10091 (φ.comp (algebraMap (𝓞 K) K)) G) γ ∧ matrixEvalDef Z k (aux_sym_10091 (φ.comp (algebraMap (𝓞 K) K)) G)

def numberFieldFinrankAlgHomDef_20 : Prop := numberFieldDef_152 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, AuxNs211 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) H ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    aux_sym_10349 D fun O : ValuationSubring L => auxDef_11589 n d a b O (map (algebraMap K L) F)

def finrankCoeffDef : Prop := numberFieldDef_152 fun _ c _ _ n d a b K _ _ F => ∀ H : ℝ, 1 ≤ H → (∀ α, AuxNs211 H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
  (D : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) H ∧ ∀ O : ValuationSubring K, aux_sym_7087 n a b O (D : K) (aux_sym_407 d F)

def matrixCoeffDef_3 : Prop := numberFieldDef_152 fun _ c s N _ d _ _ K _ _ F => ∀ H : ℝ, 1 ≤ H →
  (∀ (g : Matrix (Fin N) (Fin N) K), (∀ α, AuxNs211 H (F.coeff α)) → (∀ i j, AuxNs211 H (g i j)) →
    ∀ α, AuxNs211 (c * H ^ c) ((aux_sym_6299 g F).coeff α)) ∧ ((∀ α, AuxNs32 H (F.coeff α)) → ∃ t : ℕ, 0 < t ∧ (t : ℝ) ≤ c * H ^ c ∧
      ∀ α, AuxNs211 (c * H ^ c) ((C ((t : K) ^ ((s + 1) * d)) * F).coeff α))

def finrankCoeffDef_5 : Prop := numberFieldDef_152 fun σ c _ N n d a b K _ _ F => ∀ (M : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
  (aux_sym_10349 M fun O => comapDef_7 n d a b O F) → numberFieldFinrankAlgHomDef_6 (σ * finrank ℚ K) H F →
    ∃ g : GL (Fin N) K, ∀ α, AuxNs211 (aux_sym_2926 c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((aux_sym_6299 g.val F).coeff α)

def finrankCoeffDef_4 : Prop := numberFieldDef_152 fun _ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (g : GL (Fin N) K) (H : ℝ), 1 ≤ H →
  (aux_sym_10349 M fun O => comapDef_7 n d a b O F) → (∀ α, AuxNs211 H ((aux_sym_6299 g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) H ∧ auxDef_13687 M D g

def numberFieldFinrankDef_21 : Prop := aux_sym_7783 fun σ c => ∀ N ≤ σ, ∀ (K : Type) [Field K] [NumberField K] (M D : ℕ) (g : GL (Fin N) K),
  0 < D → auxDef_13687 M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) |(discr K : ℝ)| ∧
    auxDef_13687 (M * t) 1 (g * γ) ∧ ∀ i j, AuxNs211 (aux_sym_2926 c (finrank ℚ K) (D * |(discr K : ℝ)|)) ((D : K) * γ.val i j)

def finrankComputableCoeffDef_2 : Prop := ∃ c₁ : ℕ → ℕ, Computable c₁ ∧ numberFieldDef_152 fun σ c _ N n d a b K _ _ F => 0 < b → ∀ (M : ℕ) (H : ℝ), 0 < M →
  1 ≤ H → (aux_sym_10349 M fun O => comapDef_7 n d a b O F) → numberFieldFinrankAlgHomDef_6 (σ * finrank ℚ K) H F → ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ aux_sym_2926 (c₁ N) (finrank ℚ K) |(discr K : ℝ)| ∧ auxDef_13687 (M * t) 1 g ∧
      ∀ α, AuxNs32 (aux_sym_2926 c (finrank ℚ K) (M * |(discr K : ℝ)| * H)) ((aux_sym_6299 g.val F).coeff α)

def finrankCoeffDef_2 (ok : ℕ → ℕ → ℕ → Prop) : Prop := numberFieldDef_152 fun σ c _ N n d a b K _ _ F => ok b (finrank ℚ K) σ → ∀ M : ℕ, 0 < M →
  (aux_sym_10349 M fun O => comapDef_7 n d a b O F) →
    ∃ g : GL (Fin N) K, ∀ α, AuxNs211 (aux_sym_2926 c (finrank ℚ K) (M * |(discr K : ℝ)|)) ((aux_sym_6299 g.val F).coeff α)

def finrankIdealFinsetDef : Prop := numberFieldDef_152 fun _ c _ N n d a b K _ _ F => ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
  AuxNs6188 n d a b (aux_sym_407 d F) → (∀ v ∉ S, AuxNs919 n d a b (v.valuation K).valuationSubring (aux_sym_407 d F)) →
    ∃ (u : Kˣ) (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ aux_sym_2926 c (finrank ℚ K) |(discr K : ℝ)| ∧
      aux_sym_10349 (t * ∏ w ∈ S, Ideal.absNorm w.asIdeal) fun O => comapDef_7 n d a b O (C (u : K) * aux_sym_6299 g.val F)

def numberFieldFinrankIdealDef_31 (ok : ℕ → ℕ → ℕ → Prop) : Prop := aux_sym_7783 fun σ c => ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (aux_sym_123 N K)), N + d + a + b ≤ σ → 0 < a → ok b (finrank ℚ K) σ →
  AuxNs6188 n d a b I → mvpolyIdealDef_45 I → (∀ v ∉ S, AuxNs919 n d a b (v.valuation K).valuationSubring I) →
    ∃ (g : GL (Fin N) K) (G : Set (aux_sym_123 N K)), (∀ f, f ∈ move g I ↔ aux_sym_305 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ (2 * finrank ℚ K) ^ c * aux_sym_4033.AuxNs954.aux_decl_449 S

def numberFieldFinrankIdealDef_22 : Prop := ∀ (N d : ℕ) (K : Type) [Field K] [NumberField K] (B : ℝ), 1 ≤ B →
  ∃ T : Finset (Ideal (aux_sym_123 N K)), (T.card : ℝ) ≤ Real.exp (16 * finrank ℚ K ^ 2 * ((d + 1) ^ N) ^ 2 * B) ∧ ∀ J, J ∈ T ↔
    ∃ G : Set (aux_sym_123 N K), (∀ f, f ∈ J ↔ aux_sym_305 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ B

end aux_sym_7646.E
