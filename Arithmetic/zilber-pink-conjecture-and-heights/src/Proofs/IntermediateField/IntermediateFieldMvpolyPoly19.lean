import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly11
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def aux_sym_8132 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.AuxNs39 X θ σ p p') → F.mvpolyComplexCoeffDef_7 θ K X
def mvpolyFinsetOptionDef_7 : Prop := ∀ g M, AuxNs34 g M → ∀ c₀ : aux_sym_6119 g M, ∃ 𝓔 : Finset (MvPolynomial (Option (aux_sym_6119 g M)) ℤ),
  (∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (aux_sym_6119 g M) => o.elim (ex (1 / (8 * M ^ 2))) (aux_sym_177 M c₀ τ)) f = 0) ∧
  ∀ x : aux_sym_6119 g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (aux_sym_6119 g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, finsetCardDef_52 T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 ∧ aux_sym_177 M c₀ τ = x
def auxDef_3761 : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  AuxNs400 S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, aux_sym_4958 f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def complexDef_207 : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : AuxStruct7 g M m) t, AuxNs400 S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def auxDef_8563 : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ aux_sym_4240 T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ aux_sym_3096.aux_sym_377 T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : aux_sym_5475.AuxNs2290 (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    aux_sym_4958 J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = mvpolyComplexDef_27 (mvpolyOptionDef J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : aux_sym_4464 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      aux_sym_5475.aux_sym_7206 (Q.P k) (aux_sym_4323 fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[AuxNs187 T] L) k, σ (b k) ≠ b k → ∃ x ∈ aux_sym_4464 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * aux_sym_1037 T J) ^ i
def auxDef_13882 : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : aux_sym_4464 T →+* ℂ), (∀ k, ξ k ∈ aux_sym_4464 T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : aux_sym_4464 T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def auxDef_10081 : Prop := ∀ g M m n, AuxNs34 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, AuxStruct249 I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    AuxNs2555 I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = aux_sym_4323 (fun i => val ev (T i)) ∧ aux_decl_162 p.2 = τ ∧ aux_decl_177 p.2 = τ' ∧ p.2.2 = S
def auxDef_12049 : Prop := ∀ g M m n, AuxNs34 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ → expDef_74 c Y 𝒮
def intermediateFieldComplexCardDef : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : AuxStruct27 g L), AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.AuxNs149 I c₀ l ξ →
  (∀ k, G.ζ k ∈ aux_decl_700 T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ aux_decl_700 T ∧ 2 ^ g * N * G.U' a ∈ aux_decl_700 T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (AuxNs187 T) (Set.range x) ∧ ∀ i, aux_sym_4240 T (x i) (X ^ c) (2 ^ X ^ c)
def complexDef_312 {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : AuxStruct27 g L) (c₀ : aux_sym_6119 g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : aux_sym_4230 g n m) : Prop :=
  p.1 = aux_sym_4323 (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.aux_sym_2406 c₀ l φ (aux_decl_162 p.2) (aux_decl_177 p.2)
def auxDef_12418 : Prop := ∀ g M m n, AuxNs34 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ aux_sym_4464 T) → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : AuxStruct27 g L, G.AuxNs149 I c₀ l ξ ∧ complexDef_312 G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, complexDef_312 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      complexDef_312 G c₀ l T ξ (fun a => G.j (σ a)) p
def auxDef_4493 : Prop := ∀ g M m n, AuxNs34 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : AuxStruct27 g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ aux_sym_4464 T) → (∀ a, G.U a ∈ aux_sym_4464 T ∧ G.U' a ∈ aux_sym_4464 T) → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.AuxNs149 I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : aux_sym_4464 T →+* ℂ, complexDef_312 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, complexDef_312 G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def mvpolyCardDef_18 : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (AuxNs187 T) L) [FiniteDimensional (AuxNs187 T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[AuxNs187 T] L)),
  aux_sym_3096.Over (aux_sym_1037 T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[AuxNs187 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = aux_sym_81 E σ) →
  (∀ ι : E →ₐ[AuxNs187 T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, aux_sym_305 O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (AuxNs187 T) E
def aux_sym_9484 {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f AuxNs14 ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ AuxNs14,
    P.eval₂ (MvPolynomial.aeval (aux_sym_7026 r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def complexTendstoNhdsDef_5 (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def complexDef_549 : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), aux_sym_9484 r y f → (∃ u ∈ AuxNs14, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ complexTendstoNhdsDef_5 f ρ
def mvpolyComplexDef_15 : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (aux_sym_7026 r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    aux_sym_3096.Over (aux_sym_1037 fun i => aux_sym_7026 r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ AuxNs14 ∧
    (∀ f, aux_sym_9484 r y f → f u₀ = 0 → ∀ u ∈ AuxNs14, f u = 0) ∧ ∀ f f' ρ ρ', aux_sym_9484 r y f → aux_sym_9484 r y f' → complexTendstoNhdsDef_5 f ρ → complexTendstoNhdsDef_5 f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def auxDef_5028 : Prop := ∀ g M, AuxNs34 g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : aux_sym_6119 g M), ∀ τ ∈ aux_sym_5808 g, ∀ τ' ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (aux_sym_177 M c₀ τ c) = aux_sym_177 M c₀ τ' c) →
  ∃ u, AuxNs1714 σ τ τ' u ∧ AuxNs1940 (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (aux_decl_215 l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * aux_decl_215 l c₀ τ' (u N *ᵥ a)
def auxDef_13858 : Prop := ∀ g M m n, AuxNs34 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : AuxStruct27 g L), AuxNs400 (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.AuxNs149 I c₀ l ξ →
  FiniteDimensional (AuxNs187 T) (G.K T ξ) ∧ Module.finrank (AuxNs187 T) (G.K T ξ) ≤ (X + l) ^ c
def aevalDef_7 : Prop := ∀ g M m n, AuxNs34 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : AuxStruct27 g L), AuxStruct249 I c₀ t τ τ' S X Z T ξ ev N → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.AuxNs149 I c₀ l ξ → AuxNs163 T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def auxDef_9132 : Prop := ∀ g M m n, AuxNs34 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ aux_sym_4464 T) → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ → AuxNs364 𝒮 r y β →
  (∀ i, aux_sym_9484 r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    aux_sym_9484 r y (fun u => aux_decl_215 l c₀ (aux_decl_162 (β u)) a) ∧ aux_sym_9484 r y fun u => aux_decl_215 l c₀ (aux_decl_177 (β u)) a
def AuxNs5132 : Prop := ∀ g M m n, AuxNs34 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β aux_sym_5201 R, AuxStruct249 I c₀ t τ τ' S X Z T ξ ev N → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ →
  MvpolySubgroupComplexStruct3 (mvpolyComplexDef_27 (mvpolyOptionDef J)) 𝒮 Γ ρ Y r y k β aux_sym_5201 R → ∀ i, (∃ s, 0 < s ∧ complexTendstoNhdsDef_5 (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ aux_sym_472 g M, AuxNs1940 32 κ.1 1 ∧ ∃ b, aux_sym_9136 M (sym b) c₀ ≠ 0 ∧ AuxNs6770 (fun u => auxDef_10143 false (β i u).1) b ∧
    AuxNs6770 (fun u => auxDef_10143 true (β i u).1) (auxDef_2809 κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def subgroupDef_57 : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → aux_sym_907 K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def primeComplexDef_16 : Prop := ∀ g M, AuxNs34 g M → ∀ (c₀ : aux_sym_6119 g M) (τ : ℂ → aux_sym_3628 g) (z : ℂ → ℂ) (R : aux_sym_5458 g) (e l : ℕ) (s₀ : ℚ) (N : AuxNs196 g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ aux_sym_472 g M → AuxNs1940 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → aux_sym_2941 (R.1 - 1) →
  (∀ u ∈ AuxNs14, τ u ∈ aux_sym_5808 g ∧ aux_sym_9136 M (τ u) c₀ ≠ 0 ∧ τ (u + e) = aux_sym_47 R.1 (τ u) ∧ z (u + e) = z u) →
  complexTendstoNhdsDef_5 z s₀ → aux_sym_4569 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : AuxStruct24 g) (D k : ℕ) (q : ℚ), 0 < D ∧ complexTendstoNhdsDef_5 (fun u => aux_decl_215 l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ aux_sym_10966 l N s a D k) → ∃ b : ℤ, aux_sym_4569 l (s • (R.1 - 1) - b • N)
def auxDef_3082 : Prop := ∀ g (y : aux_sym_6975 g → ℚ), AnalyticOnNhd ℂ (fun v : complexDef_360 g => aux_sym_5344 (sym v) y) (aux_sym_5475.aux_sym_7103 g)
def auxDef_8036 : Prop := ∀ g M, AuxNs34 g M → ∀ (c₀ : aux_sym_6119 g M) (γ : aux_sym_5458 g), γ ∈ aux_sym_472 g M → AuxNs1940 4 γ.1 1 → AuxNs1940 (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → aux_sym_9136 M (aux_sym_47 γ.1 τ) c₀ ≠ 0 ∧ aux_sym_177 M c₀ (aux_sym_47 γ.1 τ) = aux_sym_177 M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, aux_decl_215 l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * aux_decl_215 l c₀ (aux_sym_47 γ.1 τ) (γ.1 *ᵥ a)) ∧
      (AuxNs1940 (32 * l ^ 2 * M ^ 2) γ.1 1 → aux_decl_215 l c₀ (aux_sym_47 γ.1 τ) = aux_decl_215 l c₀ τ)
def auxDef_6416 : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : AuxStruct24 g → E) (t : aux_sym_6522 g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (aux_sym_9697 ω U U' (O.comap ι) ↔ aux_sym_9697 (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (AuxStruct26 l v v' ω z U U' (O.comap ι) t ↔ AuxStruct26 l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def aux_sym_83 {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ AuxNs14 ∧
  (∀ f, aux_sym_9484 r y f → f u₀ = 0 → ∀ u ∈ AuxNs14, f u = 0) ∧ ∀ f f' ρ ρ', aux_sym_9484 r y f → aux_sym_9484 r y f' → complexTendstoNhdsDef_5 f ρ → complexTendstoNhdsDef_5 f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* aux_sym_5458 g) (l : ℕ) (v v' : aux_decl_822 g ℤ) (κ : aux_sym_5458 g) (R : Γ) (γ : Γ) :
    aux_sym_6522 g M → Prop
  | .inl _ => aux_sym_4569 l (auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * auxDef_6169 (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => aux_sym_4569 l (aux_decl_677 ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * aux_decl_677 ((ρ false (γ * R * γ⁻¹)).1 - 1))
def subgroupPrimeDef_4 : Prop := ∀ g M m n, AuxNs34 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : AuxStruct7 g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (aux_sym_5458 (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : aux_sym_5458 g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ aux_sym_4464 T) → Is I X ξ t → ξ I.z ≠ 0 → AuxNs2555 I c₀ T ξ Y J 𝒮 Γ ρ → AuxNs364 𝒮 r y β → aux_sym_83 r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ AuxNs14, β (u + e) = aux_sym_5466 R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → aux_sym_2941 ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ aux_sym_472 g M ∧ AuxNs1940 32 κ.1 1 ∧ ∃ b, aux_sym_9136 M (sym b) c₀ ≠ 0 ∧ AuxNs6770 (fun u => auxDef_10143 false (β u).1) b ∧
    AuxNs6770 (fun u => auxDef_10143 true (β u).1) (auxDef_2809 κ b)) →
  (t.isLeft → aux_sym_9697 ((β u₀).2 I.ζ) (aux_decl_215 l c₀ (aux_decl_162 (aux_sym_5466 γ.1 (β u₀)))) (aux_decl_215 l c₀ (aux_decl_177 (aux_sym_5466 γ.1 (β u₀)))) O) ∧
  (AuxStruct26 l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (aux_decl_215 l c₀ (aux_decl_162 (aux_sym_5466 γ.1 (β u₀)))) (aux_decl_215 l c₀ (aux_decl_177 (aux_sym_5466 γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def iUnionDef_8 : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end aux_sym_9078.aux_sym_6091
