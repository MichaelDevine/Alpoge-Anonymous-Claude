import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open IntermediateField GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Submodule Set Filter Module
open Fintype (card)
open AuxNs5946 (aux_sym_7787)
section aux_sym_4681
variable {F K S β σ κ ι : Type} [Field F] [Field K] [Field S] [Algebra F K] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
structure AuxStruct76 (x : ι → K) (a X : K) {l : ℕ} (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ) : Prop where
  ne : X ≠ 0 ∧ ∀ j, e j ≠ 0
  mem : X ∈ range x ∧ ∀ j, X * e j ∈ range x
  mon : a = ∏ j, e j ^ δ j ∧ ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j
def aux_sym_6360 (D : κ → Derivation F K K) {l : ℕ} (e : Fin l → K) (h : κ → K) : K := (∏ j, e j) * aux_sym_7980 D h / ∏ i, h i
structure Ab [Algebra F S] [Algebra aux_sym_7787 S] (s : β → S) (Δ : β ⊕ σ → Derivation aux_sym_7787 S S) (x : ι → S) (Ψ : ℕ → ℕ → Submodule F S) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c')
  wr : ∀ w c f, (∀ o, f o ∈ Ψ w c) → aux_decl_357 (Δ <| .inr ·) f ∈ Ψ ((card σ + 1) * w + 1) ((card σ + 1) * c)
  ext : ∀ (v : β ⊕ σ → S) (P : MvPolynomial (β ⊕ σ) aux_sym_7787) g n r w c, aux_sym_7980 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) →
    (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * aux_sym_7980 Δ v ∈ Ψ (r * w + 1) (r * c) → g * aux_sym_7980 Δ v ∈ Ψ (w + 1) c
def aux_sym_81 {L : Type} [Field L] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end aux_sym_4681
def AuxNs1431 (p : ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra Ω L] [Algebra aux_sym_7787 S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] (O : ValuationSubring L),
    (O →+* S) → (σ → Derivation Ω L L) → (β → S) → (β ⊕ σ → Derivation aux_sym_7787 S S) → Prop) : Prop :=
  ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra aux_sym_7787 Ω] [Algebra Ω L] [Algebra aux_sym_7787 L] [IsScalarTower aux_sym_7787 Ω L] [Algebra aux_sym_7787 S] [Fintype β] [DecidableEq β] [Fintype σ]
    [DecidableEq σ] (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (y : σ → L) D s y' Δ, AuxNs15 aux_sym_7787 L → IsTranscendenceBasis aux_sym_7787 t → AuxStruct153 (k := Ω) y D →
    aux_sym_2744 aux_sym_7787 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl none) → AuxNs2909 O (algebraMap Ω L (t none)) → Function.Surjective φ → IsLocalHom φ →
    (∀ c : aux_sym_7787, ∃ h, φ ⟨algebraMap aux_sym_7787 L c, h⟩ = algebraMap aux_sym_7787 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t (some j)), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
    AuxStruct153 (k := aux_sym_7787) (Sum.elim s y') Δ → p Ω L S β σ O φ D s Δ
def auxDef_8735 : Prop := AuxNs1431 fun Ω L S _ _ _ _ _ _ _ _ _ _ _ O φ D s Δ => ∀ (F ι : Type) [Field F] [Algebra F S] [Fintype ι] (x : ι → O), range (algebraMap F S) ⊆ aux_sym_81 φ (range (algebraMap Ω L)) →
  ∃ Ψ : ℕ → ℕ → Submodule F S, Ab s Δ (φ ∘ x) Ψ ∧ ∀ w c, (Ψ w c : Set S) = aux_sym_81 φ {g | AuxStruct77 D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}
def auxDef_7314 (p : ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra aux_sym_7787 S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [DecidableEq κ], (β → S) → (σ → S) → (κ → K) → (κ → Derivation F K K) → (β ⊕ σ ⊕ κ → Derivation aux_sym_7787 S S) → Prop) : Prop :=
  ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra aux_sym_7787 F] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra aux_sym_7787 S] [IsScalarTower F K S] [IsScalarTower aux_sym_7787 F S]
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] (s : β → F) ξ y D Δ, IsTranscendenceBasis aux_sym_7787 s → AuxStruct153 (k := F) y D →
    AuxStruct153 (k := aux_sym_7787) (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ → p F K S β σ κ (algebraMap F S ∘ s) ξ y D Δ
def AuxNs2754 {F S σ : Type} [Field F] [Field S] [Algebra F S] [Fintype σ] (U : Submodule F S) (a : S) (ξ : σ → S) (N : ℕ) : Prop := a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → a * ∏ i, ξ i ^ γ i ∈ U
def submoduleAlgHomProdDef : Prop := auxDef_7314 fun F K S _ σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a X l e (h : κ → K) δ lam W (ρ : K) w c c₀, Ab s Δ (algebraMap K S ∘ x) Ψ →
  insert 1 (range y) ⊆ range x → adjoin F (range x) = ⊤ → AuxStruct76 (l := l) x a X e h δ → aux_sym_7980 D h ≠ 0 → 0 < W → AuxNs2754 (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) →
  (∀ v ∈ aux_sym_251 F x ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) → ∀ γ : σ → ℕ, (∀ i, γ i ≤ 1) → ∀ v ∈ aux_sym_251 F x ^ c,
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * aux_sym_6360 D e h * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀
def auxDef_11963 : Prop := auxDef_8161 fun F K κ _ _ _ _ _ _ D => ∀ O : ValuationSubring K, Over F O → ∀ a ≠ (0 : K), ∀ u : κ → K, (∀ i, u i ∈ O) →
  ∃ (l : ℕ) (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ), AuxStruct76 (Option.elim · 1 e) a 1 e h δ ∧ (∀ j, e j ∈ O) ∧ aux_sym_7980 D h ≠ 0 ∧ aux_sym_7980 D u / aux_sym_6360 D e h ∈ O
def AuxNs573 {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] [DecidableEq κ] (y : κ → K) (D : κ → Derivation F K K) {M n : ℕ} (x : Fin M → K) (a : K) (m : ℕ) (g : Fin n → K) : Prop :=
  insert 1 (range y) ⊆ range x ∧ adjoin F (range x) = ⊤ ∧ ∃ (b l : ℕ) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (δ : Fin b → Fin l → ℤ), (∀ i, AuxStruct76 x a (X i) (e i) (h i) (δ i) ∧
    aux_sym_7980 D (h i) ≠ 0 ∧ ∀ j, X i * g j / aux_sym_6360 D (e i) (h i) ^ m ∈ range x) ∧ ∀ c, ∃ N, aux_sym_251 F x ^ (c + N) ≤ aux_sym_251 F (X ^ c) * aux_sym_251 F x ^ N
def auxDef_5825 : Prop := auxDef_8161 fun _ K _ _ _ _ _ _ y D => ∀ m > 0, ∀ a ≠ (0 : K), ∀ n (g : Fin n → K), (∀ j, g j ∈ aux_sym_4644 D m) → ∃ (M : ℕ) (x : Fin M → K), AuxNs573 y D x a m g
def submoduleAlgHomDef_4 : Prop := auxDef_7314 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a m n (g : Fin n → K) lam W, Ab s Δ (algebraMap K S ∘ x) Ψ →
  AuxNs573 y D x a m g → 0 < W → AuxNs2754 (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) → ∃ c, ∀ J, ∀ f ∈ aux_sym_251 F g ^ (W * J), algebraMap K S (a ^ (m * J) * f) ∈ Ψ ((lam + 1) * m * W * J) c
def auxDef_8992 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Algebra aux_sym_7787 k] [Algebra aux_sym_7787 F], Prop) : Prop :=
  AuxNs6835 fun k F K _ _ _ _ _ _ => ∀ [Algebra aux_sym_7787 k] [Algebra aux_sym_7787 F] [IsScalarTower aux_sym_7787 k F], AuxNs15 aux_sym_7787 k → AuxNs15 k K → AuxNs360 k K → p k F K
def ringHomAlgHomOptionDef : Prop := auxDef_8992 fun k F K _ _ _ _ _ _ _ _ => ∀ (U : Set K) N, Box k F U N → ∀ (β κ : Type) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (s : β → F) (y : κ → K),
  IsTranscendenceBasis aux_sym_7787 s → IsTranscendenceBasis F y → ∃ (Ω L S σ : Type) (_ : Field Ω) (_ : Field L) (_ : Field S) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Algebra aux_sym_7787 Ω) (_ : Algebra k Ω)
    (_ : Algebra Ω L) (_ : Algebra aux_sym_7787 L) (_ : Algebra k L) (_ : IsScalarTower aux_sym_7787 Ω L) (_ : IsScalarTower k Ω L) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra aux_sym_7787 S) (_ : IsScalarTower F K S)
    (_ : IsScalarTower aux_sym_7787 F S) (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (z : σ → F) (ξ : σ → L) (aux_sym_444 : σ → S) (j : K →ₐ[k] L) (a : K),
    aux_sym_311 Ω j ∧ IsTranscendenceBasis k z ∧ (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ AuxNs15 aux_sym_7787 L ∧ IsTranscendenceBasis aux_sym_7787 t ∧
    aux_sym_2744 aux_sym_7787 O (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) (.inl none) ∧ AuxNs2909 O (algebraMap Ω L (t none)) ∧ Function.Surjective φ ∧ IsLocalHom φ ∧
    (∀ c : aux_sym_7787, ∃ h, φ ⟨algebraMap aux_sym_7787 L c, h⟩ = algebraMap aux_sym_7787 S c) ∧ (∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i)) ∧ (∀ i, ∃ h, φ ⟨ξ i, h⟩ = aux_sym_444 i) ∧
    (∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f) ∧ range (algebraMap F S) = aux_sym_81 φ (range (algebraMap Ω L)) ∧ AlgebraicIndependent K aux_sym_444 ∧
    (∀ V : Set K, aux_sym_81 φ (span Ω (j '' V)) ⊆ span (adjoin F (range aux_sym_444)) (algebraMap K S '' V)) ∧
    a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → algebraMap K S a * ∏ i, aux_sym_444 i ^ γ i ∈ aux_sym_81 φ (span Ω (j '' U))
def auxDef_1890 : Prop := auxDef_8992 fun k F K _ _ _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D lam W, AuxStruct153 (k := k) z D → 0 < W → Box k F (aux_sym_4644 D (lam * W) : Set K) (2 * W + 1) →
  (Function.Surjective (algebraMap F K) → AuxNs34 k K (lam + 1)) ∧ (auxDef_13048 k K → ∀ m > 0, ∀ d : ℕ, AuxNs34 F K m → Algebra.trdeg F K = d →
    ∃ w, ∀ J, (W * J + d).choose d ≤ aux_sym_332 F (aux_sym_4644 D ((lam + 1) * m * W * J + w) : Set K))
def auxDef_882 : Prop := auxDef_12162 → ringHomAlgHomProdDef → auxDef_6731 → auxDef_10264 → auxDef_3595 → auxDef_14185 → auxDef_13503 → auxDef_8735 → submoduleAlgHomProdDef → auxDef_5825 → submoduleAlgHomDef_4 → ringHomAlgHomOptionDef → auxDef_1890
def auxDef_2537 : Prop := auxDef_8161 fun k K σ _ _ _ _ _ z D => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → ∀ m, ∀ g ≠ 0, AuxStruct77 D m (fun O => (ht z O)⁻¹) g →
  span (adjoin k (range z)) (aux_sym_4644 D ((card σ + 1) * m + 1) : Set K) = ⊤
def auxDef_1590 : Prop := ∀ n e : ℕ, ∃ m > 0, auxDef_959 fun k K _ _ _ => ∀ z : Fin (n + 1) → K, adjoin k (range z) = ⊤ → Algebra.trdeg k K = n → AuxNs360 k K →
  (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ MvPolynomial.aeval z P = 0) → auxDef_13048 k K → AuxNs34 k K m
def auxDef_8899 : Prop := ∀ n : ℕ, ∃ m > 0, auxDef_959 fun k K _ _ _ => ∀ [Algebra aux_sym_7787 k], AuxNs15 aux_sym_7787 k → AuxNs360 k K → Algebra.trdeg k K = n → auxDef_13048 k K → AuxNs34 k K m
def auxDef_13306 : Prop := auxDef_12162 → auxDef_6731 → intermediateFieldFinrankSubmoduleDef_2 → auxDef_3595 → auxDef_13503 → auxDef_1890 → auxDef_2537 → auxDef_1590 → auxDef_8899
def auxDef_9459 : Prop := auxDef_12162 → auxDef_6731 → AuxNs5791 → auxDef_5391 → auxDef_3595 → auxDef_14185 → auxDef_13503 → auxDef_1890 → auxDef_2537 → auxDef_8899 → AuxStruct27.aux_sym_388
def auxDef_13858 : Prop := auxDef_8165 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), AuxStruct27.AuxNs200 δ X → ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, MvPolynomial.aeval ξ P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0) → ∀ n (y : Fin n → L), (∀ i, y i ∈ aux_sym_251 k ξ) → ¬ AlgebraicIndependent k y →
    ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ B ∧ MvPolynomial.aeval y P = 0
def mvpolyOptionAevalDef_12 : Prop := ∀ N B m : ℕ, ∃ c, auxDef_8161 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ aux_sym_251 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ B ∧ MvPolynomial.aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, AuxStruct77 D m (fun O => ht ξ O ^ (2 * N * m)) g → d * g ∈ span k (insert 1 (range ξ)) ^ c
def auxDef_9806 : Prop := auxDef_8165 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), AuxStruct27.AuxNs200 δ X → ∀ e, AuxStruct27.AuxNs4911 e X → AuxStruct27.AuxNs4911 B X
def auxDef_2545 : Prop := auxDef_12162 → auxDef_13503 → auxDef_13858 → mvpolyOptionAevalDef_12 → AuxStruct27.aux_sym_388 → auxDef_9806
def auxDef_12068 : Prop := auxDef_9806 → AuxStruct27.aux_sym_280 → AuxStruct27.AuxNs5666
theorem aux_lem_1673 (aux_sym_7649 : auxDef_12162) (aux_sym_1466 : ringHomAlgHomProdDef) (sub : auxDef_6731) (aux_sym_7269 : auxDef_10264) (aux_sym_9054 : AuxNs5791) (aux_sym_4751 : auxDef_5391) (aux_sym_8814 : auxDef_11301) (aux_sym_10741 : finrankSubmoduleFrequentlyDef) (aux_sym_10406 : aux_sym_10207) (ord : auxDef_6686) (aux_sym_10411 : auxDef_3883) (aux_sym_3273 : auxDef_11856) (aux_sym_2606 : eventuallyDef_6) (box : auxDef_3231)
    (aux_sym_1193 : auxDef_3595) (aux_sym_8860 : auxDef_14185) (aux_sym_8551 : auxDef_13503) (psi : auxDef_8735) (aux_sym_1029 : submoduleAlgHomProdDef) (aux_sym_10110 : auxDef_5825) (aux_sym_2061 : submoduleAlgHomDef_4) (aux_sym_4311 : ringHomAlgHomOptionDef) (tow : auxDef_882) (aux_sym_5256 : auxDef_2537) (aux_sym_5190 : auxDef_1590) (hm0 : auxDef_13306) (aux_sym_1068 : auxDef_9459) (deg : auxDef_13858)
    (aux_sym_5422 : mvpolyOptionAevalDef_12) (aux_sym_4440 : auxDef_2545) (aux_sym_8816 : auxDef_12068) : AuxStruct27.aux_sym_388 ∧ (AuxStruct27.aux_sym_280 → AuxStruct27.AuxNs5666) :=
  have t := tow aux_sym_7649 aux_sym_1466 sub aux_sym_7269 aux_sym_1193 aux_sym_8860 aux_sym_8551 psi aux_sym_1029 aux_sym_10110 aux_sym_2061 aux_sym_4311
  have b := aux_sym_1068 aux_sym_7649 sub aux_sym_9054 aux_sym_4751 aux_sym_1193 aux_sym_8860 aux_sym_8551 t aux_sym_5256 (hm0 aux_sym_7649 sub (box aux_sym_7649 aux_sym_8814 aux_sym_10741 aux_sym_10406 ord aux_sym_10411 aux_sym_3273 aux_sym_2606) aux_sym_1193 aux_sym_8551 t aux_sym_5256 aux_sym_5190)
  ⟨b, aux_sym_8816 (aux_sym_4440 aux_sym_7649 aux_sym_8551 deg aux_sym_5422 b)⟩
end aux_sym_9017
