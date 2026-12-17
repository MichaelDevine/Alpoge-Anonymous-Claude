import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.MvPolynomial.MvpolyMatrixAlgHomEq4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq54
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace110
set_option autoImplicit false
noncomputable section
namespace AuxNs893.H
open Matrix Complex aux_sym_9078 aux_sym_2832 Filter Topology
open MvPolynomial (aeval pderiv X rename)
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht finrankLogDef_3 aux_sym_7418 aux_sym_638 aux_sym_7939 AuxStruct196 complexDistDef_24 AuxNs104 aux_sym_3795 aux_decl_452 aux_decl_328)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
open aux_sym_2832.aux_sym_7288.K (auxDef_7023 aux_sym_5526 aux_sym_211 aux_sym_4002)

def aux_sym_6415 {σ : Type} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∃ P : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f ∧ aux_sym_3096.aux_sym_4958 P N (4 ^ N)
section
variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
def aux_sym_3505 (N : ℕ) (x : ι → K) : Set (MvPolynomial ι ℚ) := {f | aux_sym_6415 N f ∧ aeval x f = 0}
def aux_sym_3308 (y v : ι → K) (f : MvPolynomial ι ℚ) : K := ∑ l, v l * aeval y (pderiv l f)
def aux_sym_6951 (𝓡 : Set (MvPolynomial ι ℚ)) (c : Finset ι) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | (∀ i ∈ c, v i = 0) ∧ ∀ f ∈ 𝓡, aux_sym_3308 y v f = 0}
  add_mem' a b := ⟨fun i h => by rw [Pi.add_apply, a.1 i h, b.1 i h, add_zero], fun f h => by
    rw [← add_zero (0 : K)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a.2 f h) (b.2 f h))
    simp only [aux_sym_3308, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun f _ => by simp [aux_sym_3308]⟩
  smul_mem' r v a := ⟨fun i h => by rw [Pi.smul_apply, a.1 i h, smul_zero], fun f h => by
    rw [← mul_zero r, ← a.2 f h]
    simp only [aux_sym_3308, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
abbrev AuxNs915 (N : ℕ) (x : ι → K) (c : Finset ι) : Submodule K (ι → K) := aux_sym_6951 (aux_sym_3505 N x) c x
structure aux_sym_6412 (x : ι → K) (c b : Finset ι) (σ Z : ℕ) (I : Finset ι) (p : ι → MvPolynomial (Option I) ℤ) : Prop where
  ind : aux_sym_3096.Indep (fun i : I => x i) Z
  sz : ∀ j, aux_sym_3096.aux_sym_4958 (p j) σ (2 ^ σ)
  root : ∀ j, aeval (fun o : Option I => o.elim (x j) fun i => x i) (p j) = 0 ∧
    aeval (fun o : Option I => o.elim (x j) fun i => x i) (pderiv none (p j)) ≠ 0
  bas : ∀ i : I, p i = X none - X (some i)
  flag : ∀ j (i : I), (j ∈ c ∧ i.1 ∉ c) ∨ (j ∈ b ∧ i.1 ∉ b) → pderiv (some i) (p j) = 0
end
section
variable {ι : Type} [Fintype ι] {k : AuxStruct297}
def aux_sym_135 (x : ι → k) : ι → ℂ := fun i => x i
def complexAnalyticDerivDef_13 (N : ℕ) (x : ι → k) (c : Finset ι) (v : ι → k) : Prop := ∃ y : ℂ → ι → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = aux_sym_135 x ∧
  HasDerivAt y (aux_sym_135 v) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i ∈ c, y s i = x i) ∧ ∀ f ∈ aux_sym_3505 N x, aeval (y s) f = 0
def mvpolyComplexNhdsDef (N : ℕ) (x : ι → k) (c : Finset ι) : Prop := (∀ v ∈ AuxNs915 N x c, complexAnalyticDerivDef_13 N x c v) ∧ ∃ 𝓕 : Filter (ι → ℂ),
  pure (aux_sym_135 x) ≤ 𝓕 ∧ 𝓕 ≤ 𝓝 (aux_sym_135 x) ∧ (∀ᶠ y in 𝓕, (∀ f ∈ aux_sym_3505 N x, aeval y f = 0) ∧
    Module.finrank k (AuxNs915 N x c) ≤ Module.finrank ℂ (aux_sym_6951 (aux_sym_3505 N x) c y)) ∧
  ∀ f : MvPolynomial ι ℚ, (∀ᶠ y in 𝓕, aeval y f = 0) → ∀ᶠ y in 𝓕, ∀ v ∈ aux_sym_6951 (aux_sym_3505 N x) c y, aux_sym_3308 y v f = 0
variable [NumberField k]
def aux_decl_381 (x : ι → k) (c : Finset ι) : ℝ := ∑ i ∈ c, aux_sym_9766 (x i)
def aux_sym_1965 (N : ℕ) (x : ι → k) (c : Finset ι) (aux_sym_8494 : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop :=
  ∀ (ν τ : Type) [Fintype ν] [Fintype τ] (ρ a n : ℕ) (m : ν → ι) (d : Fin ρ → ι → k) (aux_sym_6360 : ν → Bool) (t : τ → k) (y y' : k),
    0 < a → ρ = Module.finrank k (AuxNs915 N x c) → (∀ i, d i ∈ AuxNs915 N x c) → y' ≠ 0 →
    (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, aux_sym_6360 j = true → x (m j) ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ aux_sym_8494 O → v (x (m j)) = 1) ∧ ∀ E R, AuxNs4682 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
        aux_sym_10920 v (aux_sym_7274 aux_sym_6360 (x ∘ m) fun i j => d i (m j)) (aux_sym_9956 v aux_sym_6360 (x ∘ m)) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) →
      aux_sym_9766 (y / y') ≤ a * Y + n * (ht t + 1)
structure AuxStruct77 (N : ℕ) (x : ι → k) (c : Finset ι) (aux_sym_8494 : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop where
  aux_sym_4101 : mvpolyComplexNhdsDef N x c
  fr : aux_sym_1965 N x c aux_sym_8494 Y
  zero : AuxNs915 N x c = ⊥ → ht x ≤ aux_sym_8248 5 N * Y
end
structure AuxNs3438 (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  aux_sym_8248 : ∀ X, aux_sym_8248 9 X ≤ G X
def numberFieldPlaceMvpolyDef_36 (G : ℕ → ℕ) : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Z : ℕ), aux_sym_6058 Z → Fintype.card (σ ⊕ ν) ≤ Z → (∀ i, aux_sym_3096.aux_sym_4958 (ρ i) Z (2 ^ Z)) →
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), auxDef_7023 ρ x v → aux_sym_3096.Indep (x ∘ .inl) (G Z) →
    ∀ (a : NumberField.InfinitePlace F → σ → (σ ⊕ ν) × Fin 3) (b : NumberField.FinitePlace F → σ → (σ ⊕ ν) × Fin 3),
      (∀ w, aux_sym_211 x v (a w) ≠ 0) → (∀ w, aux_sym_211 x v (b w) ≠ 0) →
      aux_sym_5526 (aux_sym_211 x v) (fun I s => aux_sym_4002 (x (I s).1) (I s).2) a b ≤ (∑ l, Height.logHeight₁ (x l)) / Z + Module.finrank ℚ F *
        (G Z * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

def auxDef_10362 : Prop := ∀ (σ : Type) (a b : ℕ) (f f' : MvPolynomial σ ℚ), (aux_sym_6415 a f → a ≤ b → aux_sym_6415 b f) ∧
  (aux_sym_6415 a f → aux_sym_6415 b f' → aux_sym_6415 (a + b) (f * f')) ∧ (aux_sym_6415 a f → aux_sym_6415 a f' → aux_sym_6415 (a + 1) (f + f') ∧ aux_sym_6415 (a + 1) (f - f')) ∧
  (∀ i, aux_sym_6415 1 (X i : MvPolynomial σ ℚ) ∧ (aux_sym_6415 a f → aux_sym_6415 (2 * a) (pderiv i f))) ∧
  (∀ n : ℤ, n.natAbs ≤ a → aux_sym_6415 a (n : MvPolynomial σ ℚ)) ∧ aux_sym_6415 1 (MvPolynomial.C 2⁻¹ : MvPolynomial σ ℚ) ∧
  (∀ (τ : Type) (e : σ → τ), aux_sym_6415 a f → aux_sym_6415 a (rename e f)) ∧
  (∀ (κ : Type) (t : Finset κ) (F : κ → MvPolynomial σ ℚ), (∀ i ∈ t, aux_sym_6415 a (F i)) → aux_sym_6415 (a + t.card) (∑ i ∈ t, F i) ∧
    aux_sym_6415 (a * t.card) (∏ i ∈ t, F i)) ∧
  ∀ P : MvPolynomial σ ℤ, aux_sym_3096.aux_sym_4958 P a (2 ^ a) → aux_sym_6415 a (MvPolynomial.map (Int.castRingHom ℚ) P)
def finsetCardSumDef_11 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (k : AuxStruct297) (x : ι → k) (x' : ι' → k) (c : Finset ι) (c' : Finset ι')
  (N N' : ℕ), (∀ v, complexAnalyticDerivDef_13 N x c v → v ∈ AuxNs915 N x c) ∧
  (∀ (κ : Type) [Fintype κ] (m : κ → ι) (n : κ → ℤ), ∑ i, (n i).natAbs < N → (∀ i, x (m i) ≠ 0) → ∏ i, x (m i) ^ n i = 1 →
    ∀ v ∈ AuxNs915 N x c, ∑ i, n i * ((x (m i))⁻¹ * v (m i)) = 0) ∧
  ∀ e : ι → ι', x' ∘ e = x → (∀ i ∈ c, e i ∈ c') → N ≤ N' → (∀ v ∈ AuxNs915 N' x' c', v ∘ e ∈ AuxNs915 N x c) ∧
    (∀ v, complexAnalyticDerivDef_13 N' x' c' v → complexAnalyticDerivDef_13 N x c (v ∘ e)) ∧ ∀ e' : ι → ι', x' ∘ e' ∈ AuxNs915 N x c → 2 * N + 1 + Fintype.card ι ≤ N' →
      ∀ v ∈ AuxNs915 N' x' c', v ∘ e = 0 → v ∘ e' ∈ AuxNs915 N x c
def auxDef_5346 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (x : ι → K) (c b : Finset ι) (f : ℕ → ℕ) (s : ℕ),
  aux_sym_6058 s → c ⊆ b → (∀ n, aux_sym_8248 3 n ≤ f n) → ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, aux_sym_6412 x c b (aux_sym_8248 1 (f^[i] s)) (f^[i + 1] s) I p
def auxDef_3883 : Prop := ∀ (ι : Type) [Fintype ι] (k : AuxStruct297) (x : ι → k) c b (σ Z : ℕ) I p, aux_sym_6058 σ → Fintype.card ι ≤ σ →
  aux_sym_8248 6 σ ≤ Z → aux_sym_6412 x c b σ Z I p → ∃ η : (I → ℂ) → ι → ℂ, AnalyticAt ℂ η (fun i => x i) ∧ η (fun i => x i) = aux_sym_135 x ∧
    ∀ᶠ t in 𝓝 fun i : I => (x i : ℂ), (∀ i : I, η t i = t i) ∧ ∀ f ∈ aux_sym_3505 σ x, aeval (η t) f = 0
def auxDef_6595 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : AuxStruct297) (x : ι → k) c b (σ Z : ℕ) I p, aux_sym_6058 σ →
  Fintype.card ι ≤ σ → aux_sym_8248 6 σ ≤ Z → aux_sym_6412 x c b σ Z I p → mvpolyComplexNhdsDef σ x c ∧ Module.finrank k (AuxNs915 σ x c) = (I \ c).card ∧
    (∀ v ∈ AuxNs915 σ x ∅, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ a ∈ I, ∃ v ∈ AuxNs915 σ x ∅, (∀ i ∈ I, v i = if i = a then 1 else 0) ∧
      (a ∉ c → ∀ i ∈ c, v i = 0) ∧ (a ∉ b → ∀ i ∈ b, v i = 0)
def numberFieldCardDef_7 : Prop := ∀ (ι : Type) [Fintype ι] (k : AuxStruct297) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p, aux_sym_6058 σ →
  Fintype.card ι ≤ σ → aux_sym_6412 x c b σ Z I p → ht x ≤ aux_sym_8248 4 σ * (aux_decl_381 x I + 1)
def numberFieldFinrankDef_81 : Prop := ∀ G, AuxNs3438 G → numberFieldPlaceMvpolyDef_36 G → ∀ (ι : Type) [Fintype ι] (k : AuxStruct297) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p aux_sym_8494
  (t : ℝ), aux_sym_6058 σ → 2 * Fintype.card ι ≤ σ → σ ≤ Z → aux_sym_6412 x c b σ (G Z) I p → aux_sym_7418 k aux_sym_8494 t →
    aux_sym_1965 σ x c aux_sym_8494 (2 * ht x / Z + G Z * (finrankLogDef_3 k + Module.finrank ℚ k) + t + 2 * aux_decl_381 x c + σ)
def cardDef_116 : Prop := ∀ G, AuxNs3438 G → numberFieldPlaceMvpolyDef_36 G → ∀ (ι : Type) [Fintype ι] (k : AuxStruct297) [NumberField k] (x : ι → k) (c b : Finset ι)
  (s n K : ℕ) aux_sym_8494 (t h : ℝ), aux_sym_6058 s → Fintype.card ι ≤ n → n ≤ s → c ⊆ b → aux_sym_7418 k aux_sym_8494 t → aux_decl_381 x b ≤ h + aux_decl_381 x c →
  (∀ v ∈ AuxNs915 s x c, (∀ i ∈ b, v i = 0) → v = 0) →
  (∀ σ (Y : ℝ), s ≤ σ → aux_decl_381 x c + (finrankLogDef_3 k + t + Module.finrank ℚ k) ≤ Y → AuxStruct77 σ x c aux_sym_8494 Y → h ≤ G^[K] σ * Y) →
    h ≤ G^[(K + 7) * (2 ^ n + 1)] s * (aux_decl_381 x c + (finrankLogDef_3 k + t + Module.finrank ℚ k))
def auxDef_9620 : Prop := ∀ (ι ι' ν : Type) [Fintype ι] [Fintype ι'] [Fintype ν] (k : AuxStruct297) (x : ι → k) (x' : ι' → k) (c : Finset ι)
  (c' : Finset ι') (N N' : ℕ) (e e' : ι → ι') (m : ν → ι') (𝒟 : ν → MvPolynomial ν ℚ), mvpolyComplexNhdsDef N' x' c' → x' ∘ e = x →
  (∀ i ∈ c, e i ∈ c') → x' ∘ e' ∈ AuxNs915 N x c → 2 * N + 2 + Fintype.card ι ≤ N' → (∀ v ∈ AuxNs915 N' x' c', v ∘ e = 0 → v = 0) →
  Module.finrank k (AuxNs915 N x c) ≤ Module.finrank k (AuxNs915 N' x' c') →
  (∀ j, (m j ∈ c' ∧ 𝒟 j = 0) ∨ ∃ i, m j = e i ∧ aux_sym_6415 N (𝒟 j) ∧ x' (e' i) = aeval (x' ∘ m) (𝒟 j)) →
  ∀ z : ℂ → ν → ℂ, z 0 = aux_sym_135 (x' ∘ m) → (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt z (fun j => aeval (z s) (𝒟 j)) s) →
    ∀ f ∈ aux_sym_3505 N (x' ∘ m), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (z s) f = 0
def cardAevalDef_2 : Prop := ∀ (σ k : Type) [Fintype σ] [Field k] [CharZero k] (v : AbsoluteValue k ℝ) (E : ℝ) (N : ℕ) (x : σ → k) f,
  aux_sym_6058 N → Fintype.card σ ≤ N → aux_sym_6415 N f → AuxNs4682 v E → v 2⁻¹ ≤ E → (∀ i, v (x i) ≤ E) → v (aeval x f) ≤ E ^ aux_sym_8248 3 N
def auxDef_7142 : Prop := ∀ (F : Type) [Field F] (S : Set F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ S) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ S) ∨ ∃ (Y : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * Y = 1 ∧ ∀ b j, (Matrix.of Ω * Y) b j ∈ S

def auxDef_6556 : Prop := ∀ g M R, 4 ∣ M → 0 < M → aux_sym_6058 R → g ≤ R → M ≤ R → ∀ (Z : Set (aux_sym_6119 g M)) (c₀ : aux_sym_6119 g M),
  ∃ (𝒟 : aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_6119 g M → aux_sym_8800 g M) (W : aux_sym_6119 g M → aux_sym_8800 g M), (∀ c, aux_sym_6415 (aux_sym_8248 5 R) (W c) ∧ ∀ a b, aux_sym_6415 (aux_sym_8248 5 R) (𝒟 c a b)) ∧
    ∀ τ ∈ aux_sym_5808 g, {c | aux_sym_9136 M τ c = 0} = Z → c₀ ∉ Z → aux_sym_7179 τ c₀ 𝒟 W
def complexSumDef_58 : Prop := ∀ g M R, 4 ∣ M → 0 < M → aux_sym_6058 R → g ≤ R → M ≤ R → ∀ τ ∈ aux_sym_5808 g, ∀ (k : AuxStruct297) (c₀ c₁ : aux_sym_6119 g M)
  (z : Fin g → ℂ) (u x : aux_sym_6119 g M → k) (v : AbsoluteValue k ℝ) (E : ℝ), aux_sym_7288.aux_sym_9820 M ∈ k → aux_sym_9136 M τ c₀ ≠ 0 → aux_sym_3795 M τ c₁ z ≠ 0 →
  AuxNs4682 v E → v 2⁻¹ ≤ E → (∀ c, (u c : ℂ) = aux_sym_177 M c₀ τ c ∧ (x c : ℂ) = aux_sym_3795 M τ c z / aux_sym_3795 M τ c₁ z ∧ v (x c) ≤ 1 ∧
    v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) → ∃ A : aux_sym_6119 g M → aux_sym_6119 g M → k, (∀ b c, v (A b c) ≤ E ^ aux_sym_8248 5 R) ∧
      ∀ w b, aux_decl_452 M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * aux_decl_452 M τ c₁ z w c
def auxDef_1285 : Prop := ∀ g M, AuxNs34 7 g M → ∀ r R, aux_sym_9622 g r M R → ∀ T ∈ aux_sym_10858 g r, ∀ (c₀ : aux_sym_6554 r → aux_sym_6119 g M) (k : AuxStruct297)
  (x v : Option (aux_sym_3063 g r M) → k) (c : Finset (Option (aux_sym_3063 g r M))), (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) → (x none : ℂ) = aux_sym_7288.aux_sym_9820 M →
  (∀ p, (x (some p) : ℂ) = aux_sym_2832.co M T p / aux_sym_2832.co M T (p.1, c₀ p.1)) → none ∈ c → (∀ a, some (none, a) ∈ c) →
  complexAnalyticDerivDef_13 (E 10 R) x c v → ∃ Δ : aux_sym_3628 (g + r), Δ.IsSymm ∧ aux_sym_358 Δ = 0 ∧
    ∀ p, (v (some p) : ℂ) = aux_decl_452 M (aux_sym_358 T) (c₀ p.1) (aux_sym_2814 T p.1) (aux_sym_2814 Δ p.1) p.2
def finsetDef_93 : Prop := ∀ r R (𝔲 : aux_sym_2832.Sub r) (s : Finset (aux_sym_7288.aux_sym_9930 r)), aux_sym_6058 R → r ≤ R → AuxNs4273 𝔲 R →
  Function.Bijective (fun (S : 𝔲) (m : s) => aux_sym_7288.aux_sym_7848 S.1 m.1) → ∃ (n : ℤ) (e : aux_sym_7288.aux_sym_9930 r → aux_sym_6554 r → ℤ), n ≠ 0 ∧ n.natAbs ≤ aux_sym_8248 5 R ∧
    (∀ μ, aux_sym_8204 𝔲 (e μ) ∧ (∀ o, (e μ o).natAbs ≤ aux_sym_8248 5 R) ∧ ∀ μ' ∉ s, e μ (some μ') = if μ' = μ then n else 0) ∧
    ∀ χ, aux_sym_8204 𝔲 χ → (∀ μ ∉ s, χ (some μ) = 0) → χ = 0
def mvpolyComplexEventuallyDef_3 : Prop := ∀ g r M (𝔲 : aux_sym_2832.Sub r) (D : AuxNs462 g r M 𝔲) R, aux_sym_6058 R → AuxNs2627 D R → ∀ μ (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ))
  (c₀ : aux_sym_6554 r → aux_sym_6119 g M), AuxNs2430 R 𝒢 → ∃ e : Fin D.n → aux_sym_6554 r → ℤ, (∀ i, aux_sym_8204 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a, (∀ o, aux_sym_2832.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : aux_sym_3628 (g + r)) (S : aux_sym_3628 r),
      Δ.IsSymm → aux_sym_358 Δ = 0 → S.IsSymm → complexDistDef_24 𝔲 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) T →
      (∀ f ∈ aux_sym_3505 (aux_sym_8248 2 R) (Sum.elim a (aux_sym_10007 c₀ e T)), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (aux_sym_10007 c₀ e (aux_sym_8474 T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → aux_sym_6554 r → ℤ), (∀ χ, aux_sym_8204 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_10007 c₀ e' (aux_sym_8474 T Δ S s) j = aux_sym_10007 c₀ e' T j
def numberFieldFinrankComplexDef_5 : Prop := ∀ g M, AuxNs34 7 g M → ∀ R, aux_sym_9622 g 0 M R → ∀ τ ∈ aux_sym_5808 g, ∀ (k : AuxStruct297) [NumberField k] (y : aux_sym_6119 g M × aux_sym_6119 g M → k),
  aux_sym_7288.aux_sym_9820 M ∈ k → (∀ c, (y c : ℂ) = aux_sym_638 (aux_sym_9136 M τ) c) → ht y ≤ E 20 R * (finrankLogDef_3 k + Module.finrank ℚ k)
def auxDef_10987 : Prop := auxDef_9514 7 fun g r M 𝔲 D _ => ∀ T ∈ aux_sym_10858 g r, ∀ (k : AuxStruct297) (e : aux_sym_3063 g r M → ℤ), aux_sym_7288.aux_sym_9820 M ∈ k →
  (∀ i, aux_sym_638 (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (aux_sym_7288.aux_sym_7848 S) = 0) → ∏ j, aux_sym_2832.co M T j ^ e j ∈ k

end AuxNs893.H
