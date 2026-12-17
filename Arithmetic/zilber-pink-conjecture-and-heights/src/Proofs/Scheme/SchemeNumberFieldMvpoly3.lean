import Proofs.Finset.ExpFinsetCardEq2
import Proofs.MvPolynomial.MvpolySubfieldComplexDefs
import Proofs.Scheme.SchemeDerivationMvpoly
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs2

set_option autoImplicit false
noncomputable section
namespace AuxNs893
open aux_sym_9078 aux_sym_2832 Matrix Complex MvPolynomial
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht finrankLogDef_3 aux_sym_7418 complexDef_221 aux_sym_638 aux_sym_7939 AuxStruct196 complexDistDef_24 AuxNs104 auxDef_11161 auxDef_12950 aux_sym_9860 aux_sym_3795)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def AuxNs34 (k g M : ℕ) : Prop := 0 < M ∧ (E k (g + 65536)).factorial ∣ M
structure MvpolyComplexNormStruct (g M b : ℕ) : Prop where
  pure : aux_sym_3620.AuxNs3916 g M b ∧ aux_sym_3620.AuxNs4246 g M b
  good : aux_sym_2832.aux_sym_8606 g M (1 / N.aux_sym_27 g) (aux_sym_1465 g M)
  low : ∀ τ : aux_sym_3628 g, AuxNs143 (1 / N.aux_sym_27 g) τ → ∀ y, Real.exp (-(b * (1 + sumDef_219 τ))) ≤ ‖aux_sym_347 M τ y‖ ∧ ‖aux_sym_347 M τ y‖ ≤ b
  rel : ∀ (f : Option (aux_sym_5475.aux_sym_6959 g) → aux_sym_6119 g M) (c : Fin (g + 2) → aux_sym_6119 g M), ∃ P : MvPolynomial (Option (aux_sym_5475.aux_sym_6959 g) ⊕ Fin (g + 2)) ℤ,
    P ≠ 0 ∧ aux_sym_3096.aux_sym_4958 P b (2 ^ b) ∧ ∀ τ ∈ aux_sym_5808 g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
      aeval (Sum.elim (fun i => s * aux_sym_9136 M τ (f i)) fun j => s' * aux_sym_3795 M τ (c j) z) P = 0
def auxDef_9242 : Prop := ∀ g M, AuxNs34 6 g M → MvpolyComplexNormStruct g M (E 95 M)
def aux_sym_9622 (g r M R : ℕ) : Prop := E 95 M ≤ R ∧ g + r ≤ R
def AuxNs2627 {M : ℕ} {𝔲 : Sub r} (D : AuxNs462 g r M 𝔲) (R : ℕ) : Prop :=
  aux_sym_9622 g r M R ∧ D.n ≤ R ∧ (∀ i, (D.α i).degree ≤ R) ∧ AuxNs4273 𝔲 R
def auxDef_9514 (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), AuxNs462 g r M 𝔲 → ℕ → Prop) : Prop :=
  ∀ g M, AuxNs34 k g M → ∀ r 𝔲 D R, AuxNs2627 D R → P g r M 𝔲 D R

def aux_sym_6599 {ι : Type} [Fintype ι] (x : ι → ℂ) (d : ℕ) (t : ℝ) : Prop := ∃ (k : AuxStruct297) (_ : NumberField k) (y : ι → k),
  Module.finrank ℚ k ≤ d ∧ (∀ i, (y i : ℂ) = x i) ∧ ht y ≤ t
def AuxNs2430 {μ κ : Type} (R : ℕ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) : Prop :=
  ∀ F ∈ 𝒢, aux_sym_3096.aux_sym_4958 F R (2 ^ R) ∧ ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k
def AuxNs473 {A μ κ : Type} (X : Set A) (θ : A → κ → ℂ) (𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)) (a : μ → ℂ) : Set A :=
  {p ∈ X | ∀ F ∈ 𝒢, aeval (Sum.elim a (θ p)) F = 0}
def AuxNs6861 {A κ : Type} (θ : A → κ → ℂ) (w ω : ℕ) (W : Set A) : Prop := ∀ c : Fin (w + 2) → κ,
  ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ aux_sym_3620.AuxNs781 Set.univ ω P ∧ ∀ p ∈ W, eval (θ p ∘ c) P = 0

def auxDef_9977 {σ : Type} (R : ℕ) (S : σ → ℂ) (q : Ideal (MvPolynomial σ ℂ)) : Prop := q.IsPrime ∧ (∀ P ∈ q, eval S P = 0) ∧
  ∀ f : MvPolynomial σ ℤ, aux_sym_3096.aux_sym_4958 f R (2 ^ R) → aeval S f = 0 → map (Int.castRingHom ℂ) f ∈ q
def AuxNs4987 : Prop := ∀ (α β : Type) [Fintype α] [Fintype β] (R : ℕ), aux_sym_6058 R → Fintype.card α ≤ R → Fintype.card β ≤ R →
  ∀ (a : α → ℂ) (b : β → ℂ) q', auxDef_9977 (E 2 R) a q' → ∃ q, auxDef_9977 R (Sum.elim a b) q ∧ ∀ P, rename Sum.inl P ∈ q ↔ P ∈ q'
def auxDef_388 : Prop := ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (R : ℕ), aux_sym_6058 R → Fintype.card α ≤ R →
  Fintype.card β ≤ R → Fintype.card γ ≤ R → ∀ (a : α → ℂ) (b : β → ℂ) (e : γ → β) d (H : ℝ), aux_sym_6599 a d H →
  (∀ q, auxDef_9977 R (Sum.elim a b) q → (∀ i, X (.inl i) - C (a i) ∈ q) → ∀ j, X (.inr (e j)) - C (b (e j)) ∈ q) →
    aux_sym_6599 (Sum.elim a (b ∘ e)) (E 4 R * d) (E 4 R * (H + 1))
def mvpolyComplexFinsetDef_9 : Prop := ∀ g M, AuxNs34 6 g M → ∀ r R, aux_sym_9622 g r M R → ∀ c₀ : aux_sym_3063 g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (aux_sym_3063 g r M)) ℤ),
  (∀ f ∈ 𝓔, aux_sym_3096.aux_sym_4958 f (E 9 R) (2 ^ E 9 R) ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.co M T c₀ ≠ 0 →
    aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) (F.aux_sym_138 (aux_sym_2832.co M) c₀ T)) f = 0) ∧
  ∀ x : aux_sym_3063 g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (aux_sym_3063 g r M) => o.elim (aux_sym_7288.aux_sym_9820 M) x) f = 0) → aux_sym_10349 (aux_sym_1465 g M) x →
    ∃ T ∈ aux_sym_10858 g r, aux_sym_2832.co M T c₀ ≠ 0 ∧ F.aux_sym_138 (aux_sym_2832.co M) c₀ T = x

def auxDef_5027 (T : aux_sym_3628 (g + r)) : Prop := T ∈ aux_sym_10858 g r ∧ N.matrixDef_295 (aux_sym_358 T) ∧ (∀ i j, |aux_sym_4028 T i j| ≤ 1) ∧ ∀ i j, |(aux_sym_9323 T i j).re| ≤ 1
def aux_sym_7087 (b : ℕ) (T : aux_sym_3628 (g + r)) : Prop := T ∈ aux_sym_10858 g r ∧ ∃ T₀, auxDef_5027 T₀ ∧ ∀ i j, ‖T i j - T₀ i j‖ ≤ 1 / b
def mvpolyComplexDistDef_10 : Prop := ∀ g M, AuxNs34 6 g M → ∀ r R, aux_sym_9622 g r M R → ∀ (δ e : ℕ) (ι L β : Type) [Fintype ι] (Y : ℝ)
  (S : Finset (aux_sym_3628 (g + r))) (v : aux_sym_3628 (g + r) → ι → ℤ) (f : β → MvPolynomial (aux_sym_3063 g r M) ℂ)
  (Q : L → MvPolynomial (ι ⊕ AuxNs119 (g + r)) ℂ), 0 < e → 1 ≤ Y → (∀ k, aux_sym_3620.AuxNs781 Set.univ δ (f k)) →
  (∀ l, (Q l).totalDegree ≤ δ) → (∀ p ∈ S, aux_sym_7087 R p ∧ (∀ k, eval (aux_sym_2832.co M p) (f k) = 0) ∧
    (∀ l, eval (Sum.elim (fun i => (v p i : ℂ)) (aux_sym_261 p)) (Q l) = 0) ∧ ∀ i, |(v p i : ℝ)| ≤ Y) →
  aux_sym_8248 (Fintype.card ι + 40) (δ + e + Fintype.card ι + E 9 R) * Y ^ (1 / (e : ℝ)) < S.card →
  ∃ p ∈ S, ∃ p' ∈ S, ∃ (T : ℂ → aux_sym_3628 (g + r)) (d : ℂ → ι → ℂ), complexDistDef_15 T ∧ aux_sym_8435 d ∧ T 0 = p ∧
    (d 0 = fun i => (v p' i : ℂ)) ∧ mvpolyComplexDistDef_12 1 d ∧ (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (∀ k, eval (aux_sym_2832.co M (T t)) (f k) = 0) ∧ ∀ l, eval (Sum.elim (d t) (aux_sym_261 (T t))) (Q l) = 0

def finsetCardDef_3 : Prop := auxDef_9514 7 fun g r _ _ D R => ∀ (g₁ r₁ e : ℕ) V, g₁ ≤ g → r₁ ≤ r → 0 < e → e ≤ R →
  aux_sym_3620.AuxNs6792 (aux_sym_10858 g r) D.θ Set.univ R V → ∀ s ∈ aux_sym_10858 g₁ r₁, ∀ (k N : ℕ) (S : Finset (aux_sym_3628 (g + r))), 1 ≤ N →
    (∀ p ∈ S, p ∈ V ∧ F.dim (aux_sym_10858 g r) D.aux_sym_4243 (D.aux_sym_251 p) = k ∧ ∃ 𝔥, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 s p) ∧ aux_sym_1601 𝔥 N ∧
      ∀ T ∈ aux_sym_10858 g r, aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 s T) → T ∈ D.aux_sym_251 p) →
    (∀ p ∈ S, ∀ q ∈ S, aux_sym_5591 (D.θ p) (D.θ q) → p = q) → E 30 R * (N : ℝ) ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, D.AuxNs156 V p
def auxDef_2190 : Prop := auxDef_9514 7 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), AuxNs2430 R 𝒢 →
  ∀ (k k₁ : AuxStruct297) [NumberField k] [NumberField k₁] (a : Fin μ → k), ∀ T ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 fun i => (a i : ℂ),
    ∀ y (t : ℝ), aux_sym_7288.aux_sym_9820 M ∈ k → (∀ i, aux_sym_638 (D.θ T) i ∈ k) → aux_sym_7939 M T k₁ y → AuxStruct196 M 𝔲 T →
      complexDistDef_24 𝔲 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 fun i => (a i : ℂ)) T → aux_sym_7418 k (AuxNs104 M 𝔲 T) t →
      ht y ≤ E 30 R * (finrankLogDef_3 k + t + Module.finrank ℚ k + ht a)
def auxDef_4151 : Prop := ∀ g M, AuxNs34 8 g M → ∀ r R, aux_sym_9622 g r M R → ∃ c ≤ E 130 R, ∀ A : ℝ, 2 ≤ A → ∀ R' : ℕ, R ≤ R' → A ≤ R' →
  ∀ (𝔲 : Sub r) (T T' : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y y', aux_sym_9860 𝔲 → aux_sym_7939 M T k y → aux_sym_7939 M T' k y' →
    (aux_sym_7418 k (complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T'))) (ht y / A + A ^ c) ∨ auxDef_11161 𝔲 (A ^ c) T T') ∧
    (aux_sym_7418 k (fun O => complexDef_221 (aux_sym_638 (aux_sym_2832.co M T)) (aux_sym_638 (aux_sym_2832.co M T')) O ∧
      (T' ∉ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T) ∨ AuxNs104 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ auxDef_12950 𝔲 (E 170 R') T')
def auxDef_1879 : Prop := ∀ g M, AuxNs34 7 g M → ∀ r R, aux_sym_9622 g r M R → ∀ (T : aux_sym_3628 (g + r)) (k : AuxStruct297) [NumberField k] y, aux_sym_7939 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), aux_sym_2832.aux_sym_7570 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ aux_sym_2832.aux_decl_364 T) ∧ aux_sym_1601 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ E 40 R
def auxDef_7592 : Prop := auxDef_9514 7 fun g r _ _ D R => ∀ p ∈ aux_sym_10858 g r, ∀ d (t : ℝ), aux_sym_6599 (aux_sym_638 (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ E 45 R ∧ D.AuxStruct232 (D.aux_sym_251 p) N
def auxDef_10423 : Prop := auxDef_9514 8 fun g r M 𝔲 D R => ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), AuxNs2430 R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a, aux_sym_6599 a d H → aux_sym_6599 (Sum.elim a (aux_sym_638 (D.θ p))) d t →
    ¬ D.AuxNs156 (AuxNs473 (aux_sym_10858 g r) D.θ 𝒢 a) p → aux_sym_6599 (Sum.elim a (aux_sym_638 (D.θ p))) d ((d + H + 2) ^ E 350 R) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : aux_sym_3628 (g + r)) (𝔫 : Lie (g + r)), (∀ i, σ (a i) = a i) ∧ σ (aux_sym_9820 M) = aux_sym_9820 M ∧
        F.AuxNs39 (aux_sym_10858 g r) D.θ σ p p' ∧ aux_sym_2832.aux_sym_5787 𝔫 p' ∧ aux_decl_215 g 𝔲 ≤ 𝔫 ∧ aux_sym_2832.aux_sym_179 𝔫 p' ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 p') p' ∧
        Module.finrank ℚ 𝔲 < aux_sym_2832.aux_sym_5355 𝔫 p' ∧ aux_sym_1601 𝔫 (E 350 R)
def auxDef_13760 : Prop := finsetCardDef_3 → auxDef_2190 → auxDef_4151 → auxDef_10423
def auxDef_2530 : Prop := ∀ g M, AuxNs34 6 g M → ∀ r R, aux_sym_9622 g r M R → ∀ (𝔲 : Sub r) (𝔫 : Lie (g + r)) T, aux_sym_2832.aux_sym_5787 𝔫 T → aux_decl_215 g 𝔲 ≤ 𝔫 → aux_sym_1601 𝔫 R →
  ∃ (𝔮 𝔟 h_step_15204 : Lie (g + r)) (aux_sym_2540 : Sub r) (D₁ : AuxNs462 g r M aux_sym_2540) (γ : aux_sym_5458 (g + r)), aux_sym_2832.aux_sym_7570 𝔮 T ∧ aux_decl_215 g 𝔲 ≤ 𝔟 ∧
    aux_sym_2832.aux_sym_179 𝔟 T = aux_sym_2832.aux_sym_179 𝔫 T ∧ AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 ∧ AuxNs2627 D₁ (E 20 R) ∧ AuxNs3229 γ ∧
    ∀ 𝔩 ∈ ({𝔮, 𝔟, h_step_15204} : Set (Lie (g + r))), ∃ h_step_24355, aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355 ∧ AuxNs4273 h_step_24355.toSubmodule (E 20 R)

def auxDef_13382 : Prop := auxDef_9514 7 fun g r _ _ D R => ∀ N, {S | D.aux_sym_1043 S ∧ D.AuxStruct232 S N}.ncard ≤ (N + 2) ^ E 30 R ∧
  ∀ S, D.aux_sym_1043 S → D.AuxStruct232 S N → AuxNs6861 D.θ (F.dim (aux_sym_10858 g r) D.aux_sym_4243 S) ((N + 2) ^ E 30 R) S
def mvpolyComplexDef_21 : Prop := ∀ g M, AuxNs34 8 g M → ∀ r R, aux_sym_9622 g r M R → ∀ (𝔥 : Lie (g + r)) T, aux_sym_2832.aux_sym_7570 𝔥 T → aux_sym_1601 𝔥 R →
  ∃ μ ≤ E 180 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ aux_sym_3063 g r M) ℤ)), AuxNs2430 (E 180 R) 𝒢 ∧
    aux_sym_6599 ρ (E 180 R) (E 180 R) ∧ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_2832.aux_sym_179 𝔥 T) = AuxNs473 (aux_sym_10858 g r) (aux_sym_2832.co M) 𝒢 ρ
def mvpolyComplexAevalDef_10 : Prop := ∀ g M, AuxNs34 9 g M → ∀ r R, aux_sym_9622 g r M R → ∀ (𝔮 𝔟 h_step_15204 : Lie (g + r)) aux_sym_2540 (γ : aux_sym_5458 (g + r)) a,
  AuxNs386 𝔮 𝔟 h_step_15204 aux_sym_2540 → aux_sym_2832.aux_sym_7570 𝔮 a → AuxNs3229 γ →
  (∀ 𝔩 ∈ ({𝔮, 𝔟, h_step_15204} : Set (Lie (g + r))), ∃ h_step_24355, aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355 ∧ AuxNs4273 h_step_24355.toSubmodule R) →
  ∃ μ ≤ E 190 R, ∃ (ρ : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ aux_sym_3063 g r M × aux_sym_3063 g r M) ℤ)), AuxNs2430 (E 190 R) 𝒢 ∧
    aux_sym_6599 ρ (E 190 R) (E 190 R) ∧ ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r,
      (∀ F ∈ 𝒢, aeval (Sum.elim ρ fun k : aux_sym_3063 g r M × aux_sym_3063 g r M => aux_sym_2832.co M p k.1 * aux_sym_2832.co M p' k.2) F = 0) ↔ ∃ δ ∈ aux_sym_5353 g r M, ∃ δ' ∈ aux_sym_5353 g r M,
        aux_sym_2832.aux_sym_7570 𝔮 (aux_sym_47 δ.1 p) ∧ aux_sym_2832.aux_sym_7570 h_step_15204 (aux_sym_47 δ'.1 p') ∧ aux_sym_47 δ'.1 p' ∈ aux_sym_2832.aux_sym_179 𝔟 (aux_sym_47 δ.1 p)

section
variable {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (aux_sym_1043 : Set A → Prop) (sp : A → Set A) (AuxStruct232 : Set A → ℕ → Prop)
def auxDef_2943 (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), AuxNs2430 R 𝒢 → ∀ a d (H : ℝ), aux_sym_6599 a d H →
  ∀ p ∈ AuxNs473 X θ 𝒢 a, (∀ i, IsAlgebraic ℚ (aux_sym_638 (θ p) i)) → ¬ F.AuxNs156 X θ sp (AuxNs473 X θ 𝒢 a) p →
    ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ c ∧ AuxStruct232 (sp p) N
def mvpolyDef_28 (R c : ℕ) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), AuxNs2430 R 𝒢 → ∀ a d (H : ℝ), aux_sym_6599 a d H →
  ∃ ω : ℕ, (ω : ℝ) ≤ (d + H + 2) ^ c ∧ {W | F.auxDef_1201 X (F.aux_sym_4243 θ) aux_sym_1043 (AuxNs473 X θ 𝒢 a) W}.Finite ∧
    {W | F.auxDef_1201 X (F.aux_sym_4243 θ) aux_sym_1043 (AuxNs473 X θ 𝒢 a) W}.ncard ≤ ω ∧ ∀ W, F.auxDef_1201 X (F.aux_sym_4243 θ) aux_sym_1043 (AuxNs473 X θ 𝒢 a) W →
      AuxNs6861 θ (F.dim X (F.aux_sym_4243 θ) W) ω W ∧ ∃ S, IsLeast {S | aux_sym_1043 S ∧ W ⊆ S} S ∧ AuxStruct232 S ω
end
def auxDef_12190 : Prop := auxDef_9514 9 fun g r _ _ D R => auxDef_2943 (aux_sym_10858 g r) D.θ D.aux_sym_251 D.AuxStruct232 R (E (600 * ((g + r) ^ 2 + 2)) R)
def auxDef_5764 : Prop := AuxNs4987 → auxDef_388 → mvpolyComplexFinsetDef_9 → finsetCardDef_3 → auxDef_7592 → auxDef_10423 → auxDef_2530 → mvpolyComplexAevalDef_10 → auxDef_12190
def auxDef_12427 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ (R c : ℕ), F.AuxNs400 X θ 𝒯 →
  F.Spec X θ aux_sym_1043 sp AuxStruct232 ζ → aux_sym_6058 R → Fintype.card κ ≤ R → R ≤ c → AuxStruct232 X c → (∀ S, aux_sym_1043 S → ∃ N, AuxStruct232 S N) →
  (∀ S N N', N ≤ N' → AuxStruct232 S N → AuxStruct232 S N') → (∀ N, {S | aux_sym_1043 S ∧ AuxStruct232 S N}.ncard ≤ (N + 2) ^ c ∧
    ∀ S, aux_sym_1043 S → AuxStruct232 S N → AuxNs6861 θ (F.dim X (F.aux_sym_4243 θ) S) ((N + 2) ^ c) S) →
  auxDef_2943 X θ sp AuxStruct232 (E 1 R) c → mvpolyDef_28 X θ aux_sym_1043 AuxStruct232 R (E 3 c)
def auxDef_2178 : Prop := auxDef_9514 9 fun g r _ _ D R => mvpolyDef_28 (aux_sym_10858 g r) D.θ D.aux_sym_1043 D.AuxStruct232 R (E (600 * ((g + r) ^ 2 + 3)) R)

end AuxNs893
