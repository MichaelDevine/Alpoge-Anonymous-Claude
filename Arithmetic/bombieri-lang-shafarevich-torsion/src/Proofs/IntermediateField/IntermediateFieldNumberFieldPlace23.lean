import Proofs.NumberField.NumberFieldFinrank7
import Proofs.General.AuxLemmas128
import Proofs.NumberField.NumberFieldMvpolyFinrankNonempty
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation3
import Proofs.NumberField.NumberFieldMvpolyMatrix68
set_option autoImplicit false

namespace AuxNs6005
open MvPolynomial IntermediateField aux_sym_10583 AuxNs Matrix AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 NumberField
open Fintype (card)
open Module (finrank)
noncomputable section
def W (g : ℕ) : ℕ := aux_sym_8248 (T 9 g) 1

section
variable (k : Type) {L τ κ : Type} [Field k] [Field L] [Algebra k L] (g : ℕ)
def aux_sym_3344 (y : τ → L) (a : L) : Prop := ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
def auxDef_9635 (w : κ → L) (a : L) : Prop := ∃ p q : MvPolynomial κ k, p.totalDegree ≤ g ∧ q.totalDegree ≤ g ∧ aeval w q ≠ 0 ∧
  aeval w q * a = aeval w p
def aux_sym_9203 [Fintype τ] [Fintype κ] (y : τ → L) (w : κ → L) : Prop := AlgebraicIndependent k y ∧ card τ + card κ ≤ g ∧ ∀ l, aux_sym_3344 k g y (w l)
end
def auxDef_8161 (P : ∀ (k L τ κ : Type) [Field k] [Field L] [Algebra k L] [Fintype κ], ℕ → (τ → L) → (κ → L) → Prop) : Prop :=
  ∀ (k L τ κ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [Fintype κ] g y w, aux_sym_9203 k g y w → P k L τ κ g y w
def auxDef_9491 : Prop := auxDef_8161 fun k L _ κ _ _ _ _ g y w => (∀ (P : Polynomial (MvPolynomial κ k)) (a : L), P.natDegree ≤ g →
  (∀ i, (P.coeff i).totalDegree ≤ g) → P.map (aeval w).toRingHom ≠ 0 → P.eval₂ (aeval w).toRingHom a = 0 → aux_sym_3344 k (T 8 g) y a) ∧
  (¬ AlgebraicIndependent k w → ∃ P : MvPolynomial κ k, P ≠ 0 ∧ P.totalDegree ≤ T 8 g ∧ aeval w P = 0)
def AuxNs4361 : Prop := auxDef_8161 fun k _ _ κ _ _ _ _ g _ w => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (z : κ → Ω),
  (∀ P ∈ aux_sym_407 k w, P.totalDegree ≤ T 20 g → aeval z P = 0) → aux_sym_407 k w ≤ aux_sym_407 k z
def auxDef_4396 : Prop := auxDef_8161 fun k L _ κ _ _ _ _ g _ w => ∀ S : Finset κ, (∀ O : ValuationSubring L, Over k O → (∀ l, w l ∈ O) →
  ∃ l ∈ S, O.valuation (w l) = 1) → ∃ Q : κ → MvPolynomial κ k, (∀ l, (Q l).totalDegree ≤ T 30 g) ∧ ∑ l ∈ S, w l * aeval w (Q l) = 1
def auxDef_9092 : Prop := auxDef_8161 fun k L _ _ _ _ _ _ g y w => Set.range y ⊆ Set.range w → ∀ a : L, a ∈ adjoin k (Set.range w) → aux_sym_3344 k g y a →
  auxDef_9635 k (T 20 g) w a
def detAlgHomCardDef : Prop := ∀ (Ω L τ ι ι' : Type) [Field Ω] [CharZero Ω] [Field L] [IsAlgClosed L] [Algebra Ω L] [Finite τ] [Fintype ι] (y : τ → L)
  (v : ι' → ι → L), IsTranscendenceBasis Ω y → ∃ (r : ℕ) (σ : Fin r → L ≃ₐ[Ω] L) (α : Fin r → ι') (c : Fin r ↪ ι),
    (∀ j t, ∃ n : ℤ, n.natAbs ≤ card ι ∧ σ j (y t) = y t + n) ∧ (of fun j j' => σ j (v (α j) (c j'))).det ≠ 0 ∧
    ∀ i ∉ Set.range c, ∃ u : ι → Ω, u i = 1 ∧ (∀ i' ∉ Set.range c, i' ≠ i → u i' = 0) ∧ ∀ a, ∑ l, u l • v a l = 0
def auxDef_3462 : Prop := ∀ (k Ω L β τ τ' ι ι' V : Type) [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra Ω L] [Algebra k L]
  [IsScalarTower k Ω L] [Fintype β] [Fintype τ] [Fintype τ'] [Fintype ι] [AddCommGroup V] [Module Ω V] (g : ℕ) (b : β → Ω) (S : τ → β)
  (y : τ' → L) (v : ι' → ι → L) (φ : (ι → Ω) →ₗ[Ω] V), adjoin k (Set.range b) = ⊤ → aux_sym_9203 k g (b ∘ S) b →
  (∀ a, aux_sym_9203 k g (Sum.elim (algebraMap Ω L ∘ b ∘ S) y) (v a)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • v a l = 0) →
    ∃ u, φ u ≠ 0 ∧ (∀ a, ∑ l, u l • v a l = 0) ∧ ∀ l, ∃ p : MvPolynomial β k, p.totalDegree ≤ T 50 g ∧ u l = aeval b p

def AuxNs2322 (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (g : ℕ) (y z : Fin n → L) : Prop :=
  ∀ j, z j ≠ 0 ∧ aux_sym_3344 k g (fun i : Set.Iio j => y i) (y j - z j)
abbrev aux_sym_2504 (k : Type) [Field k] (n : ℕ) := Fin n → MvPolynomial (Fin n) k
def auxDef_3254 : Prop := auxDef_1665 fun k L _ _ _ n D y => ∀ g z, AuxNs2322 k g y z → ∃ U : Finset (aux_sym_2504 k (n + 1)), U.card ≤ g ^ (n + 1) ∧
  (∀ u ∈ U, auxDef_7729 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ g) ∧ ∀ O : ValuationSubring L, Over k O →
    ∃ u ∈ U, 1 ≤ O.valuation (∏ j, z j) * O.valuation (auxDef_7729 D fun i => aeval y (u i))
def aux_sym_672 : Prop := auxDef_1665 fun k L _ _ _ n D y => ∀ (g : ℕ) (A : Finset L), aux_sym_9203 k g y (fun a : A => a.1) → ∃ U : Finset (aux_sym_2504 k (n + 1)),
  U.card ≤ T (50 * g) g ∧ (∀ u ∈ U, auxDef_7729 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ T (50 * g) g) ∧
  ∀ O : ValuationSubring L, Over k O → (∃ a ∈ A, a ≠ 0 ∧ O.valuation a ≠ 1) → ∃ u ∈ U, ∀ γ ∈ A, ∀ (e l : ℕ) (s : Fin l → L), 0 < e →
    (∀ i, s i ∈ A) → aux_sym_8954 D γ e (aux_sym_9734 · s) → O.valuation γ ^ e < O.valuation (auxDef_7729 D fun i => aeval y (u i)) ^ e * aux_sym_9734 O s
def auxDef_9754 : Prop := auxDef_1665 fun k L _ _ _ _ D y => ∀ (κ : Type) [Fintype κ] (g l : ℕ) (w : κ → L) (s : Fin l → L), aux_sym_9203 k g y w → aux_sym_9203 k g y s →
  Set.range y ⊆ Set.range w → ∃ q : MvPolynomial κ k, q.totalDegree ≤ T 30 g ∧ aeval w q ≠ 0 ∧ ∀ γ ∈ adjoin k (Set.range w), ∀ e, 0 < e →
    aux_sym_8954 D γ e (aux_sym_9734 · s) → ∃ p : MvPolynomial κ k, p.totalDegree ≤ T 30 g ∧ aeval w q * γ = aeval w p

def AuxNs1704 {E Λ : Type} [Field E] [NumberField E] (g : ℕ) (lam : Λ → E) : Prop := finrank ℚ E ≤ g ∧ aux_sym_10004.numberFieldLogDef_14 E ≤ g ∧ ∃ N : ℕ, 0 < N ∧ N ≤ g ∧
  ∀ l, IsIntegral ℤ (N * lam l) ∧ ∀ v : InfinitePlace E, v (lam l) ≤ N
def auxDef_12418 : Prop := ∀ (L τ κ Λ ι : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] [Finite ι] (g : ℕ) (w : κ → L) (S : τ → κ)
  (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ), B.AuxStruct302 g (w ∘ S) w → card Λ ≤ g → (∀ a, aux_sym_388 g (F a)) →
  (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E),
    AuxNs1704 (T 60 g) mu ∧ ∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), AuxNs3351 w x →
      (∀ a, aeval (Sum.elim x (j ∘ mu)) (F (some a)) = 0) ∧ (aeval (Sum.elim x (j ∘ mu)) (F none) = 0 → aux_sym_6190 (T 60 g) (x ∘ S))
def numberFieldMvpolyDetDef : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H : ℝ), n + card Λ + card B ≤ g → AuxNs1704 g mu → (∀ β i, aux_sym_388 g (u β i)) → 0 ≤ H →
  (∀ i, aux_sym_10004.aux_sym_2211 ![1, y i] ≤ H) → ¬ aux_sym_6190 (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, aux_sym_5526 (fun p => Real.log (aux_sym_2804 p)) j v α β ≤ finrank ℚ E * (H + (T 30 g : ℕ))
def numberFieldPlaceFinrankDef_62 : Prop := ∀ (E ι ι' ι'' B κ : Type) [Field E] [NumberField E] [Fintype ι] [Fintype ι'] [Fintype ι''] [Finite B] [Finite κ]
  (γ : ι → E) (s : ι' → E) (b : ι'' → E) (j : B → E) (v : B → κ → E) (e N : ℕ) (C : ℝ), 0 < e → 0 < N → s ≠ 0 → (∀ β, j β ≠ 0 ∧ ∀ i, v β i ≠ 0) →
  (∀ (p : InfinitePlace E) i, ∃ β k, p (γ i) ^ e ≤ N * (p (j β) ^ e * p (s k))) →
  (∀ (p : FinitePlace E) i, ∃ β k, p N * p (γ i) ^ e ≤ p (j β) ^ e * p (s k) ∧
    (p N = 1 → (∀ l, p (v β l) = 1) ∨ p (γ i) ^ e < p (j β) ^ e * p (s k))) →
  (∀ p : FinitePlace E, (∀ l, p (b l) ≤ 1) → ∃ ξ, ⨆ k, p (s k) = p ξ ^ e) → (∀ α β, aux_sym_5526 (fun p => Real.log (aux_sym_2804 p)) j v α β ≤ finrank ℚ E * C) →
    e * aux_sym_10004.aux_sym_2211 γ ≤ aux_sym_10004.aux_sym_2211 s + e * (∑ l, aux_sym_10004.aux_sym_2211 ![1, b l] + max C 0 + 3 * N)
def aux_sym_6091 : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  AuxNs6671 ℚ D (w ∘ S) → B.AuxStruct302 g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, aux_sym_388 g (F a)) → aux_sym_388 g q →
  (∀ a, (∀ i, aux_sym_388 g (p a i)) ∧ ∀ i, aux_sym_388 g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, aux_sym_8954 D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (aux_sym_9734 · fun k => aeval w (s a k))) →
  ∃ mu : Λ → aux_sym_7787, (∀ x : κ → aux_sym_7787, AuxNs3351 w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (x : κ → ℚ) (H : ℝ), AuxNs3351 w x → ¬ aux_sym_6190 (W g) (x ∘ S) → (∀ l, aux_sym_10004.aux_sym_2211 ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : aux_sym_7787)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring ℚ, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ, aux_sym_9734 O (fun k => aeval x (s a k)) = O.valuation ξ ^ e) → e * aux_decl_372 (fun i => aeval (Sum.elim (fun l => (x l : aux_sym_7787)) mu) (p a i)) ≤
          aux_sym_10004.aux_sym_2211 (fun k => aeval x (s a k)) + e * ((β.card + 1) * H + (W g : ℕ))

abbrev auxDef_7064 (M : ℕ) := Fin (M + 1) → aux_sym_7787
def aux_sym_9112 {M : ℕ} (g : auxDef_7064 M → auxDef_7064 M) (δ l : ℕ) (z : auxDef_7064 M) : Prop := ∃ c : ℝ, ∀ n, l * aux_decl_372 (g^[n] z) ≤ δ ^ n + c
namespace aux_sym_9112
variable {M M' δ l l' : ℕ} {g : auxDef_7064 M → auxDef_7064 M} {g' : auxDef_7064 M' → auxDef_7064 M'} {z : auxDef_7064 M}
theorem aux_sym_256 : aux_sym_9112 g δ 0 z := ⟨0, fun n => by simp⟩
theorem mono (q : l' ≤ l) : aux_sym_9112 g δ l z → aux_sym_9112 g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (aux_le_lem_7207 _)).trans (a n)⟩
theorem aux_decl_214 (m : ℕ) : aux_sym_9112 g δ l z → aux_sym_9112 g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : aux_sym_9112 g δ (δ * l) z → aux_sym_9112 g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : auxDef_7064 M → auxDef_7064 M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → aux_decl_372 w ≤ aux_decl_372 v + C) {w : auxDef_7064 M'}
    (m : Z z w) : aux_sym_9112 g δ l z → aux_sym_9112 g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem aux_sym_1032 (d : 2 ≤ δ) (h : auxDef_7064 M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ aux_decl_372 v + C) :
    aux_sym_9112 g δ 1 z → ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := fun ⟨c, a⟩ =>
  AuxNs4500.aux_sym_10453.aux_sym_1032 d ⟨c + C, fun n => by have := a n; push_cast at this ⊢; linarith [b (g^[n] z)]⟩
end aux_sym_9112
structure aux_sym_9860 (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (AuxStruct153 M aux_sym_7787)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg aux_sym_7787 (AuxStruct153 M aux_sym_7787 ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → AuxStruct153 M aux_sym_7787
  aux_sym_2222 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : auxDef_7064 M, I ≤ aux_sym_407 aux_sym_7787 x → aux_sym_387 F x = 0 → x = 0
namespace aux_sym_9860
variable {M κ δ : ℕ} (D : aux_sym_9860 M κ δ)
def P (l : ℕ) : Set (auxDef_7064 M) := {x | x ≠ 0 ∧ D.I ≤ aux_sym_407 aux_sym_7787 x ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ aux_sym_9112 (aux_sym_387 D.F) δ l x}
theorem aux_sym_19 {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem aux_lem_5355 {l : ℕ} {x : auxDef_7064 M} {c : aux_sym_7787} (h : c ≠ 0) : aux_sym_9112 (aux_sym_387 D.F) δ l x → aux_sym_9112 (aux_sym_387 D.F) δ l (c • x) :=
  aux_sym_9112.map (Z := fun v w => ∃ c : aux_sym_7787, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ aux_sym_22.aux_eq_lem_1749 D.aux_sym_2222 c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, aux_eq_lem_2850 _ a, add_zero]) ⟨c, h, rfl⟩
def aux_sym_10349 (G : ℕ) (H : AuxStruct153 M aux_sym_7787) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def aux_sym_10647 (G : ℕ) (Y : Set (auxDef_7064 M)) : Prop := ∀ H, D.aux_sym_10349 G H → ∃ x ∈ Y, eval x H ≠ 0
structure AuxNs149 (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : auxDef_7064 M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ aux_sym_407 aux_sym_7787 x
  aux_sym_472 : ∀ x ∈ D.P 0, ∃ c : aux_sym_7787, c • aux_sym_387 D.F x ∈ D.P 0
  dense : D.aux_sym_10647 G (D.P G)
theorem AuxNs149.next {D : aux_sym_9860 M κ δ} {k G l : ℕ} (o : D.AuxNs149 k G) {x : auxDef_7064 M} (h : x ∈ D.P (δ * l)) : ∃ c : aux_sym_7787, c • aux_sym_387 D.F x ∈ D.P l :=
  (o.aux_sym_472 x (D.aux_sym_19 (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.aux_lem_5355 (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def aux_sym_9930 : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra aux_sym_7787 L] (x : Fin (M + 1) → L) (φ : L →ₐ[aux_sym_7787] L)
  (V : Submodule aux_sym_7787 L), aux_sym_407 aux_sym_7787 x = D.I → adjoin aux_sym_7787 (Set.range x) = ⊤ → φ ∘ x = aux_sym_387 D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over aux_sym_7787 O → O.valuation a ≤ aux_sym_9734 O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span aux_sym_7787 (Set.range x)
def AuxNs1402 (g : Matrix (Fin (M + 1)) (Fin (M + 1)) aux_sym_7787) (U : ℝ) : Prop := ∀ x ∈ D.P 1, aux_decl_372 (g *ᵥ x) ≤ U
end aux_sym_9860
def auxDef_2564 (P : ∀ {M κ δ : ℕ}, aux_sym_9860 M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : aux_sym_9860 M κ δ) k G, D.AuxNs149 k G → P D k G
def auxDef_268 (G : ℕ → ℕ) (k : ℕ) : ℕ := T 12 (G (T 40 k))
def auxDef_12687 : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ M δ e n k₀, 2 ≤ δ → M + δ + e ≤ k₀ → T 9 ((auxDef_268 G)^[M + 2] k₀) ≤ n →
  AuxNs4500.aux_sym_22.MvpolyEvalStruct (M := M) aux_decl_372 δ e n → ∃ (κ δ' k : ℕ) (D : aux_sym_9860 M κ δ'), D.AuxNs149 k (G k)
def auxDef_12123 : Prop := auxDef_2564 fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → AuxStruct153 M aux_sym_7787, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def auxDef_12252 : Prop := auxDef_2564 fun {M _ _} D k _ => ∃ e ≤ T 20 k, ∃ Δ ∉ D.I, Δ.IsHomogeneous e ∧ ∀ (L : Type) [Field L] [Algebra aux_sym_7787 L]
  (x : Fin (M + 1) → L) (a : L), aux_sym_407 aux_sym_7787 x = D.I → a ∈ adjoin aux_sym_7787 (Set.range x) →
  (∀ O : ValuationSubring L, Over aux_sym_7787 O → O.valuation a ≤ aux_sym_9734 O x) → ∃ A : AuxStruct153 M aux_sym_7787, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A
def AuxNs6120 : Prop := auxDef_2564 fun {_ κ δ} _ k G => ∀ G', T 60 (k + G') ≤ G → ∃ (M' : ℕ) (D' : aux_sym_9860 M' κ δ), D'.AuxNs149 (T 60 k) G' ∧ D'.aux_sym_9930
def auxDef_7244 : Prop := auxDef_2564 fun {M κ δ} D k G => ∀ g (U : ℝ), D.aux_sym_9930 → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.AuxNs1402 g U →
  ∃ D' : aux_sym_9860 M κ δ, D'.AuxNs149 k G ∧ D'.aux_sym_9930 ∧ D'.AuxNs1402 1 ((T 4 k : ℕ) * U)
def auxDef_9806 : Prop := auxDef_2564 fun D k G => (∃ U, D.AuxNs1402 1 U) ∧ ∀ u : ℕ, T 6 (k + u) ≤ G → ¬ D.AuxNs1402 1 u

structure aux_sym_9034 {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → ℚ
  low : ∀ i, aux_sym_10004.aux_sym_2211 ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ aux_sym_6190 G (b ∘ S)
  Ω : Type
  [aux_sym_4696 : Field Ω]
  [aux_sym_6144 : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  reg : ∀ a : Ω, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ Ω)
  aux_sym_425 : B.AuxStruct302 j (β ∘ S) β
  I : Ideal (AuxStruct153 M Ω)
  hom : Hom I
  aux_sym_3431 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (AuxStruct153 M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.aux_sym_7649 (β ∘ f i)) P ∈ I
  aux_sym_2907 : ∀ i, X i ^ (t + δ) - ∑ l, C.aux_sym_7649 (β ∘ c i l) * C.aux_sym_7649 (β ∘ f l) ∈ I
  sp : ∃ a : aux_sym_7787, a ≠ 0 ∧ ∀ i, C.aux_sym_7649 (fun μ => (b (f i μ) : aux_sym_7787)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.aux_sym_7649 (fun μ => (b (c i l μ) : aux_sym_7787)) * C.aux_sym_7649 (fun μ => (b (f l μ) : aux_sym_7787)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : AuxStruct153 κ aux_sym_7787, rename e P ∈ D.I → P = 0
  Δ : AuxStruct153 M aux_sym_7787
  off : D.aux_sym_10349 k Δ
  aux_sym_8060 : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), AuxNs292 I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, aux_sym_9536 j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → auxDef_7064 M, (∀ i, D.I ≤ aux_sym_407 aux_sym_7787 (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      AuxNs3351 (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : aux_sym_7787)) z.uncurry)
attribute [instance] aux_sym_9034.aux_sym_4696 aux_sym_9034.aux_sym_6144
def auxDef_13442 : Prop := auxDef_2564 fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.AuxNs1402 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (aux_sym_9034 D (T 40 k) j (G₀ j) U)
def matrixDetAlgHomDef_5 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : AuxStruct302 ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → AuxStruct153 Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : AuxStruct17 Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), AuxNs6671 ℚ D y →
    AuxNs292 Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      aux_sym_8954 D (η * (C.map (algebraMap Ω L) *ᵥ aux_sym_4751 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (aux_sym_9734 O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, aux_sym_9734 O ((aux_sym_387 Φ.F)^[ν] (x i)) ^ w a
structure aux_sym_3755 {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : AuxStruct17 D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) aux_sym_7787
  det : ∀ a, (C a).det ≠ 0
  AuxStruct77 : ∀ l, (Fin l → auxDef_7064 M) → Prop
  nil : AuxStruct77 0 Fin.elim0
  smul : ∀ l x (c : Fin l → aux_sym_7787), (∀ i, c i ≠ 0) → AuxStruct77 l x → AuxStruct77 l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, AuxStruct77 l x → ∃ H, D.aux_sym_10349 G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → AuxStruct77 (l + 1) (Fin.snoc x z)
  ht : ∀ x, AuxStruct77 m x → ∀ a, aux_decl_372 (C a *ᵥ aux_sym_4751 (A.P a) x) ≤ Θ
def aux_sym_7320 : Prop := auxDef_2564 fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.AuxNs1402 1 U →
  aux_sym_9034 D k' j G₀ U → Nonempty (aux_sym_3755 D (T 50 j) m (W (W (W m))) ((T 4 k' : ℕ) * U + (W (W m) : ℕ)))
def auxDef_3486 : Prop := ∀ (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) aux_sym_7787) (w : Fin m → Fin 2 × Fin r → Fin r → aux_sym_7787)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  0 ≤ Θ → (∀ i : Fin m → Fin 2 × Fin r, aux_decl_372 (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, aux_decl_372 ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r)
def aux_sym_2857 {M κ δ : ℕ} (D : aux_sym_9860 M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : AuxStruct17 D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) aux_sym_7787)
  (Y : Finset (auxDef_7064 M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.aux_sym_10647 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ aux_sym_407 aux_sym_7787 x ∧
    ∀ a, ∀ z ∈ ({x, aux_sym_387 D.F x} : Set (auxDef_7064 M)), aux_decl_372 (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def aux_sym_10572 : Prop := auxDef_2564 fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → aux_sym_3755 D j m G' Θ →
  aux_sym_2857 D j ((T 20 j : ℕ) * (Θ / m + 1))
def auxDef_11421 : Prop := auxDef_2564 fun D k _ => ∀ j (ε : ℝ), k ≤ j → 1 ≤ ε → D.aux_sym_9930 → aux_sym_2857 D j ε → ∃ g, g.det ≠ 0 ∧ D.AuxNs1402 g ((T 40 j : ℕ) * ε)
def aux_sym_5807 (k : ℕ) : ℕ := W^[T 110 k] k
def auxDef_10920 : Prop := ∀ M κ δ (D : aux_sym_9860 M κ δ) k, ¬ D.AuxNs149 k (aux_sym_5807 k)
def auxDef_11600 : Prop := AuxNs6120 → auxDef_7244 → auxDef_9806 → auxDef_13442 → aux_sym_7320 → aux_sym_10572 → auxDef_11421 → auxDef_10920
def auxDef_6280 : Prop := auxDef_12687 → auxDef_10920 → aux_sym_270

end
end AuxNs6005
