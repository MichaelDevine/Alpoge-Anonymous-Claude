import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs7
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs8
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203
open IntermediateField Filter aux_sym_10583 Submodule
open aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
noncomputable section
variable (k : Type) [Field k]
class aux_sym_7723 (K : Type) [Field K] [Algebra k K] : Prop extends CharZero K where
  fg : (⊤ : IntermediateField k K).FG
  reg : ∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)
abbrev aux_sym_7879 := ∀ (K : Type) [Field K] [Algebra k K], ℕ → ValuationSubring K
variable {k} in
structure aux_sym_22 (W : aux_sym_7879 k) : Prop where
  aux_sym_6144 : ∀ᶠ p in aux_sym_8188, (W k p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [Algebra k K] [aux_sym_7723 k K] (a : K), ∀ᶠ p in aux_sym_8188, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [aux_sym_7723 k K] [Algebra k K'] [aux_sym_7723 k K'] (α : K →ₐ[k] K'),
    ∀ᶠ p in aux_sym_8188, (W K' p).comap (α : K →+* K') = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [Algebra k K] [aux_sym_7723 k K] [Algebra k K'] [aux_sym_7723 k K'] [Algebra K K'] [IsScalarTower k K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], LinearIndependent (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) ∘ g)
  aux_sym_5818 : ∀ (K ι : Type) [Field K] [Algebra k K] [aux_sym_7723 k K] [Finite ι] (z : ι → K), AlgebraicIndependent k z →
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W k p) (W K p)], AlgebraicIndependent (aux_sym_5292 (W k p)) (aux_sym_4713 (W K p) ∘ z)
def auxDef_229 : Prop := ∃ W : aux_sym_7879 k, aux_sym_22 W
def auxDef_13107 (P : ∀ (_ : aux_sym_7879 k) (K K' : Type) [Field K] [Field K'] [Algebra k K] [aux_sym_7723 k K] [Algebra k K'] [aux_sym_7723 k K'] [Algebra K K'] [IsScalarTower k K K'], Prop) : Prop :=
  ∀ W : aux_sym_7879 k, aux_sym_22 W → ∀ (K K' : Type) [Field K] [Field K'] [Algebra k K] [aux_sym_7723 k K] [Algebra k K'] [aux_sym_7723 k K'] [Algebra K K'] [IsScalarTower k K K'], P W K K'
def auxDef_10206 : Prop := auxDef_13107 k fun W K K' _ _ _ _ _ _ _ _ => (∀ᶠ p in aux_sym_8188, Nonempty (aux_sym_9773 (W K p) (W K' p)) ∧ CharP (aux_sym_5292 (W K p)) p ∧ PerfectField (aux_sym_5292 (W k p))) ∧
  (∀ p [aux_sym_9773 (W K p) (W K' p)] U a, a ∈ aux_sym_2528 (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ aux_sym_4713 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) (span K s) = span _ (aux_sym_4713 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (aux_sym_5292 (W K p)) (aux_sym_4713 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)], aux_sym_2528 (W K p) (W K' p) (U * U') = aux_sym_2528 _ _ U * aux_sym_2528 _ _ U' ∧
    aux_sym_2528 (W K p) (W K' p) (U ⊔ U') = aux_sym_2528 _ _ U ⊔ aux_sym_2528 _ _ U' ∧ (aux_sym_2528 (W K p) (W K' p) U ≤ aux_sym_2528 _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in aux_sym_8188, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (aux_sym_4713 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ aux_sym_4713 (W K' p) g' = aux_sym_4713 _ g)
def traceFinrankEventuallyDef : Prop := auxDef_13107 k fun W K K' _ _ _ _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)],
    Module.finrank (aux_sym_5292 (W K p)) (aux_sym_5292 (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (aux_sym_5292 (W K p)) _ (aux_sym_4713 (W K' p) a) = aux_sym_4713 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, aux_sym_2504 (k := k) z D → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W k p) (W K p)],
    ∃ D', aux_sym_2504 (k := aux_sym_5292 (W k p)) (aux_sym_4713 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (aux_sym_4713 _ a) = aux_sym_4713 _ (D i a)
def auxDef_11956 : Prop := ∀ W : aux_sym_7879 k, aux_sym_22 W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [aux_sym_7723 k Ω] [Algebra k Y] [aux_sym_7723 k Y] [Algebra k R] [aux_sym_7723 k R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : aux_sym_2788 ν Ω Y R), S.AuxNs149 k → S.aux_sym_142 a n e → ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W Ω p) (W R p)] [aux_sym_9773 (W Ω p) (W Y p)] [aux_sym_9773 (W Y p) (W R p)]
    [aux_sym_9773 (W k p) (W Ω p)] [aux_sym_9773 (W k p) (W Y p)] [aux_sym_9773 (W k p) (W R p)], ∃ S' : aux_sym_2788 ν (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W Y p)) (aux_sym_5292 (W R p)),
      S'.AuxNs149 (aux_sym_5292 (W k p)) ∧ S'.aux_sym_142 a n e ∧ S'.t = aux_sym_4713 _ ∘ S.t ∧ S'.y = aux_sym_4713 _ ∘ S.y ∧ S'.x = aux_sym_4713 _ ∘ S.x ∧ S'.E n a = aux_sym_2528 _ _ (S.E n a)

section
variable {k} {L σ : Type} [Field L] [Algebra k L] [aux_sym_7723 k L] [Fintype σ] [DecidableEq σ]
def aux_sym_8606 (W : aux_sym_7879 k) (z : σ → L) (s : ℕ) (G : Submodule k L) (I : Finset ℕ) (H : ℕ → Submodule k L) (U : Set L) : Prop :=
  ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W k p) (W L p)] C, AuxNs720 p (aux_sym_4713 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ aux_sym_2528 (W k p) (W L p) G ^ j * aux_sym_2528 _ _ (H r), C g ∈ aux_sym_4713 (W L p) '' U
variable (k) in
def aux_sym_4569 {L σ : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over k O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def auxDef_10322 (P : ∀ {L σ : Type} [Field L] [Algebra k L] [aux_sym_7723 k L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule k L → Finset ℕ → (ℕ → Submodule k L) →
    (Set L → Prop) → Prop) : Prop := ∀ W : aux_sym_7879 k, aux_sym_22 W → ∀ (L σ : Type) [Field L] [Algebra k L] [aux_sym_7723 k L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  aux_sym_2504 (k := k) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (aux_sym_8606 W z s G I H)
def auxDef_7877 : Prop := auxDef_10322 k fun {L _ _ _ _ _ _} _ _ _ _ _ AuxStruct77 => ∃ M : Submodule k L, M.FG ∧ AuxStruct77 M
def auxDef_663 : Prop := auxDef_10322 k fun {L _ _ _ _ _ _} z s G I H AuxStruct77 => ∀ (M : Submodule k L) O u i D (w : L), M.FG → AuxStruct77 M → aux_sym_2504 (k := k) u D → aux_sym_4569 k O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * aux_sym_211 D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * aux_sym_211 D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, AuxStruct77 M'
def AuxNs4361 : Prop := auxDef_10322 k fun {L _ _ _ _ _ _} _ _ _ _ _ AuxStruct77 => ∀ (M : Submodule k L) (Ω : Type) [Field Ω] [Algebra k Ω] [aux_sym_7723 k Ω] [Algebra Ω L] [IsScalarTower k Ω L] (U : Submodule Ω L),
  M.FG → U.FG → AuxStruct77 M → AuxStruct77 U → AuxStruct77 (M ∩ U)
def AuxNs251 : Prop := ∀ (L σ : Type) [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, aux_sym_2504 (k := k) u D → aux_sym_4569 k O u i →
  O.valuation (aux_sym_211 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (aux_sym_211 D z * u i) < 1)
def algHomProdDef_2 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra k Ω] [aux_sym_7723 k Ω] [Algebra k Y] [aux_sym_7723 k Y] [Algebra k R] [aux_sym_7723 k R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : aux_sym_2788 ν Ω Y R), S.AuxNs149 k → S.aux_sym_142 a n e → ∀ (L : Type) [Field L] [Algebra k L] [aux_sym_7723 k L] [Algebra Ω L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, aux_sym_2504 (k := k) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over k O → (∀ j, algebraMap Ω R (b j) ∈ O) → aux_sym_9734 O S.x ^ s ≤ aux_sym_9734 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, aux_sym_2504 (k := k) u D → aux_sym_4569 k O u i →
    O.valuation (g * aux_sym_211 D (S.Z ι) * u i) ^ s < max 1 (aux_sym_9734 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, aux_sym_9734 O (ι j ∘ X) ^ a
def auxDef_5524 : Prop := auxDef_9778 → auxDef_4220 → auxDef_4329 → auxDef_229 k → auxDef_10206 k → traceFinrankEventuallyDef k → auxDef_11956 k → auxDef_7877 k → auxDef_663 k → AuxNs4361 k → AuxNs251 k → algHomProdDef_2 k
def aux_sym_8737 (Ω L : Type) [Field Ω] [Field L] [CharZero L] [Algebra Ω L] : Prop := ∀ a : L, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField Ω L)
def algHomProdDef : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [CharZero Ω] [CharZero Y] [CharZero R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : aux_sym_2788 ν Ω Y R), aux_sym_8737 Ω Y → aux_sym_8737 Ω R → S.AuxNs149 ℚ → S.aux_sym_142 a n e → ∀ (L : Type) [Field L] [CharZero L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), aux_sym_8737 Ω L → (∃ D, aux_sym_2504 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → aux_sym_9734 O S.x ^ s ≤ aux_sym_9734 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, aux_sym_2504 (k := ℚ) u D → aux_sym_2504.aux_sym_4569 O u i →
    O.valuation (g * aux_sym_211 D (S.Z ι) * u i) ^ s < max 1 (aux_sym_9734 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, aux_sym_9734 O (ι j ∘ X) ^ a
def auxDef_4055 : Prop := (∀ (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k], algHomProdDef_2 k) → algHomProdDef
def auxDef_8442 : Prop := auxDef_5734 → algHomProdDef → S.matrixDetAlgHomDef_5

end
end AuxNs5267.aux_sym_9203
