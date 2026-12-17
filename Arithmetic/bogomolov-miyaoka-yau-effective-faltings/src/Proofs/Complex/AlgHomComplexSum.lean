import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace62

noncomputable section

open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs4562

namespace aux_sym_5167.AuxNs4944

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p m : ℕ}

variable (L) in
def aux_sym_198 (c : Fin t → K) (y : Fin t → Fin p → K) : ⋀[K]^p Ω[K⁄L] := ∑ a, c a • wedgeD_2 L p (y a)

def prodDef_20 (O : ValuationSubring K) (ω : ⋀[K]^p Ω[K⁄L]) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), (∀ a, c a ∈ O) ∧ ω = aux_sym_198 L (fun a => c a / ∏ i, y a i) y

def sumProdDef_2 (O : ValuationSubring K) (η : PluriFormInternal L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
    η = ∑ a, (c a / ∏ e, ∏ i, y a e i) • (PiTensorProduct.tprod K fun e => wedgeD_2 L p (y a e) : PluriFormInternal L K p m)

def aux_sym_215 (m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K) : PluriFormInternal L K p m :=
  f • (PiTensorProduct.tprod K fun _ => ω : PluriFormInternal L K p m)

def auxDef_3994 {X : AuxNs400 L K} (Δ : AuxNs4000 X) (n m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 L p m (fun i => aux_sym_215 m ω (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.aux_sym_7565 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), AuxNs4806 Δ b q z ι ∧ cardOptionSumDef_3 Δ (X.aux_sym_5398 b q) z ι (aux_sym_215 m ω (f i))

def algHomComplexSumDef_2 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (t p : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (AuxNs400 L K) →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → prodDef_20 O (aux_sym_198 L c y)) →
    ∑ a, wedgeD_2 L (p + 1) (Fin.cons (c a) (y a)) = 0

def algHomComplexDef_8 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 2) → K), Nonempty (AuxNs400 L K) → aux_sym_215 m ω (f 0) ≠ 0 →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → sumProdDef_2 O (aux_sym_215 m ω (f i))) →
    ¬ AlgebraicIndependent L fun i : Fin (p + 1) => f i.succ / f 0

def AuxNs1184 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L])
  (f : Fin (p + 1) → K), Nonempty (AuxNs400 L K) → IndependentRatios2 L p m (fun i => aux_sym_215 m ω (f i)) →
  (∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → sumProdDef_2 O (aux_sym_215 m ω (f i))) →
    ∃ a : K, ω = a • wedgeD_2 L p fun i => f i.succ / f 0

def complexDef_24 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : AuxNs400 L K)
  (Δ : AuxNs4000 X) (n : ℕ), auxDef_6863 Δ n →
    (intermediateFieldDef_12 Δ ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), auxDef_3994 Δ n m ω f)

def complexDef_493 : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : AuxNs400 L K),
  auxDef_92 X → (intermediateFieldDef_21 L K ↔ ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : Fin (p + 1) → K), 0 < p ∧
    IndependentRatios2 L p m (fun i => aux_sym_215 m ω (f i)) ∧ ∀ i b q, auxDef_11757 L p m (X.aux_sym_5398 b q) (aux_sym_215 m ω (f i)))

end aux_sym_5167.AuxNs4944
