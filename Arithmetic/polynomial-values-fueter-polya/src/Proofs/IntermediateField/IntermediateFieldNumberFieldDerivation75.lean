module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def AuxNs143.optionDef_123 (𝓑 : AuxNs143 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.D (𝓑.ω l)

def AuxNs143.optionDef_23 (𝓑 : AuxNs143 k K) (i : Option (Fin (𝓑.m + 1))) : K :=
  i.elim 1 fun l => 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)

def auxDef_12205 {ι : Type} (v : ι → K) (i : ι × ι × ι) : K := v i.1 * v i.2.1 * v i.2.2

def AuxNs143.aux_decl_280 (𝓑 : AuxNs143 k K) (a b : 𝓑.AuxNs73) : K := 𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a)
end Defs

section h_step_54905
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def AuxNs143.auxDef_2544 (𝓑 : AuxNs143 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * v i

def AuxNs143.polyCoeffAevalDef_2 (𝓑 : AuxNs143 F K) (n : ℕ) (H : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin (𝓑.m + 1) → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ H) ∧
    f = ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * v i
end h_step_54905

def AuxNs2874 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s : K), AuxNs699 k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  AuxNs19 k t s → ∃ c : Fin (m + 1) → Option (Fin (m + 1)) → k[X],
    s = ∑ l, ∑ i, aeval t (c l i) * ω l * i.elim 1 fun l' => D (ω l')

def derivationPolyOptionDef : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (m : ℕ)
  (ω : Fin (m + 1) → K) (D : Derivation k K K) (s s' : K), AuxNs699 k K → Transcendental k t → D t = 1 →
  (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f ↔ ∃ c : Fin (m + 1) → k[X], f = ∑ l, aeval t (c l) * ω l) →
  AuxNs19 k t s → AuxNs19 k t s' →
    ∃ c : Fin (m + 1) → Option (Fin (m + 1)) × Option (Fin (m + 1)) × Option (Fin (m + 1)) → k[X],
      s * D s' - s' * D s = ∑ l, ∑ i, aeval t (c l i) * ω l *
        auxDef_12205 (fun j : Option (Fin (m + 1)) => j.elim 1 fun l' => D (ω l')) i

def numberFieldPolyDef_23 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : AuxNs143 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), AuxNs302 𝓑 P y g H → ∀ a b,
    (∃ n H', 𝓑.auxDef_2544 n H' 𝓑.optionDef_123 (𝓑.s a)) ∧
    (∃ n H', 𝓑.polyCoeffAevalDef_2 n H' 𝓑.optionDef_23 (𝓑.t ^ 2 * 𝓑.s a)) ∧
    (∃ n H', 𝓑.auxDef_2544 n H' (auxDef_12205 𝓑.optionDef_123) (𝓑.aux_decl_280 a b)) ∧
    ∃ n H', 𝓑.polyCoeffAevalDef_2 n H' (auxDef_12205 𝓑.optionDef_23) (𝓑.t ^ 6 * 𝓑.aux_decl_280 a b)

def numberFieldMatrixDef_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (p q : ℕ) (A : Matrix (Fin p) (Fin q) F)
  (b : Fin p → F) (H : ℝ), 0 ≤ H → (∀ i j, ht (A i j) ≤ H) → (∀ i, ht (b i) ≤ H) → (∃ x, A.mulVec x = b) →
    ∃ x, A.mulVec x = b ∧ ∀ j, ht (x j) ≤ (p + q + 2) ^ (p + q + 2) * (1 + H)

def numberFieldPolyCoeffDef_11 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : AuxNs143 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), AuxNs302 𝓑 P y g H →
    ∃ q q' : F[X], q ≠ 0 ∧ q' ≠ 0 ∧ q.natDegree ≤ G g ∧ q'.natDegree ≤ G g ∧
      (∀ j, ht (q.coeff j) ≤ G g * (1 + H) ∧ ht (q'.coeff j) ≤ G g * (1 + H)) ∧
      (∀ i, 𝓑.auxDef_2544 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.optionDef_123 i) ∧
        𝓑.polyCoeffAevalDef_2 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * 𝓑.optionDef_23 i)) ∧
      ∀ a, 𝓑.auxDef_2544 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.s a) ∧
        𝓑.polyCoeffAevalDef_2 (G g) (G g * (1 + H)) (fun _ : Unit => (1 : K)) (aeval 𝓑.t⁻¹ q' * (𝓑.t ^ 2 * 𝓑.s a))

def numberFieldPolyDef_8 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), AuxNs302 𝓑 P y g H → ∀ a b,
    𝓑.auxDef_2544 (G g) (G g * (1 + H)) 𝓑.optionDef_123 (𝓑.s a) ∧
    𝓑.polyCoeffAevalDef_2 (G g) (G g * (1 + H)) 𝓑.optionDef_23 (𝓑.t ^ 2 * 𝓑.s a) ∧
    𝓑.auxDef_2544 (G g) (G g * (1 + H)) (auxDef_12205 𝓑.optionDef_123) (𝓑.aux_decl_280 a b) ∧
    𝓑.polyCoeffAevalDef_2 (G g) (G g * (1 + H)) (auxDef_12205 𝓑.optionDef_23) (𝓑.t ^ 6 * 𝓑.aux_decl_280 a b)

def numberFieldPolyCoeffDef_13 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : AuxNs143 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), AuxNs302 𝓑 P y g H → ∀ (O : aux_decl_252 F K)
  (w : AbsoluteValue F ℝ) (ν : ℝ), 1 ≤ ν → (∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ ν) → 𝓑.t ∈ O.1 →
    (∀ l, 𝓑.ω l ∈ O.1) →
      (w (aux_sym_42 O 𝓑.t) ≤ 1 → ∀ l, auxDef_4924 w (G g) (aux_sym_42 O (𝓑.ω l)) (ν ^ G g)) ∧
      (1 ≤ w (aux_sym_42 O 𝓑.t) → ∀ l, auxDef_4924 w (G g) (aux_sym_42 O (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) (ν ^ G g))

def auxDef_8315 : Prop := AuxNs2874 → derivationPolyOptionDef → numberFieldPolyDef_23

def auxDef_8118 : Prop := auxDef_9374 → ∀ G, aux_sym_8606 G → numberFieldPolyCoeffDef_11 G^[3]

def auxDef_11898 : Prop := auxDef_9374 → numberFieldPolyDef_23 → numberFieldMatrixDef_3 → ∀ G, aux_sym_8606 G →
  numberFieldPolyCoeffDef_11 G → numberFieldPolyDef_8 G^[3]

def auxDef_10245 : Prop := auxDef_9374 → AuxNs1781 → ∀ G, aux_sym_8606 G → numberFieldPolyCoeffDef_13 G^[3]

def auxDef_11350 : Prop := auxDef_9374 → AuxNs1781 → kaehlerSubmoduleLinIndepDef_2 → ∀ G G', Lift G G' → auxDef_8623 G →
  numberFieldPolyDef_8 G^[9] → numberFieldPolyCoeffDef_13 G^[3] → numberFieldPolyFinsetDef_6 G'

def auxDef_13734 : Prop := AuxNs2874 → derivationPolyOptionDef → auxDef_8315 → numberFieldMatrixDef_3 →
  auxDef_8118 → auxDef_11898 → auxDef_10245 → auxDef_11350 → auxDef_9374 → AuxNs4566

end AuxNs3019.AuxNs6255
