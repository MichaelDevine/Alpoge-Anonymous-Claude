import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly56
import Proofs.Matrix.MatrixDetTrace18

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs5210
namespace AuxNs4304.AuxNs2639

open Finset Matrix AuxNs237

abbrev AuxNs2861 (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : aux_sym_5890 f) (y : auxDef_246 (Fin g)
    (aux_sym_608 g k) → aux_sym_5890 f)

def auxDef_9145 {r t : ℕ} (l : auxDef_246 (Fin g) t) (b : auxDef_246 (Fin g) r) : aux_sym_5890 f :=
  aux_sym_201 ζ y (auxDef_12637 l) ((aux_sym_608 g k / r) • auxDef_12637 b)

def AuxNs1139 (Z : Finset (aux_sym_5890 f)) (κ : Fin n → aux_sym_5890 f) (δ : aux_sym_5890 f)
    (c : Finset (auxDef_246 (Fin g) k))
    (v : Fin m → auxDef_246 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_5890 f) (o : Fin m → aux_sym_5890 f)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_5890 f) : Prop :=
  let M := aux_sym_608 g k
  let t := fun (b : auxDef_246 (Fin g) (16 * k)) (l : auxDef_246 (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (auxDef_12637 b).1 ⬝ᵥ (auxDef_12637 a).2 - (auxDef_12637 b).2 ⬝ᵥ
      (auxDef_12637 a).1 then auxDef_9145 k ζ y l b else 0
  let z := fun {r : ℕ} (b : auxDef_246 (Fin g) r) => auxDef_9145 k ζ y (0 : auxDef_246 (Fin g) 1) b
  ((∃ a ∈ c, auxDef_12637 a = 0) ∧ AuxNs2564 ζ y) ∧ (detCardDef (Sum.elim v t) = detCardDef v ∧
    detCardDef v = detCardDef t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ detCardDef F +
      detCardDef (fun l (μ : Fin (auxDef_1742 g (16 * k)) → Fin m) => ∏ a,
        v (μ a) l) = m ^ auxDef_1742 g (16 * k)) ∧
    (∀ l, auxDef_12637 l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : auxDef_246 (Fin g) 8, sumDef_163 Z auxDef_12421
      (fun b' : auxDef_246 (Fin g) 8 =>
        if aux_decl_141 2 (auxDef_12637 b') (auxDef_12637 b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : auxDef_246 (Fin g) (16 * k), aux_decl_141 (16 * k / 9) (auxDef_12637 a) 0 →
      aux_decl_141 (16 * k / 9) (auxDef_12637 b) 0 →
      sumDef_163 Z auxDef_12421
        (fun b' : auxDef_246 (Fin g) (16 * k) =>
          if aux_decl_141 (16 * k / 3) (auxDef_12637 b') (auxDef_12637 b) then z b' else 0) (3 * δ)
            (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (aux_decl_141 (4 * M * k) (auxDef_12637 l) ((4 * M) • auxDef_12637 a) →
      finsetDef_386 Z κ (2 * δ) (v i l) (v i' l)) ∧
      (aux_decl_141 (16 * M / 3 * k) (auxDef_12637 l) ((16 * M / 3) • auxDef_12637 a) →
        finsetDef_386 Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (aux_sym_5890 f)) (κ : Fin n → aux_sym_5890 f) (δ : aux_sym_5890 f)
    (c : Finset (auxDef_246 (Fin g) k))
    (v : Fin m → auxDef_246 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_5890 f) (o : Fin m → aux_sym_5890 f)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_5890 f) :
      Decidable (AuxNs1139 k ζ y Z κ δ c v o F) := by
  unfold AuxNs1139
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def auxDef_7293 (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → aux_sym_5890 f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => finsetSumDef_4 f (AuxNs77.aux_sym_8086 B), AuxNs55 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → aux_sym_5890 f) → Prop) [∀ s f κ,
    Decidable (@P s f κ)] :
    Decidable (auxDef_7293 T H B P) := by
  unfold auxDef_7293
  infer_instance

def AuxNs5487 (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop :=
      auxDef_7293 T H B fun {_ f} κ =>
  ∃ ζ ∈ finsetSumDef_4 f (AuxNs77.aux_sym_8086 B), ∃ y ∈ Fintype.piFinset fun _ =>
    finsetSumDef_4 f (AuxNs77.aux_sym_8086 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => finsetSumDef_4 f (AuxNs77.aux_sym_8086 B),
      AuxNs1139 k ζ y (aux_decl_108 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
        F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → Fin n → ℚ) :
      Decidable (AuxNs5487 T δ g k H B o F) := by
  unfold AuxNs5487
  infer_instance

def listDef_63 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) :
    AuxNs2861 n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def aux_sym_7596 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (AuxNs2861 n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 =>
      AuxNs77.finsetSumDef_95 T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (auxDef_1742 p.1 (16 * k)) → Fin p.2.1 =>
        AuxNs77.finsetSumDef_95 T ((H + 1) ^ (3 * n)) |
        AuxNs5487 T δ p.1 k H B x.1 x.2}.image fun x => listDef_63 x.1 x.2

def detSumDef_2 (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n +
    (AuxNs77.matrixDef_317 T δ).det.num.natAbs + (b + n) + 3

end AuxNs4304.AuxNs2639

end

namespace AuxNs4304.AuxNs2639

def auxDef_5704 (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def auxDef_9900 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + auxDef_5704 D R A.factorial

def auxDef_13322 {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  auxDef_9900 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end AuxNs4304.AuxNs2639

namespace AuxNs4304.AuxNs2639

open AuxNs237

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def finsetDef_317 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (AuxNs2861 n) :=
  let S := auxDef_5756 (b + n) (detSumDef_2 T δ b) E
  let k := (auxDef_9525 (b + n) S).factorial
  let H := auxDef_13821 (b + n) (detSumDef_2 T δ b) S + 2 * aux_sym_608 b k ^ 2
  aux_sym_7596 T δ b k H (auxDef_13322 T H)

def finsetDef_173 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (AuxNs2861 n) :=
  finsetDef_317 T (auxDef_1357 e C (b + n)) δ b

end AuxNs4304.AuxNs2639
