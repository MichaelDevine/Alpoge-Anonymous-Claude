import Proofs.NumberField.NumberFieldFinrankList
import Proofs.Matrix.MatrixDetTrace14
import Proofs.Matrix.MatrixDetFinset2
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank14

namespace AuxNs4304.AuxNs2639

open Finset Matrix AuxNs2092.K AuxNs2741 AuxNs237

abbrev AuxNs2861 (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : aux_sym_5890 f) (y : aux_sym_6119 (Fin g) (aux_sym_608 g k) → aux_sym_5890 f)

def auxDef_9145 {r t : ℕ} (l : aux_sym_6119 (Fin g) t) (b : aux_sym_6119 (Fin g) r) : aux_sym_5890 f :=
  aux_sym_201 ζ y (aux_sym_6445.up l) ((aux_sym_608 g k / r) • aux_sym_6445.up b)

def AuxNs1716 (Z : Finset (aux_sym_5890 f)) (κ : Fin n → aux_sym_5890 f) (δ : aux_sym_5890 f) (c : Finset (aux_sym_6119 (Fin g) k))
    (v : Fin m → aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_5890 f) (o : Fin m → aux_sym_5890 f)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_5890 f) : Prop :=
  let M := aux_sym_608 g k
  let t := fun (b : aux_sym_6119 (Fin g) (16 * k)) (l : aux_sym_6119 (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (aux_sym_6445.up b).1 ⬝ᵥ (aux_sym_6445.up a).2 - (aux_sym_6445.up b).2 ⬝ᵥ (aux_sym_6445.up a).1 then auxDef_9145 k ζ y l b else 0
  let z := fun {r : ℕ} (b : aux_sym_6119 (Fin g) r) => auxDef_9145 k ζ y (0 : aux_sym_6119 (Fin g) 1) b
  ((∃ a ∈ c, aux_sym_6445.up a = 0) ∧ AuxNs2564 ζ y) ∧ (detCardDef (Sum.elim v t) = detCardDef v ∧ detCardDef v = detCardDef t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ detCardDef F +
      detCardDef (fun l (μ : Fin (auxDef_1742 g (16 * k)) → Fin m) => ∏ a, v (μ a) l) = m ^ auxDef_1742 g (16 * k)) ∧
    (∀ l, aux_sym_6445.up l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : aux_sym_6119 (Fin g) 8, sumDef_163 Z auxDef_12421
      (fun b' : aux_sym_6119 (Fin g) 8 => if aux_decl_141 2 (aux_sym_6445.up b') (aux_sym_6445.up b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : aux_sym_6119 (Fin g) (16 * k), aux_decl_141 (16 * k / 9) (aux_sym_6445.up a) 0 → aux_decl_141 (16 * k / 9) (aux_sym_6445.up b) 0 →
      sumDef_163 Z auxDef_12421
        (fun b' : aux_sym_6119 (Fin g) (16 * k) => if aux_decl_141 (16 * k / 3) (aux_sym_6445.up b') (aux_sym_6445.up b) then z b' else 0) (3 * δ) (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (aux_decl_141 (4 * M * k) (aux_sym_6445.up l) ((4 * M) • aux_sym_6445.up a) → finsetDef_386 Z κ (2 * δ) (v i l) (v i' l)) ∧
      (aux_decl_141 (16 * M / 3 * k) (aux_sym_6445.up l) ((16 * M / 3) • aux_sym_6445.up a) → finsetDef_386 Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (aux_sym_5890 f)) (κ : Fin n → aux_sym_5890 f) (δ : aux_sym_5890 f) (c : Finset (aux_sym_6119 (Fin g) k))
    (v : Fin m → aux_sym_6119 (Fin g) (16 * k * aux_sym_608 g k) → aux_sym_5890 f) (o : Fin m → aux_sym_5890 f)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → aux_sym_5890 f) : Decidable (AuxNs1716 k ζ y Z κ δ c v o F) := by
  unfold AuxNs1716
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def auxDef_7293 (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → aux_sym_5890 f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => finsetSumDef_4 f (finsetDef_325 B), AuxNs55 T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → aux_sym_5890 f) → Prop) [∀ s f κ, Decidable (@P s f κ)] :
    Decidable (auxDef_7293 T H B P) := by
  unfold auxDef_7293
  infer_instance

def AuxNs5487 (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → Fin n → ℚ) : Prop := auxDef_7293 T H B fun {_ f} κ =>
  ∃ ζ ∈ finsetSumDef_4 f (finsetDef_325 B), ∃ y ∈ Fintype.piFinset fun _ => finsetSumDef_4 f (finsetDef_325 B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => finsetSumDef_4 f (finsetDef_325 B),
      AuxNs1716 k ζ y (aux_decl_108 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (auxDef_1742 g (16 * k)) → Fin m) → Fin n → ℚ) : Decidable (AuxNs5487 T δ g k H B o F) := by
  unfold AuxNs5487
  infer_instance

def listDef_63 {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) : AuxNs2861 n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def aux_sym_7596 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (AuxNs2861 n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (auxDef_1742 p.1 (16 * k)) → Fin p.2.1 => box T ((H + 1) ^ (3 * n)) |
        AuxNs5487 T δ p.1 k H B x.1 x.2}.image fun x => listDef_63 x.1 x.2

def aux_decl_239 (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (AuxNs2861 n)) :=
  (Nat.rfind fun B => Part.some (decide (auxDef_7293 T H B fun _ => True))).map (aux_sym_7596 T δ b k H)

def detSumDef_2 (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n + (aux_decl_68 T δ).det.num.natAbs + (b + n) + 3

def finsetDef_223 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (AuxNs2861 n)) :=
  let S := auxDef_5756 (b + n) (detSumDef_2 T δ b) E
  let k := (auxDef_9525 (b + n) S).factorial
  aux_decl_239 T δ b k (auxDef_13821 (b + n) (detSumDef_2 T δ b) S + 2 * aux_sym_608 b k ^ 2)

def finsetDef_204 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (AuxNs2861 n)) :=
  finsetDef_223 T (auxDef_1357 e C (b + n)) δ b

open SchemeGaloisNs

noncomputable def auxDef_281 {K : AuxStruct297} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : aux_sym_4014 := (∑ i, v i • β i : K)

noncomputable def AuxNs2861.aux_decl_158 {K : AuxStruct297} (β : Module.Basis (Fin n) ℚ K) (x : AuxNs2861 n) : listDef_93 :=
  (x.1.map (auxDef_281 β), x.2.map (·.map (Prod.map (auxDef_281 β) id)))

def numberFieldMatrixSumDef : Prop := ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ (K : AuxStruct297) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) → ∃ out ∈ finsetDef_204 T e C δ b,
      (∀ x ∈ out, ∃ A : AuxNs4256 K, aux_decl_507 b (auxDef_281 β δ) A ∧ AuxNs5676 (x.aux_decl_158 β) A) ∧
        ∀ A : AuxNs4256 K, aux_decl_507 b (auxDef_281 β δ) A → ∃ x ∈ out, AuxNs5676 (x.aux_decl_158 β) A

end AuxNs4304.AuxNs2639
