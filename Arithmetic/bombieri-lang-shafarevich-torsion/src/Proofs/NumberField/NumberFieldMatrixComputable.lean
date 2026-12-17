import Proofs.NumberField.NumberFieldMatrixFinset
import Proofs.Computability.Computable15

namespace AuxNs4304.AuxNs2639

open Finset AuxNs2092.K AuxNs2741 AuxNs237

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (auxDef_13180 g k) := inferInstance

instance : Fintype (auxDef_13180 g k) := inferInstance

instance : DecidableEq (AuxNs2861 n) := inferInstance

def AuxNs2020 (q d : ℕ) (o : Fin m → aux_sym_5890 f) (v : Fin m → auxDef_13180 g k → aux_sym_5890 f)
    (v' : Fin m' → auxDef_13180 g k → aux_sym_5890 f) (S : Finset (auxDef_13180 g k × auxDef_13180 g k)) : Prop :=
  let aux_sym_6674 := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) => (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, aux_decl_141 q (aux_sym_6445.up l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, detCardDef (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t, o (u.2 t) else 0) aux_sym_6674) ≠ detCardDef aux_sym_6674

instance (q d : ℕ) (o : Fin m → aux_sym_5890 f) (v : Fin m → auxDef_13180 g k → aux_sym_5890 f)
    (v' : Fin m' → auxDef_13180 g k → aux_sym_5890 f) (S : Finset (auxDef_13180 g k × auxDef_13180 g k)) :
    Decidable (AuxNs2020 q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def aux_sym_9908 (r : aux_sym_5890 f) (v : Fin m → auxDef_13180 g k → aux_sym_5890 f) (l l' : auxDef_13180 g k) : Prop :=
  ∀ i j, aux_sym_114 r (v i l) * v j l' = aux_sym_114 r (v j l) * v i l'

instance (r : aux_sym_5890 f) (v : Fin m → auxDef_13180 g k → aux_sym_5890 f) (l l' : auxDef_13180 g k) :
    Decidable (aux_sym_9908 r v l l') := by
  unfold aux_sym_9908
  infer_instance

variable (f g k n) in
abbrev AuxNs5020 : Type := Σ m, ((Fin m → aux_sym_5890 f) × (Fin m → auxDef_13180 g k → aux_sym_5890 f)) × AuxNs2861 n

instance : DecidableEq (AuxNs5020 n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (aux_sym_5890 f)) (κ : Fin n → aux_sym_5890 f) (q d : ℕ)

def auxDef_104 (x y : AuxNs5020 n g k f) : Prop := ∃ S : Finset (auxDef_13180 g k × auxDef_13180 g k),
  (∃ p ∈ S, aux_sym_6445.up p.1 = 0 ∧ aux_sym_6445.up p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, aux_decl_141 (16 * k * aux_sym_608 g k) (aux_sym_6445.up p'.1) (2 • aux_sym_6445.up p.1) ∧
      aux_decl_141 (16 * k * aux_sym_608 g k) (aux_sym_6445.up p'.2) (2 • aux_sym_6445.up p.2)) ∧
    (∀ r ∈ Z, (∀ i, aux_sym_114 r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, aux_sym_9908 r x.2.1.2 p.1 p'.1 ∧ aux_sym_9908 r y.2.1.2 p.2 p'.2) ∧
    AuxNs2020 q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ AuxNs2020 q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : AuxNs5020 n g k f) : Decidable (auxDef_104 Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

def AuxNs2861.auxDef_281 (x : AuxNs2861 n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def finsetDef_373 (L : Finset (AuxNs5020 n g k f)) : Finset (AuxNs2861 n) :=
  {x ∈ L | ∀ y ∈ L, auxDef_104 Z κ q d x y → x.2.2.auxDef_281 ≤ y.2.2.auxDef_281}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def finsetSumDef_106 (B : ℕ) (ζ : aux_sym_5890 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (auxDef_1742 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → auxDef_13180 g k → aux_sym_5890 f) : Prop :=
  ∃ c : Finset _, (∀ a, aux_decl_141 q (aux_sym_6445.up a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ => finsetSumDef_4 f (finsetDef_325 B),
    AuxNs1716 k ζ y (aux_decl_108 f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (B : ℕ) (ζ : aux_sym_5890 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (auxDef_1742 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → auxDef_13180 g k → aux_sym_5890 f) :
    Decidable (finsetSumDef_106 κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def aux_sym_10824 (H B : ℕ) (ζ : aux_sym_5890 f) : Finset (AuxNs5020 n g k f) := (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (auxDef_1742 g (16 * k)) → Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : auxDef_13180 g k => finsetSumDef_4 f (finsetDef_325 B) |
    finsetSumDef_106 κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2), listDef_63 x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def finsetIUnionDef_3 (g k q d H B : ℕ) : Finset (Finset (AuxNs2861 n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => finsetSumDef_4 f (finsetDef_325 B)) ×ˢ finsetSumDef_4 f (finsetDef_325 B) | AuxNs55 T H B x.1 ∧
      x.2 ^ (2 * aux_sym_608 g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * aux_sym_608 g k ^ 2), x.2 ^ j ≠ 1}.image fun x =>
        finsetDef_373 (aux_decl_108 f B) x.1 q d (aux_sym_10824 g k x.1 q T δ H B x.2)

def finsetDef_200 (S : Finset (Finset (AuxNs2861 n))) : Finset (AuxNs2861 n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.auxDef_281 ≤ ∑ x ∈ o', 2 ^ x.auxDef_281}.biUnion id

def auxDef_13999 (b n S k : ℕ) : ℕ :=
  let B := AuxNs237.auxDef_5032 b n S (auxDef_9565 b k)
  let D := auxDef_6211 b n k B + n * B * (2 * auxDef_9565 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def finsetIUnionDef_2 (E b : ℕ) : Finset (AuxNs2861 n) :=
  let S := auxDef_5756 (b + n) (detSumDef_2 T δ b) E
  let q := (auxDef_9525 (b + n) S).factorial
  let d := 4 ^ auxDef_11887 (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (auxDef_4401 g q d).factorial
    let H := auxDef_13999 (b + n) (detSumDef_2 T δ b) S k + 2 * aux_sym_608 g k ^ 2
    finsetDef_200 (finsetIUnionDef_3 T δ g k q d H (auxDef_13322 T H))

def finsetDef_97 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (AuxNs2861 n) :=
  finsetIUnionDef_2 T δ (auxDef_1357 e C (b + n)) b

open SchemeGaloisNs

def numberFieldMatrixSumDef_4 : Prop := ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ (K : AuxStruct297) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (auxDef_281 β δ) →
      (∀ x ∈ finsetDef_97 T δ e C b, ∃ A : AuxNs4256 K, aux_decl_507 b (auxDef_281 β δ) A ∧ AuxNs5676 (x.aux_decl_158 β) A) ∧
        (∀ A : AuxNs4256 K, aux_decl_507 b (auxDef_281 β δ) A → ∃ x ∈ finsetDef_97 T δ e C b, AuxNs5676 (x.aux_decl_158 β) A) ∧
          ∀ x ∈ finsetDef_97 T δ e C b, ∀ y ∈ finsetDef_97 T δ e C b, ∀ A B : AuxNs4256 K,
            AuxNs5676 (x.aux_decl_158 β) A → AuxNs5676 (y.aux_decl_158 β) B → AuxNs6453 A B → x = y

end AuxNs4304.AuxNs2639
