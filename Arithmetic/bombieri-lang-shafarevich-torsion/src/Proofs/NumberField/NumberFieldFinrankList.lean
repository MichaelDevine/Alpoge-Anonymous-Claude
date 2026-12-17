import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly11
import Proofs.Computability.Computable42
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank7

namespace AuxNs4304.AuxNs237

open SchemeGaloisNs NumberField AuxNs5712 AuxNs5799 AuxNs4254 Height

def sumDef_48 (H : ℕ) : ℕ := ((listDef_27 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def auxDef_5756 (b n E : ℕ) : ℕ :=
  let Y := auxDef_5311 E * (auxDef_12525 b n * (auxDef_12525 b n).factorial + auxDef_12525 b n + 1)
  auxDef_6014 ((sumDef_48 (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def auxDef_3089 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (auxDef_5010 (t * t)).factorial * (auxDef_5010 (t * t)).factorial

def auxDef_2851 (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * auxDef_7805 (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

def auxDef_2535 (t : ℕ) : ℕ := (auxDef_5711 (auxDef_2851 t)).factorial * t.factorial * t.factorial

def auxDef_3869 (t : ℕ) : ℕ := auxDef_2535 (t + (16 ^ t) ^ t * 16)

def auxDef_9525 (b S : ℕ) : ℕ := auxDef_3869 (auxDef_3089 (S + 16 * b) + 2 * b)

def aux_decl_505 (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def auxDef_8602 (t : ℕ) : ℕ := aux_decl_505 (auxDef_7730 t) + t * t

def aux_sym_8016 (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def auxDef_1604 (n : ℕ) : ℕ := 3 ^ (aux_sym_8016 (n + 8) + n)

def auxDef_3945 (b S k : ℕ) : ℕ :=
  auxDef_1604 (auxDef_6245 (b + 8 + k.factorial) + S + (9 * b + (auxDef_8602 (S + 16 * b + k)).factorial))

def auxDef_5032 (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (auxDef_5311 D * (n * n.factorial + n + 1)) + (auxDef_743 (b + t) +
    3 ^ (auxDef_5311 (auxDef_743 (b + t)) * (n * n.factorial + n + 1))) + (auxDef_3945 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + aux_sym_8016 B

def auxDef_12437 (b n S : ℕ) : ℕ := auxDef_6211 b n (auxDef_9525 b S).factorial
  (auxDef_5032 b n S (auxDef_9565 b (auxDef_9525 b S).factorial))

def auxDef_13821 (b n S : ℕ) : ℕ :=
  let k := (auxDef_9525 b S).factorial
  let B := auxDef_5032 b n S (auxDef_9565 b k)
  let D := auxDef_6211 b n k B + n * B * (2 * auxDef_9565 b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def sumDef_70 (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := auxDef_6245 (b + 8 * auxDef_8533 g + k.factorial) + auxDef_3945 b S k + (g + g + 1 + 8 * auxDef_8533 g)
  listSumDef_2 g (8 * auxDef_8533 g) (3 ^ (aux_sym_8016 Y + Y)) * 2 ^ k.factorial ^ (g + g)

def auxDef_8678 (n : ℕ) : ℕ := sumDef_48 (auxDef_2691 n) * n ^ sumDef_48 (auxDef_2691 n)

def auxDef_137 (b n S : ℕ) : ℕ :=
  sumDef_70 b S (auxDef_9525 b S) * auxDef_8678 (3 ^ (2 * b * (2 * b)) + n + 3)

structure aux_sym_388 (b n S : ℕ) : Prop where
  aux_sym_7840 : numberFieldFinrankRingHomDef_20 b n fun F => ∀ χ, AuxNs947 χ →
    ∃ P, AuxNs1974 F.complex P (auxDef_9525 b S).factorial ∧ ∀ s, AuxNs3118 (F.law s) (χ s) P P
  equations : ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K), Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    auxDef_3244 b n A → AuxNs5695 (auxDef_12437 b n S) (logHeight₁ · ≤ auxDef_12437 b n S) A
  aux_sym_2098 : ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K), 2 ≤ n → Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → auxDef_3244 b n A →
      ∃ m, ∃ c : AuxNs5881 (dim A) (auxDef_9525 b S).factorial m,
        c.AuxNs91 K n ∧ c.aux_sym_270 (auxDef_13821 b n S) ∧ c.AuxNs566 A
  classes : ∀ g ≤ b, AuxNs4185 g (min b n) n (auxDef_137 b n S)

def auxDef_10899 : Prop :=
  ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ b n E, auxDef_1357 e C b ≤ E → aux_sym_388 b n (auxDef_5756 b n E)

end AuxNs4304.AuxNs237
