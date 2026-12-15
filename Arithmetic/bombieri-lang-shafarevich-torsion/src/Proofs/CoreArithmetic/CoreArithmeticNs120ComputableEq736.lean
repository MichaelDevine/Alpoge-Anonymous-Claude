import Proofs.AbelianHeights.CoreArithmeticNs120AbelianHeights184

namespace CoreArithmeticNs2522.CoreArithmeticNs120

open ArtinGaloisNs2628 MatrixLinearNs2430 CoreArithmeticNs2488
open private computable_eq_lem_1202 from Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableEq1202

attribute [local irreducible] Computable

attribute [local fun_prop] computable_eq_lem_782 computable_eq_lem_78 computable_eq_lem_864
  computable_eq_lem_940 computable_eq_lem_726 computable_eq_lem_262 computable_eq_lem_1202

@[fun_prop] theorem computable_eq_lem_736 : Computable abelianHeightsDef_184 :=
  ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_1308 (ArtinGaloisNs790.LinearRecurrenceNatNs8.map computable_eq_lem_1242 (ArtinGaloisNs790.LinearRecurrenceNatNs8.computable_eq_lem_26 .snd))

@[fun_prop] theorem computable_eq_lem_786 : Computable coreArithmeticDef_1256 := by
  unfold coreArithmeticDef_1256
  fun_prop

@[fun_prop] theorem computable_eq_lem_320 : Computable coreArithmeticDef_1242 := by
  unfold coreArithmeticDef_1242
  fun_prop

@[fun_prop] theorem computable_eq_lem_976 : Computable IsFinrankNeZeroPred := by
  unfold IsFinrankNeZeroPred
  fun_prop

@[fun_prop] theorem computable_eq_lem_134 : Computable abelianHeightsDef_206 := by
  unfold abelianHeightsDef_206
  fun_prop

@[fun_prop] theorem computable_eq_lem_84 : Computable abelianHeightsDef_196 := by
  unfold abelianHeightsDef_196
  fun_prop

@[fun_prop] theorem computable_eq_lem_974 : Computable abelianHeightsDef_176 := by
  unfold abelianHeightsDef_176
  fun_prop

@[fun_prop] theorem computable_eq_lem_192 : Computable abelianHeightsDef_100 := by
  unfold abelianHeightsDef_100
  fun_prop

@[fun_prop] theorem computable_eq_lem_214 : Computable abelianHeightsDef_622 := by
  unfold abelianHeightsDef_622
  fun_prop

@[fun_prop] theorem computable_eq_lem_104 : Computable polynomialRingsDef_148 := by
  unfold polynomialRingsDef_148
  fun_prop

@[fun_prop] theorem computable_eq_lem_166 : Computable artinGaloisDef_1252 := by
  unfold artinGaloisDef_1252
  fun_prop

@[fun_prop] theorem computable_eq_lem_1196 : Computable IsFinrankCardExistsPred4 := by
  unfold IsFinrankCardExistsPred4
  fun_prop

@[fun_prop] theorem computable_eq_lem_1094 : Computable abelianHeightsDef_542 := by
  unfold abelianHeightsDef_542
  fun_prop

variable {α : Type} [Primcodable α] {b n S k : α → ℕ} (hb : Computable b) (hS : Computable S)
include hb hS

@[fun_prop] theorem computable_eq_lem_954 : Computable fun a => IsDiscrFinrankMatrixExistsPred8 (b a) (S a) := by
  unfold IsDiscrFinrankMatrixExistsPred8
  fun_prop

@[fun_prop] theorem computable_eq_lem_420 : Computable fun a => wittSubspaceDef_174 (b a) (S a) := by
  unfold wittSubspaceDef_174
  fun_prop

@[fun_prop] theorem computable_eq_lem_816 : Computable fun a => abelianHeightsDef_662 (b a) (S a) := by
  unfold abelianHeightsDef_662
  fun_prop

@[fun_prop] theorem computable_eq_lem_834 : Computable fun a => abelianHeightsDef_582 (b a) (S a) := by
  unfold abelianHeightsDef_582
  fun_prop

@[fun_prop] theorem computable_eq_lem_202 : Computable fun a => abelianHeightsDef_578 (b a) (S a) := by
  unfold abelianHeightsDef_578 abelianHeightsDef_264
  fun_prop

@[fun_prop] theorem computable_eq_lem_114 (hk : Computable k) : Computable fun a => abelianHeightsDef_268 (b a) (S a) (k a) := by
  unfold abelianHeightsDef_268 abelianHeightsDef_538
  fun_prop

@[fun_prop] theorem computable_eq_lem_648 (hk : Computable k) : Computable fun a => IsFinrankExistsPred2 (b a) (S a) (k a) := by
  simp only [IsFinrankExistsPred2, ← abelianHeightsDef_184.eq_1]
  fun_prop

@[fun_prop] theorem computable_eq_lem_336 (hk : Computable k) :
    Computable fun a => sumDef_202 (b a) (S a) (k a) := by
  have s : ∀ m (f : ℕ → ℕ), ∑ g ∈ .range m, f g = ((List.range m).map f).sum := fun _ _ => rfl
  simp only [sumDef_202, s]
  fun_prop

variable (hn : Computable n)
include hn

@[fun_prop] theorem computable_eq_lem_64 : Computable fun a => abelianHeightsDef_378 (b a) (n a) (S a) := by
  simp only [abelianHeightsDef_378]
  fun_prop

@[fun_prop] theorem computable_eq_lem_1056 (hk : Computable k) :
    Computable fun a => IsAbelianHeightsNeZeroPred42 (b a) (n a) (k a) (S a) := by
  unfold IsAbelianHeightsNeZeroPred42
  fun_prop

@[fun_prop] theorem computable_eq_lem_1144 (hk : Computable k) :
    Computable fun a => abelianHeightsDef_336 (b a) (n a) (S a) (k a) := by
  have u : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + abelianHeightsDef_622 B := by fun_prop
  have v : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConst x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by fun_prop
  have d : Computable fun a => (((16 * k a) ^ 2) ^ (2 * b a)).factorial * b a + (16 * k a) ^ 2 := by fun_prop
  have w : Computable fun a => abelianHeightsDef_268 (b a) (S a) (k a) + (b a + b a + 1 + k a) := by fun_prop
  simpa only [abelianHeightsDef_336] using u.comp (ArtinGaloisNs790.LinearRecurrenceNatNs8.add (ArtinGaloisNs790.LinearRecurrenceNatNs8.add (v.comp (hn.pair d))
    (v.comp (hn.pair (computable_eq_lem_976.comp (ArtinGaloisNs790.LinearRecurrenceNatNs8.add hb hk))))) w)

theorem computable_eq_lem_1352 : Computable fun a => abelianHeightsDef_748 (b a) (n a) (S a) := by
  unfold abelianHeightsDef_748
  fun_prop

theorem computable_eq_lem_1054 : Computable fun a => abelianHeightsDef_838 (b a) (n a) (S a) := by
  have k := ArtinGaloisNs790.LinearRecurrenceNatNs8.factorial_2 (computable_eq_lem_202 hb hS)
  have l := computable_eq_lem_834 hb k
  have B := computable_eq_lem_1144 hb hS hn l
  have D := ArtinGaloisNs790.LinearRecurrenceNatNs8.add (ArtinGaloisNs790.LinearRecurrenceNatNs8.add (computable_eq_lem_1056 hb B hn k)
    (ArtinGaloisNs790.LinearRecurrenceNatNs8.mul (ArtinGaloisNs790.LinearRecurrenceNatNs8.mul hn B) (ArtinGaloisNs790.LinearRecurrenceNatNs8.mul (.const 2) (ArtinGaloisNs790.LinearRecurrenceNatNs8.pow l (.const 2))))) B
  have u : Computable fun H => (H * H) ^ H * 2 ^ H * H ^ H + H := by fun_prop
  simpa only [abelianHeightsDef_838] using
    ArtinGaloisNs790.LinearRecurrenceNatNs8.add (u.comp (ArtinGaloisNs790.LinearRecurrenceNatNs8.pow (.const 3) (ArtinGaloisNs790.LinearRecurrenceNatNs8.mul D D))) (ArtinGaloisNs790.LinearRecurrenceNatNs8.add (ArtinGaloisNs790.LinearRecurrenceNatNs8.add k D) D)

theorem computable_eq_lem_106 : Computable fun a => abelianHeightsDef_6 (b a) (n a) (S a) := by
  unfold abelianHeightsDef_6
  fun_prop

end CoreArithmeticNs2522.CoreArithmeticNs120
