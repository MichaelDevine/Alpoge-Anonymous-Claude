module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs228Part2
import Proofs.MatrixLinear.CoreArithmeticNs2342LineSumLe756Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs100
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section

def TensorLiouvilleStruct38 (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (matrixDef_726 v : ℤ) - 2 ^ d)

abbrev AlgClosureLoc10 (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def IsProdLePred14 {i d : ℕ} (φ : AlgClosureLoc10 i d → F) : ConvexMeasureNs1494 := ∏ j : Fin (i + 1), mono j (TensorLiouvilleStruct38 d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma tensor_liouville_le_lem_262 (hD : 2 ^ d ≤ D) (φ : AlgClosureLoc10 i d → F) : norm_integral_eq_of_measurable_lem D (IsProdLePred14 φ) ≤ 2 ^ (i + 1) := by
  have hD' : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
  simpa [IsProdLePred14] using CoreArithmeticNs2342.prod_le_lem_56 (D := D) (b := 1)
    (f := fun j : Fin (i + 1) => mono j (TensorLiouvilleStruct38 d fun t => φ (j, t))) fun j => by
      have h1 : ((matrixDef_726 fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ d * 2 := by
        exact_mod_cast (pow_succ 2 d) ▸ sum_lt_lem_102 fun t => φ (j, t)
      refine (abs_le_lem_1234 (abs_le.2 ⟨?_, ?_⟩)).trans_eq (pow_one 2).symm <;>
        simp only [TensorLiouvilleStruct38] <;> linarith [Nat.cast_nonneg (α := ℤ) (matrixDef_726 fun t => φ (j, t))]

lemma sum_prod_eq_lem_86 (φ : AlgClosureLoc10 i d → F) : WittSubspaceNs1200 0 (i + 1) (IsProdLePred14 φ) :=
  WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => supp_le_lem_18 _ (Nat.zero_le _) j.isLt

lemma sum_prod_eq_lem_2 {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = tensorLiouvilleDef_130 (∑ r, Finsupp.single (v r) (a r)) := by
  simp [mono, tensorLiouvilleDef_130, AddMonoidAlgebra.prod_single]

lemma tensor_liouville_lt_lem_30 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : ConvexMeasureNs1494) := by
  cases s <;> simp [mono]

def abelian_heights_le_lem_14 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def IsTensorLiouvilleLtPred2 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : AlgClosureLoc10 i d) : F := normDef_18 (d + 1) (abelian_heights_le_lem_14 d c p a.1) a.2

lemma tensor_liouville_eq_lem_594 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    matrixDef_726 (fun t => IsTensorLiouvilleLtPred2 d c p (j, t)) = abelian_heights_le_lem_14 d c p j := by
  show matrixDef_726 (normDef_18 (d + 1) (abelian_heights_le_lem_14 d c p j)) = _
  refine abs_le_lem_134 ?_
  rw [pow_succ]
  have := p.2.isLt
  induction j using Fin.lastCases with
  | last => simp only [abelian_heights_le_lem_14, Fin.snoc_last]; omega
  | cast j => have := (p.1 j).isLt; simp only [abelian_heights_le_lem_14, Fin.snoc_castSucc]; omega

lemma inj_eq_lem_188 (h : c + m < 2 ^ d) : (IsTensorLiouvilleLtPred2 (i := i) (m := m) d c).Injective := by
  intro p q hpq
  have key (j : Fin (i + 1)) : abelian_heights_le_lem_14 d c p j = abelian_heights_le_lem_14 d c q j := by
    rw [← tensor_liouville_eq_lem_594 h p j, ← tensor_liouville_eq_lem_594 h q j, hpq]
  have h1 (j : Fin i) := key j.castSucc
  have h2 := key (Fin.last i)
  simp only [abelian_heights_le_lem_14, Fin.snoc_castSucc, Fin.snoc_last] at h1 h2
  have := p.2.isLt
  have := q.2.isLt
  exact Prod.ext (funext fun j => Fin.ext (by have := h1 j; omega)) (Fin.ext (by omega))

lemma tensor_liouville_eq_lem_810 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    IsProdLePred14 (IsTensorLiouvilleLtPred2 d c p) = tensorLiouvilleDef_130 (injSumDef_4 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have hc : c ≤ 2 ^ d := by omega
  have hm : p.2.1 ≤ 2 ^ d := by have := p.2.isLt; omega
  simp only [IsProdLePred14, TensorLiouvilleStruct38, tensor_liouville_eq_lem_594 h, Fin.prod_univ_castSucc, abelian_heights_le_lem_14, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rw [sum_prod_eq_lem_2, injSumDef_4]
  congr 3
  · funext r
    congr 1
    push_cast [Nat.cast_sub hc]
    ring
  · push_cast [Nat.cast_sub hm]
    ring

theorem sum_prop_lem_32 {w : ConvexMeasureNs1494} (hD : 0 < D) (hn : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ m) (he : WittSubspaceNs1200 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (AlgClosureLoc10 i d → F) → SignType, TensorLiouvilleNs192 i (∑ φ, IsProdLePred14 φ * (β φ : ConvexMeasureNs1494)) w := by
  obtain ⟨b, hb⟩ := zmod_eq_of_measurable_lem (i := i) (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e matrix_linear_eq_zero_lem_1192 j hj => ⟨⟨j, (he e matrix_linear_eq_zero_lem_1192 j hj).2⟩, rfl⟩
  have hi := inj_eq_lem_188 (i := i) (m := m) h
  let β := Function.extend (IsTensorLiouvilleLtPred2 (i := i) (m := m) d (D * m)) (fun p => b p.1 p.2) fun _ => 0
  refine ⟨β, ?_⟩
  rw [← Fintype.sum_of_injective _ hi (fun p => IsProdLePred14 (IsTensorLiouvilleLtPred2 d (D * m) p) * ((b p.1 p.2 : SignType) : ConvexMeasureNs1494))
    (fun φ => IsProdLePred14 φ * (β φ : ConvexMeasureNs1494)) (fun φ hφ => by simp [β, Function.extend_apply' _ _ _ hφ])
    fun p => by simp [β, hi.extend_apply]]
  simpa only [Fintype.sum_prod_type, tensor_liouville_eq_lem_810 h, mul_assoc, ← tensor_liouville_lt_lem_30] using hb

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs100
