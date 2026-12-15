module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs228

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
  refine (abs_prod_le_lem_24 _ _).trans ?_
  have h : ∀ j : Fin (i + 1), norm_integral_eq_of_measurable_lem D (mono j (TensorLiouvilleStruct38 d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine abs_le_lem_1234 ?_
    have h1 : ((matrixDef_726 fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast sum_lt_lem_102 _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (matrixDef_726 fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [TensorLiouvilleStruct38]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => convex_measure_eq_zero_lem_728 _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma sum_prod_eq_lem_86 (φ : AlgClosureLoc10 i d → F) : WittSubspaceNs1200 0 (i + 1) (IsProdLePred14 φ) :=
  WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun j _ => supp_le_lem_18 _ (Nat.zero_le _) j.2

lemma sum_prod_eq_lem_2 {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = tensorLiouvilleDef_130 (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = tensorLiouvilleDef_130 (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [tensorLiouvilleDef_130, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, tensorLiouvilleDef_130, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma tensor_liouville_lt_lem_30 (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : ConvexMeasureNs1494) := by
  cases s <;> simp [mono]

def abelian_heights_le_lem_14 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def IsTensorLiouvilleLtPred2 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : AlgClosureLoc10 i d) : F := normDef_18 (d + 1) (abelian_heights_le_lem_14 d c p a.1) a.2

lemma tensor_liouville_eq_lem_594 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    matrixDef_726 (fun t => IsTensorLiouvilleLtPred2 d c p (j, t)) = abelian_heights_le_lem_14 d c p j := by
  refine abs_le_lem_134 (n := d + 1) (k := abelian_heights_le_lem_14 d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [abelian_heights_le_lem_14, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [abelian_heights_le_lem_14, Fin.snoc_castSucc]; omega

lemma inj_eq_lem_188 (h : c + m < 2 ^ d) : (IsTensorLiouvilleLtPred2 (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, abelian_heights_le_lem_14 d c p j = abelian_heights_le_lem_14 d c q j := fun j => by rw [← tensor_liouville_eq_lem_594 h, ← tensor_liouville_eq_lem_594 h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [abelian_heights_le_lem_14] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [abelian_heights_le_lem_14, Fin.snoc_last] at h1
    omega

lemma tensor_liouville_eq_lem_810 (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    IsProdLePred14 (IsTensorLiouvilleLtPred2 d c p) = tensorLiouvilleDef_130 (injSumDef_4 Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [IsProdLePred14, TensorLiouvilleStruct38, tensor_liouville_eq_lem_594 h, Fin.prod_univ_castSucc, abelian_heights_le_lem_14, Fin.snoc_last, Fin.snoc_castSucc, injSumDef_4, ← sum_prod_eq_lem_2]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem sum_prop_lem_32 {w : ConvexMeasureNs1494} (hD : 0 < D) (hn : norm_integral_eq_of_measurable_lem D w ≤ 2 ^ m) (he : WittSubspaceNs1200 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (AlgClosureLoc10 i d → F) → SignType, TensorLiouvilleNs192 i (∑ φ, IsProdLePred14 φ * (β φ : ConvexMeasureNs1494)) w := by
  obtain ⟨b, hb⟩ := zmod_eq_of_measurable_lem (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (IsTensorLiouvilleLtPred2 d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (IsTensorLiouvilleLtPred2 d (D * m)) (inj_eq_lem_188 h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(inj_eq_lem_188 h).extend_apply, tensor_liouville_eq_lem_810 h, tensor_liouville_lt_lem_30 i (b p.1 p.2), mul_assoc]

end
end PlacedTensorLiouville.PlaquetteModels.TensorLiouvilleNs100
