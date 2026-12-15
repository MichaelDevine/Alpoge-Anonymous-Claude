import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableEq1130

namespace CoreArithmeticNs2522.AbelianHeightsNs4.ConvexMeasureNs2232

open Finset WittSubspaceNs1178 LinearRecurrenceNs142.LinearRecurrenceNatNs8

open private computable_eq_lem_1238 from Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct552

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k t : α → ℕ}

theorem computable_sum_mem_lem_10 {f : α → ℕ → ℕ → ℕ} (ht : Computable t)
    (hf : Computable fun x : α × ℕ × ℕ => f x.1 x.2.1 x.2.2) :
    Computable fun x => ∑ g ∈ range (t x + 1), ∑ k ∈ range (t x + 1), f x g k :=
  show Computable fun x => ((List.range (t x + 1)).map fun g => ((List.range (t x + 1)).map (f x g)).sum).sum from
    computable_eq_lem_1308 (map (computable_eq_lem_14 (computable_eq_lem_30 ht)) (computable_eq_lem_1308 (map (computable_eq_lem_14 (computable_eq_lem_30 (ht.comp .fst)))
      (hf.comp ((Computable.fst.comp .fst).pair ((Computable.snd.comp .fst).pair .snd))))))

variable (he : Computable₂ e) (hC : Computable₂ C) (hg : Computable g) (hN : Computable N) (hd : Computable d)
include he hC hg hN hd

theorem computable_exists_lem_40 : Computable fun x => coreArithmeticDef_1068 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, coreArithmeticDef_1504⟩ : ∃ r, Computable r ∧ ∀ x, coreArithmeticDef_2872 (g x) (N x) (d x) = r x :=
    ⟨_, computable_eq_lem_260 hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, mvpoly_poly_eq_lem_1066⟩ : ∃ c, Computable c ∧ ∀ x, coreArithmeticDef_538 (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := coreArithmeticDef_538) (CombinatoricsGraphNs334.computable_eq_lem_1332.comp computable_eq_lem_1238) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, coreArithmeticDef_430⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, wittSubspaceDef_880 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_eq_lem_812 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (wittSubspaceDef_612 (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computable_eq_lem_1130 he).comp .snd ((computable_eq_lem_778 hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      IsMvpolyPolyNeZeroPred (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computable_eq_lem_536 hg hN (computable_eq_lem_1308 (map (computable_eq_lem_14 (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, coreArithmeticDef_1410⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, computable_eq_lem_1308 (map (h := fun x n => C x.2 n) (computable_eq_lem_14 (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [coreArithmeticDef_1068, coreArithmeticDef_1504, mvpoly_poly_eq_lem_1066, coreArithmeticDef_430, eT, em, coreArithmeticDef_1410]
  fun_prop

theorem computable_exists_lem_12 : Computable fun x => abelianHeightsDef_560 e C (g x) (N x) (d x) := by
  obtain ⟨r, hr, coreArithmeticDef_1504⟩ : ∃ r, Computable r ∧ ∀ x, coreArithmeticDef_2872 (g x) (N x) (d x) = r x :=
    ⟨_, computable_eq_lem_260 hg hN hd, fun _ => rfl⟩
  obtain ⟨D, hD, coreArithmeticDef_430⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, wittSubspaceDef_880 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_eq_lem_812 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨S, hS, coreArithmeticDef_1410⟩ : ∃ S, Computable S ∧ ∀ x, coreArithmeticDef_1068 e C (g x) (N x) (d x) = S x :=
    ⟨_, computable_exists_lem_40 he hC hg hN hd, fun _ => rfl⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82, eZ⟩ : ∃ Z, Computable Z ∧ ∀ x, abelianHeightsDef_184 (3 ^ (1 + S x * 2 + 4 ^ g x * d x + d x)) = Z x :=
    ⟨_, computable_eq_lem_736.comp (by fun_prop), fun _ => rfl⟩
  simp only [abelianHeightsDef_560, coreArithmeticDef_1504, coreArithmeticDef_430, coreArithmeticDef_1410, eZ]
  exact add (computable_eq_lem_1308 (map (computable_eq_lem_14 (add hd (.const 1))) hD)) (add (.const 1) IsConvexMeasureExistsPred82)

omit he hC hN in
theorem computable_eq_lem_230 (hk : Computable k) : Computable fun x => abelianHeightsDef_752 (g x) (k x) (d x) := by
  unfold abelianHeightsDef_752 coreArithmeticDef_2762 coreArithmeticDef_1530
  fun_prop

attribute [local irreducible] Computable

omit hg hN in
theorem computable_eq_lem_1112 (ht : Computable t) : Computable fun x => sumDef_592 e C (d x) (t x) := by
  unfold sumDef_592
  refine mul (.const 2) (factorial_2 (computable_sum_mem_lem_10 (f := fun x g k =>
    (abelianHeightsDef_560 e C g (2 * coreArithmeticDef_1530 g) (abelianHeightsDef_752 g k (d x)) + 2) * (2 * coreArithmeticDef_1530 g) ^ 2) ht ?_))
  have hN : Computable fun x : α × ℕ × ℕ => 2 * coreArithmeticDef_1530 x.2.1 := by
    unfold coreArithmeticDef_1530
    fun_prop
  have hD := computable_eq_lem_230 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  have hT := computable_exists_lem_12 he hC (Computable.fst.comp .snd) hN hD
  exact mul (add hT (.const 2)) (pow hN (.const 2))

omit hg hN in
theorem computable_eq_lem_182 (ht : Computable t) : Computable fun x => sumDef_154 e C (d x) (t x) := by
  unfold sumDef_154
  refine computable_sum_mem_lem_10 (f := fun x g k => (coreArithmeticDef_1352 (abelianHeightsDef_752 g k (d x)) + 2 * 64 ^ g + 2) *
    (((16 * (2 * coreArithmeticDef_1530 g * k) ^ 2) ^ g) ^ 2 + (4 ^ g * abelianHeightsDef_752 g k (d x) + 2) *
      coreArithmeticDef_522 e C g (2 * coreArithmeticDef_1530 g) (abelianHeightsDef_752 g k (d x))) *
    (abelianHeightsDef_752 g k (d x) * (2 * coreArithmeticDef_1530 g) ^ 2) + abelianHeightsDef_752 g k (d x)) ht ?_
  have hN : Computable fun x : α × ℕ × ℕ => 2 * coreArithmeticDef_1530 x.2.1 := by
    unfold coreArithmeticDef_1530
    fun_prop
  have hD := computable_eq_lem_230 (Computable.fst.comp .snd) (hd.comp .fst) (Computable.snd.comp .snd)
  obtain ⟨M, hM, core_arithmetic_le_lem_5014⟩ : ∃ M, Computable M ∧ ∀ x : α × ℕ × ℕ,
      coreArithmeticDef_522 e C x.2.1 (2 * coreArithmeticDef_1530 x.2.1) (abelianHeightsDef_752 x.2.1 x.2.2 (d x.1)) = M x :=
    ⟨_, computable_eq_lem_444 (Computable.fst.comp .snd) hN he hC hD, fun _ => rfl⟩
  obtain ⟨S, hS, coreArithmeticDef_1410⟩ : ∃ S, Computable S ∧ ∀ x : α × ℕ × ℕ,
      coreArithmeticDef_1352 (abelianHeightsDef_752 x.2.1 x.2.2 (d x.1)) = S x :=
    ⟨_, computable_eq_lem_978.comp hD, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ x : α × ℕ × ℕ, abelianHeightsDef_752 x.2.1 x.2.2 (d x.1) = L x := ⟨_, hD, fun _ => rfl⟩
  obtain ⟨V, hV, coreArithmeticDef_2818⟩ : ∃ V, Computable V ∧ ∀ x : α × ℕ × ℕ, 2 * coreArithmeticDef_1530 x.2.1 = V x := ⟨_, hN, fun _ => rfl⟩
  simp only [core_arithmetic_le_lem_5014, coreArithmeticDef_1410]
  simp only [eL, coreArithmeticDef_2818]
  fun_prop

omit hg hN hd in
theorem computable_eq_lem_1120 : Computable₂ (abelianHeightsDef_26 e C) := by
  have hT := computable_eq_lem_1112 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  have hL := computable_eq_lem_182 (α := (ℕ × ℕ) × ℕ × ℕ × ℕ) he hC (Computable.snd.comp .fst)
    (t := fun q => 8 * q.1.1 + q.2.1) (by fun_prop)
  obtain ⟨T, hT, eT⟩ : ∃ T, Computable T ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, sumDef_592 e C q.1.2 (8 * q.1.1 + q.2.1) = T q :=
    ⟨_, hT, fun _ => rfl⟩
  obtain ⟨L, hL, eL⟩ : ∃ L, Computable L ∧ ∀ q : (ℕ × ℕ) × ℕ × ℕ × ℕ, sumDef_154 e C q.1.2 (8 * q.1.1 + q.2.1) = L q :=
    ⟨_, hL, fun _ => rfl⟩
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ × ℕ => witt_subspace_prop_lem_522 e C q.1.2 (8 * q.1.1) q.2 := by
    simp only [witt_subspace_prop_lem_522, eT, eL, coreArithmeticDef_1506, wittSubspaceDef_174]
    fun_prop
  have it : Computable fun a : ℕ × ℕ => (witt_subspace_prop_lem_522 e C a.2 (8 * a.1))^[8 * a.1 + 1] (1, 1, 1) :=
    iterate step (by fun_prop) (.const _)
  unfold Computable₂ abelianHeightsDef_26 abelianHeightsDef_484
  exact mul (mul (.const 128) (add .snd (.const 1))) (snd (snd it))

end CoreArithmeticNs2522.AbelianHeightsNs4.ConvexMeasureNs2232
