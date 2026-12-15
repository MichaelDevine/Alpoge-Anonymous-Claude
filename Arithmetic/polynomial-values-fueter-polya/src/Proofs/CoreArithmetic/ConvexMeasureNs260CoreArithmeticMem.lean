module

public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansion

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs260
open PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section General
variable {e f g : TensorLiouvilleTellNs M} {A B : M.Sub Unit}

theorem core_arithmetic_mem_lem_720 (he : e * e = e) (h : A ≤ IsSubmoduleAbsExistsPred2 e) : A.matrixLinearDef_58 e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_362 he).1 (h hx))
  exact le_antisymm (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_532.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem core_arithmetic_iff_lem_846 : A ≤ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 f ⊥ ↔ A.matrixLinearDef_58 f = ⊥ := by
  rw [← le_bot_iff]
  exact ((CoreArithmeticNs170.Sub.submodule_eq_lem_330 f) A ⊥).symm

theorem card_le_lem_862 (f : TensorLiouvilleTellNs M) (A B : M.Sub Unit) :
    ConvexMeasureNs2062.rel (L := M.Sub Unit) (A.matrixLinearDef_58 f) (B.matrixLinearDef_58 f) ≤ ConvexMeasureNs2062.rel A B := by
  rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ← CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_20124]
  exact ConvexMeasureNs826.core_arithmetic_prop_lem_1832 f le_sup_right

theorem card_le_lem_1120 (f : TensorLiouvilleTellNs M) (A B : M.Sub Unit) :
    ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub Unit) (A.matrixLinearDef_58 f) (B.matrixLinearDef_58 f) ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_le_lem_906]
  exact add_le_add (card_le_lem_862 f A B) (card_le_lem_862 f B A)

theorem tendsto_le_lem_20 (A B : M.Sub Unit) : ConvexMeasureNs2062.rel A B ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906]
  exact le_add_of_nonneg_right (ConvexMeasureNs2062.convex_measure_le_lem_3808 B A)

theorem core_arithmetic_le_lem_5046 (h : B.matrixLinearDef_58 g = ⊥) (A : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (A.matrixLinearDef_58 g) ≤ ConvexMeasureNs2062.rel A B := by
  have ker := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (inf_le_inf_left A (core_arithmetic_iff_lem_846.2 h))
  rw [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  linarith [ConvexMeasureNs826.convex_measure_eq_lem_1664 g A]

theorem core_arithmetic_le_lem_5460 (he : e * e = e) (f : TensorLiouvilleTellNs M) :
    ConvexMeasureNs826.artinGaloisDef_56 (f - e) ≤ ConvexMeasureNs2062.rel (IsSubmoduleAbsExistsPred2 f) (IsSubmoduleAbsExistsPred2 e) + ConvexMeasureNs2062.rel (IsSubmoduleAbsExistsPred2 (1 - f)) (IsSubmoduleAbsExistsPred2 (1 - e)) := by
  have matrix_linear_eq_zero_lem_1192 : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by noncomm_ring
  rw [split]
  refine (ConvexMeasureNs826.convex_measure_le_lem_3422 _ _).trans (add_le_add ?_ ?_)
  · rw [← convex_measure_eq_lem_6448, convex_measure_le_lem_2714]
    exact core_arithmetic_le_lem_5046 (by rw [← convex_measure_le_lem_2714, matrix_linear_eq_zero_lem_1192.one_sub_mul_self, convex_measure_iff_lem_114]) _
  · rw [ConvexMeasureNs826.convex_measure_le_lem_2446, ← convex_measure_eq_lem_6448, convex_measure_le_lem_2714]
    exact core_arithmetic_le_lem_5046 (by rw [← convex_measure_le_lem_2714, matrix_linear_eq_zero_lem_1192.mul_one_sub_self, convex_measure_iff_lem_114]) _

theorem matrix_linear_le_lem_1882 (f g h : TensorLiouvilleTellNs M) : ConvexMeasureNs826.artinGaloisDef_56 (f - h) ≤ ConvexMeasureNs826.artinGaloisDef_56 (f - g) + ConvexMeasureNs826.artinGaloisDef_56 (g - h) := by
  simpa only [sub_add_sub_cancel] using ConvexMeasureNs826.convex_measure_le_lem_3422 (f - g) (g - h)

theorem core_arithmetic_le_lem_5700 (f g : TensorLiouvilleTellNs M) : ConvexMeasureNs826.artinGaloisDef_56 (f - g) = ConvexMeasureNs826.artinGaloisDef_56 (g - f) := by rw [← neg_sub, ConvexMeasureNs826.convex_measure_le_lem_2446]

theorem core_arithmetic_le_lem_1156 (c : K) (f : TensorLiouvilleTellNs M) : ConvexMeasureNs826.artinGaloisDef_56 (c • f) ≤ ConvexMeasureNs826.artinGaloisDef_56 f :=
  ConvexMeasureNs826.core_arithmetic_le_lem_1328 (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 c f ⊤)
end General

variable (G : CoreArithmeticNs506 M) {φ ψ : TensorLiouvilleTellNs M} {S T : M.Sub Unit}

def coreArithmeticDef_1254 (φ : TensorLiouvilleTellNs M) : TensorLiouvilleTellNs M := (G.sum_eq_zero_lem_4 fun i => G.π i * φ).choose

theorem core_arithmetic_eq_lem_24318 (φ : TensorLiouvilleTellNs M) (i : ℤ) : coreArithmeticDef_1254 G φ * G.π i = G.π i * φ * G.π i :=
  (G.sum_eq_zero_lem_4 fun i => G.π i * φ).choose_spec i

theorem core_arithmetic_eq_zero_lem_142 : coreArithmeticDef_1254 G 1 = 1 := G.convex_measure_eq_lem_644 fun i => by rw [core_arithmetic_eq_lem_24318, mul_one, G.idem, one_mul]

theorem core_arithmetic_eq_zero_lem_972 : coreArithmeticDef_1254 G 0 = 0 := G.convex_measure_eq_lem_644 fun i => by simp [core_arithmetic_eq_lem_24318]

theorem core_arithmetic_eq_lem_4790 (φ ψ : TensorLiouvilleTellNs M) : coreArithmeticDef_1254 G (φ + ψ) = coreArithmeticDef_1254 G φ + coreArithmeticDef_1254 G ψ := G.convex_measure_eq_lem_644 fun i => by
  simp only [core_arithmetic_eq_lem_24318, add_mul, mul_add]

theorem core_arithmetic_eq_lem_24406 (φ ψ : TensorLiouvilleTellNs M) : coreArithmeticDef_1254 G (φ - ψ) = coreArithmeticDef_1254 G φ - coreArithmeticDef_1254 G ψ := G.convex_measure_eq_lem_644 fun i => by
  simp only [core_arithmetic_eq_lem_24318, sub_mul, mul_sub]

theorem core_arithmetic_eq_zero_lem_996 (c : K) (φ : TensorLiouvilleTellNs M) : coreArithmeticDef_1254 G (c • φ) = c • coreArithmeticDef_1254 G φ := G.convex_measure_eq_lem_644 fun i => by
  simp only [core_arithmetic_eq_lem_24318, smul_mul_assoc, mul_smul_comm]

theorem core_arithmetic_eq_zero_lem_220 (i : ℤ) : G.π i * G.card_abs_prod_le_lem (Set.Ici (i + 1)) = 0 := G.convex_measure_eq_lem_644 fun j => by
  rw [mul_assoc, G.supp_mem_lem_88, zero_mul]
  split_ifs with h
  exacts [G.matrix_linear_eq_zero_lem_1342 i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem core_arithmetic_eq_lem_10576 {i : ℤ} (h : Stab φ (G.suppSumProdDef i)) :
    G.card_abs_prod_le_lem (Set.Ici i) * (φ * G.card_abs_prod_le_lem (Set.Ici i)) = φ * G.card_abs_prod_le_lem (Set.Ici i) := by
  rw [← convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 _), convex_measure_le_lem_2714, ← G.convex_measure_eq_lem_3070]
  exact h

variable {G} in
theorem core_arithmetic_eq_zero_lem_58 (h : ∀ i, Stab φ (G.suppSumProdDef i)) (i : ℤ) : G.π i * φ * G.card_abs_prod_le_lem (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.card_abs_prod_le_lem (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← core_arithmetic_eq_lem_10576 (h (i + 1)), ← mul_assoc, core_arithmetic_eq_zero_lem_220, zero_mul]
  rw [← sub_zero (G.π i * φ * G.card_abs_prod_le_lem (Set.Ici i)), ← zero, ← mul_sub, G.convex_measure_mem_lem_306]

variable {G} in
theorem core_arithmetic_eq_lem_16086 (h : ∀ i, Stab φ (G.suppSumProdDef i)) (h' : ∀ i, Stab ψ (G.suppSumProdDef i)) :
    coreArithmeticDef_1254 G (φ * ψ) = coreArithmeticDef_1254 G φ * coreArithmeticDef_1254 G ψ := G.convex_measure_eq_lem_644 fun i => by
  have up : G.card_abs_prod_le_lem (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 _), convex_measure_le_lem_2714, ← G.convex_measure_eq_lem_3070]
    exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 ψ (G.convex_measure_le_lem_3404 le_rfl)).trans (h' i)
  calc coreArithmeticDef_1254 G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [core_arithmetic_eq_lem_24318, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← core_arithmetic_eq_zero_lem_58       h, mul_assoc _ (G.card_abs_prod_le_lem _), up]
    _ = coreArithmeticDef_1254 G φ * coreArithmeticDef_1254 G ψ * G.π i := by rw [mul_assoc (coreArithmeticDef_1254 G φ), core_arithmetic_eq_lem_24318, ← core_arithmetic_eq_lem_24318]; simp only [mul_assoc]

def abs_exists_lem_108 (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.suppSumProdDef i).matrixLinearDef_58 (G.π i)
def IsCoreArithmeticLePred284 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, abs_exists_lem_108 G S i

theorem core_arithmetic_le_lem_6040 (h : S ≤ T) : IsCoreArithmeticLePred284 G S ≤ IsCoreArithmeticLePred284 G T :=
  iSup_mono fun _ => CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (inf_le_inf_right _ h)

theorem core_arithmetic_le_lem_2708 (S : M.Sub Unit) (i : ℤ) : abs_exists_lem_108 G S i ≤ IsSubmoduleAbsExistsPred2 (G.π i) := convex_measure_le_lem_1290 _ _

theorem core_arithmetic_eq_lem_6430 (i : ℤ) : G.suppSumProdDef i ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 (G.π i) ⊥ = G.suppSumProdDef (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.mono_eq_lem_60 (by omega)) (core_arithmetic_iff_lem_846.2 ?_))
  · set A := G.suppSumProdDef i ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 (G.π i) ⊥
    have fix : A.matrixLinearDef_58 (G.card_abs_prod_le_lem (Set.Ici i)) = A := core_arithmetic_mem_lem_720 (G.convex_measure_eq_lem_302 _) (inf_le_left.trans (G.convex_measure_eq_lem_3070 i).le)
    rw [← fix, eq_add_of_sub_eq (G.convex_measure_mem_lem_306 i), G.convex_measure_eq_lem_3070 (i + 1)]
    refine (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 _ _ A).trans (sup_le ?_ (convex_measure_le_lem_1290 _ _))
    exact (core_arithmetic_iff_lem_846.1 inf_le_right).trans_le bot_le
  · rw [G.convex_measure_eq_lem_3070, ← convex_measure_le_lem_2714, core_arithmetic_eq_zero_lem_220, convex_measure_iff_lem_114]

theorem core_arithmetic_eq_lem_8102 (S : M.Sub Unit) (i : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 (abs_exists_lem_108 G S i) = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef i) - ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef (i + 1)) := by
  rw [ConvexMeasureNs826.convex_measure_eq_lem_1664 (G.π i) (S ⊓ G.suppSumProdDef i), inf_assoc, core_arithmetic_eq_lem_6430, add_sub_cancel_right, abs_exists_lem_108]

theorem core_arithmetic_mem_lem_762 (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    ConvexMeasureNs826.matrixLinearDef_900 (⨆ i ∈ Set.Ico a b, abs_exists_lem_108 G S i) = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef a) - ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef b) := by
  induction b, h using Int.leInduction with
  | base => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have lin_indep_submodule_disjoint_exists_lem : abs_exists_lem_108 G S b ⊓ ⨆ i ∈ Set.Ico a b, abs_exists_lem_108 G S i = ⊥ :=
      ((G.convex_measure_prop_lem_14 b).disjoint.mono ((core_arithmetic_le_lem_2708 G S b).trans (G.convex_measure_le_lem_3404 le_rfl))
        (iSup₂_le fun i hi => (core_arithmetic_le_lem_2708 G S i).trans (G.convex_measure_le_lem_3292 hi.2))).eq_bot
    have add := ConvexMeasureNs826.convex_measure_eq_lem_6674 (abs_exists_lem_108 G S b) (⨆ i ∈ Set.Ico a b, abs_exists_lem_108 G S i)
    rw [lin_indep_submodule_disjoint_exists_lem, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, add_zero, ih, core_arithmetic_eq_lem_8102] at add
    rw [ins, iSup_insert, add]
    ring

theorem mono_mem_lem_2 (S : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (IsCoreArithmeticLePred284 G S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, abs_exists_lem_108 G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, abs_exists_lem_108 G S i = IsCoreArithmeticLePred284 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.suppSumProdDef i := fun _ _ h => inf_le_inf_left S (G.mono_eq_lem_60 h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.suppSumProdDef (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.suppSumProdDef (-n) := fun _ _ h => G.mono_eq_lem_60 (by omega)
    have top : ⨆ n : ℕ, G.suppSumProdDef (-n) = ⊤ := top_le_iff.1 (G.convex_measure_eq_lem_5078.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.mono_eq_lem_60 (by omega))))
    have := CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (a := fun n : ℕ => S ⊓ G.suppSumProdDef (-n)) fun _ _ h => anti (by omega)
    rwa [← CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.suppSumProdDef n)) atTop (𝓝 0) := by
    have := CoreArithmeticExtendNs4.tendsto_eq_lem_404 anti
    rw [← inf_iInf, G.integrable_eq_lem_238, inf_bot_eq, CoreArithmeticExtendNs4.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, ConvexMeasureNs826.convex_measure_eq_lem_1920, ← core_arithmetic_mem_lem_762 G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem core_arithmetic_eq_lem_21758 (h : ∀ i, Stab (G.π i) S) : IsCoreArithmeticLePred284 G S = S :=
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 (iSup_le fun i => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ inf_le_left).trans (h i)) (mono_mem_lem_2 G S).ge

theorem core_arithmetic_le_lem_4160 : IsCoreArithmeticLePred284 G ⊤ = ⊤ := core_arithmetic_eq_lem_21758 fun _ => le_top

variable {G} in
theorem core_arithmetic_le_lem_456 (h : ∀ i, Stab φ (G.suppSumProdDef i)) (S : M.Sub Unit) :
    (IsCoreArithmeticLePred284 G S).matrixLinearDef_58 (coreArithmeticDef_1254 G φ) ≤ IsCoreArithmeticLePred284 G (S.matrixLinearDef_58 φ) := by
  rw [IsCoreArithmeticLePred284, ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.suppSumProdDef i).matrixLinearDef_58 (G.card_abs_prod_le_lem (Set.Ici i)) = S ⊓ G.suppSumProdDef i :=
    core_arithmetic_mem_lem_720 (G.convex_measure_eq_lem_302 _) (inf_le_right.trans (G.convex_measure_eq_lem_3070 i).le)
  rw [abs_exists_lem_108, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, core_arithmetic_eq_lem_24318, ← core_arithmetic_eq_zero_lem_58 h, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, fix, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
  exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (le_inf (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ inf_le_left)
    ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 φ inf_le_right).trans (h i)))

variable {G} in
theorem core_arithmetic_le_lem_5010 (h : ∀ i, Stab φ (G.suppSumProdDef i)) : IsSubmoduleAbsExistsPred2 (coreArithmeticDef_1254 G φ) ≤ IsCoreArithmeticLePred284 G (IsSubmoduleAbsExistsPred2 φ) := by
  simpa only [core_arithmetic_le_lem_4160, IsSubmoduleAbsExistsPred2] using core_arithmetic_le_lem_456 h ⊤

variable {G} in
theorem core_arithmetic_le_lem_2442 (h : ∀ i, Stab φ (G.suppSumProdDef i)) : ConvexMeasureNs826.artinGaloisDef_56 (coreArithmeticDef_1254 G φ) ≤ ConvexMeasureNs826.artinGaloisDef_56 φ :=
  (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (core_arithmetic_le_lem_5010 h)).trans_eq (mono_mem_lem_2 G _)

variable {G} in
theorem core_arithmetic_eq_lem_13524 {u : (TensorLiouvilleTellNs M)ˣ} (h : ∀ i, Stab u.1 (G.suppSumProdDef i)) (h' : ∀ i, Stab u⁻¹.1 (G.suppSumProdDef i))
    (S : M.Sub Unit) : (IsCoreArithmeticLePred284 G S).matrixLinearDef_58 (coreArithmeticDef_1254 G u.1) = IsCoreArithmeticLePred284 G (S.matrixLinearDef_58 u.1) := by
  let v : (TensorLiouvilleTellNs M)ˣ := ⟨coreArithmeticDef_1254 G u.1, coreArithmeticDef_1254 G u⁻¹.1, by rw [← core_arithmetic_eq_lem_16086 h h', Units.mul_inv, core_arithmetic_eq_zero_lem_142],
    by rw [← core_arithmetic_eq_lem_16086 h' h, Units.inv_mul, core_arithmetic_eq_zero_lem_142]⟩
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (core_arithmetic_le_lem_456 h S) ?_
  rw [mono_mem_lem_2, convex_measure_prop_lem_414 u, ← mono_mem_lem_2 G S]
  exact (convex_measure_prop_lem_414 v _).ge

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs260
