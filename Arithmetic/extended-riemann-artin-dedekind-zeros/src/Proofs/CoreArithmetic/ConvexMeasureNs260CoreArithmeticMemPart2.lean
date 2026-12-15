module

public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs260
open PlacedTensorLiouville.MatrixLinearNs370
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

section General
variable {e f g : TensorLiouvilleTellNs M} {A B : M.Sub Unit}

theorem core_arithmetic_mem_lem_720 (he : e * e = e) (h : A ≤ IsSubmoduleAbsExistsPred2 e) : A.matrixLinearDef_58 e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x :=
    fun x hx => funext ((CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_362 he).1 (h hx))
  exact le_antisymm (CoreArithmeticNs170.Sub.core_arithmetic_iff_lem_532.2 fun x hx => by rw [fix x hx]; exact hx)
    fun x hx => ⟨x, hx, fix x hx⟩

theorem core_arithmetic_iff_lem_846 : A ≤ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 f ⊥ ↔ A.matrixLinearDef_58 f = ⊥ :=
  (CoreArithmeticNs170.Sub.submodule_eq_lem_330 f A ⊥).symm.trans le_bot_iff

theorem card_le_lem_1120 (f : TensorLiouvilleTellNs M) (A B : M.Sub Unit) :
    ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub Unit) (A.matrixLinearDef_58 f) (B.matrixLinearDef_58 f) ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  have key : ∀ A B : M.Sub Unit, ConvexMeasureNs2062.rel (A.matrixLinearDef_58 f) (B.matrixLinearDef_58 f) ≤ ConvexMeasureNs2062.rel A B :=
    fun A B => by
      rw [ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ConvexMeasureNs2062.convex_measure_eq_zero_lem_872, ← CoreArithmeticNs170.Sub.core_arithmetic_eq_lem_20124]
      exact ConvexMeasureNs826.core_arithmetic_prop_lem_1832 f le_sup_right
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906, ConvexMeasureNs2062.convex_measure_le_lem_906]
  exact add_le_add (key A B) (key B A)

theorem tendsto_le_lem_20 (A B : M.Sub Unit) : ConvexMeasureNs2062.rel A B ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906]
  linarith [ConvexMeasureNs2062.convex_measure_le_lem_3808 B A]

theorem core_arithmetic_le_lem_5046 (h : B.matrixLinearDef_58 g = ⊥) (A : M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (A.matrixLinearDef_58 g) ≤ ConvexMeasureNs2062.rel A B := by
  have h₁ := ConvexMeasureNs826.convex_measure_eq_lem_1664 g A
  have h₂ := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (inf_le_inf_left A (core_arithmetic_iff_lem_846.2 h))
  show _ ≤ ConvexMeasureNs826.matrixLinearDef_900 A - ConvexMeasureNs826.matrixLinearDef_900 (A ⊓ B)
  linarith

theorem core_arithmetic_le_lem_5460 (he : e * e = e) (f : TensorLiouvilleTellNs M) :
    ConvexMeasureNs826.artinGaloisDef_56 (f - e) ≤ ConvexMeasureNs2062.rel (IsSubmoduleAbsExistsPred2 f) (IsSubmoduleAbsExistsPred2 e) + ConvexMeasureNs2062.rel (IsSubmoduleAbsExistsPred2 (1 - f)) (IsSubmoduleAbsExistsPred2 (1 - e)) := by
  have matrix_linear_eq_zero_lem_1192 : IsIdempotentElem e := he
  rw [show f - e = (1 - e) * f + -(e * (1 - f)) by noncomm_ring]
  refine (ConvexMeasureNs826.convex_measure_le_lem_3422 _ _).trans ?_
  rw [ConvexMeasureNs826.convex_measure_le_lem_2446, ← convex_measure_eq_lem_6448, ← convex_measure_eq_lem_6448, convex_measure_le_lem_2714, convex_measure_le_lem_2714]
  exact add_le_add (core_arithmetic_le_lem_5046 (by rw [← convex_measure_le_lem_2714, matrix_linear_eq_zero_lem_1192.one_sub_mul_self, convex_measure_iff_lem_114]) _)
    (core_arithmetic_le_lem_5046 (by rw [← convex_measure_le_lem_2714, matrix_linear_eq_zero_lem_1192.mul_one_sub_self, convex_measure_iff_lem_114]) _)

theorem matrix_linear_le_lem_1882 (f g h : TensorLiouvilleTellNs M) : ConvexMeasureNs826.artinGaloisDef_56 (f - h) ≤ ConvexMeasureNs826.artinGaloisDef_56 (f - g) + ConvexMeasureNs826.artinGaloisDef_56 (g - h) := by
  have := ConvexMeasureNs826.convex_measure_le_lem_3422 (f - g) (g - h)
  rwa [sub_add_sub_cancel] at this

theorem core_arithmetic_le_lem_5700 (f g : TensorLiouvilleTellNs M) : ConvexMeasureNs826.artinGaloisDef_56 (f - g) = ConvexMeasureNs826.artinGaloisDef_56 (g - f) := by
  rw [← neg_sub, ConvexMeasureNs826.convex_measure_le_lem_2446]

theorem core_arithmetic_le_lem_1156 (c : K) (f : TensorLiouvilleTellNs M) : ConvexMeasureNs826.artinGaloisDef_56 (c • f) ≤ ConvexMeasureNs826.artinGaloisDef_56 f :=
  ConvexMeasureNs826.core_arithmetic_le_lem_1328 (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1816 c f ⊤)
end General

variable (G : CoreArithmeticNs506 M) {φ ψ : TensorLiouvilleTellNs M} {S T : M.Sub Unit}

def coreArithmeticDef_1254 (φ : TensorLiouvilleTellNs M) : TensorLiouvilleTellNs M := (G.sum_eq_zero_lem_4 fun i => G.π i * φ).choose

theorem core_arithmetic_eq_lem_24318 (φ : TensorLiouvilleTellNs M) (i : ℤ) : coreArithmeticDef_1254 G φ * G.π i = G.π i * φ * G.π i :=
  (G.sum_eq_zero_lem_4 fun i => G.π i * φ).choose_spec i

theorem core_arithmetic_eq_zero_lem_142 : coreArithmeticDef_1254 G 1 = 1 :=
  G.convex_measure_eq_lem_644 fun i => by simp [core_arithmetic_eq_lem_24318, G.idem]

theorem core_arithmetic_eq_zero_lem_972 : coreArithmeticDef_1254 G 0 = 0 :=
  G.convex_measure_eq_lem_644 fun i => by simp [core_arithmetic_eq_lem_24318]

theorem core_arithmetic_eq_lem_4790 (φ ψ : TensorLiouvilleTellNs M) : coreArithmeticDef_1254 G (φ + ψ) = coreArithmeticDef_1254 G φ + coreArithmeticDef_1254 G ψ :=
  G.convex_measure_eq_lem_644 fun i => by simp [core_arithmetic_eq_lem_24318, add_mul, mul_add]

theorem core_arithmetic_eq_lem_24406 (φ ψ : TensorLiouvilleTellNs M) : coreArithmeticDef_1254 G (φ - ψ) = coreArithmeticDef_1254 G φ - coreArithmeticDef_1254 G ψ :=
  G.convex_measure_eq_lem_644 fun i => by simp [core_arithmetic_eq_lem_24318, sub_mul, mul_sub]

theorem core_arithmetic_eq_zero_lem_996 (c : K) (φ : TensorLiouvilleTellNs M) : coreArithmeticDef_1254 G (c • φ) = c • coreArithmeticDef_1254 G φ :=
  G.convex_measure_eq_lem_644 fun i => by simp [core_arithmetic_eq_lem_24318, smul_mul_assoc, mul_smul_comm]

theorem core_arithmetic_eq_zero_lem_220 (i : ℤ) : G.π i * G.card_abs_prod_le_lem (Set.Ici (i + 1)) = 0 :=
  G.convex_measure_eq_lem_644 fun j => by
    rw [mul_assoc, G.supp_mem_lem_88, zero_mul]
    split_ifs with h
    · exact G.matrix_linear_eq_zero_lem_1342 _ _ (by simp only [Set.mem_Ici] at h; omega)
    · exact mul_zero _

private theorem core_arithmetic_eq_lem_24876 (i : ℤ) : G.card_abs_prod_le_lem (Set.Ici i) = G.π i + G.card_abs_prod_le_lem (Set.Ici (i + 1)) := by
  rw [← G.convex_measure_mem_lem_306, sub_add_cancel]

variable {G} in
theorem core_arithmetic_eq_zero_lem_58 (h : ∀ i, Stab φ (G.suppSumProdDef i)) (i : ℤ) :
    G.π i * φ * G.card_abs_prod_le_lem (Set.Ici i) = G.π i * φ * G.π i := by
  have fix : G.card_abs_prod_le_lem (Set.Ici (i + 1)) * (φ * G.card_abs_prod_le_lem (Set.Ici (i + 1))) =
      φ * G.card_abs_prod_le_lem (Set.Ici (i + 1)) := by
    rw [← convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 _), convex_measure_le_lem_2714, ← G.convex_measure_eq_lem_3070]
    exact h _
  rw [core_arithmetic_eq_lem_24876, mul_add, mul_assoc _ φ (G.card_abs_prod_le_lem _), ← fix, ← mul_assoc, ← mul_assoc,
    core_arithmetic_eq_zero_lem_220, zero_mul, zero_mul, add_zero]

variable {G} in
theorem core_arithmetic_eq_lem_16086 (h : ∀ i, Stab φ (G.suppSumProdDef i)) (h' : ∀ i, Stab ψ (G.suppSumProdDef i)) :
    coreArithmeticDef_1254 G (φ * ψ) = coreArithmeticDef_1254 G φ * coreArithmeticDef_1254 G ψ :=
  G.convex_measure_eq_lem_644 fun i => by
    have fix : G.card_abs_prod_le_lem (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
      rw [← convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 _), convex_measure_le_lem_2714, ← G.convex_measure_eq_lem_3070]
      exact (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 ψ (G.convex_measure_le_lem_3404 le_rfl)).trans (h' i)
    rw [mul_assoc, core_arithmetic_eq_lem_24318, core_arithmetic_eq_lem_24318]
    simp only [← mul_assoc]
    rw [core_arithmetic_eq_lem_24318, ← core_arithmetic_eq_zero_lem_58 h]
    simp only [mul_assoc, fix]

def abs_exists_lem_108 (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.suppSumProdDef i).matrixLinearDef_58 (G.π i)
def IsCoreArithmeticLePred284 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, abs_exists_lem_108 G S i

theorem core_arithmetic_le_lem_6040 (h : S ≤ T) : IsCoreArithmeticLePred284 G S ≤ IsCoreArithmeticLePred284 G T :=
  iSup_mono fun _ => CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (inf_le_inf_right _ h)

theorem core_arithmetic_eq_lem_6430 (i : ℤ) : G.suppSumProdDef i ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 (G.π i) ⊥ = G.suppSumProdDef (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.mono_eq_lem_60 (by omega)) (core_arithmetic_iff_lem_846.2 ?_))
  · have hA : (G.suppSumProdDef i ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 (G.π i) ⊥).matrixLinearDef_58 (G.π i) = ⊥ := core_arithmetic_iff_lem_846.1 inf_le_right
    refine (core_arithmetic_mem_lem_720 (G.convex_measure_eq_lem_302 _) (inf_le_left.trans (G.convex_measure_eq_lem_3070 i).le)).ge.trans ?_
    rw [core_arithmetic_eq_lem_24876, G.convex_measure_eq_lem_3070 (i + 1)]
    exact (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 _ _ _).trans (sup_le (hA.le.trans bot_le) (convex_measure_le_lem_1290 _ _))
  · rw [G.convex_measure_eq_lem_3070, ← convex_measure_le_lem_2714, core_arithmetic_eq_zero_lem_220, convex_measure_iff_lem_114]

theorem core_arithmetic_eq_lem_8102 (S : M.Sub Unit) (i : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 (abs_exists_lem_108 G S i) = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef i) - ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef (i + 1)) := by
  have := ConvexMeasureNs826.convex_measure_eq_lem_1664 (G.π i) (S ⊓ G.suppSumProdDef i)
  rw [inf_assoc, core_arithmetic_eq_lem_6430] at this
  unfold abs_exists_lem_108
  linarith

theorem core_arithmetic_mem_lem_762 (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    ConvexMeasureNs826.matrixLinearDef_900 (⨆ i ∈ Set.Ico a b, abs_exists_lem_108 G S i) = ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef a) - ConvexMeasureNs826.matrixLinearDef_900 (S ⊓ G.suppSumProdDef b) := by
  induction b, h using Int.leInduction with
  | base => simp [ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  | succ b hab ih =>
    have e : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
    have hd : abs_exists_lem_108 G S b ⊓ (⨆ i ∈ Set.Ico a b, abs_exists_lem_108 G S i) = ⊥ :=
      le_bot_iff.1 ((inf_le_inf ((convex_measure_le_lem_1290 _ _).trans (G.convex_measure_le_lem_3404 le_rfl))
        (iSup₂_le fun i hi => (convex_measure_le_lem_1290 _ _).trans (G.convex_measure_le_lem_3292 hi.2))).trans
        (G.convex_measure_prop_lem_14 b).inf_eq_bot.le)
    have := ConvexMeasureNs826.convex_measure_eq_lem_6674 (abs_exists_lem_108 G S b) (⨆ i ∈ Set.Ico a b, abs_exists_lem_108 G S i)
    rw [hd, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, core_arithmetic_eq_lem_8102, ih] at this
    rw [e, iSup_insert]
    linarith

theorem mono_mem_lem_2 (S : M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (IsCoreArithmeticLePred284 G S) = ConvexMeasureNs826.matrixLinearDef_900 S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-(n : ℤ)) n, abs_exists_lem_108 G S i :=
    fun m n h => biSup_mono fun i hi => by simp only [Set.mem_Ico] at hi ⊢; omega
  have sup : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-(n : ℤ)) n, abs_exists_lem_108 G S i = IsCoreArithmeticLePred284 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup (abs_exists_lem_108 G S) i)
      (iSup_le fun i => le_iSup_of_le (i.natAbs + 1)
        (le_iSup₂_of_le (f := fun i _ => abs_exists_lem_108 G S i) i (by simp only [Set.mem_Ico]; omega) le_rfl))
  have top : ⨆ n : ℕ, G.suppSumProdDef (-(n : ℤ)) = ⊤ :=
    top_le_iff.1 (G.convex_measure_eq_lem_5078.ge.trans
      (iSup_le fun i => le_iSup_of_le i.natAbs (G.mono_eq_lem_60 (by omega))))
  have bot : ⨅ n : ℕ, G.suppSumProdDef n = ⊥ :=
    le_bot_iff.1 ((le_iInf fun i : ℤ => iInf_le_of_le i.toNat (G.mono_eq_lem_60 (by omega)) :
      ⨅ n : ℕ, G.suppSumProdDef n ≤ ⨅ i : ℤ, G.suppSumProdDef i).trans G.integrable_eq_lem_238.le)
  have dir : Monotone fun n : ℕ => G.suppSumProdDef (-(n : ℤ)) := fun m n h => G.mono_eq_lem_60 (by omega)
  have hS : ⨆ n : ℕ, S ⊓ G.suppSumProdDef (-(n : ℤ)) = S := by
    rw [← CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 dir.directed_le S, top, inf_top_eq]
  have hB : ⨅ n : ℕ, S ⊓ G.suppSumProdDef n = ⊥ := by rw [← inf_iInf, bot, inf_bot_eq]
  have t₁ := CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 mono
  have t₂ := CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (fun m n h => inf_le_inf_left S (dir h) :
    Monotone fun n : ℕ => S ⊓ G.suppSumProdDef (-(n : ℤ)))
  have t₃ := CoreArithmeticExtendNs4.tendsto_eq_lem_404 (fun m n h => inf_le_inf_left S (G.mono_eq_lem_60 (by omega)) :
    Antitone fun n : ℕ => S ⊓ G.suppSumProdDef n)
  rw [sup] at t₁
  rw [hS] at t₂
  rw [hB] at t₃
  have := tendsto_nhds_unique t₁ ((t₂.sub t₃).congr fun n => (core_arithmetic_mem_lem_762 G S (by omega)).symm)
  change ConvexMeasureNs826.matrixLinearDef_900 _ = ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 ⊥ at this
  rwa [ConvexMeasureNs826.convex_measure_eq_zero_lem_754, sub_zero] at this

variable {G} in
theorem core_arithmetic_eq_lem_21758 (h : ∀ i, Stab (G.π i) S) : IsCoreArithmeticLePred284 G S = S :=
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 (iSup_le fun i => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ inf_le_left).trans (h i))
    (mono_mem_lem_2 G S).ge

variable {G} in
theorem core_arithmetic_le_lem_456 (h : ∀ i, Stab φ (G.suppSumProdDef i)) (S : M.Sub Unit) :
    (IsCoreArithmeticLePred284 G S).matrixLinearDef_58 (coreArithmeticDef_1254 G φ) ≤ IsCoreArithmeticLePred284 G (S.matrixLinearDef_58 φ) := by
  unfold IsCoreArithmeticLePred284
  rw [ConvexMeasureNs826.core_arithmetic_eq_lem_25566]
  refine iSup_mono fun i => ?_
  have fix := core_arithmetic_mem_lem_720 (G.convex_measure_eq_lem_302 (Set.Ici i))
    (inf_le_right.trans (G.convex_measure_eq_lem_3070 i).le : S ⊓ G.suppSumProdDef i ≤ _)
  simp only [abs_exists_lem_108]
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, core_arithmetic_eq_lem_24318, ← core_arithmetic_eq_zero_lem_58 h, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128, fix, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128]
  exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _
    (le_inf (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ inf_le_left) ((CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ inf_le_right).trans (h i)))

variable {G} in
theorem core_arithmetic_le_lem_5010 (h : ∀ i, Stab φ (G.suppSumProdDef i)) : IsSubmoduleAbsExistsPred2 (coreArithmeticDef_1254 G φ) ≤ IsCoreArithmeticLePred284 G (IsSubmoduleAbsExistsPred2 φ) := by
  have := core_arithmetic_le_lem_456 h ⊤
  rwa [core_arithmetic_eq_lem_21758 (S := ⊤) fun _ => le_top] at this

variable {G} in
theorem core_arithmetic_le_lem_2442 (h : ∀ i, Stab φ (G.suppSumProdDef i)) : ConvexMeasureNs826.artinGaloisDef_56 (coreArithmeticDef_1254 G φ) ≤ ConvexMeasureNs826.artinGaloisDef_56 φ :=
  (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (core_arithmetic_le_lem_5010 h)).trans (mono_mem_lem_2 G _).le

variable {G} in
theorem core_arithmetic_eq_lem_13524 {u : (TensorLiouvilleTellNs M)ˣ} (h : ∀ i, Stab u.1 (G.suppSumProdDef i))
    (h' : ∀ i, Stab u⁻¹.1 (G.suppSumProdDef i)) (S : M.Sub Unit) :
    (IsCoreArithmeticLePred284 G S).matrixLinearDef_58 (coreArithmeticDef_1254 G u.1) = IsCoreArithmeticLePred284 G (S.matrixLinearDef_58 u.1) := by
  let v : (TensorLiouvilleTellNs M)ˣ := ⟨coreArithmeticDef_1254 G u.1, coreArithmeticDef_1254 G u⁻¹.1,
    by rw [← core_arithmetic_eq_lem_16086 h h', u.mul_inv, core_arithmetic_eq_zero_lem_142], by rw [← core_arithmetic_eq_lem_16086 h' h, u.inv_mul, core_arithmetic_eq_zero_lem_142]⟩
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (core_arithmetic_le_lem_456 h S) ?_
  rw [mono_mem_lem_2, convex_measure_prop_lem_414 u, ← mono_mem_lem_2 G S]
  exact (convex_measure_prop_lem_414 v _).ge

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs260
