import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2274

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

def submoduleDef_170 (hL : LinearRecurrenceNs64) (G : Finset (Place k F)) : Submodule k F where
  carrier := {f | ∀ P ∈ G, P.suppSumProdDef 0 f}
  add_mem' {a b} ha hb P hP := hL.artinGaloisDef_482 k F P 0 a b (ha P hP) (hb P hP)
  zero_mem' _ _ := Or.inl rfl
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def]
    simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hL.val_fld_270 c) (hf P hP)

theorem matrix_linear_prop_of_submodule_abs_lem (hL : LinearRecurrenceNs64) {G : Finset (Place k F)} {U : Submodule k F}
    (h : U ≤ submoduleDef_170 hL G) : ∀ n : ℕ, U ^ n ≤ submoduleDef_170 hL G
  | 0 => by
    rw [pow_zero, Submodule.one_le]
    intro P _
    simpa using P.artin_galois_eq_lem_1500 hL.val_fld_270 (1 : k)
  | n + 1 => by
    rw [pow_succ, Submodule.mul_le]
    intro a ha b hb P hP
    simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (matrix_linear_prop_of_submodule_abs_lem hL h n ha P hP) (h hb P hP)

def combinatoricsGraphDef_354 (hL : LinearRecurrenceNs64) {G : Finset (Place k F)} (M : Submodule k F) (hM : M ≤ submoduleDef_170 hL G) :
    M →ₗ[k] (↥G → k) where
  toFun f P := P.1.val f.1
  map_add' f g := by
    funext P
    exact P.1.artin_galois_mem_lem_22 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (hM f.2 P.1 P.2) (hM g.2 P.1 P.2)
  map_smul' c f := by
    funext P
    change P.1.val (c • f.1) = c * P.1.val f.1
    rw [Algebra.smul_def, P.1.artin_galois_mem_lem_24 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816
      (P.1.artin_galois_eq_lem_1500 hL.val_fld_270 c) (hM f.2 P.1 P.2),
      P.1.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816]

theorem prod_mem_lem_162 (hL : LinearRecurrenceNs64) (P : Place k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.suppSumProdDef 0 (f i)) :
    P.val (∏ i ∈ s, f i) = ∏ i ∈ s, P.val (f i) ∧ P.suppSumProdDef 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (1 : k)
    · simpa using P.artin_galois_eq_lem_1500 hL.val_fld_270 (1 : k)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.artin_galois_mem_lem_24 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 h3 h2, h1]
    exact ⟨rfl, by simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 h3 h2⟩

theorem matrix_linear_prop_lem_1620 (hL : LinearRecurrenceNs64) (X : Frame k F) {P : Place k F} (hP : X.K P = 0) {f : F}
    (hf : f ∈ X.R 2 0) : P.suppSumProdDef 0 f := by
  have h := (hL.val_fld_2362 k F ((2 : ℤ) • X.K + 0) f).mp hf P
  simpa [hP] using h

def sumDef_370 (S : Finset (Place k F)) : SchemesCurvesNs8 k F := ∑ P ∈ S, Finsupp.single P 1

omit [MatrixLinearNs232 k F] in
open Classical in
theorem matrix_linear_mem_lem_1178 (S : Finset (Place k F)) (P : Place k F) :
    sumDef_370 S P = if P ∈ S then 1 else 0 := by
  unfold sumDef_370
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem card_abs_eq_lem_14 (S : Finset (Place k F)) : (sumDef_370 S).deg_ne_lem = S.card := by
  classical
  unfold sumDef_370
  induction S using Finset.induction_on with
  | empty => simp [SchemesCurvesNs8.deg_ne_lem]
  | insert a s ha ih =>
    have h1 : SchemesCurvesNs8.deg_ne_lem (Finsupp.single a (1 : ℤ) : SchemesCurvesNs8 k F) = 1 := by
      unfold SchemesCurvesNs8.deg_ne_lem
      exact Finsupp.sum_single_index rfl
    rw [Finset.sum_insert ha, SchemesCurvesNs8.witt_subspace_le_lem_1044, ih, h1, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem matrix_linear_iff_lem_346 (hL : LinearRecurrenceNs64) (X : Frame k F) {S : Finset (Place k F)}
    (hK : ∀ P ∈ S, X.K P = 0) (f : F) :
    f ∈ matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 S) ↔ f ∈ X.R 2 0 ∧ ∀ P ∈ S, P.val f = 0 := by
  have hR : f ∈ X.R 2 0 ↔ ∀ P : Place k F, P.suppSumProdDef (-((2 : ℤ) * X.K P)) f := by
    rw [show X.R 2 0 = matrixDef_200 k ((2 : ℤ) • X.K + 0) from rfl, hL.val_fld_2362 k F]
    simp
  rw [hR, hL.val_fld_2362 k F]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    matrix_linear_mem_lem_1178]
  constructor
  · intro h
    refine ⟨fun P => P.sum_mem_lem_1812 ?_ (h P), fun P hP => ?_⟩
    · split_ifs <;> omega
    · have h1 := h P
      simp only [hP, ↓reduceIte, hK P hP] at h1
      apply P.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816
      rw [map_zero, sub_zero]
      exact P.sum_mem_lem_1812 (by norm_num) h1
  · rintro ⟨h, h0⟩ P
    by_cases hP : P ∈ S
    · have h2 := h P
      rw [hK P hP] at h2
      have h1 := P.matrix_linear_prop_lem_254 hL.val_fld_4816 (P.sum_mem_lem_1812 (by norm_num) h2)
      rw [h0 P hP, map_zero, sub_zero] at h1
      simp only [hP, ↓reduceIte, hK P hP]
      exact P.sum_mem_lem_1812 (by norm_num) h1
    · simpa [hP] using h P

theorem finrank_card_eq_lem_42 (hL : LinearRecurrenceNs64) (X : Frame k F) (S : Finset (Place k F))
    (hS : S.card + 2 < 2 * genus k F) :
    (finrank k (matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 S)) : ℤ) = 3 * genus k F - 3 - S.card := by
  have IsPolyCoeffNatDegLePred6 : ((2 : ℤ) • X.K - sumDef_370 S).deg_ne_lem = 2 * (2 * genus k F - 2) - S.card := by
    rw [SchemesCurvesNs8.tot_deg_le_of_mvpoly_poly_lem_258, SchemesCurvesNs8.matrix_linear_le_lem_708, hL.val_fld_2456 k F X, card_abs_eq_lem_14]
  rw [hL.val_fld_3828 k F _ (by rw [IsPolyCoeffNatDegLePred6]; omega), IsPolyCoeffNatDegLePred6]
  ring

open Classical in
theorem matrix_linear_eq_of_finrank_submodule_lem_2 (hL : LinearRecurrenceNs64) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (hU : U ≤ X.R 2 0) (hc : 3 * genus k F ≤ finrank k U + c + 3)
    (B G : Finset (Place k F)) (h_le_hyp_7698 : Disjoint B G) (hK : ∀ P ∈ B ∪ G, X.K P = 0)
    (hsize : B.card + G.card + 2 < 2 * genus k F) :
    ∃ Y : Submodule k (↥G → k), G.card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ u ∈ U, (∀ P ∈ B, P.val u = 0) ∧ ∀ P : ↥G, y P = P.1.val u := by
  have h_step_hyp_46810 : ∀ P ∈ B, X.K P = 0 := fun P hP => hK P (Finset.mem_union_left G hP)
  have hKG : ∀ P ∈ G, X.K P = 0 := fun P hP => hK P (Finset.mem_union_right B hP)
  have hR : X.R 2 0 = matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 ∅) := by
    simp [Frame.R, sumDef_370]
  have : FiniteDimensional k (X.R 2 0) := hL.val_fld_3990 k F _
  have : FiniteDimensional k (matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 B)) := hL.val_fld_3990 k F _
  have : FiniteDimensional k (matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 (B ∪ G))) := hL.val_fld_3990 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have h_step_hyp_37088 : matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 B) ≤ X.R 2 0 :=
    fun f hf => ((matrix_linear_iff_lem_346 hL X h_step_hyp_46810 f).mp hf).1
  have h_step_hyp_26278 : U ⊓ matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 B) ≤ submoduleDef_170 hL G :=
    fun f hf P hP => matrix_linear_prop_lem_1620 hL X (hKG P hP) (hU (Submodule.mem_inf.mp hf).1)
  let φ := combinatoricsGraphDef_354 hL _ h_step_hyp_26278
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · have det_exists_lem_30 : ∀ v : LinearMap.ker φ, (v.1.1 : F) ∈ matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 (B ∪ G)) := by
      intro v
      have hv1 := (matrix_linear_iff_lem_346 hL X h_step_hyp_46810 v.1.1).mp (Submodule.mem_inf.mp v.1.2).2
      refine (matrix_linear_iff_lem_346 hL X hK v.1.1).mpr ⟨hv1.1, fun P hP => ?_⟩
      rcases Finset.mem_union.mp hP with h_le_hyp_15198 | hPG
      · exact hv1.2 P h_le_hyp_15198
      · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨P, hPG⟩
    let ψ : LinearMap.ker φ →ₗ[k] matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 (B ∪ G)) :=
      LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.ker φ).subtype) det_exists_lem_30
    have hψ : Function.Injective ψ := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    have e1 := LinearMap.finrank_range_add_finrank_ker φ
    have e2 := LinearMap.finrank_le_finrank_of_injective hψ
    have matrix_linear_eq_lem_9940 := Submodule.finrank_sup_add_finrank_inf_eq U (matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 B))
    have matrix_linear_eq_lem_662 : finrank k ↥(U ⊔ matrixDef_200 k ((2 : ℤ) • X.K - sumDef_370 B)) ≤ finrank k (X.R 2 0) :=
      Submodule.finrank_mono (sup_le hU h_step_hyp_37088)
    have linear_recurrence_eq_lem_96 := finrank_card_eq_lem_42 hL X ∅ (by simp; omega)
    have f1 := finrank_card_eq_lem_42 hL X B (by omega)
    have f2 := finrank_card_eq_lem_42 hL X (B ∪ G) (by rw [Finset.card_union_of_disjoint h_le_hyp_7698]; omega)
    rw [← hR] at linear_recurrence_eq_lem_96
    rw [Finset.card_union_of_disjoint h_le_hyp_7698] at f2
    simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero] at linear_recurrence_eq_lem_96
    omega
  · intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨v.1, (Submodule.mem_inf.mp v.2).1,
      ((matrix_linear_iff_lem_346 hL X h_step_hyp_46810 v.1).mp (Submodule.mem_inf.mp v.2).2).2, fun P => rfl⟩

open Classical in
theorem card_eq_lem_298 {α : Type} (s : Finset α) (p : α → Prop) :
    (Finset.univ.filter fun x : ↥s => p x.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs2274
