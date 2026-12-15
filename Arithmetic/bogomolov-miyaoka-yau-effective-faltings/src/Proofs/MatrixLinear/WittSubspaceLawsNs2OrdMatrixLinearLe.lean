import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical


namespace MatrixLinearOrdNs

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (hC : LinearRecurrenceNs64)
include hC

theorem matrix_linear_le_lem_176 {P : Place k F} {m n : ℤ} {a b : F} (ha : P.suppSumProdDef m a) (hb : P.suppSumProdDef n b) :
    P.suppSumProdDef (m + n) (a * b) := by
  by_cases h0 : a = 0
  · left; simp [h0]
  by_cases h1 : b = 0
  · left; simp [h1]
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  right
  rw [hC.val_eq_lem_308 k F P a b h0 h1]
  omega

theorem artin_galois_eq_lem_1500 (P : Place k F) (c : k) : P.suppSumProdDef 0 (algebraMap k F c) := by
  by_cases h : c = 0
  · left; simp [h]
  · right; rw [hC.val_fld_270 k F P c h]

theorem matrix_linear_eq_lem_7612 (P : Place k F) : P.suppSumProdDef 0 (1 : F) := by
  simpa using artin_galois_eq_lem_1500 hC P 1

omit hC [MatrixLinearNs232 k F] in
theorem sum_mem_lem_1812 {P : Place k F} {m n : ℤ} {a : F} (h : P.suppSumProdDef n a) (hmn : m ≤ n) : P.suppSumProdDef m a :=
  h.imp id (fun h => le_trans hmn h)

theorem matrix_linear_eq_lem_9004 {P : Place k F} {n : ℤ} {a : F} (h : P.suppSumProdDef n a) : P.suppSumProdDef n (-a) := by
  have := matrix_linear_le_lem_176 hC (artin_galois_eq_lem_1500 hC P (-1 : k)) h
  simpa using this

theorem matrix_linear_eq_lem_4472 {P : Place k F} {n : ℤ} {a b : F} (ha : P.suppSumProdDef n a) (hb : P.suppSumProdDef n b) :
    P.suppSumProdDef n (a - b) := by
  rw [sub_eq_add_neg]; exact hC.artinGaloisDef_482 k F P n _ _ ha (matrix_linear_eq_lem_9004 hC hb)

theorem abs_eq_lem_1306 {P : Place k F} {n : ℤ} {a : F} (h : P.suppSumProdDef n a) (i : ℕ) :
    P.suppSumProdDef (i * n) (a ^ i) := by
  induction i with
  | zero => simpa using matrix_linear_eq_lem_7612 hC P
  | succ i ih =>
    rw [pow_succ]
    convert matrix_linear_le_lem_176 hC ih h using 1
    push_cast; ring

theorem prod_mem_lem_92 {P : Place k F} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.suppSumProdDef 0 (f i)) : P.suppSumProdDef 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (P.suppSumProdDef 0) (fun a b ha hb => by simpa using matrix_linear_le_lem_176 hC ha hb)
    (matrix_linear_eq_lem_7612 hC P) h

theorem sum_mem_lem_1008 {P : Place k F} {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.suppSumProdDef n (f i)) : P.suppSumProdDef n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (P.suppSumProdDef n) (fun a b ha hb => hC.artinGaloisDef_482 k F P n a b ha hb) (Or.inl rfl) h

theorem matrix_linear_eq_lem_226 {P : Place k F} {a : F} {c : k} (h : P.suppSumProdDef 1 (a - algebraMap k F c)) :
    P.val a = c := by
  have hex : ∃ c : k, P.suppSumProdDef 1 (a - algebraMap k F c) := ⟨c, h⟩
  have core_arithmetic_eq_lem_15176 : P.val a = Classical.choose hex := by
    simp [Place.val, hex]
  have hs := Classical.choose_spec hex
  rw [core_arithmetic_eq_lem_15176]
  by_contra coeff_ne_zero_of_val_lem
  have h2 : P.suppSumProdDef 1 (algebraMap k F (c - Classical.choose hex)) := by
    have := matrix_linear_eq_lem_4472 hC hs h
    convert this using 1
    simp [map_sub]
  rcases h2 with h2 | h2
  · apply coeff_ne_zero_of_val_lem
    have := (algebraMap k F).injective (h2.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · rw [hC.val_fld_270 k F P _ (sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem))] at h2
    omega

theorem artin_galois_eq_zero_lem_6 {P : Place k F} {a : F} (h : P.suppSumProdDef 1 a) : P.val a = 0 :=
  matrix_linear_eq_lem_226 hC (by simpa using h)

end Ord


section WittSubspaceWeightsNs4

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (hC : LinearRecurrenceNs64)
  (hV : Val.CoreArithmeticNs134) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : MatrixLinearNs118 X b)
include hC

omit [MatrixLinearNs232 k K] in
theorem matrix_linear_prop_lem_1658 [MatrixLinearNs232 k K] {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : Place k K) :
    y.suppSumProdDef (-((w : ℤ) * X.K y)) φ := by
  have := (hC.val_fld_2362 k K ((w : ℤ) • X.K + 0) φ).mp hφ y
  simpa using this

include hV hb

theorem artin_galois_prop_lem_626 (w : ℕ) (y : Place k K) (hy : y.suppSumProdDef 0 X.x) :
    y.suppSumProdDef ((w : ℤ) * X.K y) (derivDef_8 X b ^ w) := by
  obtain ⟨-, -, -, -, h_step_hyp_30152⟩ := hV.coreArithmeticDef_992 k K X s b hb
  have h1 : y.suppSumProdDef 1 (X.x - algebraMap k K (y.val X.x)) := hC.val_fld_4816 k K y _ hy
  obtain ⟨-, -, hK, h_le_hyp_9416, h_ne_hyp_92⟩ := (h_step_hyp_30152 y).2 _ h1
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hc
    have h_step_hyp_28732 : derivDef_8 X b = (X.x - algebraMap k K (b i0)) *
        ∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i)) :=
      (Finset.mul_prod_erase Finset.univ (fun i => X.x - algebraMap k K (b i))
        (Finset.mem_univ i0)).symm
    have hf : y.suppSumProdDef (X.K y + 1) (X.x - algebraMap k K (b i0)) := by
      right; rw [matrix_linear_eq_zero_lem_1390, hK]; omega
    have hr : y.suppSumProdDef 0 (∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i))) := by
      apply prod_mem_lem_92 hC
      intro i hi
      right
      rw [h_ne_hyp_92 (b i) (fun h => (Finset.mem_erase.mp hi).1 (hb.inj (h.trans matrix_linear_eq_zero_lem_1390.symm)))]
    have hd : y.suppSumProdDef (X.K y + 1) (derivDef_8 X b) := by
      rw [h_step_hyp_28732]; simpa using matrix_linear_le_lem_176 hC hf hr
    have hw : (0 : ℤ) ≤ (w : ℤ) := by positivity
    refine sum_mem_lem_1812 (abs_eq_lem_1306 hC hd w) ?_
    nlinarith
  · have hd : y.suppSumProdDef 0 (derivDef_8 X b) := by
      apply prod_mem_lem_92 hC
      intro i _
      right
      rw [h_ne_hyp_92 (b i) (fun h => hc ⟨i, h⟩)]
    rw [h_le_hyp_9416 hc]
    simpa using abs_eq_lem_1306 hC hd w

theorem matrixDef_8 (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : Place k K) (hy : y.suppSumProdDef 0 X.x) :
    y.suppSumProdDef 0 (φ * derivDef_8 X b ^ w) := by
  simpa using matrix_linear_le_lem_176 hC (matrix_linear_prop_lem_1658 hC X hφ y) (artin_galois_prop_lem_626 hC hV X b hb w y hy)

theorem matrix_linear_prop_lem_2210 (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : Place k K) {c : k}
    (hy : y.suppSumProdDef 1 (X.x - algebraMap k K c)) (hc : c ∉ Set.range b) : y.suppSumProdDef 0 φ := by
  obtain ⟨-, -, -, -, h_step_hyp_30152⟩ := hV.coreArithmeticDef_992 k K X s b hb
  obtain ⟨-, -, -, h_le_hyp_9416, -⟩ := (h_step_hyp_30152 y).2 c hy
  simpa [h_le_hyp_9416 hc] using matrix_linear_prop_lem_1658 hC X hφ y

end WittSubspaceWeightsNs4

section WittSubspaceVanishingNs2

variable {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (hC : LinearRecurrenceNs64)
  (hV : Val.CoreArithmeticNs134) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : MatrixLinearNs118 X b)
include hC hV hb

theorem polynomial_rings_le_lem_78 (N₀ N w : ℕ) (hN₀ : deg_ne_lem X + s ≤ N₀) (hN : w * N₀ ^ 2 + N₀ ≤ N) {φ : K}
    (hφ : φ ∈ X.R w 0)
    (h0 : ∀ Q : Place k K, IsWittSubspaceExistsPred130 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0) :
    φ = 0 := by
  obtain ⟨matrix_linear_mem_lem_1702, hfd, -, -, h_step_hyp_30152⟩ := hV.coreArithmeticDef_992 k K X s b hb
  have := hfd
  have : CharZero k := (‹MatrixLinearNs232 k K›).val_fld_5046
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  set ψ := φ * derivDef_8 X b ^ w with hψ
  have det_eq_lem_132 := hb.two
  set i0 : Fin s := ⟨0, by omega⟩
  set core_arithmetic_le_lem_4728 : Fin s := ⟨1, by omega⟩
  have hd : b core_arithmetic_le_lem_4728 - b i0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hb.inj h
    simp [i0, core_arithmetic_le_lem_4728, Fin.ext_iff] at this)
  set cc : ℕ → k := fun l => b i0 + (l : k) * (b core_arithmetic_le_lem_4728 - b i0) with hcc
  have hinj : Function.Injective cc := by
    intro l l' h
    simp only [hcc, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have h_le_hyp_9902 : ∀ i, 1 ≤ i → i ≤ deg_ne_lem X → mvpoly_poly_eq_lem_4 X (ψ ^ i) = 0 := by
    intro i hi1 norm_le_lem_352
    obtain ⟨-, h_step_hyp_51812⟩ := hV.primeDef_30 k K X s b hb w φ hφ i
    set L := (Finset.range (N + 1)).filter (fun l => cc l ∉ Set.range b) with hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun l : L => cc l.1) (fun l l' h => Subtype.ext (hinj h))
    · rintro ⟨l, hl⟩
      have hl' := Finset.mem_filter.mp hl
      have hreg : ∀ y : Place k K, y.suppSumProdDef 0 X.x → y.suppSumProdDef 0 (ψ ^ i) := fun y hy => by
        simpa using abs_eq_lem_1306 hC (matrixDef_8 hC hV X b hb w hφ y hy) i
      rw [hV.val_fld_5476 k K X s b hb (ψ ^ i) hreg (cc l) hl'.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro y
      rw [finsum_eq_if]
      split_ifs with hy
      swap
      · rfl
      obtain ⟨hy0, hyv, -, -, -⟩ := (h_step_hyp_30152 y).2 _ hy
      have h_step_hyp_31558 : IsWittSubspaceExistsPred130 X b N y :=
        ⟨hy0, i0, core_arithmetic_le_lem_4728, l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'.1), hyv⟩
      have abs_sum_le_lem_246 := h0 y h_step_hyp_31558 (by rw [hyv]; exact hl'.2)
      have hφ1 : y.suppSumProdDef 1 φ := by
        have := hC.val_fld_4816 k K y φ (matrix_linear_prop_lem_2210 hC hV X b hb w hφ y hy hl'.2)
        simpa [abs_sum_le_lem_246] using this
      have h_step_hyp_28732 := artin_galois_prop_lem_626 hC hV X b hb w y hy0
      obtain ⟨-, -, -, h_le_hyp_9416, -⟩ := (h_step_hyp_30152 y).2 _ hy
      rw [h_le_hyp_9416 hl'.2, mul_zero] at h_step_hyp_28732
      have h_step_hyp_23498 : y.suppSumProdDef 1 ψ := by simpa using matrix_linear_le_lem_176 hC hφ1 h_step_hyp_28732
      apply artin_galois_eq_zero_lem_6 hC
      refine sum_mem_lem_1812 (abs_eq_lem_1306 hC h_step_hyp_23498 i) ?_
      omega
    · rw [Fintype.card_coe]
      have h_step_hyp_23802 : ((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).card ≤ s := by
        calc _ = (((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).image cc).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.image b).card := by
              apply Finset.card_le_card
              intro c hc
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨j, hj⟩ := not_not.mp (Finset.mem_filter.mp hl).2
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          _ ≤ s := by simpa using Finset.card_image_le (s := Finset.univ) (f := b)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.range (N + 1)) (fun l => cc l ∉ Set.range b)
      rw [Finset.card_range] at hsplit
      have hA : (s - 2) * w * i ≤ w * N₀ ^ 2 := by
        calc (s - 2) * w * i ≤ N₀ * w * N₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = w * N₀ ^ 2 := by ring
      have := h_step_hyp_51812
      rw [hL, hψ]
      generalize (s - 2) * w * i = A at *
      generalize w * N₀ ^ 2 = B at *
      omega
  have h_step_hyp_2966 : ∀ i, 1 ≤ i → i ≤ finrank k⟮X.x⟯ K → Algebra.trace k⟮X.x⟯ K (ψ ^ i) = 0 := by
    intro i h1 h2
    obtain ⟨hIs, -⟩ := hV.primeDef_30 k K X s b hb w φ hφ i
    have h_step_hyp_34870 : aeval (AdjoinSimple.gen k X.x) (mvpoly_poly_eq_lem_4 X (ψ ^ i)) =
        Algebra.trace k⟮X.x⟯ K (ψ ^ i) := hIs
    rw [← h_step_hyp_34870, h_le_hyp_9902 i h1 h2, map_zero]
  obtain ⟨e, he0, hrec, hsum⟩ := hV.matrix_linear_ne_of_mvpoly_poly_lem k⟮X.x⟯ K ψ
  have he : ∀ j, 1 ≤ j → j ≤ finrank k⟮X.x⟯ K → e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hr := hrec j
      have hs0 : ∑ i ∈ Finset.range j, e i * Algebra.trace k⟮X.x⟯ K (ψ ^ (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [h_step_hyp_2966 (j - i) (by omega) (by omega), mul_zero]
      rw [hs0, neg_zero] at hr
      rcases mul_eq_zero.mp hr with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
      · exact h
  rw [Finset.sum_range_succ'] at hsum
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [he (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_smul])] at hsum
  rw [zero_add, he0, one_smul, Nat.sub_zero] at hsum
  have h_ne_zero_hyp_1598 : ψ = 0 := eq_zero_of_pow_eq_zero hsum
  rw [hψ] at h_ne_zero_hyp_1598
  rcases mul_eq_zero.mp h_ne_zero_hyp_1598 with h | h
  · exact h
  · exfalso
    have h' := eq_zero_of_pow_eq_zero h
    simp only [derivDef_8] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    apply matrix_linear_mem_lem_1702
    rw [sub_eq_zero.mp hi]
    exact isAlgebraic_algebraMap _

end WittSubspaceVanishingNs2

end MatrixLinearOrdNs

theorem MatrixLinearOrdNs : IsWittSubspaceEqPred526 := by
  intro hC hV N₀ N w K _ _ _ X s b hb hN₀ hN hw
  obtain ⟨-, -, -, hfin, h_step_hyp_30152⟩ := hV.coreArithmeticDef_992 ArtinGaloisStruct462 K X s b hb
  refine ⟨?_, ?_⟩
  · have hsub : {Q | IsWittSubspaceExistsPred130 X b N Q} ⊆ ⋃ (i : Fin s) (j : Fin s) (l : Fin (N + 1)),
        {y : Place ArtinGaloisStruct462 K |
          y.suppSumProdDef 1 (X.x - algebraMap ArtinGaloisStruct462 K (b i + ((l : ℕ) : ArtinGaloisStruct462) * (b j - b i)))} := by
      rintro Q ⟨h_ne_zero_hyp_604, i, j, l, hl, core_arithmetic_eq_lem_15176⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i, j, ⟨l, by omega⟩, ?_⟩
      have := hC.val_fld_4816 ArtinGaloisStruct462 K Q X.x h_ne_zero_hyp_604
      rw [core_arithmetic_eq_lem_15176] at this
      exact this
    exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun l => hfin _).subset hsub
  · intro r f hli hf
    let G := {Q : Place ArtinGaloisStruct462 K | IsWittSubspaceExistsPred130 X b N Q ∧ Q.val X.x ∉ Set.range b}
    let v : G → (Fin r → ArtinGaloisStruct462) := fun Q i => Q.1.val (f i)
    have h_mem_hyp_2074 : Submodule.span ArtinGaloisStruct462 (Set.range v) = ⊤ := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨ℓ, hℓ, mvpoly_poly_coeff_eq_lem_106⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr coeff_ne_zero_of_val_lem) inferInstance
      let c : Fin r → ArtinGaloisStruct462 := fun i => ℓ fun j => if i = j then 1 else 0
      have h_le_hyp_8414 : ∀ u, ℓ u = ∑ i, u i * c i := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ ℓ u]; rfl
      have hc : c ≠ 0 := by
        intro hc0
        apply hℓ
        refine LinearMap.ext fun u => ?_
        rw [h_le_hyp_8414 u]
        simp [hc0]
      have witt_subspace_eq_zero_lem_174 : ∀ Q : G, ∑ i, Q.1.val (f i) * c i = 0 := by
        intro Q
        have hmem : ℓ (v Q) ∈ (Submodule.span ArtinGaloisStruct462 (Set.range v)).map ℓ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨Q, rfl⟩)
        rw [mvpoly_poly_coeff_eq_lem_106, Submodule.mem_bot, h_le_hyp_8414] at hmem
        exact hmem
      set φ : K := ∑ i, c i • f i with h_step_hyp_7710
      have hφ : φ ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
      have zmodDef_48 : ∀ Q : Place ArtinGaloisStruct462 K, IsWittSubspaceExistsPred130 X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0 := by
        intro Q hQ hQb
        have h1 : Q.suppSumProdDef 1 (X.x - algebraMap ArtinGaloisStruct462 K (Q.val X.x)) := hC.val_fld_4816 ArtinGaloisStruct462 K Q X.x hQ.1
        have hsum : Q.suppSumProdDef 1 (φ - algebraMap ArtinGaloisStruct462 K (∑ i, c i * Q.val (f i))) := by
          have heq : φ - algebraMap ArtinGaloisStruct462 K (∑ i, c i * Q.val (f i)) =
              ∑ i, algebraMap ArtinGaloisStruct462 K (c i) * (f i - algebraMap ArtinGaloisStruct462 K (Q.val (f i))) := by
            simp [h_step_hyp_7710, Algebra.smul_def, map_sum, mul_sub, Finset.sum_sub_distrib]
          rw [heq]
          apply MatrixLinearOrdNs.sum_mem_lem_1008 hC
          intro i _
          have := MatrixLinearOrdNs.matrix_linear_le_lem_176 hC (MatrixLinearOrdNs.artin_galois_eq_lem_1500 hC Q (c i))
            (hC.val_fld_4816 ArtinGaloisStruct462 K Q (f i) (MatrixLinearOrdNs.matrix_linear_prop_lem_2210 hC hV X b hb w (hf i) Q h1 hQb))
          simpa using this
        rw [MatrixLinearOrdNs.matrix_linear_eq_lem_226 hC hsum]
        have := witt_subspace_eq_zero_lem_174 ⟨Q, hQ, hQb⟩
        simpa [mul_comm] using this
      have h_ne_zero_hyp_34 := MatrixLinearOrdNs.polynomial_rings_le_lem_78 hC hV X b hb N₀ N w hN₀ hN hφ zmodDef_48
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c h_ne_zero_hyp_34))
    obtain ⟨B, h_subset_hyp_154, h_step_hyp_9478, h_lin_indep_hyp_110⟩ := exists_linearIndependent ArtinGaloisStruct462 (Set.range v)
    let β := Basis.mk h_lin_indep_hyp_110 (by rw [Subtype.range_coe, h_step_hyp_9478, h_mem_hyp_2074])
    let e : B ≃ Fin r := β.indexEquiv (Pi.basisFun ArtinGaloisStruct462 (Fin r))
    have hQ : ∀ j : Fin r, ∃ Q : G, v Q = (e.symm j).1 := fun j => h_subset_hyp_154 (e.symm j).2
    choose Q h_eq_hyp_7032 using hQ
    refine ⟨fun j => (Q j).1, fun j => (Q j).2, ?_⟩
    have hcols : LinearIndependent ArtinGaloisStruct462 (Matrix.of fun i j => (Q j).1.val (f i)).col := by
      have : (Matrix.of fun i j => (Q j).1.val (f i)).col =
          fun j => ((e.symm j) : Fin r → ArtinGaloisStruct462) := by
        funext j i
        rw [← h_eq_hyp_7032 j]
        rfl
      rw [this]
      exact h_lin_indep_hyp_110.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end Arithmetic2.Parshin.WittSubspaceLawsNs2
