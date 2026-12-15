import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical


namespace ArtinGaloisNs2404

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F]

omit [MatrixLinearNs232 Ω F] in
theorem artin_galois_ne_lem_124 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem finrank_ne_zero_lem_6 (hC : LinearRecurrenceNs64) (X : Frame Ω F) : finrank Ω⟮X.x⟯ F ≠ 0 := by
  have := (hC.artinGaloisDef_748 Ω F X.x (artin_galois_ne_lem_124 X)).1
  exact (Module.finrank_pos).ne'

theorem artin_galois_eq_zero_lem_98 (hC : LinearRecurrenceNs64) {t : Ω} (ht : t ≠ 0) : matrix_eq_of_mvpoly_poly_lem_14 Ω ![(1 : F), algebraMap Ω F t] = 0 := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ P : Place Ω F, low ![(1 : F), algebraMap Ω F t] P = 0 := by
    intro P
    unfold low
    have e : {n | ∃ i, ![(1 : F), algebraMap Ω F t] i ≠ 0 ∧ P.nat_deg_exists_lem (![(1 : F), algebraMap Ω F t] i) = n} =
        {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · simpa using P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308
        · simpa using hC.val_fld_270 Ω F P t ht
      · rintro rfl
        exact ⟨0, by simp, by simpa using P.artin_galois_eq_zero_lem_10 hC.val_eq_lem_308⟩
    rw [e, csInf_singleton]
  unfold matrix_eq_of_mvpoly_poly_lem_14 SchemesCurvesNs8.wittCoeffWittDef
  simp only [polynomial_rings_le_of_mvpoly_poly_lem_152, neg_zero]
  ext P
  split_ifs <;> rfl

theorem abs_ne_zero_lem_110 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : matrixLinearDef_900 (x ⊔ y) = min (matrixLinearDef_900 x) (matrixLinearDef_900 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, min_eq_right (log_sum_prod_ne_zero_lem hx h)]
  · rw [sup_eq_left.mpr h, min_eq_left (log_sum_prod_ne_zero_lem hy h)]

theorem core_arithmetic_eq_lem_23996 {t : Ω} (mvpolyPolySumDef_62 : ArtinGaloisStruct332 L t) {ι : Type} [Fintype ι] (a : ι → Ω) :
    ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (Finset.univ.sup fun i => b.1 (a i))) := by
  have key : ∀ A : Finset Ω, 0 ∉ A → ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (A.sup b.1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, bot_eq_zero', matrix_linear_eq_zero_lem_502]
      exact matrix_linear_eq_zero_lem_1228
    | insert x A hx ih =>
      intro h0
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self x A)
      have h_ne_zero_hyp_1368 : 0 ∉ A := fun e => h0 (Finset.mem_insert_of_mem e)
      have hpx := (mvpolyPolySumDef_62.product x hx0).1
      rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simpa using hpx
      have e : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 ((insert x A).sup b.1)) =
          fun b => min (matrixLinearDef_900 (b.1 x)) (matrixLinearDef_900 (A.sup b.1)) := by
        funext b
        rw [Finset.sup_insert]
        have h1 : 0 < b.1 x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0)
        have hy0 : y ≠ 0 := fun e => h_ne_zero_hyp_1368 (e ▸ hy)
        have h2 : 0 < A.sup b.1 :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0)) (Finset.le_sup hy)
        exact abs_ne_zero_lem_110 h1 h2
      rw [e]
      exact mvpolyPolySumDef_62.map₂ (fun u v => min u v) _ _ (by simp) hpx (ih h_ne_zero_hyp_1368)
  have e : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (Finset.univ.sup fun i => b.1 (a i))) =
      fun b => matrixLinearDef_900 (((Finset.univ.image a).filter (· ≠ 0)).sup b.1) := by
    funext b
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact Finset.le_sup (f := b.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩)
    · apply Finset.sup_le
      intro y hy
      obtain ⟨hy1, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)
  rw [e]
  exact key _ (by simp)

omit [MatrixLinearNs232 Ω F] in
theorem artin_galois_le_lem_2082 (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (c : Ω) {q : F} {a : ℝ≥0}
    (hq : IsAbsExistsPred188 X n b q ≤ a) : IsAbsExistsPred188 X n b (c • q) ≤ b c * a := by
  unfold IsAbsExistsPred188 at hq ⊢
  have key : ∀ w z, ArtinGaloisNs1820 b w z → w ((c • q) / X.D z ^ n) = b c * w (q / X.D z ^ n) := by
    intro w z hw
    rw [smul_div_assoc, hw.combinatorics_graph_ne_zero_lem_302]
  by_cases supp_coeff_le_of_mvpoly_poly_lem_80 : BddAbove {s | ∃ w z, ArtinGaloisNs1820 b w z ∧ s = w (q / X.D z ^ n)}
  · apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    rw [key w z hw]
    exact mul_le_mul_of_nonneg_left ((le_csSup supp_coeff_le_of_mvpoly_poly_lem_80 ⟨w, z, hw, rfl⟩).trans hq) zero_le
  · by_cases hc : b c = 0
    · apply csSup_le'
      rintro s ⟨w, z, hw, rfl⟩
      simp [key w z hw, hc]
    · have hnb : ¬BddAbove {s | ∃ w z, ArtinGaloisNs1820 b w z ∧ s = w ((c • q) / X.D z ^ n)} := by
        rintro ⟨M, hM⟩
        apply supp_coeff_le_of_mvpoly_poly_lem_80
        refine ⟨M / b c, ?_⟩
        rintro s ⟨w, z, hw, rfl⟩
        rw [le_div_iff₀ (pos_iff_ne_zero.mpr hc), mul_comm, ← key w z hw]
        exact hM ⟨w, z, hw, rfl⟩
      rw [csSup_of_not_bddAbove hnb, csSup_empty]
      exact bot_le

theorem artin_galois_prop_lem_258 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (P : Place Ω F) {q : F} (hq : q ∈ X.R 3 0) :
    P.suppSumProdDef 0 (q / X.D P.polynomial_rings_exists_lem_18 ^ 3) := by
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have hw := X.matrix_linear_ne_zero_lem_434 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 P hz
  have hK := hC.val_fld_2682 Ω F X P P.polynomial_rings_exists_lem_18 hz
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · left
    simp [polynomial_rings_eq_lem_1442]
  right
  rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 polynomial_rings_eq_lem_1442 (pow_ne_zero 3 hw), P.artin_galois_eq_lem_18 hC.val_eq_lem_308 hw]
  have h := (hC.val_fld_2362 Ω F (3 • X.K + 0) q).mp hq P
  rw [P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442] at h
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hK] at h
  push_cast
  linarith

theorem artin_galois_eq_lem_1940 (hC : LinearRecurrenceNs64) (P : Place Ω F) (z : F) {f : F} (hf : P.suppSumProdDef 0 f) :
    P.mvpoly_poly_tot_deg_exists_lem z 0 f = P.val f := by
  unfold Place.mvpoly_poly_tot_deg_exists_lem
  rcases eq_or_ne f 0 with rfl | core_arithmetic_eq_zero_lem_46
  · simp [Place.artin_galois_eq_zero_lem_4, Place.norm_exists_of_submodule_lem]
  have ho : 0 ≤ P.nat_deg_exists_lem f := (P.matrix_linear_iff_lem_570 core_arithmetic_eq_zero_lem_46).mp hf
  rcases ho.lt_or_eq with h | h
  · simp only [h, ↓reduceIte]
    exact (P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
      (Or.inr (by rw [map_zero, sub_zero]; omega))).symm
  · simp only [show ¬(0 < P.nat_deg_exists_lem f) by omega, ↓reduceIte, show (0 - P.nat_deg_exists_lem f).toNat = 0 by omega]
    simp [Place.norm_exists_of_submodule_lem, ← h]

theorem sum_mem_lem_4 (hC : LinearRecurrenceNs64) (P : Place Ω F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.suppSumProdDef 0 (f i)) : P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
      (h a (Finset.mem_insert_self a s))
      (P.sum_mem_lem_1008 hC.artinGaloisDef_482 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem polynomial_rings_ne_zero_lem_4 (hC : LinearRecurrenceNs64) (P : Place Ω F) {f : F} (hf : f ≠ 0) (h0 : P.nat_deg_exists_lem f = 0) :
    P.val f ≠ 0 := by
  intro core_arithmetic_eq_lem_15176
  have h := P.matrix_linear_prop_lem_254 hC.val_fld_4816 (Or.inr h0.ge)
  rw [core_arithmetic_eq_lem_15176, map_zero, sub_zero] at h
  rcases h with h | h
  · exact hf h
  · omega

theorem matrix_linear_iff_lem_24 (hC : LinearRecurrenceNs64) (P : Place Ω F) {f : F} (h : 0 < P.nat_deg_exists_lem f) : P.val f = 0 :=
  P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr (by rw [map_zero, sub_zero]; omega))

theorem artin_galois_le_lem_680 (k : ArtinGaloisNs206) (abs_exists_lem_148 : MatrixLinearStruct228) {t : Ω} (ht : CoreArithmeticValuesNs L t) (hg : 2 ≤ genus Ω F) {ρ r : ℕ}
    (E : Ext Ω F ρ r) (hc : SchemesCurvesNs732 L t E.X E.l E.k) (P : Place Ω F) :
    (E.k : ℝ) ≤ affineHeight L (fun q : E.l => q.1) t P := by
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have mvpolyPolySumDef_62 := k.artin_galois_eq_lem_4804 ht
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  have hw := E.X.matrix_linear_ne_zero_lem_434 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 P hz
  set w := E.X.D P.polynomial_rings_exists_lem_18 with h_step_hyp_2108
  obtain ⟨b₀⟩ := k.artin_galois_eq_lem_5900 ht
  have hR : ∀ q ∈ E.l, q ∈ E.X.R 3 0 := fun q hq => ((hc b₀).1 q hq).1
  have IsSumExistsPred28 : ∀ q ∈ E.X.R 3 0, P.suppSumProdDef 0 (q / w ^ 3) := fun q hq => artin_galois_prop_lem_258 hC E.X P hq
  have h_step_hyp_30152 : ∀ q : F, q ≠ 0 → P.nat_deg_exists_lem (q / w ^ 3) = P.nat_deg_exists_lem q - 3 * P.nat_deg_exists_lem w := by
    intro q hq
    rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 hq (pow_ne_zero 3 hw), P.artin_galois_eq_lem_18 hC.val_eq_lem_308 hw]
    push_cast
    ring
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  obtain ⟨h, hh⟩ := k.height L Ω F t ht hg C P
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := (k.sign L Ω F t ht hg C).2 P h hh
  obtain ⟨μ, hμ, hμs, rfl⟩ := hh
  rw [hCX] at hμ
  have hμ0 : ∀ b, μ b ≠ 0 := by
    intro b h0
    obtain ⟨s₀, -, -, hu⟩ := (hμ b).unit
    rw [h0] at hu
    simp at hu
  have hpos : ∀ b : ArtinGaloisDefsNs6 L t, 0 < max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 := fun b =>
    mul_pos (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
      (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hμ0 b))) _)
  have S1 : ∀ b : ArtinGaloisDefsNs6 L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      Finset.univ.sup fun q : E.l => b.1 (P.val (q.1 / w ^ 3)) := by
    intro b
    obtain ⟨s₀, hs₀, hn, hu⟩ := (hμ b).unit
    have hcf : MatrixLinearNs86.coeff_eq_lem_6 E.X 3 P.polynomial_rings_exists_lem_18 P 0 s₀ = P.val (s₀ / w ^ 3) := by
      unfold MatrixLinearNs86.coeff_eq_lem_6
      rw [zpow_ofNat]
      exact artin_galois_eq_lem_1940 hC P _ (IsSumExistsPred28 s₀ hs₀)
    have zmodDef_48 : b.1 (P.val (s₀ / w ^ 3)) = (μ b)⁻¹ ^ 3 := by
      rw [← hcf, inv_pow]
      exact eq_inv_of_mul_eq_one_left hu
    set c : Ω := if 1 < b.1 t then t ^ E.k else 1 with h_step_hyp_13634
    have hbc : b.1 c = max 1 (b.1 t) ^ E.k := by
      rw [h_step_hyp_13634]
      split_ifs with h1
      · rw [map_pow, max_eq_right h1.le]
      · rw [map_one, max_eq_left (not_lt.mp h1), one_pow]
    have hcs : c • s₀ ∈ E.X.R 3 0 := Submodule.smul_mem _ c hs₀
    have core_arithmetic_mem_lem_832 : IsAbsExistsPred188 E.X 3 b.1 (c • s₀) ≤ max 1 (b.1 t) ^ E.k := by
      have h' := artin_galois_le_lem_2082 E.X 3 b.1 c hn
      rwa [mul_one, hbc] at h'
    obtain ⟨matrix_linear_prop_of_prime_lem_26, h_le_hyp_2628, hsum⟩ := (hc b).2 (c • s₀) hcs core_arithmetic_mem_lem_832
    have e1 : P.val ((c • s₀) / w ^ 3) = c * P.val (s₀ / w ^ 3) := by
      rw [smul_div_assoc, Algebra.smul_def, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
        (P.artin_galois_eq_lem_1500 hC.val_fld_270 c) (IsSumExistsPred28 s₀ hs₀), P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
    have e2 : P.val ((c • s₀) / w ^ 3) = ∑ q ∈ E.l, matrix_linear_prop_of_prime_lem_26 q * P.val (q / w ^ 3) := by
      have h_abs_hyp_36 : ∀ q ∈ E.l, P.suppSumProdDef 0 (matrix_linear_prop_of_prime_lem_26 q • q / w ^ 3) := by
        intro q hq
        rw [smul_div_assoc, Algebra.smul_def]
        simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 (P.artin_galois_eq_lem_1500 hC.val_fld_270 (matrix_linear_prop_of_prime_lem_26 q)) (IsSumExistsPred28 q (hR q hq))
      rw [hsum, Finset.sum_div, sum_mem_lem_4 hC P _ _ h_abs_hyp_36]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [smul_div_assoc, Algebra.smul_def, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
        (P.artin_galois_eq_lem_1500 hC.val_fld_270 _) (IsSumExistsPred28 q (hR q hq)), P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
    calc max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 = b.1 (P.val ((c • s₀) / w ^ 3)) := by
          rw [e1, map_mul, hbc, zmodDef_48]
      _ ≤ _ := by
          rw [e2]
          apply Valuation.map_sum_le
          intro q hq
          rw [map_mul]
          calc b.1 (matrix_linear_prop_of_prime_lem_26 q) * b.1 (P.val (q / w ^ 3)) ≤ 1 * b.1 (P.val (q / w ^ 3)) :=
                mul_le_mul_of_nonneg_right (h_le_hyp_2628 q) zero_le
            _ = b.1 (P.val (q / w ^ 3)) := one_mul _
            _ ≤ _ := Finset.le_sup (f := fun q : E.l => b.1 (P.val (q.1 / w ^ 3)))
                (Finset.mem_univ ⟨q, hq⟩)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : low (fun q : E.l => q.1) P = 3 * P.nat_deg_exists_lem w := by
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp (lt_of_lt_of_le (hpos b₀) (S1 b₀))
    have core_arithmetic_eq_lem_15176 : P.val (q.1 / w ^ 3) ≠ 0 := fun e => by simp [e] at hq
    have h_step_hyp_8582 : P.val (0 : F) = 0 := by simpa using P.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 0
    have polynomial_rings_eq_lem_1442 : q.1 ≠ 0 := fun e => core_arithmetic_eq_lem_15176 (by rw [e, zero_div, h_step_hyp_8582])
    have polynomial_rings_eq_lem_774 : P.nat_deg_exists_lem q.1 = 3 * P.nat_deg_exists_lem w := by
      have h0 : 0 ≤ P.nat_deg_exists_lem (q.1 / w ^ 3) :=
        (P.matrix_linear_iff_lem_570 (div_ne_zero polynomial_rings_eq_lem_1442 (pow_ne_zero 3 hw))).mp (IsSumExistsPred28 q.1 (hR q.1 q.2))
      have h1 : ¬0 < P.nat_deg_exists_lem (q.1 / w ^ 3) := fun h1 => core_arithmetic_eq_lem_15176 (matrix_linear_iff_lem_24 hC P h1)
      have := h_step_hyp_30152 q.1 polynomial_rings_eq_lem_1442
      omega
    unfold low
    refine IsLeast.csInf_eq ⟨⟨q, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774⟩, ?_⟩
    rintro n ⟨i, hi, rfl⟩
    dsimp only at hi ⊢
    have h0 : 0 ≤ P.nat_deg_exists_lem (i.1 / w ^ 3) :=
      (P.matrix_linear_iff_lem_570 (div_ne_zero hi (pow_ne_zero 3 hw))).mp (IsSumExistsPred28 i.1 (hR i.1 i.2))
    have := h_step_hyp_30152 i.1 hi
    omega
  set v := P.polynomial_rings_exists_lem_18 ^ low (fun q : E.l => q.1) P / w ^ 3 with h_step_hyp_56988
  have abs_sum_le_lem_246 : v ≠ 0 := div_ne_zero (zpow_ne_zero _ h_step_hyp_21172) (pow_ne_zero 3 hw)
  have h_step_hyp_55986 : P.nat_deg_exists_lem v = 0 := by
    rw [h_step_hyp_56988, P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 (zpow_ne_zero _ h_step_hyp_21172) (pow_ne_zero 3 hw), P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 h_step_hyp_21172,
      P.artin_galois_eq_lem_18 hC.val_eq_lem_308 hw, hz, polynomial_rings_le_of_mvpoly_poly_lem_152]
    push_cast
    ring
  have h_step_hyp_51798 : P.val v ≠ 0 := polynomial_rings_ne_zero_lem_4 hC P abs_sum_le_lem_246 h_step_hyp_55986
  have CoreArithmeticNs2740 : ∀ b : ArtinGaloisDefsNs6 L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      core_arithmetic_eq_lem_236 (fun q : E.l => q.1) P b.1 * b.1 (P.val v) := by
    intro b
    refine (S1 b).trans (Finset.sup_le fun q _ => ?_)
    have norm_le_lem_540 : P.suppSumProdDef 0 (q.1 / P.polynomial_rings_exists_lem_18 ^ low (fun q : E.l => q.1) P) := by
      by_cases polynomial_rings_eq_lem_1442 : q.1 = 0
      · left
        simp [polynomial_rings_eq_lem_1442]
      right
      have h0 : 0 ≤ P.nat_deg_exists_lem (q.1 / w ^ 3) :=
        (P.matrix_linear_iff_lem_570 (div_ne_zero polynomial_rings_eq_lem_1442 (pow_ne_zero 3 hw))).mp (IsSumExistsPred28 q.1 (hR q.1 q.2))
      rw [P.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 polynomial_rings_eq_lem_1442 (zpow_ne_zero _ h_step_hyp_21172), P.artin_galois_eq_zero_lem_668 hC.val_eq_lem_308 h_step_hyp_21172, hz, polynomial_rings_le_of_mvpoly_poly_lem_152]
      have := h_step_hyp_30152 q.1 polynomial_rings_eq_lem_1442
      omega
    have e : q.1 / w ^ 3 = q.1 / P.polynomial_rings_exists_lem_18 ^ low (fun q : E.l => q.1) P * v := by
      rw [h_step_hyp_56988]
      field_simp
    rw [e, P.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 norm_le_lem_540 (Or.inr h_step_hyp_55986.ge), map_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun i : E.l => b.1 (P.val (i.1 / P.polynomial_rings_exists_lem_18 ^ low (fun q : E.l => q.1) P)))
        (Finset.mem_univ q)) zero_le
  have MatrixLinearNs2454 : ∀ b : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (core_arithmetic_eq_lem_236 (fun q : E.l => q.1) P b.1) + matrixLinearDef_900 (b.1 (P.val v)) ≤
      E.k * matrixLinearDef_900 (max 1 (b.1 t)) - 3 * matrixLinearDef_900 (μ b) := by
    intro b
    have h1 := log_sum_prod_ne_zero_lem (hpos b) (CoreArithmeticNs2740 b)
    have coeff_ne_zero_of_val_lem : core_arithmetic_eq_lem_236 (fun q : E.l => q.1) P b.1 * b.1 (P.val v) ≠ 0 := (lt_of_lt_of_le (hpos b) (CoreArithmeticNs2740 b)).ne'
    rw [artin_galois_le_lem_1172 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) (right_ne_zero_of_mul coeff_ne_zero_of_val_lem),
      artin_galois_le_lem_1172 (pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
        (pow_ne_zero _ (inv_ne_zero (hμ0 b))), card_eq_lem_550, card_eq_lem_550, log_le_lem_40] at h1
    push_cast at h1
    linarith
  have hA : ConvexMeasureNs18 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 (fun q : E.l => q.1) P b.1)) := core_arithmetic_eq_lem_23996 mvpolyPolySumDef_62 _
  obtain ⟨hB, val_fld_3706⟩ := mvpolyPolySumDef_62.product _ h_step_hyp_51798
  obtain ⟨hT, hTm, -⟩ := abs_exists_lem_148.val_fld_4148 L Ω t ht
  have hT' : ConvexMeasureNs18 ((E.k : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (max 1 (b.1 t))) :=
    mvpolyPolySumDef_62.map₂ (fun x _ => (E.k : ℝ) * x) _ _ (by simp) hT hT
  have hμ' : ConvexMeasureNs18 ((3 : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (μ b)) :=
    mvpolyPolySumDef_62.map₂ (fun x _ => (3 : ℝ) * x) _ _ (by simp) hμs hμs
  have hφ := mvpolyPolySumDef_62.map₂ (· + ·) _ _ (by simp) hA hB
  have hψ := mvpolyPolySumDef_62.map₂ (· - ·) _ _ (by simp) hT' hμ'
  have hmono := mvpolyPolySumDef_62.val_fld_2324.mono mvpolyPolySumDef_62.both hφ hψ fun b => by
    simpa [Pi.smul_apply, smul_eq_mul] using MatrixLinearNs2454 b
  have e1 := mvpolyPolySumDef_62.val_fld_2324.add _ _ hA hB
  have e2 := mvpolyPolySumDef_62.val_fld_2324.core_arithmetic_prop_lem_12 mvpolyPolySumDef_62.both hT' hμ'
  have matrix_linear_eq_lem_9940 := mvpolyPolySumDef_62.val_fld_2324.smul (E.k : ℝ) _ hT
  have matrix_linear_eq_lem_662 := mvpolyPolySumDef_62.val_fld_2324.smul (3 : ℝ) _ hμs
  simp only [Pi.add_def, Pi.sub_def] at e1 e2
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, hTm, val_fld_3706] at hmono
  unfold affineHeight
  nlinarith

end ArtinGaloisNs2404

open ArtinGaloisNs2404 in
theorem artin_galois_eq_lem_7914 : IsArtinGaloisEqPred366 := by
  intro k abs_exists_lem_148 hH
  unfold ArtinGaloisNs2404 IsArtinGaloisPropPred98 IsMatrixLinearPropPred8
  intro L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE K _ _ _ _ hx B hB
  obtain ⟨⟨h_ne_zero_hyp_608, hl⟩, -⟩ := hH L Ω F t ht hg ρ r E η ξ hE
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h => ht.trans.ne_zero (h ▸ rfl)
  have polynomial_rings_eq_lem_148 : IsSubmoduleIffPred (algebraMap F K ∘ ![(1 : F), algebraMap Ω F t]) = convex_measure_eq_lem_120 K t := by
    unfold convex_measure_eq_lem_120
    congr 1
    ext i
    fin_cases i <;> simp [IsScalarTower.algebraMap_apply Ω F K]
  have h_step_hyp_26934 := (hB.polynomial_rings_mem_of_has_deriv_deriv_lem F E.X.x rfl (Fin 2) ![(1 : F), algebraMap Ω F t]
    (fun h => one_ne_zero (congrFun h 0))).fibre
  rw [polynomial_rings_eq_lem_148, artin_galois_eq_zero_lem_98 k.polynomial_rings_mem_of_has_deriv_deriv_lem matrix_linear_exists_lem_1318, SchemesCurvesNs8.deg_ne_lem] at h_step_hyp_26934
  have hff : B (convex_measure_eq_lem_120 K t) (convex_measure_eq_lem_120 K t) = 0 := by
    have h0 : (finrank Ω⟮E.X.x⟯ F : ℝ) ≠ 0 := by exact_mod_cast finrank_ne_zero_lem_6 k.polynomial_rings_mem_of_has_deriv_deriv_lem E.X
    simpa [h0] using h_step_hyp_26934
  have hon := hB.polynomial_rings_mem_of_has_deriv_deriv_lem F E.X.x rfl E.l (fun q : E.l => q.1) h_ne_zero_hyp_608
  have matrixLinearDef_1242 : ∀ D, B (artinGaloisDef_1328 t K E) D = (1 / 3 : ℝ) * (B (IsSubmoduleIffPred (algebraMap F K ∘ fun q : E.l => q.1)) D -
      (E.k : ℝ) * B (convex_measure_eq_lem_120 K t) D) := by
    intro D
    simp only [artinGaloisDef_1328, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def]
    push_cast
    ring
  refine ⟨fun D hD => ?_, hff, ?_⟩
  · have h := hon.prop_fld_1088 (E.k : ℝ) (artin_galois_le_lem_680 k abs_exists_lem_148 ht hg E hE.can) D hD
    rw [matrixLinearDef_1242]
    linarith
  · rw [hB.symm, matrixLinearDef_1242, hB.symm (convex_measure_eq_lem_120 K t) (convex_measure_eq_lem_120 K t), hff, hB.symm]
    have h := hon.fibre
    rw [hl, SchemesCurvesNs8.matrix_linear_le_lem_708, k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2456 Ω F E.X] at h
    push_cast at h
    linear_combination (1 / 3 : ℝ) * h

end Arithmetic2.Parshin.ArtinGaloisNs2
