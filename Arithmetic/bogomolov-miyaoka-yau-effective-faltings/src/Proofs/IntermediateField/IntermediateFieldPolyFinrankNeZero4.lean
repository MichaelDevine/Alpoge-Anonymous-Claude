import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical
open Polynomial IntermediateField

section AuxStruct209

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_ne_zero_lem_945 (hM : auxDef_6758) (hA : auxDef_4433) (P : aux_sym_9762 k F) {n : ℤ} {a b : F}
    (h : P.aux_decl_218 n (a - b)) (hb : b ≠ 0) (aux_sym_9715 : P.aux_sym_61 b < n) : a ≠ 0 ∧ P.aux_sym_61 a = P.aux_sym_61 b := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_sub] at h
    rcases h with h | h
    · exact hb (neg_eq_zero.mp h)
    · rw [P.aux_sym_285 hM] at h
      omega
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have h1 : P.aux_decl_218 (P.aux_sym_61 b + 1) a := Or.inr (by omega)
    have h2 : P.aux_decl_218 (P.aux_sym_61 b + 1) (a - b) := P.aux_lem_27824 (by omega) h
    have h3 := P.aux_sym_3675 hM hA h1 h2
    rw [sub_sub_cancel] at h3
    rcases h3 with h3 | h3
    · exact hb h3
    · omega
  · have h1 : P.aux_decl_218 (P.aux_sym_61 b) (a - b) := P.aux_lem_27824 aux_sym_9715.le h
    have h2 := hA k F P (P.aux_sym_61 b) _ _ h1 (Or.inr le_rfl)
    rw [sub_add_cancel] at h2
    exact (P.aux_iff_lem_967 ha).mp h2

private theorem prod_of_finset_lem_6 (hM : auxDef_6758) (P : aux_sym_9762 k F) {ι : Type} (s : Finset ι) (x : ι → F)
    (hx : ∀ i ∈ s, x i ≠ 0) : P.aux_sym_61 (∏ i ∈ s, x i) = ∑ i ∈ s, P.aux_sym_61 (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.aux_lem_603 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k F P _ _ (hx j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hx i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hx i (Finset.mem_insert_of_mem hi)]

private theorem ne_zero_of_finset_lem_37 (hM : auxDef_6758) (hA : auxDef_4433) (hP : auxDef_7035)
    (hW : finsetDef_17) (S : Finset (aux_sym_9762 k F)) (Q : aux_sym_9762 k F) :
    ∃ π : F, π ≠ 0 ∧ Q.aux_sym_61 π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.aux_sym_61 π = 0 := by
  obtain ⟨π, hπ⟩ := hW k F (insert Q S) (fun R => if R = Q then R.aux_sym_350 else 1)
    (fun R => if R = Q then 2 else 1)
  have hQ := hπ Q (Finset.mem_insert_self Q S)
  simp only [↓reduceIte] at hQ
  have aux_sym_5649 := Q.aux_eq_lem_12895 hP
  obtain ⟨aux_sym_5293, h_step_50692⟩ := aux_ne_zero_lem_945 hM hA Q hQ (Q.aux_ne_zero_lem_266 hP) (by omega)
  refine ⟨π, aux_sym_5293, h_step_50692.trans aux_sym_5649, fun Q' hQ' aux_sym_8036 => ?_⟩
  have h := hπ Q' (Finset.mem_insert_of_mem hQ')
  simp only [aux_sym_8036, ↓reduceIte] at h
  have h1 := Q'.aux_lem_603 hM
  rw [(aux_ne_zero_lem_945 hM hA Q' h one_ne_zero (by omega)).2, h1]

private theorem aux_eq_lem_1081 (hM : auxDef_6758) (hR : auxDef_6227) (hP : auxDef_7035)
    (P : aux_sym_9762 k F) (W : ValuationSubring F) (hle : P.R ≤ W) (hW : W ≠ ⊤) : W = P.R := by
  by_contra aux_sym_8036
  obtain ⟨a, h_step_24638, h_step_42067⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm aux_sym_8036))
  have ha0 : a ≠ 0 := fun h => h_step_42067 (h ▸ P.R.zero_mem)
  have h_step_25904 : P.aux_sym_61 a < 0 := by
    have h := (hR k F P a).not.mp h_step_42067
    simp only [aux_sym_9762.aux_decl_218, not_or, not_le] at h
    exact h.2
  have aux_sym_799 : P.aux_sym_61 P.aux_sym_350 = 1 := P.aux_eq_lem_12895 hP
  have aux_sym_9449 : P.aux_sym_350 ≠ 0 := P.aux_ne_zero_lem_266 hP
  have hmem : ∀ x : F, x ≠ 0 → 0 ≤ P.aux_sym_61 x → x ∈ P.R :=
    fun x _ h => (hR k F P x).mpr (Or.inr h)
  have h_step_3563 : ∀ n : ℕ, P.aux_sym_350 ^ n ∈ P.R := fun n =>
    hmem _ (pow_ne_zero _ aux_sym_9449) (by rw [P.aux_lem_108 hM aux_sym_9449, aux_sym_799]; positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -P.aux_sym_61 a := ⟨(-P.aux_sym_61 a).toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hu0 : a * P.aux_sym_350 ^ (m + 1) ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ aux_sym_9449)
  have aux_sym_1189 : P.aux_sym_61 (a * P.aux_sym_350 ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ ha0 (pow_ne_zero _ aux_sym_9449), P.aux_lem_108 hM aux_sym_9449, aux_sym_799]
    omega
  have h_step_25764 : (a * P.aux_sym_350 ^ (m + 1))⁻¹ ∈ P.R :=
    hmem _ (inv_ne_zero hu0) (by rw [P.aux_eq_lem_15486 hM hu0, aux_sym_1189]; simp)
  have h_step_7440 : P.aux_sym_350⁻¹ ∈ W := by
    have h : P.aux_sym_350⁻¹ = a * P.aux_sym_350 ^ m * (a * P.aux_sym_350 ^ (m + 1))⁻¹ := by
      field_simp
      ring
    rw [h]
    exact mul_mem (mul_mem h_step_24638 (hle (h_step_3563 _))) (hle h_step_25764)
  apply hW
  rw [eq_top_iff]
  intro b _
  by_cases aux_sym_989 : b = 0
  · rw [aux_sym_989]
    exact W.zero_mem
  by_cases h_step_55938 : 0 ≤ P.aux_sym_61 b
  · exact hle (hmem b aux_sym_989 h_step_55938)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -P.aux_sym_61 b := ⟨(-P.aux_sym_61 b).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hbt : b * P.aux_sym_350 ^ j ∈ P.R :=
    hmem _ (mul_ne_zero aux_sym_989 (pow_ne_zero _ aux_sym_9449))
      (by rw [hM k F P _ _ aux_sym_989 (pow_ne_zero _ aux_sym_9449), P.aux_lem_108 hM aux_sym_9449, aux_sym_799]; omega)
  have h : b = b * P.aux_sym_350 ^ j * P.aux_sym_350⁻¹ ^ j := by
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ aux_sym_9449, one_pow, mul_one]
  rw [h]
  exact mul_mem (hle hbt) (pow_mem h_step_7440 j)

end AuxStruct209

section Ext

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]

omit [AuxNs699 k F] [AuxNs699 k E] in
private theorem alg_hom_iff_lem_54 {P : aux_sym_9762 k F} {Q : aux_sym_9762 k E} (hQ : Q.aux_sym_277 F = P) (a : F) :
    a ∈ P.R ↔ algebraMap F E a ∈ Q.R := by
  subst hQ
  exact ValuationSubring.mem_comap

omit [AuxNs699 k E] in
private theorem aux_lem_33265 (hM : auxDef_6758) (hR : auxDef_6227) (hP : auxDef_7035)
    (P : aux_sym_9762 k F) [Algebra P.R E] [IsScalarTower P.R F E] (f : E)
    (hf : ∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P → f ∈ Q.R) : IsIntegral P.R f := by
  by_contra hfi
  have h_step_48527 : f ∉ (integralClosure P.R E).toSubring := fun h => hfi h
  obtain ⟨V, h_step_24441, h_step_6581⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h_step_48527
  have h_step_5657 : ∀ a : F, a ∈ P.R → algebraMap F E a ∈ V := by
    intro a ha
    apply h_step_24441
    have h : algebraMap F E a = algebraMap P.R E ⟨a, ha⟩ := by
      rw [IsScalarTower.algebraMap_apply P.R F E]
      rfl
    rw [h]
    exact isIntegral_algebraMap
  let Q : aux_sym_9762 k E :=
    { R := V
      alg_hom_fld_13 := fun c => by
        rw [IsScalarTower.algebraMap_apply k F E]
        exact h_step_5657 _ (P.alg_hom_fld_13 c)
      ne_top := fun h => h_step_6581 (h ▸ ValuationSubring.mem_top f) }
  have hQ : Q.aux_sym_277 F = P := by
    apply aux_sym_9762.aux_eq_lem_15170
    exact aux_eq_lem_1081 hM hR hP P _
      (fun a ha => ValuationSubring.mem_comap.mpr (h_step_5657 a ha)) (aux_ne_lem_3 Q)
  exact h_step_6581 (hf Q hQ)

private theorem norm_le_lem_91 (hM : auxDef_6758) (hR : auxDef_6227) (hP : auxDef_7035)
    (h_step_16706 : algHomDef_252) (P : aux_sym_9762 k F) {f : E} (aux_sym_706 : f ≠ 0)
    (hf : ∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P → f ∈ Q.R) :
    0 ≤ P.aux_sym_61 (Algebra.norm F f) ∧
      ∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P → 0 < Q.aux_sym_61 f → 0 < P.aux_sym_61 (Algebra.norm F f) := by
  let : Algebra P.R E := ((algebraMap F E).comp (algebraMap P.R F)).toAlgebra
  have : IsScalarTower P.R F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : IsIntegral P.R f := aux_lem_33265 hM hR hP P f hf
  have hxF : IsIntegral F f := hx.tower_top
  have aux_sym_2099 : minpoly F f = (minpoly P.R f).map (algebraMap P.R F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' F hx
  have hcoeff : (minpoly F f).coeff 0 = algebraMap P.R F ((minpoly P.R f).coeff 0) := by
    rw [aux_sym_2099, Polynomial.coeff_map]
  set c : F := algebraMap P.R F ((minpoly P.R f).coeff 0) with hc
  have hc0 : c ≠ 0 := by rw [← hcoeff]; exact minpoly.coeff_zero_ne_zero hxF aux_sym_706
  have hnorm : Algebra.norm F f =
      ((-1) ^ (minpoly F f).natDegree * c) ^ Module.finrank F⟮f⟯ E := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hxF,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hxF, minpoly_gen,
      adjoin.powerBasis_dim, hcoeff]
  have hm : 0 < Module.finrank F⟮f⟯ E := Module.finrank_pos
  have h_step_56076 : ((-1 : F) ^ (minpoly F f).natDegree) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h_step_26621 : P.aux_sym_61 (Algebra.norm F f) = (Module.finrank F⟮f⟯ E : ℤ) * P.aux_sym_61 c := by
    rw [hnorm, P.aux_lem_108 hM (mul_ne_zero h_step_56076 hc0), hM k F P _ _ h_step_56076 hc0,
      P.aux_lem_108 hM (neg_ne_zero.mpr one_ne_zero), P.aux_eq_zero_lem_41 hM]
    ring
  have hcR : c ∈ P.R := ((minpoly P.R f).coeff 0).2
  have h_step_14087 : 0 ≤ P.aux_sym_61 c := ((hR k F P c).mp hcR).resolve_left hc0
  refine ⟨by rw [h_step_26621]; positivity, fun Q hQ hpos => ?_⟩
  set g : E := aeval f (minpoly P.R f).divX with hg
  have heq : f * g + algebraMap F E c = 0 := by
    have h := minpoly.aeval P.R f
    rw [← X_mul_divX_add (minpoly P.R f), map_add, map_mul, aeval_X, aeval_C,
      IsScalarTower.algebraMap_apply P.R F E] at h
    exact h
  have h_step_52882 : g ∈ Q.R := by
    rw [hg, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.R F E]
    refine mul_mem ?_ (pow_mem ?_ _)
    · exact (alg_hom_iff_lem_54 hQ _).mp ((minpoly P.R f).divX.coeff i).2
    · exact hf Q hQ
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add, map_eq_zero_iff _ (algebraMap F E).injective] at heq
    exact hc0 heq
  have h_step_10590 : 0 ≤ Q.aux_sym_61 g := ((hR k E Q g).mp h_step_52882).resolve_left hg0
  have h_step_34580 : algebraMap F E c = -(f * g) := by linear_combination heq
  have h1 : Q.aux_sym_61 (algebraMap F E c) = Q.aux_sym_61 f + Q.aux_sym_61 g := by
    rw [h_step_34580, Q.aux_sym_285 hM, hM k E Q f g aux_sym_706 hg0]
  have h2 : Q.aux_sym_61 (algebraMap F E c) = (Q.aux_sym_5212 F : ℤ) * P.aux_sym_61 c := by
    rw [h_step_16706 k F E Q c hc0, hQ]
  have hcpos : 0 < P.aux_sym_61 c := by
    rcases h_step_14087.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, mul_zero] at h2
      omega
  rw [h_step_26621]
  positivity

end Ext

theorem aux_lem_14658 : auxDef_11282 := by
  intro hSR h_step_16706 _ hM hA _ hR hP _ hW k F E _ _ _ _ _ _ _ _ _ _ P f hf
  obtain ⟨S, hS, hsum⟩ := hSR k F E P
  refine ⟨S, hS, ?_⟩
  have h_step_41744 : ∀ x y : E, x ≠ 0 → y ≠ 0 → P.aux_sym_61 (Algebra.norm F (x * y)) =
      P.aux_sym_61 (Algebra.norm F x) + P.aux_sym_61 (Algebra.norm F y) := fun x y hx hy => by
    rw [map_mul]
    exact hM k F P _ _ (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
  have h_step_27715 : ∀ x : E, Algebra.norm F x⁻¹ = (Algebra.norm F x)⁻¹ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ hx, map_one]
  have h_step_43141 : ∀ (x : E) (n : ℤ), x ≠ 0 → P.aux_sym_61 (Algebra.norm F (x ^ n)) =
      n * P.aux_sym_61 (Algebra.norm F x) := fun x n hx => by
    rw [map_zpow' (Algebra.norm F) h_step_27715, P.aux_eq_lem_11419 hM (Algebra.norm_ne_zero_iff.mpr hx)]
  have hreg : ∀ g : E, (∀ Q ∈ S, 0 ≤ Q.aux_sym_61 g) → ∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P → g ∈ Q.R :=
    fun g h Q hQ => (hR k E Q g).2 (Or.inr (h Q ((hS Q).1 hQ)))
  have hunit : ∀ u : E, u ≠ 0 → (∀ Q ∈ S, Q.aux_sym_61 u = 0) → P.aux_sym_61 (Algebra.norm F u) = 0 := by
    intro u hu h
    have h1 := (norm_le_lem_91 hM hR hP h_step_16706 P hu
      (hreg u fun Q hQ => (h Q hQ).ge)).1
    have h2 := (norm_le_lem_91 hM hR hP h_step_16706 P (inv_ne_zero hu)
      (hreg u⁻¹ fun Q hQ => by rw [Q.aux_eq_lem_15486 hM hu, h Q hQ]; rfl)).1
    rw [h_step_27715, P.aux_eq_lem_15486 hM (Algebra.norm_ne_zero_iff.mpr hu)] at h2
    omega
  have hπ : ∀ Q ∈ S, ∃ π : E, π ≠ 0 ∧ Q.aux_sym_61 π = 1 ∧ ∀ Q' ∈ S, Q' ≠ Q → Q'.aux_sym_61 π = 0 :=
    fun Q _ => ne_zero_of_finset_lem_37 hM hA hP hW S Q
  choose! π aux_sym_5293 h_step_13317 h_step_44567 using hπ
  have h_step_29668 : ∀ Q ∈ S, ∀ Q' ∈ S, Q'.aux_sym_61 (π Q) = if Q' = Q then 1 else 0 := by
    intro Q hQ Q' hQ'
    split_ifs with h
    · rw [h, h_step_13317 Q hQ]
    · exact h_step_44567 Q hQ Q' hQ' h
  have hc1 : ∀ Q ∈ S, 1 ≤ P.aux_sym_61 (Algebra.norm F (π Q)) := by
    intro Q hQ
    have := (norm_le_lem_91 hM hR hP h_step_16706 P (aux_sym_5293 Q hQ)
      (hreg _ fun Q' hQ' => by rw [h_step_29668 Q hQ Q' hQ']; split_ifs <;> norm_num)).2 Q
      ((hS Q).2 hQ) (by rw [h_step_13317 Q hQ]; norm_num)
    omega
  have h_step_2030 : ∀ g : E, g ≠ 0 → P.aux_sym_61 (Algebra.norm F g) =
      ∑ Q ∈ S, Q.aux_sym_61 g * P.aux_sym_61 (Algebra.norm F (π Q)) := by
    intro g hg
    set w : E := ∏ Q ∈ S, π Q ^ Q.aux_sym_61 g with hw
    have hw0 : w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q hQ => zpow_ne_zero _ (aux_sym_5293 Q hQ)
    have h_step_46369 : ∀ Q' ∈ S, Q'.aux_sym_61 w = Q'.aux_sym_61 g := by
      intro Q' hQ'
      rw [hw, prod_of_finset_lem_6 hM Q' S _ fun Q hQ => zpow_ne_zero _ (aux_sym_5293 Q hQ)]
      rw [Finset.sum_eq_single Q']
      · rw [Q'.aux_eq_lem_11419 hM (aux_sym_5293 Q' hQ'), h_step_13317 Q' hQ', mul_one]
      · intro Q hQ aux_sym_8036
        rw [Q'.aux_eq_lem_11419 hM (aux_sym_5293 Q hQ), h_step_44567 Q hQ Q' hQ' (Ne.symm aux_sym_8036), mul_zero]
      · intro h; exact absurd hQ' h
    have hu0 : g * w⁻¹ ≠ 0 := mul_ne_zero hg (inv_ne_zero hw0)
    have hu : P.aux_sym_61 (Algebra.norm F (g * w⁻¹)) = 0 := by
      refine hunit _ hu0 fun Q' hQ' => ?_
      rw [hM k E Q' _ _ hg (inv_ne_zero hw0), Q'.aux_eq_lem_15486 hM hw0, h_step_46369 Q' hQ']
      ring
    have h_step_41195 : P.aux_sym_61 (Algebra.norm F g) = P.aux_sym_61 (Algebra.norm F (g * w⁻¹ * w)) := by
      rw [inv_mul_cancel_right₀ hw0]
    rw [h_step_41195, h_step_41744 _ _ hu0 hw0, hu, zero_add, hw, map_prod,
      prod_of_finset_lem_6 hM P S _ fun Q hQ => Algebra.norm_ne_zero_iff.mpr (zpow_ne_zero _ (aux_sym_5293 Q hQ))]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact h_step_43141 _ _ (aux_sym_5293 Q hQ)
  set t : F := P.aux_sym_350 with ht
  have aux_sym_799 : P.aux_sym_61 t = 1 := P.aux_eq_lem_12895 hP
  have aux_sym_9449 : t ≠ 0 := P.aux_ne_zero_lem_266 hP
  have h_step_19783 : ∀ Q ∈ S, Q.aux_sym_61 (algebraMap F E t) = Q.aux_sym_5212 F := by
    intro Q hQ
    rw [h_step_16706 k F E Q t aux_sym_9449, (hS Q).2 hQ, aux_sym_799, mul_one]
  have h_step_5122 : ∀ Q ∈ S, 0 < Q.aux_sym_5212 F := by
    intro Q hQ
    by_contra h0
    have h_step_51736 : Q.aux_sym_5212 F = 0 := by omega
    have h_step_26621 : Q.aux_sym_61 (algebraMap F E t) = 0 := by rw [h_step_19783 Q hQ, h_step_51736]; rfl
    have hmem : algebraMap F E t⁻¹ ∈ Q.R := by
      rw [map_inv₀]
      refine (hR k E Q _).2 (Or.inr ?_)
      rw [Q.aux_eq_lem_15486 hM ((_root_.map_ne_zero _).mpr aux_sym_9449), h_step_26621]; rfl
    have hP' := (hR k F P t⁻¹).1 ((alg_hom_iff_lem_54 ((hS Q).2 hQ) t⁻¹).2 hmem)
    rcases hP' with h | h
    · exact inv_ne_zero aux_sym_9449 h
    · rw [P.aux_eq_lem_15486 hM aux_sym_9449, aux_sym_799] at h; omega
  have aux_sym_8921 := h_step_2030 (algebraMap F E t) ((_root_.map_ne_zero _).mpr aux_sym_9449)
  rw [Algebra.norm_algebraMap, P.aux_lem_108 hM aux_sym_9449, aux_sym_799, mul_one] at aux_sym_8921
  have hsum' : ∑ Q ∈ S, (Q.aux_sym_5212 F : ℤ) * (P.aux_sym_61 (Algebra.norm F (π Q)) - 1) = 0 := by
    have h1 : ((∑ Q ∈ S, Q.aux_sym_5212 F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by rw [hsum]
    push_cast at h1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, aux_sym_8921]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun Q hQ => by rw [h_step_19783 Q hQ]
  have hc : ∀ Q ∈ S, P.aux_sym_61 (Algebra.norm F (π Q)) = 1 := by
    intro Q hQ
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ =>
      mul_nonneg (by positivity) (sub_nonneg.mpr (hc1 Q hQ))).1 hsum' Q hQ
    rcases mul_eq_zero.1 h with h | h
    · have := h_step_5122 Q hQ; omega
    · omega
  rw [h_step_2030 f hf]
  exact Finset.sum_congr rfl fun Q hQ => by rw [hc Q hQ, mul_one]

end aux_sym_5167.AuxNs6291
