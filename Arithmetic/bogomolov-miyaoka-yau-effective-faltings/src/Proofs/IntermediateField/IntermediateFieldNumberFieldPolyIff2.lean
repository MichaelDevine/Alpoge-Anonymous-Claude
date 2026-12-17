import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs2045

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]

theorem aux_iff_lem_631 (hM : auxDef_6758) (hR : auxDef_6227) (Q : aux_sym_9762 k K) {a : K} (ha : a ≠ 0) :
    Q.aux_decl_218 1 a ↔ a ∈ Q.R ∧ a⁻¹ ∉ Q.R := by
  rw [hR k K Q a, hR k K Q a⁻¹, Q.aux_iff_lem_967 ha, Q.aux_iff_lem_967 ha, Q.aux_iff_lem_967 (inv_ne_zero ha),
    Q.aux_eq_lem_15486 hM ha]
  omega

theorem prod_mem_of_finset_lem_9 (hM : auxDef_6758) (Q : aux_sym_9762 k K) {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, Q.aux_decl_218 0 (f i)) : Q.aux_decl_218 0 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inr (by simp [Q.aux_lem_603 hM])
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have := Q.aux_sym_1014 hM (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at this

theorem aux_lem_27939 (hM : auxDef_6758) (Q : aux_sym_9762 k K) {n : ℤ} {a : K} (ha : Q.aux_decl_218 n a) (m : ℕ) :
    Q.aux_decl_218 (m * n) (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by simp [Q.aux_lem_603 hM])
  | succ m ih =>
    rw [pow_succ]
    have := Q.aux_sym_1014 hM ih ha
    convert this using 1
    push_cast
    ring

theorem aux_lem_33404 (hM : auxDef_6758) (Q : aux_sym_9762 k K) {a : K} (ha : Q.aux_decl_218 1 a) {m : ℕ} (hm : 0 < m) :
    Q.aux_decl_218 1 (a ^ m) := by
  have h1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  exact Q.aux_lem_27824 (by linarith) (aux_lem_27939 hM Q ha m)

theorem aux_lem_9275 (aux_sym_5944 : auxDef_9554) (hD : auxDef_6839) (hP : intermediateFieldFinrankAlgHomDef_3) {a : K}
    (ha : ∀ c : k, a ≠ algebraMap k K c) : ∃ Q : aux_sym_9762 k K, Q.aux_decl_218 1 a := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  by_contra hno
  have hle : ∀ Q : aux_sym_9762 k K, Q.aux_sym_61 a ≤ 0 := fun Q => by
    by_contra hpos
    exact hno ⟨Q, (Q.aux_iff_lem_967 ha0).2 (by omega)⟩
  obtain ⟨hfin, h_step_52772⟩ := hP k K a ha
  have aux_sym_8921 := hD k K a ha0
  have h1 : (AuxNs6291.aux_decl_448 k a).aux_sym_5160 = -(AuxNs6291.aux_decl_448 k a).aux_sym_377 := by
    unfold AuxNs6291.AuxNs84.aux_sym_5160 AuxNs6291.AuxNs84.aux_sym_377
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [aux_sym_171 aux_sym_5944 ha0 Q]
    exact max_eq_right (by linarith [hle Q])
  have h2 : 0 < Module.finrank (IntermediateField.adjoin k {a}) K := Module.finrank_pos
  omega

theorem of_alg_hom_lem_61 (hC : AuxNs2638) (hV : Val.AuxNs263) (X : Frame k K) {s : ℕ} (b : Fin s → k)
    (hB : AuxNs364 X b) {w : ℕ} (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) (l : Fin s)
    (y : aux_sym_9762 k K) (hy : y.aux_decl_218 1 (X.x - algebraMap k K (b l))) : y.aux_decl_218 1 (φ * aux_sym_310 X b ^ w) := by
  obtain ⟨aux_sym_6778, -, -, -, hO⟩ := hV.aux_sym_3699 k K X s b hB
  obtain ⟨-, -, hK, -, h_step_12431⟩ := (hO y).2 (b l) hy
  have h_step_9063 := (hC.aux_sym_3971 k K _ φ).1 hφ y
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h_step_9063
  rw [hK] at h_step_9063
  have aux_sym_8036 : X.x - algebraMap k K (b l) ≠ 0 := by
    intro h
    apply aux_sym_6778
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap _
  have he : 1 ≤ y.aux_sym_61 (X.x - algebraMap k K (b l)) := (y.aux_iff_lem_967 aux_sym_8036).1 hy
  have h_step_25383 : aux_sym_310 X b = (X.x - algebraMap k K (b l)) *
      ∏ j ∈ Finset.univ.erase l, (X.x - algebraMap k K (b j)) :=
    (Finset.mul_prod_erase _ (fun i => X.x - algebraMap k K (b i)) (Finset.mem_univ l)).symm
  have hd : y.aux_decl_218 (y.aux_sym_61 (X.x - algebraMap k K (b l))) (aux_sym_310 X b) := by
    rw [h_step_25383]
    have := y.aux_sym_1014 hC.aux_sym_7194 (Or.inr le_rfl : y.aux_decl_218 (y.aux_sym_61 (X.x - algebraMap k K (b l))) _)
      (prod_mem_of_finset_lem_9 hC.aux_sym_7194 y (Finset.univ.erase l) (fun j => X.x - algebraMap k K (b j)) fun j hj =>
        Or.inr (h_step_12431 (b j) fun h => (Finset.ne_of_mem_erase hj) (hB.inj h)).symm.le)
    rwa [add_zero] at this
  have := y.aux_sym_1014 hC.aux_sym_7194 h_step_9063 (aux_lem_27939 hC.aux_sym_7194 y hd w)
  refine y.aux_lem_27824 ?_ this
  have hw1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have h_step_35653 : -((w : ℤ) * (y.aux_sym_61 (X.x - algebraMap k K (b l)) - 1)) +
      (w : ℤ) * y.aux_sym_61 (X.x - algebraMap k K (b l)) = w := by ring
  omega

end AuxNs2045

theorem AuxNs2045 : auxDef_1219 := by
  intro hC hV K _ _ _ X s b hB w i hw hi φ hφ l
  classical
  obtain ⟨aux_sym_6778, hfd, -, -, -⟩ := hV.aux_sym_3699 aux_sym_7787 K X s b hB
  have : FiniteDimensional (IntermediateField.adjoin aux_sym_7787 {X.x}) K := hfd
  have h_step_32846 : IntermediateField.adjoin aux_sym_7787 {X.x} ≠ ⊥ := by
    intro h
    have hx : X.x ∈ IntermediateField.adjoin aux_sym_7787 {X.x} :=
      IntermediateField.mem_adjoin_simple_self aux_sym_7787 X.x
    rw [h, IntermediateField.mem_bot] at hx
    obtain ⟨c, hc⟩ := hx
    exact aux_sym_6778 (hc ▸ isAlgebraic_algebraMap c)
  have : AuxNs699 aux_sym_7787 (IntermediateField.adjoin aux_sym_7787 {X.x}) :=
    (hC.fld_1821 aux_sym_7787 K _ h_step_32846).1
  have ha0 : ∀ c : aux_sym_7787, X.x - algebraMap aux_sym_7787 K (b l) ≠ algebraMap aux_sym_7787 K c := by
    intro c hc
    apply aux_sym_6778
    have : X.x = algebraMap aux_sym_7787 K (c + b l) := by rw [map_add, ← hc]; ring
    rw [this]
    exact isAlgebraic_algebraMap _
  have hane : X.x - algebraMap aux_sym_7787 K (b l) ≠ 0 := by simpa using ha0 0
  obtain ⟨Q, hQ⟩ := AuxNs2045.aux_lem_9275 hC.fld_2726 hC.fld_2902 hC.aux_sym_5160 ha0
  let g := IntermediateField.AdjoinSimple.gen aux_sym_7787 X.x
  let u : IntermediateField.adjoin aux_sym_7787 {X.x} := g - algebraMap aux_sym_7787 _ (b l)
  have hu : algebraMap (IntermediateField.adjoin aux_sym_7787 {X.x}) K u =
      X.x - algebraMap aux_sym_7787 K (b l) := by
    simp only [u, g, map_sub, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← IsScalarTower.algebraMap_apply]
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu
    exact hane hu.symm
  let P := Q.aux_sym_277 (IntermediateField.adjoin aux_sym_7787 {X.x})
  have h_step_56023 := (AuxNs2045.aux_iff_lem_631 hC.aux_sym_7194 hC.aux_sym_1768 Q hane).1 hQ
  have aux_sym_3171 : ∀ Q' : aux_sym_9762 aux_sym_7787 K, Q'.aux_sym_277 (IntermediateField.adjoin aux_sym_7787 {X.x}) = P →
      Q'.aux_decl_218 1 (X.x - algebraMap aux_sym_7787 K (b l)) := by
    intro Q' hQ'
    have hR : ∀ z : IntermediateField.adjoin aux_sym_7787 {X.x},
        algebraMap _ K z ∈ Q'.R ↔ algebraMap _ K z ∈ Q.R := by
      intro z
      have : z ∈ (Q'.aux_sym_277 (IntermediateField.adjoin aux_sym_7787 {X.x})).R ↔ z ∈ P.R := by rw [hQ']
      simpa [P, aux_sym_9762.aux_sym_277, ValuationSubring.mem_comap] using this
    rw [AuxNs2045.aux_iff_lem_631 hC.aux_sym_7194 hC.aux_sym_1768 Q' hane, ← hu, ← map_inv₀, hR, hR, map_inv₀,
      hu]
    exact h_step_56023
  have h_step_41377 : P.aux_decl_218 1 u := by
    rw [AuxNs2045.aux_iff_lem_631 hC.aux_sym_7194 hC.aux_sym_1768 P hu0]
    have h1 : u ∈ P.R ↔ algebraMap _ K u ∈ Q.R := by
      simp [P, aux_sym_9762.aux_sym_277, ValuationSubring.mem_comap]
    have h2 : u⁻¹ ∈ P.R ↔ algebraMap _ K u⁻¹ ∈ Q.R := by
      simp [P, aux_sym_9762.aux_sym_277, ValuationSubring.mem_comap]
    rw [h1, h2, map_inv₀, hu]
    exact h_step_56023
  have hψ : ∀ Q' : aux_sym_9762 aux_sym_7787 K, Q'.aux_sym_277 (IntermediateField.adjoin aux_sym_7787 {X.x}) = P →
      Q'.aux_decl_218 1 ((φ * aux_sym_310 X b ^ w) ^ i) := fun Q' h =>
    AuxNs2045.aux_lem_33404 hC.aux_sym_7194 Q'
      (AuxNs2045.of_alg_hom_lem_61 hC hV X b hB hw hφ l Q' (aux_sym_3171 Q' h)) hi
  have aux_sym_1515 : ∀ Q' : aux_sym_9762 aux_sym_7787 K, Q'.aux_sym_277 (IntermediateField.adjoin aux_sym_7787 {X.x}) = P →
      Q'.val ((φ * aux_sym_310 X b ^ w) ^ i) = 0 := fun Q' h =>
    Q'.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
      (by rw [map_zero, sub_zero]; exact hψ Q' h)
  obtain ⟨S, hS, h_step_36023, aux_sym_8200⟩ := hC.fld_1410 aux_sym_7787 (IntermediateField.adjoin aux_sym_7787 {X.x}) K P
    ((φ * aux_sym_310 X b ^ w) ^ i) (fun Q' h => Q'.aux_lem_27824 (by norm_num) (hψ Q' h))
  have hd : 0 < Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K := Module.finrank_pos
  have aux_sym_1276 : (LinearMap.mulLeft (IntermediateField.adjoin aux_sym_7787 {X.x})
      ((φ * aux_sym_310 X b ^ w) ^ i)).charpoly.natDegree =
      Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K := LinearMap.charpoly_natDegree _
  have h_step_16576 := LinearMap.charpoly_monic (LinearMap.mulLeft (IntermediateField.adjoin aux_sym_7787 {X.x})
      ((φ * aux_sym_310 X b ^ w) ^ i))
  have hrhs : ∏ Q' ∈ S, (Polynomial.X - Polynomial.C (Q'.val ((φ * aux_sym_310 X b ^ w) ^ i))) ^
      Q'.aux_sym_5212 (IntermediateField.adjoin aux_sym_7787 {X.x}) =
      (Polynomial.X : aux_sym_7787[X]) ^ ∑ Q' ∈ S, Q'.aux_sym_5212 (IntermediateField.adjoin aux_sym_7787 {X.x}) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q' hQ' => ?_
    rw [aux_sym_1515 Q' ((hS Q').2 hQ'), map_zero, sub_zero]
  rw [hrhs] at aux_sym_8200
  have aux_sym_8282 : ∀ j, j ≤ Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K →
      P.val ((LinearMap.mulLeft (IntermediateField.adjoin aux_sym_7787 {X.x})
        ((φ * aux_sym_310 X b ^ w) ^ i)).charpoly.coeff j) =
      ((Polynomial.X : aux_sym_7787[X]) ^
        ∑ Q' ∈ S, Q'.aux_sym_5212 (IntermediateField.adjoin aux_sym_7787 {X.x})).coeff j := by
    intro j hj
    have := congrArg (fun p : aux_sym_7787[X] => p.coeff j) aux_sym_8200
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, aux_sym_1276] at this
    rw [ite_eq_left (by omega)] at this
    exact this
  have htop := aux_sym_8282 _ le_rfl
  rw [← aux_sym_1276, h_step_16576.coeff_natDegree, aux_sym_1276, Polynomial.coeff_X_pow] at htop
  have aux_sym_3753 : P.val (1 : IntermediateField.adjoin aux_sym_7787 {X.x}) = 1 := by
    have := P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (1 : aux_sym_7787)
    rwa [map_one] at this
  rw [aux_sym_3753] at htop
  have hm : Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K =
      ∑ Q' ∈ S, Q'.aux_sym_5212 (IntermediateField.adjoin aux_sym_7787 {X.x}) := by
    by_contra aux_sym_8036
    rw [ite_eq_right aux_sym_8036] at htop
    exact one_ne_zero htop
  have hsub := aux_sym_8282 (Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K - 1) (by omega)
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hsub
  have htrace : Algebra.trace (IntermediateField.adjoin aux_sym_7787 {X.x}) K ((φ * aux_sym_310 X b ^ w) ^ i) =
      -(LinearMap.mulLeft (IntermediateField.adjoin aux_sym_7787 {X.x})
        ((φ * aux_sym_310 X b ^ w) ^ i)).charpoly.coeff
          (Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K - 1) := by
    have : Nonempty (Fin (Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K)) :=
      ⟨⟨0, hd⟩⟩
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace _ (Module.finBasis _ K),
      Matrix.trace_eq_neg_charpoly_coeff, LinearMap.charpoly_toMatrix, Fintype.card_fin]
    rfl
  have hc1 := P.aux_sym_1310 hC.aux_sym_7926
    (h_step_36023 (Module.finrank (IntermediateField.adjoin aux_sym_7787 {X.x}) K - 1))
  rw [hsub, map_zero, sub_zero] at hc1
  have h_step_9945 : P.aux_decl_218 1 (Algebra.trace (IntermediateField.adjoin aux_sym_7787 {X.x}) K
      ((φ * aux_sym_310 X b ^ w) ^ i)) := by
    rw [htrace]
    exact P.aux_sym_7075 hC.aux_sym_7194 hc1
  have h_step_31501 := (hV.aux_sym_1537 aux_sym_7787 K X s b hB w φ hφ i).1
  obtain ⟨q, hq⟩ :=
    Polynomial.X_sub_C_dvd_sub_C_eval (a := b l) (p := aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i))
  have hrel : Polynomial.aeval g (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)) -
      algebraMap aux_sym_7787 _ ((aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)).eval (b l)) =
        u * Polynomial.aeval g q := by
    have := congrArg (Polynomial.aeval g) hq
    simpa [u, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using this
  have h_step_52882 : g ∈ P.R := by
    have hu' : u ∈ P.R := (hC.aux_sym_1768 aux_sym_7787 _ P u).2 (P.aux_lem_27824 (by norm_num) h_step_41377)
    have : g = u + algebraMap aux_sym_7787 _ (b l) := by simp [u]
    rw [this]
    exact add_mem hu' (P.alg_hom_fld_13 (b l))
  have h_step_14299 : Polynomial.aeval g q ∈ P.R := by
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (P.alg_hom_fld_13 _) (pow_mem h_step_52882 _)
  have h_step_25594 : P.aux_decl_218 1 (u * Polynomial.aeval g q) := by
    have := P.aux_sym_1014 hC.aux_sym_7194 h_step_41377 ((hC.aux_sym_1768 aux_sym_7787 _ P _).1 h_step_14299)
    rwa [add_zero] at this
  rw [← hrel] at h_step_25594
  have h_step_3965 : Polynomial.aeval g (aux_sym_79 X ((φ * aux_sym_310 X b ^ w) ^ i)) =
      Algebra.trace (IntermediateField.adjoin aux_sym_7787 {X.x}) K ((φ * aux_sym_310 X b ^ w) ^ i) := h_step_31501
  rw [h_step_3965] at h_step_25594
  have hfin := P.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 h_step_9945 h_step_25594
  rw [sub_sub_cancel] at hfin
  exact P.eq_zero_of_alg_hom_lem_28 hC.fld_124 hfin

end aux_sym_5167.AuxNs6225.aux_sym_3661
