import Proofs.ArtinGalois.ArtinGaloisNs2CoreArithmeticPred12
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ConvexMeasureNs30

open Module Arithmetic2.CoreArithmeticNs3662
open scoped Classical Matrix


variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem abs_eq_zero_lem_108 (hC : LinearRecurrenceNs64) (f : F) : {P : Place Ω F | ¬P.suppSumProdDef 0 f}.Finite := by
  by_cases hf : f = 0
  · simp [hf, Place.suppSumProdDef]
  · exact (hC.val_fld_6160 Ω F f hf).subset fun P hP h0 => hP (Or.inr h0.ge)

omit [MatrixLinearNs232 Ω F] in
theorem matrix_linear_ne_lem_82 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem combinatorics_graph_eq_zero_lem_322 (hC : LinearRecurrenceNs64) (P : Place Ω F) {z : F} (hz : P.nat_deg_exists_lem z = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.mvpoly_poly_tot_deg_exists_lem z i 1 = 0 := by
  have h := (hC.val_fld_2580 Ω F P z 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) hz
    (P.matrix_linear_le_lem_2294 0) (by omega) ?_).2 i (by simp; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite, ite_mul]
    omega

theorem matrix_linear_eq_lem_2114 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (P : Place Ω F) (hx : P.suppSumProdDef 0 X.x) (hK : X.K P = 0) :
    P.nat_deg_exists_lem (X.x - algebraMap Ω F (P.val X.x)) = 1 := by
  set z' := X.x - algebraMap Ω F (P.val X.x) with hz'
  have h_step_hyp_21172 : z' ≠ 0 := sub_ne_zero.2 (matrix_linear_ne_lem_82 X _)
  have h1 : 1 ≤ P.nat_deg_exists_lem z' := (P.core_arithmetic_eq_lem_11278 hC hx).resolve_left h_step_hyp_21172
  by_contra coeff_ne_zero_of_val_lem
  have hz : P.nat_deg_exists_lem P.polynomial_rings_exists_lem_18 = 1 := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  obtain ⟨h_le_hyp_13344, h_val_ne_zero_hyp_18⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
  have hDz : P.nat_deg_exists_lem (X.D P.polynomial_rings_exists_lem_18) = 0 := by omega
  obtain ⟨-, matrix_linear_eq_lem_5150⟩ := hC.val_fld_568 Ω F P P.polynomial_rings_exists_lem_18 (X.D.restrictScalars ℤ) 0 hz (fun c => by simp)
  have e := matrix_linear_eq_lem_5150 z' (P.nat_deg_exists_lem z' - 1)
  have hD1 : (X.D.restrictScalars ℤ) z' = 1 := by simp [z', X.hD]
  rw [hD1, combinatorics_graph_eq_zero_lem_322 hC P hz (by omega)] at e
  simp only [Derivation.coe_restrictScalars, hDz, Derivation.zero_apply, zero_add] at e
  have hI : Finset.Icc (0 : ℤ) (P.nat_deg_exists_lem z' - 1 + 1 - P.nat_deg_exists_lem z') = {0} := by
    rw [show P.nat_deg_exists_lem z' - 1 + 1 - P.nat_deg_exists_lem z' = 0 by ring]
    rfl
  rw [hI, Finset.sum_singleton] at e
  have c1 := (hC.val_fld_4136 Ω F P P.polynomial_rings_exists_lem_18 (X.D P.polynomial_rings_exists_lem_18) hz h_le_hyp_13344).2
  have c2 := (hC.val_fld_4136 Ω F P P.polynomial_rings_exists_lem_18 z' hz h_step_hyp_21172).2
  rw [hDz] at c1
  have matrix_linear_eq_lem_12938 : ((P.nat_deg_exists_lem z' - 1 - 0 + 1 : ℤ) : Ω) ≠ 0 := by
    have := MatrixLinearNs232.val_fld_5046 (k := Ω) (F := F)
    rw [show P.nat_deg_exists_lem z' - 1 - 0 + 1 = P.nat_deg_exists_lem z' by ring]
    exact_mod_cast (show P.nat_deg_exists_lem z' ≠ 0 by omega)
  rw [show P.nat_deg_exists_lem z' - 1 - 0 + 1 = P.nat_deg_exists_lem z' by ring] at e matrix_linear_eq_lem_12938
  exact mul_ne_zero (mul_ne_zero c1 matrix_linear_eq_lem_12938) c2 e.symm

theorem inj_exists_lem_58 (hC : LinearRecurrenceNs64) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ConvexMeasureNs256 d a) : ∃ B : Finset (Place Ω F), ∀ P, P ∉ B → P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18) := by
  refine ⟨(abs_eq_zero_lem_108 hC X.x).toFinset ∪ (abs_eq_zero_lem_108 hC (a X.x)).toFinset ∪ X.K.support, fun P hP => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or,
    not_not] at hP
  obtain ⟨⟨hx, hax⟩, hK⟩ := hP
  have hz := matrix_linear_eq_lem_2114 hC X P hx hK
  obtain ⟨h_witt_le_hyp, -⟩ := hC.val_fld_568 Ω F P _ a d hz ha
  have hmem : a (X.x - algebraMap Ω F (P.val X.x)) ∈ P.R := by
    rw [map_sub, ha, hC.val_fld_892]
    exact P.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hax (P.artin_galois_eq_lem_1500 hC.val_fld_270 _)
  have coreArithmeticDef_1500 : P.polynomial_rings_exists_lem_18 ∈ P.R :=
    (hC.val_fld_892 Ω F P _).2 (Or.inr (by rw [P.matrix_linear_exists_lem_1188 hC.val_fld_3306]; omega))
  exact (hC.val_fld_892 Ω F P _).1 (h_witt_le_hyp.2 hmem _ coreArithmeticDef_1500)


def matrixLinearDef_1520 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (P : Place Ω F) : F →ₗ[Ω] Ω where
  toFun := X.tensor_liouville_le_lem_2 P
  map_add' f g := (hC.val_fld_5768 Ω F X P f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, (hC.val_fld_5768 Ω F X P f 0 c).2, smul_eq_mul, RingHom.id_apply]

theorem matrix_linear_eq_lem_12924 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (P : Place Ω F) (f : F) : matrixLinearDef_1520 hC X P f = X.tensor_liouville_le_lem_2 P f :=
  rfl

def mvpoly_poly_eq_lem_28 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (S : Finset (Place Ω F)) : F →ₗ[Ω] Dual Ω (X.R 2 0) :=
  LinearMap.mk₂ Ω (fun h (q : X.R 2 0) => ∑ P ∈ S, matrixLinearDef_1520 hC X P (h * q))
    (fun h h' q => by simp [add_mul, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])
    (fun h q q' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])

theorem coeff_sum_mem_of_supp_lem (hC : LinearRecurrenceNs64) (X : Frame Ω F) (S : Finset (Place Ω F)) (h : F) (q : X.R 2 0) :
    mvpoly_poly_eq_lem_28 hC X S h q = ∑ P ∈ S, X.tensor_liouville_le_lem_2 P (h * q) :=
  rfl

theorem matrix_linear_prop_lem_96 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (P : Place Ω F) {u : F} (hu : P.suppSumProdDef 0 u) :
    P.suppSumProdDef (X.K P) (u / X.D P.polynomial_rings_exists_lem_18) := by
  obtain ⟨hD0, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P (P.matrix_linear_exists_lem_1188 hC.val_fld_3306)
  have hi : P.suppSumProdDef (X.K P) (X.D P.polynomial_rings_exists_lem_18)⁻¹ := Or.inr (by rw [P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hD0]; omega)
  simpa [div_eq_mul_inv] using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 hu hi

theorem sum_exists_lem_266 (hC : LinearRecurrenceNs64) (X : Frame Ω F) (S : Finset (Place Ω F)) {P : Place Ω F} (hP : P ∈ S)
    {q : F} (hq : q ≠ 0) : ∃ h, ∑ Q ∈ S, X.tensor_liouville_le_lem_2 Q (h * q) ≠ 0 := by
  have hM := hC.val_eq_lem_308
  set z := P.polynomial_rings_exists_lem_18
  have hz : P.nat_deg_exists_lem z = 1 := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have h_step_hyp_21172 : z ≠ 0 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  obtain ⟨hD0, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
  set m : ℤ := -X.K P - 1 - P.nat_deg_exists_lem q
  obtain ⟨h, hh⟩ := hC.val_fld_1120 Ω F S (fun Q => if Q = P then z ^ m else 0)
    (fun Q => if Q = P then m + 1 else -X.K Q - Q.nat_deg_exists_lem q)
  refine ⟨h, ?_⟩
  have h_ne_zero_hyp_526 : z ^ m ≠ 0 := zpow_ne_zero _ h_step_hyp_21172
  have h_norm_sum_le_hyp_2 : P.nat_deg_exists_lem (z ^ m) = m := by rw [P.artin_galois_eq_zero_lem_668 hM h_step_hyp_21172, hz, mul_one]
  have h_mem_hyp_10 : P.nat_deg_exists_lem h = m := by
    have e := hh P hP
    simp only [ite_true] at e
    have hsum : z ^ m + (h - z ^ m) = h := by ring
    rcases e with e | e
    · rw [sub_eq_zero] at e
      rw [e, h_norm_sum_le_hyp_2]
    · rw [← hsum, P.core_arithmetic_eq_lem_19856 hC h_ne_zero_hyp_526 (by omega), h_norm_sum_le_hyp_2]
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    intro e
    rw [e, Place.artin_galois_eq_zero_lem_4] at h_mem_hyp_10
    rcases hh P hP with e' | e'
    · simp only [ite_true, e, zero_sub, neg_eq_zero] at e'
      exact h_ne_zero_hyp_526 e'
    · simp only [ite_true, e, zero_sub, P.artin_galois_eq_lem_102 hM, h_norm_sum_le_hyp_2] at e'
      omega
  rw [Finset.sum_eq_single P]
  · have hg : P.suppSumProdDef (-X.K P - 1) (h * q) := Or.inr (by rw [hM Ω F P h q infPlaceFinPlaceDiscrDef hq, h_mem_hyp_10]; omega)
    rw [hC.val_fld_2530 Ω F X P z (h * q) hz hg]
    have coeff_ne_zero_of_val_lem : h * q * z / X.D z ≠ 0 := by
      simp [infPlaceFinPlaceDiscrDef, hq, h_step_hyp_21172, hD0]
    have h_step_hyp_30152 : P.nat_deg_exists_lem (h * q * z / X.D z) = 0 := by
      rw [P.sum_prod_ne_zero_lem_10 hM (by simp [infPlaceFinPlaceDiscrDef, hq, h_step_hyp_21172]) hD0, hM Ω F P _ _ (mul_ne_zero infPlaceFinPlaceDiscrDef hq) h_step_hyp_21172,
        hM Ω F P h q infPlaceFinPlaceDiscrDef hq, h_mem_hyp_10, hz]
      omega
    exact (P.core_arithmetic_iff_lem_16 hC coeff_ne_zero_of_val_lem (Or.inr h_step_hyp_30152.ge)).2 h_step_hyp_30152
  · intro Q hQ hQP
    apply hC.val_fld_6264 Ω F X Q
    have e := hh Q hQ
    simp only [hQP, ite_false, sub_zero] at e
    have := Q.matrix_linear_le_lem_176 hM e (Or.inr le_rfl : Q.suppSumProdDef (Q.nat_deg_exists_lem q) q)
    exact Q.sum_mem_lem_1812 (le_of_eq (by ring)) this
  · intro h'
    exact absurd hP h'

theorem polynomial_rings_exists_lem_174 (hC : LinearRecurrenceNs64) (X : Frame Ω F) [FiniteDimensional Ω (X.R 2 0)] (S : Finset (Place Ω F))
    {P : Place Ω F} (hP : P ∈ S) : LinearMap.range (mvpoly_poly_eq_lem_28 hC X S) = ⊤ := by
  have hW : (LinearMap.range (mvpoly_poly_eq_lem_28 hC X S)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨h, hh⟩ := sum_exists_lem_266 hC X S hP (q := (q : F)) (by simpa using h0)
    exact hh (hq _ ⟨h, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (mvpoly_poly_eq_lem_28 hC X S)), hW,
    Submodule.dualAnnihilator_bot]

end Arithmetic2.Parshin.ArtinGaloisNs2.ConvexMeasureNs30

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module Arithmetic2.CoreArithmeticNs3662 ConvexMeasureNs30
open scoped Classical Matrix

theorem matrix_linear_eq_lem_3922 : IsArtinGaloisEqPred1638 := by
  intro k abs_exists_lem_148 L Ω F _ _ _ _ _ _ t hB hg C r ξ d a core_arithmetic_eq_lem_3242 h_finrank_le_hyp_120 hlift matrix_linear_exists_of_surj_lem
  have hC : LinearRecurrenceNs64 := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hM := hC.val_eq_lem_308
  set X := C.X with hX
  have : FiniteDimensional Ω (X.R 2 0) := hC.val_fld_3990 Ω F _
  set bas := Module.finBasis Ω (X.R 2 0)
  set η : Fin (finrank Ω (X.R 2 0)) → F := fun j => (bas j : F) with hη
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F X
  set κ : Fin (finrank Ω (X.R 2 0)) → Ω := fun j => sumDef_80 X a (η j) with hκ
  have h_sum_hyp_86 : ∀ j, κ j = θ d (bas j) := fun j => hθ d a hlift (bas j)
  set S := (abs_eq_zero_lem_108 (Ω := Ω) hC X.x).toFinset with h_step_hyp_43226
  have hS : ∀ P : Place Ω F, P ∈ S ↔ X.x ∉ P.R := fun P => by
    rw [h_step_hyp_43226, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hC.val_fld_892]
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hC.val_fld_4084 Ω F X.x fun P => by
      have := h P
      rwa [hS, not_not, hC.val_fld_892] at this
    exact matrix_linear_ne_lem_82 X c hc
  have h_step_hyp_46074 : ∀ i, ∃ h, mvpoly_poly_eq_lem_28 hC X S h = bas.coord i := fun i => by
    have : bas.coord i ∈ LinearMap.range (mvpoly_poly_eq_lem_28 hC X S) := by
      rw [polynomial_rings_exists_lem_174 hC X S hP₀]
      exact Submodule.mem_top
    exact this
  choose h hh using h_step_hyp_46074
  obtain ⟨B, h_sum_hyp_130⟩ := inj_exists_lem_58 hC X hlift
  set T := S ∪ B with hT
  set h_step_hyp_9692 : ValuationSubring F → Fin (finrank Ω (X.R 2 0)) → F := fun V j => if X.x ∈ V then 0 else h j
    with h_step_hyp_39008
  set g : Place Ω F → F := fun P => a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 - ∑ j, κ j • h_step_hyp_9692 P.R j with hg'
  have witt_subspace_eq_zero_lem_174 : ∀ P j, P ∉ S → h_step_hyp_9692 P.R j = 0 := fun P j hP => by
    rw [hS, not_not] at hP
    simp [h_step_hyp_9692, hP]
  have hon : ∀ P j, P ∈ S → h_step_hyp_9692 P.R j = h j := fun P j hP => by
    rw [hS] at hP
    simp [h_step_hyp_9692, hP]
  have h_sum_hyp_218 : ∀ q ∈ X.R 1 (-(-X.K)), ∑ P ∈ T, X.tensor_liouville_le_lem_2 P (g P * q) = 0 := by
    intro q hq
    have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
      simp only [Frame.R]
      congr 1
      abel
    rw [hR] at hq
    set q' : X.R 2 0 := ⟨q, hq⟩
    have h_step_hyp_59636 : ∀ P : Place Ω F, P.suppSumProdDef (-(2 * X.K P)) q := fun P => by
      have := (hC.val_fld_2362 Ω F _ q).1 hq P
      simpa using this
    have hsplit : ∀ P, X.tensor_liouville_le_lem_2 P (g P * q) = X.tensor_liouville_le_lem_2 P (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) -
        ∑ j, κ j * X.tensor_liouville_le_lem_2 P (h_step_hyp_9692 P.R j * q) := fun P => by
      rw [← matrix_linear_eq_lem_12924 hC, ← matrix_linear_eq_lem_12924 hC]
      have : g P * q = q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18 - ∑ j, κ j • (h_step_hyp_9692 P.R j * q) := by
        simp only [g, sub_mul, Finset.sum_mul, smul_mul_assoc]
        ring
      rw [this, map_sub, map_sum]
      simp [matrix_linear_eq_lem_12924]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hA : ∑ P ∈ T, X.tensor_liouville_le_lem_2 P (q * a P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) = sumDef_80 X a q := by
      rw [sumDef_80, finsum_eq_sum_of_support_subset _ (s := T)]
      intro P hP
      by_contra h_step_hyp_50318
      apply hP
      apply hC.val_fld_6264 Ω F X P
      have h1 := P.matrix_linear_le_lem_176 hM (h_step_hyp_59636 P) (matrix_linear_prop_lem_96 hC X P (h_sum_hyp_130 P fun hb => h_step_hyp_50318 (Finset.mem_union_right _ hb)))
      rw [mul_div_assoc]
      exact P.sum_mem_lem_1812 (le_of_eq (by ring)) h1
    have hB' : ∑ P ∈ T, ∑ j, κ j * X.tensor_liouville_le_lem_2 P (h_step_hyp_9692 P.R j * q) = ∑ j, κ j * bas.repr q' j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := B)) fun P _ hP => by
        rw [witt_subspace_eq_zero_lem_174 P j hP, zero_mul, ← matrix_linear_eq_lem_12924 hC, map_zero]]
      rw [Finset.sum_congr rfl fun P hP => by rw [hon P j hP]]
      rw [← Module.Basis.coord_apply, ← hh j, coeff_sum_mem_of_supp_lem]
    rw [hA, hB', show (q : F) = (q' : F) from rfl, hθ d a hlift q']
    have e1 : θ d q' = ∑ j, bas.repr q' j * κ j := by
      conv_lhs => rw [← bas.sum_repr q']
      simp only [map_sum, map_smul, smul_eq_mul, ← h_sum_hyp_86]
    rw [e1, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨f, h_prime_spectrum_val_lt_hyp, h_step_hyp_52272⟩ := (hC.core_arithmetic_eq_lem_1738 Ω F X (-X.K) T g).2 h_sum_hyp_218
  set a' : Derivation ℤ F F := a - f • X.D.restrictScalars ℤ with ha'
  have hlift' : ConvexMeasureNs256 d a' := fun c => by simp [a', hlift c]
  have hκ' : ∀ q : X.R 2 0, sumDef_80 X a' q = sumDef_80 X a q := fun q => by rw [hθ d a' hlift', hθ d a hlift]
  obtain ⟨k₀, hk₀⟩ := abs_exists_lem_148.val_fld_6410 L Ω t hB F (C.ν 3) (C.X.R 3 0) (k.combinatoricsGraphDef_454 L Ω F t hB hg C 3 (by norm_num)).1
  obtain ⟨A, hA⟩ := hk₀ k₀ le_rfl
  refine ⟨finrank Ω (X.R 2 0), ⟨X, a', h, κ, fun i j => ξ i (η j), A, k₀⟩, η, rfl,
    ⟨?_, ?_, ?_, ⟨d, core_arithmetic_eq_lem_3242, h_finrank_le_hyp_120, hlift'⟩, fun j => (hκ' (bas j)).symm, ?_, fun _ _ => rfl, hA⟩, ?_⟩
  ·
    have : Set.range η = (X.R 2 0).subtype '' Set.range bas := Set.range_comp _ _
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact bas.linearIndependent.map' (X.R 2 0).subtype (Submodule.ker_subtype _)
  ·
    intro i j
    show ∑ᶠ y : Place Ω F, X.tensor_liouville_le_lem_2 y (h_step_hyp_9692 y.R i * η j) = _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_congr rfl fun P hP => by rw [hon P i hP], ← coeff_sum_mem_of_supp_lem hC X S (h i) (bas j), hh i,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · intro P hP
      by_contra h_step_hyp_36616
      apply hP
      simp [witt_subspace_eq_zero_lem_174 P i h_step_hyp_36616, ← matrix_linear_eq_lem_12924 hC]
  ·
    intro y
    obtain ⟨hD0, -⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 y (y.matrix_linear_exists_lem_1188 hC.val_fld_3306)
    have he : a' y.polynomial_rings_exists_lem_18 / X.D y.polynomial_rings_exists_lem_18 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j) = g y - f := by
      simp only [a', g, h_step_hyp_9692, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply,
        Derivation.coe_restrictScalars, smul_eq_mul]
      field_simp
      ring
    show y.suppSumProdDef (X.K y) (a' y.polynomial_rings_exists_lem_18 / X.D y.polynomial_rings_exists_lem_18 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j))
    rw [he]
    by_cases hy : y ∈ T
    · have := y.matrix_linear_eq_lem_9004 hM (h_prime_spectrum_val_lt_hyp y hy)
      simpa using this
    · have hyS : y ∉ S := fun h' => hy (Finset.mem_union_left _ h')
      have h_mem_hyp_1420 : y ∉ B := fun h' => hy (Finset.mem_union_right _ h')
      have hgy : g y = a y.polynomial_rings_exists_lem_18 / X.D y.polynomial_rings_exists_lem_18 := by simp [g, witt_subspace_eq_zero_lem_174 y _ hyS]
      have hf := h_step_hyp_52272 y hy
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hf
      rw [hgy]
      exact y.matrix_linear_eq_lem_4472 hM hC.artinGaloisDef_482 (matrix_linear_prop_lem_96 hC X y (h_sum_hyp_130 y h_mem_hyp_1420)) hf
  ·
    intro v core_arithmetic_eq_lem_15176
    set q' : X.R 2 0 := ∑ j, v j • bas j
    have hξ : ∀ i, ξ i (q' : F) = 0 := fun i => by
      have e := congrFun core_arithmetic_eq_lem_15176 i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e]
      simp only [q', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, η]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e := matrix_linear_exists_of_surj_lem (q' : F) q'.2 hξ
    rw [hθ d a hlift q'] at e
    simp only [q', map_sum, map_smul, smul_eq_mul, ← h_sum_hyp_86] at e
    show ∑ j, κ j * v j = 0
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Arithmetic2.Parshin.ArtinGaloisNs2
