import Mathlib
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix PolynomialRingsNs280
open Top (CoreArithmeticNs2402)
open PolynomialRingsNs1684 (ArtinGaloisNs2550)
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)


theorem lin_indep_eq_lem_64 {n : ℕ} {ι : Type} (v : ι → IsPolynomialRingsEqPred490 n ℚ) (core_arithmetic_eq_lem_15176 : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i => fun k => ((v i k : ℚ) : ℂ)) := by
  rw [linearIndependent_iff'] at core_arithmetic_eq_lem_15176 ⊢
  intro s g hg i hi
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (g i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact coeff_ne_zero_of_val_lem ((Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 h)
  refine hφ (core_arithmetic_eq_lem_15176 s (fun j => φ (g j)) ?_ i hi)
  funext k
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  have h2 := congrArg φ hk
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (g j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem finrank_matrix_sum_le_lem {n : ℕ} (A : CoreArithmeticNs1920 n ℂ) (S : Finset ℂ) :
    ∑ b ∈ S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b) ≤ n := by
  classical
  have hind : iSupIndep fun b : S => Module.End.eigenspace (Matrix.toLin' A) (b : ℂ) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)).comp Subtype.val_injective
  have hinj := hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have e : Module.finrank ℂ (Π₀ b : S, (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))) =
      ∑ b : S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ)) :=
    Module.finrank_directSum ℂ fun b : S => (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))
  rw [e, Finset.sum_coe_sort S (fun b => Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b))] at hle
  exact hle

theorem matrix_linear_ne_zero_lem_502 {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ) {b : ℂ} (hb : b ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ z : IsPolynomialRingsEqPred490 n ℂ, z ≠ 0 ∧ δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).IsRoot b := by
    rw [Polynomial.mem_rootSet] at hb
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hb.2
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
  have hc : (δ.map (Rat.castHom ℂ)).charpoly.IsRoot b := by
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
    rw [show algebraMap ℚ ℂ = Rat.castHom ℂ from rfl] at witt_subspace_prop_of_mvpoly_poly_lem_138
    rw [witt_subspace_prop_of_mvpoly_poly_lem_138.eq_zero, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨z, h_step_hyp_21172, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨z, h_step_hyp_21172, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hz
  have hs : (Matrix.scalar (Fin n) b) *ᵥ z = b • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [hs] at hz
  exact hz.symm

theorem matrix_linear_mem_lem_2036 {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ) {b : ℂ} {z : IsPolynomialRingsEqPred490 n ℂ} (h_step_hyp_21172 : z ≠ 0)
    (hz : δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z) : b ∈ (minpoly ℚ δ).rootSet ℂ := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (δ.map (Rat.cast : ℚ → ℂ)) ^ k *ᵥ z = b ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : Polynomial ℚ, (Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) P) *ᵥ z = (Polynomial.aeval b P) • z := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mulVec, hP, hQ, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, deriv_coeff_nat_deg_le_lem_6, Matrix.mulVec_smul]
      rw [show (algebraMap ℚ (CoreArithmeticNs1920 n ℂ)) r = (r : ℂ) • (1 : CoreArithmeticNs1920 n ℂ) by
        rw [Algebra.algebraMap_eq_smul_one]; rw [← Rat.cast_smul_eq_qsmul ℂ]]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      simp [mul_comm]
  have hA : Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) (minpoly ℚ δ) = 0 := by
    have := minpoly.aeval ℚ δ
    have h2 := congrArg (Rat.castHom ℂ).mapMatrix this
    rw [map_zero] at h2
    rw [← h2]
    exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ ℂ)) δ (minpoly ℚ δ)).trans rfl
  have := matrix_linear_eq_of_mvpoly_poly_lem_12 (minpoly ℚ δ)
  rw [hA, Matrix.zero_mulVec] at this
  have h0 : Polynomial.aeval b (minpoly ℚ δ) = 0 := by
    by_contra h
    exact h_step_hyp_21172 (by simpa [h] using this.symm)
  exact (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Matrix.isIntegral δ), h0⟩

theorem matrix_linear_eq_lem_2484 {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ) (v : IsPolynomialRingsEqPred490 n ℚ) :
    δ.map (Rat.cast : ℚ → ℂ) *ᵥ (fun k => ((v k : ℚ) : ℂ)) = fun k => (((δ *ᵥ v) k : ℚ) : ℂ) := by
  ext k; simp [Matrix.mulVec, dotProduct]

theorem submodule_exists_of_finrank_separable_lem {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ) (𝔱 : MatrixLinearNs1520 n) (h1 : ∀ a ∈ 𝔱, δ *ᵥ a = a) (hsep : (minpoly ℚ δ).Separable)
    (IsPolyCoeffNatDegLePred6 : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱) :
    (∀ b : ℂ, b ≠ 1 → ∀ z z' : IsPolynomialRingsEqPred490 n ℂ, z ≠ 0 → δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z →
      δ.map (Rat.cast : ℚ → ℂ) *ᵥ z' = b • z' → ∃ c : ℂ, z' = c • z) ∧
    (∀ z : IsPolynomialRingsEqPred490 n ℂ, δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = z →
      z ∈ Submodule.span ℂ ((fun a : IsPolynomialRingsEqPred490 n ℚ => fun k => ((a k : ℚ) : ℂ)) '' (𝔱 : Set (IsPolynomialRingsEqPred490 n ℚ)))) := by
  classical
  set A := δ.map (Rat.cast : ℚ → ℂ) with hA
  set E : ℂ → Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := fun b => Module.End.eigenspace (Matrix.toLin' A) b with hE
  have combinatorics_graph_iff_lem_92 : ∀ b z, z ∈ E b ↔ A *ᵥ z = b • z := fun b z => by
    simp [E, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  set R := ((minpoly ℚ δ).rootSet ℂ).toFinset with h_step_hyp_33862
  have hR : R.card = (minpoly ℚ δ).natDegree := by
    rw [Set.toFinset_card]; exact Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hpos : ∀ b ∈ R, 1 ≤ Module.finrank ℂ (E b) := fun b hb => by
    obtain ⟨z, h_step_hyp_21172, hz⟩ := matrix_linear_ne_zero_lem_502 δ (Set.mem_toFinset.1 hb)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨z, (combinatorics_graph_iff_lem_92 b z).2 hz⟩, by simpa using h_step_hyp_21172⟩
  have IsSumExistsPred28 : ∀ s ⊆ R, s.card ≤ ∑ b ∈ s, Module.finrank ℂ (E b) := fun s hs => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b (hs hb)
  set w := fun i : Fin (Module.finrank ℚ 𝔱) => fun k => ((((Module.finBasis ℚ 𝔱 i : 𝔱) : IsPolynomialRingsEqPred490 n ℚ) k : ℚ) : ℂ) with hw
  have hwi : LinearIndependent ℂ w :=
    lin_indep_eq_lem_64 _ ((Module.finBasis ℚ 𝔱).linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype 𝔱))
  set IsMultiplicativeSpectrumPoint := Submodule.span ℂ (Set.range w) with h_step_hyp_22988
  have hSp : Module.finrank ℂ IsMultiplicativeSpectrumPoint = Module.finrank ℚ 𝔱 := by rw [finrank_span_eq_card hwi, Fintype.card_fin]
  have h_le_hyp_5420 : IsMultiplicativeSpectrumPoint ≤ E 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, combinatorics_graph_iff_lem_92, one_smul, hw]
    simp only
    rw [matrix_linear_eq_lem_2484, h1 _ (Module.finBasis ℚ 𝔱 i).2])
  have h_card_hyp_132 : Module.finrank ℂ (E 1) + ∑ b ∈ R.erase 1, Module.finrank ℂ (E b) ≤ n := by
    have := finrank_matrix_sum_le_lem A (insert 1 (R.erase 1))
    rw [Finset.sum_insert (Finset.notMem_erase 1 R)] at this
    exact this
  have hcard : (minpoly ℚ δ).natDegree - 1 ≤ (R.erase 1).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 1); omega
  have h_eq_hyp_2398 := IsSumExistsPred28 (R.erase 1) (Finset.erase_subset 1 R)
  have h_finrank_le_hyp_40 : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (E 1) := hSp ▸ Submodule.finrank_mono h_le_hyp_5420
  constructor
  · intro b hb z z' h_step_hyp_21172 hz hz'
    have h_step_hyp_29220 : b ∈ R.erase 1 := Finset.mem_erase.2 ⟨hb, Set.mem_toFinset.2 (matrix_linear_mem_lem_2036 δ h_step_hyp_21172 hz)⟩
    have h_val_hyp_138 : Module.finrank ℂ (E b) ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ Module.finrank ℂ (E b) := by omega
      have h3 := IsSumExistsPred28 ((R.erase 1).erase b) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have h4 := Finset.add_sum_erase (R.erase 1) (fun c => Module.finrank ℂ (E c)) h_step_hyp_29220
      have h5 := Finset.card_erase_add_one h_step_hyp_29220
      omega
    have h_eq_hyp_8490 : Module.finrank ℂ (E b) = 1 := le_antisymm h_val_hyp_138 (hpos b (Finset.mem_of_mem_erase h_step_hyp_29220))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, (combinatorics_graph_iff_lem_92 b z).2 hz⟩ : E b) (by simpa using h_step_hyp_21172)).1 h_eq_hyp_8490
      ⟨z', (combinatorics_graph_iff_lem_92 b z').2 hz'⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm
  · intro z hz
    have val_fld_2826 : Module.finrank ℂ (E 1) ≤ Module.finrank ℚ 𝔱 := by omega
    have heq : IsMultiplicativeSpectrumPoint = E 1 := Submodule.eq_of_le_of_finrank_le h_le_hyp_5420 (by rw [hSp]; exact val_fld_2826)
    have matrix_linear_eq_lem_13028 : z ∈ E 1 := (combinatorics_graph_iff_lem_92 1 z).2 (by rw [one_smul]; exact hz)
    rw [← heq] at matrix_linear_eq_lem_13028
    refine Submodule.span_mono ?_ matrix_linear_eq_lem_13028
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ 𝔱 i).2, rfl⟩

theorem matrix_linear_eq_lem_2444 {n : ℕ} (L : MatrixMatrixSumStruct n) (R : Type) [CommRing R] (x y : IsPolynomialRingsEqPred490 n R) (r : R) :
    ad L R (x + y) = ad L R x + ad L R y ∧ ad L R (r • x) = r • ad L R x := by
  constructor
  · simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem matrix_linear_eq_lem_7242 {n : ℕ} (L : MatrixMatrixSumStruct n) (b a : IsPolynomialRingsEqPred490 n ℚ) :
    ad L ℝ (matrix_linear_prop_of_prime_lem_26 b) *ᵥ matrix_linear_prop_of_prime_lem_26 a = matrix_linear_prop_of_prime_lem_26 (ad L ℚ b *ᵥ a) := by
  ext i
  simp only [matrix_linear_prop_of_prime_lem_26, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem matrix_linear_eq_zero_lem_1488 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hm : LinearRecurrenceNs158 D 𝔱 x) {z : IsPolynomialRingsEqPred490 D.n ℝ} (hz : z ∈ matrixLinearDef_666 𝔱) :
    ad D.L ℝ x *ᵥ z = 0 := by
  have hx := hm.1.2.2
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 b) *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 := fun a ha b hb => by
    rw [matrix_linear_eq_lem_7242, (hm.2 a).1 ha b hb]; ext; simp [matrix_linear_prop_of_prime_lem_26]
  have matrix_linear_prop_of_surj_lem_4 : ∀ a ∈ 𝔱, ∀ y ∈ matrixLinearDef_666 𝔱, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, hb, rfl⟩ := hy; exact base a ha b hb
    | zero => simp [ad]
    | add y y' _ _ h h' => rw [(matrix_linear_eq_lem_2444 D.L ℝ y y' 1).1, Matrix.add_mulVec, h, h', add_zero]
    | smul r y _ h => rw [(matrix_linear_eq_lem_2444 D.L ℝ y y r).2, Matrix.smul_mulVec, h, smul_zero]
  have core_arithmetic_prop_lem_2390 : ∀ a ∈ 𝔱, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 a = 0 := fun a ha => matrix_linear_prop_of_surj_lem_4 a ha x hx
  clear hm
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact core_arithmetic_prop_lem_2390 a ha
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
  | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]

theorem matrix_linear_eq_zero_lem_360 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hm : LinearRecurrenceNs158 D 𝔱 x) : D.sd x = 0 := by
  have hx := hm.1
  have hle : D.submoduleDef_14 x ≤ 𝔱 := sInf_le ⟨hx.2.1, hx.2.2⟩
  have hrs : matrixLinearDef_666 (D.submoduleDef_14 x) ≤ matrixLinearDef_666 𝔱 := Submodule.span_mono (Set.image_mono hle)
  have h_mem_hyp_2430 : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hx.1
  have hbot : matrixLinearDef_666 (D.submoduleDef_14 x) ⊓ D.pp x = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨matrix_linear_eq_lem_13028, hz2⟩
    obtain ⟨w, rfl⟩ := hz2
    have h0 : ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w) = 0 := matrix_linear_eq_zero_lem_1488 hm (hrs matrix_linear_eq_lem_13028)
    have e : (ad D.L ℝ x).mulVecLin w = -((ad D.L ℝ x) *ᵥ (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w))) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, h_mem_hyp_2430.1,
        Matrix.neg_mulVec, neg_neg]
    rw [Submodule.mem_bot, e, h0, Matrix.mulVec_zero, neg_zero]
  unfold PolynomialRingsNs280.sd PolynomialRingsNs280.finrankDef_12
  rw [hbot, finrank_bot, Nat.zero_div]

theorem matrix_linear_eq_lem_11316 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hm : LinearRecurrenceNs158 D 𝔱 x) {δ : CoreArithmeticNs1920 D.n ℚ} (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ x = x := by
  have hx := hm.1.2.2
  show δ.map (Rat.cast : ℚ → ℝ) *ᵥ x = x
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have e : δ.map (Rat.cast : ℚ → ℝ) *ᵥ matrix_linear_prop_of_prime_lem_26 a = matrix_linear_prop_of_prime_lem_26 (δ *ᵥ a) := by ext i; simp [matrix_linear_prop_of_prime_lem_26, Matrix.mulVec, dotProduct]
    rw [e, hδ a ha]
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h']
  | smul r y _ h => rw [Matrix.mulVec_smul, h]


theorem matrix_linear_le_lem_1504 {ν : AbsoluteValue ℂ ℝ} (sum_le_lem_288 : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => sum_le_lem_288.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have h_deriv_hyp_28 : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [h_deriv_hyp_28] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h_deriv_hyp_28, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := sum_le_lem_288.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem coprime_eq_lem_12 {p : ℕ} (v : ArtinGaloisNs2550 p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.sum_le_lem_288.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have h_norm_le_hyp_160 : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.sum_le_lem_288 ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm h_norm_le_hyp_160 ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem matrix_linear_lt_lem_338 {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this


open PolynomialRingsNs1684 (matrixMatrixDef_106)

theorem matrix_linear_lt_lem_362 {p : ℕ} {v : ArtinGaloisNs2550 p} {k : CoreArithmeticNs2402} (h : One v k) : ∀ a ∈ k, v.σ a = a := by
  intro a ha
  have hle : ∀ ε : ℝ, 0 < ε → v.ν (v.σ a - a) < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := h.2 a ha ε hε
    have e1 : v.σ a - a = v.σ (a - q) + -(a - q) := by rw [map_sub, map_ratCast]; ring
    rw [e1]
    calc v.ν (v.σ (a - q) + -(a - q)) ≤ max (v.ν (v.σ (a - q))) (v.ν (-(a - q))) := v.sum_le_lem_288 _ _
      _ < ε := by rw [(v.fr _).1, map_neg_eq_map, max_self]; exact hq
  have h0 : v.ν (v.σ a - a) = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact lt_irrefl _ (hle _ (lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm coeff_ne_zero_of_val_lem)))
  exact sub_eq_zero.1 (v.ν.eq_zero.1 h0)

theorem matrix_linear_eq_lem_1566 (r : ℚ) {d : ℕ} (h : r.den ∣ d) : ((d : ℚ) * r).den = 1 := by
  obtain ⟨t, rfl⟩ := h
  have e : ((r.den * t : ℕ) : ℚ) * r = ((t * r.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [e]; exact Rat.den_intCast _

theorem matrix_linear_eq_lem_11350 {n : ℕ} (A : CoreArithmeticNs1920 n ℝ) (v : IsPolynomialRingsEqPred490 n ℝ) :
    A.map (fun r : ℝ => (r : ℂ)) *ᵥ mvpoly_poly_eq_lem_10 v = mvpoly_poly_eq_lem_10 (A *ᵥ v) := by
  ext i; simp [mvpoly_poly_eq_lem_10, Matrix.mulVec, dotProduct]

theorem matrix_linear_eq_lem_7966 {n : ℕ} (L : MatrixMatrixSumStruct n) (x : IsPolynomialRingsEqPred490 n ℝ) :
    ad L ℂ (mvpoly_poly_eq_lem_10 x) = (ad L ℝ x).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply]

theorem matrix_linear_eq_lem_10794 {n : ℕ} (L : MatrixMatrixSumStruct n) (a : IsPolynomialRingsEqPred490 n ℚ) :
    ad L ℝ (matrix_linear_prop_of_prime_lem_26 a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]

theorem matrix_linear_eq_lem_10888 {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ) :
    CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ = (δ.map (Rat.cast : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [CoreArithmeticNs3762.coeff_deg_sum_mem_lem]

theorem matrix_mem_lem_64 {n : ℕ} (B : CoreArithmeticNs1920 n ℤ) (v : IsPolynomialRingsEqPred490 n ℤ) : matrixMatrixDef_106 B *ᵥ submoduleDef_248 v = submoduleDef_248 (B *ᵥ v) := by
  ext i; simp [matrixMatrixDef_106, submoduleDef_248, Matrix.mulVec, dotProduct]

theorem matrix_linear_eq_lem_12154 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hm : LinearRecurrenceNs158 D 𝔱 x) {δ : CoreArithmeticNs1920 D.n ℚ}
    (hH : ∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    δ.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (Rat.cast : ℚ → ℝ) := by
  have hx := hm.1.2.2
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (hH a)
    rw [map_mul, map_mul, hδ a ha] at h2
    rw [matrix_linear_eq_lem_10794]; exact h2
  | zero => simp [ad]
  | add y y' _ _ h h' => rw [(matrix_linear_eq_lem_2444 D.L ℝ y y' 1).1, Matrix.mul_add, Matrix.add_mul, h, h']
  | smul r y _ h => rw [(matrix_linear_eq_lem_2444 D.L ℝ y y r).2, Matrix.mul_smul, Matrix.smul_mul, h]

theorem matrix_linear_eq_lem_13080 {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} (hm : LinearRecurrenceNs158 D 𝔱 x) {δ₀ : CoreArithmeticNs1920 D.n ℚ} (hs : CoreArithmeticNs82 D 𝔱 δ₀) :
    ∃ wt : ℂ → ℤ, ∀ z b, CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 x) *ᵥ z = (wt b : ℂ) • z := by
  classical
  obtain ⟨⟨h_step_hyp_46282, -, hfix⟩, -, hsep, IsPolyCoeffNatDegLePred6⟩ := hs
  have hL := submodule_exists_of_finrank_separable_lem δ₀ 𝔱 hfix hsep IsPolyCoeffNatDegLePred6
  have hI : ∀ z, ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 x) *ᵥ z = Complex.I • (ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ z) := fun z => by
    rw [(matrix_linear_eq_lem_2444 D.L ℂ (mvpoly_poly_eq_lem_10 x) (mvpoly_poly_eq_lem_10 x) Complex.I).2, Matrix.smul_mulVec]
  have hcomm : CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ * ad D.L ℂ (mvpoly_poly_eq_lem_10 x) = ad D.L ℂ (mvpoly_poly_eq_lem_10 x) * CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ := by
    have h2 := congrArg Complex.ofRealHom.mapMatrix (matrix_linear_eq_lem_12154 hm h_step_hyp_46282.1 hfix)
    rw [map_mul, map_mul] at h2
    rw [matrix_linear_eq_lem_7966, matrix_linear_eq_lem_10888]; exact h2
  have val_fld_2980 : ad D.L ℂ (mvpoly_poly_eq_lem_10 x) ^ 3 = -ad D.L ℂ (mvpoly_poly_eq_lem_10 x) := by
    have h_mem_hyp_2430 : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hm.1.1
    have h2 := congrArg Complex.ofRealHom.mapMatrix h_mem_hyp_2430.1
    rw [map_pow, map_neg] at h2
    rw [matrix_linear_eq_lem_7966]; exact h2
  have h1 : ∀ z, CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = z → ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ z = 0 := fun z hz => by
    have mvpoly_poly_submodule_exists_lem_6 := hL.2 z hz
    clear hz
    induction mvpoly_poly_submodule_exists_lem_6 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ (fun k => ((a k : ℚ) : ℂ)) = 0
      have e : (fun k => ((a k : ℚ) : ℂ)) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) := by ext; simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]
      rw [e, matrix_linear_eq_lem_7966, matrix_linear_eq_lem_11350, matrix_linear_eq_zero_lem_1488 hm (Submodule.subset_span ⟨a, ha, rfl⟩)]
      ext; simp [mvpoly_poly_eq_lem_10]
    | zero => simp
    | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
    | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have key : ∀ b : ℂ, b ≠ 1 → ∀ z : IsPolynomialRingsEqPred490 D.n ℂ, z ≠ 0 → CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = b • z →
      ∃ k : ℤ, Complex.I • (ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ z) = (k : ℂ) • z := by
    intro b hb z h_step_hyp_21172 hz
    set A := ad D.L ℂ (mvpoly_poly_eq_lem_10 x) with hA
    have h_step_hyp_17798 : CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ (A *ᵥ z) = b • (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    obtain ⟨l, hl⟩ := hL.1 b hb z (A *ᵥ z) h_step_hyp_21172 hz h_step_hyp_17798
    have matrix_linear_eq_lem_9940 : A ^ 3 *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : A ^ 3 *ᵥ z = (l * l * l) • z := by
      rw [matrix_linear_eq_lem_9940, hl, Matrix.mulVec_smul, hl, smul_smul, Matrix.mulVec_smul, hl, smul_smul]
    have h_eq_hyp_9622 : A ^ 3 *ᵥ z = (-l) • z := by rw [val_fld_2980, Matrix.neg_mulVec, hl, neg_smul]
    have h_log_le_hyp_540 : l * l * l = -l := smul_left_injective ℂ h_step_hyp_21172 (h3.symm.trans h_eq_hyp_9622)
    have hk : ∃ k : ℤ, Complex.I * l = k := by
      have h4 : l * (l ^ 2 + 1) = 0 := by linear_combination h_log_le_hyp_540
      rcases mul_eq_zero.1 h4 with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · have h5 : (Complex.I * l - 1) * (Complex.I * l + 1) = 0 := by
          linear_combination (-1 : ℂ) * h + l ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 h5 with core_arithmetic_eq_lem_23628 | core_arithmetic_eq_lem_23628
        · exact ⟨1, by push_cast; linear_combination core_arithmetic_eq_lem_23628⟩
        · exact ⟨-1, by push_cast; linear_combination core_arithmetic_eq_lem_23628⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hl, smul_smul, hk]⟩
  have core_arithmetic_eq_lem_7230 : ∀ b : ℂ, ∃ k : ℤ, ∀ z, CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z = b • z →
      Complex.I • (ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ z) = (k : ℂ) • z := by
    intro b
    by_cases hb : b = 1
    · refine ⟨0, fun z hz => ?_⟩
      rw [h1 z (by rw [hz, hb, one_smul]), smul_zero]; simp
    · by_cases hex : ∃ z₀ : IsPolynomialRingsEqPred490 D.n ℂ, z₀ ≠ 0 ∧ CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ *ᵥ z₀ = b • z₀
      · obtain ⟨z₀, hz₀, h_step_hyp_7942⟩ := hex
        obtain ⟨k, hk⟩ := key b hb z₀ hz₀ h_step_hyp_7942
        refine ⟨k, fun z hz => ?_⟩
        obtain ⟨c, hc⟩ := hL.1 b hb z₀ z hz₀ h_step_hyp_7942 hz
        rw [hc, Matrix.mulVec_smul, smul_comm Complex.I c, hk, smul_comm c]
      · refine ⟨0, fun z hz => ?_⟩
        by_cases h_step_hyp_21172 : z = 0
        · simp [h_step_hyp_21172]
        · exact absurd ⟨z, h_step_hyp_21172, hz⟩ hex
  choose wt hwt using core_arithmetic_eq_lem_7230
  exact ⟨wt, fun z b hz => by rw [hI]; exact hwt b z hz⟩

theorem matrix_linear_eq_lem_8312 (D : PolynomialRingsNs280) : CoreArithmeticNs3762.ArtinGaloisNs3002 D D 1 1 := by
  have h1 : (1 : CoreArithmeticNs1920 D.n ℚ).map (Rat.cast : ℚ → ℝ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine ⟨one_pos, ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, 1,
    ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, Matrix.mul_one 1, Matrix.mul_one 1,
    fun i j => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp

theorem matrix_linear_eq_lem_3140 : IsPolynomialRingsEqPred596 := by
  intro h_le_hyp_1552 h_separable_hyp_16 h_step_hyp_37914 h_step_hyp_25098 h_step_hyp_51534 S h_step_hyp_36482 D prop_fld_1984
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := h_step_hyp_36482 D prop_fld_1984
  obtain ⟨c₁, -, hF⟩ := h_step_hyp_51534 D (S.C D) g prop_fld_1984
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_step_hyp_46282, diff_det_eq_of_matrix_lem_6, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6
  have hX : x ∈ D.X := hm.1.1
  have matrix_linear_mem_lem_1702 : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 δ₀ x = x := matrix_linear_eq_lem_11316 hm hfix
  have h_lin_indep_hyp_32 : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_step_hyp_46282.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := matrix_linear_mem_lem_1702
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have h_eq_hyp_4772 : D.Hom D δ₀⁻¹ :=
    (h_step_hyp_37914 D x hX δ₀⁻¹ h_lin_indep_hyp_32 (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, h_diff_on_diff_hyp_6⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_step_hyp_6248 : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := matrix_linear_lt_lem_338 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose mvpoly_poly_det_exists_lem_2 h_step_hyp_12426 h_step_hyp_61252 using h_step_hyp_6248
  obtain ⟨P, hP, h_eq_hyp_4996⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, ∀ b' ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, mvpoly_poly_det_exists_lem_2 (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, mvpoly_poly_det_exists_lem_2 (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_step_hyp_12426 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => mvpoly_poly_det_exists_lem_2 (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, mvpoly_poly_det_exists_lem_2 (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw h_step_hyp_1004 => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_dvd_hyp_110 : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_lt_hyp_792 : c + c₁ + 1 < q := by
    by_contra hle
    exact h_dvd_hyp_110 _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have schemes_curves_mem_lem_272 : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀)) ha)⟩
  have h_step_hyp_11184 : w.σ ζ = ζ := matrix_linear_lt_lem_362 schemes_curves_mem_lem_272 ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_eq_hyp_1312⟩ := hE q w (by omega) hw.1 h_step_hyp_11184
  have h_ne_zero_hyp_1302 := hF q e h_eq_hyp_1312 (by omega)
  have h_step_hyp_4060 : MatrixLinearNs2330 e x δ₀ := by
    obtain ⟨wt, hwt⟩ := matrix_linear_eq_lem_13080 hm hs
    refine ⟨e.cm x hX (matrix_linear_eq_zero_lem_360 hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_dvd_hyp_110 d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_step_hyp_46282, δ₀⁻¹, h_eq_hyp_4772, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨matrix_linear_eq_lem_1566 _ (h_diff_on_diff_hyp_6 i j).1, matrix_linear_eq_lem_1566 _ (h_diff_on_diff_hyp_6 j i).2⟩⟩, matrix_linear_mem_lem_1702, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀))
          (IntermediateField.subset_adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_ne_zero_hyp_1932 : b = b'
    · rw [h_ne_zero_hyp_1932]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_step_hyp_35732 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_step_hyp_35732).isAlgebraic.inv.isIntegral
      have h1 := matrix_linear_le_lem_1504 e.v.sum_le_lem_288 (h_step_hyp_61252 _ hint)
      have h2 := coprime_eq_lem_12 e.v (h_dvd_hyp_110 _ ((h_eq_hyp_4996 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_ne_zero_hyp_1932)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, h_step_hyp_7586⟩, hαx, h_step_hyp_4828, h_step_hyp_49996⟩ := h_ne_zero_hyp_1302 x δ₀ h_step_hyp_4060 x u h_step_hyp_1004
  refine ⟨α, ⟨h_step_hyp_7586.2.1, ?_, ?_⟩, h_step_hyp_4828, fun z k a h_step_hyp_21172 matrix_linear_eq_lem_8390 hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := h_step_hyp_7586
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_finrank_le_hyp_74⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : IsPolynomialRingsEqPred490 D.n ℤ, submoduleDef_248 a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (matrix_linear_eq_lem_1566 _ (h_finrank_le_hyp_74 i))
    have h_step_hyp_14332 : ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a') = 0 := by
      rw [ha']; exact matrix_linear_eq_zero_lem_1488 hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_le_hyp_1552 D (S.C D) e.v.σ x u h_step_hyp_1004 a' h_step_hyp_14332
    suffices hs' : α *ᵥ submoduleDef_248 a' = submoduleDef_248 a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra coeff_ne_zero_of_val_lem
    have hr : (α *ᵥ submoduleDef_248 a') i - submoduleDef_248 a' i ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
    have hs0 : ((α *ᵥ submoduleDef_248 a') i - submoduleDef_248 a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_step_hyp_22344⟩ : ∃ r : ℚ, r = (α *ᵥ submoduleDef_248 a') i - submoduleDef_248 a' i := ⟨_, rfl⟩
    rw [← h_step_hyp_22344] at hs0
    obtain ⟨M, h_step_hyp_22732⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have prop_fld_1538 : 0 < M := by rw [h_step_hyp_22732]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (h_step_hyp_22732 ▸ h))))
    obtain ⟨combinatoricsGraphDef_306, A, hA⟩ := h_step_hyp_4828 M prop_fld_1538 hMq
    obtain ⟨K1, hK1⟩ := hT M i prop_fld_1538
    have e1 := congrFun (congrArg (· *ᵥ submoduleDef_248 a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, matrix_mem_lem_64, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_le_hyp_2806 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ combinatoricsGraphDef_306 * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ combinatoricsGraphDef_306 * K1) := by
      rw [h_step_hyp_22344]
      have h0 : submoduleDef_248 a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : submoduleDef_248 (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : submoduleDef_248 (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ combinatoricsGraphDef_306 * h_le_hyp_2806
    have IsConvexMeasureExistsPred82 : ((q : ℤ) ^ combinatoricsGraphDef_306 * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ combinatoricsGraphDef_306 * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ combinatoricsGraphDef_306 * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ combinatoricsGraphDef_306 * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_step_hyp_42908 : M ∣ q ^ combinatoricsGraphDef_306 * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ IsConvexMeasureExistsPred82.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_dvd_hyp_174 : M ∣ r.num.natAbs := (hMq.pow_right combinatoricsGraphDef_306).dvd_of_dvd_mul_left h_step_hyp_42908
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_dvd_hyp_174
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have core_arithmetic_eq_lem_23628 : r.num.natAbs < M := by rw [h_step_hyp_22732]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 core_arithmetic_eq_lem_23628)
  · exact h_step_hyp_49996 1 1 (Nat.coprime_one_left q) (matrix_linear_eq_lem_8312 D)
      (by show (1 : CoreArithmeticNs1920 D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a h_step_hyp_21172 matrix_linear_eq_lem_8390 (by rw [Matrix.one_mul]; exact hza)

end PureShimura.TensorLiouvilleNs180
