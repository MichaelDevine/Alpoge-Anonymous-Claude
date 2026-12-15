import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568ModuleUnit

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open L (MatrixLinearNs2814)

section gen
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] {v : Val K}

theorem matrix_le_lem_124 {A B : CoreArithmeticNs1920 n K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem matrix_linear_le_of_matrix_lem_22 {ι κ : Type} {r s : ℝ} {A : Matrix ι κ K} (h : MatrixLinearNs2280 v r A) (e : r ≤ s) : MatrixLinearNs2280 v s A :=
  fun i j => (h i j).trans e
theorem matrix_linear_eq_lem_10892 {ι : Type} {r s : ℝ} {x : ι → K} (h : ConvexMeasureSitesNs v r x) (e : r ≤ s) : ConvexMeasureSitesNs v s x := fun i => (h i).trans e
theorem matrix_linear_le_lem_266 {ι : Type} {r : ℝ} {x y : ι → K} (a : ConvexMeasureSitesNs v r x) (b : ConvexMeasureSitesNs v r y) : ConvexMeasureSitesNs v r (x - y) := by
  rw [sub_eq_add_neg]; exact ConvexMeasureSitesNs.add a fun i => by simpa using b i
theorem matrix_linear_iff_lem_688 {ι : Type} {r : ℝ} (h : 0 ≤ r) : ConvexMeasureSitesNs v r (0 : ι → K) := fun i => by simpa using h

theorem matrix_linear_iff_lem_352 {h y : IsPolynomialRingsEqPred490 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem matrix_linear_mem_lem_314 {h y : IsPolynomialRingsEqPred490 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy

theorem matrix_linear_mem_lem_1680 {h : IsPolynomialRingsEqPred490 n K} {M : CoreArithmeticNs1920 n K} (hM : M * ad L K h = ad L K h * M) {j : ℤ} {y : IsPolynomialRingsEqPred490 n K}
    (hy : y ∈ wt L h j) : M *ᵥ y ∈ wt L h j := by
  rw [matrix_linear_iff_lem_352] at *
  rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem matrix_linear_mem_lem_1864 {h : IsPolynomialRingsEqPred490 n K} {M : CoreArithmeticNs1920 n K} (hM : M * ad L K h = ad L K h * M) (i : ℤ) {y : IsPolynomialRingsEqPred490 n K}
    (hy : y ∈ lo L h i) : M *ᵥ y ∈ lo L h i := by
  have : lo L h i ≤ (lo L h i).comap M.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact matrix_linear_mem_lem_314 hj (matrix_linear_mem_lem_1680 hM hz)
  exact this hy

theorem matrix_linear_eq_lem_8200 {c : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) {A B : CoreArithmeticNs1920 n K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  apply matrix_le_lem_124
  intro y
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ LinearMap.ker (A - B).mulVecLin :=
    iSup₂_le fun i hi z hz => by simp [sub_mulVec, e i hi z hz]
  have : y ∈ LinearMap.ker (A - B).mulVecLin := hle (by unfold MatrixLinearNs2588 at hz; rw [hz]; exact Submodule.mem_top)
  simpa [sub_mulVec, sub_eq_zero] using this

theorem matrix_linear_eq_lem_884 {c c' : ℕ} {h : IsPolynomialRingsEqPred490 n K} (hz : MatrixLinearNs2588 L c h) (hc : c ≤ c') : MatrixLinearNs2588 L c' h := by
  unfold MatrixLinearNs2588 at *
  exact top_unique (hz.symm.le.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))

theorem matrix_linear_eq_lem_8740 {z : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) (a : IsPolynomialRingsEqPred490 n K) : ad L K (z *ᵥ a) = z * ad L K a := matrix_le_lem_124 fun y => by
  have hz' : ∀ x, z * ad L K x = ad L K x * z := hz
  rw [PureShimura.L.matrix_eq_lem_1910, mulVec_mulVec, ← hz' y, ← mulVec_mulVec, PureShimura.L.matrix_eq_lem_1910 y a, mulVec_neg, neg_neg, mulVec_mulVec]

theorem matrix_linear_mem_lem_2432 {g : GL (Fin n) K} (h : g ∈ G L K) : (MatrixLinearNs2814 L g.1 ∧ MatrixLinearNs2814 L g⁻¹.1) ∧
    (∀ z ∈ cen L K, z * g.1 = g.1 * z) ∧ (∀ z ∈ cen L K, z * g⁻¹.1 = g⁻¹.1 * z) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have a := (Submonoid.mem_units_iff _ _).1 h1
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a, fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem matrix_linear_mem_lem_1008 {S : Set (CoreArithmeticNs1920 n K)} {g : GL (Fin n) K} (h : g ∈ sum_iff_lem S) :
    (∀ z ∈ S, z * g.1 = g.1 * z) ∧ (∀ z ∈ S, z * g⁻¹.1 = g⁻¹.1 * z) := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact ⟨fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem matrix_linear_mem_lem_1410 {S T : Set (CoreArithmeticNs1920 n K)} (hST : S ⊆ T) {g : GL (Fin n) K} (h : g ∈ sum_iff_lem T) : g ∈ sum_iff_lem S := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST b.1, Submonoid.centralizer_le hST b.2⟩

theorem matrix_linear_mem_lem_1080 {x : IsPolynomialRingsEqPred490 n K} {g : GL (Fin n) K} (h : g ∈ abs_exists_lem x) : g.1 *ᵥ x = x ∧ g⁻¹.1 *ᵥ x = x :=
  (Submonoid.mem_units_iff _ _).1 h

theorem matrix_linear_mem_lem_2330 {r : ℝ} {g : GL (Fin n) K} (h : g ∈ IsMvpolyPolyTotDegEqZeroPred2 L v r) : g ∈ G L K ∧ MatrixLinearNs2280 v 1 g.1 ∧ MatrixLinearNs2280 v 1 g⁻¹.1 := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨h1, b.1.1, b.2.1⟩

theorem abs_exists_lem_242 {h : IsPolynomialRingsEqPred490 n K} {r : ℝ} {g : GL (Fin n) K} (hg : g ∈ CoreArithmeticNs2718 L v h r) : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s →
    ConvexMeasureSitesNs v s x → ∃ y ∈ lo L h i, ConvexMeasureSitesNs v s y ∧ ConvexMeasureSitesNs v (|r| * s) (g.1 *ᵥ x - y) := ((Submonoid.mem_units_iff _ _).1 hg).1.2

end gen

section h_step_hyp_43996
variable {l : ℕ} [Fact l.Prime]
theorem prime_ne_zero_lem_20 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem prime_le_lem_102 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
theorem prime_le_lem_4 (β : ℕ) : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_pow₀ prime_le_lem_102
end h_step_hyp_43996

section prod_mem_of_submodule_lem_12
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_linear_eq_zero_lem_424 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
  conv_lhs => rw [← d.cut.2.2.2.1]
  exact matrix_linear_eq_lem_8740 d.cut.1 d.x

theorem matrix_linear_mem_lem_680 {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hy : d.e₁ *ᵥ y = 0) : y ∈ wt L d.x 0 := by
  rw [matrix_linear_iff_lem_352]
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [matrix_linear_eq_zero_lem_424 d, hc, ← mulVec_mulVec, hy, mulVec_zero]; simp

theorem matrix_linear_eq_zero_lem_1642 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.x *ᵥ d.h' = 0 := by simpa [matrix_linear_iff_lem_352] using matrix_linear_mem_lem_680 d d.cut.2.2.2.2
  have := PureShimura.L.matrix_linear_eq_lem_4996 (L := L) d.x d.h'
  rw [h0, PureShimura.L.sum_eq_zero_lem_176] at this
  exact sub_eq_zero.1 this.symm

theorem matrix_linear_eq_zero_lem_1678 : ad L ℚ_[l] d.h' * d.e₁ = 0 := by
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [← hc, ← matrix_linear_eq_lem_8740 d.cut.1, d.cut.2.2.2.2, PureShimura.L.sum_eq_zero_lem_176]

theorem matrix_linear_mem_lem_1354 {i : ℤ} {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hy : y ∈ wt L d.x i) : d.t₀.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y :=
  d.tt.2.2 i y hy

theorem matrix_linear_eq_lem_3144 {i : ℤ} {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hy : y ∈ wt L d.x i) :
    d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-((a : ℤ) * i)) • y := by
  have h1 : d.t₀⁻¹.1 *ᵥ (d.t₀.1 *ᵥ y) = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [matrix_linear_mem_lem_1354 d hy, mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ prime_ne_zero_lem_20), one_smul]

theorem matrix_linear_prop_lem_1244 {M : CoreArithmeticNs1920 n ℚ_[l]} (hM : M * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * M) :
    Commute d.t₀.1 M ∧ Commute d.t₀⁻¹.1 M := by
  constructor <;> refine matrix_linear_eq_lem_8200 d.ty.1.sum_prop_of_coeff_lem.2.1 fun i _ y hy => ?_ <;> rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [matrix_linear_mem_lem_1354 d (matrix_linear_mem_lem_1680 hM hy), matrix_linear_mem_lem_1354 d hy, mulVec_smul]
  · rw [matrix_linear_eq_lem_3144 d (matrix_linear_mem_lem_1680 hM hy), matrix_linear_eq_lem_3144 d hy, mulVec_smul]

theorem matrix_linear_mem_lem_1046 : d.t₀.1 * (1 - d.e₁) = 1 - d.e₁ ∧ d.t₀⁻¹.1 * (1 - d.e₁) = 1 - d.e₁ := by
  have hk : ∀ y, (1 - d.e₁) *ᵥ y ∈ wt L d.x 0 := fun y => matrix_linear_mem_lem_680 d (by
    rw [mulVec_mulVec, mul_sub, mul_one, d.cut.2.1, sub_self, zero_mulVec])
  constructor <;> refine matrix_le_lem_124 fun y => ?_ <;> rw [← mulVec_mulVec]
  · rw [matrix_linear_mem_lem_1354 d (hk y)]; simp
  · rw [matrix_linear_eq_lem_3144 d (hk y)]; simp

end prod_mem_of_submodule_lem_12

section h_step_hyp_24870
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

variable (L) in
def IsPrimeExistsPred114 (l β IsLogSumLePred8 c : ℕ) [Fact l.Prime] : Prop := ∀ h, MatrixLinearNs2588 L c h → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) h → ∀ S : Set ℤ,
  ∃ π ∈ Algebra.adjoin ℚ {ad L ℚ_[l] h}, MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ IsLogSumLePred8) π ∧
    ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : IsPolynomialRingsEqPred490 n ℚ_[l]))

theorem matrix_linear_eq_zero_lem_1110 {IsLogSumLePred8 : ℕ} (hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c) : ∃ π : ℤ → CoreArithmeticNs1920 n ℚ_[l], ∀ i,
    π i ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x} ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ IsLogSumLePred8) (π i) ∧
    ∀ j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) := by
  have hc : n + 2 ≤ c := d.ok.1.1
  have hz : MatrixLinearNs2588 L c d.x := matrix_linear_eq_lem_884 d.ty.1.sum_prop_of_coeff_lem.2.1 (by omega)
  have hb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) d.x := d.IsMvpolyPolyCardExistsPred10.1 d.x (by simp)
  choose π hπ using fun i : ℤ => hg d.x hz hb {i}
  exact ⟨π, fun i => ⟨(hπ i).1, (hπ i).2.1, fun j y hy =>
    ⟨fun e => ((hπ i).2.2 j y hy).1 (by simp [e]), fun e => ((hπ i).2.2 j y hy).2 (by simpa using e)⟩⟩⟩

theorem sum_mem_lem_2156 (π : ℤ → CoreArithmeticNs1920 n ℚ_[l]) (hπ : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0))
    (f : ℤ → ℚ_[l]) {M : CoreArithmeticNs1920 n ℚ_[l]} (hM : ∀ j, ∀ y ∈ wt L d.x j, M *ᵥ y = f j • y) :
    M = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, f i • π i := by
  refine matrix_linear_eq_lem_8200 d.ty.1.sum_prop_of_coeff_lem.2.1 fun j hj y hy => ?_
  rw [hM j y hy, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, (hπ j j y hy).1 rfl]
  · intro i _ hij; rw [smul_mulVec, (hπ i j y hy).2 (Ne.symm hij), smul_zero]
  · intro hj'; exact absurd (Finset.mem_Icc.2 (by simpa using hj)) hj'

theorem sum_mem_of_norm_lem {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (π : ι → CoreArithmeticNs1920 n ℚ_[l]) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (hπ : ∀ i ∈ s, MatrixLinearNs2280 (polynomialRingsDef_1212 l) r (π i)) :
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) (R * r) (∑ i ∈ s, f i • π i) := fun p q => by
  rw [Matrix.sum_apply]
  exact sum_le_lem_10 s (mul_nonneg hR hr) fun i hi => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (map_mul _ _ _).trans_le (mul_le_mul (hf i hi) (hπ i hi p q) ((polynomialRingsDef_1212 l).ν.nonneg _) hR)

theorem norm_le_lem_1172 {i : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) 2) (s : ℤ) (hs : s = (a : ℤ) * i ∨ s = -((a : ℤ) * i)) :
    ‖(l : ℚ_[l]) ^ s‖ ≤ ((l : ℝ) ^ a) ^ 2 := by
  rw [Padic.norm_p_zpow, ← pow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ prime_le_lem_102
  have := Finset.mem_Icc.1 hi
  have ha : (0 : ℤ) ≤ a := by positivity
  push_cast
  rcases hs with rfl | rfl <;> nlinarith

theorem matrix_linear_prop_lem_750 {IsLogSumLePred8 : ℕ} (hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c) :
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ IsLogSumLePred8) d.t₀.1 ∧
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ IsLogSumLePred8) d.t₀⁻¹.1 := by
  obtain ⟨π, hπ⟩ := matrix_linear_eq_zero_lem_1110 d hg
  have hs := sum_mem_lem_2156 d π (fun i j y hy => (hπ i).2.2 j y hy)
  refine ⟨?_, ?_⟩
  · rw [hs (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) (fun j y hy => matrix_linear_mem_lem_1354 d hy)]
    exact sum_mem_of_norm_lem _ _ _ (by positivity) (by positivity) (fun i hi => norm_le_lem_1172 hi _ (Or.inl rfl))
      (fun i _ => (hπ i).2.1)
  · rw [hs (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => matrix_linear_eq_lem_3144 d hy)]
    exact sum_mem_of_norm_lem _ _ _ (by positivity) (by positivity) (fun i hi => norm_le_lem_1172 hi _ (Or.inr rfl))
      (fun i _ => (hπ i).2.1)

theorem matrix_linear_mem_lem_522 {C : ℕ} {k : PolynomialRingsNs2040 n l} (hk : k ∈ d.P C) : k ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ((l : ℝ) ^ (C * β))⁻¹ ∧ k ∈ sum_iff_lem {d.e, w.1} ∧
    k ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ ∧ k ∈ abs_exists_lem (d.x - d.e *ᵥ d.x) := by
  simp only [ArtinGaloisNs1516.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.2, hk.1.1.2⟩

theorem norm_mem_lem_14 {κ : PolynomialRingsNs2040 n l} (hκ : κ ∈ d.K') :
    κ ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) ‖(3 : ℚ_[l])‖ ∧ κ ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) d.h' ((l : ℝ) ^ a)⁻¹ := Subgroup.mem_inf.1 hκ

theorem matrix_linear_mem_lem_134 : t ∈ G L ℚ_[l] ∧ t.1 *ᵥ d.h' = d.h' := by
  have h1 := Subgroup.mem_inf.1 d.tt.1
  have h2 : t ∈ sum_iff_lem {δ.1} := matrix_linear_mem_lem_1410 (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1.2
  exact ⟨h1.1, (matrix_linear_mem_lem_1080 (Subgroup.mem_inf.1 ((d.ww.2.2 t h1.1).2.1 h2)).2).1⟩

end h_step_hyp_24870

section h_step_hyp_4556
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_linear_eq_lem_13808 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] (d.e *ᵥ d.x) := by
  have h1 := d.ty.1.mem.2.2.2.1
  rw [PureShimura.L.matrix_linear_eq_lem_7996, sub_mul, sub_eq_zero] at h1
  rw [h1]
  exact (d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.2.2 (d.e *ᵥ d.x) (by rw [mulVec_mulVec, d.ty.1.ideal_mem_of_mvpoly_poly_lem_26.1])).1

theorem matrix_linear_eq_zero_lem_1180 {z : IsPolynomialRingsEqPred490 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) :
    ad L ℚ_[l] (ad L ℚ_[l] d.x *ᵥ z) * d.e = 0 := by
  rw [PureShimura.L.matrix_linear_eq_lem_4996, sub_mul, mul_assoc, hz, mul_assoc, matrix_linear_eq_lem_13808 d, ← mul_assoc (ad L ℚ_[l] z), hz]; simp

theorem matrix_linear_eq_zero_lem_946 {z : IsPolynomialRingsEqPred490 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) : ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ z = 0 := by
  rw [PureShimura.L.matrix_eq_lem_1910, mulVec_mulVec, hz, zero_mulVec, neg_zero]

theorem matrix_linear_eq_zero_lem_118 {p : CoreArithmeticNs1920 n ℚ_[l]} (hp : p ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x}) :
    ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (p *ᵥ z) * d.e = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact fun z hz => matrix_linear_eq_zero_lem_1180 d hz
  | algebraMap r =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, PureShimura.L.matrix_linear_eq_lem_13338, LinearMap.map_smul_of_tower,
      ← PureShimura.L.matrix_linear_eq_lem_13338, smul_mul_assoc, hz, smul_zero]
  | add x y _ _ hx hy =>
    intro z hz; rw [add_mulVec, PureShimura.L.matrix_linear_eq_lem_7480, add_mul, hx z hz, hy z hz, add_zero]
  | mul x y _ _ hx hy =>
    intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

theorem matrix_linear_prop_lem_1112 {IsLogSumLePred8 C : ℕ} (hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c) {k : PolynomialRingsNs2040 n l} (hk : k ∈ d.P C) (y : IsPolynomialRingsEqPred490 n ℚ_[l])
    (hy : ad L ℚ_[l] y * d.e = 0) (hb : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 ((k * t)⁻¹.1 *ᵥ y)) :
    ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨h_le_hyp_5810, h_step_hyp_58530, -, h_step_hyp_37468⟩ := matrix_linear_mem_lem_522 d hk
  obtain ⟨h_step_hyp_642, schemes_curves_mem_lem_272, -⟩ := matrix_linear_mem_lem_2330 h_le_hyp_5810
  obtain ⟨⟨h_step_hyp_7586, h_step_hyp_32176⟩, -, -⟩ := matrix_linear_mem_lem_2432 h_step_hyp_642
  have hce := matrix_linear_mem_lem_1008 h_step_hyp_58530
  have polynomial_rings_eq_lem_5740 : d.e * k.1 = k.1 * d.e := hce.1 _ (by simp)
  have h_step_hyp_60938 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hx1 : k.1 *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := (matrix_linear_mem_lem_1080 h_step_hyp_37468).1
  have h_lt_hyp_1880 : ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (k.1 *ᵥ z) * d.e = 0 := fun z hz => by
    rw [h_step_hyp_7586.matrix_linear_eq_lem_11628 (Units.mul_inv k) z, mul_assoc, ← h_step_hyp_60938, ← mul_assoc, mul_assoc k.1, hz]; simp
  have h_step_hyp_61618 : ad L ℚ_[l] (k⁻¹.1 *ᵥ y) * d.e = 0 := by
    rw [h_step_hyp_32176.matrix_linear_eq_lem_11628 (Units.inv_mul k) y, mul_assoc, ← polynomial_rings_eq_lem_5740, ← mul_assoc, mul_assoc k⁻¹.1, hy]; simp
  have h_le_hyp_5788 : ∀ i z, ad L ℚ_[l] z * d.e = 0 → z ∈ wt L d.x i → k.1 *ᵥ z ∈ wt L d.x i := fun i z hz hzi => by
    rw [matrix_linear_iff_lem_352] at *
    have hsplit : ad L ℚ_[l] d.x = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) + ad L ℚ_[l] (d.e *ᵥ d.x) := by
      rw [← PureShimura.L.matrix_linear_eq_lem_7480, sub_add_cancel]
    have hc1 : k.1 * ad L ℚ_[l] (d.x - d.e *ᵥ d.x) = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) * k.1 := by
      rw [h_step_hyp_7586, hx1]
    rw [hsplit, add_mulVec, matrix_linear_eq_zero_lem_946 d (h_lt_hyp_1880 z hz), add_zero, mulVec_mulVec, ← hc1, ← mulVec_mulVec,
      PureShimura.L.matrix_linear_eq_lem_7996, sub_mulVec, matrix_linear_eq_zero_lem_946 d hz, sub_zero, hzi, mulVec_smul]
  obtain ⟨π, hπ⟩ := matrix_linear_eq_zero_lem_1110 d hg
  have hs := sum_mem_lem_2156 d π (fun i j y hy => (hπ i).2.2 j y hy)
  have h1 : (1 : CoreArithmeticNs1920 n ℚ_[l]) = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℚ_[l]) • π i :=
    hs (fun _ => 1) (fun j y _ => by rw [one_mulVec, one_smul])
  have h_dvd_hyp_206 : ∀ i z, π i *ᵥ z ∈ wt L d.x i := fun i z => by
    have : ad L ℚ_[l] d.x * π i = (i : ℚ_[l]) • π i := matrix_linear_eq_lem_8200 d.ty.1.sum_prop_of_coeff_lem.2.1 fun j _ y hy => by
      rw [← mulVec_mulVec, smul_mulVec]
      by_cases hji : j = i
      · subst hji; rw [(hπ j).2.2 j y hy |>.1 rfl]; exact (matrix_linear_iff_lem_352.1 hy)
      · rw [((hπ i).2.2 j y hy).2 hji, mulVec_zero, smul_zero]
    rw [matrix_linear_iff_lem_352, mulVec_mulVec, this, smul_mulVec]
  have hcomm : ∀ z, ad L ℚ_[l] z * d.e = 0 → d.t₀⁻¹.1 *ᵥ (k.1 *ᵥ z) = k.1 *ᵥ (d.t₀⁻¹.1 *ᵥ z) := fun z hz => by
    have hz' : z = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, π i *ᵥ z := by
      conv_lhs => rw [← one_mulVec z, h1]
      rw [Matrix.sum_mulVec]; simp only [one_smul]
    rw [hz', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrix_linear_eq_lem_3144 d (h_le_hyp_5788 i _ (matrix_linear_eq_zero_lem_118 d (hπ i).1 z hz) (h_dvd_hyp_206 i z)), matrix_linear_eq_lem_3144 d (h_dvd_hyp_206 i z), mulVec_smul]
  have hm := d.IsMvpolyPolyCardExistsPred10.2.2.2.1
  have heq : d.t₀⁻¹.1 *ᵥ (k⁻¹.1 *ᵥ y) = (d.t₀⁻¹ * t).1 *ᵥ ((k * t)⁻¹.1 *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2; group
  have hy' : y = k.1 *ᵥ (k⁻¹.1 *ᵥ y) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hy', hcomm _ h_step_hyp_61618, heq]
  have := schemes_curves_mem_lem_272.suppCoeffDef (hm.suppCoeffDef hb (by positivity) zero_le_one) zero_le_one (by positivity)
  simpa using this

end h_step_hyp_4556

section h_step_hyp_27622
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
  (d : ArtinGaloisNs1516 L l c a β B δ w t)

theorem matrix_linear_eq_lem_6132 {r : ℝ} {A B' : CoreArithmeticNs1920 n ℚ_[l]} (ha : MatrixLinearNs2280 (polynomialRingsDef_1212 l) r A) (hb : MatrixLinearNs2280 (polynomialRingsDef_1212 l) r B') : MatrixLinearNs2280 (polynomialRingsDef_1212 l) r (A - B') :=
  fun i => matrix_linear_le_lem_266 (ha i) (hb i)

variable (L) in
def IsAbsExistsPred190 (h' y : IsPolynomialRingsEqPred490 n ℚ_[l]) (s e : ℝ) : Prop := ∃ z ∈ lo L h' 0, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) s z ∧ ConvexMeasureSitesNs (polynomialRingsDef_1212 l) e (y - z)

theorem matrix_linear_prop_of_abs_lem_16 {h' : IsPolynomialRingsEqPred490 n ℚ_[l]} {g : PolynomialRingsNs2040 n l} {r ρ s e : ℝ} {y : IsPolynomialRingsEqPred490 n ℚ_[l]} (hg : g ∈ CoreArithmeticNs2718 L (polynomialRingsDef_1212 l) h' r)
    (hg1 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 g.1) (hr : |r| ≤ ρ) (hs : 0 ≤ s) (he : ρ * s ≤ e) (h : IsAbsExistsPred190 L h' y s e) :
    IsAbsExistsPred190 L h' (g.1 *ᵥ y) s e := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  obtain ⟨z', hz', h_step_hyp_56870, h_ne_zero_hyp_186⟩ := abs_exists_lem_242 hg 0 z hz s hs hzs
  have he0 : 0 ≤ e := le_trans (mul_nonneg ((abs_nonneg r).trans hr) hs) he
  refine ⟨z', hz', h_step_hyp_56870, ?_⟩
  have : g.1 *ᵥ y - z' = g.1 *ᵥ (y - z) + (g.1 *ᵥ z - z') := by rw [mulVec_sub]; abel
  rw [this]
  refine ConvexMeasureSitesNs.add ?_ (matrix_linear_eq_lem_10892 h_ne_zero_hyp_186 ((mul_le_mul_of_nonneg_right hr hs).trans he))
  simpa using hg1.suppCoeffDef hyz zero_le_one he0

theorem matrix_linear_prop_lem_2542 {h' : IsPolynomialRingsEqPred490 n ℚ_[l]} {M : CoreArithmeticNs1920 n ℚ_[l]} {b s e : ℝ} {y : IsPolynomialRingsEqPred490 n ℚ_[l]}
    (hM : M * ad L ℚ_[l] h' = ad L ℚ_[l] h' * M) (hMb : MatrixLinearNs2280 (polynomialRingsDef_1212 l) b M) (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : IsAbsExistsPred190 L h' y s e) : IsAbsExistsPred190 L h' (M *ᵥ y) (b * s) (b * e) := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  exact ⟨M *ᵥ z, matrix_linear_mem_lem_1864 hM 0 hz, hMb.suppCoeffDef hzs hb hs, by rw [← mulVec_sub]; exact hMb.suppCoeffDef hyz hb he⟩

theorem matrix_linear_exists_lem_276 {IsLogSumLePred8 C : ℕ} (hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c) {k k' κ : PolynomialRingsNs2040 n l} (hk : k ∈ d.P C) (hk' : k' ∈ d.P C)
    (hκ : κ ∈ d.K') :
    AbelianHeightsNs314 (polynomialRingsDef_1212 l) (((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * IsLogSumLePred8 + 3)) ((k * t) * κ * (k' * t)⁻¹) ∧
    MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ 3) (((k * t) * κ * (k' * t)⁻¹).1 * (1 - d.e₁)) ∧
    ∀ y ∈ lo L d.h' 0, ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 y → ∃ y' ∈ lo L d.h' 0,
      ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (((l : ℝ) ^ β) ^ 3 / (l : ℝ) ^ a) (((k * t) * κ * (k' * t)⁻¹).1 *ᵥ y - y') := by
  set g := (k * t) * κ * (k' * t)⁻¹ with h_step_hyp_50890
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := prime_le_lem_4 β
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨h_le_hyp_5810, -, hkp, -⟩ := matrix_linear_mem_lem_522 d hk
  obtain ⟨h_le_hyp_1226, -, h_step_hyp_41220, -⟩ := matrix_linear_mem_lem_522 d hk'
  obtain ⟨h_finrank_le_hyp_86, h_step_hyp_31548⟩ := norm_mem_lem_14 d hκ
  obtain ⟨h_step_hyp_642, schemes_curves_mem_lem_272, hki⟩ := matrix_linear_mem_lem_2330 h_le_hyp_5810
  obtain ⟨h_eq_hyp_5224, h_le_hyp_2688, h_step_hyp_29874⟩ := matrix_linear_mem_lem_2330 h_le_hyp_1226
  obtain ⟨h_le_hyp_14424, h_le_hyp_2576, h_le_hyp_3504⟩ := matrix_linear_mem_lem_2330 h_finrank_le_hyp_86
  obtain ⟨h_le_hyp_7066, h_step_hyp_7972⟩ := matrix_linear_mem_lem_134 d
  obtain ⟨⟨h_eq_hyp_7448, h_step_hyp_62812⟩, htc, h_step_hyp_32256⟩ := matrix_linear_mem_lem_2432 h_le_hyp_7066
  have h_cont_hyp_248 := (matrix_linear_mem_lem_2432 h_step_hyp_642).2
  have h_step_hyp_49350 := (matrix_linear_mem_lem_2432 h_eq_hyp_5224).2
  have h_step_hyp_52656 := (matrix_linear_mem_lem_2432 h_le_hyp_14424).2
  have ce : ∀ {M : CoreArithmeticNs1920 n ℚ_[l]}, (∀ z ∈ cen L ℚ_[l], z * M = M * z) → Commute d.e₁ M := fun h => h _ d.cut.1
  have h_step_hyp_45056 : d.e₁ * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * d.e₁ := d.cut.1 d.x
  have h_eq_hyp_2240 := matrix_linear_prop_lem_1244 d h_step_hyp_45056
  have h_eq_hyp_2040 : (d.t₀⁻¹ * t).1 = d.t₀⁻¹.1 * t.1 := Units.val_mul _ _
  have h_eq_hyp_6428 : (d.t₀⁻¹ * t)⁻¹.1 = t⁻¹.1 * d.t₀.1 := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have CoreArithmeticNs782 : Commute d.e₁ (d.t₀⁻¹ * t).1 := by rw [h_eq_hyp_2040]; exact h_eq_hyp_2240.2.symm.mul_right (ce htc)
  have h_step_hyp_49652 : Commute d.e₁ (d.t₀⁻¹ * t)⁻¹.1 := by rw [h_eq_hyp_6428]; exact (ce h_step_hyp_32256).mul_right h_eq_hyp_2240.1.symm
  have hm := d.IsMvpolyPolyCardExistsPred10.2.2.2.1
  have hmi := d.IsMvpolyPolyCardExistsPred10.2.2.2.2
  have h_step_hyp_33484 := matrix_linear_prop_lem_750 d hg
  have val_prod_le_lem_4 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ IsLogSumLePred8 * (l : ℝ) ^ β) t.1 := by
    rw [ht]; exact h_step_hyp_33484.1.mul hm (by positivity) polynomial_rings_eq_lem_496
  have h_step_hyp_12490 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ IsLogSumLePred8)) t⁻¹.1 := by
    rw [hti]; exact hmi.mul h_step_hyp_33484.2 polynomial_rings_eq_lem_496 (by positivity)
  have hg1 : g.1 = k.1 * t.1 * κ.1 * (t⁻¹.1 * k'⁻¹.1) := by rw [h_step_hyp_50890]; simp only [_root_.mul_inv_rev, Units.val_mul]
  have h_le_hyp_8646 : g⁻¹.1 = k'.1 * t.1 * κ⁻¹.1 * (t⁻¹.1 * k⁻¹.1) := by
    rw [h_step_hyp_50890]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have MatrixLinearNs992 : ∀ {P Q R S U : CoreArithmeticNs1920 n ℚ_[l]} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 P → MatrixLinearNs2280 (polynomialRingsDef_1212 l) X Q →
      MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 R → MatrixLinearNs2280 (polynomialRingsDef_1212 l) Y S → MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 U → MatrixLinearNs2280 (polynomialRingsDef_1212 l) (X * Y) (P * Q * R * (S * U)) :=
    fun hX hY hP hQ hR hS hU => by
      simpa using ((hP.mul hQ zero_le_one hX).mul hR (mul_nonneg zero_le_one hX) zero_le_one).mul
        (hS.mul hU hY zero_le_one) (mul_nonneg (mul_nonneg zero_le_one hX) zero_le_one) (mul_nonneg hY zero_le_one)
  have hXY : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ IsLogSumLePred8 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ IsLogSumLePred8)) ≤ ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * IsLogSumLePred8 + 3) := by
    have : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ IsLogSumLePred8 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ IsLogSumLePred8)) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * IsLogSumLePred8 + 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  have h_closed_hyp_24 : ∀ {M : CoreArithmeticNs1920 n ℚ_[l]}, Commute d.e₁ M → Commute (1 - d.e₁) M := fun h => (Commute.one_left _).sub_left h
  have hY : Commute (1 - d.e₁) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) :=
    h_closed_hyp_24 (((CoreArithmeticNs782.mul_right (ce h_step_hyp_52656.1)).mul_right h_step_hyp_49652).mul_right (ce h_step_hyp_49350.2))
  have h1 : d.t₀⁻¹.1 * (k'⁻¹.1 * (1 - d.e₁)) = k'⁻¹.1 * (1 - d.e₁) := by
    rw [← (h_closed_hyp_24 (ce h_step_hyp_49350.2)).eq, ← mul_assoc, (matrix_linear_mem_lem_1046 d).2]
  have hE : g.1 * (1 - d.e₁) = k.1 * ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) * (k'⁻¹.1 * (1 - d.e₁)) := by
    calc _ = k.1 * (d.t₀.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁))) := by
          rw [hg1, ht, hti]; simp only [mul_assoc]; rw [h1]
      _ = k.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁)) := by
          rw [← hY.eq, ← mul_assoc d.t₀.1, (matrix_linear_mem_lem_1046 d).1]
      _ = _ := by simp only [mul_assoc]
  have h_mem_hyp_680 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ β) (1 - d.e₁) := matrix_linear_eq_lem_6132 (matrix_linear_le_of_matrix_lem_22 mvpoly_poly_matrix_le_lem_16 hb1) d.IsMvpolyPolyCardExistsPred10.2.2.1
  have h_step_hyp_27044 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) ((l : ℝ) ^ β * 1 * (l : ℝ) ^ β) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) :=
    (hm.mul h_le_hyp_2576 polynomial_rings_eq_lem_496 zero_le_one).mul hmi (by positivity) polynomial_rings_eq_lem_496
  have h_step_hyp_59306 : MatrixLinearNs2280 (polynomialRingsDef_1212 l) (1 * (l : ℝ) ^ β) (k'⁻¹.1 * (1 - d.e₁)) := h_step_hyp_29874.mul h_mem_hyp_680 zero_le_one polynomial_rings_eq_lem_496
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hg1]; exact matrix_linear_le_of_matrix_lem_22 (MatrixLinearNs992 (by positivity) (by positivity) schemes_curves_mem_lem_272 val_prod_le_lem_4 h_le_hyp_2576 h_step_hyp_12490 h_step_hyp_29874) hXY
  · rw [h_le_hyp_8646]; exact matrix_linear_le_of_matrix_lem_22 (MatrixLinearNs992 (by positivity) (by positivity) h_le_hyp_2688 val_prod_le_lem_4 h_le_hyp_3504 h_step_hyp_12490 hki) hXY
  · rw [hE]
    exact matrix_linear_le_of_matrix_lem_22 ((schemes_curves_mem_lem_272.mul h_step_hyp_27044 zero_le_one (by positivity)).mul h_step_hyp_59306 (by positivity) (by positivity))
      (le_of_eq (by ring))
  · intro y hy hy1
    have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have hr1 : |((l : ℝ) ^ a)⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := le_of_eq (abs_of_pos (inv_pos.2 (pow_pos h_ne_zero_hyp_608 _)))
    have norm_le_lem_480 : |((l : ℝ) ^ (a + C * β))⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 (pow_pos h_ne_zero_hyp_608 _))]; exact inv_anti₀ (pow_pos h_ne_zero_hyp_608 _) (pow_le_pow_right₀ prime_le_lem_102 (by omega))
    have hw0 : ∀ u : IsPolynomialRingsEqPred490 n ℚ_[l], d.e₁ *ᵥ u ∈ lo L d.h' 0 := fun u =>
      matrix_linear_mem_lem_314 le_rfl (by rw [matrix_linear_iff_lem_352, mulVec_mulVec, matrix_linear_eq_zero_lem_1678 d, zero_mulVec]; simp)
    have h_step_hyp_21172 : (1 - d.e₁) *ᵥ y ∈ lo L d.h' 0 := by
      rw [sub_mulVec, one_mulVec]; exact Submodule.sub_mem _ hy (hw0 y)
    have h_step_hyp_43656 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) ((l : ℝ) ^ β * 1) ((1 - d.e₁) *ᵥ y) := h_mem_hyp_680.suppCoeffDef hy1 polynomial_rings_eq_lem_496 zero_le_one
    have s0 : IsAbsExistsPred190 L d.h' ((1 - d.e₁) *ᵥ y) ((l : ℝ) ^ β) (((l : ℝ) ^ a)⁻¹ * (l : ℝ) ^ β) :=
      ⟨_, h_step_hyp_21172, by simpa using h_step_hyp_43656, by rw [sub_self]; exact matrix_linear_iff_lem_688 (by positivity)⟩
    have h_step_hyp_36252 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_eq_hyp_7448, h_step_hyp_7972]
    have h_step_hyp_16906 : t⁻¹.1 *ᵥ d.h' = d.h' := by
      conv_lhs => rw [← h_step_hyp_7972]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have h_step_hyp_19602 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [h_step_hyp_62812, h_step_hyp_16906]
    have h_eq_hyp_5994 := matrix_linear_prop_lem_1244 d (M := ad L ℚ_[l] d.h') (matrix_linear_eq_zero_lem_1642 d).symm
    have h_step_hyp_41680 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') := by rw [h_eq_hyp_2040]; exact h_eq_hyp_5994.2.mul_left h_step_hyp_36252
    have h_step_hyp_43510 : Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by rw [h_eq_hyp_6428]; exact h_step_hyp_19602.mul_left h_eq_hyp_5994.1
    have s1 := matrix_linear_prop_of_abs_lem_16 (Subgroup.inv_mem _ h_step_hyp_41220) h_step_hyp_29874 norm_le_lem_480 polynomial_rings_eq_lem_496 le_rfl s0
    have s2 := matrix_linear_prop_lem_2542 h_step_hyp_43510.eq hmi polynomial_rings_eq_lem_496 polynomial_rings_eq_lem_496 (by positivity) s1
    have witt_subspace_eq_lem_2272 := matrix_linear_prop_of_abs_lem_16 h_step_hyp_31548 h_le_hyp_2576 hr1 (by positivity) (le_of_eq (by ring)) s2
    have witt_subspace_eq_lem_3180 := matrix_linear_prop_lem_2542 h_step_hyp_41680.eq hm polynomial_rings_eq_lem_496 (by positivity) (by positivity) witt_subspace_eq_lem_2272
    have witt_subspace_le_lem_560 := matrix_linear_prop_of_abs_lem_16 hkp schemes_curves_mem_lem_272 norm_le_lem_480 (by positivity) (le_of_eq (by ring)) witt_subspace_eq_lem_3180
    obtain ⟨z, hz, -, hwz⟩ := witt_subspace_le_lem_560
    have hw : k.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t)⁻¹.1 *ᵥ (k'⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ y))))) =
        (g.1 * (1 - d.e₁)) *ᵥ y := by rw [hE]; simp only [mulVec_mulVec, mul_assoc]
    have MatrixLinearNs774 : Commute d.e₁ g.1 := by
      rw [hg1]
      exact (((ce h_cont_hyp_248.1).mul_right (ce htc)).mul_right (ce h_step_hyp_52656.1)).mul_right ((ce h_step_hyp_32256).mul_right (ce h_step_hyp_49350.2))
    refine ⟨g.1 *ᵥ (d.e₁ *ᵥ y) + z, Submodule.add_mem _ ?_ hz, ?_⟩
    · rw [mulVec_mulVec, ← MatrixLinearNs774.eq, ← mulVec_mulVec]; exact hw0 _
    · have : g.1 *ᵥ y - (g.1 *ᵥ (d.e₁ *ᵥ y) + z) = (g.1 * (1 - d.e₁)) *ᵥ y - z := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]; abel
      rw [this, ← hw]
      exact matrix_linear_eq_lem_10892 hwz (le_of_eq (by ring))

end h_step_hyp_27622

theorem matrix_linear_eq_lem_1868 (hG : IsFinrankEqPred26) : IsMvpolyPolyExistsPred266 := by
  intro c
  obtain ⟨IsLogSumLePred8, h_step_hyp_55322⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * IsLogSumLePred8 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : IsPrimeExistsPred114 L l β IsLogSumLePred8 c := h_step_hyp_55322 n L ℚ_[l] (polynomialRingsDef_1212 l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := prime_le_lem_4 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * IsLogSumLePred8 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * IsLogSumLePred8 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * IsLogSumLePred8 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * IsLogSumLePred8 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := matrix_linear_exists_lem_276 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact matrix_linear_le_of_matrix_lem_22 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', matrix_linear_eq_lem_10892 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact matrix_linear_eq_lem_10892 (matrix_linear_prop_lem_1112 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))

end PureShimura.CoreArithmeticNs2568
