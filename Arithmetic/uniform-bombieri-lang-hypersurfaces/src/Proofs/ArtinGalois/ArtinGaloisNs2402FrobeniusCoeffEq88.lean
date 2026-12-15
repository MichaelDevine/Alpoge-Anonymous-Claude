module
public import Proofs.WittSubspace.ArtinGaloisNs2402WittMvpoly6
public import Proofs.MatrixLinear.WittSubspaceNs344MatrixLinearLe
public import Proofs.PolynomialRings.PolynomialRingsNs1992InjEq112

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

namespace ArtinGaloisFrobeniusNs

section primePrimeDef_18
variable {p : ℕ} {K : Type} [Field K] {ι : Type}

theorem coeff_eq_lem_88 (m : ℕ) (l : ι) :
    (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  try rfl

theorem artin_galois_eq_lem_908 (m : ℕ) (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) = X (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1) ^ p ^ m := by
  rw [IsPolynomialRingsExistsPred102, aeval_X, coeff_eq_lem_88, Nat.add_sub_cancel]
  try rfl

variable [Fact p.Prime]

theorem artin_galois_eq_lem_3178 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * val_iff_lem_160 (dep := fun _ : ι => m + 1) p (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, Nat.cast_pow, zero_add]
  rw [pow_succ]
  field_simp
  ring

theorem tot_deg_mem_of_mvpoly_poly_lem (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K F ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine supp_iff_lem_50.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialRingsNs1992.supp_exists_of_mvpoly_poly_lem_12
    (f := fun l => (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1)) (e := fun _ => p ^ m)
    (fun l => artin_galois_eq_lem_908 m l) hb
  have hw : deg_ne_lem (dep := fun _ : ι => m + 1) p τ (PolynomialRingsNs1992.up (fun l => (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : ι => m + 1))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialRingsNs1992.witt_subspace_eq_lem_2628 (fun l => artin_galois_eq_lem_3178 m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht

theorem witt_subspace_mem_lem_518 (m : ℕ) (ω : ι → ℝ) {t₀ : ℝ} (l : ι) (h0 : 0 ≤ ω l) (hl : ω l ≤ t₀) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p _ K ω t₀ := by
  have h := tot_deg_mem_of_mvpoly_poly_lem (p := p) (K := K) m (X l) ω (ω l) h0 (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rw [totalDegree_X, Nat.cast_one, mul_one] at h
  exact matrix_linear_le_lem_2256 hl h
end primePrimeDef_18

section coreArithmeticDef_2934
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem sum_prod_mem_lem_224 {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → CoreArithmeticNs16 K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (b i)) : ∏ i ∈ S, f i ∈ IsSubmoduleAbsLePred p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact witt_subspace_mem_lem_580 le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact witt_subspace_mem_lem_190 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submodule_le_lem_120 {M : Submodule K (CoreArithmeticNs16 K dep)} {y : CoreArithmeticNs16 K dep} {s t : ℝ} (hy : y ∈ M * IsSubmoduleAbsLePred p dep K 1 s) :
    Submodule.span K {y} * IsSubmoduleAbsLePred p dep K 1 t ≤ M * IsSubmoduleAbsLePred p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (matrix_linear_mem_of_submodule_lem_122 hy hb)

theorem artin_galois_mem_of_submodule_lem_12 {A I S : Submodule K (CoreArithmeticNs16 K dep)} {x y : CoreArithmeticNs16 K dep} {k c₁ k' : ℕ} (hk : k + c₁ ≤ k')
    (hy : y ∈ (A ⊔ I ⊔ Submodule.span K {x}) * IsSubmoduleAbsLePred p dep K 1 k) (hx : x ∈ (S ⊔ I) * IsSubmoduleAbsLePred p dep K 1 c₁) :
    y ∈ (A ⊔ I ⊔ S) * IsSubmoduleAbsLePred p dep K 1 k' := by
  rw [Submodule.sup_mul] at hy
  refine (show _ ≤ (A ⊔ I ⊔ S) * IsSubmoduleAbsLePred p dep K 1 k' from sup_le ?_ ?_) hy
  · exact mul_le_mul' le_sup_left (matrix_linear_le_lem_2256 (by exact_mod_cast (by omega : k ≤ k')))
  · refine (submodule_le_lem_120 hx).trans (mul_le_mul' (sup_le le_sup_right
      ((le_sup_right : I ≤ A ⊔ I).trans le_sup_left)) (matrix_linear_le_lem_2256 ?_))
    exact_mod_cast (by omega : c₁ + k ≤ k')

theorem coeff_eq_zero_lem_56 {ω : ι → ℝ} {γ : ℝ} (hγ : γ < 0) {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q.coeff 0 = 0 := by
  by_contra h
  have h' := (supp_iff_lem_50.1 hQ) 0 (mem_support_iff.2 h)
  rw [deg_ne_lem, map_zero] at h'
  linarith

theorem coeff_eq_zero_lem_336 [IsEmpty (ConvexMeasureNs106 dep)] {ω : ι → ℝ} {P : CoreArithmeticNs16 K dep} (hP : P ∈ IsSubmoduleAbsLePred4 p dep K ω 1) : P = 0 := by
  rw [eq_C_of_isEmpty P]
  by_cases h : P.coeff 0 = 0
  · rw [h, map_zero]
  · have h' := (supp_iff_lem_72.1 hP) 0 (mem_support_iff.2 h)
    rw [deg_ne_lem, map_zero] at h'
    linarith
end coreArithmeticDef_2934

section sums

theorem sum_le_lem_764 {d j : ℕ} (hj : j ≤ d) (f : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i : Fin d, (if (i : ℕ) < j then f i else x) ≤ ∑ i ∈ Finset.range j, f i + d * x := by
  calc ∑ i : Fin d, (if (i : ℕ) < j then f i else x) = ∑ i ∈ Finset.range d, (if i < j then f i else x) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < j then f i else x) d
    _ = ∑ i ∈ (Finset.range d).filter (· < j), f i + ∑ i ∈ (Finset.range d).filter (fun i => ¬ i < j), x :=
        Finset.sum_ite _ _
    _ ≤ ∑ i ∈ Finset.range j, f i + d * x := by
        have h1 : (Finset.range d).filter (· < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range d).le
end sums


section frobenius
variable {p : ℕ} [Fact p.Prime]

def wittCoeffDef (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_18 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    wittCoeffDef R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eq_of_mvpoly_lem_28 {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    wittCoeffDef (CoreArithmeticNs16 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) P) =
      IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K (rename y (map (wittCoeffDef K m) P)) := by
  have h : (wittCoeffDef (CoreArithmeticNs16 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K (y l)) =
      (IsPolynomialRingsExistsPred102 p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (wittCoeffDef K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, coeff_eq_of_witt_lem_18, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, IsPolynomialRingsExistsPred102, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', coeff_eq_of_witt_lem_18, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, IsPolynomialRingsExistsPred102, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem tot_deg_le_of_mvpoly_poly_lem_354 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)
end frobenius

section forms
variable {K σ μ : Type} [Field K]

theorem coeff_sum_eq_of_mvpoly_poly_lem_4 [Fintype μ] {κ : ℕ} (mon : μ → σ →₀ ℕ) (h_step_hyp_18768 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) :
    f = ∑ j, f.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  conv_lhs => rw [as_sum f]
  rw [Finset.sum_subset (s₂ := Finset.univ.image mon) ?_ ?_, Finset.sum_image (fun x _ y _ h => h_step_hyp_18768 h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  · intro x hx
    obtain ⟨j, rfl⟩ := hsurj x (by rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.1 hx))
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  · intro x _ hx
    rw [notMem_support_iff.1 hx, monomial_zero]
end forms

def mvpolyPolyDef_1338 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ} [Fintype μ]
    (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) : MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inr (.inr (b, j, false))) : MvpolyPolyAbsStruct α β μ), i))

def artinGaloisDef_1370 {K : Type} [Field K] {n d : ℕ} {ι : Type} (g : MatrixLinearNs166 K n ι) (h ℓ w : Fin d → MatrixLinearNs166 K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) : MatrixLinearNs166 K n ι :=
  g * ∏ i : Fin d, if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

theorem sum_lt_lem {ι : Type} {n : ℕ} (ω : ι → ℝ) (g : MatrixLinearNs166 K n ι) (h ℓ w : Fin d → MatrixLinearNs166 K n ι) (a : ℕ)
    (G : ℕ → ℕ) (j : ℕ) {cg ch h_step_hyp_1892 mvpolyPolyDef_574 : ℝ} (hg : g ∈ IsSubmoduleAbsLePred p _ K ω cg) (hh : ∀ i, h i ∈ IsSubmoduleAbsLePred p _ K ω ch)
    (hℓ : ∀ i, ℓ i ∈ IsSubmoduleAbsLePred p _ K ω h_step_hyp_1892) (hw : ∀ i, w i ∈ IsSubmoduleAbsLePred p _ K ω mvpolyPolyDef_574) :
    artinGaloisDef_1370 g h ℓ w a G j ∈ IsSubmoduleAbsLePred p _ K ω (cg + ∑ i : Fin d,
      if (i : ℕ) < j then ((a + G i) * h_step_hyp_1892 + G i * (d - 1) * mvpolyPolyDef_574) else a * ch) := by
  unfold artinGaloisDef_1370
  refine witt_subspace_mem_lem_190 hg (sum_prod_mem_lem_224 _ _ _ fun i _ => ?_)
  split_ifs
  · refine witt_subspace_mem_lem_190 ?_ ?_
    · have h1 := abs_mem_lem_232 (hℓ i) (a + G i)
      push_cast at h1
      exact h1
    · have h1 := sum_prod_mem_lem_224 (Finset.univ.erase i) (fun i' => w i' ^ G i) (fun _ => (G i : ℝ) * mvpolyPolyDef_574)
        fun i' _ => abs_mem_lem_232 (hw i') (G i)
      refine matrix_linear_le_lem_2256 (le_of_eq ?_) h1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (Fin.pos i)]
      push_cast
      ring
  · exact abs_mem_lem_232 (hh i) a
end degrees

section card_eq_lem_300
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α β σ μ : Type} {d m : ℕ}

theorem artin_galois_mem_lem_290 (ω : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) {t₀ : ℝ} (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (j : Fin 4)
    (i : Fin d) : wittMvpolyPolyDef_44 (α := α) (β := β) (μ := μ) p K (m + 1) j i ∈ IsSubmoduleAbsLePred p _ K ω t₀ :=
  witt_subspace_mem_lem_518 m ω _ (hω _).1 (hω _).2

theorem artin_galois_prop_of_witt_mvpoly_lem_16 [CharP K p] (ω : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ} (hN : ∀ i, (den i).totalDegree ≤ N) (i : Fin d) :
    wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i ∈ IsSubmoduleAbsLePred p _ K ω (t₀ * N) := by
  have h := witt_eq_of_mvpoly_lem_28 (K := K) m (fun l => (((.inl (.inl l)) : MvpolyPolyAbsStruct α β μ), i)) (den i)
  rw [coeff_eq_of_witt_lem_18] at h
  rw [wittMvpolyPolyDef_86, Nat.add_sub_cancel, h]
  refine matrix_linear_le_lem_2256 (mul_le_mul_of_nonneg_left ?_ ht) (tot_deg_mem_of_mvpoly_poly_lem m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans ((tot_deg_le_of_mvpoly_poly_lem_354 _ _).trans (hN i))

theorem artin_galois_prop_of_witt_mvpoly_lem_12 [CharP K p] (ω : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (hω : ∀ q, 0 ≤ ω q ∧ ω q ≤ t₀) (den : Fin d → MvPolynomial α (WittVector p K)) {N : ℕ}
    (hN : ∀ i, (den i).totalDegree ≤ N) (E : ℕ) :
    prodWittMvpolyDef (β := β) (μ := μ) p K (m + 1) den E ∈ IsSubmoduleAbsLePred p _ K ω (d * (E * (t₀ + t₀ * N))) := by
  have h := sum_prod_mem_lem_224 Finset.univ
    (fun i => (wittMvpolyPolyDef_44 (α := α) (β := β) (μ := μ) p K (m + 1) 1 i * wittMvpolyPolyDef_86 (β := β) (μ := μ) p K (m + 1) den i) ^ E)
    (fun _ => E * (t₀ + t₀ * N))
    fun i _ => abs_mem_lem_232 (witt_subspace_mem_lem_190 (artin_galois_mem_lem_290 ω hω 1 i) (artin_galois_prop_of_witt_mvpoly_lem_16 ω ht (fun q => (hω q).2) den hN i)) E
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

theorem artin_galois_prop_of_mvpoly_poly_lem_198 (ω : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) {t₀ : ℝ} (ht : 0 ≤ t₀) (hω : ∀ q, ω q ≤ t₀)
    (e : σ → α) {κ : ℕ} {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ) (i : Fin d) :
    wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e f i ∈ IsSubmoduleAbsLePred p _ K ω (t₀ * κ) := by
  unfold wittMvpolyPolyDef_72
  refine matrix_linear_le_lem_2256 (mul_le_mul_of_nonneg_left ?_ ht) (tot_deg_mem_of_mvpoly_poly_lem m _ ω t₀ ht fun l _ => hω l)
  exact_mod_cast (totalDegree_rename_le _ _).trans hf.totalDegree_le

theorem sum_mem_lem_626 [Fintype μ] (ω : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) {s' : ℝ} (c : μ → K)
    (y : μ → MvpolyPolyAbsStruct α β μ) (i : Fin d) (h : ∀ j, 0 ≤ ω (y j, i) ∧ ω (y j, i) ≤ s') :
    ∑ j, c j • IsPolynomialRingsExistsPred102 p (fun _ : MvpolyPolyAbsStruct α β μ × Fin d => m + 1) K (X (y j, i)) ∈ IsSubmoduleAbsLePred p _ K ω s' :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (witt_subspace_mem_lem_518 m ω _ (h j).1 (h j).2)

theorem artin_galois_prop_of_witt_mvpoly_lem [CharP K p] (primePrimeDef_18 : ArtinGaloisNs1768) [Fintype α] [Fintype β] [Fintype μ] {k a E κ : ℕ} (hk : 1 ≤ k)
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (h_step_hyp_18768 : Function.Injective mon)
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f.IsHomogeneous κ)
    (b : μ) (i : Fin d) :
    mvpolyPolyDef_712 (α := α) (β := β) p K (m + 1) mon f b i -
        (IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inr (.inl b)) : MvpolyPolyAbsStruct α β μ), i)) * wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e f i +
          wittMvpolyPolyDef_44 (α := α) (β := β) (μ := μ) p K (m + 1) 3 i * mvpolyPolyDef_1338 p K (m + 1) mon f b i) ∈
      submoduleAbsDef_20 p K (m + 1) k (wittMvpolyDef_6 p K (m + 1) den num e u a E mon) := by
  have hrel := (primePrimeDef_18 p K α β σ μ (m + 1) d k a E den num e u mon (Nat.succ_pos m) hk i).2.2.1 b
  have sumDef_264 : wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e f i =
      ∑ j, f.coeff (mon j) • wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (monomial (mon j) (1 : K)) i := by
    conv_lhs => rw [coeff_sum_eq_of_mvpoly_poly_lem_4 mon h_step_hyp_18768 hsurj hf]
    simp only [wittMvpolyPolyDef_72, map_sum, map_smul]
  rw [sumDef_264]
  simp only [mvpolyPolyDef_712, mvpolyPolyDef_1338, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← smul_add, ← smul_sub]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hrel j)
end card_eq_lem_300

section core_arithmetic_prop_lem_2590
variable {p : ℕ} {K : Type} [Field K] {n : ℕ}

theorem artin_galois_le_lem_3368 {ι κ φ : Type} {k : ℕ} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n) : null p K n k r τ γ U 1 ≤ IsSubmoduleAbsLePred p _ K τ (γ 0) := by
  show null p K n k r τ γ U (0 + 1) ≤ _
  rw [null, null, bot_sup_eq]
  exact inf_le_left.trans inf_le_right

variable {α β σ μ : Type} {d : ℕ}

theorem artin_galois_prop_lem_1854 (G : ℕ → ℕ) (j : ℕ) :
    norm_iff_lem (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) () =
      (∏ i, wittMvpolyPolyDef_44 (α := α) (β := β) (μ := μ) p K n 3 i) ^ G j := by
  simp [norm_iff_lem, wittMvpolyPolyDef_44]

variable [Fact p.Prime]

theorem artin_galois_prop_of_witt_mvpoly_lem_2 [Fintype μ] {k' a E : ℕ} {den : Fin d → MvPolynomial α (WittVector p K)}
    {num : Fin d → β → MvPolynomial α (WittVector p K)} {e : σ → α} {u : α} {mon : μ → σ →₀ ℕ}
    {τ : MvpolyPolyAbsStruct α β μ → ℝ} {γ : ℕ → ℝ} {G : ℕ → ℕ} {j : ℕ} {y : MatrixLinearNs166 K n (MvpolyPolyAbsStruct α β μ × Fin d)}
    (h1 : y ∈ IsSubmoduleAbsLePred p _ K 1 k') (h2 : y ∈ IsSubmoduleAbsLePred p _ K (fun q : MvpolyPolyAbsStruct α β μ × Fin d => τ q.1) (γ (j + 1)))
    (h3 : y ∈ (Submodule.span K {norm_iff_lem (α := α) (β := β) (μ := μ) (d := d) p K n G (j + 1) ()} ⊔
      submoduleAbsDef_20 p K n k' (wittMvpolyDef_6 p K n den num e u a E mon) ⊔ log_exp_le_of_norm_lem_12 p K n k' den num e u a E mon τ γ G (j + 1)) *
        IsSubmoduleAbsLePred p _ K 1 k') :
    y ∈ log_exp_le_of_norm_lem_12 p K n k' den num e u a E mon τ γ G (j + 1 + 1) := by
  unfold log_exp_le_of_norm_lem_12
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
    Submodule.mem_iInf _ |>.2 fun _ => h3⟩)
end core_arithmetic_prop_lem_2590

end ArtinGaloisFrobeniusNs

open ArtinGaloisFrobeniusNs in
theorem artin_galois_exists_lem_96 : IsWittSubspaceEqPred506 := by
  intro core_arithmetic_eq_lem_18102 primePrimeDef_18 d N n a' κ E c₁ hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (E * (N + 1) + a' * κ), fun G => ?_⟩
  obtain ⟨k, hk⟩ := core_arithmetic_eq_lem_18102 d a' (d * (E * (N + 1)) + κ + 1) (fun i => G i)
  refine ⟨k + c₁ + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u a mon h τ t s γ hden h_step_hyp_18768 hsurj hhom hτ hs hγ
    hstart b => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e0 : wittMvpolyDef_32 (β := β) p K (m + 1) den mon h a' E G b = 1 := by simp [wittMvpolyDef_32, prodWittMvpolyDef]
    have e1 : prodWittMvpolyDef (β := β) (μ := μ) p K (m + 1) den E *
        ∏ i, wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' = 1 := by simp [prodWittMvpolyDef]
    rw [e0]
    by_cases h_le_hyp_8336 : 0 ≤ γ 0
    · unfold log_exp_le_of_norm_lem_12
      rw [null, null, bot_sup_eq]
      refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨witt_subspace_mem_lem_580 (Nat.cast_nonneg _), witt_subspace_mem_lem_580 h_le_hyp_8336⟩,
        Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
      have hp : norm_iff_lem (α := α) (β := β) (μ := μ) (d := 0) p K (m + 1) G 0 () = 1 := by simp [norm_iff_lem]
      rw [hp]
      exact matrix_linear_mem_of_submodule_lem_104 (Nat.cast_nonneg _)
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
    · exfalso
      rw [e1] at hstart
      have hS : ∀ y ∈ log_exp_le_of_norm_lem_12 p K (m + 1) k' den num e u a E mon τ γ G 1 ⊔
          submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon), constantCoeff y = 0 := by
        intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy
        obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy₂
        have : IsEmpty (ConvexMeasureNs106 fun _ : (β ⊕ Bool ⊕ μ × μ) × Fin 0 => m + 1) := ⟨fun v => v.1.1.2.elim0⟩
        rw [coeff_eq_zero_lem_336 (Submodule.mem_inf.1 hP).1, map_zero, add_zero, constantCoeff_eq]
        exact coeff_eq_zero_lem_56 (lt_of_not_ge h_le_hyp_8336) (artin_galois_le_lem_3368 _ _ _ _ hy₁)
      have h1 : constantCoeff (1 : MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin 0)) = 0 :=
        Submodule.mul_induction_on hstart (fun y hy z _ => by rw [map_mul, hS y hy, zero_mul])
          (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      simp at h1
  · have ht : 0 ≤ t := (hτ (.inr (.inl 0))).1.trans (hτ _).2
    have schemes_curves_mem_lem_272 : 1 ≤ k' := by omega
    have matrix_linear_le_lem_796 : ∀ q : MvpolyPolyAbsStruct α β μ × Fin d,
        0 ≤ (1 : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) q ∧ (1 : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) q ≤ 1 := fun q => by simp
    have hc : (1 : ℝ) ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ d * (E * (N + 1)) + κ + 1)
    have h_submodule_mem_hyp_18 : ∀ q : MvpolyPolyAbsStruct α β μ × Fin d, 0 ≤ (1 : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) q ∧
        (1 : MvpolyPolyAbsStruct α β μ × Fin d → ℝ) q ≤ ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) :=
      fun q => ⟨(matrix_linear_le_lem_796 q).1, (matrix_linear_le_lem_796 q).2.trans hc⟩
    let g := prodWittMvpolyDef (β := β) (μ := μ) p K (m + 1) den E
    let hb : Fin d → MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d) :=
      fun i => wittMvpolyPolyDef_72 (β := β) (μ := μ) p K (m + 1) e (h i) i
    let ℓ : Fin d → MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d) :=
      fun i => mvpolyPolyDef_712 (β := β) p K (m + 1) mon (h i) (b i) i
    let tb : Fin d → MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d) :=
      fun i => IsPolynomialRingsExistsPred102 p _ K (X ((.inr (.inr (.inl (b i))) : MvpolyPolyAbsStruct α β μ), i))
    let IsFinrankHasSumSumExistsPred : Fin d → MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d) :=
      fun i => wittMvpolyPolyDef_44 (α := α) (β := β) (μ := μ) p K (m + 1) 3 i
    let vb : Fin d → MatrixLinearNs166 K (m + 1) (MvpolyPolyAbsStruct α β μ × Fin d) :=
      fun i => mvpolyPolyDef_1338 p K (m + 1) mon (h i) (b i) i
    have hg : g ∈ IsSubmoduleAbsLePred p _ K 1 ((d * (E * (N + 1)) + κ + 1 : ℕ) : ℝ) := by
      refine matrix_linear_le_lem_2256 ?_ (artin_galois_prop_of_witt_mvpoly_lem_12 1 zero_le_one matrix_linear_le_lem_796 den hden E)
      push_cast
      nlinarith [(Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
    have core_arithmetic_exists_lem_630 : ∀ j : Fin d, artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G (j + 1) ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
        artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G (j + 1) ∈ (Submodule.span K {(∏ i, IsFinrankHasSumSumExistsPred i) ^ G j} ⊔
          submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon) ⊔
            Submodule.span K {artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G j}) * IsSubmoduleAbsLePred p _ K 1 k :=
      hk p K _ (m + 1) (submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon)) g hb ℓ tb IsFinrankHasSumSumExistsPred vb hg
        fun i => ⟨matrix_linear_le_lem_2256 (by
            push_cast
            have : (0 : ℝ) ≤ d * (E * (N + 1)) := by positivity
            linarith)
            (artin_galois_prop_of_mvpoly_poly_lem_198 1 zero_le_one (fun q => (matrix_linear_le_lem_796 q).2) e (hhom i) i),
          sum_mem_lem_626 1 _ _ i fun _ => h_submodule_mem_hyp_18 _,
          witt_subspace_mem_lem_518 m 1 _ (h_submodule_mem_hyp_18 _).1 (h_submodule_mem_hyp_18 _).2,
          artin_galois_mem_lem_290 1 h_submodule_mem_hyp_18 3 i,
          sum_mem_lem_626 1 _ _ i fun _ => h_submodule_mem_hyp_18 _,
          artin_galois_prop_of_witt_mvpoly_lem primePrimeDef_18 schemes_curves_mem_lem_272 den num e u mon h_step_hyp_18768 hsurj (hhom i) (b i) i⟩
    have h_mem_hyp_1966 : ∀ j, j < d → artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G j ∈
        (log_exp_le_of_norm_lem_12 p K (m + 1) k' den num e u a E mon τ γ G (j + 1) ⊔
          submoduleAbsDef_20 p K (m + 1) k' (wittMvpolyDef_6 p K (m + 1) den num e u a E mon)) * IsSubmoduleAbsLePred p _ K 1 c₁ →
        artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G (j + 1) ∈ log_exp_le_of_norm_lem_12 p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j hj hx
      obtain ⟨h1, h2⟩ := core_arithmetic_exists_lem_630 ⟨j, hj⟩
      refine artin_galois_prop_of_witt_mvpoly_lem_2 (matrix_linear_le_lem_2256 (by exact_mod_cast (by omega : k ≤ k')) h1) ?_ ?_
      · have hF := sum_lt_lem (fun q : MvpolyPolyAbsStruct α β μ × Fin d => τ q.1) g hb ℓ IsFinrankHasSumSumExistsPred a' G (j + 1)
          (cg := d * (E * (t + t * N))) (ch := t * κ) (h_step_hyp_1892 := s) (mvpolyPolyDef_574 := τ (.inr (.inl 3)))
          (artin_galois_prop_of_witt_mvpoly_lem_12 _ ht (fun q => hτ q.1) den hden E)
          (fun i => artin_galois_prop_of_mvpoly_poly_lem_198 _ ht (fun q => (hτ q.1).2) e (hhom i) i)
          (fun i => sum_mem_lem_626 _ _ _ i fun j => ⟨(hτ _).1, hs (b i) j⟩)
          (fun i => witt_subspace_mem_lem_518 m _ _ (hτ _).1 le_rfl)
        refine matrix_linear_le_lem_2256 ?_ hF
        have hsum := sum_le_lem_764 (d := d) (j := j + 1) hj
          (fun i => ((a' : ℝ) + G i) * s + G i * ((d : ℝ) - 1) * τ (.inr (.inl 3))) (x := a' * (t * κ))
          (by positivity)
        have h_eq_hyp_5256 := hγ j hj
        have hc₀ : ((d * (E * (N + 1) + a' * κ) : ℕ) : ℝ) * t = d * (E * (t + t * N)) + d * (a' * (t * κ)) := by
          push_cast
          ring
        linarith
      · rw [artin_galois_prop_lem_1854]
        exact artin_galois_mem_of_submodule_lem_12 (by omega) h2 hx
    have core_arithmetic_eq_lem_7230 : ∀ j, j < d → artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G (j + 1) ∈
        log_exp_le_of_norm_lem_12 p K (m + 1) k' den num e u a E mon τ γ G (j + 1 + 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine h_mem_hyp_1966 0 hj ?_
        have e0 : artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G 0 = g * ∏ i, hb i ^ a' := by simp [artinGaloisDef_1370]
        rw [e0]
        exact hstart
      | succ j ih =>
        intro hj
        exact h_mem_hyp_1966 (j + 1) hj (matrix_linear_mem_of_submodule_lem_104 (Nat.cast_nonneg _) (Submodule.mem_sup_left (ih (by omega))))
    have hlast : artinGaloisDef_1370 g hb ℓ IsFinrankHasSumSumExistsPred a' G d = wittMvpolyDef_32 (β := β) p K (m + 1) den mon h a' E G b := by
      unfold artinGaloisDef_1370 wittMvpolyDef_32
      exact congrArg (fun x => g * x) (Finset.prod_congr rfl fun i _ => ite_eq_left_of_eq_true _ _ (eq_true i.isLt))
    have := core_arithmetic_eq_lem_7230 (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, hlast] at this
    exact this

end Arithmetic2.Variants.WittSubspaceNs612.ArtinGaloisNs2402
