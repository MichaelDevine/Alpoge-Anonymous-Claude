module
public import Proofs.WittSubspace.WittSubspaceNs1056Prime202
public import Proofs.WittSubspace.LocWeightsWittCoeffLe

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs864

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem witt_subspace_mem_lem_394 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) : Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem supp_coeff_sum_mem_lem_50 (c : K) : (C c : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  classical
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : ConvexMeasureNs106 dep => ω v.1.1 * val_iff_lem_160 p v)).le
  · exact absurd rfl ha

theorem sum_prod_mem_lem_72 {σ : Type} (s : Finset σ) (f : σ → CoreArithmeticNs16 K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ IsSubmoduleAbsLePred p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ IsSubmoduleAbsLePred p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supp_coeff_sum_mem_lem_50 (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s core_arithmetic_eq_lem_15176 ih =>
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Finset.sum_insert core_arithmetic_eq_lem_15176]
    exact witt_subspace_mem_lem_190 (abs_mem_lem_232 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem witt_subspace_mem_of_mvpoly_poly_lem_32 {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → CoreArithmeticNs16 K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ IsSubmoduleAbsLePred p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (witt_subspace_mem_lem_394 (hP a ha) (sum_prod_mem_lem_72 _ _ _ _ fun v core_arithmetic_eq_lem_15176 => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, core_arithmetic_eq_lem_15176⟩

theorem supp_sum_mem_lem_52 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem witt_coeff_mem_of_mvpoly_lem_2 (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (CoreArithmeticNs16 K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  refine witt_subspace_mem_of_mvpoly_poly_lem_32 φ _ _ γ (fun v core_arithmetic_eq_lem_15176 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ core_arithmetic_eq_lem_15176)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem supp_sum_eq_zero_lem_6 (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204 p δ ε) a : ℝ) := by
  rw [supp_sum_mem_lem_52]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204]
  push_cast
  ring

theorem witt_weighted_homog_prop_lem_2 (n : ℕ) :
    IsWeightedHomogeneous (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204 p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.weighted_homog_prop_of_mvpoly_poly_lem_18 p (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.poly_weighted_homog_eq_lem p 1 1 0 n
    have h1 := Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.poly_weighted_homog_eq_lem p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem supp_sum_eq_zero_lem_2 (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204 p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := supp_sum_eq_zero_lem_6 (p := p) 1 1 a
  rw [h] at e
  calc ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m)
      ≤ ∑ v ∈ a.support, (a v : ℝ) * (max lam mu / p ^ m *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2)) := by
        refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hq : (0 : ℝ) ≤ (p : ℝ) ^ v.2 / (p : ℝ) ^ m := by positivity
        rw [ite_self, Nat.cast_one, one_mul, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
        split_ifs
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq
    _ = max lam mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = max lam mu * p ^ j / p ^ m := by
        rw [e]
        push_cast
        ring

theorem coeff_mem_of_witt_lem_26 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (CoreArithmeticNs16 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine witt_coeff_mem_of_mvpoly_lem_2 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := supp_sum_eq_zero_lem_6 (p := p) 1 0 a
  have e1 := supp_sum_eq_zero_lem_6 (p := p) 0 1 a
  rw [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem coeff_mem_of_witt_lem_22 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (CoreArithmeticNs16 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact witt_coeff_mem_of_mvpoly_lem_2 m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    supp_sum_eq_zero_lem_2 m j a (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem_4 p 1 j (mem_support_iff.1 ha)) lam mu

theorem coeff_mem_of_witt_lem_44 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (CoreArithmeticNs16 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact witt_coeff_mem_of_mvpoly_lem_2 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    supp_sum_eq_zero_lem_2 m j a (witt_weighted_homog_prop_lem_2 j (mem_support_iff.1 ha)) lam mu

theorem witt_teichmuller_coeff_mem_lem_2 (m : ℕ) (c : CoreArithmeticNs16 K dep) (lam : ℝ) (hc : c ∈ IsSubmoduleAbsLePred p dep K ω (lam / p ^ m)) (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem witt_coeff_mem_lem (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) c).coeff j ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact supp_coeff_sum_mem_lem_50 _

theorem supp_coeff_le_lem_12 (v : ConvexMeasureNs106 dep) : (X v : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω (ω v.1.1 * val_iff_lem_160 p v) := by
  classical
  refine supp_iff_lem_50.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [deg_ne_lem, Finsupp.weight_apply]

theorem coeff_mem_lem_132 (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (threeSiteGhzOrWittVar p dep K l).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (threeSiteGhzOrWittVar p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : CoreArithmeticNs16 K dep) := by
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine witt_subspace_mem_lem_394 (le_of_eq ?_) (supp_coeff_le_lem_12 _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end WittSubspaceNs864

open WittSubspaceNs864 in
theorem witt_subspace_eq_lem_1310 : WittSubspaceNs864 := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨coeff_mem_of_witt_lem_26 m j hj x y lam mu hx hy, coeff_mem_of_witt_lem_22 m j hj x y lam mu hx hy,
        coeff_mem_of_witt_lem_44 m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => witt_teichmuller_coeff_mem_lem_2 m c lam hc j,
    fun c j => witt_coeff_mem_lem c j,
    fun l hl j hj => coeff_mem_lem_132 m l hl j hj⟩

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
