import Proofs.WittSubspace.WittSubspaceNs1056MatrixLinear134
import Proofs.WittSubspace.LocWeightsWeightedHomogMvpoly

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs864

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem witt_subspace_mem_lem_394 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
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
    (h : ∀ v ∈ s, f v ∈ IsSubmoduleAbsLePred p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ IsSubmoduleAbsLePred p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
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
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (CoreArithmeticNs16 K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ IsSubmoduleAbsLePred p dep K ω γ := by
  refine witt_subspace_mem_of_mvpoly_poly_lem_32 φ _ _ γ (fun v core_arithmetic_eq_lem_15176 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ core_arithmetic_eq_lem_15176)).2)).trans hj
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
    IsWeightedHomogeneous (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204 p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.weighted_homog_prop_of_mvpoly_poly_lem_18 p
      (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.matrixDef_204 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.poly_weighted_homog_eq_lem p 1 1 0 n
    have h1 := Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.poly_weighted_homog_eq_lem p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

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
  refine witt_coeff_mem_of_mvpoly_lem_2 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := supp_sum_eq_zero_lem_6 (p := p) 1 0 a
  have e1 := supp_sum_eq_zero_lem_6 (p := p) 0 1 a
  rw [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) *
          (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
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
    supp_sum_eq_zero_lem_2 m j a (Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities.Loc.witt_weighted_homog_prop_lem_4 p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem coeff_mem_of_witt_lem_44 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (CoreArithmeticNs16 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ IsSubmoduleAbsLePred p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ IsSubmoduleAbsLePred p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact witt_coeff_mem_of_mvpoly_lem_2 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    supp_sum_eq_zero_lem_2 m j a (witt_weighted_homog_prop_lem_2 j (mem_support_iff.1 ha)) lam mu

theorem witt_teichmuller_coeff_mem_lem_2 (m : ℕ) (c : CoreArithmeticNs16 K dep) (lam : ℝ) (hc : c ∈ IsSubmoduleAbsLePred p dep K ω (lam / p ^ m))
    (j : ℕ) :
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

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs82

namespace WittSubspaceNs572

section schemesCurvesDef_280
variable {σ K : Type} [CommRing K]

def mvpolyPolyDef_212 (w : σ → ℕ) : WittJetPolynomials.FilteredRingGrading (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end schemesCurvesDef_280

theorem witt_subspace_mem_lem_608 {S : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem prod_mem_lem_252 {S τ : Type} [CommRing S] (Φ : WittJetPolynomials.FilteredRingGrading S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_hyp_6540 : κ → ℕ} {K : Type} [CommRing K]

theorem witt_subspace_mem_lem_580 (ω : ι → ℝ) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem witt_subspace_mem_lem_394 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem sum_prod_mem_lem_142 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → CoreArithmeticNs16 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ IsSubmoduleAbsLePred p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ IsSubmoduleAbsLePred p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_580 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact witt_subspace_mem_lem_190 (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem supp_sum_mem_lem_62 {m : ℕ} (h_lin_indep_not_hyp : ∀ l, dep l = m + 1) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [val_iff_lem_160, h_lin_indep_not_hyp, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem witt_subspace_mem_of_coeff_lem_14 {m : ℕ} (h_lin_indep_not_hyp : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540))
    (hx : ∀ v : ConvexMeasureNs106 dep, (x v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : CombinatoricsGraphNs4 dep) : ev K dep x (monomial a 1) ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (Λ * deg_ne_lem p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, supp_sum_mem_lem_62 h_lin_indep_not_hyp, Finset.mul_sum]
  refine sum_prod_mem_lem_142 _ _ _ fun v _ => ?_
  convert abs_mem_lem_232 (hx v) (a v) using 2
  ring

theorem witt_subspace_mem_of_coeff_lem_10 {m : ℕ} (h_lin_indep_not_hyp : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 K h_step_hyp_6540))
    (hx : ∀ v : ConvexMeasureNs106 dep, (x v.1.1).coeff v.1.2 ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) : ev K dep x Q ∈ IsSubmoduleAbsLePred p h_step_hyp_6540 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (witt_subspace_mem_lem_394 (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (witt_subspace_mem_of_coeff_lem_14 h_lin_indep_not_hyp x hx a))

end degrees

section mvpolyPolyDef_1390
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev WittSubspaceStruct224 : Type := ConvexMeasureNs106 (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def suppMvpolyPolyDef : WittSubspaceStruct224 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def wittMvpolyPolyDef_62 : WittSubspaceStruct224 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def IsWittMvpolyPolyLtPred6 (j₀ : Fin 5) : WittVector p (MvPolynomial (WittSubspaceStruct224 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def IsWittMvpolyPolyLtPred14 : WittVector p (MvPolynomial (WittSubspaceStruct224 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def wittMvpolyPolyDef_4 (c' : WittVector p K) (j₀ : Fin 5) : ArtinGaloisNs1088 p (Fin 2) (MvPolynomial (WittSubspaceStruct224 m) K) :=
  ![0, WittVector.map C c' * IsWittMvpolyPolyLtPred6 p K m j₀ * IsWittMvpolyPolyLtPred14 p K m]

def mvpolyPolyDef_276 (r : ℕ) (ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K))
    (w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))) :
    MvPolynomial (WittSubspaceStruct224 m) K →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_134 r m) :=
  aeval (Sum.elim (fun v => (matrixLinearDef_780 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem supp_mem_lem_94 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvpolyPolyDef_212 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem supp_mem_lem_44 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvpolyPolyDef_212 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

theorem witt_subspace_prop_of_witt_lem_34 {w : WittSubspaceStruct224 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (h_eq_hyp_4600 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 w) 1 m (wittMvpolyPolyDef_4 p K m c' j₀ l) := by
  have hc : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact supp_mem_lem_94 w _
  have hr : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w) a m (IsWittMvpolyPolyLtPred6 p K m j₀) := fun j hj => by
    simp only [IsWittMvpolyPolyLtPred6, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact supp_mem_lem_44 w _
  have hw : WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w) b m (IsWittMvpolyPolyLtPred14 p K m) := fun j hj => by
    simp only [IsWittMvpolyPolyLtPred14, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_eq_hyp_4600 j]
    exact supp_mem_lem_44 w _
  fin_cases l
  · exact WittJetPolynomials.LinearRecurrenceNs54.mvpoly_poly_eq_lem_20
  · exact ((hc.mul hr).mul hw).core_arithmetic_eq_lem_216 (by rw [zero_add, hab])

end mvpolyPolyDef_1390

section mvpolyPolyDef_276
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)}
  {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem supp_sum_mem_lem_54 {w' : WittSubspaceStruct224 m → ℕ}
    (h_eq_hyp_534 : ∀ l, WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w') 1 m (wittMvpolyPolyDef_4 p K m c' j₀ l))
    (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) :
    ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1) ∈
      (mvpolyPolyDef_212 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_lem_252 _ _ _ _ fun v _ => witt_subspace_mem_lem_608 _ (h_eq_hyp_534 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem matrix_linear_eq_of_prime_lem_70 {w' : WittSubspaceStruct224 m → ℕ} (h_eq_hyp_534 : ∀ l,
    WittJetPolynomials.LinearRecurrenceNs54 (mvpolyPolyDef_212 (K := K) w') 1 m (wittMvpolyPolyDef_4 p K m c' j₀ l))
    (I : CombinatoricsGraphNs4 (primeDef_54 2 (m + 1))) {d : WittSubspaceStruct224 m →₀ ℕ}
    (hd : d ∈ (ev K (primeDef_54 2 (m + 1)) (wittMvpolyPolyDef_4 p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = deg_ne_lem p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (supp_sum_mem_lem_54 h_eq_hyp_534 I d hd)
  push_cast at h
  rw [h, supp_sum_mem_lem_62 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end mvpolyPolyDef_276

section sum_eq_lem_2612
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (CoreArithmeticNs2806 r) (WittVector p K)}
  {w : WittVector p (CoreArithmeticNs16 K (matrixLinearDef_134 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def coeffProdDef (d : WittSubspaceStruct224 m →₀ ℕ) : CombinatoricsGraphNs4 (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem witt_subspace_eq_lem_1150 (d : WittSubspaceStruct224 m →₀ ℕ) :
    deg_ne_lem p 1 (coeffProdDef d) = (Finsupp.weight (suppMvpolyPolyDef p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [supp_sum_mem_lem_62 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ core_arithmetic_eq_lem_15176 => by rw [Finsupp.notMem_support_iff.1 core_arithmetic_eq_lem_15176, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [coeffProdDef, suppMvpolyPolyDef, Finset.sum_div, mul_div_assoc]

end sum_eq_lem_2612

end WittSubspaceNs572

end Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056

end

end
