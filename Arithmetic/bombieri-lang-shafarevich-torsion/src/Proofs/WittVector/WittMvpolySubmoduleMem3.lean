module
public import Proofs.WittVector.WittMvpolyRingHom16
public import Proofs.WittVector.WittMvpolyPolyLe3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs4905

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem aux_sym_6652 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem aux_mem_lem_2473 (c : K) : (C c : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : aux_sym_384 dep => ω v.1.1 * aux_sym_3308 p v)).le
  · exact absurd rfl ha

theorem sum_prod_mem_of_finset_lem_17 {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (e : σ → ℕ) (c : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ submoduleDef_45 p dep K ω (c v)) : ∏ v ∈ s, f v ^ e v ∈ submoduleDef_45 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2473 (p := p) (dep := dep) (ω := ω) (1 : K)
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact aux_sym_3570 (aux_mem_lem_1507 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem aeval_mem_lem_6 {σ : Type} (P : MvPolynomial σ ℤ) (f : σ → AuxStruct4 K dep) (c : σ → ℝ) (γ : ℝ)
    (hf : ∀ v ∈ P.vars, f v ∈ submoduleDef_45 p dep K ω (c v))
    (hP : ∀ a ∈ P.support, ∑ v ∈ a.support, (a v : ℝ) * c v ≤ γ) : aeval f P ∈ submoduleDef_45 p dep K ω γ := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem (aux_sym_6652 (hP a ha) (sum_prod_mem_of_finset_lem_17 _ _ _ _ fun v aux_sym_6589 => hf v ?_)) _
  exact (mem_vars_iff_mem_support v).2 ⟨a, ha, aux_sym_6589⟩

theorem finsupp_eq_lem_164 {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    (Finsupp.weight w a : ℝ) = ∑ v ∈ a.support, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  push_cast
  simp [smul_eq_mul]

theorem witt_coeff_mem_of_mvpoly_lem_3 (m j : ℕ) (hj : j ≤ m) (φ : MvPolynomial (Fin 2 × ℕ) ℤ)
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (AuxStruct4 K dep)) (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDef_45 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDef_45 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ submoduleDef_45 p dep K ω γ := by
  refine aeval_mem_lem_6 φ _ _ γ (fun v aux_sym_6589 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (hφ aux_sym_6589)).2)).trans hj
  fin_cases b
  · simpa using hx i hi
  · simpa using hy i hi

omit [Fact p.Prime] in
theorem finsupp_sum_eq_zero_lem (δ ε : ℕ) (a : Fin 2 × ℕ →₀ ℕ) :
    ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then δ else ε : ℕ) : ℝ) * (p : ℝ) ^ v.2) =
      (Finsupp.weight (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299 p δ ε) a : ℝ) := by
  rw [finsupp_eq_lem_164]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299]
  push_cast
  ring

theorem witt_lem_42 (n : ℕ) :
    IsWeightedHomogeneous (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299 p 1 1) (WittVector.wittSub p n) (1 * p ^ n) := by
  refine aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.of_witt_mvpoly_lem_4 p (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_43 p 1 1 0 n
    have h1 := aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_43 p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0) ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

omit [Fact p.Prime] in
theorem sum_eq_zero_of_finsupp_lem (m j : ℕ) (a : Fin 2 × ℕ →₀ ℕ)
    (h : Finsupp.weight (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299 p 1 1) a = 1 * p ^ j) (lam mu : ℝ) :
    ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤
      max lam mu * p ^ j / p ^ m := by
  have e := finsupp_sum_eq_zero_lem (p := p) 1 1 a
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

theorem coeff_mem_lem_36 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (AuxStruct4 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDef_45 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDef_45 p dep K ω (mu * p ^ i / p ^ m)) :
    (x * y).coeff j ∈ submoduleDef_45 p dep K ω ((lam + mu) * p ^ j / p ^ m) := by
  rw [WittVector.mul_coeff]
  refine witt_coeff_mem_of_mvpoly_lem_3 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha => le_of_eq ?_
  have e0 := finsupp_sum_eq_zero_lem (p := p) 1 0 a
  have e1 := finsupp_sum_eq_zero_lem (p := p) 0 1 a
  rw [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_29 p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_29 p 0 1 j (mem_support_iff.1 ha)] at e1
  have hsplit : ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) =
      lam / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 1 else 0 : ℕ) : ℝ) * (p : ℝ) ^ v.2) +
      mu / p ^ m * ∑ v ∈ a.support, (a v : ℝ) * (((if v.1 = 0 then 0 else 1 : ℕ) : ℝ) * (p : ℝ) ^ v.2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, e0, e1]
  push_cast
  ring

theorem coeff_mem_of_witt_lem_10 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (AuxStruct4 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDef_45 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDef_45 p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact witt_coeff_mem_of_mvpoly_lem_3 m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    sum_eq_zero_of_finsupp_lem m j a (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_51 p 1 j (mem_support_iff.1 ha)) lam mu

theorem coeff_mem_of_witt_lem_19 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (AuxStruct4 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDef_45 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDef_45 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact witt_coeff_mem_of_mvpoly_lem_3 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    sum_eq_zero_of_finsupp_lem m j a (witt_lem_42 j (mem_support_iff.1 ha)) lam mu

theorem witt_coeff_mem_lem_3 (m : ℕ) (c : AuxStruct4 K dep) (lam : ℝ) (hc : c ∈ submoduleDef_45 p dep K ω (lam / p ^ m)) (j : ℕ) :
    (WittVector.teichmuller p c).coeff j ∈ submoduleDef_45 p dep K ω (lam * p ^ j / p ^ m) := by
  cases j with
  | zero => simpa using hc
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos p c (j + 1) (Nat.succ_pos j)]
    exact Submodule.zero_mem _

theorem witt_ring_hom_mem_lem (c : WittVector p K) (j : ℕ) :
    (WittVector.map (C : K →+* AuxStruct4 K dep) c).coeff j ∈ submoduleDef_45 p dep K ω 0 := by
  rw [WittVector.map_coeff]
  exact aux_mem_lem_2473 _

theorem aux_mem_lem_2330 (v : aux_sym_384 dep) : (X v : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω (ω v.1.1 * aux_sym_3308 p v) := by
  classical
  refine aux_sym_6919.2 fun a ha => le_of_eq ?_
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  swap
  · exact absurd rfl ha
  subst h
  simp [aux_sym_377, Finsupp.weight_apply]

theorem coeff_mem_lem_38 (m : ℕ) (l : ι) (hl : dep l = m + 1) (j : ℕ) (hj : j ≤ m) :
    (aux_sym_3790 p dep K l).coeff j ∈ submoduleDef_45 p dep K ω (ω l * p ^ j / p ^ m) := by
  have hjl : j < dep l := by omega
  have hcoeff : (aux_sym_3790 p dep K l).coeff j = (X ⟨(l, j), hjl⟩ : AuxStruct4 K dep) := by
    simp only [aux_sym_3790, WittVector.coeff_mk, hjl, ↓reduceDIte]
  rw [hcoeff]
  refine aux_sym_6652 (le_of_eq ?_) (aux_mem_lem_2330 _)
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  change ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l) = _
  rw [hl, pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]

end AuxNs4905

open AuxNs4905 in
theorem aux_lem_12556 : AuxNs4905 := by
  intro p _ K _ ι dep m ω _
  exact ⟨fun x y lam mu _ _ hx hy j hj =>
      ⟨coeff_mem_lem_36 m j hj x y lam mu hx hy, coeff_mem_of_witt_lem_10 m j hj x y lam mu hx hy,
        coeff_mem_of_witt_lem_19 m j hj x y lam mu hx hy⟩,
    fun c lam _ hc j _ => witt_coeff_mem_lem_3 m c lam hc j,
    fun c j => witt_ring_hom_mem_lem c j,
    fun l hl j hj => coeff_mem_lem_38 m l hl j hj⟩

end aux_sym_5167.AuxNs477.aux_sym_9507
