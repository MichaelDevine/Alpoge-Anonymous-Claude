import Proofs.WittVector.WittMvpolySubmodule99
import Proofs.WittVector.WittMvpolyPoly86

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs4905

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem aux_sym_6652 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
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
    (h : ∀ v ∈ s, f v ∈ submoduleDef_45 p dep K ω (c v)) : ∏ v ∈ s,
        f v ^ e v ∈ submoduleDef_45 p dep K ω (∑ v ∈ s, (e v : ℝ) * c v) := by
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
    (hφ : φ.vars ⊆ Finset.univ ×ˢ Finset.range (j + 1)) (x y : WittVector p (AuxStruct4 K dep))
    (lam mu γ : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDef_45 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDef_45 p dep K ω (mu * p ^ i / p ^ m))
    (hγ : ∀ a ∈ φ.support,
      ∑ v ∈ a.support, (a v : ℝ) * ((if v.1 = 0 then lam else mu) * p ^ v.2 / p ^ m) ≤ γ) :
    WittVector.peval φ ![x.coeff, y.coeff] ∈ submoduleDef_45 p dep K ω γ := by
  refine aeval_mem_lem_6 φ _ _ γ (fun v aux_sym_6589 => ?_) hγ
  obtain ⟨b, i⟩ := v
  have hi : i ≤ m := (Nat.lt_succ_iff.1 (Finset.mem_range.1
      (Finset.mem_product.1 (hφ aux_sym_6589)).2)).trans hj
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
    IsWeightedHomogeneous (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299 p 1 1) (WittVector.wittSub p n)
        (1 * p ^ n) := by
  refine aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.of_witt_mvpoly_lem_4 p
      (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.aux_sym_2299 p 1 1) 1
    (WittVector.wittSub p)
    (fun n => rename (Prod.mk 0) (wittPolynomial p ℤ n) - rename (Prod.mk 1) (wittPolynomial p ℤ n))
    (fun n => ?_) (fun n => ?_) n
  · change bind₁ (wittStructureInt p (X 0 - X 1)) (wittPolynomial p ℤ n) = _
    rw [wittStructureInt_prop, map_sub, bind₁_X_right, bind₁_X_right]
  · have h0 := aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_43 p 1 1 0 n
    have h1 := aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_43 p 1 1 1 n
    rw [ite_self] at h0 h1
    exact (mem_weightedHomogeneousSubmodule ℤ _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h0)
          ((mem_weightedHomogeneousSubmodule ℤ _ _ _).2 h1))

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
  refine witt_coeff_mem_of_mvpoly_lem_3 m j hj _ (WittVector.wittMul_vars p j) x y lam mu _ hx hy fun a ha =>
      le_of_eq ?_
  have e0 := finsupp_sum_eq_zero_lem (p := p) 1 0 a
  have e1 := finsupp_sum_eq_zero_lem (p := p) 0 1 a
  rw [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_29 p 1 0 j (mem_support_iff.1 ha)] at e0
  rw [aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_29 p 0 1 j (mem_support_iff.1 ha)] at e1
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

theorem coeff_mem_of_witt_lem_10 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (AuxStruct4 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDef_45 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDef_45 p dep K ω (mu * p ^ i / p ^ m)) :
    (x + y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.add_coeff]
  exact witt_coeff_mem_of_mvpoly_lem_3 m j hj _ (WittVector.wittAdd_vars p j) x y lam mu _ hx hy fun a ha =>
    sum_eq_zero_of_finsupp_lem m j a (aux_sym_5167.aux_sym_10678.AuxNs3439.Loc.witt_lem_51 p 1 j
        (mem_support_iff.1 ha)) lam mu

theorem coeff_mem_of_witt_lem_19 (m j : ℕ) (hj : j ≤ m) (x y : WittVector p (AuxStruct4 K dep)) (lam mu : ℝ)
    (hx : ∀ i ≤ m, x.coeff i ∈ submoduleDef_45 p dep K ω (lam * p ^ i / p ^ m))
    (hy : ∀ i ≤ m, y.coeff i ∈ submoduleDef_45 p dep K ω (mu * p ^ i / p ^ m)) :
    (x - y).coeff j ∈ submoduleDef_45 p dep K ω (max lam mu * p ^ j / p ^ m) := by
  rw [WittVector.sub_coeff]
  exact witt_coeff_mem_of_mvpoly_lem_3 m j hj _ (WittVector.wittSub_vars p j) x y lam mu _ hx hy fun a ha =>
    sum_eq_zero_of_finsupp_lem m j a (witt_lem_42 j (mem_support_iff.1 ha)) lam mu

theorem witt_coeff_mem_lem_3 (m : ℕ) (c : AuxStruct4 K dep) (lam : ℝ) (hc : c ∈ submoduleDef_45 p dep K ω (lam / p ^ m))
    (j : ℕ) :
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

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

namespace AuxNs3459

section aux_sym_3532
variable {σ K : Type} [CommRing K]

def mvpolyFinsetFinsuppDef_2 (w : σ → ℕ) : aux_sym_6310.aux_sym_6440 (MvPolynomial σ K) where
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

end aux_sym_3532

theorem aux_mem_lem_2561 {S : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha

theorem prod_mem_of_finset_lem_19 {S τ : Type} [CommRing S] (Φ : aux_sym_6310.aux_sym_6440 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {h_step_5712 : κ → ℕ} {K : Type} [CommRing K]

theorem aux_mem_lem_2416 (ω : ι → ℝ) : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ (0 : ℝ)
  simp

theorem aux_sym_6652 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : AuxStruct4 K dep} (h : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem sum_prod_mem_of_finset_lem_32 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → AuxStruct4 K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ submoduleDef_45 p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ submoduleDef_45 p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_2416 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact aux_sym_3570 (h t (Finset.mem_insert_self t s))
        (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem sum_eq_lem_934 {m : ℕ} (h_step_32633 : ∀ l, dep l = m + 1) (a : aux_sym_87 dep) :
    aux_sym_377 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aux_sym_3308, h_step_32633, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]

theorem aux_mem_lem_1575 {m : ℕ} (h_step_32633 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ}
    (x : aux_sym_3628 p ι (AuxStruct4 K h_step_5712))
    (hx : ∀ v : aux_sym_384 dep, (x v.1.1).coeff v.1.2 ∈ submoduleDef_45 p h_step_5712 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : aux_sym_87 dep) : ev K dep x (monomial a 1) ∈ submoduleDef_45 p h_step_5712 K ω' (Λ * aux_sym_377 p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, sum_eq_lem_934 h_step_32633, Finset.mul_sum]
  refine sum_prod_mem_of_finset_lem_32 _ _ _ fun v _ => ?_
  convert aux_mem_lem_1507 (hx v) (a v) using 2
  ring

theorem aux_mem_lem_1242 {m : ℕ} (h_step_32633 : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ)
    (x : aux_sym_3628 p ι (AuxStruct4 K h_step_5712))
    (hx : ∀ v : aux_sym_384 dep, (x v.1.1).coeff v.1.2 ∈ submoduleDef_45 p h_step_5712 K ω'
        (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 γ) : ev K dep x Q ∈ submoduleDef_45 p h_step_5712 K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (aux_sym_6652 (mul_le_mul_of_nonneg_left (hQ ha) hΛ)
      (aux_mem_lem_1575 h_step_32633 x hx a))

end degrees

section aux_sym_10631
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev auxDef_9348 : Type := aux_sym_384 (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def auxDef_7055 : auxDef_9348 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def auxDef_10065 : auxDef_9348 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def wittMvpolyDef_4 (j₀ : Fin 5) : WittVector p (MvPolynomial (auxDef_9348 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def wittMvpolyDef_9 : WittVector p (MvPolynomial (auxDef_9348 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def wittMvpolyDef (c' : WittVector p K) (j₀ : Fin 5) : aux_sym_3628 p (Fin 2) (MvPolynomial (auxDef_9348 m) K) :=
  ![0, WittVector.map C c' * wittMvpolyDef_4 p K m j₀ * wittMvpolyDef_9 p K m]

def aux_sym_2069 (r : ℕ) (ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K))
    (w : WittVector p (AuxStruct4 K (auxDef_994 r m))) :
    MvPolynomial (auxDef_9348 m) K →ₐ[K] AuxStruct4 K (auxDef_994 r m) :=
  aeval (Sum.elim (fun v => (auxDef_7047 p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem aux_mem_lem_2716 {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (mvpolyFinsetFinsuppDef_2 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem aux_mem_lem_1288 {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (mvpolyFinsetFinsuppDef_2 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul,
      one_mul]

theorem of_witt_lem_21 {w : auxDef_9348 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) =
        a * (p : ℤ) ^ j)
    (h_step_26664 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) :
        aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 w) 1 m (wittMvpolyDef p K m c' j₀ l) := by
  have hc : aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact aux_mem_lem_2716 w _
  have hr : aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w) a m (wittMvpolyDef_4 p K m j₀) := fun j hj => by
    simp only [wittMvpolyDef_4, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact aux_mem_lem_1288 w _
  have hw : aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w) b m (wittMvpolyDef_9 p K m) := fun j hj => by
    simp only [wittMvpolyDef_9, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← h_step_26664 j]
    exact aux_mem_lem_1288 w _
  fin_cases l
  · exact aux_sym_6310.aux_sym_3264.aux_sym_256
  · exact ((hc.mul hr).mul hw).aux_lem_439 (by rw [zero_add, hab])

end aux_sym_10631

section aux_sym_2069
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)}
  {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem sum_mem_lem_41 {w' : auxDef_9348 m → ℕ}
    (h_step_3314 : ∀ l, aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w') 1 m (wittMvpolyDef p K m c' j₀ l))
    (I : aux_sym_87 (auxDef_2553 2 (m + 1))) :
    ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1) ∈
      (mvpolyFinsetFinsuppDef_2 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_of_finset_lem_19 _ _ _ _ fun v _ => aux_mem_lem_2561 _ (h_step_3314 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem aux_eq_lem_12504 {w' : auxDef_9348 m → ℕ} (h_step_3314 : ∀ l,
    aux_sym_6310.aux_sym_3264 (mvpolyFinsetFinsuppDef_2 (K := K) w') 1 m (wittMvpolyDef p K m c' j₀ l))
    (I : aux_sym_87 (auxDef_2553 2 (m + 1))) {d : auxDef_9348 m →₀ ℕ}
    (hd : d ∈ (ev K (auxDef_2553 2 (m + 1)) (wittMvpolyDef p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = aux_sym_377 p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_mem_lem_41 h_step_3314 I d hd)
  push_cast at h
  rw [h, sum_eq_lem_934 (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end aux_sym_2069

section aux_sym_10853
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (AuxNs4792 r) (WittVector p K)}
  {w : WittVector p (AuxStruct4 K (auxDef_994 r m))} {c' : WittVector p K} {j₀ : Fin 5}

def finsuppDef_31 (d : auxDef_9348 m →₀ ℕ) : aux_sym_87 (fun _ : Fin 5 => m + 1) :=
  Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem finsupp_eq_lem_55 (d : auxDef_9348 m →₀ ℕ) :
    aux_sym_377 p 1 (finsuppDef_31 d) = (Finsupp.weight (auxDef_7055 p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [sum_eq_lem_934 (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ aux_sym_6589 => by rw [Finsupp.notMem_support_iff.1 aux_sym_6589, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [finsuppDef_31, auxDef_7055, Finset.sum_div, mul_div_assoc]

end aux_sym_10853

end AuxNs3459

end aux_sym_5167.AuxNs477.aux_sym_9507

end

end
