module
public import Foundations.WittVector.WittMvpolyPoly7
public import Foundations.MvPolynomial.MvpolyPolyEnnrealLe4
public import Foundations.MvPolynomial.MvpolyPolySubmoduleLe2

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

namespace WittMvpolyNs27

def aux_sym_5190 (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def aux_sym_240 {n m : ℕ} (a : aux_sym_87 n m) : V n →₀ ℕ :=
  Finsupp.embDomain (aux_sym_5190 n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem aux_injective_lem_249 : Function.Injective (aux_sym_240 (n := n) (m := m)) := by
  exact (Finsupp.embDomain_injective _).comp Finsupp.equivFunOnFinite.symm.injective
theorem aux_eq_lem_552 (a : aux_sym_87 n m) (v : Fin n × Fin (m + 1)) : aux_sym_240 a (v.1, v.2.val) = a v := by
  change Finsupp.embDomain (aux_sym_5190 n m) (Finsupp.equivFunOnFinite.symm a) (aux_sym_5190 n m v) = a v
  rw [Finsupp.embDomain_apply_self]
  simp
theorem finsupp_eq_lem_157 (w : V n → ℕ) (a : aux_sym_87 n m) : Finsupp.weight w (aux_sym_240 a) = a.wt w := by
  rw [Finsupp.weight_apply, aux_sym_240, Finsupp.sum_embDomain,
    Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [aux_sym_87.wt, aux_sym_5190, smul_eq_mul]
  rfl
theorem aux_lem_17536 {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : aux_sym_87 n m, aux_sym_240 a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact aux_eq_lem_552 _ (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · have hr : ((i, j) : V n) ∉ Set.range (aux_sym_5190 n m) := by
      rintro ⟨v, aux_sym_6589⟩
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd aux_sym_6589
      have := v.2.isLt
      omega
    rw [aux_sym_240, Finsupp.embDomain_of_notMem_range _ _ _ hr]
    by_contra h
    exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
theorem eq_of_mvpoly_lem_88 {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : aux_sym_87 n m, aux_sym_240 a = d := by
  refine aux_lem_17536 fun v aux_sym_6589 => ?_
  exact (mem_supported.1 hQ) (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, aux_sym_6589⟩))
theorem aux_eq_lem_11559 (a : aux_sym_87 n m) (i : Fin n) : a.wt (aux_sym_6643 i) = a (i, 0) := by
  unfold aux_sym_87.wt
  rw [Finset.sum_eq_single (i, 0)]
  · simp [aux_sym_6643]
  · intro v _ aux_sym_6589
    have aux_sym_8036 : ((v.1, v.2.val) : V n) ≠ (i, 0) := fun h => aux_sym_6589 (by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext (by simpa using h.2)))
    simp only [aux_sym_6643, if_neg aux_sym_8036, mul_zero]
  · simp
theorem sum_eq_lem_634 (p : ℕ) (a : aux_sym_87 n m) : a.wt (auxDef_11020 p) = ∑ i, a.wt (aux_sym_6729 p i) := by
  simp only [aux_sym_87.wt, auxDef_11020, aux_sym_6729]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [mul_ite]
theorem aux_lem_14075 {k : Type*} [CommRing k] (w : V n → ℕ) (a : aux_sym_87 n m) :
    AuxNs5760 w (a.wt w) (monomial (aux_sym_240 a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), finsupp_eq_lem_157]

private theorem aux_le_lem_677 (a : aux_sym_87 n m) {v : V n} (aux_sym_6589 : v ∈ (aux_sym_240 a).support) : v.2 ≤ m := by
  by_contra h
  have hr : v ∉ Set.range (aux_sym_5190 n m) := by
    rintro ⟨w, rfl⟩
    exact h (Nat.le_of_lt_succ w.2.isLt)
  exact Finsupp.mem_support_iff.1 aux_sym_6589 (Finsupp.embDomain_of_notMem_range _ _ _ hr)
section Poly
variable {k : Type*} [CommRing k]

def aux_decl_80 (u : aux_sym_87 n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (aux_sym_240 a) (u a)

theorem coeff_eq_lem_54 (u : aux_sym_87 n m →₀ k) (a : aux_sym_87 n m) :
    AddMonoidAlgebra.coeff (aux_decl_80 u) (aux_sym_240 a) = u a := by
  classical
  simp [aux_decl_80, coeff_sum, coeff_monomial, aux_injective_lem_249.eq_iff]
  exact fun h => h.symm
theorem aux_ne_zero_lem_347 {u : aux_sym_87 n m →₀ k} (hu : u ≠ 0) : aux_decl_80 u ≠ 0 := by
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_eq_lem_54 u a, h]
  simp
theorem aux_le_lem_1059 (u : aux_sym_87 n m →₀ k) : aux_decl_80 u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v aux_sym_6589
  obtain ⟨d, hd, h_step_35170⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 aux_sym_6589)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)] at h_step_35170
  exact aux_le_lem_677 a h_step_35170
theorem coeff_sum_of_mvpoly_lem_2 (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : aux_sym_87 n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (aux_decl_80 u)) d =
      u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (aux_sym_240 a) 1)) d := by
  simp only [aux_decl_80, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : monomial (aux_sym_240 a) (u a) = u a • monomial (aux_sym_240 a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]
end Poly

section auxDef_12854
variable (p n m l c T : ℕ)

abbrev auxDef_10331 := Σ i : Fin n, {a : aux_sym_87 n m // a.wt (aux_sym_6729 p i) < l * T}
abbrev auxDef_1573 := Σ i : Fin n, {a : aux_sym_87 n m // (l + c) * T < a.wt (aux_sym_6729 p i)}
abbrev sumDef_138 := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : aux_sym_87 n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0)}
abbrev auxDef_12854 := auxDef_10331 p n m l T ⊕ auxDef_1573 p n m l c T ⊕ sumDef_138 p n m l c T

def aux_sym_5807 : auxDef_12854 p n m l c T → ℕ
  | .inl x => x.2.1.wt (aux_sym_6277 p)
  | .inr (.inl x) => x.2.1.wt (aux_sym_6277 p)
  | .inr (.inr x) => x.2.2.1.wt (aux_sym_3039 p)

def aux_decl_68 [Fact p.Prime] {k : Type*} [CommRing k] (aux_sym_9057 : Matrix (Fin n) (Fin n) (WittVector p k)) :
    auxDef_12854 p n m l c T → aux_sym_87 n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (aux_sym_47 aux_sym_9057 (aux_sym_3790 p k)) (monomial (aux_sym_240 a') 1)) (aux_sym_240 x.2.1)
  | .inr (.inl x), a' =>
    AddMonoidAlgebra.coeff (ev k (aux_sym_47 aux_sym_9057 (aux_sym_3790 p k)) (monomial (aux_sym_240 a') 1)) (aux_sym_240 x.2.1)
  | .inr (.inr x), a' =>
    AddMonoidAlgebra.coeff
      (ev k (aux_sym_47 aux_sym_9057 (aux_sym_7565 p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (aux_sym_240 a') 1))
      (aux_sym_240 x.2.2.1)

theorem sum_eq_of_ennreal_nnreal_lem (x : ℝ≥0∞) (w : V n → ℕ) (P : aux_sym_87 n m → Prop) :
    ∑' a : {a : aux_sym_87 n m // P a}, x ^ a.1.wt w = aux_sym_127 x w P := by
  unfold aux_sym_127
  refine (tsum_subtype {a : aux_sym_87 n m | P a} fun a => x ^ a.wt w).trans (tsum_congr fun a => ?_)
  by_cases h : P a <;> simp [Set.indicator_apply, h]
theorem ennreal_nnreal_le_lem_43 (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × auxDef_12854 p n m l c T, x ^ aux_sym_5807 p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, aux_sym_127 (m := m) x (aux_sym_6277 p) (fun a => a.wt (aux_sym_6729 p i) < l * T)
        + ∑ i : Fin n, aux_sym_127 (m := m) x (aux_sym_6277 p) (fun a => (l + c) * T < a.wt (aux_sym_6729 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, aux_sym_127 (m := m) x (aux_sym_3039 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + c) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0))) := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
    Summable.tsum_sum ENNReal.summable ENNReal.summable, ← add_assoc]
  simp only [aux_sym_5807, ENNReal.tsum_sigma', tsum_fintype, sum_eq_of_ennreal_nnreal_lem]
end auxDef_12854

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem le_of_witt_matrix_lem (aux_sym_9057 : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : auxDef_12854 p n m l c T)
    (a' : aux_sym_87 n m) (h : aux_decl_68 p n m l c T aux_sym_9057 cc a' ≠ 0) : aux_sym_5807 p n m l c T cc ≤ a'.wt (aux_sym_6277 p) := by
  have hw := aux_lem_14075 (k := k) (aux_sym_6277 p) a'
  rcases cc with x | x | x
  · have := of_witt_mvpoly_lem_5 aux_sym_9057 hw (aux_sym_240 x.2.1) (mem_support_iff.2 h)
    rwa [finsupp_eq_lem_157] at this
  · have := of_witt_mvpoly_lem_5 aux_sym_9057 hw (aux_sym_240 x.2.1) (mem_support_iff.2 h)
    rwa [finsupp_eq_lem_157] at this
  · have := mvpoly_of_witt_matrix_lem aux_sym_9057 x.1 x.2.1 hw (aux_sym_240 x.2.2.1) (mem_support_iff.2 h)
    rwa [finsupp_eq_lem_157] at this
variable {aux_sym_9057 : Matrix (Fin n) (Fin n) (WittVector p k)} {u : aux_sym_87 n m →₀ k}

theorem aux_lem_30840 (hu : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T aux_sym_9057 cc a) = 0) (i : Fin n) :
    AuxNs5760 (aux_sym_6729 p i) ((l + c) * T) (ev k (aux_sym_47 aux_sym_9057 (aux_sym_3790 p k)) (aux_decl_80 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (le_of_witt_mvpoly_lem_2 (coeff_le_lem_49 m) aux_sym_9057 (aux_le_lem_1059 u)) hd
  rw [finsupp_eq_lem_157]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_sum_of_mvpoly_lem_2]
  exact hu (.inr (.inl ⟨i, a, not_le.1 hlt⟩))
theorem aux_lem_16412 (hu : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T aux_sym_9057 cc a) = 0) (i : Fin n) :
    AuxNs3256 (aux_sym_6729 p i) (l * T) (ev k (aux_sym_47 aux_sym_9057 (aux_sym_3790 p k)) (aux_decl_80 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (le_of_witt_mvpoly_lem_2 (coeff_le_lem_49 m) aux_sym_9057 (aux_le_lem_1059 u)) hd
  rw [finsupp_eq_lem_157]
  by_contra hlt
  refine mem_support_iff.1 hd ?_
  rw [coeff_sum_of_mvpoly_lem_2]
  exact hu (.inl ⟨i, a, not_le.1 hlt⟩)
theorem aux_lem_6988 (hu : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T aux_sym_9057 cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    AuxNs5760 (aux_sym_10634 p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (aux_sym_47 aux_sym_9057 (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k))) (aux_decl_80 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    eq_of_mvpoly_lem_88 (le_of_witt_mvpoly_lem_2 (mvpoly_coeff_le_lem_36 m e i0) aux_sym_9057 (aux_le_lem_1059 u)) hd
  rw [finsupp_eq_lem_157]
  by_contra hlt
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := mvpoly_of_witt_matrix_lem_2 aux_sym_9057 e i0 i (aux_lem_16412 hu i) (aux_sym_240 a) hd
    rwa [finsupp_eq_lem_157, aux_eq_lem_11559] at this
  refine mem_support_iff.1 hd ?_
  rw [coeff_sum_of_mvpoly_lem_2]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, not_le.1 hlt⟩))
end Main

end WittMvpolyNs27

open WittMvpolyNs27 in
theorem aux_lem_1238 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, AuxNs27 B' m (l * T) ((l + c) * T) T P := by
  obtain ⟨c, hc⟩ := aux_decl_297 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : Nat.Prime p).pos T hT
  let M : Option (Fin q) × auxDef_12854 p n m l c T → aux_sym_87 n m → k :=
    fun cc a => aux_decl_68 p n m l c T (cc.1.elim 1 B') cc.2 a
  obtain ⟨u, hu0, hu⟩ := aux_ne_zero_lem_853 (fun a : aux_sym_87 n m => a.wt (aux_sym_6277 p))
    (fun cc : Option (Fin q) × auxDef_12854 p n m l c T => aux_sym_5807 p n m l c T cc.2) hx0 hx1
    (by rw [ennreal_nnreal_le_lem_43]; convert hx using 1; simp [aux_sym_127]) M
    (fun cc a h => le_of_witt_matrix_lem _ cc.2 a h)
  have hB : ∀ (o : Option (Fin q)) (cc : auxDef_12854 p n m l c T),
      (u.sum fun a t => t * aux_decl_68 p n m l c T (o.elim 1 B') cc a) = 0 :=
    fun o cc => hu (o, cc)
  refine ⟨aux_decl_80 u, aux_ne_zero_lem_347 hu0, aux_le_lem_1059 u, ?_, fun b i => aux_lem_30840 (hB (some b)) i,
    fun b e i0 i => mvpoly_of_witt_matrix_lem_2 _ e i0 i (aux_lem_16412 (hB (some b)) i),
    fun b e i0 => aux_lem_6988 (hB (some b)) e i0⟩
  have aux_sym_10764 : ∀ i, AuxNs5760 (aux_sym_6729 p i) ((l + c) * T) (aux_decl_80 u) := fun i => by
    have := aux_lem_30840 (aux_sym_9057 := 1) (hB none) i
    rwa [aux_sym_324, aux_eq_lem_5603] at this
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (aux_le_lem_1059 u) hd
  rw [finsupp_eq_lem_157, sum_eq_lem_634]
  calc ∑ i, a.wt (aux_sym_6729 p i) ≤ ∑ _i : Fin n, (l + c) * T :=
        Finset.sum_le_sum fun i _ => by
          have := aux_sym_10764 i (aux_sym_240 a) hd
          rwa [finsupp_eq_lem_157] at this
    _ = n * ((l + c) * T) := by simp
end aux_sym_6310
