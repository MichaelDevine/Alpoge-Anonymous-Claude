module
public import Foundations.WittVector.WittMvpolyPoly
public import Foundations.MvPolynomial.MvpolyPolyEnnrealLe2
public import Foundations.MvPolynomial.MvpolyPolySubmoduleLe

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

theorem aux_injective_lem_249 : Function.Injective (aux_sym_240 (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem aux_eq_lem_552 (a : aux_sym_87 n m) (v : Fin n × Fin (m + 1)) : aux_sym_240 a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (aux_sym_5190 n m) _ v).trans (by simp)

theorem finsupp_eq_lem_157 (w : V n → ℕ) (a : aux_sym_87 n m) : Finsupp.weight w (aux_sym_240 a) = a.wt w := by
  rw [Finsupp.weight_apply, aux_sym_240, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [aux_sym_87.wt, smul_eq_mul]
  rfl

theorem aux_lem_17536 {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : aux_sym_87 n m, aux_sym_240 a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact aux_eq_lem_552 (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [aux_sym_240, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, aux_sym_6589⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd aux_sym_6589
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem eq_of_mvpoly_lem_88 {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : aux_sym_87 n m, aux_sym_240 a = d :=
  aux_lem_17536 fun v aux_sym_6589 => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, aux_sym_6589⟩))

theorem aux_eq_lem_11559 (a : aux_sym_87 n m) (i : Fin n) : a.wt (aux_sym_6643 i) = a (i, 0) := by
  rw [aux_sym_87.wt, Fintype.sum_eq_single (i, 0)]
  · simp [aux_sym_6643]
  · intro v aux_sym_6589
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply aux_sym_6589; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [aux_sym_6643, this]

theorem sum_eq_lem_634 (p : ℕ) (a : aux_sym_87 n m) : a.wt (auxDef_11020 p) = ∑ i, a.wt (aux_sym_6729 p i) := by
  simp only [aux_sym_87.wt, auxDef_11020, aux_sym_6729]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem aux_lem_14075 {k : Type*} [CommRing k] (w : V n → ℕ) (a : aux_sym_87 n m) :
    AuxNs5760 w (a.wt w) (monomial (aux_sym_240 a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), finsupp_eq_lem_157]

section Poly
variable {k : Type*} [CommRing k]

def aux_decl_80 (u : aux_sym_87 n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (aux_sym_240 a) (u a)

theorem coeff_eq_lem_54 (u : aux_sym_87 n m →₀ k) (a : aux_sym_87 n m) : AddMonoidAlgebra.coeff (aux_decl_80 u) (aux_sym_240 a) = u a := by
  classical
  rw [aux_decl_80, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (aux_injective_lem_249 h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem aux_ne_zero_lem_347 {u : aux_sym_87 n m →₀ k} (hu : u ≠ 0) : aux_decl_80 u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_eq_lem_54 u a, h]
  simp

theorem aux_le_lem_1059 (u : aux_sym_87 n m →₀ k) : aux_decl_80 u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v aux_sym_6589
  obtain ⟨d, hd, aux_sym_6589⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 aux_sym_6589)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), aux_sym_240, Finsupp.support_embDomain,
    Finset.mem_map] at aux_sym_6589
  obtain ⟨w, _, rfl⟩ := aux_sym_6589
  exact Nat.le_of_lt_succ w.2.2

theorem coeff_sum_of_mvpoly_lem_2 (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : aux_sym_87 n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (aux_decl_80 u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (aux_sym_240 a) 1)) d := by
  rw [aux_decl_80, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (aux_sym_240 a) (u a) = u a • monomial (aux_sym_240 a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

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
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (aux_sym_47 aux_sym_9057 (aux_sym_3790 p k)) (monomial (aux_sym_240 a') 1)) (aux_sym_240 x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (aux_sym_47 aux_sym_9057 (aux_sym_7565 p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (aux_sym_240 a') 1)) (aux_sym_240 x.2.2.1)

theorem sum_eq_of_ennreal_nnreal_lem (x : ℝ≥0∞) (w : V n → ℕ) (P : aux_sym_87 n m → Prop) :
    ∑' a : {a : aux_sym_87 n m // P a}, x ^ a.1.wt w = aux_sym_127 x w P := by
  rw [aux_sym_127]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

theorem ennreal_nnreal_le_lem_43 (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × auxDef_12854 p n m l c T, x ^ aux_sym_5807 p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, aux_sym_127 (m := m) x (aux_sym_6277 p) (fun a => a.wt (aux_sym_6729 p i) < l * T)
        + ∑ i : Fin n, aux_sym_127 (m := m) x (aux_sym_6277 p) (fun a => (l + c) * T < a.wt (aux_sym_6729 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, aux_sym_127 (m := m) x (aux_sym_3039 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (aux_sym_10634 p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sum_eq_of_ennreal_nnreal_lem n m x (aux_sym_6277 p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => sum_eq_of_ennreal_nnreal_lem n m x (aux_sym_6277 p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => sum_eq_of_ennreal_nnreal_lem n m x (aux_sym_3039 p) _

end auxDef_12854

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem le_of_witt_matrix_lem (aux_sym_9057 : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : auxDef_12854 p n m l c T)
    (a' : aux_sym_87 n m) (h : aux_decl_68 p n m l c T aux_sym_9057 cc a' ≠ 0) : aux_sym_5807 p n m l c T cc ≤ a'.wt (aux_sym_6277 p) := by
  rcases cc with x | x | x
  · have := of_witt_mvpoly_lem_5 aux_sym_9057 (aux_lem_14075 (k := k) (aux_sym_6277 p) a') _ (mem_support_iff.2 h)
    rwa [finsupp_eq_lem_157] at this
  · have := of_witt_mvpoly_lem_5 aux_sym_9057 (aux_lem_14075 (k := k) (aux_sym_6277 p) a') _ (mem_support_iff.2 h)
    rwa [finsupp_eq_lem_157] at this
  · have := mvpoly_of_witt_matrix_lem aux_sym_9057 x.1 x.2.1 (aux_lem_14075 (k := k) (aux_sym_6277 p) a') _ (mem_support_iff.2 h)
    rwa [finsupp_eq_lem_157] at this

variable {aux_sym_9057 : Matrix (Fin n) (Fin n) (WittVector p k)} {u : aux_sym_87 n m →₀ k}

theorem aux_lem_30840 (hu : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T aux_sym_9057 cc a) = 0) (i : Fin n) :
    AuxNs5760 (aux_sym_6729 p i) ((l + c) * T) (ev k (aux_sym_47 aux_sym_9057 (aux_sym_3790 p k)) (aux_decl_80 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (le_of_witt_mvpoly_lem_2 (coeff_le_lem_49 m) aux_sym_9057 (aux_le_lem_1059 u)) hd
  rw [finsupp_eq_lem_157]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_sum_of_mvpoly_lem_2]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem aux_lem_16412 (hu : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T aux_sym_9057 cc a) = 0) (i : Fin n) :
    AuxNs3256 (aux_sym_6729 p i) (l * T) (ev k (aux_sym_47 aux_sym_9057 (aux_sym_3790 p k)) (aux_decl_80 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (le_of_witt_mvpoly_lem_2 (coeff_le_lem_49 m) aux_sym_9057 (aux_le_lem_1059 u)) hd
  rw [finsupp_eq_lem_157]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_sum_of_mvpoly_lem_2]
  exact hu (.inl ⟨i, a, h⟩)

theorem aux_lem_6988 (hu : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T aux_sym_9057 cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    AuxNs5760 (aux_sym_10634 p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (aux_sym_47 aux_sym_9057 (aux_sym_7565 p e i0 (X : V n → MvPolynomial (V n) k))) (aux_decl_80 u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    eq_of_mvpoly_lem_88 (le_of_witt_mvpoly_lem_2 (mvpoly_coeff_le_lem_36 m e i0) aux_sym_9057 (aux_le_lem_1059 u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := mvpoly_of_witt_matrix_lem_2 aux_sym_9057 e i0 i (aux_lem_16412 hu i) _ hd
    rwa [finsupp_eq_lem_157, aux_eq_lem_11559] at this
  rw [finsupp_eq_lem_157]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_sum_of_mvpoly_lem_2]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end WittMvpolyNs27

open WittMvpolyNs27 in
theorem aux_lem_1238 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, AuxNs27 B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := aux_decl_297 n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := aux_ne_zero_lem_853 (A := aux_sym_87 n m) (C := Option (Fin q) × auxDef_12854 p n m l c T)
    (k := k) (fun a => a.wt (aux_sym_6277 p)) (fun cc => aux_sym_5807 p n m l c T cc.2) hx0 hx1
    (by rw [ennreal_nnreal_le_lem_43]; simpa [aux_sym_127] using hx)
    (fun cc a' => aux_decl_68 p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => le_of_witt_matrix_lem _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * aux_decl_68 p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * aux_decl_68 p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨aux_decl_80 u, aux_ne_zero_lem_347 hu0, aux_le_lem_1059 u, ?_, fun b i => aux_lem_30840 (hsome b) i,
    fun b e i0 i => mvpoly_of_witt_matrix_lem_2 (B' b) e i0 i (aux_lem_16412 (hsome b) i),
    fun b e i0 => aux_lem_6988 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := eq_of_mvpoly_lem_88 (aux_le_lem_1059 u) hd
  have aux_sym_10764 : ∀ i, a.wt (aux_sym_6729 p i) ≤ (l + c) * T := fun i => by
    have := aux_lem_30840 hnone i (aux_sym_240 a) (by rwa [aux_sym_324, aux_eq_lem_5603])
    rwa [finsupp_eq_lem_157] at this
  rw [finsupp_eq_lem_157, sum_eq_lem_634]
  calc ∑ i, a.wt (aux_sym_6729 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => aux_sym_10764 i
    _ = n * ((l + c) * T) := by simp

end aux_sym_6310
