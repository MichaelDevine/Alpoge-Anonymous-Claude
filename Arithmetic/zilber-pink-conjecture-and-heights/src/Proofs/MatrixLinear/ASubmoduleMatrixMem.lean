import Mathlib

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

abbrev ad (x : G) : End ℝ G := LieAlgebra.ad ℝ G x
def ev (h : G) (c : ℝ) : Submodule ℝ G := (ad h).eigenspace c
theorem submodule_matrix_mem_lem_30 {h x : G} {c : ℝ} : x ∈ ev h c ↔ ⁅h, x⁆ = c • x := End.mem_eigenspace_iff
def IsSubmoduleEqPred26 (h : G) : Prop := ⨆ c, ev h c = ⊤
def MatrixLinearNs1204 (h : G) (S : Submodule ℝ G) : Prop := ∀ x ∈ S, ⁅h, x⁆ ∈ S
def cen (S : Submodule ℝ G) : Submodule ℝ G := ⨅ s ∈ S, LinearMap.ker (ad s)
def IsSubmoduleSubmoduleIffPred4 (S : Submodule ℝ G) : Submodule ℝ G := ⨆ s ∈ S, LinearMap.range (ad s)
theorem matrix_linear_iff_lem_1120 {S : Submodule ℝ G} {x : G} : x ∈ cen S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := by simp [cen]

theorem matrix_linear_eq_zero_lem_378 {h x y : G} {a b : ℝ} (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) : ⁅h, ⁅x, y⁆⁆ = (a + b) • ⁅x, y⁆ := by
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]
theorem submodule_eq_lem_92 {h h' : G} (e : ⁅h', h⁆ = 0) (c : ℝ) : MatrixLinearNs1204 h (ev h' c) := fun x hx =>
  submodule_matrix_mem_lem_30.2 (by simpa using matrix_linear_eq_zero_lem_378 (e.trans (zero_smul ℝ h).symm) (submodule_matrix_mem_lem_30.1 hx))
theorem MatrixLinearNs1204.convex_measure_prop_lem_8 {h : G} {S T : Submodule ℝ G} (a : MatrixLinearNs1204 h S) (b : MatrixLinearNs1204 h T) : MatrixLinearNs1204 h (S ⊓ T) :=
  fun x hx => ⟨a x hx.1, b x hx.2⟩
theorem matrix_linear_ne_zero_of_submodule_lem {h : G} {κ : Type} {S : κ → Submodule ℝ G} (a : ∀ i, MatrixLinearNs1204 h (S i)) : MatrixLinearNs1204 h (⨆ i, S i) := fun _ hx =>
  (iSup_le fun c x hx => mem_iSup_of_mem c (a c x hx) : _ ≤ (⨆ i, S i).comap (ad h)) hx
theorem abs_sum_exists_lem_10 {h x : G} {a b : ℝ} (x0 : x ≠ 0) (ha : ⁅h, x⁆ = a • x) (hb : ⁅h, x⁆ = b • x) : a = b :=
  smul_left_injective ℝ x0 (ha.symm.trans hb)

theorem combinatoricsGraphDef {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (h : ∑ i, |m i| ≤ 2) (z : ∀ i, ∃ k : ℤ, m i = k) :
    (∀ j, m j = 0) ∨ ∃ (a b : ι) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + if j = b then τ else 0) ∧
      (∀ s : Finset ι, ∑ i ∈ s, m i = (if a ∈ s then σ else 0) + if b ∈ s then τ else 0) ∧
      ∀ l : ι → ℝ, ∑ i, l i * m i = l a * σ + l b * τ := by
  have st : ∀ m : ι → ℝ, (∀ i, ∃ k : ℤ, m i = k) → (∀ j, m j = 0) ∨ ∃ (a : ι) (σ : ℝ) (m' : ι → ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + m' j) ∧ ∑ i, |m i| = 1 + ∑ i, |m' i| ∧ ∀ i, ∃ k : ℤ, m' i = k := fun m z => by
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨a, ha⟩ := not_forall.1 n
    obtain ⟨k, hk⟩ := z a
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |k| = 1 + |k - σ| := by
      have : k ≠ 0 := fun e => ha (by simp [hk, e])
      rcases this.lt_or_gt with e | e
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg e, abs_of_nonpos (by omega)]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_of_pos e, abs_of_nonneg (by omega)]; ring⟩
    refine ⟨a, σ, Function.update m a (k - σ : ℤ), by exact_mod_cast s1, fun j => ?_, ?_, fun i => ?_⟩
    · by_cases e : j = a <;> simp [e, hk]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← add_assoc,
        Function.update_self, hk]
      congr 1
      · exact_mod_cast s2
      · exact Finset.sum_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)]
    · rw [Function.update_apply]
      split_ifs
      exacts [⟨_, rfl⟩, z i]
  refine (st m z).imp_right fun ⟨a, σ, m', s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ => ?_
  obtain ⟨b, τ, t1, t2⟩ : ∃ (b : ι) (τ : ℝ), (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧ ∀ j, m' j = if j = b then τ else 0 := by
    rcases st m' witt_subspace_eq_lem_3180 with e | ⟨b, τ, m'', t1, t2, matrix_linear_le_lem_2088, -⟩
    · exact ⟨a, 0, Or.inl rfl, by simpa using e⟩
    · refine ⟨b, τ, Or.inr t1, fun j => ?_⟩
      have := Finset.single_le_sum (f := fun i => |m'' i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      rw [t2, abs_nonpos_iff.1 (by linarith : |m'' j| ≤ 0), add_zero]
  simp only [t2] at s2
  exact ⟨a, b, σ, τ, s1, t1, s2, fun s => by simp [s2, Finset.sum_add_distrib],
    fun l => by simp [s2, mul_add, Finset.sum_add_distrib]⟩

variable [FiniteDimensional ℝ G]
theorem wittSubspaceDef_564 {h : G} {S P : Submodule ℝ G} (d : IsSubmoduleEqPred26 h) (s : MatrixLinearNs1204 h S) (H : ∀ (c : ℝ), ∀ x ∈ S, ⁅h, x⁆ = c • x → x ∈ P) :
    S ≤ P := (Submodule.eq_iSup_inf_genEigenspace (f := ad h) 1 s d).le.trans
  (iSup_le fun c x hx => H c x hx.1 (submodule_matrix_mem_lem_30.1 hx.2))

def complexAnalyticDef_2 {ι : Type} (e f : ι → G) (i : ι) : G := (-4 : ℝ) • ⁅e i, f i⁆
structure MatrixLinearNs718 {ι : Type} [Fintype ι] (e f : ι → G) : Prop where
  complexAnalyticDef_42 : ∀ i j, ⁅e i, e j⁆ = 0
  artin_galois_prop_of_ideal_lem_22 : ∀ i j, ⁅f i, f j⁆ = 0
  coreArithmeticDef_570 : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
  he : ∀ i, ⁅complexAnalyticDef_2 e f i, e i⁆ = (2 : ℝ) • e i
  hf : ∀ i, ⁅complexAnalyticDef_2 e f i, f i⁆ = (-2 : ℝ) • f i
  matrix_eq_lem_1490 : ∀ i, IsSubmoduleEqPred26 (complexAnalyticDef_2 e f i)
  wt : ∀ (m : ι → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅complexAnalyticDef_2 e f i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k

omit [FiniteDimensional ℝ G] in
theorem matrix_linear_eq_zero_lem_696 {ι : Type} {e f : ι → G} {i : ι} {x : G} (a : ⁅e i, x⁆ = 0) (b : ⁅f i, x⁆ = 0) : ⁅complexAnalyticDef_2 e f i, x⁆ = 0 := by
  simp [complexAnalyticDef_2, a, b]

namespace MatrixLinearNs718
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e f : ι → G} (F : MatrixLinearNs718 e f)
def submoduleAbsDef (e f : ι → G) (s : Finset ι) : G := ∑ i ∈ s, complexAnalyticDef_2 e f i
def mvpoly_poly_lin_indep_le_lem (e f : ι → G) (l : ι → ℝ) : G := ∑ i, l i • complexAnalyticDef_2 e f i
section
omit [FiniteDimensional ℝ G] [DecidableEq ι]
omit [Fintype ι] in
theorem sum_mem_lem_1058 {m : ι → ℝ} {x : G} (h : ∀ i, ⁅complexAnalyticDef_2 e f i, x⁆ = m i • x) (s : Finset ι) :
    ⁅submoduleAbsDef e f s, x⁆ = (∑ i ∈ s, m i) • x := by simp [submoduleAbsDef, sum_lie, h, Finset.sum_smul]
theorem sum_eq_lem_1654 {m : ι → ℝ} {x : G} (h : ∀ i, ⁅complexAnalyticDef_2 e f i, x⁆ = m i • x) (l : ι → ℝ) :
    ⁅mvpoly_poly_lin_indep_le_lem e f l, x⁆ = (∑ i, l i * m i) • x := by simp [mvpoly_poly_lin_indep_le_lem, sum_lie, h, Finset.sum_smul, mul_smul]
include F
theorem matrix_linear_eq_zero_lem_1192 {i j : ι} (n : i ≠ j) : ⁅complexAnalyticDef_2 e f i, e j⁆ = 0 :=
  matrix_linear_eq_zero_lem_696 (F.complexAnalyticDef_42 i j) (by rw [← lie_skew, F.coreArithmeticDef_570 j i n.symm, neg_zero])
theorem hf' {i j : ι} (n : i ≠ j) : ⁅complexAnalyticDef_2 e f i, f j⁆ = 0 := matrix_linear_eq_zero_lem_696 (F.coreArithmeticDef_570 i j n) (F.artin_galois_prop_of_ideal_lem_22 i j)
theorem polynomialRingsDef_124 (i j : ι) : ⁅complexAnalyticDef_2 e f i, complexAnalyticDef_2 e f j⁆ = 0 := by
  by_cases n : i = j
  · rw [n, lie_self]
  · conv_lhs => rw [complexAnalyticDef_2.eq_1 e f j, lie_smul, leibniz_lie, F.matrix_linear_eq_zero_lem_1192 n, F.hf' n]
    simp
theorem matrix_linear_eq_zero_lem_846 (s : Finset ι) (j : ι) : ⁅submoduleAbsDef e f s, complexAnalyticDef_2 e f j⁆ = 0 := by simp [submoduleAbsDef, sum_lie, F.polynomialRingsDef_124]
theorem submodule_ne_zero_lem (l : ι → ℝ) (j : ι) : ⁅mvpoly_poly_lin_indep_le_lem e f l, complexAnalyticDef_2 e f j⁆ = 0 := by simp [mvpoly_poly_lin_indep_le_lem, sum_lie, F.polynomialRingsDef_124]
end
include F

theorem propIndicator {S P : Submodule ℝ G} (st : ∀ i, MatrixLinearNs1204 (complexAnalyticDef_2 e f i) S)
    (H : ∀ m : ι → ℝ, ∀ x ∈ S, x ≠ 0 → (∀ i, ⁅complexAnalyticDef_2 e f i, x⁆ = m i • x) → x ∈ P) : S ≤ P := by
  have : ∀ (s : Finset ι) (S : Submodule ℝ G), (∀ i, MatrixLinearNs1204 (complexAnalyticDef_2 e f i) S) →
      (∀ m : ι → ℝ, ∀ x ∈ S, (∀ i ∈ s, ⁅complexAnalyticDef_2 e f i, x⁆ = m i • x) → x ∈ P) → S ≤ P := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun S _ H x hx => H 0 x hx (by simp)
    | insert i s _ ih =>
      refine fun S st H => wittSubspaceDef_564 (F.matrix_eq_lem_1490 i) (st i) fun c x a b => ih (S ⊓ ev (complexAnalyticDef_2 e f i) c)
        (fun j => (st j).convex_measure_prop_lem_8 (submodule_eq_lem_92 (F.polynomialRingsDef_124 i j) c)) (fun m y hy hm => H (Function.update m i c) y hy.1 fun j hj => ?_)
        ⟨a, submodule_matrix_mem_lem_30.2 b⟩
      rw [Function.update_apply]
      split_ifs with k
      · exact k ▸ submodule_matrix_mem_lem_30.1 hy.2
      · exact hm j ((Finset.mem_insert.1 hj).resolve_left k)
  exact this Finset.univ S st fun m x a b => (eq_or_ne x 0).elim (· ▸ P.zero_mem) fun n => H m x a n fun i =>
    b i (Finset.mem_univ i)

theorem matrix_linear_mem_of_mvpoly_poly_lem_134 {s : Finset ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅submoduleAbsDef e f s, x⁆ = c • x) : x = 0 :=
  F.propIndicator (P := ⊥) (fun i => submodule_eq_lem_92 (F.matrix_linear_eq_zero_lem_846 s i) c) (fun m x a n b => absurd ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (F.wt m x n b).1))
    (abs_sum_exists_lem_10 n (submodule_matrix_mem_lem_30.1 a) (sum_mem_lem_1058 b s) ▸ not_le.2 hc)) (submodule_matrix_mem_lem_30.2 h)

theorem matrix_linear_le_lem_2364 {i : ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅complexAnalyticDef_2 e f i, x⁆ = c • x) : x = 0 :=
  F.matrix_linear_mem_of_mvpoly_poly_lem_134 (s := {i}) hc (by rwa [submoduleAbsDef, Finset.sum_singleton])

theorem IsTensorLiouvilleLtPred {s : Finset ι} {c : ℝ} (hc : c = 2 ∨ c = -2) {x : G} (h : ⁅submoduleAbsDef e f s, x⁆ = c • x) {j : ι} (n : j ∉ s) :
    ⁅complexAnalyticDef_2 e f j, x⁆ = 0 := F.propIndicator (P := LinearMap.ker (ad (complexAnalyticDef_2 e f j))) (fun i => submodule_eq_lem_92 (F.matrix_linear_eq_zero_lem_846 s i) c)
  (fun m x a n0 b => by
    have k := abs_sum_exists_lem_10 n0 (submodule_matrix_mem_lem_30.1 a) (sum_mem_lem_1058 b s)
    have : m j = 0 := by
      rcases combinatoricsGraphDef (F.wt m x n0 b).1 (F.wt m x n0 b).2 with z | ⟨a, b, σ, τ, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩
      · exact z j
      · rw [witt_subspace_eq_lem_3180] at k
        grind
    exact (b j).trans (by rw [this, zero_smul])) (submodule_matrix_mem_lem_30.2 h)

theorem mono {s t : Finset ι} (h : s ⊆ t) : ev (submoduleAbsDef e f s) 2 ≤ ev (submoduleAbsDef e f t) 2 := fun x hx => submodule_matrix_mem_lem_30.2 (by
  rw [submoduleAbsDef, ← Finset.sum_sdiff h, add_lie, sum_lie, Finset.sum_eq_zero fun j n =>
    F.IsTensorLiouvilleLtPred (Or.inl rfl) (submodule_matrix_mem_lem_30.1 hx) (Finset.mem_sdiff.1 n).2, zero_add]
  exact submodule_matrix_mem_lem_30.1 hx)

theorem submodule_sum_ne_zero_lem_4 (s : Finset ι) : IsSubmoduleEqPred26 (submoduleAbsDef e f s) := top_le_iff.1 (F.propIndicator (fun _ _ _ => trivial) fun m _ _ _ b =>
  mem_iSup_of_mem (∑ i ∈ s, m i) (submodule_matrix_mem_lem_30.2 (sum_mem_lem_1058 b s)))

theorem artin_galois_exists_of_submodule_lem {l : ι → ℝ} (convexMeasureDef_642 : ∀ i, 0 < l i) {s : Finset ι} (up : ∀ i ∈ s, ∀ j ∉ s, l j < l i) {W : Submodule ℝ G}
    (st : ∀ i, MatrixLinearNs1204 (complexAnalyticDef_2 e f i) W) (hW : ∀ x ∈ W, x ≠ 0 → ∀ c : ℝ, ⁅mvpoly_poly_lin_indep_le_lem e f l, x⁆ = c • x → 0 ≤ c) {z : G} (hz : z ∈ W) :
    MatrixLinearNs1204 z (ev (submoduleAbsDef e f s) 2) := fun u hu => by
  rw [← lie_skew, neg_mem_iff]
  refine F.propIndicator (P := (ev (submoduleAbsDef e f s) 2).comap (ad u)) st (fun m x a n b => ?_) hz
  have k := hW x a n _ (sum_eq_lem_1654 b l)
  have linear_recurrence_eq_lem_500 : 0 ≤ ∑ i ∈ s, m i := by
    rcases combinatoricsGraphDef (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩
    · simp [z]
    · rw [witt_subspace_le_lem_560] at k
      rw [witt_subspace_eq_lem_3180]
      have h1 := And.intro (convexMeasureDef_642 a) (convexMeasureDef_642 b)
      have h2 := fun x => up a x b
      have h3 := fun x => up b x a
      clear * - k s1 s2 h1 h2 h3
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
  have linear_recurrence_eq_lem_320 := matrix_linear_eq_zero_lem_378 (submodule_matrix_mem_lem_30.1 hu) (sum_mem_lem_1058 b s)
  rcases linear_recurrence_eq_lem_500.eq_or_lt with z | z
  · exact submodule_matrix_mem_lem_30.2 (by rwa [← z, add_zero] at linear_recurrence_eq_lem_320)
  · exact submodule_matrix_mem_lem_30.2 (linear_recurrence_eq_lem_320.trans (by simp [F.matrix_linear_mem_of_mvpoly_poly_lem_134 (lt_abs.2 (Or.inl (by linarith))) linear_recurrence_eq_lem_320]))
end MatrixLinearNs718

structure ArtinGaloisNs950 (𝓡 : Submodule ℝ G → Prop) : Prop where
  inf : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨅ i, S i)
  sup : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨆ i, S i)
  cen : ∀ S, 𝓡 S → 𝓡 (cen S)
  IsSubmoduleSubmoduleIffPred4 : ∀ S, 𝓡 S → 𝓡 (IsSubmoduleSubmoduleIffPred4 S)

omit [FiniteDimensional ℝ G] in
theorem ArtinGaloisNs950.submodule_lt_lem_4 {𝓡 : Submodule ℝ G → Prop} (C : ArtinGaloisNs950 𝓡) {S T : Submodule ℝ G} (a : 𝓡 S) (b : 𝓡 T) : 𝓡 (S ⊓ T) :=
  inf_eq_iInf S T ▸ C.inf _ fun i => by cases i <;> assumption

theorem MatrixLinearNs718.linear_recurrence_le_lem {r : ℕ} {e f : Fin r → G} (F : MatrixLinearNs718 e f) {l : Fin r → ℝ} (convexMeasureDef_642 : ∀ i, 0 < l i) (matrix_linear_eq_lem_6810 : StrictAnti l)
    {𝓡 : Submodule ℝ G → Prop} (C : ArtinGaloisNs950 𝓡) (R : ∀ c, 𝓡 (ev (MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e f l) c)) (s : Finset (Fin r)) :
    𝓡 (ev (MatrixLinearNs718.submoduleAbsDef e f s) 2) := by
  have off : ∀ {i j : Fin r} {c : ℝ} {x : G}, c = 2 ∨ c = -2 → ⁅complexAnalyticDef_2 e f i, x⁆ = c • x →
      ⁅complexAnalyticDef_2 e f j, x⁆ = (if j = i then c else 0) • x := fun {i j c x} hc h => by
    split_ifs with n
    · rwa [n]
    · rw [zero_smul]
      exact F.IsTensorLiouvilleLtPred (s := {i}) hc (by rwa [MatrixLinearNs718.submoduleAbsDef, Finset.sum_singleton]) (by simpa using n)
  have V : ∀ i c, c = 2 ∨ c = -2 → 𝓡 (ev (complexAnalyticDef_2 e f i) c) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro c hc
      convert C.submodule_lt_lem_4 (R (l i * c)) (C.inf (κ := {j // j < i}) _ fun j =>
        C.submodule_lt_lem_4 (C.cen _ (ih j j.2 2 (Or.inl rfl))) (C.cen _ (ih j j.2 (-2) (Or.inr rfl)))) using 1
      refine le_antisymm (fun x hx => ?_) (le_trans (b := ev (MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e f l) (l i * c) ⊓ ⨅ j : {j // j < i}, ev (complexAnalyticDef_2 e f j) 0)
        (inf_le_inf_left _ (iInf_mono fun j x hx => submodule_matrix_mem_lem_30.2 ?_)) (F.propIndicator (fun k => (submodule_eq_lem_92 (F.submodule_ne_zero_lem l k) _).convex_measure_prop_lem_8
          fun x hx => (mem_iInf _).2 fun j => submodule_eq_lem_92 (F.polynomialRingsDef_124 _ _) _ x ((mem_iInf _).1 hx j)) fun m x a n b => ?_))
      · have k : ∀ j : {j // j < i}, ∀ c', c' = 2 ∨ c' = -2 → x ∈ cen (ev (complexAnalyticDef_2 e f j) c') := fun j c' h =>
          matrix_linear_iff_lem_1120.2 fun u hu => by
            have a1 := matrix_linear_eq_zero_lem_378 (submodule_matrix_mem_lem_30.1 hu) (off hc (submodule_matrix_mem_lem_30.1 hx))
            have a2 := matrix_linear_eq_zero_lem_378 (off h (submodule_matrix_mem_lem_30.1 hu)) (submodule_matrix_mem_lem_30.1 hx)
            rw [if_neg j.2.ne, add_zero] at a1
            rw [if_neg j.2.ne', zero_add] at a2
            by_contra n
            have := abs_sum_exists_lem_10 n (off h a1) a2
            rw [if_neg j.2.ne'] at this
            grind
        exact ⟨submodule_matrix_mem_lem_30.2 (by simpa using MatrixLinearNs718.sum_eq_lem_1654 (fun j => off hc (submodule_matrix_mem_lem_30.1 hx)) l),
          (mem_iInf _).2 fun j => ⟨k j _ (Or.inl rfl), k j _ (Or.inr rfl)⟩⟩
      · rw [zero_smul]
        exact matrix_linear_eq_zero_lem_696 (matrix_linear_iff_lem_1120.1 hx.1 _ (submodule_matrix_mem_lem_30.2 (F.he _))) (matrix_linear_iff_lem_1120.1 hx.2 _ (submodule_matrix_mem_lem_30.2 (F.hf _)))
      · have k := abs_sum_exists_lem_10 n (submodule_matrix_mem_lem_30.1 a.1) (MatrixLinearNs718.sum_eq_lem_1654 b l)
        have linear_recurrence_eq_lem_476 : ∀ j, j < i → m j = 0 := fun j h => abs_sum_exists_lem_10 n (b j) (submodule_matrix_mem_lem_30.1 ((mem_iInf _).1 a.2 ⟨j, h⟩))
        have : m i = c := by
          have := convexMeasureDef_642 i
          rcases combinatoricsGraphDef (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, witt_subspace_eq_lem_2272, -, witt_subspace_le_lem_560⟩
          · simp only [z, mul_zero, Finset.sum_const_zero] at k
            grind
          · rw [witt_subspace_le_lem_560] at k
            have h1 := And.intro (convexMeasureDef_642 a) (convexMeasureDef_642 b)
            have h2 := And.intro (linear_recurrence_eq_lem_476 a) (linear_recurrence_eq_lem_476 b)
            have h3 := And.intro (@matrix_linear_eq_lem_6810 i a) (@matrix_linear_eq_lem_6810 i b)
            rw [witt_subspace_eq_lem_2272, witt_subspace_eq_lem_2272] at h2
            rw [witt_subspace_eq_lem_2272]
            clear * - k s1 s2 h1 h2 h3 hc this
            rcases hc with rfl | rfl <;> rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
        exact submodule_matrix_mem_lem_30.2 (this ▸ b i)
  let K : Fin r → End ℝ G := fun j => (ad (complexAnalyticDef_2 e f j) - 1) * (ad (complexAnalyticDef_2 e f j) - 2) * ad (MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e f l)
  have tensorLiouvilleDef_74 : ∀ {m : Fin r → ℝ} {x : G}, (∀ i, ⁅complexAnalyticDef_2 e f i, x⁆ = m i • x) → ∀ j,
      K j x = ((m j - 1) * (m j - 2) * ∑ i, l i * m i) • x := fun {m x} b j => by
    simp only [K, End.mul_apply, LieAlgebra.ad_apply, MatrixLinearNs718.sum_eq_lem_1654 b, map_smul, LinearMap.sub_apply, b, End.one_apply,
      End.ofNat_apply, lie_sub, lie_smul, lie_nsmul]
    module
  have coreArithmeticDef_2592 : ∀ i j, MatrixLinearNs1204 (complexAnalyticDef_2 e f i) (LinearMap.ker (K j)) := fun i j x hx => by
    have : ⊤ ≤ LinearMap.ker (K j * ad (complexAnalyticDef_2 e f i) - ad (complexAnalyticDef_2 e f i) * K j) := F.propIndicator (fun _ _ _ => trivial)
      fun m x _ _ b => by simp [b, tensorLiouvilleDef_74 b, smul_comm (m i)]
    simpa [show K j x = 0 from hx] using this (mem_top (x := x))
  have AlgClosureLoc6 : ∀ j, IsSubmoduleSubmoduleIffPred4 (ev (complexAnalyticDef_2 e f j) 2) ≤ LinearMap.ker (K j) := fun j => iSup₂_le fun u hu => by
    rw [LinearMap.range_eq_map, map_le_iff_le_comap]
    refine F.propIndicator (fun _ _ _ => trivial) fun m x _ n b => ?_
    have b' := fun i => matrix_linear_eq_zero_lem_378 (off (Or.inl rfl) (submodule_matrix_mem_lem_30.1 hu)) (b i)
    show K j ⁅u, x⁆ = 0
    rw [tensorLiouvilleDef_74 b', smul_eq_zero, or_iff_not_imp_right]
    intro n'
    have k : ¬ 2 < |(if j = j then (2 : ℝ) else 0) + m j| := fun h => n' (F.matrix_linear_le_lem_2364 h (b' j))
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, lt_abs] at k ⊢
    rcases combinatoricsGraphDef (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, witt_subspace_eq_lem_2272, -, witt_subspace_le_lem_560⟩
    · simp [z]
    · rw [witt_subspace_le_lem_560]
      have := witt_subspace_eq_lem_2272 j
      grind
  convert C.sup (κ := s × s) (fun p => if p.1 = p.2 then ev (complexAnalyticDef_2 e f p.1) 2 else IsSubmoduleSubmoduleIffPred4 (ev (complexAnalyticDef_2 e f p.1) 2) ⊓
    IsSubmoduleSubmoduleIffPred4 (ev (complexAnalyticDef_2 e f p.2) 2) ⊓ ⨆ c : {c : ℝ // 0 < c}, ev (MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e f l) c) fun p => ?_ using 1
  · refine le_antisymm (F.propIndicator (fun i => submodule_eq_lem_92 (F.matrix_linear_eq_zero_lem_846 s i) _) fun m x a n b => ?_) (iSup_le fun ⟨j, k⟩ => ?_)
    · have k := abs_sum_exists_lem_10 n (submodule_matrix_mem_lem_30.1 a) (MatrixLinearNs718.sum_mem_lem_1058 b s)
      have matrix_linear_le_of_matrix_lem_2 : ∀ j, m j = 1 → x ∈ IsSubmoduleSubmoduleIffPred4 (ev (complexAnalyticDef_2 e f j) 2) := fun j h => mem_iSup_of_mem (e j)
        (mem_iSup_of_mem (submodule_matrix_mem_lem_30.2 (F.he j)) ⟨(-4 : ℝ) • ⁅f j, x⁆, by
          have := b j
          rw [h, one_smul, complexAnalyticDef_2, smul_lie, lie_lie, F.matrix_linear_le_lem_2364 (by rw [h]; norm_num) (matrix_linear_eq_zero_lem_378 (F.he j) (b j)), lie_zero,
            sub_zero] at this
          simpa using this⟩)
      rcases combinatoricsGraphDef (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560⟩
      · simp [z] at k
      · rw [witt_subspace_eq_lem_3180] at k
        obtain ⟨h1, h2, rfl, rfl⟩ : a ∈ s ∧ a' ∈ s ∧ σ = 1 ∧ τ = 1 := by grind
        refine mem_iSup_of_mem (⟨a, h1⟩, ⟨a', h2⟩) ?_
        have := witt_subspace_eq_lem_2272 a
        have := witt_subspace_eq_lem_2272 a'
        simp only [Subtype.mk.injEq]
        split_ifs with q
        · exact submodule_matrix_mem_lem_30.2 ((b a).trans (by congr 1; grind))
        · exact ⟨⟨matrix_linear_le_of_matrix_lem_2 a (by grind), matrix_linear_le_of_matrix_lem_2 a' (by grind)⟩, mem_iSup_of_mem ⟨∑ i, l i * m i, by
            rw [witt_subspace_le_lem_560]; linarith [convexMeasureDef_642 a, convexMeasureDef_642 a']⟩ (submodule_matrix_mem_lem_30.2 (MatrixLinearNs718.sum_eq_lem_1654 b l))⟩
    · dsimp only
      split_ifs with q
      · exact le_trans (by rw [MatrixLinearNs718.submoduleAbsDef, Finset.sum_singleton]) (F.mono (Finset.singleton_subset_iff.2 j.2))
      refine (inf_le_inf_right _ (inf_le_inf (AlgClosureLoc6 j) (AlgClosureLoc6 k))).trans (F.propIndicator (fun i => ((coreArithmeticDef_2592 i j).convex_measure_prop_lem_8 (coreArithmeticDef_2592 i k)).convex_measure_prop_lem_8
        (matrix_linear_ne_zero_of_submodule_lem fun c => submodule_eq_lem_92 (F.submodule_ne_zero_lem l i) _))
        fun m x a n b => submodule_matrix_mem_lem_30.2 ((MatrixLinearNs718.sum_mem_lem_1058 b s).trans ?_))
      have c0 : ∑ i, l i * m i ≠ 0 := fun z => n (disjoint_def.1 ((ad (MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e f l)).eigenspaces_iSupIndep 0) x
        (submodule_matrix_mem_lem_30.2 (z ▸ MatrixLinearNs718.sum_eq_lem_1654 b l)) (SetLike.le_def.1 (iSup_le fun c : {c : ℝ // 0 < c} => le_iSup₂_of_le
          (f := fun j (_ : j ≠ 0) => ev (MatrixLinearNs718.mvpoly_poly_lin_indep_le_lem e f l) j) c.1 c.2.ne' le_rfl) a.2))
      have linear_recurrence_eq_lem_486 := (mul_eq_zero.1 ((smul_eq_zero.1 ((tensorLiouvilleDef_74 b j).symm.trans a.1.1)).resolve_right n)).resolve_right c0
      have linear_recurrence_eq_lem_500 := (mul_eq_zero.1 ((smul_eq_zero.1 ((tensorLiouvilleDef_74 b k).symm.trans a.1.2)).resolve_right n)).resolve_right c0
      congr 1
      rcases combinatoricsGraphDef (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, -⟩
      · simp [z] at linear_recurrence_eq_lem_486
      · rw [witt_subspace_eq_lem_3180]
        have := witt_subspace_eq_lem_2272 j
        have := witt_subspace_eq_lem_2272 k
        have := j.2
        have := k.2
        have : j.1 ≠ k.1 := fun h => q (Subtype.ext h)
        grind
  · have v := fun i => V i 2 (Or.inl rfl)
    split_ifs
    exacts [v _, C.submodule_lt_lem_4 (C.submodule_lt_lem_4 (C.IsSubmoduleSubmoduleIffPred4 _ (v _)) (C.IsSubmoduleSubmoduleIffPred4 _ (v _))) (C.sup _ fun c => R _)]

end PureShimura.N.A
