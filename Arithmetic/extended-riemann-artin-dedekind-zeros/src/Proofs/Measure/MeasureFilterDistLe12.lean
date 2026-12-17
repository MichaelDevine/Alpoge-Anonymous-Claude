module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureFilterDistLe24
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureSubgroupEventually2
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.General.SqrtNnrealLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureFilterNs29
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

private theorem dist_le_lem_234 {X : Type} [MetricSpace X] [aux_sym_10020 X] (a b : X) : aux_sym_2804 a ≤ aux_sym_2804 b + dist a b := by
  unfold aux_sym_2804
  linarith [dist_triangle a b 0]

private theorem aux_lem_27740 (w : aux_sym_9833.AuxNs1686) (ω : AuxNs26) {p u : w.A.M.F} {R R' B B' δ S : ℝ}
    (hp : IsRat w.d p R B) (hu : IsRat w.d u R' B') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ v, IsRat w.d v (R + R' + 8 * δ) (B + B' + 2000 * S * (2 * S / δ)) ∧ dist v (p ⊞₂ u) ≤ 8 * δ ∧
      ω.AuxNs6603 ((B + B' + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ)) fun P =>
        dist (w.A.auxDef_6224 P v) (w.A.auxDef_6224 P p ⊞₂ w.A.auxDef_6224 P u) ≤ 9 * δ := by
  have hm := aux_eq_lem_4943 w.A
  have h_step_12408 : 0 ≤ R := hp.range.aux_le_lem_111 hm
  have hS0 : 0 < S := by linarith
  obtain ⟨y', z', hy', hz', hfin, hrange, hD, h_step_50292⟩ :=
    w.dist_le_lem_28 (x := p) (x' := u) ⟨p, hp, (dist_self p).le⟩ ⟨u, hu, (dist_self u).le⟩ hδ hS hS'
  have h_step_28654 := aux_sym_6440.dist_le_lem_339 hm y' p
  have h_step_51707 := aux_sym_6440.dist_le_lem_339 hm z' u
  rw [hp.mean, sub_zero] at h_step_28654
  rw [hu.mean, sub_zero] at h_step_51707
  have h_step_47938 : |(y' ⊞₂ z').aux_sym_181| ≤ 4 * δ := by
    rw [aux_sym_6440.aux_eq_lem_2289]
    have := abs_add_le y'.aux_sym_181 z'.aux_sym_181
    linarith
  have hc := AuxNs57.dist_eq_lem_154 (y' ⊞₂ z')
  have h_step_51704 := aux_sym_10020.dist_lem_19 y' z' p u
  refine ⟨(y' ⊞₂ z').aux_sym_2728, ?_, ?_, ?_⟩
  · refine (IsRat.aux_sym_2728 w.aux_sym_8186 hfin hrange).mono ?_ hD
    linarith
  · linarith [dist_triangle (y' ⊞₂ z').aux_sym_2728 (y' ⊞₂ z') (p ⊞₂ u)]
  · have hK : 0 < δ ^ 2 / (8 * S) := by positivity
    refine AuxNs26.AuxNs6603.mono ω (h_step_50292 ω _ hK) le_rfl ?_
    rintro P - ⟨h1, -⟩
    have hsq : 8 * S * (δ ^ 2 / (8 * S)) = δ ^ 2 := by field_simp
    rw [hsq] at h1
    have h_step_48525 : dist (w.A.auxDef_6224 P (y' ⊞₂ z')) (w.A.auxDef_6224 P y' ⊞₂ w.A.auxDef_6224 P z') ≤ δ := by
      nlinarith [dist_nonneg (x := w.A.auxDef_6224 P (y' ⊞₂ z')) (y := w.A.auxDef_6224 P y' ⊞₂ w.A.auxDef_6224 P z')]
    have r1 := aux_lem_20003 P (y' ⊞₂ z').aux_sym_2728 (y' ⊞₂ z')
    have r2 := aux_lem_20003 P y' p
    have aux_sym_1252 := aux_lem_20003 P z' u
    have aux_sym_8663 := aux_sym_10020.dist_lem_19 (w.A.auxDef_6224 P y') (w.A.auxDef_6224 P z') (w.A.auxDef_6224 P p) (w.A.auxDef_6224 P u)
    linarith [dist_triangle4 (w.A.auxDef_6224 P (y' ⊞₂ z').aux_sym_2728) (w.A.auxDef_6224 P (y' ⊞₂ z'))
      (w.A.auxDef_6224 P y' ⊞₂ w.A.auxDef_6224 P z') (w.A.auxDef_6224 P p ⊞₂ w.A.auxDef_6224 P u)]

private theorem dist_le_lem_30 (w : aux_sym_9833.AuxNs1686) (ω : AuxNs26) {N : ℕ} {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ∀ j ≤ N, ∃ p, IsRat w.d p (j * (R + 8 * δ)) (j * (R + 2000 * S * (2 * S / δ))) ∧
      dist p (aux_sym_1256.aux_sym_5842 u j) ≤ j * (8 * δ) ∧
      ω.AuxNs6603 (j * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
        dist (w.A.auxDef_6224 P p) (aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) j) ≤ j * (9 * δ) := by
  have hm := aux_eq_lem_4943 w.A
  have aux_sym_6035 : 0 ≤ δ := hδ.le
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.aux_sym_256 w.aux_sym_8186
    · simp [aux_sym_1256.aux_sym_5842]
    · simpa [aux_sym_1256.aux_sym_5842] using
        AuxNs26.aux_lem_2689 ω (Q := fun P => dist (w.A.auxDef_6224 P 0) 0 ≤ 0) fun P _ => dist_le_lem_199 P
  | succ j ih =>
    intro hj
    obtain ⟨p, hp, hd, hmo⟩ := ih (by omega)
    have h_step_29609 : j < N := by omega
    have h_step_12408 : 0 ≤ R := (hu j h_step_29609).range.aux_le_lem_111 hm
    have h_step_47332 : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast h_step_29609
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hS1 : j * (R + 8 * δ) + 2 * δ ≤ S := by nlinarith
    have hS2 : R + 2 * δ ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    obtain ⟨v, aux_sym_6589, h_step_35170, hvm⟩ := aux_lem_27740 w ω hp (hu j h_step_29609) hδ hS1 hS2
    set H := R + 2000 * S * (2 * S / δ) with hH
    have h_step_8519 : 0 ≤ H := by positivity
    have h_step_416 : 0 < δ ^ 2 / (8 * S) * ω.Λ := mul_pos (by positivity) ω.fld_258
    refine ⟨v, aux_sym_6589.mono (by push_cast; nlinarith) (by push_cast; nlinarith), ?_, ?_⟩
    · have e : aux_sym_1256.aux_sym_5842 u (j + 1) = aux_sym_1256.aux_sym_5842 u j ⊞₂ u j := rfl
      rw [e]
      have := aux_sym_10020.dist_lem_19 p (u j) (aux_sym_1256.aux_sym_5842 u j) (u j)
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle v (p ⊞₂ u j) (aux_sym_1256.aux_sym_5842 u j ⊞₂ u j)]
    · have h_step_45126 : j * H + R + 2000 * S * (2 * S / δ) ≤ N * H := by nlinarith
      have h_step_46906 : (j * H + R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ) ≤
          N * H / (δ ^ 2 / (8 * S) * ω.Λ) := div_le_div_of_nonneg_right h_step_45126 h_step_416.le
      refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω hmo hvm) (by push_cast; nlinarith) ?_
      rintro P - ⟨h1, h2⟩
      have e : aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) (j + 1)  =
          aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) j ⊞₂ w.A.auxDef_6224 P (u j) := rfl
      rw [e]
      have := aux_sym_10020.dist_lem_19 (w.A.auxDef_6224 P p) (w.A.auxDef_6224 P (u j)) (aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) j)
        (w.A.auxDef_6224 P (u j))
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle (w.A.auxDef_6224 P v) (w.A.auxDef_6224 P p ⊞₂ w.A.auxDef_6224 P (u j))
        (aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) j ⊞₂ w.A.auxDef_6224 P (u j))]

private theorem aux_le_lem_7774 (w : aux_sym_9833.AuxNs1686) (ω : AuxNs26) {N : ℕ} (hN : 0 < N) {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ω.AuxNs6603 (N * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
      aux_sym_2804 (aux_sym_1581 (fun i => w.A.auxDef_6224 P (u i)) N) ≤ aux_sym_2804 (aux_sym_1581 u N) + 17 * δ := by
  obtain ⟨p, -, hpd, aux_sym_6094⟩ := dist_le_lem_30 w ω hu hδ hS N le_rfl
  refine AuxNs26.AuxNs6603.mono ω aux_sym_6094 le_rfl ?_
  rintro P - h
  have aux_sym_3331 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : aux_sym_2804 (aux_sym_1581 (fun i => w.A.auxDef_6224 P (u i)) N) =
      (N : ℝ)⁻¹ * aux_sym_2804 (aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) N) := by
    unfold aux_sym_1581; rw [aux_eq_lem_14871]; simp
  have e2 : aux_sym_2804 (aux_sym_1581 u N) = (N : ℝ)⁻¹ * aux_sym_2804 (aux_sym_1256.aux_sym_5842 u N) := by
    unfold aux_sym_1581; rw [aux_eq_lem_14871]; simp
  have a1 := dist_le_lem_234 (aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) N) (w.A.auxDef_6224 P p)
  have a2 := dist_le_lem_234 p (aux_sym_1256.aux_sym_5842 u N)
  rw [(aux_eq_lem_3563 P p).2] at a1
  rw [dist_comm] at a1
  have hb : aux_sym_2804 (aux_sym_1256.aux_sym_5842 (fun i => w.A.auxDef_6224 P (u i)) N) ≤ aux_sym_2804 (aux_sym_1256.aux_sym_5842 u N) + N * (17 * δ) := by
    linarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 aux_sym_3331.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ aux_sym_3331.ne', one_mul] at this
  exact this

private theorem aux_lem_8330 (w : aux_sym_9833.AuxNs1686) (ω : AuxNs26) {v : w.A.M.F} {R B : ℝ} (aux_sym_6589 : IsRat w.d v R B)
    {N : ℕ} (hN : 0 < N) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ u : ℕ → w.A.M.F, (∀ i < N, IsRat w.d (u i) R B) ∧ dist (aux_sym_1581 u N) (aux_sym_10645 v) ≤ ε + 2 * R / Real.sqrt N ∧
      ω.AuxNs6603 σ fun P => dist (aux_sym_1581 (fun i => w.A.auxDef_6224 P (u i)) N) (aux_sym_10645 (w.A.auxDef_6224 P v)) ≤
        ε + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  set Z : aux_sym_1797 → ℕ := fun _ => 0 with h_step_38057
  have aux_sym_5944 : Loc Z := ⟨∅, by intro x y _; rfl⟩
  have h_step_48919 : aux_sym_2804 v ≤ R := (aux_sym_6589.range.aux_sym_9458 (aux_eq_lem_4943 _)).1
  have h_step_12408 : 0 ≤ R := aux_sym_6589.range.aux_le_lem_111 (aux_eq_lem_4943 _)
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.eventually_filter_le_lem_116 aux_sym_5944 v hε2).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.eventually_filter_le_lem_116 aux_sym_5944 (w.A.auxDef_6224 P v) hε2)).exists
  have : Finite (Lift.subgroupFinsetDef_8 Z I) := Lift.of_finset_lem_45 Z I
  let : Fintype (Lift.subgroupFinsetDef_8 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.subgroupFinsetDef_8 Z I) → ℝ := fun θ =>
    dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ v) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.subgroupFinsetDef_8 Z I) → ℝ := fun P θ =>
    dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (w.A.auxDef_6224 P v)) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (w.A.auxDef_6224 P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.dist_le_of_subgroup_lem_2 _ h_step_48919 hN
  have aux_sym_2418 : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.dist_le_of_subgroup_lem_2 _ (by rw [(aux_eq_lem_3563 P v).2]; exact h_step_48919) hN
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (aux_sym_2418 P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.aux_sym_7409, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have h_step_14946 : 0 ≤ R ^ 2 / N := by positivity
  have hu : ∀ i < N, IsRat w.d (Lift.aux_sym_4036 θ v i) R B := fun i hi => by
    unfold Lift.aux_sym_4036
    simp only [hi, ↓reduceDIte]
    exact aux_sym_6589.g w.aux_sym_8186 _
  have hpr : ∀ u : w.A.M.F, aux_decl_921 Z u = aux_sym_10645 u := fun u => aux_eq_lem_8332 0 u
  have h_step_40243 : ∀ P : Nat.Primes, ∀ u : (w.A.res P).M.F, aux_decl_921 Z u = aux_sym_10645 u := fun P u => aux_eq_lem_8332 0 u
  refine ⟨Lift.aux_sym_4036 θ v, hu, ?_, ?_⟩
  · have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_step_7190.le]; ring
    have h₁ : dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ v) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
    have h₂ := hI₀
    rw [hpr] at h₂
    linarith [dist_triangle (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ v) N) (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) v) (aux_sym_10645 v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + (ε / 2) ^ 2 with h_step_26333
    have h_step_4829 : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos h_step_4829 (by positivity)
    have hMk := le_of_sum_lem_38 ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have h_step_44830 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_step_26333, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ (ε / 2) ^ 2 * σ := by positivity
      linarith
    refine AuxNs26.AuxNs6603.mono ω hMk h_step_44830 fun P hP hQ => ?_
    have e : (fun i => w.A.auxDef_6224 P (Lift.aux_sym_4036 θ v i)) = Lift.aux_sym_4036 θ (w.A.auxDef_6224 P v) :=
      funext fun i => Lift.eq_of_subgroup_lem_15 P θ v i
    rw [e]
    have h_step_36861 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_step_7190.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_step_36861]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (w.A.auxDef_6224 P v)) N)
        (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (w.A.auxDef_6224 P v)) ≤ 2 * R / Real.sqrt (N * σ) + ε / 2 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := hQ
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε2.le]
    have h₆ := hIP P hP
    rw [h_step_40243 P] at h₆
    linarith [dist_triangle (aux_sym_1256.aux_sym_1581 (Lift.aux_sym_4036 θ (w.A.auxDef_6224 P v)) N)
      (Lift.subgroupDef_10 (Lift.subgroupFinsetDef_8 Z I) (w.A.auxDef_6224 P v)) (aux_sym_10645 (w.A.auxDef_6224 P v))]

theorem aux_le_lem_4589 (hT : aux_sym_7357.auxDef_12108 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {Γ : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {x : w.A.M.F}
    (hx0 : x.aux_sym_181 = 0) (h_step_51427 : aux_sym_34 X x) {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hxR : w.aux_sym_49 x sc.G sc.G o) :
    sc.ω.AuxNs6603 (aux_sym_7357.aux_decl_302 sc 1) fun P => aux_sym_2804 (aux_sym_10645 (w.A.auxDef_6224 P x)) ≤ 4 * o + aux_sym_7357.aux_decl_302 sc 1 := by
  obtain ⟨y, hy, hyx⟩ := hxR
  obtain ⟨hδ, hN, h_step_45126, aux_sym_4595⟩ := aux_sym_10207.AuxNs6590.aux_lem_3773 hT
  set ε := aux_sym_7357.aux_decl_302 sc 1 with h_step_56105
  set δ := ε / 100 with h_step_16014
  set N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ with h_step_3918
  set S := N * (sc.G + 8 * δ) + sc.G + 2 * δ with hSd
  have hε0 : 0 < ε / 2 := by linarith
  have h_step_6475 : 0 ≤ o := dist_nonneg.trans hyx
  have h_step_3291 : aux_sym_2804 (aux_sym_10645 x) ≤ 0 := by
    have := AuxNs57.aux_le_lem_2125 x
    rw [hx0, abs_zero] at this
    exact this
  have hy0 : aux_sym_2804 (aux_sym_10645 y) ≤ o := by
    have := AuxNs5947.aux_le_lem_2125 y x
    linarith
  obtain ⟨u, hu, hud, hum⟩ := aux_lem_8330 w sc.ω hy hN hε0 hδ
  have h_step_23599 := aux_le_lem_7774 w sc.ω hN hu hδ le_rfl
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hum h_step_23599) h_step_45126 ?_
  rintro P - ⟨h1, h2⟩
  have a1 := AuxNs5947.aux_le_lem_2125 (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P y)
  have a2 := aux_lem_20003 P x y
  have a3 := dist_le_lem_234 (aux_sym_10645 (w.A.auxDef_6224 P y)) (aux_sym_1581 (fun i => w.A.auxDef_6224 P (u i)) N)
  have aux_sym_6438 := dist_le_lem_234 (aux_sym_1581 u N) (aux_sym_10645 y)
  rw [dist_comm] at a3
  rw [dist_comm y x] at hyx
  linarith

end aux_sym_10207.aux_sym_142.MeasureFilterNs29
