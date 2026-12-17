import Mathlib
import Proofs.Convex.ConvexMvpolyPoly5
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

section Shift

variable {κ : Type}

private def mvpolyPolyAlgHomDef_24 (z : κ → ℂ) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial (MvPolynomial κ ℂ) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.C (z i)) * Polynomial.X

private lemma mvpoly_eval_eq_of_complex_lem_20 (z y : κ → ℂ) (t : ℂ) (c : MvPolynomial κ ℂ) :
    MvPolynomial.eval (y + t • z) c = ((mvpolyPolyAlgHomDef_24 z c).map (MvPolynomial.eval y)).eval t := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyAlgHomDef_24]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, ← hp]
    congr 1
    simp [mvpolyPolyAlgHomDef_24]
    ring

private def auxDef_13010 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) :
    Polynomial (MvPolynomial κ ℂ) :=
  ∑ n ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((mvpolyPolyAlgHomDef_24 z (P.coeff n)).coeff k) * Polynomial.X ^ n

private def mvpolyPolyComplexDef_43 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) : ℕ :=
  (Finset.range (P.natDegree + 1)).sup fun n => (mvpolyPolyAlgHomDef_24 z (P.coeff n)).natDegree + 1

private lemma poly_coeff_lt_of_mvpoly_lem_3 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {n : ℕ}
    (hn : n ∈ Finset.range (P.natDegree + 1)) :
    (mvpolyPolyAlgHomDef_24 z (P.coeff n)).natDegree < mvpolyPolyComplexDef_43 z P :=
  Nat.lt_of_succ_le
    (Finset.le_sup (f := fun n => (mvpolyPolyAlgHomDef_24 z (P.coeff n)).natDegree + 1) hn)

private lemma mvpoly_poly_eq_of_complex_lem (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (k : ℕ) (Y : ℂ) :
    aux_sym_7206 (auxDef_13010 z P k) y Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval y ((mvpolyPolyAlgHomDef_24 z (P.coeff n)).coeff k) * Y ^ n := by
  simp [aux_sym_7206, auxDef_13010, Polynomial.map_sum, Polynomial.eval_finsetSum]

private lemma eq_zero_of_mvpoly_poly_lem_8 (z : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) {k : ℕ}
    (hk : mvpolyPolyComplexDef_43 z P ≤ k) : auxDef_13010 z P k = 0 := by
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
    (lt_of_lt_of_le (poly_coeff_lt_of_mvpoly_lem_3 z P hn) hk), map_zero, zero_mul]

private lemma finset_sum_mem_of_mvpoly_lem_7 (z y : κ → ℂ) (P : Polynomial (MvPolynomial κ ℂ)) (t Y : ℂ) :
    aux_sym_7206 P (y + t • z) Y =
      ∑ k ∈ Finset.range (mvpolyPolyComplexDef_43 z P), t ^ k * aux_sym_7206 (auxDef_13010 z P k) y Y := by
  have h1 : aux_sym_7206 P (y + t • z) Y = ∑ n ∈ Finset.range (P.natDegree + 1),
      MvPolynomial.eval (y + t • z) (P.coeff n) * Y ^ n := by
    rw [aux_sym_7206, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp [Polynomial.coeff_map]
  have h2 : ∀ n ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval (y + t • z) (P.coeff n) =
      ∑ k ∈ Finset.range (mvpolyPolyComplexDef_43 z P),
        MvPolynomial.eval y ((mvpolyPolyAlgHomDef_24 z (P.coeff n)).coeff k) * t ^ k := by
    intro n hn
    rw [mvpoly_eval_eq_of_complex_lem_20, Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (poly_coeff_lt_of_mvpoly_lem_3 z P hn))]
    simp [Polynomial.coeff_map]
  rw [h1, Finset.sum_congr rfl fun n hn => by rw [h2 n hn]]
  simp only [mvpoly_poly_eq_of_complex_lem, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => by ring

end Shift

theorem aux_lem_1460 : auxDef_1159 := by
  intro aux_sym_3677 κ _ W T x φ hW hx hinj hφ hP T_sub h_step_45205
  obtain ⟨P, hP0, hP⟩ := hP
  obtain ⟨v0, aux_sym_10642⟩ := h_step_45205
  obtain ⟨n, hn⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra h
    push Not at h
    exact hP0 (Polynomial.ext fun m => by simpa using h m)
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w (P.coeff n) ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (MvPolynomial.funext fun w => by simpa using h w)
  obtain ⟨z, hz⟩ : ∃ z : κ → ℂ, x v0 + z = w := ⟨w - x v0, add_sub_cancel _ _⟩
  have hex : ∃ k, ∃ v ∈ T, (auxDef_13010 z P k).map (MvPolynomial.eval (x v)) ≠ 0 := by
    by_contra h
    push Not at h
    have hw0 : ∀ Y, (P.map (MvPolynomial.eval w)).eval Y = 0 := by
      intro Y
      have h1 := finset_sum_mem_of_mvpoly_lem_7 z (x v0) P 1 Y
      rw [one_smul, hz] at h1
      rw [← aux_sym_7206, h1]
      exact Finset.sum_eq_zero fun k _ => by simp [aux_sym_7206, h k v0 aux_sym_10642]
    have h0 : P.map (MvPolynomial.eval w) = 0 := Polynomial.funext fun Y => by simp [hw0 Y]
    exact hw (by simpa [Polynomial.coeff_map] using congrArg (fun p => p.coeff n) h0)
  classical
  refine ⟨auxDef_13010 z P (Nat.find hex), Nat.find_spec hex, fun v aux_sym_6589 => ?_⟩
  set k := Nat.find hex with hk
  have aux_sym_8976 : ∀ j < k, ∀ Y, aux_sym_7206 (auxDef_13010 z P j) (x v) Y = 0 := by
    intro j hj Y
    have h1 := Nat.find_min hex hj
    push Not at h1
    simp [aux_sym_7206, h1 v aux_sym_6589]
  have h_step_24474 : k < mvpolyPolyComplexDef_43 z P := by
    by_contra h
    push Not at h
    obtain ⟨v', _, aux_sym_8036⟩ := Nat.find_spec hex
    exact aux_sym_8036 (by rw [← hk, eq_zero_of_mvpoly_poly_lem_8 z P h, Polynomial.map_zero])
  have h_step_144 := T_sub aux_sym_6589
  obtain ⟨ψ, hψ, h_step_40989, h_step_32227⟩ := aux_sym_3677 κ x v (hx v h_step_144) (hinj v h_step_144)
  have h_step_39849 : Tendsto (fun t : ℂ => x v + t • z) (𝓝 0) (𝓝 (x v)) := by
    have hc : Continuous fun t : ℂ => x v + t • z := by fun_prop
    simpa using hc.tendsto 0
  have hγ : Tendsto (fun t : ℂ => ψ (x v + t • z)) (𝓝 0) (𝓝 v) := by
    have h1 := hψ.continuousAt.tendsto.comp h_step_39849
    rwa [h_step_40989.self_of_nhds] at h1
  have h_step_11455 : ∀ᶠ t in 𝓝 (0 : ℂ), ψ (x v + t • z) ∈ W := hγ.eventually (hW.mem_nhds h_step_144)
  have h_step_17966 : ∀ᶠ t in 𝓝 (0 : ℂ), x (ψ (x v + t • z)) = x v + t • z := h_step_39849.eventually h_step_32227
  have h_step_8744 : Tendsto (fun t : ℂ => φ (ψ (x v + t • z))) (𝓝 0) (𝓝 (φ v)) :=
    (hφ v h_step_144).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hγ, h_step_11455⟩)
  let h : ℂ → ℂ := fun t => ∑ j ∈ Finset.Ico k (mvpolyPolyComplexDef_43 z P),
    t ^ (j - k) * aux_sym_7206 (auxDef_13010 z P j) (x v) (φ (ψ (x v + t • z)))
  have hmul : ∀ᶠ t in 𝓝 (0 : ℂ), t ^ k * h t = 0 := by
    filter_upwards [h_step_11455, h_step_17966] with t ht hxt
    have h1 := hP _ ht
    rw [hxt, finset_sum_mem_of_mvpoly_lem_7] at h1
    rw [← h1, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) h_step_24474.le,
      Finset.sum_eq_zero fun j hj => by simp [aux_sym_8976 j (Finset.mem_Ico.1 hj).2], zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hj).1]
  have hcont : Tendsto h (𝓝 0) (𝓝 (∑ j ∈ Finset.Ico k (mvpolyPolyComplexDef_43 z P),
      (0 : ℂ) ^ (j - k) * aux_sym_7206 (auxDef_13010 z P j) (x v) (φ v))) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    refine ((continuous_pow _).tendsto 0).mul ?_
    exact ((Polynomial.continuous _).tendsto (φ v)).comp h_step_8744
  have hsum : ∑ j ∈ Finset.Ico k (mvpolyPolyComplexDef_43 z P),
      (0 : ℂ) ^ (j - k) * aux_sym_7206 (auxDef_13010 z P j) (x v) (φ v) =
        aux_sym_7206 (auxDef_13010 z P k) (x v) (φ v) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj hjk
      have hpos : j - k ≠ 0 := by
        have := (Finset.mem_Ico.1 hj).1
        omega
      simp [zero_pow hpos]
    · intro hk'
      exact absurd (Finset.mem_Ico.2 ⟨le_rfl, h_step_24474⟩) hk'
  have aux_sym_6647 : h =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds hmul, self_mem_nhdsWithin] with t ht aux_sym_9449
    exact (mul_eq_zero.1 ht).resolve_left (pow_ne_zero _ aux_sym_9449)
  have hlim := tendsto_nhds_unique (hcont.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' aux_sym_6647.symm)
  rw [hsum] at hlim
  exact hlim

end aux_sym_9078.aux_sym_5475
