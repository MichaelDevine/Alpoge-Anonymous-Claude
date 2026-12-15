module

public import Mathlib

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

def tendstoDef_26 {I : Type*} (𝒰 : Ultrafilter I) (f : I → ℝ) : ℝ := limUnder (𝒰 : Filter I) f

theorem tendsto_eq_lem_214 {I : Type*} (𝒰 : Ultrafilter I) {f : I → ℝ} {C : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), |f i| ≤ C) :
    Tendsto f 𝒰 (𝓝 (tendstoDef_26 𝒰 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (𝒰.map f) (by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [h] with i hi using abs_le.mp hi)
  exact tendsto_nhds_limUnder ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

section
variable {I : Type*} {𝒰 : Ultrafilter I} {f g : I → ℝ}

theorem tensor_liouville_eq_lem_350 {a : ℝ} (h : Tendsto f 𝒰 (𝓝 a)) : tendstoDef_26 𝒰 f = a := h.limUnder_eq

theorem tensor_liouville_eq_lem_56 (h : f =ᶠ[𝒰] g) : tendstoDef_26 𝒰 f = tendstoDef_26 𝒰 g := by
  unfold tendstoDef_26 limUnder
  rw [map_congr h]

@[simp] theorem tensor_liouville_eq_lem_642 (a : ℝ) : tendstoDef_26 𝒰 (fun _ => a) = a := tensor_liouville_eq_lem_350 tendsto_const_nhds
end

private theorem card_norm_le_of_coeff_lem {I : Type*} {l : Filter I} {p : ℕ → I → Prop}
    (hp : ∀ n, ∀ᶠ i in l, p n i) (N : ℕ) : ∀ᶠ i in l, ∀ k ≤ N, p k i :=
  (eventually_all_finite (Set.finite_le_nat N)).2 fun k _ => hp k

theorem core_arithmetic_prop_lem_3372 (𝒰 : Ultrafilter ℕ) (h : (𝒰 : Filter ℕ) ≤ atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter ℕ), p n i) :
    ∃ m : ℕ → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter ℕ), ∀ n ≤ m i, p n i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun n => ∀ k ≤ n, p k i) i, ?_, ?_⟩
  · refine tendsto_atTop.2 fun N => ?_
    filter_upwards [card_norm_le_of_coeff_lem hp N, h (eventually_ge_atTop N)] with i hi hN
    exact Nat.le_findGreatest hN hi
  · filter_upwards [hp 0] with i h0
    exact Nat.findGreatest_spec (P := fun n => ∀ k ≤ n, p k i) (Nat.zero_le i)
      fun k hk => (Nat.le_zero.1 hk) ▸ h0

theorem tensor_liouville_lt_lem_42 {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) :
    ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := by
  refine ⟨fun i => ⨆ (n : ℕ) (_ : ∀ k < n, p k i), (n : ℕ∞), fun n => ?_, fun i n hn => ?_⟩
  · filter_upwards [card_norm_le_of_coeff_lem hp n] with i hi
    exact le_iSup₂ (f := fun (n : ℕ) (_ : ∀ k < n, p k i) => (n : ℕ∞)) n fun k hk => hi k hk.le
  · obtain ⟨j, hj⟩ := lt_iSup_iff.1 hn
    obtain ⟨hj, hnj⟩ := lt_iSup_iff.1 hj
    exact hj n (by exact_mod_cast hnj)

end PlacedTensorLiouville
