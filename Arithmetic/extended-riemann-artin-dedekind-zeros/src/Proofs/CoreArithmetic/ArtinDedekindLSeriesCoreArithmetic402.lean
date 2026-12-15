module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticMem
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesPrimeExists28
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesConvexMeasureEq

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module

namespace CoreArithmeticNs2222

variable {G : Type*} [Group G] [Fintype G]

noncomputable def coreArithmeticDef_402 (H : Subgroup G) (g : G) : ℤ :=
  ((core_arithmetic_eq_lem_6228 H g).choose : ℤ)

theorem core_arithmetic_eq_lem_8448 (H : Subgroup G) (g : G) : ((coreArithmeticDef_402 H g : ℤ) : ℂ) = artinGaloisDef_1276 H 1 g := by
  rw [coreArithmeticDef_402, Int.cast_natCast]
  exact (core_arithmetic_eq_lem_6228 H g).choose_spec.symm

def complex_analytic_eq_lem_98 (G : Type*) [Group G] [Fintype G] : Set (G → ℤ) :=
  {f | ∃ H : Subgroup G, CoreArithmeticNs1184 H ∧ f = coreArithmeticDef_402 H}

theorem core_arithmetic_prop_lem_1154 {H L : Subgroup G} (hH : CoreArithmeticNs1184 H) (hL : L ≤ H) :
    CoreArithmeticNs1184 L :=
  CoreArithmeticNs1184.core_arithmetic_prop_of_surj_lem (hH.convex_measure_eq_lem_4 (L.subgroupOf H))
    (Subgroup.subgroupOfEquivOfLe hL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hL).surjective

theorem sum_mem_lem_440 {ι : Type} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, CoreArithmeticNs1184 (L i)) : (∑ i, coreArithmeticDef_402 (L i)) ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G) :=
  sum_mem fun i _ => AddSubgroup.subset_closure ⟨L i, hL i, rfl⟩

theorem core_arithmetic_exists_lem_568 {a b : G → ℤ} (ha : a ∈ complex_analytic_eq_lem_98 G) (hb : b ∈ complex_analytic_eq_lem_98 G) :
    a * b ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G) := by
  obtain ⟨H, hH, rfl⟩ := ha
  obtain ⟨K, -, rfl⟩ := hb
  obtain ⟨ι, _, L, h_step_hyp_14410, mvpoly_poly_tot_deg_le_lem_206⟩ := sum_eq_lem_506 H K
  have key : coreArithmeticDef_402 H * coreArithmeticDef_402 K = ∑ i, coreArithmeticDef_402 (L i) := by
    funext g
    apply Int.cast_injective (α := ℂ)
    simp only [Pi.mul_apply, Finset.sum_apply, Int.cast_mul, Int.cast_sum, core_arithmetic_eq_lem_8448]
    exact mvpoly_poly_tot_deg_le_lem_206 g
  rw [key]
  exact sum_mem_lem_440 L fun i => core_arithmetic_prop_lem_1154 hH (h_step_hyp_14410 i)

theorem core_arithmetic_mem_lem_504 {a b : G → ℤ} (ha : a ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G))
    (hb : b ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G)) : a * b ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G) := by
  have hgen : ∀ x ∈ complex_analytic_eq_lem_98 G, ∀ y ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G),
      x * y ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G) := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact core_arithmetic_exists_lem_568 hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact hgen x hx b hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem core_arithmetic_mem_lem_572 : (1 : G → ℤ) ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G) := by
  by_contra h1
  obtain ⟨x, p, hp, hdvd⟩ :=
    prime_exists_lem_28 (AddSubgroup.closure (complex_analytic_eq_lem_98 G)) (fun a ha b hb => core_arithmetic_mem_lem_504 ha hb) h1
  obtain ⟨H, m, hH, hm, matrix_linear_eq_lem_7668⟩ := core_arithmetic_exists_of_prime_lem_16 x p hp
  have hmem : coreArithmeticDef_402 H ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G) :=
    AddSubgroup.subset_closure ⟨H, hH, rfl⟩
  have zmodDef_48 : coreArithmeticDef_402 H x = m := by
    apply Int.cast_injective (α := ℂ)
    rw [core_arithmetic_eq_lem_8448, hm]
    exact (Int.cast_natCast m).symm
  have hpx := hdvd _ hmem
  rw [zmodDef_48] at hpx
  exact matrix_linear_eq_lem_7668 (Int.natCast_dvd_natCast.mp hpx)

theorem sum_exists_lem_36 {f : G → ℤ} (hf : f ∈ AddSubgroup.closure (complex_analytic_eq_lem_98 G)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, CoreArithmeticNs1184 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * artinGaloisDef_1276 (H i) 1 g = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, hH, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => H, fun _ => 1, fun _ => hH,
      fun g => by simp [core_arithmetic_eq_lem_8448]⟩
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun g => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, H₁, a₁, hq₁, hs₁⟩ := h₁
    obtain ⟨ι₂, _, H₂, a₂, hq₂, hs₂⟩ := h₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim H₁ H₂, Sum.elim a₁ a₂, fun i => ?_, fun g => ?_⟩
    · rcases i with i | i
      exacts [hq₁ i, hq₂ i]
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (hs₁ g) (hs₂ g)).trans ?_
      rw [Pi.add_apply, Int.cast_add]
  | neg f _ h =>
    obtain ⟨ι, _, H, a, hq, hs⟩ := h
    refine ⟨ι, inferInstance, H, fun i => -a i, hq, fun g => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, ← hs g, ← Finset.sum_neg_distrib]
    simp

end CoreArithmeticNs2222

theorem sum_eq_lem_926 (G : Type*) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, CoreArithmeticNs1184 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * artinGaloisDef_1276 (H i) 1 g = 1 := by
  obtain ⟨ι, hι, H, a, hq, hs⟩ :=
    CoreArithmeticNs2222.sum_exists_lem_36 (CoreArithmeticNs2222.core_arithmetic_mem_lem_572 (G := G))
  exact ⟨ι, hι, H, a, hq, fun g => by rw [hs g]; simp⟩

end ArtinDedekindLSeries
