import Proofs.LinearRecurrence.CoreArithmeticNs2434LinearRecurrenceEq
import Proofs.CoreArithmetic.LinearRecurrenceNs130IdealIdealScheme
import Proofs.LinearRecurrence.LinearRecurrenceNs130ContMem8

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
open Genus (CoreArithmeticNs2430 CoreArithmeticEchelonNs2)
open LinearRecurrenceNs130 (shift MatrixLinearNs1476)

variable {g n k d : ℕ}

private theorem core_arithmetic_eq_lem_19630 (polynomial_rings_prop_lem_664 : IsLinearRecurrenceExistsPred4) {M : SchemesCurvesNs12 ℂ g n} (hM : M.CoreArithmeticModelNs) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : LinearRecurrenceNs90 k d n}
    (hu : IsLinearRecurrenceEqPred242 M a a' u) (core_arithmetic_eq_lem_15176 : IsLinearRecurrenceEqPred242 M a a' v) : u = v := by
  obtain ⟨w, θ, τ, -, -, -, h⟩ := polynomial_rings_prop_lem_664 g n k d Unit ⊤ M.card_le_of_prime_lem_16 (fun _ => M) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hM, rfl⟩) (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [((h ()).1 u).1 hu, ((h ()).1 v).1 core_arithmetic_eq_lem_15176]

private theorem core_arithmetic_mem_of_cont_lem (polynomial_rings_prop_lem_664 : IsLinearRecurrenceExistsPred4) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {O : Set ℂ} (hO : IsOpen O) (coeff_ne_zero_of_val_lem : O.Nonempty) {G : Finset ℕ} {M : ℂ → SchemesCurvesNs12 ℂ g n}
    (hM : ∀ s ∈ O, (M s).CoreArithmeticModelNs ∧ (M s).card_le_of_prime_lem_16 = G) (hc : ∀ q, ContinuousOn (fun s => (M s).wittSubspaceDef_20 q) O)
    {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ} (hα : ∀ j, ContinuousOn (fun s => α s j) O)
    (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → LinearRecurrenceNs90 k d n, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      IsLinearRecurrenceEqPred242 (M s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := coeff_ne_zero_of_val_lem
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  let M₁ : ℂ × ℂ → SchemesCurvesNs12 ℂ g n := fun p => if p.1 ∈ O then M p.1 else M s₀
  obtain ⟨v, θ, τ, h₁, h₂, h₃, h₄⟩ := polynomial_rings_prop_lem_664 g n k d (ℂ × ℂ) S G M₁ (fun p => (1 - p.2) • α p.1 + p.2 • a)
    (fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p => by
      by_cases hp : p.1 ∈ O
      · simpa [M₁, hp] using hM p.1 hp
      · simpa [M₁, hp] using hM s₀ hs₀)
    (fun q => ContinuousOn.congr (hfst (hc q)) fun p hp => by simp [M₁, hp.1])
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, ?_⟩⟩
  · have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
    have hC : ∀ {F : ℂ × ℂ → ℂ}, F ∈ S → ContinuousAt F (s, l) := fun hF => ContinuousOn.continuousAt hF hn
    exact ((continuousAt_pi.2 fun i => hC (h₁ i)).prodMk (continuousAt_pi.2 fun i => hC (h₂ i))).prodMk
      (continuousAt_pi.2 fun i => (hC (h₃ i).1).prodMk (hC (h₃ i).2))
  · have h := ((h₄ (s, l)).1 (v (s, l))).2 rfl
    simpa [M₁, hs] using h

private theorem abs_not_lem_4 (polynomial_rings_prop_lem_664 : IsLinearRecurrenceExistsPred4) {M : SchemesCurvesNs12 ℂ g n} (hM : M.CoreArithmeticModelNs) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ℂ → LinearRecurrenceNs90 k d n}
    (core_arithmetic_eq_lem_15176 : ∀ l, IsLinearRecurrenceEqPred242 M ((1 - l) • α + l • a) ((1 - l) • α') (v l)) (h0 : (v 0).CoreArithmeticNs3170) :
    {l | ¬(v l).CoreArithmeticNs3170}.Finite := by
  let P : ℂ[X] →ₐ[ℂ] ℂ → ℂ := AlgHom.pi fun l => Polynomial.aeval l
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ P.range := fun c => P.range.algebraMap_mem c
  have hX : (fun l : ℂ => l) ∈ P.range := (AlgHom.mem_range _).2 ⟨X, funext fun l => by simp [P]⟩
  obtain ⟨w, θ, τ, -, -, -, h⟩ := polynomial_rings_prop_lem_664 g n k d ℂ P.range M.card_le_of_prime_lem_16 (fun _ => M) (fun l => (1 - l) • α + l • a)
    (fun l => (1 - l) • α') hk hg hd (fun _ => ⟨hM, rfl⟩) (fun q => hconst _)
    (fun j => add_mem (mul_mem (sub_mem (hconst 1) hX) (hconst (α j))) (mul_mem hX (hconst (a j))))
    fun j => mul_mem (sub_mem (hconst 1) hX) (hconst (α' j))
  have hw : ∀ l, v l = w l := fun l => ((h l).1 (v l)).1 (core_arithmetic_eq_lem_15176 l)
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 θ.2
  have hθ : ∀ l, θ.1 l = q.eval l := fun l => by rw [← hq]; simp [P]
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := fun h₀ => (h 0).2.1.2 (hw 0 ▸ h0) (by rw [hθ, h₀, eval_zero])
  refine (finite_setOfPred_isRoot polynomial_rings_eq_lem_1442).subset fun l hl => ?_
  by_contra hr
  exact hl (hw l ▸ (h l).2.1.1 (by rwa [hθ]))

private theorem core_arithmetic_eq_lem_25238 (p : ℕ → ℂ) (l : ℂ) (y y' : ℂ⸨X⸩) :
    value_2 p ((1 - l) • y + l • y') = (1 - l) * value_2 p y + l * value_2 p y' := by
  have hfin : ∀ z : ℂ⸨X⸩, (Function.support fun j : ℕ => z.coeff (-(j : ℤ)) * p j).Finite := fun z => by
    refine (Set.finite_Iic (-z.order).toNat).subset fun j hj => ?_
    by_contra h
    apply hj
    simp only [Set.mem_Iic, not_le] at h
    show z.coeff (-(j : ℤ)) * p j = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]
  simp only [value_2, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib ((hfin y).subset (Function.support_mul_subset_right _ _))
    ((hfin y').subset (Function.support_mul_subset_right _ _)), mul_finsum, mul_finsum]

private theorem core_arithmetic_eq_lem_7900 (C : CoreArithmeticNs2430 ℂ g) (k : ℕ) (l : ℂ) (b b₁ : Fin k → ℂ) :
    shift C k ((1 - l) • b + l • b₁) = (1 - l) • shift C k b + l • shift C k b₁ := by
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  module

private theorem core_arithmetic_eq_lem_24974 {M : SchemesCurvesNs12 ℂ g n} (l : ℂ) {b b₁ : Fin k → ℂ} {b' : Fin (k + 1) → ℂ}
    {v v₀ v₁ : LinearRecurrenceNs90 k d n} (core_arithmetic_eq_lem_15176 : IsLinearRecurrenceEqPred242 M ((1 - l) • b + l • b₁) ((1 - l) • b') v) (h₀ : IsLinearRecurrenceEqPred242 M b b' v₀)
    (h₁ : IsLinearRecurrenceEqPred242 M b₁ 0 v₁) (i : Fin n) : v.2 i = (1 - l) • v₀.2 i + l • v₁.2 i := by
  have h' : (1 - l) • b' = (1 - l) • b' + l • (0 : Fin (k + 1) → ℂ) := by simp
  rw [core_arithmetic_eq_lem_15176.2 i, h₀.2 i, h₁.2 i, h', core_arithmetic_eq_lem_7900, core_arithmetic_eq_lem_7900, core_arithmetic_eq_lem_25238, core_arithmetic_eq_lem_25238]
  simp

private theorem cont_eq_lem_320 {κ : ℂ × ℂ → ℂ} {v : ℂ × ℂ → LinearRecurrenceNs90 k d n} {x : ℂ × ℂ}
    (hκ : ContinuousAt κ x) (core_arithmetic_eq_lem_15176 : ContinuousAt v x) : ContinuousAt (fun x => LinearRecurrenceNs90.tensorLiouvilleDef_6 (κ x) (v x)) x :=
  (LinearRecurrenceNs130.cont_eq_lem_114 hκ core_arithmetic_eq_lem_15176.fst).prodMk (continuousAt_pi.2 fun i =>
    ((hκ.pow k).mul (continuousAt_pi.1 core_arithmetic_eq_lem_15176.snd i).fst).prodMk ((hκ.pow (k + 1)).mul (continuousAt_pi.1 core_arithmetic_eq_lem_15176.snd i).snd))

private theorem core_arithmetic_prop_lem_3742 (cl : LinearRecurrenceNs130.LinearRecurrenceNs64) (tr : IsMatrixLinearExistsPred6) (hk : 0 < k) (hg : 2 * g ≤ k)
    {M M' : SchemesCurvesNs12 ℂ g n} (hM : M.CoreArithmeticModelNs) (hM' : M'.CoreArithmeticModelNs) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : M.MatrixLinearNs62 M' μ Φ)
    {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : LinearRecurrenceNs90 k d n}
    (hu : IsLinearRecurrenceEqPred242 M' (LinearRecurrenceNs130.idealIdealSchemeDef_32 Φ μ k (shift M.toCoreArithmeticNs2430 k a))
      (LinearRecurrenceNs130.idealIdealSchemeDef_32 Φ μ (k + 1) (shift M.toCoreArithmeticNs2430 (k + 1) a')) u) :
    IsLinearRecurrenceEqPred242 M a a' (u.tensorLiouvilleDef_6 ((μ : ℂ)⁻¹)) := by
  obtain ⟨φ, hφ, h_measurable_hyp_72⟩ := cl.log_sum_ne_zero_lem hM.1 hg a
  obtain ⟨f, hf, hfm⟩ := cl.log_sum_ne_zero_lem hM.1 (hg.trans k.le_succ) a'
  obtain ⟨φ', hφ', h_step_hyp_38766⟩ := LinearRecurrenceNs130.core_arithmetic_eq_lem_3696 cl hM'.1 h.1 h_measurable_hyp_72
  obtain ⟨f', hf', coreArithmeticDef_570⟩ := LinearRecurrenceNs130.core_arithmetic_eq_lem_3696 cl hM'.1 h.1 hfm
  have key := ((tr k d n μ⁻¹ u hk).2.2 g M M' Φ a a' (LinearRecurrenceNs130.idealIdealSchemeDef_32 Φ μ k (shift M.toCoreArithmeticNs2430 k a))
    (LinearRecurrenceNs130.idealIdealSchemeDef_32 Φ μ (k + 1) (shift M.toCoreArithmeticNs2430 (k + 1) a')) hg hM hM' (by rwa [inv_inv])).2
  rw [Units.val_inv_eq_inv_val] at key
  refine key ?_ ?_ hu
  · rw [← hφ, ← hφ']
    have e := congrArg Subtype.val h_step_hyp_38766
    simp only [LinearRecurrenceNs130.IsCoreArithmeticExistsPred410, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  · rw [← hf, ← hf']
    have e := congrArg Subtype.val coreArithmeticDef_570
    simp only [LinearRecurrenceNs130.IsCoreArithmeticExistsPred410, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem linear_recurrence_eq_lem_950 : IsArtinGaloisEqPred394 := by
  intro E polynomial_rings_prop_lem_664 tr ce g n k d N e M M' a a' y hg h_le_hyp_8408 hd hM hb h_step_hyp_58956 hy
  obtain ⟨hN, r, hr, hdiff, hC', Φ, hΦ, hiso⟩ := hM
  have cl := E.val_fld_2524
  have convexMeasureDef_662 := E.val_fld_2382
  have nm := E.val_fld_1196
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  have h_step_hyp_6602 : ∀ m : ℤ, ContinuousOn (fun s : ℂ => s ^ m) (ball 0 r \ {0}) := fun m =>
    continuousOn_id.zpow₀ m fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, (μ : ℂ) = s ^ e ∧ (M (s ^ N)).MatrixLinearNs62 (M' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have h_step_hyp_47320 : ∀ s ∈ ball (0 : ℂ) r \ {0}, (M' s).CoreArithmeticNs1634 := fun s hs => by
    obtain ⟨μ, -, h⟩ := hI s hs
    have h_le_hyp_5110 := hy (s ^ N)
    refine ((tr k d n μ⁻¹ (y (s ^ N)) hk).2.2 g _ _ (Φ s) a a' a a' hg' h_le_hyp_5110.1 (hC' s hs.1).2
      (by rwa [inv_inv])).1.1 ⟨(LinearRecurrenceNs130.LinearRecurrenceNs156.linear_recurrence_iff_lem cl convexMeasureDef_662 nm h_le_hyp_5110.1.1 hk hg' h_le_hyp_5110.2.1.1).1 h_le_hyp_5110.2.2.1.1.1,
        fun i j hij => h_le_hyp_5110.2.2.2 ?_⟩
    show ((y (s ^ N)).2 i).2 = ((y (s ^ N)).2 j).2
    rw [h_le_hyp_5110.2.1.2 i, h_le_hyp_5110.2.1.2 j, hij]
  let z : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ k * ((y (s ^ N)).2 i).1
  let w : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ (k + 1) * ((y (s ^ N)).2 i).2
  have h_norm_le_hyp_160 : ∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0 := fun i => by
    have hp : AnalyticAt ℂ (fun s : ℂ => s ^ N) 0 := analyticAt_id.pow N
    have h0 : (fun s : ℂ => s ^ N) 0 = 0 := zero_pow hN.ne'
    have hs : MeromorphicAt (fun s : ℂ => s ^ e) 0 := analyticAt_id.meromorphicAt.zpow e
    have h₁ : MeromorphicAt (fun s => ((y s).2 i).1) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_step_hyp_58956 i).1
    have h₂ : MeromorphicAt (fun s => ((y s).2 i).2) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_step_hyp_58956 i).2
    exact ⟨(hs.pow k).mul (h₁.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp),
      (hs.pow (k + 1)).mul (h₂.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp)⟩
  have h_diff_on_diff_eventually_hyp : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (M' s).CoreArithmeticNs1634 ∧ Function.Injective fun i => w i s := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
    exact ⟨h_step_hyp_47320 s hs, fun i j hij => (hy (s ^ N)).2.2.2
      (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hs.2)) hij)⟩
  obtain ⟨a₁, u, hu, hgen, hcusp, hnorm, prop_fld_860⟩ := ce g n k d M' r z w hg hr h_le_hyp_8408 hd hdiff hC' hb h_norm_le_hyp_160 h_diff_on_diff_eventually_hyp
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_mem_of_cont_lem polynomial_rings_prop_lem_664 hk hg' hd hO matrix_linear_eq_of_mvpoly_poly_lem_12.exists (M := M') (G := (M' 0).card_le_of_prime_lem_16)
    (fun s hs => ⟨(hC' s hs.1).2, (hC' s hs.1).1⟩) (fun q => (hdiff q).continuousOn.mono sdiff_subset)
    (LinearRecurrenceNs130.cont_eq_of_coeff_lem (C := fun s => (M (s ^ N)).toCoreArithmeticNs2430) hΦ (h_step_hyp_6602 e) a)
    (LinearRecurrenceNs130.cont_eq_of_coeff_lem (C := fun s => (M (s ^ N)).toCoreArithmeticNs2430) hΦ (h_step_hyp_6602 e) a') a₁
  refine ⟨u, ⟨hN, hu, hgen, hcusp, fun p => (v p).tensorLiouvilleDef_6 (p.1 ^ (-e)), ?_⟩, hnorm⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, prop_fld_860] with s hs hcs
  obtain ⟨h_eq_hyp_2950, h_step_hyp_58940, diff_det_eq_of_matrix_lem_6⟩ := hcs
  obtain ⟨μ, hμ, hIs⟩ := hI s hs
  have h_le_hyp_5110 := hy (s ^ N)
  have h_eq_hyp_9376 := (hC' s hs.1).2
  have hκ : (s ^ (-e) : ℂ) = (μ : ℂ)⁻¹ := by rw [zpow_neg, hμ]
  have hκ' : (s ^ (-e) : ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) := by rw [Units.val_inv_eq_inv_val, hκ]
  have h_step_hyp_914 := fun l => (core_arithmetic_eq_lem_15176 s hs l).2
  have h₀ := h_step_hyp_914 0
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  have h₁ := h_step_hyp_914 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h₁
  have hv1 : v (s, 1) = u s := core_arithmetic_eq_lem_19630 polynomial_rings_prop_lem_664 h_eq_hyp_9376 hk hg' hd h₁ h_eq_hyp_2950
  have h_ne_zero_hyp_280 : (v (s, 0)).tensorLiouvilleDef_6 (s ^ (-e)) = y (s ^ N) := by
    rw [hκ]
    refine core_arithmetic_eq_lem_19630 polynomial_rings_prop_lem_664 h_le_hyp_5110.1 hk hg' hd (core_arithmetic_prop_lem_3742 cl tr hk hg' h_le_hyp_5110.1 h_eq_hyp_9376 hIs ?_) h_le_hyp_5110.2.1
    rw [hμ]
    exact h₀
  have mvpoly_poly_supp_mem_lem_114 : ∀ l, (((v (s, l)).tensorLiouvilleDef_6 (s ^ (-e))).PolynomialRingsNs74 ↔ (v (s, l)).PolynomialRingsNs74) ∧
      (((v (s, l)).tensorLiouvilleDef_6 (s ^ (-e))).CoreArithmeticNs3170 ↔ (v (s, l)).CoreArithmeticNs3170) := fun l => by
    rw [hκ']
    exact ⟨(tr k d n μ⁻¹ (v (s, l)) hk).1, (tr k d n μ⁻¹ (v (s, l)) hk).2.1⟩
  have hp0 : ∀ i, (v (s, 0)).2 i = (z i s, w i s) := fun i => by
    have h := congrArg (fun x : LinearRecurrenceNs90 k d n => x.2 i) h_ne_zero_hyp_280
    simp only [LinearRecurrenceNs90.tensorLiouvilleDef_6] at h
    have hs' : (s ^ e) * s ^ (-e) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs.2)]
    simp only [z, w, ← h, ← mul_assoc, ← mul_pow, hs', one_pow, one_mul]
  have matrix_linear_eq_lem_8968 : ∀ l i, (v (s, l)).2 i = (1 - l) • (z i s, w i s) + l • (u s).2 i := fun l i => by
    rw [← hp0, ← hv1]
    exact core_arithmetic_eq_lem_24974 l (h_step_hyp_914 l) h₀ h₁ i
  have hinj : ∀ l, Function.Injective (v (s, l)).2 := fun l i j hij => by
    by_contra coeff_ne_zero_of_val_lem
    apply diff_det_eq_of_matrix_lem_6 i j coeff_ne_zero_of_val_lem
    rw [matrix_linear_eq_lem_8968 l i, matrix_linear_eq_lem_8968 l j] at hij
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    linear_combination (((u s).2 i).2 - ((u s).2 j).2 - (w i s - w j s)) * e₁ +
      (z i s - z j s - (((u s).2 i).1 - ((u s).2 j).1)) * e₂
  have h_step_hyp_22106 : (v (s, 0)).CoreArithmeticNs3170 := (mvpoly_poly_supp_mem_lem_114 0).2.1 (h_ne_zero_hyp_280 ▸ h_le_hyp_5110.2.2.1)
  refine ⟨fun l => ⟨cont_eq_lem_320 (κ := fun p => p.1 ^ (-e))
      (((h_step_hyp_6602 (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl) (core_arithmetic_eq_lem_15176 s hs l).1,
    (mvpoly_poly_supp_mem_lem_114 l).1.2 ⟨(LinearRecurrenceNs130.LinearRecurrenceNs156.linear_recurrence_iff_lem cl convexMeasureDef_662 nm h_eq_hyp_9376.1 hk hg' (h_step_hyp_914 l).1).2 (h_step_hyp_47320 s hs).1, hinj l⟩⟩,
    ?_, h_ne_zero_hyp_280, by rw [← hv1], h_step_hyp_58940⟩
  exact (abs_not_lem_4 polynomial_rings_prop_lem_664 h_eq_hyp_9376 hk hg' hd (v := fun l => v (s, l)) h_step_hyp_914 h_step_hyp_22106).subset fun l hl h =>
    hl ((mvpoly_poly_supp_mem_lem_114 l).2.2 h)

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CoreArithmeticNs2434
