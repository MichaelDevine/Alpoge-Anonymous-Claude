import Proofs.CoreArithmetic.GPrimeStruct62

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364)

namespace CoreArithmeticFixNs
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def ArtinGaloisNs22 {A : Type} [Zero A] (x : CoreArithmeticModNs dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.MatrixLinearProductsNs

section Fix
variable (s : CoreArithmeticNs3364) {A : Type} [Zero A]

theorem core_arithmetic_eq_lem_4740 (β : WittSubspaceNs122 dep) (α : ℝ) : ArtinGaloisNs22 (CoreArithmeticNs3364.convex_measure_eq_lem_7024 dep β α : CoreArithmeticModNs dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [CoreArithmeticNs3364.convex_measure_eq_lem_7024])⟩

theorem core_arithmetic_ne_zero_lem_122 (β : WittSubspaceNs122 dep) : (CoreArithmeticNs3364.coreArithmeticDef_504 dep s β : ArtinGaloisJoinNs (CoreArithmeticModNs dep A)).CoreArithmeticNs186 ArtinGaloisNs22 :=
  ⟨core_arithmetic_eq_lem_4740 .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem core_arithmetic_prop_lem_2362 {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    ArtinGaloisNs22 (CoreArithmeticNs3364.core_arithmetic_prop_lem_2 dep s ω γ : CoreArithmeticModNs dep A) := by
  exact ⟨rfl, by simp [CoreArithmeticNs3364.core_arithmetic_prop_lem_2, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem core_arithmetic_eq_lem_21384 (β₀ : WittSubspaceNs122 dep) : (CoreArithmeticNs3364.M dep s : ArtinGaloisJoinNs (CoreArithmeticModNs dep A)).CoreArithmeticNs186 ArtinGaloisNs22 := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold Arithmetic2.G.CoreArithmeticNs3364.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (ArtinGaloisJoinNs.abs_iff_lem_158 ..).2 ⟨core_arithmetic_ne_zero_lem_122 .., List.forall_mem_map.2 fun _ _ => core_arithmetic_ne_zero_lem_122 ..⟩

theorem core_arithmetic_eq_lem_21146 (β₀ : WittSubspaceNs122 dep) : (CoreArithmeticNs3364.CoreArithmeticNs16 dep s : ArtinGaloisJoinNs (CoreArithmeticModNs dep A)).CoreArithmeticNs186 ArtinGaloisNs22 :=
  ⟨core_arithmetic_eq_lem_21384 s β₀, (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem ..).2 ⟨core_arithmetic_prop_lem_2362 s (l := WittSubspaceNs122.core_arithmetic_mem_lem_6 β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => core_arithmetic_eq_lem_4740 ..⟩⟩
end Fix

theorem coprime_abs_sum_eventually_lem {R : ConvexMeasureNs2052} {u v : ℕ → ℕ} (h : (CoreArithmeticNs226.fin u).ArtinGaloisNs2326 R (.fin v)) : (CoreArithmeticNs226.fin v).ArtinGaloisNs2326 R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem core_arithmetic_eq_of_abs_sum_lem_4 {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← core_arithmetic_eq_of_abs_sum_lem_4 F l]; simp

section CombinatoricsGraphNs232
variable {X : WittSubspaceNs304} {R : ConvexMeasureNs2052} {τ : ι → ℝ≥0} (W : CoreArithmeticModNs2 dep X R τ) (s : CoreArithmeticNs3364)

theorem mvpoly_poly_eq_lem_994 {V : Type} (Y : V → ι → convexMeasureDef_58) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := ArtinGaloisJoinNs.matrix_linear_eq_lem_13820 _ _ _

theorem convex_measure_eventually_lem_10 {V : Type} (Y : V → ι → convexMeasureDef_58) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (CoreArithmeticNs3364.M dep s (V := ι → convexMeasureDef_58)).eval W.val ⊓
      W.val (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s (Y z) T θ) ⊔ (CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → convexMeasureDef_58)).eval W.val := rfl

theorem core_arithmetic_le_lem_6164 {V : Type} (Y : V → ι → convexMeasureDef_58) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) :
    W.eval s Y x ≤ (CoreArithmeticNs3364.M dep s (V := ι → convexMeasureDef_58)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem core_arithmetic_prop_lem_210 (β : WittSubspaceNs122 dep) :
    (CoreArithmeticNs3364.M dep s (V := ι → convexMeasureDef_58)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold Arithmetic2.G.CoreArithmeticNs3364.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (ArtinGaloisJoinNs.core_arithmetic_iff_lem_1002 W.val).1
      (le_refl ((ArtinGaloisJoinNs.coreArithmeticDef_104 (CoreArithmeticNs3364.coreArithmeticDef_504 dep s β') (l.map (CoreArithmeticNs3364.coreArithmeticDef_504 dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem core_arithmetic_le_lem_4922 (t : WittSubspaceNs122 dep → ℝ≥0) : (CoreArithmeticNs3364.M dep s (V := ι → convexMeasureDef_58)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => core_arithmetic_prop_lem_210 W s β

theorem core_arithmetic_mem_lem_1204 {z} (hz : MatrixLinearNs106 R τ z) {x : ArtinGaloisJoinNs (CoreArithmeticModNs dep (ι → convexMeasureDef_58))} (hx : x.CoreArithmeticNs186 ArtinGaloisNs22) :
    x.eval W.val ∈ W.Tight z := by
  refine ArtinGaloisJoinNs.CoreArithmeticNs186.core_arithmetic_le_lem_10 _ (W.prop_fld_1666 z hz) (W.prop_fld_892 z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.convex_measure_mem_lem_66 ⟨z, σ, t, β⟩ hz hp

theorem core_arithmetic_prop_lem_3138 {z : ι → convexMeasureDef_58} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s z T θ).MatrixLinearProductsNs :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem core_arithmetic_mem_lem_182 {z : ι → convexMeasureDef_58} (hz : MatrixLinearNs106 R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s z T θ) ∈ W.Tight z :=
  W.convex_measure_mem_lem_66 _ hz (core_arithmetic_prop_lem_3138 s hl hd θ)

section MatrixLinearNs1568
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R) (hg : 0 ≤ g)
include hu hg

theorem core_arithmetic_le_lem_4464 {S S' : W.𝔏} (h : S ≤ S') : W.primeDef_258 u g S S' ≤ 0 := by
  simpa only [ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 h, mul_zero] using W.convex_measure_le_lem_498 u g S S' hu hg

theorem core_arithmetic_le_lem_1218 {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.primeDef_258 u g S₁ S' ≤ W.primeDef_258 u g S₂ S' := by
  linarith [W.convex_measure_le_lem_3112 u g S₁ S₂ S' hu hg, core_arithmetic_le_lem_4464 hu hg h]

theorem core_arithmetic_eq_zero_lem_232 (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.primeDef_258 u g S S₂ ≤ W.primeDef_258 u g S S₁ := by
  linarith [W.convex_measure_le_lem_3112 u g S S₁ S₂ hu hg, core_arithmetic_le_lem_4464 hu hg h]
end MatrixLinearNs1568

theorem core_arithmetic_le_lem_2182 {V : Type} (Y : V → ι → convexMeasureDef_58) (z o : V) {ϖ : ι} (h_lin_indep_not_hyp : dep ϖ = 1) (β₀ : WittSubspaceNs122 dep)
    (h0 : MatrixLinearNs106 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
    (hd : 0 < (CoreArithmeticNs226.fin u).depth R) (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : MatrixLinearNs106 R τ (Y z))
    (e : Y z ϖ = IsAbelianHeightsLePred24 u) :
    W.primeDef_258 u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.convex_measure_le_lem_744.le
  have hϖ : 0 < dep ϖ := by omega
  have h_mem_hyp_4360 : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.primeDef_258 u (g * s.N) (W.val (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s (Y z) {ϖ} θ))
      (W.val (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((absDef dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ h_lin_indep_not_hyp hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (absDef dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = absDef dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [convex_measure_eventually_lem_10 W s, convex_measure_eventually_lem_10 W s, ho]
  have core_arithmetic_eq_lem_10966 : ∀ {w}, MatrixLinearNs106 R τ w → (CoreArithmeticNs3364.M dep s (V := ι → convexMeasureDef_58)).eval W.val ∈ W.Tight w :=
    fun hw => core_arithmetic_mem_lem_1204 W hw (core_arithmetic_eq_lem_21384 s β₀)
  have h_mem_hyp_1224 : ∀ {w}, MatrixLinearNs106 R τ w → (CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → convexMeasureDef_58)).eval W.val ∈ W.Tight w :=
    fun hw => core_arithmetic_mem_lem_1204 W hw (core_arithmetic_eq_lem_21146 s β₀)
  set M := (CoreArithmeticNs3364.M dep s (V := ι → convexMeasureDef_58)).eval W.val
  set O := (CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → convexMeasureDef_58)).eval W.val
  set h_eq_hyp_7354 := W.val (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s (Y z) {ϖ} θ)
  set Y' := W.val (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s 0 {ϖ} (g + θ))
  have split := W.convex_measure_le_lem_1374 u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ h_eq_hyp_7354)
    (W.prop_fld_892 _ hz _ (core_arithmetic_eq_lem_10966 hz) _ (core_arithmetic_mem_lem_182 W s hz h_mem_hyp_4360 hϖ θ)) O (h_mem_hyp_1224 hz)
  have meet := W.convex_measure_le_lem_662 u _ 0 (M ⊓ h_eq_hyp_7354) hu hG h0 M (core_arithmetic_eq_lem_10966 h0) Y' (core_arithmetic_mem_lem_182 W s h0 h_mem_hyp_4360 hϖ _)
  linarith [core_arithmetic_le_lem_4464 hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), core_arithmetic_le_lem_4464 hu hG (inf_le_left : M ⊓ h_eq_hyp_7354 ≤ M),
    core_arithmetic_eq_zero_lem_232 hu hG (M ⊓ h_eq_hyp_7354) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    core_arithmetic_le_lem_1218 hu hG (inf_le_right : M ⊓ h_eq_hyp_7354 ≤ h_eq_hyp_7354) Y']

theorem norm_iff_lem {V : Type} (Y : V → ι → convexMeasureDef_58) (z o : V) {ϖ : ι} (h_lin_indep_not_hyp : dep ϖ = 1) (β₀ : WittSubspaceNs122 dep)
    (h0 : MatrixLinearNs106 R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R)
    (hd : 0 < (CoreArithmeticNs226.fin u).depth R) (h2 : 2 * (CoreArithmeticNs226.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : MatrixLinearNs106 R τ (Y z))
    (e : Y z ϖ = IsAbelianHeightsLePred24 u) {S P K : W.𝔏} (polynomial_rings_iff_lem_474 : P ∈ W.Tight 0)
    (h_mem_hyp_1224 : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (MatrixLinearSpanNs2 : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.primeDef_258 u (g * s.N) S K ≤
      (CoreArithmeticNs226.fin u).depth R * (g * s.N) * (ConvexMeasureNs2062.rel S P + ConvexMeasureNs2062.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.convex_measure_le_lem_744.le
  have con := core_arithmetic_le_lem_2182 W s Y z o h_lin_indep_not_hyp β₀ h0 ho θ hu hd h2 hg hz e
  linarith [core_arithmetic_eq_zero_lem_232 hu hG S MatrixLinearSpanNs2, W.convex_measure_le_lem_662 u _ 0 S hu hG h0 P polynomial_rings_iff_lem_474 _ h_mem_hyp_1224, W.convex_measure_le_lem_498 u _ S P hu hG,
    W.convex_measure_le_lem_3112 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.convex_measure_le_lem_498 u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end CombinatoricsGraphNs232
end CoreArithmeticFixNs

theorem core_arithmetic_lt_lem_894 (X : WittSubspaceNs304) : CoreArithmeticNs1428 X := by
  intro R ι _ _ dep τ W s k V Y o small r coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hτ hadm h_mem_hyp_2608 h_step_hyp_47216 hS hK hω matrix_linear_eq_lem_8968 h_eq_hyp_6708
  have h_step_hyp_4554 : ∀ l, 0 < dep l := fun l => (h_lin_indep_not_hyp l).1
  obtain ⟨l₀⟩ := coeff_ne_zero_of_val_lem
  have β₀ : WittSubspaceNs122 dep := ⟨(l₀, 0), h_step_hyp_4554 l₀⟩
  have h0 : MatrixLinearNs106 R τ 0 := by rw [← h_mem_hyp_2608]; exact hadm o
  have hN := s.convex_measure_le_lem_744
  have h_step_hyp_60490 : ∀ a : CoreArithmeticNs2806 ι V, a.ConvexMeasureSitesNs2 k → a.ArtinGaloisNs846 small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok core_arithmetic_prop_lem_2620
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [CoreArithmeticFixNs.convex_measure_eventually_lem_10 W s]
      exact W.prop_fld_1666 0 h0 _ (W.prop_fld_892 0 h0 _ (CoreArithmeticFixNs.core_arithmetic_mem_lem_1204 W h0 (CoreArithmeticFixNs.core_arithmetic_eq_lem_21384 s β₀)) _
        (W.core_arithmetic_mem_lem_1320 (CoreArithmeticNs3364.sum_ne_zero_of_abs_lem dep s (Y v) T θ) (h_step_hyp_47216 v core_arithmetic_prop_lem_2620) (CoreArithmeticFixNs.core_arithmetic_prop_lem_3138 s hl (h_step_hyp_4554 l) θ))) _
        (CoreArithmeticFixNs.core_arithmetic_mem_lem_1204 W h0 (CoreArithmeticFixNs.core_arithmetic_eq_lem_21146 s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have h_ne_zero_hyp_608 : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact CoreArithmeticFixNs.core_arithmetic_mem_lem_1204 W h0 (x := CoreArithmeticNs3364.S dep s (absDef_576 Y (.c ω γ)))
        ⟨⟨CoreArithmeticFixNs.core_arithmetic_eq_lem_21384 s β₀, CoreArithmeticFixNs.core_arithmetic_prop_lem_2362 s h_ne_zero_hyp_608 (h_step_hyp_4554 l) γ⟩, CoreArithmeticFixNs.core_arithmetic_eq_lem_21146 s β₀⟩
  have convexMeasureDef_648 : ∀ x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (fun a => a.ConvexMeasureSitesNs2 k ∧ a.ArtinGaloisNs846 small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [CoreArithmeticFixNs.mvpoly_poly_eq_lem_994 W s Y x]
      exact ArtinGaloisJoinNs.CoreArithmeticNs186.core_arithmetic_le_lem_10 _ (W.prop_fld_1666 0 h0) (W.prop_fld_892 0 h0) (hx.mono fun a ha => h_step_hyp_60490 a ha.1 ha.2)
  obtain ⟨hKc, h_le_hyp_832⟩ := (ArtinGaloisJoinNs.polynomial_rings_eq_of_abs_lem _ _ _).1 hK
  obtain ⟨-, ⟨h_step_hyp_51640, h_step_hyp_37782⟩, h_le_hyp_8336, -⟩ := hKc.1
  have prop_fld_754 : r.ω ≠ 0 := fun e => by rw [e] at h_step_hyp_37782; norm_num at h_step_hyp_37782
  obtain ⟨⟨h_le_hyp_13528, h_norm_hyp_30⟩, -, -⟩ := hS
  have hz := hadm r.z
  have coeffSumDef_6 : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [CoreArithmeticFixNs.convex_measure_eventually_lem_10 W s]
    exact W.prop_fld_1666 _ hz _ (W.prop_fld_892 _ hz _ (CoreArithmeticFixNs.core_arithmetic_mem_lem_1204 W hz (CoreArithmeticFixNs.core_arithmetic_eq_lem_21384 s β₀)) _
      (CoreArithmeticFixNs.core_arithmetic_mem_lem_182 W s hz h_norm_hyp_30 (h_step_hyp_4554 h_le_hyp_13528) _)) _ (CoreArithmeticFixNs.core_arithmetic_mem_lem_1204 W hz (CoreArithmeticFixNs.core_arithmetic_eq_lem_21146 s β₀))
  have hsup := (ArtinGaloisJoinNs.core_arithmetic_iff_lem_1010 (fun a => W.eval s Y (.atom a)) (x₀ := ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [CoreArithmeticFixNs.mvpoly_poly_eq_lem_994 W s Y (r.K o)]
    exact hsup.1
  have h_eq_hyp_168 : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (CoreArithmeticFixNs.core_arithmetic_le_lem_6164 W s Y _) (CoreArithmeticFixNs.core_arithmetic_le_lem_6164 W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have lin_indep_submodule_disjoint_exists_lem : Pairwise fun f f' : Fin r.pl.length =>
      (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z r.pl[f].ϖ)).ArtinGaloisNs2326 R (.fin (coreArithmeticDef_1856 Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 h_eq_hyp_6708 i j i.2 j.2 h
    · exact CoreArithmeticFixNs.coprime_abs_sum_eventually_lem (List.pairwise_iff_getElem.1 h_eq_hyp_6708 j i j.2 i.2 h)
  have L := W.sum_le_lem_1176 (κ := Fin r.pl.length) (fun f => coreArithmeticDef_1856 Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(matrix_linear_eq_lem_8968 _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (matrix_linear_eq_lem_8968 _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    lin_indep_submodule_disjoint_exists_lem hz hω prop_fld_754 (mul_nonneg h_le_hyp_8336 hN.le) coeffSumDef_6 (convexMeasureDef_648 _ hK)
    ((CoreArithmeticFixNs.core_arithmetic_le_lem_6164 W s Y _).trans (CoreArithmeticFixNs.core_arithmetic_le_lem_4922 W s _)) h_eq_hyp_168
  have card_le_lem_860 : ∀ f : Fin r.pl.length, W.primeDef_258 (coreArithmeticDef_1856 Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨core_arithmetic_eq_lem_3242, hg, hpos, h_step_hyp_7150, h_mem_hyp_2994, h2⟩ := matrix_linear_eq_lem_8968 _ mem
    have h_eq_hyp_4406 := h_le_hyp_832 _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = IsAbelianHeightsLePred24 (coreArithmeticDef_1856 Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have MatrixLinearSpanNs2 : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [CoreArithmeticFixNs.mvpoly_poly_eq_lem_994 W s Y r.pl[f].P, CoreArithmeticFixNs.mvpoly_poly_eq_lem_994 W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact CoreArithmeticFixNs.norm_iff_lem W s Y r.z o core_arithmetic_eq_lem_3242 β₀ h0 h_mem_hyp_2608 r.θ h_step_hyp_7150 h_mem_hyp_2994 h2 hg hz e (convexMeasureDef_648 _ h_eq_hyp_4406.1) (convexMeasureDef_648 _ h_eq_hyp_4406.2) MatrixLinearSpanNs2
  have L2 := L.trans (Finset.sum_le_sum fun f _ => card_le_lem_860 f)
  have e1 : ∑ f : Fin r.pl.length, (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← CoreArithmeticFixNs.core_arithmetic_eq_of_abs_sum_lem_4 (fun f => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R * f.g *
        (ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← CoreArithmeticFixNs.core_arithmetic_eq_of_abs_sum_lem_4 (fun f => (CoreArithmeticNs226.fin (coreArithmeticDef_1856 Y r.z f.ϖ)).depth R * f.g *
        (ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ConvexMeasureNs2062.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end Arithmetic2.G
