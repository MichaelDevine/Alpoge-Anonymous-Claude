module

public import Proofs.Topology.PrimeEventuallyFilter2
public import Proofs.Measure.MeasurableMeasureIntegrableEq13

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs304
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_eq_of_nnreal_lem_15 {L L' : Type*} [aux_sym_7861 L] [aux_sym_7861 L'] {x : aux_sym_6440 L} {y : aux_sym_6440 L'} (h : x.aux_decl_3 = y.aux_decl_3) (A : ℝ≥0) :
    dist x (x.aux_decl_133 A) = dist y (y.aux_decl_133 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, aux_sym_6440.integral_dist_eq_of_nnreal_lem, aux_sym_6440.integral_dist_eq_of_nnreal_lem, h]

theorem le_of_finset_lem_118 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ) (u : M.toAuxStruct26.subalgebraDef_25)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).linearMapDef_4 u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((detFinsetCardDef T z R).aux_sym_228.step a).b q).linearMapDef_4 u ≤ ((detFinsetCardDef T z R).aux_sym_228.step a).b q := by
  refine (aux_ne_zero_lem_566 _ u fun v b => ?_).2.1 _ q
  simp only [detFinsetCardDef, aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs
  · exact le_top
  · exact hu _ (T.equivFin.symm v).2 _
  · exact aux_iff_lem_403.1 fun _ hx =>
      AuxStruct26.Sub.aux_sym_334.2 (funext fun i => by rw [AuxStruct26.Sub.aux_sym_334.1 hx]; exact map_zero _)
theorem le_of_finset_lem_4 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (u : M.toAuxStruct26.subalgebraDef_25)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).linearMapDef_4 u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((auxDef_3380 (AuxNs1460.aux_decl_111 K p) T z f).aux_sym_228.step a).b q).linearMapDef_4 u ≤ ((auxDef_3380 (AuxNs1460.aux_decl_111 K p) T z f).aux_sym_228.step a).b q := by
  refine le_of_finset_lem_118 _ _ _ u (fun v aux_sym_6589 b => ?_) a q
  simp only [Finset.mem_image] at aux_sym_6589
  obtain ⟨w, hw, rfl⟩ := aux_sym_6589
  rw [AuxNs1460.aux_eq_lem_7907, aux_sym_6440.aux_sym_10291 ((AuxNs1460.aux_decl_111 K p).aux_lt_lem_1298 f).ne']
  exact hu w hw _

theorem eventually_filter_le_of_nnreal_lem_2 (hM : M.aux_sym_127 = 1) {α α' : M.F} (h : aux_sym_6440.aux_sym_9799 α α') (ϱ f : ℕ) (b : AuxStruct209 M) {t : ℝ≥0} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (e c : aux_sym_10033.AuxNs66 M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toAuxStruct26.subalgebraDef_25, (∀ S, aux_sym_6440.AuxNs6352 e.z e.z' S → S.linearMapDef_4 u ≤ S) →
        ∀ a q, ((b.step a).b q).linearMapDef_4 u ≤ (b.step a).b q) →
      aux_sym_6440.AuxNs5301 e.z e.z' α → aux_sym_6440.AuxNs5301 e.z e.z' α' → AuxNs2794 e c (fun m => auxDef_3599 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (AuxNs4528.auxDef_6872 (t • b.auxDef_782 (AuxNs1460.aux_decl_111 K p) f) j' (0 : K) (auxDef_3599 p h j' 0 ϱ))
          ((auxDef_3599 p h j' 0 ϱ).aux_sym_10573.aux_sym_4638 (AuxNs4528.auxDef_6872 (t • b.auxDef_782 (AuxNs1460.aux_decl_111 K p) f) j (0 : K) c)) ≤ ε := by
  obtain ⟨A, hA⟩ := ((aux_sym_6440.tendsto_nhds_lem_263 (t • b.auxDef_782 (AuxNs1460.aux_decl_111 K p) f)).eventually_le_const
    (show 0 < ε / 4 by positivity)).exists
  have hη : 0 < ε / (4 * (A + 1)) := by positivity
  have := b.fin.to_subtype
  have all := eventually_all.2 fun X : Set.range b.step =>
    eventually_filter_le_lem_28 (p := p) h ϱ f (X := X) (X.2.elim fun a ha => ha ▸ b.deg a) (pow_pos hη 2)
  filter_upwards [all] with j hj e c τ hτ hb h₁ h₂ hc
  have all' := eventually_all.2 fun X : Set.range b.step =>
    hj X e c τ hτ (fun u hu => X.2.elim fun a ha => ha ▸ hb u hu a) h₁ h₂ hc
  filter_upwards [all'] with j' hj'
  refine (dist_le_of_nnreal_lem_52 hM (η := (ε / (4 * (A + 1))) ^ 2) (fun a => ?_) A).trans ?_
  · have step : (t • b.auxDef_782 (AuxNs1460.aux_decl_111 K p) f).step a = aux_sym_8690.gen _ f (b.step (a / t)) (b.deg _) := aux_sym_6440.aux_sym_10291 ht _ a
    have := hj' ⟨_, a / t, rfl⟩
    rw [← step] at this
    exact this
  · rw [dist_eq_of_nnreal_lem_15 (AuxNs4528.aux_eq_lem_6749 ..),
      dist_eq_of_nnreal_lem_15 (x := aux_sym_3844.AuxStruct334.aux_sym_4638 ..) ((aux_sym_6440.aux_eq_lem_5424 ..).trans (AuxNs4528.aux_eq_lem_6749 ..)),
      Real.sqrt_sq hη.le]
    have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    simp only [NNReal.coe_natCast]
    linarith
end aux_sym_4249.aux_sym_1256.AuxNs304
