import Proofs.General.AuxLemmas912
import Proofs.NumberField.NumberFieldMvpolyLaurentEq2
import Proofs.NumberField.NumberFieldPlaceValuationEq3
import Proofs.NumberField.NumberFieldPlaceValuationIff7
import Proofs.NumberField.NumberFieldPlaceMvpoly61
import Proofs.NumberField.NumberFieldPlaceMvpolyLt4

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs3968 NumberFieldMvpolyNs28 NumberFieldPlaceNs23 NumberFieldPlaceNs32











set_option maxHeartbeats 800000 in
theorem aux_lem_31372 : auxDef_4131 := by
  intro aux_sym_9549 aux_sym_7091 aux_sym_8326 gb aux_sym_6153 fs inf pointed δ r ε B hδ hε0 aux_sym_3785 h_step_31056 F _ _ hF G x hG hs hx0
  obtain ⟨Δ, hΔ⟩ := aux_sym_8326 δ (by omega)
  have h_step_41509 : G ≠ 0 := by
    rintro rfl
    have := hs F (RingHom.id F) ![1, 0, 0] (by simp) (by simp)
    exact one_ne_zero (congrFun this 0)
  set aux_sym_10862 : G.support → F := fun m => G.coeff m with aux_sym_3576
  have h_step_41708 : 0 ≤ Height.logHeight aux_sym_10862 := Height.logHeight_nonneg _
  have h_step_42921 : 0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have h_step_9775 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (4 : ℝ) ≤ ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have aux_sym_4595 : (0 : ℝ) ≤ (small (aux_sym_2928 δ) : ℝ) := Nat.cast_nonneg _
  by_cases hx : x = 0
  · subst hx
    rw [Height.logHeight_zero, mul_zero]
    have : (0 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε := by nlinarith
    have : (0 : ℝ) ≤ max B 0 + r * (2 * (3 * δ) ^ 7 + 2 * small (aux_sym_2928 δ)) := by positivity
    positivity

  have h_step_4153 : aux_sym_42 Δ G ≠ 0 := ne_zero_of_mvpoly_lem_23 (by omega) hΔ G hG hs
  obtain ⟨X, ρ, h_step_42392, hpc, h_step_52168, h_step_17375⟩ := pointed δ Δ hδ hΔ F G x hG hs hx0 hx
  have h_step_50424 : ∀ f : AbsoluteValue F ℝ, ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) :=
    fun f => coeff_le_lem_2 f G h_step_41509
  choose mF aux_sym_1617 h_step_22443 using h_step_50424
  set a : AbsoluteValue F ℝ → F := fun f => (G.coeff (mF f))⁻¹ with ha
  have hcF : ∀ f, G.coeff (mF f) ≠ 0 := fun f => MvPolynomial.mem_support_iff.mp (aux_sym_1617 f)
  have aux_sym_7119 : ∀ (f : AbsoluteValue F ℝ) m, f (a f * G.coeff m) ≤ 1 := by
    intro f m
    rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (h_step_22443 f m) (f.nonneg _)
  set N : ℕ := 3 * (δ - 1) ^ 2 with hN
  set D : FinitePlace F → F := fun w => aux_sym_42 Δ (C (a w.1) * G) with h_step_7547
  have hD : ∀ w, D w ≠ 0 := fun w => by
    simp only [h_step_7547, eq_of_mvpoly_lem_190 hΔ]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hcF _))) h_step_4153
  have h_step_19628 : ∀ w : FinitePlace F, w (D w) ≤ 1 := fun w =>
    le_of_mvpoly_coeff_lem_3 w.1 (fun s t => w.add_le s t) Δ _ fun m => by rw [coeff_C_mul]; exact aux_sym_7119 w.1 m
  set g := aux_sym_2928 δ with hg
  have h_step_18671 : (small g : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  set S1 : Set (FinitePlace F) := {w | w (small g : F) ≠ 1} with h_step_45583
  set aux_sym_7370 : Set (FinitePlace F) := {w | w (D w) < 1} with h_step_48650
  have hS1 : S1.Finite := FinitePlace.hasFiniteMulSupport h_step_18671
  have hS2 : aux_sym_7370.Finite := by
    have hU : (⋃ m ∈ (G.support : Set (Fin 3 →₀ ℕ)),
        Function.mulSupport fun w : FinitePlace F => w (G.coeff m)).Finite :=
      Set.Finite.biUnion G.support.finite_toSet fun m hm =>
        FinitePlace.hasFiniteMulSupport (MvPolynomial.mem_support_iff.mp (Finset.mem_coe.mp hm))
    refine ((FinitePlace.hasFiniteMulSupport h_step_4153).union hU).subset ?_
    intro w hw
    by_contra h
    have h1 : w (aux_sym_42 Δ G) = 1 := by
      by_contra h'
      exact h (Or.inl h')
    have h2 : ∀ m ∈ G.support, w (G.coeff m) = 1 := fun m hm => by
      by_contra h'
      exact h (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hm) h'))
    have aux_sym_4153 : w (a w.1) = 1 := by
      change w.1 (G.coeff (mF w.1))⁻¹ = 1
      rw [map_inv₀]
      have := h2 _ (aux_sym_1617 w.1)
      change w.1 _ = 1 at this
      rw [this, inv_one]
    have : w (D w) = 1 := by
      change w.1 (aux_sym_42 Δ (C (a w.1) * G)) = 1
      rw [eq_of_mvpoly_lem_190 hΔ, map_mul, map_pow]
      change w (a w.1) ^ _ * w (aux_sym_42 Δ G) = 1
      rw [aux_sym_4153, h1, one_pow, one_mul]
    exact (ne_of_lt hw) this
  set S := (hS1.union hS2).toFinset with h_step_38171
  have h_step_34552 : ∀ w ∉ S, AuxNs919 g (aux_decl_46 X) w.1 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hw
    refine h_step_52168 w (a w.1) (not_not.mp hw.1) (fun m => aux_sym_7119 w.1 m) ?_
    exact le_antisymm (h_step_19628 w) (not_lt.mp hw.2)
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, h_step_42928, hsum⟩ := h_step_31056 F hF (aux_decl_46 X) S hpc h_step_34552

  set φ : F →+* E := algebraMap F E with h_step_6776
  have hφ : Function.Injective φ := φ.injective
  set h_step_15380 : Fin 3 → E := φ ∘ x with h_step_46963
  have hxE : h_step_15380 ≠ 0 := fun h => hx (funext fun i => hφ ((congrFun h i).trans (map_zero φ).symm))
  set aux_sym_3303 : G.support → E := φ ∘ aux_sym_10862 with h_step_5000
  obtain ⟨m0, hm0⟩ := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty] : G.support ≠ ∅)
  have h_step_5022 : aux_sym_3303 ≠ 0 := fun h => (MvPolynomial.mem_support_iff.mp hm0)
    (hφ ((congrFun h ⟨m0, hm0⟩).trans (map_zero φ).symm))
  set aux_sym_9724 := ρ.coeff 0 with h_step_54415
  have h_step_22640 : aux_sym_9724 ≠ 0 := h_step_42392.2.2.2.1.ne_zero
  set aux_sym_7771 := map φ G with h_step_48848
  have hGE : aux_sym_7771.IsHomogeneous δ := hG.map φ
  have h_step_2048 : mvpolyDef_82 aux_sym_7771 := of_ring_hom_lem_72 φ G hs
  have h_step_42873 : ∀ m, aux_sym_7771.coeff m = φ (G.coeff m) := fun m => coeff_map φ G m
  have h_step_10322 : ∀ t : E, aux_sym_42 Δ (C t * aux_sym_7771) = t ^ N * φ (aux_sym_42 Δ G) := fun t => by
    rw [eq_of_mvpoly_lem_190 hΔ, h_step_48848, aux_eq_lem_5541]
  set lx : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ i, f (h_step_15380 i)) with h_step_13788
  set aux_sym_6360 : AbsoluteValue E ℝ → ℝ := fun f => Real.log (⨆ m, f (aux_sym_3303 m)) with hlg
  set aux_sym_7133 : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ (aux_sym_42 Δ G))) with h_step_54600
  set lR : AbsoluteValue E ℝ → ℝ := fun f => Real.log (f (φ aux_sym_9724)) with h_step_35672
  set b : AbsoluteValue E ℝ → ℝ := fun f => N * aux_sym_6360 f - aux_sym_7133 f with hb
  have h_step_388 : ∀ f : AbsoluteValue E ℝ, 0 < ⨆ i, f (h_step_15380 i) := fun f => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxE
    exact lt_of_lt_of_le (f.pos hj) (le_ciSup (f := fun i => f (h_step_15380 i)) (Set.finite_range _).bddAbove j)
  have h_step_23905 : ((δ - 3 : ℕ) : ℝ) = (δ : ℝ) - 3 := by rw [Nat.cast_sub hδ]; norm_num
  have h_step_42370 : (N : ℝ) = 3 * ((δ : ℝ) - 1) ^ 2 := by
    rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ δ)]; ring
  have h_step_7941 : ∀ (f : AbsoluteValue E ℝ) (m₀ : Fin 3 →₀ ℕ), m₀ ∈ G.support →
      (∀ m, f (φ (G.coeff m)) ≤ f (φ (G.coeff m₀))) → (⨆ m, f (aux_sym_3303 m)) = f (φ (G.coeff m₀)) := by
    intro f m₀ hm₀ hmax
    have : Nonempty G.support := ⟨⟨m₀, hm₀⟩⟩
    exact le_antisymm (ciSup_le fun m => hmax m) (le_ciSup (f := fun m : G.support => f (aux_sym_3303 m))
      (Set.finite_range _).bddAbove ⟨m₀, hm₀⟩)

  set C₁ : ℝ := (10 ^ 4 * δ) ^ 2 * 2 ^ (3 * δ) ^ 7 with hC₁
  have hinf : ∀ v : InfinitePlace E, ((δ : ℝ) - 3) * lx v.1 + Real.log (v (μ v)) + lR v.1 + aux_sym_6360 v.1 ≤
      b v.1 / 2 + Real.log C₁ / 2 ∧ -b v.1 ≤ Real.log (2 ^ (3 * δ) ^ 5) := by
    intro v
    obtain ⟨ι, hι⟩ := hμ v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_step_39170, hy1, aux_sym_10234, h_step_4077, h_step_52143, hc, h_step_31711, hH, h_step_47210, aux_sym_8036, heq⟩ :=
      h_step_17375 E v.1 ι (μ v) hι
    have h_step_15802 : aux_sym_7771 ≠ 0 := fun h => h_step_41509 (map_injective φ hφ (by rw [← h_step_48848, h, map_zero]))
    obtain ⟨mv, h_step_27897, h_step_21358⟩ := coeff_le_lem_2 v.1 aux_sym_7771 h_step_15802
    have h_step_8070 : aux_sym_7771.coeff mv ≠ 0 := MvPolynomial.mem_support_iff.mp h_step_27897
    have h_step_16460 : mv ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      exact h_step_8070 (by rw [h_step_42873, h, map_zero])
    have aux_sym_7917 := NumberFieldPlaceNs15.coeff_i_sup_le_of_number_field_lem hδ hΔ gb inf v aux_sym_7771 hGE h_step_2048 (aux_sym_7771.coeff mv)⁻¹
      (inv_ne_zero h_step_8070) (fun m => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (h_step_21358 m) (v.1.nonneg _))
      h_step_15380 hxE X' ρ' c y z n H H' hb' hy1 aux_sym_10234 h_step_4077 h_step_52143 hc h_step_31711 hH h_step_47210 aux_sym_8036 heq
    rw [h_step_10322, map_mul, map_pow] at aux_sym_7917
    have hμ0 : μ v ≠ 0 := hι.1
    have h_step_37854 : 0 < v (aux_sym_7771.coeff mv) := v.pos_iff.mpr h_step_8070
    have hA : 0 < v (aux_sym_7771.coeff mv)⁻¹ := v.pos_iff.mpr (inv_ne_zero h_step_8070)
    have hV : 0 < v (φ (aux_sym_42 Δ G)) := v.pos_iff.mpr ((map_ne_zero φ).mpr h_step_4153)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_step_39170]; exact v.pos_iff.mpr (mul_ne_zero hμ0 ((map_ne_zero φ).mpr h_step_22640))
    have h_step_26212 : Real.log (v (ρ'.coeff 0)) = Real.log (v (μ v)) + lR v.1 := by
      rw [h_step_39170, map_mul, Real.log_mul (v.pos_iff.mpr hμ0).ne' (v.pos_iff.mpr ((map_ne_zero φ).mpr h_step_22640)).ne']
      rfl
    have hsup : (⨆ m, v.1 (aux_sym_3303 m)) = v (aux_sym_7771.coeff mv) := by
      rw [h_step_7941 v.1 mv h_step_16460 fun m => by rw [← h_step_42873, ← h_step_42873]; exact h_step_21358 m, h_step_42873]
      rfl
    have hlg : aux_sym_6360 v.1 = -Real.log (v (aux_sym_7771.coeff mv)⁻¹) := by
      rw [map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have hlb := log_lem_12 (δ - 3) N (h_step_388 v.1) hP hA hV aux_sym_7917.2
    have h_step_6296 := Real.log_le_log (by positivity) aux_sym_7917.1
    rw [Real.log_mul (by positivity) hV.ne', Real.log_pow] at h_step_6296
    rw [h_step_23905] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (h_step_15380 i)) := rfl
    have e2 : aux_sym_7133 v.1 = Real.log (v (φ (aux_sym_42 Δ G))) := rfl
    have aux_sym_7858 : b v.1 = N * aux_sym_6360 v.1 - aux_sym_7133 v.1 := rfl
    have aux_sym_6595 : Real.log C₁ = Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) := rfl
    have aux_sym_8197 : b v.1 = -(N * Real.log (v (aux_sym_7771.coeff mv)⁻¹)) - aux_sym_7133 v.1 := by rw [aux_sym_7858, hlg]; ring
    rw [e1, aux_sym_8197, aux_sym_6595, hlg, e2]
    constructor <;> linarith
  have hbelow : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ aux_sym_279.aux_sym_325 E {w} := by
    intro v
    have : v ∈ aux_sym_279.aux_sym_325 E (Set.univ : Set (FinitePlace F)) := by rw [(aux_sym_7091.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := this
    exact ⟨w, w, rfl, hw⟩
  have aux_sym_6778 := (aux_sym_7091.2.2.1 F E).2.2
  set q : FinitePlace E → ℝ := fun v => ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + aux_sym_6360 v.1 with hq
  set aux_sym_6110 : FinitePlace E → ℝ := fun v => b v.1 with hbF
  have h_step_27853 : ∀ w v, v ∈ aux_sym_279.aux_sym_325 E {w} → aux_sym_6110 v = -Real.log (v (φ (D w))) ∧
      q v ≤ -Real.log (v (φ (D w))) / 2 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0) := by
    intro w v aux_sym_6589
    obtain ⟨ι, hι⟩ := hν v
    obtain ⟨X', ρ', c, y, z, n, H, H', hb', h_step_39170, hy1, aux_sym_10234, h_step_4077, h_step_52143, hc, h_step_31711, hH, h_step_47210, aux_sym_8036, heq⟩ :=
      h_step_17375 E v.1 ι (ν v) hι
    have aux_sym_7917 := AuxNs3794.le_of_number_field_alg_hom_lem_2 hδ hΔ aux_sym_7091 fs aux_sym_6153 w v aux_sym_6589 G hG hs (a w.1) (aux_sym_7119 w.1)
      h_step_15380 hxE X' ρ' c y z hb' hc h_step_31711 h_step_4077 h_step_52143
    have hc0 : φ (G.coeff (mF w.1)) ≠ 0 := (map_ne_zero φ).mpr (hcF _)
    have hpos : 0 < v (φ (G.coeff (mF w.1))) := FinitePlace.pos_iff.mpr hc0
    have h_step_11949 : ∀ m, v (φ (G.coeff m)) ≤ v (φ (G.coeff (mF w.1))) := fun m => by
      have h1 := ((aux_sym_6778 w v aux_sym_6589 (a w.1 * G.coeff m)).1).mpr (aux_sym_7119 w.1 m)
      rw [map_mul, map_mul, map_inv₀, map_inv₀] at h1
      rwa [inv_mul_le_one₀ hpos] at h1
    have hsup : (⨆ m, v.1 (aux_sym_3303 m)) = v (φ (G.coeff (mF w.1))) := h_step_7941 v.1 (mF w.1) (aux_sym_1617 w.1) h_step_11949
    have hA : 0 < v (φ (a w.1)) := by rw [map_inv₀, map_inv₀]; exact inv_pos.mpr hpos
    have hlg : aux_sym_6360 v.1 = -Real.log (v (φ (a w.1))) := by
      rw [map_inv₀, map_inv₀, Real.log_inv, neg_neg]
      exact congrArg Real.log hsup
    have h_step_12390 : ν v ≠ 0 := hι.1
    have hV : 0 < v (φ (aux_sym_42 Δ G)) := FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_step_4153)
    have hP : 0 < v (ρ'.coeff 0) := by
      rw [h_step_39170]; exact FinitePlace.pos_iff.mpr (mul_ne_zero h_step_12390 ((map_ne_zero φ).mpr h_step_22640))
    have h_step_26212 : Real.log (v (ρ'.coeff 0)) = Real.log (v (ν v)) + lR v.1 := by
      rw [h_step_39170, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr h_step_12390).ne'
        (FinitePlace.pos_iff.mpr ((map_ne_zero φ).mpr h_step_22640)).ne']
      rfl
    have h_step_38058 : v (φ (D w)) = v (φ (a w.1)) ^ N * v (φ (aux_sym_42 Δ G)) := by
      change v (φ (aux_sym_42 Δ (C (a w.1) * G))) = _
      rw [eq_of_mvpoly_lem_190 hΔ, map_mul, map_pow, map_mul, map_pow]
    have h_step_23166 : Real.log (v (φ (D w))) = N * Real.log (v (φ (a w.1))) + Real.log (v (φ (aux_sym_42 Δ G))) := by
      rw [h_step_38058, Real.log_mul (by positivity) hV.ne', Real.log_pow]
    have h1 := aux_sym_7917.1
    rw [show v (algebraMap F E (aux_sym_42 Δ (C (a w.1) * G))) = v (φ (a w.1)) ^ N * v (φ (aux_sym_42 Δ G)) from h_step_38058] at h1
    have hlb := log_lem_12 (C := 1) (δ - 3) N (h_step_388 v.1) hP hA hV h1
    rw [h_step_23905, Real.log_one] at hlb
    have e1 : lx v.1 = Real.log (⨆ i, v.1 (h_step_15380 i)) := rfl
    have e2 : aux_sym_7133 v.1 = Real.log (v (φ (aux_sym_42 Δ G))) := rfl
    have aux_sym_7858 : aux_sym_6110 v = N * aux_sym_6360 v.1 - aux_sym_7133 v.1 := rfl
    have aux_sym_755 : q v = ((δ : ℝ) - 3) * lx v.1 + Real.log (v (ν v)) + lR v.1 + aux_sym_6360 v.1 := rfl
    refine ⟨by rw [aux_sym_7858, h_step_23166, hlg, e2]; ring, by rw [aux_sym_755, h_step_23166, e1, hlg]; linarith, fun aux_sym_4074 => ?_⟩
    have h_step_3466 := log_lem_39 (δ - 3) (h_step_388 v.1) hP hA (aux_sym_7917.2 aux_sym_4074)
    rw [h_step_23905] at h_step_3466
    rw [aux_sym_755, e1, hlg]
    linarith

  have h_step_28124 : φ aux_sym_9724 ≠ 0 := (map_ne_zero φ).mpr h_step_22640
  have h_step_44462 : φ (aux_sym_42 Δ G) ≠ 0 := (map_ne_zero φ).mpr h_step_4153
  have hsx : (Function.support fun v : FinitePlace E => lx v.1).Finite := log_i_sup_lem_2 h_step_15380 hxE
  have hsg : (Function.support fun v : FinitePlace E => aux_sym_6360 v.1).Finite := log_i_sup_lem_2 aux_sym_3303 h_step_5022
  have h_step_6090 : (Function.support fun v : FinitePlace E => Real.log (v (ν v))).Finite :=
    h_step_42928.subset fun v aux_sym_6589 h1 => aux_sym_6589 (by show Real.log (v (ν v)) = 0; rw [show v (ν v) = 1 from h1, Real.log_one])
  have h_step_2664 : (Function.support fun v : FinitePlace E => lR v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport h_step_28124).subset fun v aux_sym_6589 h1 =>
      aux_sym_6589 (by change Real.log (v (φ aux_sym_9724)) = 0; rw [show v (φ aux_sym_9724) = 1 from h1, Real.log_one])
  have h_step_33768 : (Function.support fun v : FinitePlace E => aux_sym_7133 v.1).Finite :=
    (FinitePlace.hasFiniteMulSupport h_step_44462).subset fun v aux_sym_6589 h1 =>
      aux_sym_6589 (by change Real.log (v (φ (aux_sym_42 Δ G))) = 0; rw [show v (φ (aux_sym_42 Δ G)) = 1 from h1, Real.log_one])
  have h_step_56158 : (Function.support fun v : FinitePlace E => ((δ : ℝ) - 3) * lx v.1).Finite :=
    hsx.subset (Function.support_mul_subset_right _ _)
  have h_step_7063 : (Function.support fun v : FinitePlace E => (N : ℝ) * aux_sym_6360 v.1).Finite :=
    hsg.subset (Function.support_mul_subset_right _ _)
  have h_step_25224 := (h_step_56158.union h_step_6090).subset (Function.support_add _ _)
  have h_step_30631 := (h_step_25224.union h_step_2664).subset (Function.support_add _ _)
  have hsq : (Function.support q).Finite := (h_step_30631.union hsg).subset (Function.support_add _ _)
  have aux_sym_8090 : (Function.support aux_sym_6110).Finite := (h_step_7063.union h_step_33768).subset (Function.support_sub _ _)
  have h_step_11503 : ∑ᶠ v, q v = ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 + ∑ᶠ v : FinitePlace E, Real.log (v (ν v)) +
      ∑ᶠ v : FinitePlace E, lR v.1 + ∑ᶠ v : FinitePlace E, aux_sym_6360 v.1 := by
    rw [mul_finsum, ← finsum_add_distrib h_step_56158 h_step_6090, ← finsum_add_distrib h_step_25224 h_step_2664, ← finsum_add_distrib h_step_30631 hsg]
  have h_step_9688 : ∑ᶠ v, aux_sym_6110 v = N * ∑ᶠ v : FinitePlace E, aux_sym_6360 v.1 - ∑ᶠ v : FinitePlace E, aux_sym_7133 v.1 := by
    rw [mul_finsum, ← finsum_sub_distrib h_step_7063 h_step_33768]
  have hacc := place_finrank_le_of_number_field_lem_3 aux_sym_7091 q aux_sym_6110 hsq aux_sym_8090 D hD h_step_19628 hS2 (fun w v aux_sym_6589 => (h_step_27853 w v aux_sym_6589).1)
    (fun w v aux_sym_6589 => (h_step_27853 w v aux_sym_6589).2.1) (fun w v aux_sym_6589 => (h_step_27853 w v aux_sym_6589).2.2) ε hε0
  set aux_sym_6119 := ∑ v : InfinitePlace E, (v.mult : ℝ) * lx v.1
  set aux_sym_4592 := ∑ v : InfinitePlace E, (v.mult : ℝ) * aux_sym_6360 v.1
  set aux_sym_7984 := ∑ v : InfinitePlace E, (v.mult : ℝ) * aux_sym_7133 v.1
  set IR := ∑ v : InfinitePlace E, (v.mult : ℝ) * lR v.1
  set h_step_8910 := ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v (μ v))
  set T := ∑ v : InfinitePlace E, (v.mult : ℝ) * b v.1
  set L := Real.log (2 ^ (3 * δ) ^ 5 : ℝ)
  have h_step_2717 : (∑ v : InfinitePlace E, (v.mult : ℝ)) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hT : T = N * aux_sym_4592 - aux_sym_7984 := by
    simp only [T, aux_sym_4592, aux_sym_7984, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hb]; ring
  have h_step_17178 : -(finrank ℚ E * L) ≤ T := by
    rw [← h_step_2717, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by nlinarith [(hinf v).2, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hIq : ((δ : ℝ) - 3) * aux_sym_6119 + h_step_8910 + IR + aux_sym_4592 ≤ T / 2 + finrank ℚ E * (Real.log C₁ / 2) := by
    rw [← h_step_2717, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    nlinarith [(hinf v).1, (Nat.cast_nonneg v.mult : (0 : ℝ) ≤ v.mult)]
  have hhx : Height.logHeight h_step_15380 = aux_sym_6119 + ∑ᶠ v : FinitePlace E, lx v.1 := place_log_eq_lem h_step_15380 hxE
  have h_step_51965 : Height.logHeight aux_sym_3303 = aux_sym_4592 + ∑ᶠ v : FinitePlace E, aux_sym_6360 v.1 := place_log_eq_lem aux_sym_3303 h_step_5022
  have h_step_40546 : IR + ∑ᶠ v : FinitePlace E, lR v.1 = 0 := place_log_eq_zero_lem (φ aux_sym_9724) h_step_28124
  have h_step_5827 : aux_sym_7984 + ∑ᶠ v : FinitePlace E, aux_sym_7133 v.1 = 0 := place_log_eq_zero_lem (φ (aux_sym_42 Δ G)) h_step_44462
  have hex : Height.logHeight h_step_15380 = finrank F E * Height.logHeight x := aux_sym_9549 F E (Fin 3) x
  have h_step_7586 : Height.logHeight aux_sym_3303 = finrank F E * Height.logHeight aux_sym_10862 := aux_sym_9549 F E G.support aux_sym_10862

  set h_step_36588 : ℝ := (finrank F E : ℝ) with h_step_5710
  set aux_sym_5884 : ℝ := (finrank ℚ F : ℝ) with h_step_23571
  set aux_sym_6275 : ℝ := (finrank ℚ E : ℝ) with h_step_9963
  have h_step_28041 : aux_sym_6275 = aux_sym_5884 * h_step_36588 := by
    rw [h_step_9963, h_step_23571, h_step_5710, ← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have h_step_39081 : 0 < h_step_36588 := by rw [h_step_5710]; exact_mod_cast Module.finrank_pos
  set ld := Real.log |(NumberField.discr F : ℝ)| with h_step_30876
  set pS := primeSum_2 ((S : Set (FinitePlace F))) with h_step_26550
  set h_step_26904 := primeSum_2 S1 with h_step_34307
  set h_step_46872 := primeSum_2 {w : FinitePlace F | w (D w) < 1} with h_step_18354
  have hSc : ((S : Set (FinitePlace F))) = S1 ∪ aux_sym_7370 := Set.Finite.coe_toFinset _
  have hpS : pS ≤ h_step_26904 + h_step_46872 := by
    have hU := le_of_number_field_place_lem_12 aux_sym_7091 hS1 hS2
    rw [h_step_26550, hSc]
    exact hU
  have h_step_11036 : h_step_26904 ≤ aux_sym_5884 * Real.log (small g) := place_finrank_le_of_number_field_lem_10 (small g) (Nat.factorial_pos _)
  have h_step_46902 : ∑ᶠ v, aux_sym_6110 v = N * Height.logHeight aux_sym_3303 - T := by
    rw [h_step_9688, h_step_51965, hT]; linear_combination (-1 : ℝ) * h_step_5827
  rw [h_step_46902] at hacc
  have h3 : ((δ : ℝ) - 3) * Height.logHeight h_step_15380 = ((δ : ℝ) - 3) * aux_sym_6119 + ((δ : ℝ) - 3) * ∑ᶠ v : FinitePlace E, lx v.1 := by
    rw [hhx, mul_add]
  have hY : ((δ : ℝ) - 3) * Height.logHeight h_step_15380 + Height.logHeight aux_sym_3303 ≤ T / 2 + aux_sym_6275 * (Real.log C₁ / 2) +
      (1 + ε) * (N * Height.logHeight aux_sym_3303 - T) - h_step_36588 * (1 + ε) * h_step_46872 + h_step_36588 * ((1 + ε) * (pS + ld) + B) := by
    linarith [hIq, hacc, hsum, h_step_40546, h_step_11503, h_step_51965, h3]
  set Z : ℝ := (1 + ε) * N * Height.logHeight aux_sym_10862 + aux_sym_5884 * ((1 / 2 + ε) * L + Real.log C₁ / 2) +
    (1 + ε) * (aux_sym_5884 * Real.log (small g) + ld) + B with aux_sym_5944
  have key : h_step_36588 * (((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight aux_sym_10862) ≤ h_step_36588 * Z := by
    have aux_sym_918 := mul_le_mul_of_nonneg_left h_step_17178 (by positivity : (0 : ℝ) ≤ 1 / 2 + ε)
    have aux_sym_3199 := mul_le_mul_of_nonneg_left hpS (by positivity : (0 : ℝ) ≤ h_step_36588 * (1 + ε))
    have aux_sym_7320 := mul_le_mul_of_nonneg_left h_step_11036 (by positivity : (0 : ℝ) ≤ h_step_36588 * (1 + ε))
    rw [hex, h_step_7586, h_step_28041] at hY
    rw [h_step_28041] at aux_sym_918
    rw [aux_sym_5944]
    ring_nf at hY aux_sym_918 aux_sym_3199 aux_sym_7320 ⊢
    linarith
  have h1 : ((δ : ℝ) - 3) * Height.logHeight x + Height.logHeight aux_sym_10862 ≤ Z := le_of_mul_le_mul_left key h_step_39081

  have h_step_45552 : (1 : ℝ) ≤ (small g : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h_step_54357 : aux_sym_5884 ≤ r := by rw [h_step_23571]; exact_mod_cast hF
  rw [aux_sym_5944, h_step_42370] at h1
  exact aux_lem_19674 δ r hδ ε B hε0 aux_sym_3785 (small g) h_step_45552 _ _ ld aux_sym_5884 h_step_42921 (by positivity) h_step_54357 h1

end aux_sym_5167.aux_sym_7962.AuxNs1513
