import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureFinrankLinearMapEqZero
import Proofs.Matrix.MatrixComplexAnalyticEq
import Proofs.Matrix.MatrixSubmoduleLinIndep5

open MeasureTheory Metric Set Filter Topology Complex Module
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459

open MatrixSubmoduleNs14

private lemma sum_eq_lem_153 {N : ℕ} {ι : Type} [Fintype ι] (e : ι → AuxStruct22 N → ℝ) (p : ι → ℝ) (y V : AuxStruct22 N)
    (he : ∀ i, ContDiffAt ℝ 2 (e i) y) :
    aux_sym_3547 (fun z => ∑ i, p i * e i z) y V = ∑ i, p i * aux_sym_3547 (e i) y V := by
  have hd : ∀ᶠ z in 𝓝 y, ∀ i, DifferentiableAt ℝ (e i) z := by
    rw [eventually_all]
    intro i
    filter_upwards [(he i).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => ∑ i, p i * e i z) =ᶠ[𝓝 y] fun z => ∑ i, p i • fderiv ℝ (e i) z := by
    filter_upwards [hd] with z hz
    exact (HasFDerivAt.fun_sum fun i _ => ((hz i).hasFDerivAt.const_mul (p i))).fderiv
  have h2 : HasFDerivAt (fun z => ∑ i, p i • fderiv ℝ (e i) z) (∑ i, p i • fderiv ℝ (fderiv ℝ (e i)) y) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (p i)
  simp only [aux_sym_3547, h1.fderiv_eq, h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib.symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma of_complex_analytic_lem_20 {N n : ℕ} {ψ : AuxStruct22 N → ℝ} (hψ : auxDef_262 ψ) {χ : AuxStruct22 n → AuxStruct22 N}
    {t : AuxStruct22 n} (hχ : AnalyticAt ℂ χ t) (h0 : χ t ≠ 0) : ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
  ((hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0))).comp t
    ((hχ.contDiffAt (n := ∞)).restrict_scalars ℝ)

private lemma deriv_eq_of_complex_lem_13 {N : ℕ} {h : AuxStruct22 N → ℝ} (hh : auxDef_262 h) {c : ℂ} (hc : c ≠ 0)
    {x : AuxStruct22 N} (hx : x ≠ 0) (W : AuxStruct22 N) : fderiv ℝ h x W = fderiv ℝ h (c • x) (c • W) := by
  let M : AuxStruct22 N →L[ℝ] AuxStruct22 N := (c • ContinuousLinearMap.id ℂ (AuxStruct22 N)).restrictScalars ℝ
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hd : DifferentiableAt ℝ h (c • x) :=
    ((hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hcx)).differentiableAt (by simp))
  have H : HasFDerivAt (h ∘ M) ((fderiv ℝ h (c • x)).comp M) x :=
    (show HasFDerivAt h (fderiv ℝ h (c • x)) (M x) from hd.hasFDerivAt).comp x M.hasFDerivAt
  have he : h ∘ M = h := funext fun z => by simpa [M] using hh.2 c z hc
  rw [he] at H
  rw [H.fderiv]
  simp [M]

private lemma complex_deriv_lem_139 {N n : ℕ} (C : Cone N n) {χ : AuxStruct22 n → AuxStruct22 N} {t : AuxStruct22 n}
    (hF : C.AuxNs564 (χ t) (complexDerivDef_41 χ t)) (e : AuxStruct22 n) : C.AuxNs410 (χ t) (fderiv ℂ χ t e) := by
  intro j
  have he : e = ∑ k, e k • aux_decl_1015 k := by
    ext m
    simp [aux_decl_1015, Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul]
  have := hF.2.1 k.succ j
  simp only [complexDerivDef_41, Fin.cons_succ] at this
  rw [this, smul_zero]

private noncomputable def sumDef_154 {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) (y : AuxStruct22 N) : ℝ :=
  ∑ i, p i * complexDef_178 i y

private lemma aux_lem_4541 {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) :
    auxDef_262 (sumDef_154 p) := by
  refine ⟨ContDiffOn.sum fun i _ => contDiffOn_const.mul (aux_lem_2870 i).1, fun c y hc => ?_⟩
  simp [sumDef_154, (aux_lem_2870 _).2 c y hc]

private lemma aux_lem_5155 {N : ℕ} {f g : AuxStruct22 N → ℝ} (hf : auxDef_262 f) (hg : auxDef_262 g) :
    auxDef_262 (f + g) :=
  ⟨hf.1.add hg.1, fun c y hc => by simp [hf.2 c y hc, hg.2 c y hc]⟩

private lemma finrank_lt_lem_11 {n : ℕ} :
    finrank ℝ (AuxStruct22 n) < finrank ℝ (ℝ × (AuxStruct22 n →L[ℝ] ℝ)) := by
  have h1 : finrank ℝ (AuxStruct22 n →L[ℝ] ℝ) = finrank ℝ (AuxStruct22 n) := by
    rw [← (LinearMap.toContinuousLinearMap : (AuxStruct22 n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  rw [Module.finrank_prod, h1, Module.finrank_self]
  omega

private lemma measure_deriv_eq_zero_lem_2 {N n : ℕ} (C : Cone N n) (hC : complexDef_582)
    (f : AuxStruct22 N → ℝ) (hf : auxDef_262 f)
    (y₀ : AuxStruct22 N) (hy₀ : y₀ ∈ C.aux_sym_8060) : ∃ S ∈ 𝓝[C.aux_sym_8060] y₀, volume {p : Fin N × Fin N × Bool → ℝ |
      ∃ y ∈ C.aux_sym_8060 ∩ S, f y + sumDef_154 p y = 0 ∧
        ∀ V, C.AuxNs410 y V → fderiv ℝ (f + sumDef_154 p) y V = 0} = 0 := by
  obtain ⟨-, -, hloc⟩ := hC N n C
  obtain ⟨-, ⟨V₀, h_step_47763⟩, -, aux_sym_5649, hcov⟩ := hloc y₀ hy₀
  obtain ⟨χ, h_step_48452, h_step_30991, h_step_2156⟩ := aux_sym_5649 V₀ h_step_47763
  have h_step_12398 : χ 0 = y₀ := by simpa [complexDerivDef_41] using congrFun h_step_30991 0
  set U := interior {t | AnalyticAt ℂ χ t ∧ C.AuxNs564 (χ t) (complexDerivDef_41 χ t)}
  have h_step_23455 : U ∈ 𝓝 0 := interior_mem_nhds.2 (h_step_48452.eventually_analyticAt.and h_step_2156)
  have hUt : ∀ t ∈ U, AnalyticAt ℂ χ t ∧ C.AuxNs564 (χ t) (complexDerivDef_41 χ t) := fun t ht =>
    (interior_subset ht : t ∈ {t | AnalyticAt ℂ χ t ∧ C.AuxNs564 (χ t) (complexDerivDef_41 χ t)})
  refine ⟨{z | ∃ t ∈ U, ∃ c : ℂ, z = c • χ t}, hcov χ 0 h_step_48452 h_step_12398 h_step_2156 U h_step_23455, ?_⟩
  have aux_sym_4595 : ∀ t ∈ U, ∀ ψ : AuxStruct22 N → ℝ, auxDef_262 ψ → ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
    fun t ht ψ hψ => of_complex_analytic_lem_20 hψ (hUt t ht).1 (hUt t ht).2.1.1
  let a : AuxStruct22 n → ℝ × (AuxStruct22 n →L[ℝ] ℝ) := fun t => (f (χ t), fderiv ℝ (f ∘ χ) t)
  let v : Fin N × Fin N × Bool → AuxStruct22 n → ℝ × (AuxStruct22 n →L[ℝ] ℝ) :=
    fun i t => (complexDef_178 i (χ t), fderiv ℝ (complexDef_178 i ∘ χ) t)
  let L : AuxStruct22 n → (Fin N × Fin N × Bool → ℝ) →L[ℝ] ℝ × (AuxStruct22 n →L[ℝ] ℝ) :=
    fun t => ∑ i, (ContinuousLinearMap.proj i).smulRight (v i t)
  have h_step_377 : ∀ t ∈ U, ∀ p, L t p = (sumDef_154 p (χ t), fderiv ℝ (sumDef_154 p ∘ χ) t) := by
    intro t ht p
    have hd : HasFDerivAt (sumDef_154 p ∘ χ) (∑ i, p i • fderiv ℝ (complexDef_178 i ∘ χ) t) t :=
      HasFDerivAt.fun_sum fun i _ =>
        (((aux_sym_4595 t ht _ (aux_lem_2870 i)).differentiableAt (by simp)).hasFDerivAt.const_mul (p i))
    rw [hd.fderiv]
    simp [L, v, sumDef_154, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t := fun t ht =>
    ((aux_sym_4595 t ht f hf).of_le (by simp)).prodMk ((aux_sym_4595 t ht f hf).fderiv_right (by simp))
  have aux_sym_6589 : ∀ i, ∀ t ∈ U, ContDiffAt ℝ 1 (v i) t := fun i t ht =>
    ((aux_sym_4595 t ht _ (aux_lem_2870 i)).of_le (by simp)).prodMk
      ((aux_sym_4595 t ht _ (aux_lem_2870 i)).fderiv_right (by simp))
  have hLc : ∀ t ∈ U, ContDiffAt ℝ 1 L t := fun t ht =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (aux_sym_6589 i t ht)
  have hsurj : ∀ t ∈ U, Function.Surjective (L t) := by
    intro t ht ⟨r, l⟩
    have hF := (hUt t ht).2
    have hx : χ t ≠ 0 := hF.1.1
    obtain ⟨u, hu⟩ := eq_of_lin_indep_complex_lem (complexDerivDef_41 χ t) hF.2.2
      (Fin.cons 0 fun j => (l (aux_decl_1015 j) : ℂ) - I * l (I • aux_decl_1015 j))
    have hw : star (star u) ⬝ᵥ χ t = 0 := by simpa [complexDerivDef_41] using hu 0
    obtain ⟨q, aux_sym_2439, h_step_8192⟩ := deriv_sum_eq_zero_lem (χ t) (star u) hx hw
    let q₁ : Fin N × Fin N × Bool → ℝ := fun i => if i.1 = i.2.1 ∧ i.2.2 = false then 1 else 0
    have hq₁ : ∀ y, y ≠ 0 → sumDef_154 q₁ y = 1 := fun y hy => by
      rw [← sum_eq_lem_205 y hy]
      simp [sumDef_154, q₁, Fintype.sum_prod_type]
    have hL₁ : L t q₁ = (1, 0) := by
      rw [h_step_377 t ht]
      have aux_sym_398 : sumDef_154 q₁ ∘ χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(hUt t ht).1.continuousAt.eventually_ne hx] with s hs
        exact hq₁ _ hs
      rw [aux_sym_398.fderiv_eq, hq₁ _ hx]
      simp
    have hL₂ : L t q = (0, l) := by
      rw [h_step_377 t ht]
      refine Prod.ext (by simpa [sumDef_154] using aux_sym_2439) ?_
      ext e
      have h_step_49406 : DifferentiableAt ℝ (sumDef_154 q) (χ t) :=
        ((aux_lem_4541 q).1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
      have h_step_21211 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
        (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [(h_step_49406.hasFDerivAt.comp t h_step_21211).fderiv]
      change fderiv ℝ (fun y => ∑ i, q i * complexDef_178 i y) (χ t) (fderiv ℂ χ t e) = l e
      rw [h_step_8192, star_star]
      have he : e = ∑ k, e k • aux_decl_1015 k := by
        ext m
        simp [aux_decl_1015, Finset.sum_apply, Pi.single_apply]
      have hle : l e = ∑ k, ((e k).re * l (aux_decl_1015 k) + (e k).im * l (I • aux_decl_1015 k)) := by
        conv_lhs => rw [he]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : e k • aux_decl_1015 k = (e k).re • aux_decl_1015 k + (e k).im • (I • aux_decl_1015 k) := by
          ext m
          simp only [aux_decl_1015, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
          split_ifs <;> simp
        rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hle]
      conv_lhs => rw [he]
      rw [map_sum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      have hk := hu k.succ
      simp only [complexDerivDef_41, Fin.cons_succ] at hk
      rw [hk]
      simp [Complex.mul_re]
    refine ⟨r • q₁ + q, ?_⟩
    rw [map_add, map_smul, hL₁, hL₂]
    simp
  refine measure_mono_null ?_ (MeasureFinrankNs2.measure_eq_zero_of_finrank_norm_lem U isOpen_interior a L ha hLc hsurj
    finrank_lt_lem_11)
  rintro p ⟨y, ⟨hy, t, ht, c, rfl⟩, h0, hT⟩
  have hF := (hUt t ht).2
  have hx : χ t ≠ 0 := hF.1.1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (zero_smul ℂ _)
  have hh := aux_lem_5155 hf (aux_lem_4541 p)
  refine ⟨t, ht, ?_⟩
  have aux_sym_7270 := ((aux_sym_4595 t ht f hf).differentiableAt (by simp))
  have aux_sym_4448 := ((aux_sym_4595 t ht _ (aux_lem_4541 p)).differentiableAt (by simp))
  have hcomp : (f + sumDef_154 p) ∘ χ = f ∘ χ + sumDef_154 p ∘ χ := rfl
  have h_step_53698 : DifferentiableAt ℝ (f + sumDef_154 p) (χ t) :=
    (hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have h_step_21211 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
    (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [h_step_377 t ht p]
  refine Prod.ext ?_ ?_
  · have := h0
    rw [hf.2 c _ hc, (aux_lem_4541 p).2 c _ hc] at this
    simpa [a] using this
  · ext e
    have h1 : fderiv ℝ (f ∘ χ) t + fderiv ℝ (sumDef_154 p ∘ χ) t =
        fderiv ℝ ((f + sumDef_154 p) ∘ χ) t := by
      rw [hcomp, fderiv_add aux_sym_7270 aux_sym_4448]
    have h2 : fderiv ℝ ((f + sumDef_154 p) ∘ χ) t e =
        fderiv ℝ (f + sumDef_154 p) (χ t) (fderiv ℂ χ t e) := by
      rw [(h_step_53698.hasFDerivAt.comp t h_step_21211).fderiv]
      rfl
    have hW := complex_deriv_lem_139 C hF e
    have hW' := ((hloc (χ t) hF.1).1 c hc).2 _ hW
    have hT' : C.AuxNs410 (c • χ t) (c • fderiv ℂ χ t e) := fun j => by rw [dotProduct_smul, hW' j, smul_zero]
    simp only [a, Prod.snd_add]
    rw [h1, h2, deriv_eq_of_complex_lem_13 hh hc hx, hT _ hT']
    rfl

theorem aux_lem_20614 : auxDef_4560 := by
  intro hL hG hC N n C f hf η hη
  choose K hK using fun i : Fin N × Fin N × Bool =>
    MatrixComplexNs13.aux_ne_zero_lem_354 hL hG _ (aux_lem_2870 i)
  set ρ := η / (Fintype.card (Fin N × Fin N × Bool) + ∑ i, |K i| + 1) with h_step_44124
  have hden : 0 < (Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1 := by positivity
  have hρ : 0 < ρ := div_pos hη hden
  have h_step_16262 : ((Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1) * ρ = η := by
    rw [h_step_44124]
    field_simp
  set aux_sym_9380 := {p : Fin N × Fin N × Bool → ℝ | ∃ y ∈ C.aux_sym_8060, f y + sumDef_154 p y = 0 ∧
    ∀ V, C.AuxNs410 y V → fderiv ℝ (f + sumDef_154 p) y V = 0}
  have h_step_54407 : volume aux_sym_9380 = 0 := by
    choose! S hS hSn using fun y (hy : y ∈ C.aux_sym_8060) => measure_deriv_eq_zero_lem_2 C hC f hf y hy
    obtain ⟨T, hTs, h_step_13241, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hS
    refine measure_mono_null ?_ ((measure_biUnion_null_iff h_step_13241).2 fun y₀ hy₀ => hSn y₀ (hTs hy₀))
    rintro p ⟨y, hy, h0, hT⟩
    obtain ⟨y₀, h_step_50149, hyS⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨y₀, h_step_50149, y, ⟨hy, hyS⟩, h0, hT⟩
  obtain ⟨p, hp, h_step_21788⟩ : ∃ p ∈ ball (0 : Fin N × Fin N × Bool → ℝ) ρ, p ∉ aux_sym_9380 := by
    by_contra hcon
    push Not at hcon
    exact (measure_ball_pos volume _ hρ).ne' (measure_mono_null hcon h_step_54407)
  have hpi : ∀ i, |p i| ≤ ρ := fun i => by
    have h1 := norm_le_pi_norm p i
    rw [mem_ball, dist_zero_right] at hp
    rw [← Real.norm_eq_abs]
    linarith
  refine ⟨sumDef_154 p, aux_lem_4541 p, fun y hy => ⟨?_, fun V => ?_⟩, fun y hy h0 => ?_⟩
  · calc |sumDef_154 p y| ≤ ∑ i, |p i * complexDef_178 i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N × Fin N × Bool, ρ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hpi i) (aux_le_lem_6649 i y) (abs_nonneg _) hρ.le).trans_eq (mul_one ρ)
      _ = Fintype.card (Fin N × Fin N × Bool) * ρ := by simp
      _ ≤ η := by
          rw [← h_step_16262]
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (K i)]
  · have h_step_38784 : 0 ≤ aux_decl_566 y V := ((hG N 0).2 y hy).2 V |>.2.1
    have aux_sym_4595 : ∀ i, ContDiffAt ℝ 2 (complexDef_178 i) y := fun i =>
      ((aux_lem_2870 i).1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    change |aux_sym_3547 (fun z => ∑ i, p i * complexDef_178 i z) y V| ≤ η * aux_decl_566 y V
    rw [sum_eq_lem_153 _ p y V aux_sym_4595]
    calc |∑ i, p i * aux_sym_3547 (complexDef_178 i) y V| ≤ ∑ i, |p i * aux_sym_3547 (complexDef_178 i) y V| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ * (|K i| * aux_decl_566 y V) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (hpi i) (((hK i y hy V).trans ?_)) (abs_nonneg _) hρ.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) h_step_38784
      _ = (∑ i, |K i|) * ρ * aux_decl_566 y V := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ η * aux_decl_566 y V := by
          refine mul_le_mul_of_nonneg_right ?_ h_step_38784
          rw [← h_step_16262]
          nlinarith
  · by_contra hcon
    push Not at hcon
    exact h_step_21788 ⟨y, hy, h0, hcon⟩

end aux_sym_5167.AuxNs5459
