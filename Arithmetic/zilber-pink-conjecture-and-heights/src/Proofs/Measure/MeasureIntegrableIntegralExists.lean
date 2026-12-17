module
public import Proofs.Measure.MeasureMatrixPrime
import Proofs.Convex.ConvexMeasureMatrix5
import Proofs.Measure.MeasureFilterEnnreal7
import Proofs.Measure.MeasureFilterEnnrealEq9
import Proofs.Measure.MeasurableMeasureIntegrable61

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace AuxNs5145
variable (P : AuxNs5145) (W : ℕ → AuxNs5728) (𝒰 : Ultrafilter ℕ)
theorem aux_exists_lem_418 : ∃ J Δ, P.AuxNs6793 W 𝒰 J Δ :=
  ⟨fun s => aux_sym_10758 𝒰 fun i => P.J (s.auxDef_11642 (W i).AuxNs283), fun ℓ => fun s => aux_sym_10758 𝒰 fun i => P.Δ ℓ (s.auxDef_11642 (W i).AuxNs283),
    fun s hs => ⟨(P.aux_lem_10330 P.model.aux_sym_234 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.aux_lem_10330 (P.model.of_prime_lem_7 hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem aux_eq_lem_15614 (W : AuxNs5728) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    aux_sym_6440.aux_decl_825 (P.F (W.AuxNs283 x)) (P.F (W.AuxNs283 x')) = W.aux_decl_3 (aux_sym_6440.aux_decl_825 (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.finset_eq_lem_79, W.finset_eq_lem_79]
  exact P.aux_lem_26793 (hI.aux_lem_256 Finset.subset_union_left) (hI'.aux_lem_256 Finset.subset_union_right)
    (c := fun c : W.s => (c : ℕ)) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) _

private theorem aux_lem_9918 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (ϑ : ℝ) :
    (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 aux_sym_1917.AuxNs392 :=
  ⟨fun b => by cases b <;> simpa [aux_sym_10109.aux_sym_352], fun _ => ⟨true, fun _ => by simp [aux_sym_10109.aux_sym_352]⟩⟩

variable {W} in
private theorem aux_lem_14067 (hW : AuxNs5728.AuxNs3805 W) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂aux_sym_6440.aux_decl_825 (P.F ((W i).AuxNs283 x)) (P.F ((W i).AuxNs283 x'))) atTop
          (𝓝 (∫ z, f z ∂measureProdDef p q r)) := by
  set μ := aux_sym_6440.aux_decl_825 (P.F x) (P.F x')
  have h2 : MemLp id 2 μ := memLp_prod_iff.2 ⟨aux_sym_6440.aux_lem_11108 _ _, aux_sym_6440.aux_lem_1879 _ _⟩
  have m1 : ∫ z, z.1 ∂μ = 0 := by
    rw [← (P.rep.aux_sym_5814 aux_sym_10855 P.model hx).1, aux_sym_6440.aux_sym_181, ← aux_sym_6440.aux_eq_lem_11641 _ (P.F x'),
      integral_map (by fun_prop) (by fun_prop)]
  have aux_sym_1112 : ∫ z, z.2 ∂μ = 0 := by
    rw [← (P.rep.aux_sym_5814 aux_sym_10855 P.model hx').1, aux_sym_6440.aux_sym_181, ← aux_sym_6440.aux_eq_lem_6242 (P.F x),
      integral_map (by fun_prop) (by fun_prop)]
  have aux_sym_4725 := h2.integrable one_le_two
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ :=
    hW.integral_tendsto_le_of_measure_lem μ h2 (Prod.ext ((fst_integral aux_sym_4725).trans m1) ((snd_integral aux_sym_4725).trans aux_sym_1112))
  refine ⟨p, q, r, ?_, fun f C hf hC => ?_⟩
  · have f1 := aux_sym_6440.aux_lem_11108 (P.F x) (P.F x')
    have f2 := aux_sym_6440.aux_lem_1879 (P.F x) (P.F x')
    have e : ∫ z, (z.1 - z.2) ^ 2 ∂μ = ∫ z, z.1 ^ 2 ∂μ - 2 * ∫ z, z.1 * z.2 ∂μ + ∫ z, z.2 ^ 2 ∂μ := by
      simp_rw [sub_sq, mul_assoc]
      have A : Integrable (fun z : ℝ × ℝ => z.1 ^ 2) μ := f1.integrable_sq
      have B : Integrable (fun z : ℝ × ℝ => 2 * (z.1 * z.2)) μ := (f1.integrable_mul f2).const_mul 2
      rw [integral_add (f := fun z => z.1 ^ 2 - 2 * (z.1 * z.2)) (A.sub B) f2.integrable_sq,
        integral_sub (f := fun z => z.1 ^ 2) A B, integral_const_mul]
    rw [aux_sym_6440.aux_sym_4449, e, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.aux_eq_lem_15614 _ hx hx', integral_prod_of_continuous_lem p q r hf] using lim f C hf hC

variable {P W 𝒰} {J : auxDef_6965 aux_sym_247} {Δ : ℕ → auxDef_6965 aux_sym_247} (hl : P.AuxNs6793 W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : AuxNs5728.AuxNs3805 W)
include hl h𝒰 hW

private theorem AuxNs6793.aux_sym_352 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (ϑ : ℝ) :
    J (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.aux_lem_14067 hW hx hx'
  have aux_sym_6938 : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    rw [abs_of_nonneg (le_max_right _ _)]
    have := mul_nonneg (abs_nonneg ϑ) (norm_nonneg z)
    have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
    exact max_le (by linarith [le_abs_self z.1, neg_abs_le z.2, neg_abs_le ϑ]) (by positivity)
  have t := (hl _ (aux_lem_9918 hx hx' ϑ)).1
  simp only [AuxNs5728.aux_eq_lem_10835, P.rep.aux_lem_28390 aux_sym_10855 P.model ((W _).aux_lem_25905 hx) ((W _).aux_lem_25905 hx')] at t
  rw [← integral_eq_lem_37 hd]
  exact tendsto_nhds_unique t (((lim _ _ (by fun_prop) aux_sym_6938).mono_left h𝒰).const_add ϑ)

theorem AuxNs6793.aux_lem_7770 : AuxNs6188 aux_sym_1917.AuxNs392 J Δ := by
  have h_step_25173 : AuxNs5917 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  refine ⟨h_step_25173.aux_sym_8186 P.model.aux_sym_8186, h_step_25173.aux_sym_1155 P.model.aux_sym_1155 fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩,
    fun s i q hq hs hs' => h_step_25173.eq hs' hs fun n => P.model.unit (s.auxDef_11642 (W n).AuxNs283) i q hq
      ((W n).aux_lem_4043 hs) ((W n).aux_lem_4043 hs'),
    fun s ξ hξ hs => h_step_25173.aux_sym_226 P.model s hξ hs, fun s hs => h_step_25173.aux_lem_141 P.model s hs, fun I x x' ϑ hx hx' hc => ?_⟩
  rw [hl.aux_sym_352 h𝒰 hW hx hx', P.rep.dist_eq_of_finset_lem aux_sym_10855 P.model hx hx' hc]
variable {M : aux_sym_3844.{0} ℚ} {F : aux_sym_1917 aux_sym_247 → M.F} (r : aux_sym_96 aux_sym_1917.AuxNs392 J M F)
include r

private theorem AuxNs6793.tendsto_nhds_lem_47 {ι : Type} [Fintype ι] (w : AuxNs5377 ℚ ({x : aux_sym_1917 aux_sym_247 // x.AuxNs392} × ℝ) ι) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := P.M) (w.eval (auxDef_9356 aux_sym_1917.AuxNs392 fun x => P.F ((W i).AuxNs283 x)))) 𝒰
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := M) (w.eval (auxDef_9356 aux_sym_1917.AuxNs392 F)))) :=
  r.tendsto_nhds_lem_47 aux_sym_10855 (hl.aux_lem_7770 h𝒰 hW) _ aux_sym_1917.AuxNs392 (fun _ h => h) aux_sym_10855.zero (fun _ => P.M)
    (fun _ => P.rep.mass) (fun i x => P.F ((W i).AuxNs283 x)) (fun i => by rw [(W i).aux_lem_28423, P.rep.zero])
    (fun s hs => (hl s hs).1.congr fun i => (P.rep.deg _ ((W i).aux_lem_4043 hs)).symm) w

private theorem AuxNs6793.aux_eq_lem_7996 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ aux_sym_6440.aux_decl_825 (F x) (F x') = measureProdDef p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.aux_lem_14067 hW hx hx'
  refine ⟨p, q, s, hd, eq_of_measure_integral_lem (l := (𝒰 : Filter ℕ))
    (fun i => aux_sym_6440.aux_decl_825 (P.F ((W i).AuxNs283 x)) (P.F ((W i).AuxNs283 x'))) (fun a b => ?_)
    (fun f hf hb => (lim f 1 hf fun z => (hb z).trans (by linarith [norm_nonneg z])).mono_left h𝒰)⟩
  simp only [aux_sym_6440.aux_eq_lem_1601]
  exact hl.tendsto_nhds_lem_47 h𝒰 hW r (.inf (.gen (⟨x, hx⟩, a)) (.gen (⟨x', hx'⟩, b)))

theorem AuxNs6793.aux_lem_575 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, e⟩ := hl.aux_eq_lem_7996 h𝒰 hW r hx hx'
  have := aux_sym_6440.aux_sym_4449 (F x) (F x')
  rw [e, integral_eq_lem_6, ← hd] at this
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
theorem AuxNs6793.aux_lem_415 (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) (hx' : x'.AuxNs392) : ∃ p q r, ∀ a b,
    aux_sym_3844.aux_sym_6360 (M := M) ((F x).step a ⊓ (F x').step b) = prodDef_43 p q r a b := by
  obtain ⟨p, q, s, -, e⟩ := hl.aux_eq_lem_7996 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => (aux_sym_6440.aux_eq_lem_1601 (F x) (F x') a b).symm.trans (by rw [e, aux_eq_lem_11806])⟩
theorem AuxNs6793.aux_decl_100 : AuxNs2568 aux_sym_1917.AuxNs392 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, hw⟩ := eval_eq_of_finset_lem_5 hS
  obtain ⟨w', rfl, hw'⟩ := eval_eq_of_finset_lem_5 hT
  obtain ⟨v, aux_sym_6589⟩ := AuxNs5377.aux_eq_lem_6824.{0} w w'
  have lim := hl.tendsto_nhds_lem_47 h𝒰 hW r v
  simp only [aux_sym_6589] at lim
  refine tendsto_nhds_unique (lim.congr fun i => P.prod _ _ ((W i).aux_lem_15025 hd) _ _ (hw _ _ _ ?_) (hw' _ _ _ ?_))
    ((hl.tendsto_nhds_lem_47 h𝒰 hW r w).mul (hl.tendsto_nhds_lem_47 h𝒰 hW r w'))
  all_goals exact fun y a hy hyI => ⟨_, a, (W i).aux_lem_25905 hy, (W i).aux_lem_25177 hyI, rfl⟩

private theorem AuxNs6793.aux_sym_4301 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) : aux_sym_2804 (F x) = aux_sym_2804 (P.F x) :=
  (r.aux_sym_5814 aux_sym_10855 (hl.aux_lem_7770 h𝒰 hW) hx).2.trans (P.rep.aux_sym_5814 aux_sym_10855 P.model hx).2.symm

private theorem AuxNs6793.aux_eq_lem_16131 {y x x' : aux_sym_1917 aux_sym_247} (hy : y.AuxNs392) (hx : x.AuxNs392) (hx' : x'.AuxNs392)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have n := fun {z : aux_sym_1917 aux_sym_247} (hz : z.AuxNs392) => hl.aux_sym_4301 h𝒰 hW r hz
  have h_step_14740 : ∀ {a b : aux_sym_1917 aux_sym_247}, a.AuxNs392 → b.AuxNs392 → aux_sym_6129 (F a) (F b) = aux_sym_6129 (P.F a) (P.F b) := fun ha hb => by
    rw [aux_sym_6129, aux_sym_6129, n ha, n hb, hl.aux_lem_575 h𝒰 hW r ha hb]
  have nb : aux_sym_2804 (F x ⊞₂ F x') ^ 2 = aux_sym_2804 (P.F y) ^ 2 := by
    rw [aux_eq_lem_15214, h, aux_eq_lem_15214, n hx, n hx', h_step_14740 hx hx']
  have e1 : dist (P.F x ⊞₂ P.F x') (P.F x) = aux_sym_2804 (P.F x') := by rw [dist_comm, dist_eq_lem_127]
  have e2 : dist (P.F x ⊞₂ P.F x') (P.F x') = aux_sym_2804 (P.F x) := by rw [aux_sym_7494, dist_comm, dist_eq_lem_127]
  refine aux_sym_10020.aux_eq_lem_16131 ((n hy).trans ((sq_eq_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 nb).symm).le ?_
  rw [nb, h_step_14740 hy hx, h_step_14740 hy hx', h, aux_sym_6129, aux_sym_6129, e1, e2]
  linarith
theorem AuxNs6793.add (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.aux_eq_lem_16131 h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨_, hx⟩ ⟨_, hx'⟩ (P.add I I' x x' hx hx' hd)
theorem AuxNs6793.lift (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) :
    F (x.lift ϱ I) = (ϱ • F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | h_step_2350
  · rw [NNReal.coe_zero, hx.aux_sym_26, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_3680]
  have hT : (aux_sym_1917.F (aux_sym_3124 I)).AuxNs392 := ⟨I, aux_sym_1917.aux_lem_28911 le_rfl⟩
  have e := P.lift ϱ I x hx
  rw [← P.rep.aux_sym_4900 aux_sym_10855 P.model hT h_step_2350] at e
  rw [← r.aux_sym_4900 aux_sym_10855 (hl.aux_lem_7770 h𝒰 hW) hT h_step_2350]
  exact hl.aux_eq_lem_16131 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ (aux_sym_10855.scale hT (by positivity)) ⟨I, hx⟩ e
theorem AuxNs6793.aux_sym_5311 (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  rw [hl.aux_lem_575 h𝒰 hW r ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩, hl.aux_lem_575 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩,
    P.aux_sym_5311 ϱ I x x' hx hx']
end AuxNs5145

end aux_sym_4249
