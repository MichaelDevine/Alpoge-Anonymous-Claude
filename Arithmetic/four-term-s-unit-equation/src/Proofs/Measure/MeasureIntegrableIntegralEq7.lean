module

public import Proofs.Measure.MeasureMatrixPrime
import Proofs.Convex.ConvexMeasureMatrix2
import Proofs.Measure.MeasureFilterEnnreal2
import Proofs.Measure.MeasureFilterEnnrealEq3
import Proofs.Measure.MeasurableMeasureIntegrableLe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

private theorem dist_nnreal_eq_lem_4 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    dist (x ⊞₂ y) ((2 : ℝ≥0) • x) = dist x y := by
  rw [box, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, mid, dist_eq_lem_81 x y ⟨by norm_num, by norm_num⟩]
  push_cast
  ring

namespace AuxNs5145
variable (P : AuxNs5145) (W : ℕ → AuxNs5728) (𝒰 : Ultrafilter ℕ)
theorem aux_exists_lem_418 : ∃ J Δ, P.AuxNs6793 W 𝒰 J Δ :=
  ⟨_, fun ℓ _ _ s => aux_sym_10758 𝒰 fun i => P.Δ ℓ (s.auxDef_11642 (W i).AuxNs283), fun s hs =>
    ⟨(P.aux_lem_10330 P.model.aux_sym_234 𝒰 W).tendsto s hs,
      fun _ hℓ => (P.aux_lem_10330 (P.model.of_prime_lem_7 hℓ) 𝒰 W).tendsto s hs⟩⟩
theorem aux_eq_lem_15614 (W : AuxNs5728) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    aux_sym_6440.aux_decl_825 (P.F (W.AuxNs283 x)) (P.F (W.AuxNs283 x')) = W.aux_decl_3 (aux_sym_6440.aux_decl_825 (P.F x) (P.F x')) := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨I', hI'⟩ := hx'
  rw [W.finset_eq_lem_79, W.finset_eq_lem_79, AuxNs5728.aux_decl_3]
  exact P.aux_lem_26793 (I := I ∪ I') (hI.aux_lem_256 Finset.subset_union_left) (hI'.aux_lem_256 Finset.subset_union_right)
    (c := fun c : W.s => c.1) Subtype.val_injective (w := fun c : W.s => W.w c) (fun c => W.pos c c.2) Finset.univ

variable {W} in
private theorem aux_lem_14067 (hW : AuxNs5728.AuxNs3805 W) {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    ∃ p q r : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂aux_sym_6440.aux_decl_825 (P.F ((W i).AuxNs283 x)) (P.F ((W i).AuxNs283 x'))) atTop
          (𝓝 (∫ z, f z ∂measureProdDef p q r)) := by
  have h2 : MemLp id 2 (aux_sym_6440.aux_decl_825 (P.F x) (P.F x')) := memLp_prod_iff.2 ⟨aux_sym_6440.aux_lem_11108 _ _, aux_sym_6440.aux_lem_1879 _ _⟩
  have h0 : ∫ z, z ∂aux_sym_6440.aux_decl_825 (P.F x) (P.F x') = 0 := by
    rw [← Prod.mk_zero_zero, ← (P.rep.aux_sym_5814 aux_sym_10855 P.model hx).1]
    nth_rw 2 [(P.rep.aux_sym_5814 aux_sym_10855 P.model hx).1]
    rw [← (P.rep.aux_sym_5814 aux_sym_10855 P.model hx').1, aux_sym_6440.integral_eq_lem_109 _ (P.F x'), aux_sym_6440.integral_eq_lem_87 (P.F x),
      ← integral_pair (aux_sym_6440.integrable_lem_87 _ _) (aux_sym_6440.integrable_lem_50 _ _)]
  obtain ⟨p, q, r, hp, hq, hr, lim⟩ := hW.integral_tendsto_le_of_measure_lem _ h2 h0
  refine ⟨p, q, r, ?_, fun f C hf bound => ?_⟩
  · have sq₁ := (aux_sym_6440.aux_lem_11108 (P.F x) (P.F x')).integrable_sq
    have sq₂ := (aux_sym_6440.aux_lem_1879 (P.F x) (P.F x')).integrable_sq
    have aux_sym_10858 := (aux_sym_6440.integrable_lem_9 (P.F x) (P.F x')).const_mul 2
    have expand : ∀ z : ℝ × ℝ, (z.1 - z.2) ^ 2 = z.1 ^ 2 - 2 * (z.1 * z.2) + z.2 ^ 2 := fun z => by ring
    have left : Integrable (fun z : ℝ × ℝ => z.1 ^ 2 - 2 * (z.1 * z.2)) _ := sq₁.sub aux_sym_10858
    rw [aux_sym_6440.aux_sym_4449]
    simp only [expand]
    rw [integral_add left sq₂, integral_sub sq₁ aux_sym_10858, integral_const_mul, ← hp, ← hq, ← hr]
    ring
  · simpa only [P.aux_eq_lem_15614 _ hx hx', integral_prod_of_continuous_lem p q r hf] using lim f C hf bound

variable {P W 𝒰} {J : auxDef_6965 aux_sym_247} {Δ : ℕ → auxDef_6965 aux_sym_247} (hl : P.AuxNs6793 W 𝒰 J Δ)
  (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hW : AuxNs5728.AuxNs3805 W)
include hl h𝒰 hW

private theorem AuxNs6793.aux_sym_352 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) (ϑ : ℝ) :
    J (aux_sym_10109.aux_sym_352 x x' ϑ) = ϑ + integralDef_4 (dist (P.F x) (P.F x')) ϑ := by
  obtain ⟨p, q, r, hd, lim⟩ := P.aux_lem_14067 hW hx hx'
  have bound : ∀ z : ℝ × ℝ, |max (z.1 - z.2 - ϑ) 0| ≤ (2 + |ϑ|) * (1 + ‖z‖) := fun z => by
    have h₁ := (le_abs_self z.1).trans (norm_fst_le z)
    have h₂ := (neg_le_abs z.2).trans (norm_snd_le z)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    nlinarith [neg_le_abs ϑ, abs_nonneg ϑ, norm_nonneg z]
  have aux_sym_5624 := ((lim _ _ (by fun_prop) bound).mono_left h𝒰).const_add ϑ
  rw [integral_eq_lem_37 hd] at aux_sym_5624
  have valid : (aux_sym_10109.aux_sym_352 x x' ϑ).AuxNs91 aux_sym_1917.AuxNs392 :=
    ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
  refine tendsto_nhds_unique ((hl _ valid).1.congr fun i => ?_) aux_sym_5624
  rw [(W i).aux_eq_lem_10835]
  exact P.rep.aux_lem_28390 aux_sym_10855 P.model ((W i).aux_lem_25905 hx) ((W i).aux_lem_25905 hx') ϑ

theorem AuxNs6793.aux_lem_7770 : AuxNs6188 aux_sym_1917.AuxNs392 J Δ :=
  have lim : AuxNs5917 𝒰 W P.J J := ⟨fun s hs => (hl s hs).1⟩
  { aux_sym_8186 := lim.aux_sym_8186 P.model.aux_sym_8186
    aux_sym_1155 := lim.aux_sym_1155 P.model.aux_sym_1155 fun ℓ hℓ => ⟨fun s hs => (hl s hs).2 ℓ hℓ⟩
    unit := fun _ k q hq hs hs' => lim.eq hs' hs fun i =>
      P.model.unit _ k q hq ((W i).aux_lem_4043 hs) ((W i).aux_lem_4043 hs')
    scale := fun s _ hξ hs => lim.aux_sym_226 P.model s hξ hs
    convex := fun s hs => lim.aux_lem_141 P.model s hs
    pair := fun _ _ _ ϑ hx hx' hc => by
      rw [← P.rep.dist_eq_of_finset_lem aux_sym_10855 P.model hx hx' hc]
      exact hl.aux_sym_352 h𝒰 hW hx hx' ϑ }
variable {M : aux_sym_3844.{0} ℚ} {F : aux_sym_1917 aux_sym_247 → M.F} (r : aux_sym_96 aux_sym_1917.AuxNs392 J M F)
include r

private theorem AuxNs6793.tendsto_nhds_lem_47 {ι : Type} [Fintype ι] (w : AuxNs5377 ℚ ({x : aux_sym_1917 aux_sym_247 // x.AuxNs392} × ℝ) ι) :
    Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := P.M) (w.eval (auxDef_9356 aux_sym_1917.AuxNs392 fun x => P.F ((W i).AuxNs283 x)))) 𝒰
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := M) (w.eval (auxDef_9356 aux_sym_1917.AuxNs392 F)))) := by
  refine r.tendsto_nhds_lem_47 aux_sym_10855 (hl.aux_lem_7770 h𝒰 hW) _ aux_sym_1917.AuxNs392 (fun _ h => h) aux_sym_10855.zero
    (fun _ => P.M) (fun _ => P.rep.mass) _ (fun i => by rw [(W i).aux_lem_28423, P.rep.zero]) (fun s hs => ?_) w
  refine (hl s hs).1.congr fun i => ?_
  rw [← P.rep.deg _ ((W i).aux_lem_4043 hs), aux_eq_lem_11755, aux_eq_lem_11755]
  rfl

private theorem AuxNs6793.aux_eq_lem_7996 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    ∃ p q s : ℝ, dist (P.F x) (P.F x') ^ 2 = (p - q) ^ 2 + s ^ 2 ∧ aux_sym_6440.aux_decl_825 (F x) (F x') = measureProdDef p q s := by
  obtain ⟨p, q, s, hd, lim⟩ := P.aux_lem_14067 hW hx hx'
  refine ⟨p, q, s, hd, eq_of_measure_integral_lem (l := 𝒰)
    (fun i => aux_sym_6440.aux_decl_825 (P.F ((W i).AuxNs283 x)) (P.F ((W i).AuxNs283 x'))) (fun a b => ?_) fun f hf bound => ?_⟩
  · simp only [aux_sym_6440.aux_eq_lem_1601]
    have word := hl.tendsto_nhds_lem_47 h𝒰 hW r ((AuxNs5377.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [AuxNs5377.eval, auxDef_9356] at word
    exact word
  · have aux_sym_6938 : ∀ z : ℝ × ℝ, |f z| ≤ 1 * (1 + ‖z‖) := fun z => by linarith [bound z, norm_nonneg z]
    exact (lim f 1 hf aux_sym_6938).mono_left h𝒰

theorem AuxNs6793.aux_lem_575 {x x' : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (hx' : x'.AuxNs392) :
    dist (F x) (F x') = dist (P.F x) (P.F x') := by
  obtain ⟨p, q, s, hd, law⟩ := hl.aux_eq_lem_7996 h𝒰 hW r hx hx'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, aux_sym_6440.aux_sym_4449, law, integral_eq_lem_6]
theorem AuxNs6793.aux_lem_415 (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs392) (hx' : x'.AuxNs392) : ∃ p q r, ∀ a b,
    aux_sym_3844.aux_sym_6360 (M := M) ((F x).step a ⊓ (F x').step b) = prodDef_43 p q r a b := by
  obtain ⟨p, q, s, -, law⟩ := hl.aux_eq_lem_7996 h𝒰 hW r hx hx'
  exact ⟨p, q, s, fun a b => by rw [← aux_eq_lem_11806, ← law, aux_sym_6440.aux_eq_lem_1601]; rfl⟩
theorem AuxNs6793.aux_decl_100 : AuxNs2568 aux_sym_1917.AuxNs392 F := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := eval_eq_of_finset_lem_5 hS
  obtain ⟨w', rfl, aux_sym_10396⟩ := eval_eq_of_finset_lem_5 hT
  obtain ⟨v, aux_sym_6589⟩ := w.aux_eq_lem_6824 w'
  have step : ∀ i {A : Finset aux_sym_247} (x : aux_sym_1917 aux_sym_247) (a : ℝ), x.AuxNs392 → x.AuxNs6217 A →
      (P.F ((W i).AuxNs283 x)).step a ∈ finsetDef_67 aux_sym_1917.AuxNs392 P.F ((W i).aux_decl_51 A) :=
    fun i _ x a hx hA => ⟨_, a, (W i).aux_lem_25905 hx, (W i).aux_lem_25177 hA, rfl⟩
  have lim := hl.tendsto_nhds_lem_47 h𝒰 hW r v
  rw [aux_sym_6589 M.toAuxStruct26] at lim
  refine tendsto_nhds_unique (lim.congr fun i => ?_)
    ((hl.tendsto_nhds_lem_47 h𝒰 hW r w).mul (hl.tendsto_nhds_lem_47 h𝒰 hW r w'))
  rw [aux_sym_6589 P.M.toAuxStruct26]
  exact P.prod _ _ ((W i).aux_lem_15025 hd) _ _ (on _ _ _ (step i)) (aux_sym_10396 _ _ _ (step i))

private theorem AuxNs6793.aux_eq_lem_16131 {y x x' : aux_sym_1917 aux_sym_247} (hy : y.AuxNs392) (hx : x.AuxNs392) (hx' : x'.AuxNs392)
    (h : P.F y = P.F x ⊞₂ P.F x') : F y = F x ⊞₂ F x' := by
  have double : ∀ {z : aux_sym_1917 aux_sym_247}, z.AuxNs392 → dist (F y) ((2 : ℝ≥0) • F z) = dist (P.F y) ((2 : ℝ≥0) • P.F z) :=
    fun hz => by
      rw [← r.aux_sym_4900 aux_sym_10855 (hl.aux_lem_7770 h𝒰 hW) hz two_ne_zero,
        ← P.rep.aux_sym_4900 aux_sym_10855 P.model hz two_ne_zero]
      exact hl.aux_lem_575 h𝒰 hW r hy (aux_sym_10855.scale hz (by norm_num))
  refine eq_of_dist_nnreal_lem ?_ ?_
  · rw [double hx, h, dist_nnreal_eq_lem_4, hl.aux_lem_575 h𝒰 hW r hx hx']
  · rw [double hx', h, aux_sym_7494, dist_nnreal_eq_lem_4, hl.aux_lem_575 h𝒰 hW r hx hx', dist_comm]

theorem AuxNs6793.add (I I' : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  hl.aux_eq_lem_16131 h𝒰 hW r ⟨_, hx.add hx' hd⟩ ⟨I, hx⟩ ⟨I', hx'⟩ (P.add I I' x x' hx hx' hd)
theorem AuxNs6793.lift (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) :
    F (x.lift ϱ I) = (ϱ • F (aux_sym_1917.F (aux_sym_3124 I))) ⊞₂ F x := by
  rcases eq_or_ne ϱ 0 with rfl | ne
  · rw [NNReal.coe_zero, hx.aux_sym_26, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_3680]
  have top : (aux_sym_1917.F (aux_sym_3124 I)).AuxNs392 := ⟨I, aux_sym_1917.aux_lem_28911 le_rfl⟩
  rw [← r.aux_sym_4900 aux_sym_10855 (hl.aux_lem_7770 h𝒰 hW) top ne]
  refine hl.aux_eq_lem_16131 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ (aux_sym_10855.scale top (by positivity)) ⟨I, hx⟩ ?_
  rw [P.rep.aux_sym_4900 aux_sym_10855 P.model top ne, P.lift ϱ I x hx]
theorem AuxNs6793.aux_sym_5311 (ϱ : ℝ≥0) (I : Finset aux_sym_247) (x x' : aux_sym_1917 aux_sym_247) (hx : x.AuxNs6217 I) (hx' : x'.AuxNs6217 I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') :=
  (hl.aux_lem_575 h𝒰 hW r ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).trans
    ((P.aux_sym_5311 ϱ I x x' hx hx').trans (hl.aux_lem_575 h𝒰 hW r ⟨I, hx⟩ ⟨I, hx'⟩).symm)
end AuxNs5145

end aux_sym_4249
