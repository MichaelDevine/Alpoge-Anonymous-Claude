module

public import Proofs.Measure.MeasureIntegrableIntegralDefs14

public import Proofs.LinearMap.LinearMapZmodPrimeEq4

import Proofs.Finset.FinsetIff3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6342 (aux_eq_zero_lem_157)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_decl_593 aux_eq_lem_8788 aux_lem_10980 aux_sym_4116 aux_decl_995 aux_eq_lem_7573)
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_2184)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs6342

open aux_sym_10020

variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ

def aux_sym_9758 (g : AuxNs6406 p) : auxDef_4947 := aux_sym_7793 p all g

theorem aux_eq_lem_12698 (g : AuxNs6406 p) (d : auxDef_270 p) : aux_decl_574 (aux_sym_9758 g) (aux_sym_198 p all d) = aux_sym_198 p all (g.1 d) :=
  eq_of_zmod_lem_98 all hp.out.two_le g d

theorem aux_sym_1222 {d : auxDef_270 p} (h : aux_sym_5910 p i d) : d ∈ Submodule.span (ZMod p)
    (e p '' Set.Iio i) := by
  rw [← Finsupp.sum_single d]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [← mul_one (d l), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, Finset.mem_range.1 (h hl), rfl⟩)

theorem of_zmod_lem_165 {g : AuxNs6406 p} (hg : AuxNs4788.AuxStruct101 (R := ZMod p) g i) {d : auxDef_270 p}
    (h : aux_sym_5910 p i d) : aux_sym_5910 p i (g.1 d) := by
  exact aux_sym_2444.of_zmod_lem_157 hg h

structure AuxNs339 (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m

theorem AuxNs339.aux_nonempty_lem (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (AuxNs339 i u u') := by
  induction i with
  | zero => exact ⟨⟨1, Eventually.of_forall fun _ => rfl, fun m hm => absurd hm
      (Nat.not_lt_zero m)⟩⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, ?_, fun m hm => ?_⟩⟩
    · filter_upwards [c.fin, eventually_gt_atTop (c.σ (u i)), eventually_gt_atTop (u' i)]
        with n hn h₁ h₂
      rw [Equiv.Perm.mul_apply, hn, Equiv.swap_apply_of_ne_of_ne h₁.ne' h₂.ne']
    rw [Equiv.Perm.mul_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [c.eq m hm]
      refine Equiv.swap_apply_of_ne_of_ne (fun he => hm.ne ?_) (fun he => hm.ne (u'.injective he))
      rw [← c.eq m hm] at he
      exact u.injective (c.σ.injective he)
    · exact Equiv.swap_apply_left _ _

def AuxNs339.aux_sym_8265 (c : AuxNs339 i u u') (p : ℕ) [Fact p.Prime] : AuxNs6406 p := aux_sym_4116 c.σ c.fin

private theorem AuxNs339.finsupp_eq_lem_46 (c : AuxNs339 i u u') (v : auxDef_270 p) :
    (c.aux_sym_8265 p).1 v = Finsupp.mapDomain c.σ v := by
  simp [AuxNs339.aux_sym_8265, aux_sym_4116, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

theorem AuxNs339.aux_sym_2514 (c : AuxNs339 i u u') (n : ℕ) : (c.aux_sym_8265 p).1 (e p n) = e p (c.σ n) := by
  rw [c.finsupp_eq_lem_46]
  exact Finsupp.mapDomain_single

theorem AuxNs339.aux_eq_lem_10727 (c : AuxNs339 i u u') {d : auxDef_270 p} (h : aux_sym_5910 p i d) : (c.aux_sym_8265 p).1
    (aux_sym_2184 u d) = aux_sym_2184 u' d := by
  rw [c.finsupp_eq_lem_46]
  simp only [aux_sym_2184, Finsupp.lmapDomain_apply]
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr fun m hm => c.eq m (Finset.mem_range.1 (h hm))

private theorem aux_eq_lem_7726 (v : ℕ ↪ ℕ) (φ : AuxNs781 p) (m : ℕ) : aux_decl_995 v φ (e p (v m)) = φ (e p m) := by
  simpa [aux_sym_2184, e] using aux_eq_lem_7573 v φ (e p m)

theorem aux_eq_zero_lem_2012 {φ : AuxNs781 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ}
    (hn : ∀ m < i, u m ≠ n) :
    aux_decl_995 u φ (e p n) = 0 := by
  by_cases hr : ∃ m, u m = n
  · obtain ⟨m, rfl⟩ := hr
    rw [aux_eq_lem_7726]; exact h m (not_lt.1 fun hm => hn m hm rfl)
  · exact aux_eq_zero_lem_157 φ hr

theorem AuxNs339.aux_eq_lem_13468 (c : AuxNs339 i u u') {φ : AuxNs781 p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    aux_decl_593 (c.aux_sym_8265 p) (aux_decl_995 u φ) = aux_decl_995 u' φ := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne, aux_decl_593, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
  have hs : (c.aux_sym_8265 p).1.symm (Finsupp.single n 1) = e p (c.σ.symm n) := by
    rw [LinearEquiv.symm_apply_eq, c.aux_sym_2514, Equiv.apply_symm_apply]; rfl
  rw [hs]
  show aux_decl_995 u φ (e p (c.σ.symm n)) = aux_decl_995 u' φ (e p n)
  by_cases hr : ∃ m < i, u' m = n
  · obtain ⟨m, hm, rfl⟩ := hr
    rw [← c.eq m hm, Equiv.symm_apply_apply, aux_eq_lem_7726, c.eq m hm, aux_eq_lem_7726]
  · push Not at hr
    rw [aux_eq_zero_lem_2012 h fun m hm he => hr m hm (by rw [← c.eq m hm, he, Equiv.apply_symm_apply]),
      aux_eq_zero_lem_2012 h hr]

omit hp in
theorem aux_injective_lem_115 : Function.Injective (aux_sym_225 p) := by
  intro a b hab
  simpa [aux_sym_225] using congrArg Prod.snd hab

theorem of_finset_lem_176 (S : Finset ℕ) (ω ω' : aux_sym_1797) :
    aux_sym_3124 (S.image (aux_sym_225 p)) ω ω' ↔ ∀ l ∈ S, aux_sym_271 p l ω = aux_sym_271 p l ω' := by
  rw [AuxNs2836.aux_iff_lem_2007, Finset.forall_mem_image]
  exact forall₂_congr fun l _ => aux_sym_2444.aux_iff_lem_1797.symm

private theorem AuxNs339.aux_eq_lem_971 (c : AuxNs339 i u u') (l : ℕ) (ω : aux_sym_1797) :
    aux_sym_271 p l ((aux_sym_9758 (c.aux_sym_8265 p)).1.symm ω) = aux_sym_271 p (c.σ l) ω := by
  have hf := congrFun (aux_eq_lem_12698 (c.aux_sym_8265 p) (e p l)) ω
  rw [c.aux_sym_2514] at hf
  simpa [aux_decl_574, e, finsupp_eq_lem_8] using hf

theorem AuxNs339.eq_of_finset_lem_403 (c : AuxNs339 i u u') (S : Finset ℕ) :
    (aux_sym_3124 (S.image (aux_sym_225 p))).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_3124 ((S.image c.σ).image (aux_sym_225 p)) := by
  ext ω ω'
  rw [AuxNs2836.aux_iff_lem_1832, of_finset_lem_176, of_finset_lem_176, Finset.forall_mem_image]
  simp only [c.aux_eq_lem_971 (p := p)]

theorem AuxNs339.aux_sym_3615 (c : AuxNs339 i u u') (S : Finset ℕ) :
    (aux_sym_90 (S.image (aux_sym_225 p))).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_90 ((S.image c.σ).image (aux_sym_225 p)) := by
  obtain ⟨N, hN⟩ := (AuxNs4788.eventually_filter_lem_39 (c.aux_sym_8265 p)).exists
  have hT : ∀ (ω : aux_sym_1797) n, (∀ l ∈ Finset.range N, aux_sym_225 p l ≠ n) → (aux_sym_9758 (c.aux_sym_8265 p)).1.symm ω n = ω n :=
    fun ω n hn => by
      have hx := AuxNs2836.aux_sym_8342.1 ((of_zmod_lem_116 all hp.out.two_le hN).1 ((aux_sym_9758 (c.aux_sym_8265 p)).1.symm ω)) n
        (by simp only [finsetDef_233, Finset.mem_image, not_exists, not_and]; exact fun l hl => hn l hl)
      simpa [aux_sym_9758] using hx.symm
  ext ω ω'
  rw [AuxNs2836.aux_iff_lem_1832, AuxNs2836.aux_sym_8342, AuxNs2836.aux_sym_8342]
  constructor <;> intro hw n hn <;> by_cases hr : ∃ l, aux_sym_225 p l = n
  · obtain ⟨l, rfl⟩ := hr
    have e₁ := c.aux_eq_lem_971 (p := p) (c.σ.symm l) ω
    have e₂ := c.aux_eq_lem_971 (p := p) (c.σ.symm l) ω'
    rw [Equiv.apply_symm_apply] at e₁ e₂
    rw [← aux_sym_2444.aux_iff_lem_1797, ← e₁, ← e₂, aux_sym_2444.aux_iff_lem_1797]
    refine hw _ fun hm => hn (Finset.mem_image.2
        ⟨l, Finset.mem_image.2 ⟨_, ?_, Equiv.apply_symm_apply _ _⟩, rfl⟩)
    obtain ⟨y, hy, h_step_25185⟩ := Finset.mem_image.1 hm
    rwa [← aux_injective_lem_115 h_step_25185]
  · push Not at hr
    rw [← hT ω n fun l _ => hr l, ← hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])
  · obtain ⟨l, rfl⟩ := hr
    rw [← aux_sym_2444.aux_iff_lem_1797, c.aux_eq_lem_971 (p := p), c.aux_eq_lem_971 (p := p), aux_sym_2444.aux_iff_lem_1797]
    refine hw _ fun hm => hn ?_
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [c.σ.injective (aux_injective_lem_115 hxe)] at hy
    exact Finset.mem_image.2 ⟨l, hy, rfl⟩
  · push Not at hr
    rw [hT ω n fun l _ => hr l, hT ω' n fun l _ => hr l]
    exact hw n (by simp [hr])

theorem AuxNs339.move (c : AuxNs339 i u u') : (aux_sym_3124 (finsetDef_233 p u i)).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_3124
    (finsetDef_233 p u' i) ∧
    (aux_sym_90 (finsetDef_233 p u i)).move (aux_sym_9758 (c.aux_sym_8265 p)).1 = aux_sym_90 (finsetDef_233 p u' i) := by
  have hn : ∀ v : ℕ ↪ ℕ, finsetDef_233 p v i = ((Finset.range i).image v).image (aux_sym_225 p) := fun v => by
    rw [Finset.image_image]; rfl
  have hσ : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 (Finset.mem_coe.1 hm))
  rw [hn u, hn u', ← hσ]
  exact ⟨c.eq_of_finset_lem_403 (p := p) _, c.aux_sym_3615 (p := p) _⟩

omit hp in
theorem aux_lem_23406 (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (finsetDef_233 p u i)
    (finsetDef_233 p u' i) := by
  rw [Finset.disjoint_left]
  intro n hn hn'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, he⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', aux_injective_lem_115 he⟩

theorem aux_lem_22160 (ι : ℕ ↪ ℕ) {d : auxDef_270 p} (hd : d ≠ 0) : AuxNs2909 (aux_sym_198 p ι d) := by
  exact aux_sym_2444.aux_lem_22160 hd

theorem aux_lem_31338 (ι : ℕ ↪ ℕ) (φ : AuxNs781 p) : DependsOn (zmodDef_244 ι i φ)
    (finsetDef_233 p ι i : Set aux_sym_247) := by
  intro ω ω' hw
  funext d
  show aux_sym_198 p ι d.1 ω = aux_sym_198 p ι d.1 ω'
  refine aux_sym_2444.aux_eq_lem_4840 fun l hl => ?_
  rw [aux_sym_2444.aux_iff_lem_1797]
  exact hw _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, d.2.1 hl, rfl⟩))

private theorem aux_eq_lem_15359 (I : Finset aux_sym_247) : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ := by
  refine eq_bot_iff.2 fun ω ω' hw => ?_
  rw [Setoid.inf_iff_and, AuxNs2836.aux_iff_lem_2007, AuxNs2836.aux_sym_8342] at hw
  funext n
  by_cases hn : n ∈ I
  exacts [hw.1 n hn, hw.2 n hn]

private theorem aux_eq_lem_6426 {Y : aux_sym_384 aux_sym_247} {I : Finset aux_sym_247}
    (hY : aux_sym_384.aux_sym_7508 Y I) : Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I = Y := by
  classical
  refine le_antisymm (sup_le inf_le_left hY) fun ω ω' hw => ?_
  let h_step_36316 : auxDef_77 aux_sym_247 := fun n => if n ∈ I then ω' n else ω n
  have h₁ : aux_sym_3124 I h_step_36316 ω' := AuxNs2836.aux_iff_lem_2007.2 fun n hn => by simp [h_step_36316, hn]
  have h₃ : (Y ⊓ aux_sym_90 I) ω h_step_36316 := Setoid.inf_iff_and.2
    ⟨Y.iseqv.trans hw (Y.iseqv.symm (hY h₁)), AuxNs2836.aux_sym_8342.2 fun n hn => by simp [h_step_36316, hn]⟩
  exact (Y ⊓ aux_sym_90 I ⊔ aux_sym_3124 I).iseqv.trans (le_sup_left (b := aux_sym_3124 I) h₃)
      (le_sup_right (a := Y ⊓ aux_sym_90 I) h₁)

private theorem nnreal_eq_of_finset_lem {Y : aux_sym_384 aux_sym_247} {I : Finset aux_sym_247} (hY : aux_sym_384.aux_sym_7508 Y I) :
    aux_sym_1917.lift ((1 : NNReal) : ℝ) I (aux_sym_1917.aux_sym_8411 Y I) = aux_sym_1917.F Y := by
  funext t
  simp only [aux_sym_1917.lift, aux_sym_1917.aux_decl_158, aux_sym_1917.aux_sym_8411, aux_sym_1917.F, NNReal.coe_one]
  rcases le_or_gt t 0 with h₀ | h₀
  · simp only [h₀, (by linarith : t - 1 ≤ -1), ↓reduceIte, bot_sup_eq, aux_eq_lem_15359]
  rcases le_or_gt t 1 with h₁ | h₁
  · simp only [not_le.2 h₀, h₁, not_le.2 (by linarith : -1 < t - 1), (by linarith : t - 1 ≤ 0),
      ↓reduceIte, aux_eq_lem_6426 hY]
  · simp only [not_le.2 h₀, not_le.2 h₁, not_le.2 (by linarith : -1 < t - 1),
      not_le.2 (by linarith : 0 < t - 1), ↓reduceIte, top_sup_eq]

theorem eq_of_finset_lem_270 {K : Type} [Field K] {W : AuxStruct53 K} {Y : aux_sym_384 aux_sym_247} {I : Finset aux_sym_247} (h : Y.aux_sym_7508 I) :
    W.F (.aux_sym_8411 Y I) = W.F (.F Y) ⊞₂ finsetDef_215 W I := by
  have hx := aux_sym_1917.aux_lem_19386 h
  have hl := W.lift 1 I _ hx
  rw [nnreal_eq_of_finset_lem h, one_smul] at hl
  have hk : aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 I)) (finsetDef_215 W I) (W.F (aux_sym_1917.aux_sym_8411 Y I)) := fun a =>
    aux_lem_10980 (aux_sym_3844.aux_sym_7752 (AuxStruct26.AuxNs457.gen ⟨_, a, ⟨I, hx⟩, hx, rfl⟩))
  rw [hl, aux_sym_10020.aux_sym_7494 (W.F (aux_sym_1917.F (aux_sym_3124 I)))]
  exact ((of_finset_lem_244 I).aux_eq_lem_8972 hk).symm

variable {W : zmodPrimeDef_17 p} (D : AuxNs413 W)

theorem aux_eq_lem_782 {d : auxDef_270 p} (hd : d ≠ 0) : (D.B all).F 1 d = aux_sym_9505 W (aux_sym_198 p all d) := by
  rw [D.link all 1 d aux_sym_2444.aux_lem_24873 hd, D.one _ (aux_sym_2444.aux_lem_22160 hd)]

theorem aux_lem_24201 (g : AuxNs6406 p) {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_9758 g • (D.B all).F 1 d =
    (D.B all).F 1 (g.1 d) := by
  have hgd : g.1 d ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hd
  rw [aux_eq_lem_782 D hd, aux_eq_lem_782 D hgd, aux_sym_7913 _ (aux_sym_2444.aux_lem_4491 d), aux_eq_lem_12698]

private theorem of_zmod_lem_85 {g : AuxNs6406 p} (hg : AuxNs4788.AuxStruct101 (R := ZMod p) g i) {d : auxDef_270 p} (hd : aux_sym_5910 p i d) :
    aux_sym_5910 p i (g.1.symm d) := by
  let M := Finsupp.supported (ZMod p) (ZMod p) (↑(Finset.range i) : Set ℕ)
  have hM : ∀ v : auxDef_270 p, v ∈ M ↔ aux_sym_5910 p i v := fun v => by
      rw [Finsupp.mem_supported, Finset.coe_subset]; rfl
  have : Module.Finite (ZMod p) M := Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  let f : M →ₗ[ZMod p] M := g.1.toLinearMap.restrict fun v aux_sym_6589 => (hM _).2 (of_zmod_lem_165 hg ((hM v).1 aux_sym_6589))
  obtain ⟨⟨w, hw⟩, hfw⟩ := (LinearMap.injective_iff_surjective.1 fun a b hab =>
    Subtype.ext (g.1.injective (congrArg Subtype.val hab)) : Function.Surjective f) ⟨d, (hM d).2 hd⟩
  rw [← show g.1 w = d from congrArg Subtype.val hfw, LinearEquiv.symm_apply_apply]
  exact (hM w).1 hw

theorem aux_eq_lem_9604 (g : AuxNs6406 p) {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) :
    aux_sym_9758 g • (D.B all).H 1 φ = (D.B all).H 1 (aux_decl_593 g φ) := by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (hφ.2.and (AuxNs4788.eventually_filter_lem_39 g))
  have hg : AuxNs4788.AuxStruct101 g i := (hi i le_rfl).2
  have h_step_5317 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => (hi l hl).1
  have h_step_21904 : ∀ v, aux_decl_593 g φ v = φ (g.1.symm v) := fun _ => rfl
  have h_step_54675 : ∀ l, i ≤ l → aux_decl_593 g φ (e p l) = 0 := fun l hl => by
    have he : g.1.symm (e p l) = e p l := by rw [LinearEquiv.symm_apply_eq]; exact (hg.1 l hl).symm
    rw [h_step_21904, he]; exact h_step_5317 l hl
  have aux_sym_4336 : ∀ (ω : aux_sym_1797) (d : auxDef_270 p), aux_sym_198 p all d ((aux_sym_9758 g).1.symm ω) = aux_sym_198 p all (g.1 d) ω :=
    fun ω d => congrFun (aux_eq_lem_12698 g d) ω
  rw [D.finsupp_fld all φ i h_step_5317 hφ.1, D.finsupp_fld all (aux_decl_593 g φ) i h_step_54675 (hφ.aux_decl_593 g).1, aux_sym_5795,
    aux_sym_2444.eq_of_finset_lem_134 (g := aux_sym_9758 g) (of_zmod_lem_116 all hp.out.two_le hg), aux_sym_7913 _
        ⟨_, aux_lem_31338 all φ⟩]
  congr 1
  refine aux_eq_lem_12077 (fun ω ω' hw => ?_) (fun ω ω' hw => ?_) <;> funext d
  · have hd : aux_sym_5910 p i (g.1 d) ∧ aux_decl_593 g φ (g.1 d) = 0 :=
      ⟨of_zmod_lem_165 hg d.2.1, by rw [h_step_21904, LinearEquiv.symm_apply_apply]; exact d.2.2⟩
    show aux_sym_198 p _ d.1 _ = aux_sym_198 p _ d.1 _
    rw [aux_sym_4336, aux_sym_4336]
    exact congrFun hw ⟨_, hd⟩
  · have hd : aux_sym_5910 p i (g.1.symm d) ∧ φ (g.1.symm d) = 0 :=
      ⟨of_zmod_lem_85 hg d.2.1, by rw [← h_step_21904]; exact d.2.2⟩
    have hw' := congrFun hw ⟨_, hd⟩
    simp only [aux_decl_574, Function.comp_apply, zmodDef_244, aux_sym_4336, LinearEquiv.apply_symm_apply] at hw'
    exact hw'

structure AuxNs5856 (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  aux_sym_8746 : ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (finsetDef_233 p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : AuxNs339 i u u'), aux_sym_9758 (c.aux_sym_8265 p) • y u = y u'

theorem AuxNs5856.aux_eq_lem_6926 {y : (ℕ ↪ ℕ) → W.M.F} (h : AuxNs5856 i y) (u : ℕ ↪ ℕ) :
    ∃ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (finsetDef_233 p u i) ∧ W.F x = y u := by
  obtain ⟨x, hx, hxy⟩ := h.aux_sym_8746
  obtain ⟨c⟩ := AuxNs339.aux_nonempty_lem i all u
  obtain ⟨hf, ho⟩ := c.move (p := p)
  refine ⟨aux_sym_1917.move (aux_sym_9758 (c.aux_sym_8265 p)).1 x, hx.move hf ho, ?_⟩
  rw [← aux_eq_lem_8788 _ ⟨_, hx⟩, hxy, h.carry]

theorem eventually_filter_lem_26 {d : auxDef_270 p} (hd : d ≠ 0) : ∀ᶠ i in atTop, AuxNs5856 i fun u => (D.B all).F 1
    (aux_sym_2184 u d) := by
  filter_upwards [eventually_gt_atTop (d.support.sup id)] with i hi
  have hdi : aux_sym_5910 p i d := fun l hl => Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hi)
  have aux_sym_10764 : ∀ u : ℕ ↪ ℕ, aux_sym_2184 u d ≠ 0 := fun u h0 =>
    hd (Finsupp.mapDomain_injective u.injective (h0.trans Finsupp.mapDomain_zero.symm))
  refine ⟨⟨aux_sym_1917.F (Setoid.ker (aux_sym_198 p all d)), aux_sym_1917.aux_lem_28911 fun ω ω' hw => ?_, ?_⟩,
      fun u u' c => ?_⟩
  · exact aux_sym_2444.aux_eq_lem_4840 fun l hl =>
      aux_sym_2444.aux_iff_lem_1797.2 (AuxNs2836.aux_iff_lem_2007.1 hw _ (Finset.mem_image.2 ⟨l, hdi hl, rfl⟩))
  · rw [show aux_sym_2184 all d = d from Finsupp.mapDomain_id, aux_eq_lem_782 D hd]; rfl
  · rw [aux_lem_24201 D _ (aux_sym_10764 u), c.aux_eq_lem_10727 hdi]

theorem eventually_filter_lem_14 {φ : AuxNs781 p} (hφ : AuxNs5229 p φ) : ∀ᶠ i in atTop, AuxNs5856 i fun u =>
    (D.B all).H 1 (aux_decl_995 u φ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with i hi
  have h_step_5317 : ∀ l, i ≤ l → φ (e p l) = 0 := fun l hl => hN l (hi.trans hl)
  have h_step_23016 : aux_sym_384.aux_sym_7508 (Setoid.ker (zmodDef_244 all i φ)) (finsetDef_233 p all i) :=
    fun ω ω' hw => aux_lem_31338 all φ fun n hn => AuxNs2836.aux_iff_lem_2007.1 hw n hn
  have aux_sym_8526 : aux_decl_995 all φ = φ := Finsupp.basisSingleOne.ext fun n => by
    simp only [Finsupp.coe_basisSingleOne]; exact aux_eq_lem_7726 all φ n
  refine ⟨⟨aux_sym_1917.aux_sym_8411 (Setoid.ker (zmodDef_244 all i φ)) (finsetDef_233 p all i), aux_sym_1917.aux_lem_19386 h_step_23016, ?_⟩,
      fun u u' c => ?_⟩
  · rw [aux_sym_8526, D.finsupp_fld all φ i h_step_5317 hφ.1]
    exact eq_of_finset_lem_270 h_step_23016
  · rw [aux_eq_lem_9604 D _ (hφ.aux_decl_995 u), c.aux_eq_lem_13468 h_step_5317]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6342
