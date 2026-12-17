module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasurePrimeContinuousEq2
public import Proofs.Measure.MeasurePrimeDistNe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (η : aux_sym_3096 p W.M) (s : OnePoint (aux_sym_7932 p))

theorem aux_eq_lem_11166 {g : auxDef_4947} (hg : ∀ s', g • η.aux_sym_347 s' = η.aux_sym_347 s') (z : W.M.F) :
    AuxNs4528.aux_sym_281 s (g • z) η = AuxNs4528.aux_sym_281 s z η :=
  aux_eq_lem_8056 η s hg z

theorem aux_le_lem_5613 {Δ Γ : Type} [Fintype Γ] [AddCommGroup Γ] {T : aux_sym_1797 → Δ} (hT : Loc T) (hη : ∀ s', aux_sym_34 T (η.aux_sym_347 s'))
    {R : (aux_sym_1797 → Γ) → W.M.F} (hR : AuxStruct273 R) (h_step_10213 : Le R R) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) :
    0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (R E)) η := by
  haveI : Infinite (OnePoint (aux_sym_7932 p)) :=
    Infinite.of_injective (fun x : aux_sym_7932 p => (x : OnePoint (aux_sym_7932 p))) OnePoint.coe_injective
  refine ge_of_tendsto (AuxNs4528.tendsto_nhds_lem_252 (AuxNs4528.aux_sym_2745 _ (R E)) η) (Filter.Eventually.of_forall fun s' => ?_)
  rw [AuxNs4528.aux_eq_lem_12057]
  exact aux_le_lem_4315 hR h_step_10213 hE ((hη s').aux_lem_32935 hT)

theorem aux_le_lem_2211 {Δ : Type} {T : aux_sym_1797 → Δ} (hT : Loc T) (hη : ∀ s', aux_sym_34 T (η.aux_sym_347 s')) {u : W.M.F} (hu : AuxNs3134 u) :
    AuxNs4528.aux_sym_281 s u η ≤ AuxNs4528.aux_sym_281 s (aux_decl_921 T u) η := by
  obtain ⟨I₁, hI₁⟩ := hT
  obtain ⟨I₂, hI₂⟩ := hu
  have h_step_32633 : DependsOn (aux_sym_352 T (aux_sym_9859 I₂)) ((I₁ ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) := by
    intro x y hxy
    show (T x, aux_sym_9859 I₂ x) = (T y, aux_sym_9859 I₂ y)
    refine Prod.ext (hI₁ fun i hi => hxy i ?_) (funext fun i => hxy i ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ i.2)
  have h_step_21010 : AuxNs6681 (I₁ ∪ I₂) u := (hI₂.mono fun ω ω' h => congrArg Prod.snd h).aux_sym_7447 h_step_32633
  have h_step_26067 : DependsOn T ((I₁ ∪ I₂ : Finset aux_sym_247) : Set aux_sym_247) :=
    hI₁.mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
  exact le_of_finset_lem_53 η s h_step_26067 h_step_21010 fun g hg => aux_eq_lem_11166 η s (fun s' => hη s' g hg) u

theorem aux_le_lem_9519 {Δ Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] {T : aux_sym_1797 → Δ} (hT : Loc T) (hη : ∀ s', aux_sym_34 T (η.aux_sym_347 s'))
    {L : aux_sym_1797 → Γ} {Y : aux_sym_1797 → Θ} (hL : AuxNs2909 L) (h_step_22339 : Indep L Y) (h_step_23698 : auxDef_10189 L T) (h_step_27748 : auxDef_10189 Y T)
    {x R : (aux_sym_1797 → Γ) → W.M.F} (hx : AuxStruct273 x) (hR : AuxStruct273 R) (hxR : AuxStruct273 fun E => x E ⊞₂ R E) (hle : Le x R)
    (h_step_10213 : Le R R) {z' : W.M.F} (hz' : AuxNs3846 z') (h_step_4959 : aux_sym_34 Y z') :
    AuxNs4528.aux_sym_281 s (x L ⊞₂ z') η ≤ AuxNs4528.aux_sym_281 s (R L ⊞₂ z') η := by
  have hfix : ∀ {aux_sym_2771 : Type} {Z : aux_sym_1797 → aux_sym_2771} {u v : W.M.F}, aux_sym_34 Z u → aux_sym_34 Z v → aux_sym_34 Z (u ⊞₂ v) :=
    fun hu aux_sym_6589 => (aux_lem_5172 _).1.box _ hu _ aux_sym_6589
  obtain ⟨A, hA, h_step_4202⟩ := aux_lem_9289 Γ hT
  have h_step_6018 : auxDef_10189 (aux_sym_352 L Y) T := fun ω ω' h => Prod.ext (h_step_23698 ω ω' h) (h_step_27748 ω ω' h)
  have h_step_42221 : Indep A L := h_step_4202.mono (fun _ _ h => h) h_step_23698
  have h_step_5869 : Indep (aux_sym_352 A L) Y := ((h_step_4202.mono (fun _ _ h => h) h_step_6018).aux_lem_58 h_step_22339).1
  have h_step_10882 : AuxNs2909 (aux_sym_352 (fun ω => L ω + -A ω) A) := (aux_sym_3104.2 ⟨hL, hA, h_step_42221.symm⟩).aux_lem_5600 fun a => -a
  have h_step_32148 : AuxNs2909 (fun ω => L ω + -A ω) := h_step_10882.aux_decl_90
  have hV : ∀ {u : W.M.F}, aux_sym_34 A u → aux_sym_34 (aux_sym_352 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have h_step_22745 : ∀ {u : W.M.F}, aux_sym_34 L u → aux_sym_34 (aux_sym_352 A L) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have h_step_44154 : ∀ {u : W.M.F}, aux_sym_34 (fun ω => L ω + -A ω) u → aux_sym_34 (aux_sym_352 A L) u := fun h => h.mono fun ω ω' h => by
    have h1 : A ω = A ω' := congrArg Prod.fst h
    have h2 : L ω = L ω' := congrArg Prod.snd h
    show L ω + -A ω = L ω' + -A ω'
    rw [h1, h2]
  have h_step_23329 : ∀ {aux_sym_2771 : Type} {Z : aux_sym_1797 → aux_sym_2771} {u : W.M.F}, auxDef_10189 Z T → aux_sym_34 Z u → aux_sym_34 T u := fun aux_sym_5944 h => h.mono aux_sym_5944
  have aux_sym_3081 := hR.eqv.aux_sym_35 h_step_32148
  have aux_sym_6833 := hR.aux_sym_3123 _ h_step_32148
  have aux_sym_1319 := hR.aux_sym_3123 _ hL
  have e1 : x L ⊞₂ R (fun ω => L ω + -A ω) = x A ⊞₂ R (fun ω => L ω + -A ω) := by
    have h := hle A (fun ω => L ω + -A ω) h_step_10882.swap
    have hsum : (fun ω => A ω + (L ω + -A ω)) = L := funext fun ω => by abel
    rwa [hsum] at h
  have e2 : R L ⊞₂ R A = R (fun ω => L ω + -A ω) ⊞₂ R A := by
    have h := h_step_10213 (fun ω => L ω + -A ω) A h_step_10882
    have hsum : (fun ω => L ω + -A ω + A ω) = L := funext fun ω => by abel
    rwa [hsum] at h
  have s1 := AuxNs4528.aux_le_lem_10053 η s (x L ⊞₂ z') (R fun ω => L ω + -A ω)
  have p1 := aux_le_lem_5613 η hT hη hR h_step_10213 h_step_32148
  have r1 : (x L ⊞₂ z') ⊞₂ R (fun ω => L ω + -A ω) = z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω) := by
    rw [aux_sym_7494 (x L) z', ← (dist_eq_lem_62 h_step_5869.symm hz' h_step_4959 (h_step_22745 (hx.eqv.aux_sym_35 hL)) (h_step_44154 aux_sym_3081)).2, e1]
  have s2 := AuxNs4528.aux_le_lem_10053 η s (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) (R A)
  have p2 := aux_le_lem_5613 η hT hη hR h_step_10213 hA
  have r2 : (z' ⊞₂ (x A ⊞₂ R fun ω => L ω + -A ω)) ⊞₂ R A = (x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L) := by
    rw [← (dist_eq_lem_62 h_step_5869.symm hz' h_step_4959 (hfix (hV (hx.eqv.aux_sym_35 hA)) (h_step_44154 aux_sym_3081)) (hV (hR.eqv.aux_sym_35 hA))).2,
      aux_sym_7494 (x A), ← (dist_eq_lem_62 h_step_10882.aux_lem_150 aux_sym_6833 aux_sym_3081 (hx.eqv.aux_sym_35 hA) (hR.eqv.aux_sym_35 hA)).2,
      aux_sym_7494 (x A) (R A), (dist_eq_lem_62 h_step_10882.aux_lem_150 aux_sym_6833 aux_sym_3081 (hR.eqv.aux_sym_35 hA) (hx.eqv.aux_sym_35 hA)).2, ← e2,
      ← (dist_eq_lem_62 h_step_42221.symm aux_sym_1319 (hR.eqv.aux_sym_35 hL) (hR.eqv.aux_sym_35 hA) (hx.eqv.aux_sym_35 hA)).2,
      (dist_eq_lem_62 h_step_5869.symm hz' h_step_4959 (h_step_22745 (hR.eqv.aux_sym_35 hL)) (hV (hfix (hR.eqv.aux_sym_35 hA) (hx.eqv.aux_sym_35 hA)))).2,
      aux_sym_7494 (z' ⊞₂ R L), aux_sym_7494 (R A) (x A)]
  have hu : aux_sym_34 T (z' ⊞₂ R L) := hfix (h_step_23329 h_step_27748 h_step_4959) (h_step_23329 h_step_23698 (hR.eqv.aux_sym_35 hL))
  have h_step_2834 : Loc (aux_sym_352 A T) := by
    obtain ⟨I₁, h₁⟩ := hA.1
    obtain ⟨I₂, h₂⟩ := hT
    refine ⟨I₁ ∪ I₂, fun ω ω' h => Prod.ext (h₁ fun i hi => h i ?_) (h₂ fun i hi => h i ?_)⟩
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi))
  have hfst : ∀ {u : W.M.F}, aux_sym_34 A u → aux_sym_34 (aux_sym_352 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.fst h
  have hsnd : ∀ {u : W.M.F}, aux_sym_34 T u → aux_sym_34 (aux_sym_352 A T) u := fun h => h.mono fun _ _ h => congrArg Prod.snd h
  have h_step_13645 : AuxNs3134 ((x A ⊞₂ R A) ⊞₂ (z' ⊞₂ R L)) := (hfix (hfst (hxR.eqv.aux_sym_35 hA)) (hsnd hu)).aux_lem_32935 h_step_2834
  have aux_sym_7098 := aux_le_lem_2211 η s hT hη h_step_13645
  rw [aux_eq_lem_2134 h_step_4202 (fun _ _ h => h) (hxR.aux_sym_3123 A hA) (hxR.eqv.aux_sym_35 hA) hu,
    (show aux_decl_921 T (z' ⊞₂ R L) = z' ⊞₂ R L from aux_eq_lem_16652 ((aux_lem_5172 T).1.aux_sym_571 (aux_lem_5172 T).2) hu)] at aux_sym_7098
  rw [r1] at s1
  rw [r2] at s2
  rw [aux_sym_7494 (R L) z']
  linarith

theorem dist_le_of_nnreal_lem_55 {N : ℕ} (hN : 1 ≤ N) {Γ Γ' : Type} [Fintype Γ] [AddCommGroup Γ] {L : aux_sym_1797 → Γ'} {Y : aux_sym_1797 → Γ}
    {aux_sym_9454 : aux_sym_1797 → Fin N → Γ} (hYW : AuxNs2909 (aux_sym_352 Y aux_sym_9454)) (h_step_26368 : Indep L (aux_sym_352 Y aux_sym_9454)) {z : W.M.F} (hz : AuxNs3846 z)
    (h_step_45742 : aux_sym_34 L z) {e : (aux_sym_1797 → Γ) → W.M.F} (he : AuxStruct273 e) (c : ℝ≥0) (σ : Fin N → auxDef_4947)
    (h_step_29290 : ∀ j, aux_decl_574 (σ j) L = L) (h_step_53145 : ∀ j, aux_decl_574 (σ j) Y = fun ω => Y ω + aux_sym_9454 ω j)
    (h_step_4438 : ∀ j s', σ j • η.aux_sym_347 s' = η.aux_sym_347 s') :
    AuxNs4528.aux_sym_281 s (z ⊞₂ e Y) η - c * aux_sym_6129 (aux_sym_9505 W Y) (e Y) - aux_sym_2804 (e Y) * dist η (AuxNs4528.aux_sym_2745 _ (c • aux_sym_9505 W aux_sym_9454)) / √(N : ℝ) ≤
      AuxNs4528.aux_sym_281 s z η :=
  dist_le_of_nnreal_lem_66 η s hN hYW h_step_26368 hz h_step_45742 he c σ h_step_29290 h_step_53145 h_step_4438

end aux_sym_9833.Cone
