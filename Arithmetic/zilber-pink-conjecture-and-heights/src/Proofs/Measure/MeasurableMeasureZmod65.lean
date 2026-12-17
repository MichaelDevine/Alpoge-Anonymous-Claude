module
public import Proofs.Measure.MeasureZmodPrime182
import Proofs.Finset.FinsetEq16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

namespace AuxNs3089

theorem of_nnreal_lem_472 (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n fun i μ => min (a i μ) t := by
  obtain ⟨hm, -, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨t, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right _ (hanti m μ), fun m hnm => ?_⟩
  funext μ
  simp [hz m hnm]

theorem aux_lem_31717 (ha : AuxNs5949 n a) (i : ℕ) : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  have h_step_41930 : MeasurableSet (aux_decl_165 p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (aux_lem_31020 (p := p)).1.1
  refine ⟨(hm i).indicator h_step_41930, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem le_of_nnreal_lem_196 (ha : AuxNs5949 n a) (t : ℝ≥0) (hE : AuxNs2909 E) :
    aux_sym_2804 (aux_sym_1256.aux_decl_243 W t (zmodPrimeNnrealDef_6 S n a) E) ≤ aux_sym_2804 (zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) t) E) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (L : aux_sym_1797 → ZMod (p ^ 0)), zmodPrimeNnrealDef_6 S 0 c L = 0 := by
      intro c L
      simp [zmodPrimeNnrealDef_6, aux_sym_4518]
    unfold aux_sym_1256.aux_decl_243
    split_ifs with h
    · have hc : (fun ω => E ω + h.choose ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ => Subsingleton.elim _ _
      rw [h0, hc, aux_eq_zero_lem_579, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_10020.aux_sym_3680, AuxNs4126.aux_eq_lem_10327 (fun g _ => aux_sym_9332 g), aux_sym_10020.aux_eq_zero_lem_2150]
      exact aux_sym_10020.aux_sym_6881 _
    · rw [aux_sym_10020.aux_eq_zero_lem_2150]
      exact aux_sym_10020.aux_sym_6881 _
  | succ m =>
    obtain ⟨B, hB⟩ := ha.2.1
    obtain ⟨aux_sym_991, h_step_2491, h_step_47734⟩ := aux_eq_lem_13345 hE
    have aux_sym_10764 := AuxNs1266.aux_decl_293 D t (fun i => aux_lem_31717 ha i) (by have := S.aux_sym_9678; omega)
      (ϱ := B + 1) (by positivity)
      (fun i μ => (Set.indicator_le_self _ _ μ).trans ((hB i μ).trans (le_add_of_nonneg_right zero_le_one)))
      (aux_sym_460 S ha).eqv (fun L hL => aux_lem_26495 S ha hL) h_step_47734
    rw [h_step_2491] at aux_sym_10764
    have hcap : ((fun _ _ => t) ⊓ fun i => aux_sym_9833.aux_sym_23 p (a i)) = fun i => aux_sym_9833.aux_sym_23 p fun μ => min (a i μ) t := by
      funext i μ
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, min_comm]
      · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
    have h_step_42453 := (aux_lem_26495 S (of_nnreal_lem_472 ha t) hE).aux_decl_3.2.1
    have hsq : aux_sym_2804 (aux_sym_1256.aux_decl_243 W t (zmodPrimeNnrealDef_6 S (m + 1) a) E) ^ 2 ≤
        aux_sym_2804 (zmodPrimeNnrealDef_6 S (m + 1) (fun i μ => min (a i μ) t) E) ^ 2 := by
      rw [h_step_42453]
      have hd := aux_le_lem_8617 (aux_sym_6141 W (m + 1) E) (aux_sym_1256.aux_decl_243 W t (zmodPrimeNnrealDef_6 S (m + 1) a) E)
        (nnreal_aux_3 D (m + 1) ((fun _ _ => t) ⊓ fun i => aux_sym_9833.aux_sym_23 p (a i)) E)
      rw [hcap] at aux_sym_10764 hd
      nlinarith [sq_nonneg (distNnrealIInfDef (aux_sym_6141 W (m + 1) E) (aux_sym_1256.aux_decl_243 W t (zmodPrimeNnrealDef_6 S (m + 1) a) E)
        (nnreal_aux_3 D (m + 1) (fun i => aux_sym_9833.aux_sym_23 p fun μ => min (a i μ) t) E))]
    nlinarith [aux_sym_10020.aux_sym_6881 (aux_sym_1256.aux_decl_243 W t (zmodPrimeNnrealDef_6 S (m + 1) a) E),
      aux_sym_10020.aux_sym_6881 (zmodPrimeNnrealDef_6 S (m + 1) (fun i μ => min (a i μ) t) E)]

end AuxNs3089

theorem eq_of_nnreal_lem_286 (ha : AuxNs5949 n a) (t : ℝ≥0) (hE : AuxNs2909 E) :
    aux_sym_1256.aux_decl_243 W t (zmodPrimeNnrealDef_6 S n a) E = zmodPrimeNnrealDef_6 S n (fun i μ => min (a i μ) t) E := by
  have hC := AuxNs3089.le_of_nnreal_lem_196 S ha t hE
  have hb : AuxNs5949 n fun i μ => min (a i μ) t := AuxNs3089.of_nnreal_lem_472 ha t
  obtain ⟨E', h_step_44198, hind⟩ := aux_sym_1256.aux_lem_9289 (ZMod (p ^ n)) hE.1
  have h_step_40091 : AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.2 ⟨hE, h_step_44198, hind.symm⟩
  set q := zmodPrimeNnrealDef_6 S n fun i μ => min (a i μ) t with hq
  set S' : aux_sym_1797 → ZMod (p ^ n) := fun ω => E ω + E' ω with hS'
  set u := zmodPrimeNnrealDef_6 S n a E' ⊞₂ t • aux_sym_9505 W S' with hu
  have hm : aux_sym_1256.aux_decl_243 W t (zmodPrimeNnrealDef_6 S n a) E = aux_decl_921 E u := eq_of_nnreal_lem_159 (W := W) (aux_sym_460 S ha).eqv t h_step_40091
  rw [hm] at hC ⊢
  have h_step_23624 : AuxStruct273 q := aux_sym_460 S hb
  have hbt : ∀ μ ∈ aux_decl_165 p, min (a 0 μ) t ≤ t := fun μ _ => min_le_right _ _
  have h_step_37999 : Le q fun E => t • aux_sym_9505 W E := of_nnreal_lem_111 S hb hbt
  have h_step_44607 : Loc S' := by
    obtain ⟨I, hI⟩ := h_step_40091.1
    refine ⟨I, ?_⟩
    intro x y hxy
    have h := hI hxy
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [hS', h.1, h.2]
  have aux_sym_3593 : auxDef_10189 S' (aux_sym_352 E E') := aux_sym_1069.aux_lem_24822 (aux_sym_352 E E') fun z => z.1 + z.2
  have h_step_54087 : aux_sym_34 (aux_sym_352 E E') (zmodPrimeNnrealDef_6 S n a E') := ((aux_sym_460 S ha).eqv.aux_sym_35 h_step_44198).mono (aux_sym_1069.aux_sym_2975 E E')
  have h_step_35279 : aux_sym_34 (aux_sym_352 E E') (t • aux_sym_9505 W S') := AuxNs4126.of_nnreal_lem_478 ((aux_sym_9660 (W := W) h_step_44607).mono aux_sym_3593) t
  have h_step_51867 : aux_sym_34 (aux_sym_352 E E') u := AuxNs4126.aux_sym_459 h_step_54087 h_step_35279
  have L1 : AuxNs1023 0 q (aux_sym_352 E E') (fun z => z.1 + z.2) (t • aux_sym_9505 W S') := by
    intro B hB hi
    have hiS : Indep B S' := hi.mono (aux_sym_1069.aux_lem_22342 B) aux_sym_3593
    exact (dist_eq_zero.2 (eq_of_zmod_nnreal_lem_49 S (fun z => z) hb hbt hB hiS)).le
  have h_step_5831 : AuxNs1023 0 q (aux_sym_352 E E') (fun z => z.1 + z.2) u := by
    have h := AuxNs1023.box h_step_23624 h_step_35279 h_step_54087 L1
    rwa [aux_sym_10020.aux_sym_7494 (t • aux_sym_9505 W S')] at h
  have L2 : AuxNs1023 0 q (aux_sym_352 E E') (fun z => -z.2) (zmodPrimeNnrealDef_6 S n a E') := by
    intro B hB hi
    have h_step_44864 : AuxNs2909 (aux_sym_352 B E') := aux_sym_3104.2 ⟨hB, h_step_44198, hi.mono (aux_sym_1069.aux_lem_22342 B) (aux_sym_1069.aux_sym_2975 E E')⟩
    have h_step_6099 : AuxNs2909 (aux_sym_352 B fun ω => -E' ω) := AuxNs2909.aux_lem_15845 h_step_44864 (by
      intro ω ω'
      simp [aux_sym_352, Prod.mk.injEq, neg_inj])
    have h1 := aux_sym_3613 S hb ha (fun i μ _ => min_le_left _ _) B (fun ω => -E' ω) h_step_6099
    rw [aux_eq_lem_3254 S ha h_step_44198] at h1
    exact (dist_eq_zero.2 h1).le
  have aux_sym_9010 : AuxNs1023 0 q (aux_sym_352 E E') (fun z => -z.2) u := AuxNs1023.box h_step_23624 h_step_54087 h_step_35279 L2
  have hshift : AuxNs1023 0 q (aux_sym_352 E E') Prod.fst u := by
    intro B hB hi
    obtain ⟨hB₁, hi₁⟩ := Indep.aux_sym_4519 hB hi fun z => Equiv.addRight (-z.2)
    set B₁ : aux_sym_1797 → ZMod (p ^ n) := fun ω => B ω + -E' ω with h_step_20692
    have e1 : q (fun ω => B₁ ω + (E ω + E' ω)) ⊞₂ u = q B₁ ⊞₂ u := dist_le_zero.1 (h_step_5831 B₁ hB₁ hi₁)
    have e2 : q B₁ ⊞₂ u = q B ⊞₂ u := dist_le_zero.1 (aux_sym_9010 B hB hi)
    have hk : (fun ω => B ω + E ω) = fun ω => B₁ ω + (E ω + E' ω) := by
      funext ω
      simp only [h_step_20692]
      abel
    show dist (q (fun ω => B ω + E ω) ⊞₂ u) (q B ⊞₂ u) ≤ 0
    rw [hk, e1, e2, dist_self]
  have hA : aux_sym_2804 (q E) ^ 2 - 0 * aux_sym_2804 (q E) ≤ aux_sym_6129 (q E) u :=
    le_of_nnreal_lem_94 (f := Prod.fst) h_step_23624 h_step_37999 h_step_40091.1 hE h_step_51867 hshift
  have h_step_53012 : q E ∈ {y : W.M.F | aux_sym_34 E y} := h_step_23624.eqv.aux_sym_35 hE
  have hB : aux_sym_6129 u (q E) ≤ aux_sym_6129 (aux_decl_921 E u) (q E) :=
    (dist_le_lem_121 (aux_lem_5172 E).1 (aux_lem_5172 E).2 u).2.2.1 (q E) h_step_53012
  have hd := aux_sym_10020.dist_lem (aux_decl_921 E u) (q E)
  rw [aux_sym_10020.aux_sym_876 (q E) u] at hA
  have hsq : dist (aux_decl_921 E u) (q E) ^ 2 ≤ 0 := by
    nlinarith [aux_sym_10020.aux_sym_6881 (aux_decl_921 E u), aux_sym_10020.aux_sym_6881 (q E)]
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := aux_decl_921 E u) (y := q E)])

end aux_sym_9833.Cone
