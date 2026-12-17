module
public import Proofs.Measure.MeasureIntegrableIntegralDefs14
public import Proofs.Measure.MeasurableMeasureIntegral114
public import Proofs.Measure.MeasureIntegralZmodMem4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_2444

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] (D : AuxNs413 W)

theorem integral_nnreal_mem_of_zmod_lem_3 {e e' : aux_sym_1797 → ZMod p} (he : AuxNs2909 (aux_sym_352 e e')) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Indep (aux_sym_352 e e') Z) (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, aux_sym_5666 p (d v)) (hc : ∀ v, aux_sym_5666 p (c v)) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, aux_sym_34 Z (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => (D.aux_sym_2265 (d v) (aux_sym_4010 e e' v) ⊞₂ (D.aux_sym_2265 (c v) e ⊞₂ D.aux_sym_2265 (c v) e')) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * aux_sym_3839 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂D.m +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 := by
  classical
  set E : Fin 2 → aux_sym_1797 → ZMod p := ![e, e']
  have h_step_266 : AuxNs2909 fun ω α => E α ω := by
    have h := aux_sym_1069.aux_lem_17925 he (finTwoArrowEquiv (ZMod p)).symm
    convert h using 2 with ω
    funext α
    fin_cases α <;> simp [E, aux_sym_352]
  obtain ⟨B, h_step_31667, h_step_43842⟩ := AuxNs2909.aux_lem_17258 he aux_sym_5944
  have hB : B.Is fun ω α => E α ω := by
    unfold aux_sym_788.Is at h_step_31667 ⊢
    rw [← h_step_31667]
    ext a b
    change (fun α => E α a) = (fun α => E α b) ↔ aux_sym_352 e e' a = aux_sym_352 e e' b
    constructor
    · intro h
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    · intro h
      have h1 : e a = e b := congrArg Prod.fst h
      have h2 : e' a = e' b := congrArg Prod.snd h
      funext α
      fin_cases α <;> simp [E, h1, h2]
  obtain ⟨B', hm, hF, -, hH⟩ := D.zmod_finsupp_ne_zero_lem h_step_266 hB
  have h_step_5840 : ∀ v : OnePoint (ZMod p), aux_sym_5910 p 2 (zmodDef_275 v) := by
    intro v l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [Finset.mem_range]
    by_contra h2
    apply hl
    have h0 : l ≠ 0 := by omega
    have h1 : l ≠ 1 := by omega
    induction v using OnePoint.rec with
    | infty => simp [zmodDef_275, aux_sym_4249.aux_sym_1256.e, Finsupp.single_apply, Ne.symm h1]
    | coe s => simp [zmodDef_275, aux_sym_4249.aux_sym_1256.e, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
  have aux_sym_8385 : ∀ γ, aux_sym_5666 p γ → ∀ v, B'.F γ (zmodDef_275 v) = D.aux_sym_2265 γ (aux_sym_4010 e e' v) := by
    intro γ hγ v
    rw [hF γ (zmodDef_275 v) hγ (ne_zero_of_zmod_lem_21 v) (h_step_5840 v)]
    congr 1
    funext ω
    induction v using OnePoint.rec with
    | infty => simp [zmodDef_275, aux_sym_4010, Fin.sum_univ_two, E, aux_sym_4249.aux_sym_1256.e]
    | coe s => simp [zmodDef_275, aux_sym_4010, Fin.sum_univ_two, E, aux_sym_4249.aux_sym_1256.e, ZMod.natCast_zmod_val]
  have hV : ∀ γ, aux_sym_5666 p γ → AuxNs5099.V B' γ = D.aux_sym_2265 γ e ⊞₂ D.aux_sym_2265 γ e' := by
    intro γ hγ
    unfold AuxNs5099.V
    have i0 : aux_sym_5910 p 2 (aux_sym_4249.aux_sym_1256.e p 0) := by
      intro l hl
      simp [aux_sym_4249.aux_sym_1256.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    have aux_sym_7635 : aux_sym_5910 p 2 (aux_sym_4249.aux_sym_1256.e p 1) := by
      intro l hl
      simp [aux_sym_4249.aux_sym_1256.e, Finsupp.support_single_ne_zero] at hl
      simp [hl]
    rw [hF γ _ hγ (aux_ne_zero_lem_5 0) i0, hF γ _ hγ (aux_ne_zero_lem_5 1) aux_sym_7635]
    congr 2 <;> funext ω <;> simp [Fin.sum_univ_two, E, aux_sym_4249.aux_sym_1256.e]
  have hunif : ∀ s : OnePoint (ZMod p), AuxNs2909 (aux_sym_4010 (p := p) e e' s) := by
    intro s
    induction s using OnePoint.rec with
    | infty => exact aux_sym_1069.aux_sym_10511 he
    | coe s =>
      let f : ZMod p × ZMod p →+ ZMod p :=
        AddMonoidHom.fst _ _ + (AddMonoidHom.mulLeft ((s.val : ZMod p))).comp (AddMonoidHom.snd _ _)
      have hf : Function.Surjective f := fun a => ⟨(a, 0), by simp [f]⟩
      have h := AuxNs2909.comp he (aux_lem_30302 f hf)
      convert h using 1
      funext ω
      simp [f, aux_sym_4010, aux_sym_352]
  have hon : ∀ s : OnePoint (ZMod p), ∀ γ, aux_sym_5666 p γ →
      AuxNs3846 (D.aux_sym_2265 γ (aux_sym_4010 e e' s)) ∧ B.aux_sym_7508 (D.aux_sym_2265 γ (aux_sym_4010 e e' s)) := by
    intro s γ hγ
    have hu : AuxNs2909 fun ω (_ : Unit) => aux_sym_4010 (p := p) e e' s ω := by
      have h := aux_sym_1069.aux_lem_17925 (hunif s) (Equiv.funUnique Unit (ZMod p)).symm
      convert h using 2 with ω
      funext u
      simp
    obtain ⟨𝒦, -, hmem, hK, -⟩ := D.flat (E := fun (_ : Unit) => aux_sym_4010 (p := p) e e' s) hu
    have hx := hK _ (hmem γ () hγ)
    refine ⟨hx.1, aux_sym_34.on hx.2 ?_⟩
    unfold aux_sym_788.auxDef_12924
    rw [← h_step_31667]
    intro a b hab
    change aux_sym_352 e e' a = aux_sym_352 e e' b at hab
    have h1 : e a = e b := congrArg Prod.fst hab
    have h2 : e' a = e' b := congrArg Prod.snd hab
    change (fun _ : Unit => aux_sym_4010 (p := p) e e' s a) = fun _ : Unit => aux_sym_4010 (p := p) e e' s b
    induction s using OnePoint.rec with
    | infty => simp [aux_sym_4010, h2]
    | coe s => simp [aux_sym_4010, h1, h2]
  have aux_sym_4336 : ∀ s : OnePoint (ZMod p), (∀ l, 2 ≤ l → auxDef_13650 s (Finsupp.single l 1) = 0) ∧ auxDef_13650 s ≠ 0 := by
    intro s
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      induction s using OnePoint.rec with
      | infty => simp [auxDef_13650, finsuppDef_53, Finsupp.single_apply, Ne.symm h0]
      | coe s => simp [auxDef_13650, finsuppDef_53, Finsupp.single_apply, Ne.symm h0, Ne.symm h1]
    · have h1 := (iff_of_zmod_lem_13 (s := s) (t := OnePoint.infty)).1 (by rw [h]; rfl)
      have h2 := (iff_of_zmod_lem_13 (s := s) (t := ((0 : ZMod p) : OnePoint (ZMod p)))).1 (by rw [h]; rfl)
      rw [h1] at h2
      exact OnePoint.infty_ne_coe _ h2
  have hpos : ∀ v ∈ N, ∀ γ, aux_sym_5666 p γ → AuxNs5099.AuxNs11 B' γ (y v) := by
    intro v aux_sym_6589 γ hγ s
    have hoff : B.aux_sym_10349 W (y v) := aux_sym_34.aux_sym_90 (hy v aux_sym_6589) h_step_43842
    constructor
    · have h := hon s γ hγ
      change 0 ≤ aux_sym_6129 (y v) (B'.F γ (zmodDef_275 s))
      rw [aux_sym_8385 γ hγ s, aux_sym_876, aux_sym_9868 h.1 h.2 hoff]
    · have h := hH γ (auxDef_13650 s) hγ (aux_sym_4336 s).1 (aux_sym_4336 s).2
      change 0 ≤ aux_sym_6129 (y v) (B'.H γ (auxDef_13650 s))
      rw [aux_sym_876, aux_sym_9868 h.1 h.2 hoff]
  have h_step_25907 : aux_sym_312 p N (fun v => (D.aux_sym_2265 (d v) (aux_sym_4010 e e' v) ⊞₂ (D.aux_sym_2265 (c v) e ⊞₂ D.aux_sym_2265 (c v) e')) ⊞₂ y v) s =
      aux_sym_312 p N (fun v => (AuxNs5099.aux_sym_378 B' (d v) v ⊞₂ AuxNs5099.V B' (c v)) ⊞₂ y v) s := by
    congr 1
    funext v
    rw [hV (c v) (hc v)]
    change _ = (B'.F (d v) (zmodDef_275 v) ⊞₂ _) ⊞₂ y v
    rw [aux_sym_8385 (d v) (hd v) v]
  rw [h_step_25907, integral_nnreal_mem_of_zmod_lem B' N d c hd hc hpos s, hm]

end aux_sym_9833.Cone
