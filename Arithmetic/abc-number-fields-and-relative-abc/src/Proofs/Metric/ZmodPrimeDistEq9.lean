import Proofs.Metric.ZmodPrimeDist21
import Proofs.Measure.MeasureZmodPrime45

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020 AuxNs1721

namespace AuxNs4215

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : aux_sym_6687 W (j + 1)} {x' y' : aux_sym_6687 W j}

omit [NeZero p] in
theorem eq_of_zmod_nnreal_lem_40 (θ : ℝ≥0) (y : aux_sym_6687 W (j + 1)) (y' : aux_sym_6687 W j) (E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) :
    zmodNnrealDef_17 θ y y' (aux_decl_292 E₁ E₂ 6) E₂ = nnrealDef_28 θ fun v => y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold zmodNnrealDef_17
  congr 1
  funext v
  congr 2
  funext ω
  simp only [aux_decl_292]
  push_cast
  ring

theorem aux_lem_10157 {z : aux_sym_6687 W j} (hz : Eqv z) : Eqv (z.up (j + 1)) :=
  hz.comp (zmod_lem_146 (Nat.le_succ j))

theorem of_zmod_lem_190 (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (v : ℤ) :
    aux_sym_34 (aux_sym_352 E₁ E₂) (y (aux_decl_292 E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  aux_sym_459 ((hy.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE v)).1).mono
      (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) v))
    (((aux_lem_10157 hy').aux_sym_35 (aux_sym_3104.1 hE).2.1).mono (aux_sym_2975 _ _))

variable [W.IsDense]

theorem aux_lem_24895 (hd : DistNnrealStruct l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hA : AuxNs2909 (aux_sym_352 A₁ A₂)) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (hi : Indep (aux_sym_352 A₁ A₂) (aux_sym_352 E₁ E₂)) (v : ℤ) :
    (l • x (aux_decl_292 A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (aux_decl_292 E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (aux_decl_292 A₁ A₂ v) ⊞₂ y (aux_decl_292 E₁ E₂ v)) := by
  obtain ⟨h_step_54936, h_step_49254, iL⟩ := aux_sym_3104.1 (aux_lem_31063 hA v)
  have hx' := AuxNs4037.aux_lem_33210 (Nat.le_succ j) hd.aux_sym_2841.2.1
  refine aux_eq_lem_14527 iL (aux_lem_5398 hi v) ((hd.aux_sym_2841.1.aux_sym_3123 _ h_step_54936).smul _) (of_nnreal_lem_478 (hd.aux_sym_2841.1.eqv.aux_sym_35 h_step_54936) _)
    ((hx'.aux_sym_3123 _ h_step_49254).smul _) (of_nnreal_lem_478 (hx'.eqv.aux_sym_35 h_step_49254) _)
    ((hy.aux_sym_35 (aux_sym_3104.1 (aux_lem_31063 hE v)).1).mono (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) v))
    (((aux_lem_10157 hy').aux_sym_35 (aux_sym_3104.1 hE).2.1).mono (aux_sym_2975 _ _))

theorem dist_le_of_zmod_lem (hp : 7 ≤ p) (hd : DistNnrealStruct l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (ht : 0 ≤ t)
    (hπ : ∀ E E₂, AuxNs2909 (aux_sym_352 E E₂) → aux_sym_2804 (aux_sym_10645 (zmodNnrealDef_17 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hA : AuxNs2909 (aux_sym_352 A₁ A₂)) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (hi : Indep (aux_sym_352 A₁ A₂) (aux_sym_352 E₁ E₂)) (σ : auxDef_4947) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))) ≤ δ) :
    dist (σ • ((q (aux_decl_292 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ zmodNnrealDef_17 θ y y' (aux_decl_292 E₁ E₂ 6) E₂))
      ((q (aux_decl_292 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ zmodNnrealDef_17 θ y y' (aux_decl_292 E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := AuxNs4037.aux_lem_33210 (Nat.le_succ j) hd.aux_sym_2841.2.1
  have split := hd.split A₁ A₂ (aux_sym_352 E₁ E₂) (fun v => y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => of_zmod_lem_190 hy hy' hE _
  have hπ' := hπ _ _ (aux_lem_31063 hE 6)
  rw [eq_of_zmod_nnreal_lem_40] at hπ' ⊢
  set u := (q (aux_decl_292 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    nnrealDef_28 θ fun v => y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ y'.up (j + 1) E₂
  set w := nnrealDef_28 θ fun v => (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
      (y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ y'.up (j + 1) E₂)
  have aux_sym_3679 : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have aux_sym_5944 : Loc (aux_sym_352 (aux_sym_352 A₁ A₂) (aux_sym_352 E₁ E₂)) := hA.1.aux_sym_352 hE.1
  have fl : ∀ v : Fin 3, aux_sym_34 (aux_sym_352 (aux_sym_352 A₁ A₂) (aux_sym_352 E₁ E₂))
      ((l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂
          (y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨h_step_54936, h_step_49254, -⟩ := aux_sym_3104.1 (aux_lem_31063 hA (aux_sym_1186 v))
    refine aux_sym_459 (aux_sym_459 ?_ ?_) ((of_zmod_lem_190 hy hy' hE _).mono (aux_sym_2975 _ _))
    · exact ((of_nnreal_lem_478 (hd.aux_sym_2841.1.eqv.aux_sym_35 h_step_54936) _).mono
          (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) _)).mono
        (aux_sym_10186 _ _)
    · exact ((of_nnreal_lem_478 (hx'.eqv.aux_sym_35 h_step_49254) _).mono (aux_sym_2975 _ _)).mono (aux_sym_10186 _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (dist_sum_le_of_nnreal_lem_4 hp aux_sym_5944 fl θ σ).trans
        ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [aux_lem_24895 hd hy hy' hA hE hi]
    exact hσ v
  have aux_sym_9805 := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at aux_sym_9805
  linarith

theorem of_zmod_lem_217 (hp : 7 ≤ p) (hd : DistNnrealStruct l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : nnrealDef_24 θ y y' y₄)
    {A₁ A₂ E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hA : AuxNs2909 (aux_sym_352 A₁ A₂)) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (hi : Indep (aux_sym_352 A₁ A₂) (aux_sym_352 E₁ E₂)) :
    aux_decl_921 (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))
            ((q (aux_decl_292 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ zmodNnrealDef_17 θ y y' (aux_decl_292 E₁ E₂ 6) E₂) =
      q (aux_decl_292 A₁ A₂ 6) ⊞₂ y₄ (aux_decl_292 E₁ E₂ 6) := by
  obtain ⟨h_step_54936, h_step_49254, iL⟩ := aux_sym_3104.1 (aux_lem_31063 hA 6)
  have hx' := AuxNs4037.aux_lem_33210 (Nat.le_succ j) hd.aux_sym_2841.2.1
  rw [hr.2 _ _ (aux_lem_31063 hE 6)]
  refine aux_eq_lem_10843 iL (aux_lem_5398 hi 6) (aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) 6)
      (hd.aux_sym_2841.2.2.aux_sym_3123 _ h_step_54936)
    (hd.aux_sym_2841.2.2.eqv.aux_sym_35 h_step_54936) ((hx'.aux_sym_3123 _ h_step_49254).smul _) (of_nnreal_lem_478 (hx'.eqv.aux_sym_35 h_step_49254) _) ?_
  rw [eq_of_zmod_nnreal_lem_40]
  exact of_nnreal_lem_312 hp hE.1 (fun v => of_zmod_lem_190 hy hy' hE _) θ

theorem dist_le_of_zmod_lem_5 (hp : 7 ≤ p) (hd : DistNnrealStruct l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : nnrealDef_24 θ y y' y₄) (ht : 0 ≤ t)
    (hπ : ∀ E E₂, AuxNs2909 (aux_sym_352 E E₂) → aux_sym_2804 (aux_sym_10645 (zmodNnrealDef_17 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hA : AuxNs2909 (aux_sym_352 A₁ A₂)) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (hi : Indep (aux_sym_352 A₁ A₂) (aux_sym_352 E₁ E₂)) (σ : auxDef_4947) {δ : ℝ}
    (keep : auxDef_10189 (aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))) (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)))
    (h_step_55530 : auxDef_10189 (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)) (aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
          (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))) ≤ δ) :
    dist (σ • (q (aux_decl_292 A₁ A₂ 6) ⊞₂ y₄ (aux_decl_292 E₁ E₂ 6))) (q (aux_decl_292 A₁ A₂ 6) ⊞₂ y₄ (aux_decl_292 E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← of_zmod_lem_217 hp hd hy hy' hr hA hE hi]
  exact (dist_le_lem_115 keep h_step_55530 _).trans (dist_le_of_zmod_lem hp hd hy hy' ht hπ hA hE hi σ hσ)

end AuxNs4215

open AuxNs4215 in
theorem aux_lem_22963 : AuxNs4215 := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := aux_lem_9289 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
      (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : aux_sym_1797 => ())
  set E₁ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : AuxNs2909 (aux_sym_352 E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := aux_lem_9289 (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : aux_sym_1797 → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : AuxNs2909 (aux_sym_352 A₁ A₂) := hA
  replace hi : Indep (aux_sym_352 A₁ A₂) (aux_sym_352 E₁ E₂) := hi
  have hx := hd.aux_sym_2841.1
  have hx' := AuxNs4037.aux_lem_33210 (Nat.le_succ j) hd.aux_sym_2841.2.1
  have hq := hd.aux_sym_2841.2.2
  have h_step_49254 := (aux_sym_3104.1 hA).2.1
  have h_step_46415 := (aux_sym_3104.1 hE).2.1
  have h_step_54936 : ∀ s, AuxNs2909 (aux_decl_292 A₁ A₂ s) := fun s => (aux_sym_3104.1 (aux_lem_31063 hA s)).1
  have h_step_3717 : ∀ s, AuxNs2909 (aux_decl_292 E₁ E₂ s) := fun s => (aux_sym_3104.1 (aux_lem_31063 hE s)).1
  have fL : ∀ s, auxDef_10189 (aux_decl_292 A₁ A₂ s) (aux_sym_352 A₁ A₂) := aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _)
  have fL' : ∀ s, auxDef_10189 (aux_decl_292 E₁ E₂ s) (aux_sym_352 E₁ E₂) := aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _)
  have h_step_33342 : ∀ s, AuxNs2909 (aux_sym_352 (aux_decl_292 A₁ A₂ s) (aux_decl_292 E₁ E₂ s)) :=
      fun s => aux_lem_10183 (h_step_54936 s) (h_step_3717 s) (hi.mono (fL s) (fL' s))
  have h_step_40745 : ∀ s, AuxNs2909 (aux_sym_352 (aux_decl_292 E₁ E₂ s) (aux_decl_292 A₁ A₂ s)) := fun s =>
    aux_lem_10183 (h_step_3717 s) (h_step_54936 s) (hi.symm.mono (fL' s) (fL s))
  have aux_sym_2424 : AuxNs2909 (aux_sym_352 (aux_sym_27 p j ∘ A₂) (aux_sym_27 p j ∘ E₂)) :=
      AuxNs4037.aux_lem_10117 (Nat.le_succ j) (Nat.le_succ j)
    (aux_lem_10183 h_step_49254 h_step_46415 (hi.mono (aux_sym_2975 _ _) (aux_sym_2975 _ _)))
  have u₂' : AuxNs2909 (aux_sym_352 (aux_sym_27 p j ∘ E₂) (aux_sym_27 p j ∘ A₂)) :=
      AuxNs4037.aux_lem_10117 (Nat.le_succ j) (Nat.le_succ j)
    (aux_lem_10183 h_step_46415 h_step_49254 (hi.symm.mono (aux_sym_2975 _ _) (aux_sym_2975 _ _)))
  have aux_sym_1497 : ∀ z : aux_sym_6687 W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω =>
      (aux_sym_27 p j ∘ A₂) ω + (aux_sym_27 p j ∘ E₂) ω :=
    fun z => congrArg z (AuxNs4037.eq_of_zmod_lem_3 (Nat.le_succ j) _ _)
  have h_step_46673 : ∀ z : aux_sym_6687 W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω =>
      (aux_sym_27 p j ∘ E₂) ω + (aux_sym_27 p j ∘ A₂) ω :=
    fun z => congrArg z (AuxNs4037.eq_of_zmod_lem_3 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, h_step_12132⟩ := aux_eq_lem_11780 hA hi (aux_sym_10186 E₁ E₂) (aux_sym_2975 E₁ E₂)
    have h_step_36836 : ∀ s, aux_decl_574 σ (aux_decl_292 A₁ A₂ s) = fun ω => aux_decl_292 A₁ A₂ s ω + aux_decl_292 E₁ E₂ s ω := fun s => by
      rw [aux_eq_lem_11925, σ₁, σ₂, of_zmod_lem_12]
    have h_step_28872 : ∀ s, aux_decl_574 σ (aux_decl_292 E₁ E₂ s) = aux_decl_292 E₁ E₂ s := fun s => aux_eq_lem_16666 h_step_12132 (fL' s)
    have h_step_34994 : aux_decl_574 σ E₂ = E₂ := aux_eq_lem_16666 h_step_12132 (aux_sym_2975 _ _)
    have part : aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)) =
        aux_sym_352 (fun ω => aux_decl_292 A₁ A₂ 6 ω + aux_decl_292 E₁ E₂ 6 ω) (aux_decl_292 E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (h_step_36836 6) ω) (congrFun (h_step_28872 6) ω)
    have keep : auxDef_10189 (aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)))
        (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have h_step_55530 : auxDef_10189 (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))
        (aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))) ≤ 2 * d := by
      intro v
      rw [aux_sym_5795, aux_sym_5795, aux_sym_5795, smul_comm σ l, smul_comm σ l, (aux_lem_10157 hd.aux_sym_2841.2.1.eqv) σ _ h_step_49254,
          hx.eqv σ _ (h_step_54936 _),
        h_step_36836, σ₂, (aux_lem_10157 hy').aux_sym_35 h_step_46415 σ h_step_34994, hy.aux_sym_35 (h_step_3717 _) σ (h_step_28872 _), aux_sym_1497]
      exact (dist_lem_19 _ _ _ _).trans ((add_le_add (h₂ _ _ aux_sym_2424) (h₁ _ _ (h_step_33342 _))).trans_eq (by ring))
    have main := dist_le_of_zmod_lem_5 hp hd hy hy' hr ht hπ hA hE hi σ keep h_step_55530 hσ
    rw [aux_sym_5795, hq.eqv σ _ (h_step_54936 6), h_step_36836, hr.1.aux_sym_35 (h_step_3717 6) σ (h_step_28872 6)] at main
    exact of_dist_lem_5 hq.eqv hr.1 (h_step_33342 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := aux_eq_lem_11780 hE hi.symm (aux_sym_10186 A₁ A₂) (aux_sym_2975 A₁ A₂)
    have h_step_28872 : ∀ s, aux_decl_574 σ (aux_decl_292 E₁ E₂ s) = fun ω => aux_decl_292 E₁ E₂ s ω + aux_decl_292 A₁ A₂ s ω := fun s => by
      rw [aux_eq_lem_11925, σ₁, σ₂, of_zmod_lem_12]
    have h_step_36836 : ∀ s, aux_decl_574 σ (aux_decl_292 A₁ A₂ s) = aux_decl_292 A₁ A₂ s := fun s => aux_eq_lem_16666 σA (fL s)
    have h_step_8876 : aux_decl_574 σ A₂ = A₂ := aux_eq_lem_16666 σA (aux_sym_2975 _ _)
    have part : aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)) =
        aux_sym_352 (aux_decl_292 A₁ A₂ 6) (fun ω => aux_decl_292 E₁ E₂ 6 ω + aux_decl_292 A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (h_step_36836 6) ω) (congrFun (h_step_28872 6) ω)
    have keep : auxDef_10189 (aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)))
        (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have h_step_55530 : auxDef_10189 (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))
        (aux_decl_574 σ (aux_sym_352 (aux_decl_292 A₁ A₂ 6) (aux_decl_292 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
            (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂
              (l • x (aux_decl_292 A₁ A₂ (aux_sym_1186 v)) ⊞₂ y (aux_decl_292 E₁ E₂ (aux_sym_1186 v)))) ≤ 2 * d := by
      intro v
      rw [aux_sym_5795, aux_sym_5795, aux_sym_5795, smul_comm σ l, smul_comm σ l, (aux_lem_10157 hd.aux_sym_2841.2.1.eqv).aux_sym_35 h_step_49254 σ h_step_8876,
        hx.eqv.aux_sym_35 (h_step_54936 _) σ (h_step_36836 _), (aux_lem_10157 hy') σ _ h_step_46415, hy σ _ (h_step_3717 _), σ₂, h_step_28872, h_step_46673]
      refine (dist_lem_19 _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [aux_sym_7494 (l • _), aux_sym_7494 (l • _)]
        exact h₂ _ _ u₂'
      · rw [aux_sym_7494 (l • _), aux_sym_7494 (l • _)]
        exact h₁ _ _ (h_step_40745 _)
    have main := dist_le_of_zmod_lem_5 hp hd hy hy' hr ht hπ hA hE hi σ keep h_step_55530 hσ
    rw [aux_sym_5795, hq.eqv.aux_sym_35 (h_step_54936 6) σ (h_step_36836 6), hr.1 σ _ (h_step_3717 6), h_step_28872, aux_sym_7494 (q _),
        aux_sym_7494 (q _)] at main
    exact of_dist_lem_5 hr.1 hq.eqv (h_step_40745 6) (main.trans_eq (by ring))

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

namespace AuxNs5809

theorem dist_le_lem_383 {K : Type} [Field K] {W : AuxStruct53 K} {u v : W.M.F} {d : ℝ}
    (h : aux_sym_2804 v ^ 2 - d * aux_sym_2804 v ≤ aux_sym_6129 v u) : dist u v ^ 2 ≤
        aux_sym_2804 u ^ 2 - aux_sym_2804 v ^ 2 + 2 * d * aux_sym_2804 v := by
  rw [aux_sym_6129, dist_comm] at h
  linarith

end AuxNs5809

open AuxNs5809 in
theorem aux_lem_20450 : AuxNs5809 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo aux_sym_10764 hν E hE
  set a := aux_sym_2804 (L.G j E)
  set b := aux_sym_2804 (L'.G j E)
  have ha : a ^ 2 = j * aux_sym_197 η := (L.good j).aux_sym_9005 h hE
  have hb : b ^ 2 = j * aux_sym_197 η' := (L'.good j).aux_sym_9005 h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have aux_sym_989 : 0 ≤ b := dist_nonneg
  have aux_sym_4153 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := aux_le_lem_7037 hy (AuxNs2796.of_nnreal_lem_113 (L.good j).aux_sym_2841 l) aux_sym_10764 hE
  rw [aux_eq_lem_14871] at hn
  have hp0 : aux_sym_2804 (aux_sym_10645 (y E)) ≤ ν := hν E hE
  have aux_sym_1930 : 0 ≤ aux_sym_2804 (y E) := dist_nonneg
  have hp1 : 0 ≤ aux_sym_2804 (aux_sym_10645 (y E)) := dist_nonneg
  have hip := le_of_nnreal_lem_94 (AuxNs2796.of_nnreal_lem_113 (L'.good j).aux_sym_2841 l)
      (((L'.good j).aux_sym_10656 h').smul l) hE.1
    (f := id) hE (hy.aux_sym_35 hE) (aux_iff_lem_910.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ aux_sym_2804 (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, aux_eq_lem_14871] using dist_le_lem_383 hip
  obtain ⟨E', h_step_42058, ind⟩ := aux_lem_9289 (ZMod (p ^ j)) hE.1
  have aux_sym_6653 : 0 ≤ d := dist_nonneg.trans (hlo E' E (aux_sym_3104.2 ⟨h_step_42058, hE, ind⟩))
  have hsq : aux_sym_2804 (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ aux_sym_1930 (by linarith) 2
  have aux_sym_5336 : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have aux_sym_5555 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl aux_sym_6653) (by linarith)
  have aux_sym_3657 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.aux_sym_4366 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

private theorem of_zmod_lem_62 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) :
    AuxNs2909 (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ∧ AuxNs2909 (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) ∧
      Indep (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) (aux_sym_352 (aux_sym_5456 p j ∘ L) (aux_sym_5456 p j ∘ L')) :=
  aux_sym_3104.1 ((aux_lem_29502 hL ((zmod_bijective_lem_7 j).prodMap (zmod_bijective_lem_7 j))).comp
    (aux_lem_18682 (Equiv.prodProdProdComm _ _ _ _)))

private theorem of_zmod_nnreal_lem_18 [W.IsDense] (c : ℝ≥0) {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hL : AuxNs2909 (aux_sym_352 L L'))
    {x y : W.M.F} (hx : aux_sym_34 (aux_sym_5456 p j ∘ L) x) (hy : aux_sym_34 (aux_sym_5456 p j ∘ L') y) :
    (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ x) ⊞₂ (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L') ⊞₂ y) =
      c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := of_zmod_lem_62 hL
  obtain ⟨e, e', aux_sym_6283⟩ := aux_sym_3104.1 low
  have hx := hx.mono (aux_sym_10186 _ (aux_sym_5456 p j ∘ L'))
  have hy := hy.mono (aux_sym_2975 (aux_sym_5456 p j ∘ L) _)
  have aux_sym_10448 : c • aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ L) (aux_sym_1611 p 0 ∘ L')) =
      c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ L') := by
    rw [(aux_sym_9780 aux_sym_6283).1, aux_sym_7451]
  refine ⟨?_, (dist_eq_lem_62 ind ((aux_lem_13361 low.1).smul c) (of_nnreal_lem_478 (aux_sym_9660 low.1) c) hx hy).2⟩
  rw [aux_sym_10448]
  exact (dist_eq_lem_155 ind ((aux_lem_13361 e.1).smul c) ((aux_lem_13361 e'.1).smul c) (aux_sym_10448 ▸ (aux_lem_13361 low.1).smul c)
    (of_nnreal_lem_478 ((aux_sym_9660 e.1).mono (aux_sym_10186 _ _)) c)
        (of_nnreal_lem_478 ((aux_sym_9660 e'.1).mono (aux_sym_2975 _ _)) c) hx hy).2.2

private theorem zmod_lem_132 (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    aux_sym_5456 p j (x + (s : ZMod (p ^ (j + 1))) * y) =
            aux_sym_5456 p j x + (s : ZMod (p ^ j)) * aux_sym_5456 p j y + κ (aux_sym_1611 p 0 x, aux_sym_1611 p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := zmod_eq_lem_19 (p := p) j
  obtain ⟨κ₂, h₂⟩ := zmod_eq_lem_162 (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (aux_sym_1611 p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, aux_sym_2518, zmod_eq_lem_170 (Nat.le_succ j), map_intCast]
  ring

private theorem of_zmod_lem_243 (A₁ A₂ : aux_sym_1797 → ZMod (p ^ (j + 1))) (s : ℤ) :
    aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ aux_decl_292 A₁ A₂ s) (aux_sym_1611 p 0 ∘ A₂)) =
        aux_sym_9505 W (aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)) := by
  refine aux_eq_lem_12077 (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [aux_sym_352, aux_decl_292, Prod.mk.injEq, Function.comp, aux_sym_1907, aux_sym_2518] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem aux_lem_8708 : primeNnrealDef_7 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := aux_lem_31063 hA s
  obtain ⟨-, h_step_39723, -⟩ := of_zmod_lem_62 hL
  obtain ⟨h_step_54936, aux_sym_2424, -⟩ := aux_sym_3104.1 h_step_39723
  obtain ⟨low, high, ind⟩ := of_zmod_lem_62 hA
  obtain ⟨-, h_step_49254, -⟩ := aux_sym_3104.1 high
  obtain ⟨s₁, s₂⟩ := of_zmod_nnreal_lem_18 c hL (hx.eqv.aux_sym_35 h_step_54936) (hx'.eqv.aux_sym_35 aux_sym_2424)
  obtain ⟨κ, hκ⟩ := zmod_lem_132 (p := p) (j := j) s
  set aux_sym_5249 := aux_sym_352 (aux_sym_1611 p 0 ∘ A₁) (aux_sym_1611 p 0 ∘ A₂)
  set H := aux_decl_292 (aux_sym_5456 p j ∘ A₁) (aux_sym_5456 p j ∘ A₂) s
  have uH : AuxNs2909 H := (aux_sym_3104.1 (aux_lem_31063 high s)).1
  have aux_sym_3413 : auxDef_10189 H (aux_sym_352 (aux_sym_5456 p j ∘ A₁) (aux_sym_5456 p j ∘ A₂)) :=
      aux_lem_12929 (aux_sym_10186 _ _) (aux_sym_2975 _ _) s
  have aux_sym_2954 : aux_sym_5456 p j ∘ aux_decl_292 A₁ A₂ s = fun ω => H ω + κ (aux_sym_5249 ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • aux_sym_9505 W aux_sym_5249 ⊞₂ x (fun ω => H ω + κ (aux_sym_5249 ω)) = c • aux_sym_9505 W aux_sym_5249 ⊞₂ x H := by
    rw [aux_sym_7494, eq_of_nnreal_lem_301 hx.eqv hxF uH (ind.symm.mono aux_sym_3413 fun _ _ e => e) κ, aux_sym_7494]
  show (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ aux_decl_292 A₁ A₂ s) ⊞₂ x (aux_sym_5456 p j ∘ aux_decl_292 A₁ A₂ s)) ⊞₂
      (c • aux_sym_9505 W (aux_sym_1611 p 0 ∘ A₂) ⊞₂ x' (aux_sym_5456 p j ∘ A₂)) = _
  rw [s₁, s₂, of_zmod_lem_243, aux_sym_2954, carry]
  exact (dist_eq_lem_62 ind ((aux_lem_13361 low.1).smul c) (of_nnreal_lem_478 (aux_sym_9660 low.1) c)
      ((hx.eqv.aux_sym_35 uH).mono aux_sym_3413)
    ((hx'.eqv.aux_sym_35 h_step_49254).mono (aux_sym_2975 _ _))).2.symm

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_4366

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {j : ℕ}

private theorem eq_of_zmod_lem_262 {m : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod m) : aux_decl_292 E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [aux_decl_292]

private theorem eq_of_zmod_lem_137 {m : ℕ} (E₁ E₂ : aux_sym_1797 → ZMod m) : aux_decl_292 E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [aux_decl_292]

private theorem of_zmod_lem_65 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    AuxNs2909 (aux_sym_1611 p 0 ∘ L) ∧ AuxNs2909 (aux_sym_5456 p j ∘ L) ∧ Indep (aux_sym_1611 p 0 ∘ L) (aux_sym_5456 p j ∘ L) :=
  aux_sym_3104.1 (aux_lem_29502 hL (zmod_bijective_lem_7 j))

private theorem of_nnreal_lem_356 {c : ℝ≥0} {x : aux_sym_6687 W j} (hx : AuxStruct273 x) : AuxStruct273 (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := of_zmod_lem_65 hL
  · simp only [pre]
    rw [aux_sym_5795, smul_comm, aux_sym_7913 g e.1, hx.eqv g _ L₁]
    rfl
  · exact (aux_eq_lem_716 ind ((aux_lem_13361 e.1).smul c) ((aux_lem_5172 _).1.smul c _ (aux_sym_9660 e.1))
        (hx.eqv.aux_sym_35 L₁)).2
      (hx.aux_sym_3123 _ L₁)

omit [W.IsDense] in
private theorem of_nnreal_lem_343 (c : ℝ≥0) : AuxStruct273 fun E : aux_sym_1797 → ZMod (p ^ j) => c • aux_sym_9505 W E :=
  ⟨fun g E hE => by rw [smul_comm, aux_sym_7913 g hE.1], fun _ hE => (aux_lem_13361 hE.1).smul c⟩

omit [W.IsDense] in
private theorem zmod_eq_of_nnreal_lem_2 (c : ℝ≥0) {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) :
    pre c (fun E : aux_sym_1797 → ZMod (p ^ j) => c • aux_sym_9505 W E) L = c • aux_sym_9505 W L := by
  have split : aux_sym_9505 W L = aux_sym_9505 W (aux_sym_1611 p 0 ∘ L) ⊞₂ aux_sym_9505 W (aux_sym_5456 p j ∘ L) :=
    (aux_eq_lem_12077 (fun _ _ e => (zmod_bijective_lem_7 j).1 e)
        (aux_lem_24822 (fun y => (aux_sym_1611 p 0 y, aux_sym_5456 p j y)) L)).trans
      (aux_sym_9780 (of_zmod_lem_65 hL).2.2).1
  simp only [pre]
  rw [split, aux_sym_7451]

private theorem of_nnreal_lem_247 (h_step_25942 : primeNnrealDef_7) {c : ℝ≥0} {x x' : aux_sym_6687 W j} (hx : AuxStruct273 x)
    (hF : Le x fun E => c • aux_sym_9505 W E)
    (hx' : AuxStruct273 x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := h_step_25942 hx hF hx' L L' hL 1
  have zero := h_step_25942 hx hF hx' L L' hL 0
  rw [eq_of_zmod_lem_262, eq_of_zmod_lem_262, h _ _ (aux_lem_18343 hL (aux_lem_21441 j) (aux_lem_21441 j))] at one
  rw [eq_of_zmod_lem_137, eq_of_zmod_lem_137] at zero
  rw [one, zero]

theorem aux_lem_12777 (h_step_32103 : primeNnrealDef_7) : primeNnrealDef_6 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨of_nnreal_lem_356 hx, fun L L' hL => ?_, fun x' hx' h => of_nnreal_lem_247 h_step_32103 hx hF hx' h⟩
  have := of_nnreal_lem_247 h_step_32103 hx hF (of_nnreal_lem_343 c) hF L L' hL
  rwa [zmod_eq_of_nnreal_lem_2 c (aux_sym_3104.1 hL).2.1] at this

end aux_sym_5167.E.AuxNs6906

end

end
