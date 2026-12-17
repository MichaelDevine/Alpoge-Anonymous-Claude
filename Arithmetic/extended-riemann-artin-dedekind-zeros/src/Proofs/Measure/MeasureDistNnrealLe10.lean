module

public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureMatrixDetEq15
public import Proofs.Measure.MeasureDistSqrtLe3
public import Proofs.Measure.MeasureFilterDistLe14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1306

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open AuxNs207 aux_sym_1069

variable {w : aux_sym_9833.AuxNs1686}

theorem dist_le_lem_98 {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) {A : aux_sym_1797 → Γ} {X : aux_sym_1797 → Δ} (h_step_34477 : AuxNs2909 (aux_sym_352 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, aux_sym_10033.AuxNs2652 (y v) R) (hy' : ∀ v, aux_sym_10033.AuxNs2652 (y' v) R')
    (hs : ∀ v, aux_sym_10033.AuxNs2652 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, aux_sym_34 A (y v)) (hX : ∀ v, aux_sym_34 X (y' v)) :
    dist ((matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) y R hy).aux_sym_228.aux_sym_347
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) y' R' hy').aux_sym_228.aux_sym_347
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h
    have h3 := aux_sym_2202.1
    rw [h.1, h.2] at h3
    simp at h3
  obtain ⟨J, aux_sym_5952⟩ := h_step_34477.1
  have h_step_37372 : DependsOn A (J : Set aux_sym_247) := by
    intro ω ω' h
    exact congrArg Prod.fst (aux_sym_5952 h)
  have h_step_23792 : DependsOn X (J : Set aux_sym_247) := by
    intro ω ω' h
    exact congrArg Prod.snd (aux_sym_5952 h)
  obtain ⟨g₀, I', h_step_42495, hex⟩ := finset_exists_lem_3 J J
  have h_step_27284 : DependsOn (aux_decl_574 g₀ X) (I' : Set aux_sym_247) := by
    have h := hex.finset_lem (J := ∅) (by simp) (Z := X) (by simpa using h_step_23792)
    simpa using h
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 h_step_42495).1.symm
  have h_step_43301 : AuxNs2909 A := aux_sym_1069.aux_sym_9113 h_step_34477
  have hUY : AuxNs2909 (aux_decl_574 g₀ X) := (aux_sym_1069.aux_sym_10511 h_step_34477).aux_decl_574 g₀
  have h_step_44914 : AuxNs2909 (aux_sym_352 A (aux_decl_574 g₀ X)) := aux_sym_3104.2 ⟨h_step_43301, hUY, of_finset_lem_76 h_step_37372 h_step_27284 hdisj⟩
  obtain ⟨g, hgA, h_step_40088⟩ := aux_lem_2523 h_step_34477.1 h_step_44914.1 (aux_lem_22646 h_step_34477 h_step_44914)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, aux_sym_34 (aux_decl_574 g₀ X) (g • y' v) := fun v => by
    rw [← h_step_40088]
    exact (hX v).smul g
  have hint : ∀ v, aux_sym_10033.AuxNs2652 (g • y v) R := fun v => AuxNs1028.AuxNs2793.aux_lem_1490 (hy v) g
  have hint' : ∀ v, aux_sym_10033.AuxNs2652 (g • y' v) R' := fun v => AuxNs1028.AuxNs2793.aux_lem_1490 (hy' v) g
  have hints : ∀ v, aux_sym_10033.AuxNs2652 (g • (y v ⊞₂ y' v)) (R + R') := fun v => AuxNs1028.AuxNs2793.aux_lem_1490 (hs v) g
  have aux_sym_903 : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toAuxStruct53.aux_eq_lem_10995 g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, aux_sym_10033.AuxNs2652 (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← aux_sym_903 v]
    exact hints v
  have key := MeasureDistNs3.dist_le_of_finset_lem_9 hν aux_sym_2202 h_step_44914 (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix h_step_37372 h_step_27284 hdisj
  have aux_sym_5829 : ∀ (u₁ aux_sym_2424 : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, aux_sym_10033.AuxNs2652 (u₁ v) S)
      (h₂ : ∀ v, aux_sym_10033.AuxNs2652 (aux_sym_2424 v) S), u₁ = aux_sym_2424 →
      (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) u₁ S h₁).aux_sym_228.aux_sym_347
          ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (matrixDetDef_15 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v)) (aux_lem_11125 hν) aux_sym_2424 S h₂).aux_sym_228.aux_sym_347
          ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ aux_sym_2424 S h₁ h₂ e
    subst e
    rfl
  have aux_sym_10280 := MeasureMatrixNs45.eq_of_matrix_det_lem_2 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
    (aux_lem_11125 hν) g (fun v => y v ⊞₂ y' v) (R + R') hs hints hp
  have E2 := MeasureMatrixNs45.eq_of_matrix_det_lem_2 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
    (aux_lem_11125 hν) g y' R' hy' hint' hp
  have aux_sym_2639 := MeasureMatrixNs45.eq_of_matrix_det_lem_2 (fun v => aux_sym_439 (ν v)) (fun v => det_lem_46 (ν v))
    (aux_lem_11125 hν) g y R hy hint hp
  have L1 := aux_sym_5829 (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (aux_sym_903 v).symm)
  have aux_sym_6390 := aux_sym_5829 (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans aux_sym_10280, E2, aux_sym_6390.symm.trans aux_sym_2639] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toAuxStruct53.aux_eq_lem_10995 g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end aux_sym_10207.AuxNs1306
