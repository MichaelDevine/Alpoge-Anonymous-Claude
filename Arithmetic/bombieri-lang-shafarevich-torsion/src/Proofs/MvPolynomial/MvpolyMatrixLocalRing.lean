import Proofs.General.AuxDefs6
import Proofs.Matrix.MatrixDetSubmoduleNeZero2

noncomputable section

open MvPolynomial IsLocalRing aux_sym_4033

namespace aux_sym_7646

theorem aux_lem_18792 : AuxStruct206 → algHomComapDef → auxDef_3903 → matrixDef_278 → AuxNs4048 → matrixDef_3 → Stab := by
  intro aux_sym_6199 fl sf hu ht hj s N d
  obtain ⟨q₁, p₁, hu⟩ := hu s N d
  obtain ⟨q₂, p₂, ht⟩ := ht s N d
  refine ⟨q₁ * q₂, Nat.mul_pos p₁ p₂, ?_⟩
  intro n a b k _ F hq ha hd hF h0 hM
  let E := AlgebraicClosure k
  have h_step_49614 : ((q₁ * q₂ : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k E)]
    exact (map_ne_zero _).2 hq
  rw [Nat.cast_mul] at h_step_49614
  have mm := (aux_sym_6199.aux_sym_6299 s N k F).2.2.2.2.2.1 E (algebraMap k E)
  have hF' : auxDef_4469 d (map (algebraMap k E) F) := mm.2.2.2.2 d hF
  have f1 : comapDef_7 n d a b ⊤ F := ((fl s N n d a b k ⊤ F hF).1 h0).2 hM
  have f2 : comapDef_7 n d a b ⊤ (map (algebraMap k E) F) :=
    ((fl s N n d a b k ⊤ F hF).2.2 f1).2.2 E ⊤ (by
      ext x
      simp [ValuationSubring.mem_comap])
  have hY : ∀ Y : Matrix (Fin N) (Fin N) E, mvpolyMatrixSumDef_6 Y (map (algebraMap k E) F) = 0 → Y = 0 := by
    intro Y hY
    obtain ⟨g, y, Z, aux_sym_5944, rfl, h1, h2⟩ := hj s N d E _ Y hF' hY
    have hG : auxDef_4469 d (aux_sym_6299 g.val (map (algebraMap k E) F)) := ((aux_sym_6199.aux_sym_6299 s N E _).2.2.2.1 d hF').1 g.val
    have aux_sym_2616 := ((fl s N n d a b E ⊤ _ hF').2.2 f2).2.1 1 g (map_one _) fun i j =>
      ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
    rw [C_1, one_mul] at aux_sym_2616
    have hT : AuxNs458 (aux_sym_6299 g.val (map (algebraMap k E) F)) := by
      intro K _ _ O _ h hO hh i j
      have hK := ((aux_sym_6199.aux_sym_6299 s N E _).2.2.2.2.2.1 K (algebraMap E K)).2.2.2.2 d hG
      have aux_sym_9157 := ((fl s N n d a b E ⊤ _ hG).2.2 aux_sym_2616).2.2 K O (by
        ext x
        exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => hO x⟩)
      have aux_sym_3991 := ((fl s N n d a b K O _ hK).2.2 aux_sym_9157).1
      refine ((sf s N n d a b K O _ 1 h ha hd hK aux_sym_9157 ?_).2 rfl i j).1
      rw [Units.val_one, C_1, one_mul, hh]
      exact aux_sym_3991
    rw [hu E _ Z (left_ne_zero_of_mul h_step_49614) hG hT aux_sym_5944 h2, ht E _ y (right_ne_zero_of_mul h_step_49614) hG hT h1]
    simp
  refine AuxNs5272.aux_ne_zero_lem_731 (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff α) fun y hy => ?_
  funext q
  have h1 : mvpolyMatrixSumDef_6 (Matrix.of fun i j => y (i, j)) F = 0 := eq_zero_iff.2 fun α =>
    ((aux_sym_6199.aux_sym_6299 s N k F).2.2.2.2.2.2.1 (Matrix.of fun i j => y (i, j)) (fun _ => α) q).trans (hy α)
  have h2 := hY _ (by rw [← mm.2.1, h1, map_zero])
  exact (map_eq_zero (algebraMap k E)).1 (congrFun (congrFun h2 q.1) q.2)

end aux_sym_7646
