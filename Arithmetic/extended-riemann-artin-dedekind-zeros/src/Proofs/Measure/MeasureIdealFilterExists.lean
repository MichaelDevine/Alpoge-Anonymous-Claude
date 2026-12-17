module

public import Proofs.Matrix.MatrixIdealFilterEq
public import Proofs.Measure.MeasureIntegralTendsto6
public import Proofs.Measure.MeasurableMeasureIntegralIff3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824.MeasureIdealNs

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

theorem aux_exists_lem_472 {Λ : B.T.Sub Unit} (h : AuxNs311 B.T Λ) (a : ℝ) :
    ∃ φ : ℝ, ∀ z : M.F, (Set.range z.step).Finite → aux_sym_740 z a →
      B.T.aux_sym_388 ((B.aux_sym_4025 Λ h).aux_sym_195.aux_sym_344 z).pt.1 φ := by
  set v := (B.aux_sym_4025 Λ h).aux_sym_195 with aux_sym_6589
  refine ⟨2 * a + aux_sym_2926 h, fun z hfin hz => ?_⟩
  have h_step_10594 : Λ ∈ B.T.C Unit := B.T.fld_1412 _ h.1
  have h_step_622 : B.T.o ∈ B.T.C Unit := by
    have h0 : B.T.o.pow Unit ∈ B.T.C Unit := aux_sym_4249.aux_sym_223.aux_mem_lem_2553
    simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using h0
  have h_step_12054 := v.fld_791 z hfin
  have h_step_35476 : ∀ S, v.aux_sym_2528 S ∈ B.T.C Unit := fun S => (v.pure S).1
  have h_step_38546 : ∀ S, v.aux_sym_2528 S ≤ v.T.o := fun S => by
    simpa [aux_sym_4249.aux_sym_223.aux_eq_lem_16223] using (v.pure S).2.1
  have h_step_24291 : (v.fld_2693 z).pt.1 ∈ B.T.L Unit := (v.fld_2693 z).pt.2
  have hXC : (v.fld_2693 z).pt.1 ∈ B.T.C Unit := B.T.fld_1412 _ h_step_24291
  have aux_sym_8976 : B.T.aux_sym_9569 a Λ ≤ (v.fld_2693 z).pt.1 := by
    apply h_step_12054.1
    refine ⟨-a, ?_⟩
    dsimp only
    rw [hz.1, v.aux_eq_lem_9487, neg_neg]
    rfl
  have aux_sym_10764 : (v.fld_2693 z).pt.1 ≤ B.T.aux_sym_9569 (-a) Λ := by
    apply h_step_12054.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : a < β
    · rw [hz.2 β hβ, v.aux_eq_lem_7196]
      change B.T.aux_sym_9569 (-β) ⊥ ≤ B.T.aux_sym_9569 (-a) Λ
      rw [aux_sym_4249.aux_sym_223.aux_eq_lem_13946]
      exact bot_le
    · push_neg at hβ
      change B.T.aux_sym_9569 (-β) (v.aux_sym_2528 (z.step β)) ≤ B.T.aux_sym_9569 (-a) Λ
      exact ((aux_sym_4249.aux_sym_223.aux_sym_4375 (-β) (h_step_35476 _) h_step_10594).2 (h_step_38546 _)).trans
        (aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith) h_step_10594)
  have hY : (v.aux_sym_344 z).pt.1 = B.T.aux_sym_9569 z.aux_sym_181 (v.fld_2693 z).pt.1 := v.aux_eq_lem_4658 z
  have hm := abs_le.1 (aux_sym_4249.aux_sym_1256.aux_sym_740.aux_sym_9458 hz v.aux_sym_1852).2
  have hΛ := aux_lem_4337 h
  rw [hY]
  refine ⟨?_, ?_⟩
  · calc B.T.aux_sym_9569 (2 * a + aux_sym_2926 h) B.T.o ≤ B.T.aux_sym_9569 (z.aux_sym_181 + a + aux_sym_2926 h) B.T.o :=
          aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith) h_step_622
      _ = B.T.aux_sym_9569 z.aux_sym_181 (B.T.aux_sym_9569 a (B.T.aux_sym_9569 (aux_sym_2926 h) B.T.o)) := by
          rw [aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ h_step_622, aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ (B.T.aux_sym_7336 _ _ h_step_622)]
      _ ≤ B.T.aux_sym_9569 z.aux_sym_181 (B.T.aux_sym_9569 a Λ) :=
          (aux_sym_4249.aux_sym_223.aux_sym_4375 _ (B.T.aux_sym_7336 _ _ (B.T.aux_sym_7336 _ _ h_step_622)) (B.T.aux_sym_7336 _ _ h_step_10594)).2
            ((aux_sym_4249.aux_sym_223.aux_sym_4375 _ (B.T.aux_sym_7336 _ _ h_step_622) h_step_10594).2 hΛ.1)
      _ ≤ B.T.aux_sym_9569 z.aux_sym_181 (v.fld_2693 z).pt.1 :=
          (aux_sym_4249.aux_sym_223.aux_sym_4375 _ (B.T.aux_sym_7336 _ _ h_step_10594) hXC).2 aux_sym_8976
  · calc B.T.aux_sym_9569 z.aux_sym_181 (v.fld_2693 z).pt.1 ≤ B.T.aux_sym_9569 z.aux_sym_181 (B.T.aux_sym_9569 (-a) Λ) :=
          (aux_sym_4249.aux_sym_223.aux_sym_4375 _ hXC (B.T.aux_sym_7336 _ _ h_step_10594)).2 aux_sym_10764
      _ ≤ B.T.aux_sym_9569 z.aux_sym_181 (B.T.aux_sym_9569 (-a) (B.T.aux_sym_9569 (-aux_sym_2926 h) B.T.o)) :=
          (aux_sym_4249.aux_sym_223.aux_sym_4375 _ (B.T.aux_sym_7336 _ _ h_step_10594) (B.T.aux_sym_7336 _ _ (B.T.aux_sym_7336 _ _ h_step_622))).2
            ((aux_sym_4249.aux_sym_223.aux_sym_4375 _ h_step_10594 (B.T.aux_sym_7336 _ _ h_step_622)).2 hΛ.2)
      _ = B.T.aux_sym_9569 (z.aux_sym_181 + -a + -aux_sym_2926 h) B.T.o := by
          rw [aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ h_step_622, aux_sym_4249.aux_sym_223.aux_lem_19528 _ _ (B.T.aux_sym_7336 _ _ h_step_622)]
      _ ≤ B.T.aux_sym_9569 (-(2 * a + aux_sym_2926 h)) B.T.o := aux_sym_4249.aux_sym_223.aux_sym_9837 (by linarith) h_step_622

end aux_sym_10207.AuxNs1824.MeasureIdealNs
