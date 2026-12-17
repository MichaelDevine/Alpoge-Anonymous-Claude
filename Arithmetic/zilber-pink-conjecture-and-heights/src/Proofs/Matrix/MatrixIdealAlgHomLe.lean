module
public import Proofs.Matrix.MatrixIdealAlgHom
public import Proofs.Matrix.MatrixIdealEnnrealEq2
public import Proofs.Matrix.MatrixSubmoduleIdealEq2
import Proofs.Matrix.MatrixSubmoduleLinearMapEqZero5
import Proofs.Matrix.MatrixSubmoduleEnnrealLe3

@[expose] public section

noncomputable section
open scoped ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

theorem aux_le_lem_9908 (𝔟 : AuxNs4727 M) (s : O) (E : ℝ) : 0 ≤ B.iInfDef_5 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem aux_le_lem_1558 (𝔟 : AuxNs4727 M) (s : O) {E : ℝ} (hE : 0 ≤ E) : B.iInfDef_5 𝔟 s E ≤ E * 𝔟.aux_sym_332 := by
  set T := B.T
  set I := B.aux_sym_2528 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1))
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.fld_288 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1))
  have hrk : T.aux_sym_332 I = 𝔟.aux_sym_332 := by rw [hpure.2, AuxNs4727.aux_sym_5305 𝔟 hp]
  have h_step_3053 : T.rel I (T.aux_sym_9569 E I) = ENNReal.ofReal (E * 𝔟.aux_sym_332) := by
    have h := AuxNs4651.ennreal_eq_lem_11 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.aux_sym_7315 bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      (B.aux_decl_385 (aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) ⊔ T.aux_sym_9569 E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I (B.aux_decl_385 (aux_sym_8762 (s, 1) 0) (B.aux_sym_2528 (𝔟.b 0)) ⊔ T.aux_sym_9569 E I) ≤ T.rel I (T.aux_sym_9569 E I) :=
    AuxNs2399.aux_le_lem_9646 _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.aux_sym_332 := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.aux_sym_9569 E I)).toReal := ENNReal.toReal_mono (by rw [h_step_3053]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.aux_sym_332 := by rw [h_step_3053, ENNReal.toReal_ofReal hnn]

theorem aux_eq_zero_lem_1446 (s : O) (E : ℝ) : B.iInfDef_5 (AuxNs4727.const (⊤ : M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (B.aux_le_lem_9908 _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      (B.T.rel (B.aux_sym_2528 ((AuxNs4727.const (⊤ : M.Sub Unit)).aux_sym_347 (algebraMap O 𝔽 s, 1)))
        (B.aux_decl_385 (aux_sym_8762 (s, 1) e) (B.aux_sym_2528 ((AuxNs4727.const (⊤ : M.Sub Unit)).b e)) ⊔
          B.T.aux_sym_9569 E (B.aux_sym_2528 ((AuxNs4727.const (⊤ : M.Sub Unit)).aux_sym_347 (algebraMap O 𝔽 s, 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  rw [AuxNs4727.aux_eq_lem_3140, AuxNs4727.aux_eq_lem_15885]
  set t : Matrix Unit (Fin 1) O := aux_sym_8762 (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ => 1 with hr
  have aux_sym_6778 : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, aux_sym_8762]
  have hmono : ∀ {X Y : B.T.Sub (Fin 1)}, X ≤ Y → B.aux_decl_385 t X ≤ B.aux_decl_385 t Y := fun h =>
    (B.iso Unit).monotone (AuxStruct26.Sub.aux_lem_91 _ ((B.iso (Fin 1)).symm.monotone h))
  have hr' : B.aux_decl_385 r (B.aux_sym_2528 (⊤ : M.Sub Unit)) ≤ B.aux_sym_2528 (⊤ : M.Sub (Fin 1)) :=
    le_trans (B.aux_sym_6195 r ⊤) (B.aux_sym_2528.monotone le_top)
  have hle : B.aux_sym_2528 (⊤ : M.Sub Unit) ≤ B.aux_decl_385 t (B.aux_sym_2528 (⊤ : M.Sub (Fin 1))) := by
    calc B.aux_sym_2528 (⊤ : M.Sub Unit) = B.aux_decl_385 (t * r) (B.aux_sym_2528 (⊤ : M.Sub Unit)) := by rw [aux_sym_6778, B.matrix_eq_lem_4]
      _ = B.aux_decl_385 t (B.aux_decl_385 r (B.aux_sym_2528 (⊤ : M.Sub Unit))) := (B.eq_of_matrix_lem_531 t r _).symm
      _ ≤ B.aux_decl_385 t (B.aux_sym_2528 (⊤ : M.Sub (Fin 1))) := hmono hr'
  rw [B.T.aux_sym_7315 (le_sup_of_le_left hle)]
  simp

theorem aux_eq_zero_lem_43 (s : O) (E : ℝ) : B.iInfDef_5 (AuxNs4727.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold iInfDef_5
  simp only [AuxNs4727.aux_eq_lem_3140, B.aux_eq_lem_7196]
  simp [B.T.aux_sym_7315 bot_le]

end AuxNs281
end aux_sym_9833.Field
