import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearRankNs

open Module

section Rank
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem finrank_submodule_eq_lem_26 (f : V →ₗ[k] V') (S : Submodule k V) [FiniteDimensional k S] :
    finrank k (S.map f) + finrank k (LinearMap.ker f ⊓ S : Submodule k V) = finrank k S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h1

theorem finrank_le_of_submodule_lem_28 (f : V →ₗ[k] V') {T W : Submodule k V} [FiniteDimensional k W]
    (h : T ≤ W) :
    finrank k (W.map f) + finrank k T ≤ finrank k W + finrank k (T.map f) := by
  have : FiniteDimensional k T := Submodule.finiteDimensional_of_le h
  have hW := finrank_submodule_eq_lem_26 f W
  have hT := finrank_submodule_eq_lem_26 f T
  have : FiniteDimensional k (LinearMap.ker f ⊓ W : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hm := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  omega

end Rank

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem matrix_linear_eq_of_submodule_lem_62 (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.fst k F F') = V.map (LinearMap.fst k F F') ^ n :=
  Submodule.map_pow V (AlgHom.fst k F F') n

theorem matrix_linear_eq_of_submodule_lem_16 (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.snd k F F') = V.map (LinearMap.snd k F F') ^ n :=
  Submodule.map_pow V (AlgHom.snd k F F') n

theorem matrix_linear_eq_of_submodule_lem_6 (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.fst k F F') =
      V.map (LinearMap.fst k F F') * W.map (LinearMap.fst k F F') :=
  Submodule.map_mul V W (AlgHom.fst k F F')

theorem matrix_linear_eq_of_submodule_lem_14 (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.snd k F F') =
      V.map (LinearMap.snd k F F') * W.map (LinearMap.snd k F F') :=
  Submodule.map_mul V W (AlgHom.snd k F F')

theorem matrix_linear_prop_of_submodule_lem_112 {X : Frame k F} {X' : Frame k F'} {g : ℕ} {U V : Submodule k (F × F')}
    (matrix_eq_zero_lem_168 : ConvexMeasureIndexNs2 X X' g U) (h : V ≤ U) : ConvexMeasureIndexNs2 X X' g V :=
  ⟨matrix_eq_zero_lem_168.genus, matrix_eq_zero_lem_168.IsMatrixLePred24, h.trans matrix_eq_zero_lem_168.le, fun u hu => matrix_eq_zero_lem_168.inj u (h hu)⟩

theorem matrix_linear_finite_of_submodule_lem_2 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) {X : Frame k F} {X' : Frame k F'} {g : ℕ}
    {U : Submodule k (F × F')} (matrix_eq_zero_lem_168 : ConvexMeasureIndexNs2 X X' g U) : FiniteDimensional k U := by
  have : FiniteDimensional k (X.R 2 0) := hL.val_fld_3990 k F _
  let f : U →ₗ[k] X.R 2 0 := ((LinearMap.fst k F F').domRestrict U).codRestrict (X.R 2 0)
    fun u => (matrix_eq_zero_lem_168.le u.2).1
  refine Module.Finite.of_injective f ?_
  intro u v huv
  have h1 : (u : F × F').1 = (v : F × F').1 := congrArg Subtype.val huv
  have h2 := matrix_eq_zero_lem_168.inj ((u : F × F') - v) (U.sub_mem u.2 v.2) (Or.inl (by simp [h1]))
  exact Subtype.ext (sub_eq_zero.mp h2)

theorem core_arithmetic_prop_lem_28 (hS : CoreArithmeticNs24) [MatrixLinearNs232 k F] [MatrixLinearNs232 k F'] {X : Frame k F} {X' : Frame k F'} {g : ℕ} :
    ∀ (a : ℕ) (U : Submodule k (F × F')) (E : SchemesCurvesNs8 k F) (E' : SchemesCurvesNs8 k F'), ConvexMeasureIndexNs2 X X' g U →
      finrank k U = 2 * g + 1 + a → U.map (LinearMap.fst k F F') ≤ matrixDef_200 k E →
      WittSubspaceNs64 (U.map (LinearMap.snd k F F')) E' →
      ∃ V ≤ U, ∃ E₁ : SchemesCurvesNs8 k F, finrank k V = 2 * g + 1 ∧ E₁.deg_ne_lem + a = E.deg_ne_lem ∧
        V.map (LinearMap.fst k F F') ≤ matrixDef_200 k E₁ ∧ WittSubspaceNs64 (V.map (LinearMap.snd k F F')) E' := by
  intro a
  induction a with
  | zero => exact fun U E E' _ hU hE h_exp_le_hyp_114 => ⟨U, le_rfl, E, by simpa using hU, by simp, hE, h_exp_le_hyp_114⟩
  | succ a ih =>
    intro U E E' matrix_eq_zero_lem_168 hU hE h_exp_le_hyp_114
    obtain ⟨U₁, hU₁, E₁, hd, IsPolyCoeffNatDegLePred6, h_step_hyp_23638, h_step_hyp_25050⟩ := hS k F F' X X' g U matrix_eq_zero_lem_168 (by omega) E E' hE h_exp_le_hyp_114
    obtain ⟨V, hV, E₂, h1, h2, h3, h4⟩ := ih U₁ E₁ E' (matrix_linear_prop_of_submodule_lem_112 matrix_eq_zero_lem_168 hU₁) (by omega) h_step_hyp_23638 h_step_hyp_25050
    exact ⟨V, hV.trans hU₁, E₂, h1, by push_cast; omega, h3, h4⟩

theorem submodule_le_lem_114 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (A B : SchemesCurvesNs8 k F) :
    matrixDef_200 k A * matrixDef_200 k B ≤ matrixDef_200 k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf h hh
  rw [hL.val_fld_2362 k F] at hf hh ⊢
  intro P
  exact P.sum_mem_lem_1812 (by rw [Finsupp.add_apply]; omega) (P.matrix_linear_le_lem_176 hL.val_eq_lem_308 (hf P) (hh P))

theorem submodule_le_lem_152 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (A : SchemesCurvesNs8 k F) (n : ℕ) :
    matrixDef_200 k A ^ n ≤ matrixDef_200 k ((n : ℤ) • A) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using matrix_linear_mem_lem_2804 (F := F) hL.val_fld_2362 hL.val_fld_270 (1 : k)
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((submodule_le_lem_114 hL _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem finrank_le_lem_58 [MatrixLinearNs232 k F] (hL : LinearRecurrenceNs64) (D : SchemesCurvesNs8 k F) :
    (finrank k (matrixDef_200 k D) : ℤ) ≤ max (D.deg_ne_lem + 1) 0 := by
  rcases lt_or_ge D.deg_ne_lem 0 with h | h
  · rw [hL.val_fld_1184 k F D h]
    simp
  · exact (hL.val_fld_3262 k F D h).trans (le_max_left _ _)

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearRankNs
