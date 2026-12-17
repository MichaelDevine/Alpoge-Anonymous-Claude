import Proofs.General.AuxLemmas296
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Measure.MeasureMatrixEventuallyMem

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs6491
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_sym_5332 (hV : auxDef_14202) (h_step_45072 : AuxNs6418) : AuxNs6491 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h_step_7706, -, -, -, aux_sym_5603, h_step_54861, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz aux_sym_5944 hp
  have h_step_18726 : 0 ≤ z α := S.fld_812 _ hz
  obtain ⟨g, hg⟩ := h_step_7706 (Z α) (z α) π aux_sym_5944 h_step_18726
  obtain ⟨fL, lL, aux_sym_5214, hL⟩ := S.fld_804 (z α) hz j
  obtain ⟨y, aux_sym_10730, aux_sym_8322, ny, ly⟩ := AuxNs2793.aux_lem_11091 d (fL.aux_sym_192 g) ξ
  refine ⟨y, aux_sym_10730, ly _ (AuxNs2793.aux_lem_1490 lL g), ?_, ?_⟩
  · rw [d.aux_eq_lem_5493 g fL] at aux_sym_8322
    exact aux_sym_8322.trans (mul_le_mul_of_nonneg_left aux_sym_5214 ξ.coe_nonneg)
  intro P hP E hE
  have h_step_18094 := S.aux_sym_9699 P hP
  obtain ⟨aux_sym_5432, h_step_4308, h_step_6150⟩ := hL P hP
  have loc : Loc (aux_sym_1256.aux_decl_140 (z α) 0) := ⟨_, aux_sym_1256.finset_lem_14 (z α) 0⟩
  have h1 := h_step_54861 _ _ _ _ h_step_4308 (fun _ => loc) g
  have hoff : aux_sym_10349 (auxDef_1178 g fun _ : Unit => aux_sym_1256.aux_decl_140 (z α) 0) (fun _ : Unit => Z α) π := by
    unfold aux_sym_10349 auxDef_1178
    simpa using hg
  have h_step_48525 := aux_sym_5603 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (AuxNs647.only α)
  have aux_sym_3679 := h_step_45072 S (fun _ : Unit => Z α) P (fun u => aux_decl_574 g (aux_sym_5432 u)) (E ∘ AuxNs647.only α)
      (S.fld_15 + π) p
    (Pi.single ((), j) 1) hP h_step_48525 h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at aux_sym_3679
  have aux_sym_2347 : g • S.ζ P aux_sym_5432 (Pi.single ((), j) 1) =
      S.ζ P (fun u => aux_decl_574 g (aux_sym_5432 u)) (Pi.single ((), j) 1) :=
    h_step_18094.aux_sym_2144 aux_sym_5432 _ g h_step_4308.1
  have aux_sym_9445 : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ AuxNs647.only α) (Pi.single ((), j) 1) :=
    AuxNs647.aux_eq_lem_7732 h_step_18094 hE.1 (α, j) 1
  have aux_sym_10448 : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← h_step_18094.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.auxDef_6224 P (ξ • A.toAuxStruct53.aux_sym_192 g (S.lift (z α) j)) =
      ξ • (A.res P).aux_sym_192 g (A.auxDef_6224 P (S.lift (z α) j)) := by
    rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_279.aux_lem_31005]
  have t1 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P (ξ • A.toAuxStruct53.aux_sym_192 g (S.lift (z α) j))) ≤ 2 :=
    ((aux_sym_279.aux_lem_20003 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).aux_sym_192 g (A.auxDef_6224 P (S.lift (z α) j)))
      (g • S.ζ P aux_sym_5432 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [AuxStruct53.aux_eq_lem_22, ((A.res P).aux_lem_11934 g).dist_eq]
    exact h_step_6150
  have t2 : dist ((A.res P).aux_sym_192 g (A.auxDef_6224 P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.aux_sym_2300 (S.fld_15 + π + p) := by
    rw [aux_sym_9445]
    calc _ ≤ dist ((A.res P).aux_sym_192 g (A.auxDef_6224 P (S.lift (z α) j)))
          (g • S.ζ P aux_sym_5432 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P aux_sym_5432 (Pi.single ((), j) 1))
              (S.ζ P (E ∘ AuxNs647.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.aux_sym_2300 (S.fld_15 + π + p) := by
          exact add_le_add iso (by rw [aux_sym_2347]; exact aux_sym_3679)
  calc dist (A.auxDef_6224 P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.auxDef_6224 P y) (A.auxDef_6224 P (ξ • A.toAuxStruct53.aux_sym_192 g (S.lift (z α) j))) +
        dist (A.auxDef_6224 P (ξ • A.toAuxStruct53.aux_sym_192 g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.aux_sym_2300 (S.fld_15 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, aux_sym_10448, aux_sym_10020.dist_eq_of_nnreal_lem]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.aux_sym_2300 (S.fld_15 + π + p)) + 2 := by ring

theorem aux_lem_18373 : auxDef_12173 := fun hV _ h_step_45072 _ => aux_sym_5332 hV h_step_45072

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs6491
