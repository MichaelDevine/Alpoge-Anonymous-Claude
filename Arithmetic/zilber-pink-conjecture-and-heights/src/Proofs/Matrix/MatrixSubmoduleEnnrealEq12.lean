module
public import Proofs.Polynomial.PolyMatrixEnnrealDefs

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223} (b : MatrixComapStruct M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem eq_of_matrix_lem_729 (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : aux_sym_9362 R (s * t) = aux_sym_9362 R s * aux_sym_9362 R t := by
  ext i j
  simp [aux_sym_9362, Matrix.mul_apply]

theorem matrix_eq_lem_226 (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    aux_sym_9362 R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [aux_sym_9362, Matrix.one_apply, hij]

theorem le_of_matrix_lem_171 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := AuxStruct26.Sub.aux_sym_206.mp hy
  rw [AuxStruct26.Sub.aux_lem_614] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [aux_sym_9294, Finset.sum_apply]

theorem le_of_matrix_lem_148 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (aux_sym_23 b n E S).map t ≤ aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (aux_sym_9362 𝔽 t))).1.1
  refine (le_inf (AuxStruct26.Sub.aux_lem_91 t inf_le_left) (AuxStruct26.Sub.aux_lem_91 t inf_le_right)).trans
    (inf_le_inf (le_of_matrix_lem_171 t n) ?_)
  rw [← aux_sym_223.aux_sym_10593 (-E) t hB, aux_sym_223.aux_sym_4375 (-E) (T.matrix_fld_28 t _ hB) hB']
  exact b.map t S

theorem eq_of_matrix_lem_154 [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_step_23960 : n ≤ T.aux_sym_9569 (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (aux_sym_23 b n E S).map t = aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t)) := by
  classical
  have hst : aux_sym_9362 𝔽 s * aux_sym_9362 𝔽 t = 1 := by rw [← eq_of_matrix_lem_729, h, matrix_eq_lem_226]
  have h_step_14939 : (S.map (aux_sym_9362 𝔽 t)).map (aux_sym_9362 𝔽 s) = S := by
    rw [AuxStruct26.Sub.aux_eq_lem_195, hst, AuxStruct26.Sub.aux_lem_78]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have h_step_14977 : S.map (aux_sym_9362 𝔽 t) ≤ (⊥ : M.Sub κ).aux_sym_254 (aux_sym_9362 𝔽 (1 - t * s)) := by
    rw [← AuxStruct26.Sub.iff_of_matrix_lem_7, AuxStruct26.Sub.aux_eq_lem_195, ← eq_of_matrix_lem_729, hz]
    simp [aux_sym_9362]
  have h_step_36098 : b.aux_sym_2528 (S.map (aux_sym_9362 𝔽 t)) ≤ (⊥ : T.Sub κ).aux_sym_254 (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (aux_sym_9362 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr h_step_14977, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (aux_sym_9362 𝔽 t))).1.1
  have h_step_38512 : T.aux_sym_9569 (-E) (b.aux_sym_2528 (S.map (aux_sym_9362 𝔽 t))) ≤ (⊥ : T.Sub κ).aux_sym_254 (1 - t * s) := by
    have e := aux_sym_223.eq_of_matrix_lem_327 (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr h_step_36098, aux_sym_223.aux_eq_lem_13946] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (le_of_matrix_lem_148 b hE hn t S)
  have hY : aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [AuxStruct26.Sub.aux_iff_lem_16]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := AuxStruct26.Sub.aux_iff_lem_16.mp (inf_le_right.trans h_step_38512) hy
    rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_bot, eq_of_matrix_lem_242, aux_sym_324, aux_sym_10662,
      sub_eq_zero] at h0
    exact AuxStruct26.Sub.aux_sym_206.mpr ⟨_, by simp, h0.symm⟩
  calc aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t))
      = ((aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t))).aux_sym_254 t).map t := by
        rw [AuxStruct26.Sub.aux_eq_lem_36, inf_eq_right.mpr hY]
    _ ≤ (aux_sym_23 b n E S).map t := by
        apply AuxStruct26.Sub.aux_lem_91 t
        calc (aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t))).aux_sym_254 t
            = (((aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t))).aux_sym_254 t).map t).map s := by
              rw [AuxStruct26.Sub.aux_eq_lem_195, h, AuxStruct26.Sub.aux_lem_78]
          _ ≤ (aux_sym_23 b n E (S.map (aux_sym_9362 𝔽 t))).map s :=
              AuxStruct26.Sub.aux_lem_91 s (AuxStruct26.Sub.iff_of_matrix_lem_7.mpr le_rfl)
          _ ≤ aux_sym_23 b n E ((S.map (aux_sym_9362 𝔽 t)).map (aux_sym_9362 𝔽 s)) := le_of_matrix_lem_148 b hE hn s _
          _ = aux_sym_23 b n E S := by rw [h_step_14939]

theorem eq_of_matrix_lem_508 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    aux_sym_23 b n E S ⊓ (⊥ : T.Sub κ).aux_sym_254 t = aux_sym_23 b n E (S ⊓ (⊥ : M.Sub κ).aux_sym_254 (aux_sym_9362 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold aux_sym_23
  rw [b.comap, b.bot, aux_sym_223.eq_of_matrix_lem_327 (-E) t hB (T.bot_mem' κ), aux_sym_223.aux_eq_lem_13946, inf_assoc]

end aux_sym_9833.Field.AuxNs4887
