import Proofs.Measure.MeasureMatrixFilterDefs4
import Proofs.Measure.MeasureMatrixFilter
import Proofs.Measure.MeasureIntermediateFieldMatrixExists
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleLe

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249

section Tower
variable {K K' W : Type} [Field K] [Field K'] [Algebra K K'] [AddCommGroup W] [Module K' W]
  [Module K W]
  [IsScalarTower K K' W] {ι κ : Type}

theorem alg_hom_eq_lem_229 [Fintype ι] (t : Matrix κ ι K) (x : ι → W) :
    aux_sym_47 W (t.map (algebraMap K K')) x = aux_sym_47 W t x := by
  funext k
  simp only [aux_sym_9294, Matrix.map_apply, algebraMap_smul]

theorem alg_hom_of_matrix_submodule_lem [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (ι → W)) :
    (B.map (aux_sym_47 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).map (aux_sym_47 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, alg_hom_eq_lem_229]

theorem alg_hom_comap_of_matrix_lem [Fintype ι] (t : Matrix κ ι K) (B : Submodule K' (κ → W)) :
    (B.comap (aux_sym_47 W (t.map (algebraMap K K')))).restrictScalars K =
        (B.restrictScalars K).comap (aux_sym_47 W t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, alg_hom_eq_lem_229]

theorem linear_map_comap_of_submodule_lem (f : κ → ι) (B : Submodule K' (κ → W)) :
    (B.comap (LinearMap.funLeft K' W f)).restrictScalars K =
      (B.restrictScalars K).comap (LinearMap.funLeft K W f) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap]
  exact Iff.rfl
end Tower

theorem alg_hom_eq_of_matrix_lem_26 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι κ : Type}
    (t : Matrix κ ι ℤ) :
    (aux_sym_9362 K t).map (algebraMap K K') = aux_sym_9362 K' t := by
  ext k i
  simp

section Restrict
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] (M : aux_sym_3844.{0} K')

@[reducible] def algHomDef_238 : Module K M.W := Module.compHom M.W (algebraMap K K')

attribute [local instance 10] algHomDef_238

theorem aux_lem_21347 : IsScalarTower K K' M.W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

attribute [local instance] aux_lem_21347

def submoduleDef_120 (ι : Type) : Set (Submodule K (ι → M.W)) := {A | ∃ B ∈ M.D ι, B.restrictScalars K = A}

theorem aux_lem_29982 : MatrixSubmoduleComapStruct K M.W (submoduleDef_120 K M) where
  bot_mem ι _ := ⟨⊥, M.bot_mem ι, by simp⟩
  inf_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊓ B, M.inf_mem hA hB, Submodule.restrictScalars_inf K A B⟩
  sup_mem := by
    rintro ι _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ⊔ B, M.sup_mem hA hB, Submodule.restrictScalars_sup K A B⟩
  map_mem t := by
    rintro A ⟨B, hB, rfl⟩
    exact ⟨_, M.map_mem (t.map (algebraMap K K')) hB, alg_hom_of_matrix_submodule_lem t B⟩
  aux_sym_6550 t := by
    rintro B ⟨C, hC, rfl⟩
    exact ⟨_, M.aux_sym_6550 (t.map (algebraMap K K')) hC, alg_hom_comap_of_matrix_lem t C⟩

def auxDef_11842 : AuxStruct26.{0} K := AuxStruct26.aux_decl_157 M.W (submoduleDef_120 K M) (aux_lem_29982 K M)

theorem eq_of_submodule_lem_45 {ι : Type} {A : Submodule K (ι → M.W)} (h : A ∈ (auxDef_11842 K M).D ι) :
    ∃ B ∈ M.D ι, B.restrictScalars K = A := h

def submoduleDef_58 (ι : Type) [Fintype ι] : M.Sub ι ≃o (auxDef_11842 K M).Sub ι where
  toFun B := ⟨B.1.restrictScalars K, B.1, B.2, rfl⟩
  invFun A := ⟨(eq_of_submodule_lem_45 K M A.2).choose, (eq_of_submodule_lem_45 K M A.2).choose_spec.1⟩
  left_inv B := Subtype.ext <| Submodule.restrictScalars_injective K _ _
    (show ∃ C ∈ M.D ι, C.restrictScalars K =
        B.1.restrictScalars K from ⟨B.1, B.2, rfl⟩).choose_spec.2
  right_inv A := Subtype.ext (eq_of_submodule_lem_45 K M A.2).choose_spec.2
  map_rel_iff' := Iff.rfl

variable {K M} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem alg_hom_eq_of_matrix_lem_12 (t : Matrix κ ι K) (B : M.Sub ι) :
    submoduleDef_58 K M κ (B.map (t.map (algebraMap K K'))) = (submoduleDef_58 K M ι B).map t :=
  Subtype.ext (alg_hom_of_matrix_submodule_lem t B.1)

theorem alg_hom_eq_of_matrix_lem_17 (t : Matrix κ ι K) (B : M.Sub κ) :
    submoduleDef_58 K M ι (B.aux_sym_254 (t.map (algebraMap K K'))) = (submoduleDef_58 K M κ B).aux_sym_254 t :=
  Subtype.ext (alg_hom_comap_of_matrix_lem t B.1)

theorem alg_hom_of_matrix_lem_5 (t : Matrix κ ι K) (A : (auxDef_11842 K M).Sub ι) :
    (submoduleDef_58 K M κ).symm (A.map t) =
        ((submoduleDef_58 K M ι).symm A).map (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, alg_hom_eq_of_matrix_lem_12, OrderIso.apply_symm_apply]

theorem alg_hom_of_matrix_lem_6 (t : Matrix κ ι K) (A : (auxDef_11842 K M).Sub κ) :
    (submoduleDef_58 K M ι).symm (A.aux_sym_254 t) =
        ((submoduleDef_58 K M κ).symm A).aux_sym_254 (t.map (algebraMap K K')) := by
  rw [OrderIso.symm_apply_eq, alg_hom_eq_of_matrix_lem_17, OrderIso.apply_symm_apply]

theorem aux_eq_lem_1250 (B : M.Sub ι) (C : M.Sub κ) :
    submoduleDef_58 K M (ι ⊕ κ) (B.aux_sym_6126 C) = (submoduleDef_58 K M ι B).aux_sym_6126 (submoduleDef_58 K M κ C) :=
  Subtype.ext <| by
    show (aux_sym_4249.aux_sym_6126 B.1 C.1).restrictScalars K =
        aux_sym_4249.aux_sym_6126 (B.1.restrictScalars K) (C.1.restrictScalars K)
    simp only [aux_sym_4249.aux_sym_6126, Submodule.restrictScalars_inf, linear_map_comap_of_submodule_lem]

theorem aux_eq_lem_8741 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    submoduleDef_58 K M (ι × J) (AuxStruct26.Sub.aux_decl_151 B) = AuxStruct26.Sub.aux_decl_151 fun j => submoduleDef_58 K M ι (B j) :=
  Subtype.ext <| by
    show (⨅ j, (B j).1.comap (LinearMap.funLeft K' M.W fun i => (i, j))).restrictScalars K =
      ⨅ j, ((B j).1.restrictScalars K).comap (LinearMap.funLeft K M.W fun i => (i, j))
    simp only [Submodule.restrictScalars_iInf, linear_map_comap_of_submodule_lem]

variable (K M) in
abbrev ennrealNnrealDef_4 {ι : Type} [Fintype ι] (A B : (auxDef_11842 K M).Sub ι) : ℝ≥0∞ :=
  M.rel ((submoduleDef_58 K M ι).symm A) ((submoduleDef_58 K M ι).symm B)

variable (K M) in
theorem aux_lem_14193 : MatrixEnnrealNnrealStruct (auxDef_11842 K M) (ennrealNnrealDef_4 K M) where
  aux_sym_7315 h := M.aux_sym_7315 ((submoduleDef_58 K M _).symm.monotone h)
  fld_2898 A B := by simp only [ennrealNnrealDef_4, map_inf, M.fld_2898]
  rel_add h h' := M.rel_add ((submoduleDef_58 K M _).symm.monotone h)
      ((submoduleDef_58 K M _).symm.monotone h')
  rel_map t A B := by
    simp only [ennrealNnrealDef_4, map_sup, alg_hom_of_matrix_lem_5, alg_hom_of_matrix_lem_6]
    exact M.rel_map _ _ _

variable (K M) in
theorem aux_lem_8210 : AuxStruct279 (AuxStruct318.aux_decl_157 (auxDef_11842 K M) (ennrealNnrealDef_4 K M)
    (aux_lem_14193 K M)) where
  strict h := (submoduleDef_58 K M _).symm.le_iff_le.1 (M.strict h)
  complete :=
    ⟨fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.up (fun n => (submoduleDef_58 K M _).symm (A n))
        ((submoduleDef_58 K M _).symm.monotone.comp hA) h
      exact ⟨submoduleDef_58 K M _ B, fun n => by simpa [ennrealNnrealDef_4] using le n, by
          simpa [ennrealNnrealDef_4] using lim⟩,
    fun A hA h => by
      obtain ⟨B, le, lim⟩ := M.complete.down (fun n => (submoduleDef_58 K M _).symm (A n))
        ((submoduleDef_58 K M _).symm.monotone.comp_antitone hA) h
      exact ⟨submoduleDef_58 K M _ B, fun n => by simpa [ennrealNnrealDef_4] using le n, by
          simpa [ennrealNnrealDef_4] using lim⟩⟩
  fin := by simpa [ennrealNnrealDef_4] using M.fin

variable (K M) in
def auxDef_3364 : aux_sym_3844.{0} K :=
  aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 (auxDef_11842 K M) (ennrealNnrealDef_4 K M) (aux_lem_14193 K M))
      (aux_lem_8210 K M)

variable (K M) in
def auxDef_4274 (ι : Type) [Fintype ι] : M.Sub ι ≃o (auxDef_3364 K M).Sub ι := submoduleDef_58 K M ι

theorem alg_hom_eq_of_matrix_lem_28 (t : Matrix κ ι K) (B : M.Sub ι) :
    auxDef_4274 K M κ (B.map (t.map (algebraMap K K'))) = (auxDef_4274 K M ι B).map t :=
  alg_hom_eq_of_matrix_lem_12 t B

theorem alg_hom_eq_of_matrix_lem_8 (t : Matrix κ ι K) (B : M.Sub κ) :
    auxDef_4274 K M ι (B.aux_sym_254 (t.map (algebraMap K K'))) = (auxDef_4274 K M κ B).aux_sym_254 t :=
  alg_hom_eq_of_matrix_lem_17 t B

theorem alg_hom_of_matrix_lem_4 (t : Matrix κ ι K) (A : (auxDef_3364 K M).Sub ι) :
    (auxDef_4274 K M κ).symm (A.map t) =
        ((auxDef_4274 K M ι).symm A).map (t.map (algebraMap K K')) :=
  alg_hom_of_matrix_lem_5 t A

theorem alg_hom_of_matrix_lem_7 (t : Matrix κ ι K) (A : (auxDef_3364 K M).Sub κ) :
    (auxDef_4274 K M ι).symm (A.aux_sym_254 t) =
        ((auxDef_4274 K M κ).symm A).aux_sym_254 (t.map (algebraMap K K')) :=
  alg_hom_of_matrix_lem_6 t A

theorem aux_eq_lem_2559 (B : M.Sub ι) (C : M.Sub κ) :
    auxDef_4274 K M (ι ⊕ κ) (B.aux_sym_6126 C) = (auxDef_4274 K M ι B).aux_sym_6126 (auxDef_4274 K M κ C) :=
  aux_eq_lem_1250 B C

theorem aux_eq_lem_13944 {J : Type} [Fintype J] (B : J → M.Sub ι) :
    auxDef_4274 K M (ι × J) (AuxStruct26.Sub.aux_decl_151 B) = AuxStruct26.Sub.aux_decl_151 fun j => auxDef_4274 K M ι (B j) :=
  aux_eq_lem_8741 B

theorem aux_eq_lem_5277 (A : (auxDef_3364 K M).Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := auxDef_3364 K M) A = aux_sym_3844.aux_sym_6360 ((auxDef_4274 K M ι).symm A) := by
  show (M.rel ((submoduleDef_58 K M ι).symm A) ((submoduleDef_58 K M ι).symm ⊥)).toReal = _
  rw [map_bot]
  rfl

theorem aux_lem_7406 (B : M.Sub ι) : aux_sym_3844.aux_sym_6360 (M := auxDef_3364 K M) (auxDef_4274 K M ι B) =
    aux_sym_3844.aux_sym_6360 B := by
  rw [aux_eq_lem_5277, OrderIso.symm_apply_apply]

theorem alg_hom_i_sup_of_matrix_lem {ρ : Type} [Fintype ρ] (v : Matrix ρ κ K) (U : κ → M.Sub Unit) :
    (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v r i) (auxDef_4274 K M Unit (U i)) : (auxDef_3364 K M).Sub ρ) =
      auxDef_4274 K M ρ (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun r => v.map (algebraMap K K') r i) (U i)) := by
  rw [aux_sym_3844.matrix_i_sup_lem (M := auxDef_3364 K M) v fun i => auxDef_4274 K M Unit (U i),
    aux_sym_3844.matrix_i_sup_lem (M := M) (v.map (algebraMap K K')) U, ← aux_eq_lem_13944, ← alg_hom_eq_of_matrix_lem_28]
  rfl

def auxDef_7127 {G : Type} [Group G] (a : aux_sym_3844.AuxStruct247 G M) : aux_sym_3844.AuxStruct247 G (auxDef_3364 K M) where
  hom g :=
    { app ι _ :=
        { toFun A := auxDef_4274 K M ι ((a.hom g).app ι ((auxDef_4274 K M ι).symm A))
          map_sup' A B := by simp only [map_sup]
          map_inf' A B := by simp only [map_inf]
          map_top' := by simp only [map_top]
          map_bot' := by simp only [map_bot] }
      aux_sym_2216 t A := by
        show auxDef_4274 K M _ ((a.hom g).app _ ((auxDef_4274 K M _).symm (A.map t))) =
          (auxDef_4274 K M _ ((a.hom g).app _ ((auxDef_4274 K M _).symm A))).map t
        rw [alg_hom_of_matrix_lem_4, (a.hom g).aux_sym_2216, alg_hom_eq_of_matrix_lem_28]
      matrix_fld_24 t A := by
        show auxDef_4274 K M _ ((a.hom g).app _ ((auxDef_4274 K M _).symm (A.aux_sym_254 t))) =
          (auxDef_4274 K M _ ((a.hom g).app _ ((auxDef_4274 K M _).symm A))).aux_sym_254 t
        rw [alg_hom_of_matrix_lem_7, (a.hom g).matrix_fld_24, alg_hom_eq_of_matrix_lem_8] }
  one ι _ A := by
    show auxDef_4274 K M ι ((a.hom 1).app ι ((auxDef_4274 K M ι).symm A)) = A
    rw [a.one, OrderIso.apply_symm_apply]
  mul g h ι _ A := by
    show auxDef_4274 K M ι ((a.hom (g * h)).app ι ((auxDef_4274 K M ι).symm A)) =
      auxDef_4274 K M ι ((a.hom g).app ι ((auxDef_4274 K M ι).symm
        (auxDef_4274 K M ι ((a.hom h).app ι ((auxDef_4274 K M ι).symm A)))))
    rw [a.mul, OrderIso.symm_apply_apply]
  aux_sym_6360 g ι _ A := by
    show aux_sym_3844.aux_sym_6360 (M := auxDef_3364 K M)
        (auxDef_4274 K M ι ((a.hom g).app ι ((auxDef_4274 K M ι).symm A))) = _
    rw [aux_lem_7406, a.aux_sym_6360, aux_eq_lem_5277]

end Restrict

section Reduction
variable (K : Type) {K' : Type} [Field K] [Field K'] [Algebra K K'] {A : AuxStruct53 ℚ} {T : aux_sym_223}
  {b : AuxNs3899 A.M T}

theorem aux_lem_3555 (r : AuxNs353 A b K') :
    r.res.AuxNs293 (auxDef_3364 K r.res.M)
        ⟨auxDef_4274 K r.res.M Unit, (auxDef_4274 K r.res.M Unit).monotone⟩
      (auxDef_7127 (⟨r.res.act, r.res.fld_1840⟩ : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) r.res.M)) where
  aux_sym_6360 := aux_lem_7406
  top := (auxDef_4274 K r.res.M Unit).map_top
  act g S := by
    show auxDef_4274 K _ Unit ((r.res.act.hom g).app Unit
        ((auxDef_4274 K _ Unit).symm (auxDef_4274 K _ Unit S))) = _
    rw [OrderIso.symm_apply_apply]
    rfl
  pair _ _ _ _ a a' := by
    show aux_sym_3844.aux_sym_6360 (auxDef_4274 K _ Unit _ ⊓ auxDef_4274 K _ Unit _) = aux_sym_3844.aux_sym_6360 _
    rw [← map_inf, aux_lem_7406]
  power c _ _ _ _ v x a hx := by
    show aux_sym_3844.aux_sym_6360 (M := auxDef_3364 K r.res.M)
        (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => v k i) (auxDef_4274 K _ Unit _)) =
      aux_sym_3844.aux_sym_6360 (M := auxDef_3364 K r.res.M)
          (⨆ i, AuxStruct26.Sub.aux_sym_139 (fun k => v k i) (auxDef_4274 K _ Unit _))
    rw [alg_hom_i_sup_of_matrix_lem, alg_hom_i_sup_of_matrix_lem, aux_lem_7406, aux_lem_7406]
    exact r.res.power c (v.map (algebraMap K K')) x a hx

def auxDef_13964 (r : AuxNs353 A b K') : AuxNs353 A b K where
  res := (aux_lem_3555 K r).aux_decl_200
  red {ι} _ := ⟨fun S => auxDef_4274 K r.res.M ι (r.red S), fun _ _ h =>
      (auxDef_4274 K r.res.M ι).monotone (r.red.monotone h)⟩
  aux_sym_9838 S := (aux_lem_7406 _).trans (r.aux_sym_9838 S)
  aux_sym_4630 x a hx := congrArg (auxDef_4274 K r.res.M Unit) (r.aux_sym_4630 x a hx)
  aux_sym_510 g ι _ S := by
    show auxDef_4274 K _ ι (r.red _) = auxDef_4274 K _ ι ((r.res.act.hom g).app ι
      ((auxDef_4274 K _ ι).symm (auxDef_4274 K _ ι (r.red S))))
    rw [OrderIso.symm_apply_apply, r.aux_sym_510]
  aux_sym_1430 S S' := by
    show auxDef_4274 K _ _ (r.red (S.aux_sym_6126 S')) =
        (auxDef_4274 K _ _ (r.red S)).aux_sym_6126 (auxDef_4274 K _ _ (r.red S'))
    rw [r.aux_sym_1430, aux_eq_lem_2559]
  aux_sym_8319 t S := by
    obtain ⟨le, rel⟩ := r.aux_sym_8319 t S
    have e : (auxDef_4274 K r.res.M _ (r.red S)).map (aux_sym_9362 K t) =
        auxDef_4274 K r.res.M _ ((r.red S).map (aux_sym_9362 K' t)) := by
      rw [← alg_hom_eq_of_matrix_lem_28, alg_hom_eq_of_matrix_lem_26]
    refine ⟨?_, ?_⟩
    · show (auxDef_4274 K r.res.M _ (r.red S)).map (aux_sym_9362 K t) ≤
          auxDef_4274 K r.res.M _ (r.red _)
      rw [e]
      exact (auxDef_4274 K r.res.M _).monotone le
    · show (auxDef_3364 K r.res.M).rel (auxDef_4274 K r.res.M _ (r.red _))
        ((auxDef_4274 K r.res.M _ (r.red S)).map (aux_sym_9362 K t)) ≤ _
      rw [e]
      show r.res.M.rel ((auxDef_4274 K r.res.M _).symm (auxDef_4274 K r.res.M _ _))
        ((auxDef_4274 K r.res.M _).symm (auxDef_4274 K r.res.M _ _)) ≤ _
      rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
      exact rel

end Reduction

def auxDef_7195 (A : aux_sym_279) (P : Nat.Primes) : AuxNs353 A.toAuxStruct53 (A.aux_sym_6286 P) (aux_sym_7243 P) where
  res := A.res P
  red := A.red P
  aux_sym_9838 := A.aux_sym_9838 P
  aux_sym_4630 := A.aux_sym_4630 P
  aux_sym_510 := A.aux_sym_510 P
  aux_sym_1430 := A.aux_sym_1430 P
  aux_sym_8319 := A.aux_sym_8319 P

end aux_sym_5167.aux_sym_10058

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249

theorem eq_of_alg_hom_lem_65 {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n]
    [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def auxDef_121 {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N) (ι : Type)
    [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem aux_eq_lem_898 {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange M N) {ι : Type}
    [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [aux_sym_3844.ennreal_eq_lem_27, AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150, ← InfHomClass.map_inf, B.fld_2093]

variable [Algebra.IsAlgebraic K K']

theorem aux_lem_28839 (A : AuxStruct53 K) {N : aux_sym_3844.{0} K'} (B : aux_sym_3844.BaseChange A.M N)
    {b : aux_sym_3844.AuxStruct247 (aux_sym_4202 aux_sym_247) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.AuxNs293 N (auxDef_121 B Unit) b where
  aux_sym_6360 := B.fld_2093 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.fld_2093 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (aux_sym_1917.listDef_84 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem card_of_matrix_lem_2 [Fintype K] {M : aux_sym_3844.{0} K} {N : aux_sym_3844.{0} K'}
    (B : aux_sym_3844.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) =
        aux_sym_3844.aux_sym_6360 (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := AuxNs6263.aux_lem_23551 t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (AuxNs6263.card_lem_2 b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [eq_of_alg_hom_lem_65]

theorem matrix_card_exists_lem [Fintype K] {A : AuxStruct53 ℚ} {T : aux_sym_223} {b : AuxNs3899 A.M T}
    (r : AuxNs353 A b K) :
    ∃ r' : AuxNs353 A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K')
        (S : A.M.Sub ι),
      aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        aux_sym_3844.aux_sym_6360 (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.aux_exists_lem_199 (K' := K')
  obtain ⟨a, ha⟩ := B.aux_lem_23046 ⟨r.res.act, r.res.fld_1840⟩
  refine ⟨{ res := (aux_lem_28839 r.res B fun g => ha g Unit).aux_decl_200
            red := (auxDef_121 B _).comp r.red
            aux_sym_9838 := fun S => (B.fld_2093 _ _).trans (r.aux_sym_9838 S)
            aux_sym_4630 := fun x c hx => congrArg (B.app Unit) (r.aux_sym_4630 x c hx)
            aux_sym_510 := fun g ι _ S => (congrArg (B.app ι) (r.aux_sym_510 g ι S)).trans (ha g ι _).symm
            aux_sym_1430 := fun S S' => (congrArg (B.app _) (r.aux_sym_1430 S S')).trans (B.aux_eq_lem_1614 _ _)
            aux_sym_8319 := fun t S => ?_ }, fun t S => card_of_matrix_lem_2 B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.aux_sym_8319 t S
  have e := B.aux_sym_2216 (aux_sym_9362 K t) (r.red S)
  rw [alg_hom_eq_of_matrix_lem_26] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((aux_eq_lem_898 B _ _).trans_le rel)⟩

end aux_sym_5167.aux_sym_10058

end

end
