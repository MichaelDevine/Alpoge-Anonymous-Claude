import Proofs.NumberField.NumberFieldMatrixFinrank42
import Proofs.Matrix.MatrixEnnrealEqZero

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 Module

namespace AuxNs1507
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : aux_sym_3844.{0} ℚ)

def auxDef_10421 (_b : Basis n ℚ 𝔽) (M : aux_sym_3844.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (auxDef_10421 b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (auxDef_10421 b M) := inferInstanceAs (Module ℚ (n → M.W))

def ringHomDef_104 : 𝔽 →+* Module.End ℚ (auxDef_10421 b M) where
  toFun a := aux_sym_47 M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, aux_eq_lem_2299]; rfl
  map_mul' a c := by rw [map_mul, aux_eq_lem_2185]; rfl
  map_zero' := by rw [map_zero, matrix_eq_zero_lem_16]; rfl
  map_add' a c := by rw [map_add, eq_of_matrix_lem_489]; rfl

instance : Module 𝔽 (auxDef_10421 b M) := Module.compHom _ (ringHomDef_104 b M)

instance : IsScalarTower ℚ 𝔽 (auxDef_10421 b M) :=
  ⟨fun q a w => by
    change (aux_sym_47 M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (aux_sym_47 M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, eq_of_matrix_lem_88]
    rfl⟩

variable {ι κ : Type}

def aux_decl_191 (y : ι → auxDef_10421 b M) : ι × n → M.W := fun p => y p.1 p.2

def auxDef_4426 (x : ι × n → M.W) : ι → auxDef_10421 b M := fun i k => x (i, k)

def linearMapDef_56 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → auxDef_10421 b M) where
  toFun := auxDef_4426 b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def submoduleDef_72 (A : Submodule 𝔽 (ι → auxDef_10421 b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (linearMapDef_56 b M ι)

theorem iff_of_submodule_lem_5 {A : Submodule 𝔽 (ι → auxDef_10421 b M)} {x : ι × n → M.W} :
    x ∈ submoduleDef_72 b M A ↔ auxDef_4426 b M x ∈ A := Iff.rfl

theorem eq_of_matrix_lem_454 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → auxDef_10421 b M) :
    aux_decl_191 b M (aux_sym_47 (auxDef_10421 b M) t y) = aux_sym_47 M.W (aux_decl_46 b t) (aux_decl_191 b M y) := by
  funext p
  calc aux_decl_191 b M (aux_sym_47 (auxDef_10421 b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : auxDef_10421 b M) := rfl
    _ = ∑ i, ∑ l, aux_decl_46 b t p (i, l) • aux_decl_191 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : auxDef_10421 b M))
        Finset.univ).trans rfl
    _ = aux_sym_47 M.W (aux_decl_46 b t) (aux_decl_191 b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => aux_decl_46 b t p q • aux_decl_191 b M y q).symm.trans rfl

theorem iff_of_submodule_lem_8 {A B : Submodule 𝔽 (ι → auxDef_10421 b M)} : submoduleDef_72 b M A ≤ submoduleDef_72 b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (aux_decl_191 b M y) hy, fun h _ hx => h hx⟩

theorem submodule_eq_lem_42 : submoduleDef_72 b M (⊥ : Submodule 𝔽 (ι → auxDef_10421 b M)) = ⊥ := by
  ext x
  rw [iff_of_submodule_lem_5, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem submodule_eq_lem_45 : submoduleDef_72 b M (⊤ : Submodule 𝔽 (ι → auxDef_10421 b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem eq_of_submodule_lem_31 (A B : Submodule 𝔽 (ι → auxDef_10421 b M)) :
    submoduleDef_72 b M (A ⊓ B) = submoduleDef_72 b M A ⊓ submoduleDef_72 b M B := by
  ext x
  exact Iff.rfl

theorem eq_of_submodule_lem_42 (A B : Submodule 𝔽 (ι → auxDef_10421 b M)) :
    submoduleDef_72 b M (A ⊔ B) = submoduleDef_72 b M A ⊔ submoduleDef_72 b M B := by
  ext x
  rw [iff_of_submodule_lem_5, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨aux_decl_191 b M y, hy, aux_decl_191 b M z, hz, congrArg (aux_decl_191 b M) e⟩
  · rintro ⟨u, hu, v, aux_sym_6589, rfl⟩
    exact ⟨auxDef_4426 b M u, hu, auxDef_4426 b M v, aux_sym_6589, rfl⟩

theorem of_matrix_submodule_lem_14 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → auxDef_10421 b M)) :
    submoduleDef_72 b M (A.map (aux_sym_47 (auxDef_10421 b M) t)) =
        (submoduleDef_72 b M A).map (aux_sym_47 M.W (aux_decl_46 b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨aux_decl_191 b M y, hy, ?_⟩
    rw [← eq_of_matrix_lem_454, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨auxDef_4426 b M z, hz, congrArg (auxDef_4426 b M) (eq_of_matrix_lem_454 b M t (auxDef_4426 b M z))⟩

theorem comap_of_matrix_submodule_lem [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → auxDef_10421 b M)) :
    submoduleDef_72 b M (B.comap (aux_sym_47 (auxDef_10421 b M) t)) =
        (submoduleDef_72 b M B).comap (aux_sym_47 M.W (aux_decl_46 b t)) := by
  ext x
  have e := congrArg (auxDef_4426 b M) (eq_of_matrix_lem_454 b M t (auxDef_4426 b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def matrixSubmoduleDef_11 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (aux_sym_47 M.W (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → auxDef_10421 b M) where
  carrier := {y | aux_decl_191 b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← eq_of_matrix_lem_454, aux_eq_lem_12521, aux_sym_324] at h
    exact h

theorem eq_of_matrix_submodule_lem_4 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (aux_sym_47 M.W (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        submoduleDef_72 b M (matrixSubmoduleDef_11 b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem aux_lem_21384 : MatrixSubmoduleComapStruct 𝔽 (auxDef_10421 b M) fun ι => {A | submoduleDef_72 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change submoduleDef_72 b M ⊥ ∈ M.D (ι × n)
    rw [submodule_eq_lem_42]
    exact M.bot_mem _
  inf_mem hA hB := by
    change submoduleDef_72 b M _ ∈ M.D _
    rw [eq_of_submodule_lem_31]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change submoduleDef_72 b M _ ∈ M.D _
    rw [eq_of_submodule_lem_42]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change submoduleDef_72 b M _ ∈ M.D _
    rw [of_matrix_submodule_lem_14]
    exact M.map_mem _ hA
  aux_sym_6550 t _ hB := by
    change submoduleDef_72 b M _ ∈ M.D _
    rw [comap_of_matrix_submodule_lem]
    exact M.aux_sym_6550 _ hB

def auxDef_2523 : AuxStruct26.{0} 𝔽 := AuxStruct26.aux_decl_157 (auxDef_10421 b M) (fun ι => {A | submoduleDef_72 b M A ∈ M.D (ι × n)})
    (aux_lem_21384 b M)

def auxDef_6968 (A : (auxDef_2523 b M).Sub ι) : M.Sub (ι × n) := ⟨submoduleDef_72 b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem aux_iff_lem_1766 {A B : (auxDef_2523 b M).Sub ι} : auxDef_6968 b M A ≤ auxDef_6968 b M B ↔
    A ≤ B :=
  iff_of_submodule_lem_8 b M

theorem aux_mono_lem_106 : Monotone (auxDef_6968 b M (ι := ι)) :=
  fun _ _ h => (aux_iff_lem_1766 b M).2 h

theorem aux_eq_lem_9892 (A B : (auxDef_2523 b M).Sub ι) :
    auxDef_6968 b M (A ⊔ B) = auxDef_6968 b M A ⊔ auxDef_6968 b M B :=
        Subtype.ext (eq_of_submodule_lem_42 b M A.1 B.1)

theorem aux_eq_lem_11051 (A B : (auxDef_2523 b M).Sub ι) :
    auxDef_6968 b M (A ⊓ B) = auxDef_6968 b M A ⊓ auxDef_6968 b M B :=
        Subtype.ext (eq_of_submodule_lem_31 b M A.1 B.1)

theorem aux_eq_lem_4895 : auxDef_6968 b M (⊥ : (auxDef_2523 b M).Sub ι) = ⊥ :=
  Subtype.ext (submodule_eq_lem_42 b M)

theorem aux_eq_lem_5255 : auxDef_6968 b M (⊤ : (auxDef_2523 b M).Sub ι) = ⊤ :=
  Subtype.ext (submodule_eq_lem_45 b M)

theorem eq_of_matrix_lem_514 (t : Matrix κ ι 𝔽) (A : (auxDef_2523 b M).Sub ι) :
    auxDef_6968 b M (A.map t) = (auxDef_6968 b M A).map (aux_decl_46 b t) :=
        Subtype.ext (of_matrix_submodule_lem_14 b M t A.1)

theorem eq_of_matrix_lem_598 (t : Matrix κ ι 𝔽) (B : (auxDef_2523 b M).Sub κ) :
    auxDef_6968 b M (B.aux_sym_254 t) = (auxDef_6968 b M B).aux_sym_254 (aux_decl_46 b t) :=
        Subtype.ext (comap_of_matrix_submodule_lem b M t B.1)

theorem matrix_le_of_submodule_lem [DecidableEq ι] (A : Submodule 𝔽 (ι → auxDef_10421 b M)) (a : 𝔽) :
    (submoduleDef_72 b M A).map (aux_sym_47 M.W (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽)))) ≤ submoduleDef_72 b M A := by
  rw [← of_matrix_submodule_lem_14]
  refine (iff_of_submodule_lem_8 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [aux_eq_lem_12521, aux_sym_324]
  exact A.smul_mem a hy

theorem matrix_le_lem_44 [DecidableEq ι] (A : (auxDef_2523 b M).Sub ι) (a : 𝔽) :
    (auxDef_6968 b M A).map (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽))) ≤ auxDef_6968 b M A :=
  matrix_le_of_submodule_lem b M A.1 a

theorem eq_of_matrix_lem_401 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (aux_decl_46 b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', auxDef_6968 b M S' = S :=
  ⟨⟨matrixSubmoduleDef_11 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (eq_of_matrix_submodule_lem_4 b M S.1 hS)) S.2⟩,
    Subtype.ext (eq_of_matrix_submodule_lem_4 b M S.1 hS)⟩

theorem le_of_matrix_tendsto_lem {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.aux_le_lem_7259 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toAuxStruct318.aux_eq_lem_15046 (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toAuxStruct318.aux_le_lem_9646 B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem eq_of_tendsto_nhds_lem_7 {A : ℕ → (auxDef_2523 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (auxDef_6968 b M (A k)) B + M.rel B (auxDef_6968 b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', auxDef_6968 b M B' = B := by
  classical
  exact eq_of_matrix_lem_401 b M B fun a =>
      le_of_matrix_tendsto_lem M (fun k => matrix_le_lem_44 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem ennreal_nnreal_ne_zero_lem_3 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem ennreal_nnreal_ne_lem : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem i_sup_ne_of_ennreal_nnreal_lem {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (ennreal_nnreal_ne_zero_lem_3 n)])

def ennrealNnrealCardDef_2 (A B : (auxDef_2523 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (auxDef_6968 b M A) (auxDef_6968 b M B)

omit [Fintype ι] [Fintype κ] in
theorem aux_lem_2791 : MatrixEnnrealNnrealStruct (auxDef_2523 b M) fun A B => ennrealNnrealCardDef_2 b M A B where
  aux_sym_7315 h := by rw [ennrealNnrealCardDef_2, M.aux_sym_7315 ((aux_iff_lem_1766 b M).2 h), mul_zero]
  fld_2898 A B := by rw [ennrealNnrealCardDef_2, ennrealNnrealCardDef_2, aux_eq_lem_11051, M.fld_2898]
  rel_add h h' := by
    rw [ennrealNnrealCardDef_2, ennrealNnrealCardDef_2, ennrealNnrealCardDef_2,
        M.rel_add ((aux_iff_lem_1766 b M).2 h) ((aux_iff_lem_1766 b M).2 h'),
      mul_add]
  rel_map t A B := by rw [ennrealNnrealCardDef_2, ennrealNnrealCardDef_2, aux_eq_lem_9892, eq_of_matrix_lem_514, eq_of_matrix_lem_598,
                        M.rel_map]

def auxDef_2910 : AuxStruct318.{0} 𝔽 := AuxStruct318.aux_decl_157 (auxDef_2523 b M) (fun A B => ennrealNnrealCardDef_2 b M A B)
    (aux_lem_2791 b M)

omit [Fintype ι] [Fintype κ] in
theorem aux_lem_15292 : AuxStruct279 (auxDef_2910 b M) where
  strict h := (aux_iff_lem_1766 b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (ennreal_nnreal_ne_zero_lem_3 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => auxDef_6968 b M (A k))
            ((aux_mono_lem_106 b M).comp mono)
          (i_sup_ne_of_ennreal_nnreal_lem n (f := fun k => M.rel (auxDef_6968 b M (A k)) (auxDef_6968 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := eq_of_tendsto_nhds_lem_7 b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (ennreal_nnreal_ne_lem b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => auxDef_6968 b M (A k))
          ((aux_mono_lem_106 b M).comp_antitone anti)
          (i_sup_ne_of_ennreal_nnreal_lem n (f := fun k => M.rel (auxDef_6968 b M (A 0)) (auxDef_6968 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := eq_of_tendsto_nhds_lem_7 b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (ennreal_nnreal_ne_lem b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (ennreal_nnreal_ne_lem b) (aux_sym_3844.aux_ne_lem_71 _ _)

def auxDef_7299 : aux_sym_3844.{0} 𝔽 := aux_sym_3844.aux_decl_157 (auxDef_2910 b M) (aux_lem_15292 b M)

omit [Fintype κ] in
theorem card_eq_lem_107 (S : (auxDef_7299 b M).Sub ι) :
    aux_sym_3844.aux_sym_6360 (auxDef_6968 b M S) = Fintype.card n * aux_sym_3844.aux_sym_6360 S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (auxDef_6968 b M S) (auxDef_6968 b M ⊥)).toReal
  rw [aux_eq_lem_4895, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def comapDef_9 : AuxNs4089 b M (auxDef_7299 b M) where
  e _ _ :=
    { toFun := auxDef_6968 b M
      map_sup' := aux_eq_lem_9892 b M
      map_inf' := aux_eq_lem_11051 b M
      map_top' := aux_eq_lem_5255 b M
      map_bot' := aux_eq_lem_4895 b M }
  aux_sym_6360 S := card_eq_lem_107 b M S
  map t S := eq_of_matrix_lem_514 b M t S
  comap t S := eq_of_matrix_lem_598 b M t S
  aux_sym_1139 S hS := eq_of_matrix_lem_401 b M S hS

end AuxNs1507

open AuxNs1507 in
theorem aux_lem_32521 : auxDef_8419 :=
  fun _ _ _ _ _ _ b M => ⟨auxDef_7299 b M, ⟨comapDef_9 b M⟩⟩

end aux_sym_5167.aux_sym_10058
