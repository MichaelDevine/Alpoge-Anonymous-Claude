import Proofs.NumberField.NumberFieldMatrixFinrank42
import Proofs.Matrix.MatrixSubmoduleLinearMap9

section

open scoped ENNReal
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 AuxStruct26

section h_step_31742
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem eq_of_matrix_lem_142 (t : Matrix κ ι R) : matrixDef_199 n t = matrixDef_320 n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixDef_199, matrixDef_320, h]
  · simp [matrixDef_199, matrixDef_320, h, Ne.symm h]

omit [Fintype n] in
theorem matrix_eq_lem_221 (t : Matrix κ ι R) :
    matrixDef_320 n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [matrixDef_320, Matrix.kroneckerMap_apply]
  · simp [matrixDef_320, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem eq_of_matrix_lem_753 [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    matrixDef_320 n (s * t) = matrixDef_320 n s * matrixDef_320 n t := by
  rw [matrix_eq_lem_221, matrix_eq_lem_221, matrix_eq_lem_221, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem matrix_eq_lem_339 [DecidableEq ι] : matrixDef_320 n (1 : Matrix ι ι R) = 1 := by
  rw [matrix_eq_lem_221, Matrix.one_kronecker_one]

theorem eq_of_matrix_lem_411 [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    matrixDef_320 n s * matrixDef_320 n t = 1 := by
  rw [← eq_of_matrix_lem_753, h, matrix_eq_lem_339]
end h_step_31742

section Flat
variable {R : Type} [CommRing R] {M : AuxStruct26 R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def auxDef_13149 (n : Type) [Fintype n] (U : M.Sub Unit) : (M.aux_decl_196 n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem aux_eq_lem_12218 (U : M.Sub Unit) : flat ((auxDef_13149 n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => aux_iff_lem_1693.trans <|
      (Sub.aux_lem_614 (M := M.aux_decl_196 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (aux_iff_lem_1215 (B := U.pow (Unit × n))).trans Sub.aux_lem_614).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.aux_lem_614.symm

theorem aux_eq_lem_1066 (A : (M.aux_decl_196 n).Sub ι) (B : (M.aux_decl_196 n).Sub κ) :
    flat (A.aux_sym_6126 B) = ((flat A).aux_sym_6126 (flat B)).aux_sym_254
        (aux_sym_10991 R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => aux_iff_lem_1693.trans <|
      (Sub.aux_iff_lem_1132 (M := M.aux_decl_196 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.aux_iff_lem_777.trans Sub.aux_iff_lem_1132)

omit [Fintype ι] in
theorem aux_eq_lem_1272 [DecidableEq ι] (e : κ ≃ ι) : aux_sym_10991 R e.symm * aux_sym_10991 R e = 1 := by
  rw [aux_eq_lem_16193, e.self_comp_symm, aux_eq_lem_6557]
end Flat

end aux_sym_5167.aux_sym_10058

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 AuxStruct26

section AuxStruct286
variable {n : Type} [Fintype n] [Nonempty n]

theorem ennreal_nnreal_ne_zero_lem_4 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem ennreal_nnreal_ne_lem_2 : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem card_iff_of_ennreal_nnreal_lem {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem card_iff_of_ennreal_nnreal_lem_2 {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, ennreal_nnreal_ne_zero_lem_4 (n := n)]

theorem ennreal_nnreal_eq_lem_3 (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel ennreal_nnreal_ne_zero_lem_4 ennreal_nnreal_ne_lem_2

theorem tendsto_nhds_of_filter_lem_7 {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [ennreal_nnreal_eq_lem_3] using ENNReal.Tendsto.const_mul h
        (Or.inr (ennreal_nnreal_ne_lem_2 (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (ennreal_nnreal_ne_zero_lem_4 (n := n)))
end AuxStruct286

section AuxStruct328
variable (N : AuxStruct328.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def ennrealNnrealCardDef {ι : Type} [Fintype ι] (A B : (N.toAuxStruct26.aux_decl_196 n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem aux_lem_15374 : MatrixEnnrealNnrealStruct (N.toAuxStruct26.aux_decl_196 n) (ennrealNnrealCardDef N n) where
  aux_sym_7315 h := by rw [ennrealNnrealCardDef, N.aux_sym_7315 (flat.monotone h), ENNReal.zero_div]
  fld_2898 A B := by rw [ennrealNnrealCardDef, ennrealNnrealCardDef, OrderIso.map_inf, N.fld_2898]
  rel_add h h' := by
    rw [ennrealNnrealCardDef, ennrealNnrealCardDef, ennrealNnrealCardDef, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [ennrealNnrealCardDef, ennrealNnrealCardDef, OrderIso.map_sup, aux_lem_31348, eq_of_matrix_lem_597, N.rel_map]

def AuxStruct328.aux_decl_196 : AuxStruct328.{0} ℤ where
  toAuxStruct318 := AuxStruct318.aux_decl_157 (N.toAuxStruct26.aux_decl_196 n) (ennrealNnrealCardDef N n) (aux_lem_15374 N n)
  strict h := flat.le_iff_le.1 (N.strict (card_iff_of_ennreal_nnreal_lem.1 h))
  complete :=
    { up := fun A mono fin => by
        have aux_sym_9607 : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (card_iff_of_ennreal_nnreal_lem_2 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) aux_sym_9607
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_nhds_of_filter_lem_7.2 hB
      down := fun A anti fin => by
        have aux_sym_9607 : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (card_iff_of_ennreal_nnreal_lem_2 (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) aux_sym_9607
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_nhds_of_filter_lem_7.2 hB }

end AuxStruct328

section Equiv
variable (N : AuxStruct262.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem AuxStruct262.aux_mem_lem_1195 (e : κ ≃ ι) {X : N.toAuxStruct26.Sub κ} (hX : X ∈ N.L κ) :
    X.aux_sym_254 (aux_sym_10991 ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (aux_eq_lem_1272 e)).2 X hX

theorem AuxStruct262.aux_lem_29655 (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, AuxStruct262.aux_mem_lem_1195 N e X.2⟩).1 =
        (N.shift s κ X).1.aux_sym_254 (aux_sym_10991 ℤ e) := by
  classical
  exact (N.matrix_fld s _ _ (aux_eq_lem_1272 e) X).2

theorem AuxStruct262.aux_eq_lem_11403 (s : ℝ) {X Y : N.toAuxStruct26.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section AuxStruct262
variable (N : AuxStruct262.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def auxDef_421 (ι : Type) [Fintype ι] : Sublattice ((N.toAuxStruct26.aux_decl_196 n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem aux_iff_lem_961 {ι : Type} [Fintype ι] {A : (N.toAuxStruct26.aux_decl_196 n).Sub ι} :
    A ∈ auxDef_421 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def auxDef_13476 (ι : Type) [Fintype ι] : auxDef_421 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def auxDef_10719 (s : ℝ) (ι : Type) [Fintype ι] : auxDef_421 N n ι ≃o auxDef_421 N n ι :=
  (auxDef_13476 N n ι).trans ((N.shift s (ι × n)).trans (auxDef_13476 N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_8105 (s : ℝ) {ι : Type} [Fintype ι] (A : auxDef_421 N n ι) :
    flat (auxDef_10719 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_6744 (s : ℝ) {ι : Type} [Fintype ι] (A : auxDef_421 N n ι) :
    auxDef_13476 N n ι (auxDef_10719 N n s ι A) = N.shift s (ι × n) (auxDef_13476 N n ι A) :=
  (auxDef_13476 N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_15266 (ι : Type) [Fintype ι] : flat ((auxDef_13149 n N.o).pow ι) = N.o.pow (ι × n) :=
  aux_eq_lem_12218 N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_187 (ι : Type) [Fintype ι] : (auxDef_13149 n N.o).pow ι ∈ auxDef_421 N n ι := by
  rw [aux_iff_lem_961, aux_eq_lem_15266]
  exact N.aux_sym_2712 _

omit [DecidableEq n] in
theorem aux_ne_lem_32 (A : (N.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_421 N n ι) :
    ennrealNnrealCardDef N.toAuxStruct328 n A ((auxDef_13149 n N.o).pow ι) ≠ ∞ ∧
        ennrealNnrealCardDef N.toAuxStruct328 n ((auxDef_13149 n N.o).pow ι) A ≠ ∞ := by
  rw [ennrealNnrealCardDef, ennrealNnrealCardDef, aux_eq_lem_15266, card_iff_of_ennreal_nnreal_lem_2, card_iff_of_ennreal_nnreal_lem_2]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem mem_of_matrix_lem_35 (t : Matrix κ ι ℤ) (A : (N.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_421 N n ι)
    (B : (N.toAuxStruct26.aux_decl_196 n).Sub κ) (hB : B ∈ auxDef_421 N n κ) : A ⊓ B.aux_sym_254 t ∈ auxDef_421 N n ι := by
  rw [aux_iff_lem_961, OrderIso.map_inf, eq_of_matrix_lem_597]
  exact N.aux_sym_10104 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem mem_of_matrix_lem_7 (t : Matrix κ ι ℤ) (A : (N.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_421 N n ι)
    (B : (N.toAuxStruct26.aux_decl_196 n).Sub κ) (hB : B ∈ auxDef_421 N n κ) : A.map t ⊔ B ∈ auxDef_421 N n κ := by
  rw [aux_iff_lem_961, OrderIso.map_sup, aux_lem_31348]
  exact N.matrix_fld_12 _ _ hA _ hB

omit [Nonempty n] in
theorem mem_of_matrix_lem_55 [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ auxDef_421 N n ι, A.map t ∈ auxDef_421 N n κ) ∧ ∀ A ∈ auxDef_421 N n ι,
        A.aux_sym_254 s ∈ auxDef_421 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [aux_iff_lem_961, aux_lem_31348]
    exact (N.map_mem' _ _ (eq_of_matrix_lem_411 h)).1 _ hA
  · rw [aux_iff_lem_961, eq_of_matrix_lem_597]
    exact (N.map_mem' _ _ (eq_of_matrix_lem_411 h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem aux_mem_lem_879 (A : (N.toAuxStruct26.aux_decl_196 n).Sub ι) (hA : A ∈ auxDef_421 N n ι)
    (B : (N.toAuxStruct26.aux_decl_196 n).Sub κ)
    (hB : B ∈ auxDef_421 N n κ) : A.aux_sym_6126 B ∈ auxDef_421 N n (ι ⊕ κ) := by
  rw [aux_iff_lem_961, aux_eq_lem_1066]
  exact AuxStruct262.aux_mem_lem_1195 N _ (N.fld_1620 _ hA _ hB)

omit [DecidableEq n] in
theorem mem_of_tendsto_nhds_lem_6 (A : ℕ → (N.toAuxStruct26.aux_decl_196 n).Sub ι) (B : (N.toAuxStruct26.aux_decl_196 n).Sub ι)
    (hA : ∀ k, A k ∈ auxDef_421 N n ι)
    (hB : Tendsto (fun k => ennrealNnrealCardDef N.toAuxStruct328 n (A k) B + ennrealNnrealCardDef N.toAuxStruct328 n B (A k)) atTop (𝓝 0)) :
    B ∈ auxDef_421 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendsto_nhds_of_filter_lem_7 (n := n)).1 ?_)
  simpa only [ennrealNnrealCardDef, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem aux_eq_lem_5945 (s t : ℝ) (ι : Type) [Fintype ι] (A : auxDef_421 N n ι) :
    auxDef_10719 N n (s + t) ι A = auxDef_10719 N n s ι (auxDef_10719 N n t ι A) :=
  (auxDef_13476 N n ι).injective <| by rw [aux_eq_lem_6744, aux_eq_lem_6744, aux_eq_lem_6744,
                                         N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem aux_lem_19065 (s : ℝ) (ι : Type) [Fintype ι] (A B : auxDef_421 N n ι) :
    ennrealNnrealCardDef N.toAuxStruct328 n (auxDef_10719 N n s ι A).1 (auxDef_10719 N n s ι B).1 =
        ennrealNnrealCardDef N.toAuxStruct328 n A.1 B.1 := by
  rw [ennrealNnrealCardDef, ennrealNnrealCardDef, aux_eq_lem_8105, aux_eq_lem_8105, N.fld_217]

omit [DecidableEq n] in
theorem ennreal_card_le_lem_3 (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (auxDef_13149 n N.o).pow ι ≤ (auxDef_10719 N n s ι ⟨_, aux_mem_lem_187 N n ι⟩).1 ∧
      ennrealNnrealCardDef N.toAuxStruct328 n (auxDef_10719 N n s ι ⟨_, aux_mem_lem_187 N n ι⟩).1 ((auxDef_13149 n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((auxDef_13149 n N.o).pow ι), aux_mem_lem_187 N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.aux_sym_2712 (ι × n)⟩).1 :=
          AuxStruct262.aux_eq_lem_11403 N s (aux_eq_lem_15266 ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [aux_eq_lem_8105, e, aux_eq_lem_15266]
    exact (N.fld_1308 s (ι × n) hs).1
  · rw [ennrealNnrealCardDef, aux_eq_lem_8105, e, aux_eq_lem_15266, (N.fld_1308 s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right ennreal_nnreal_ne_zero_lem_4 ennreal_nnreal_ne_lem_2]

omit [DecidableEq n] [Nonempty n] in
theorem of_matrix_lem_88 (s : ℝ) (t : Matrix κ ι ℤ) (A : auxDef_421 N n ι) (B : auxDef_421 N n κ) :
    (auxDef_10719 N n s κ ⟨_, mem_of_matrix_lem_7 N n t A.1 A.2 B.1 B.2⟩).1 =
      (auxDef_10719 N n s ι A).1.map t ⊔ (auxDef_10719 N n s κ B).1 := flat.injective <| by
  rw [aux_eq_lem_8105]
  refine (AuxStruct262.aux_eq_lem_11403 N s (by rw [OrderIso.map_sup, aux_lem_31348]) _
    (N.matrix_fld_12 (matrixDef_320 n t) _ A.2 _ B.2)).trans
    ((N.aux_sym_10422 s (matrixDef_320 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, aux_lem_31348, aux_eq_lem_8105, aux_eq_lem_8105]

omit [DecidableEq n] [Nonempty n] in
theorem of_matrix_lem_87 (s : ℝ) (t : Matrix κ ι ℤ) (A : auxDef_421 N n ι) (B : auxDef_421 N n κ) :
    (auxDef_10719 N n s ι ⟨_, mem_of_matrix_lem_35 N n t A.1 A.2 B.1 B.2⟩).1 =
      (auxDef_10719 N n s ι A).1 ⊓ (auxDef_10719 N n s κ B).1.aux_sym_254 t := flat.injective <| by
  rw [aux_eq_lem_8105]
  refine (AuxStruct262.aux_eq_lem_11403 N s (by rw [OrderIso.map_inf, eq_of_matrix_lem_597]) _
    (N.aux_sym_10104 (matrixDef_320 n t) _ A.2 _ B.2)).trans
    ((N.matrix_fld_4 s (matrixDef_320 n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, eq_of_matrix_lem_597, aux_eq_lem_8105, aux_eq_lem_8105]

omit [Nonempty n] in
theorem of_matrix_lem_93 (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : auxDef_421 N n ι) :
    (auxDef_10719 N n r κ ⟨_, (mem_of_matrix_lem_55 N n t s h).1 A.1 A.2⟩).1 =
        (auxDef_10719 N n r ι A).1.map t ∧
      (auxDef_10719 N n r κ ⟨_, (mem_of_matrix_lem_55 N n t s h).2 A.1 A.2⟩).1 =
          (auxDef_10719 N n r ι A).1.aux_sym_254 s := by
  have h' := eq_of_matrix_lem_411 (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [aux_eq_lem_8105]
    refine (AuxStruct262.aux_eq_lem_11403 N r (aux_lem_31348 t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.matrix_fld r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [aux_lem_31348, aux_eq_lem_8105]
  · rw [aux_eq_lem_8105]
    refine (AuxStruct262.aux_eq_lem_11403 N r (eq_of_matrix_lem_597 s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.matrix_fld r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [eq_of_matrix_lem_597, aux_eq_lem_8105]

omit [DecidableEq n] [Nonempty n] in
theorem aux_lem_10322 (r : ℝ) (A : auxDef_421 N n ι) (B : auxDef_421 N n κ) :
    (auxDef_10719 N n r (ι ⊕ κ) ⟨_, aux_mem_lem_879 N n A.1 A.2 B.1 B.2⟩).1 =
      (auxDef_10719 N n r ι A).1.aux_sym_6126 (auxDef_10719 N n r κ B).1 := flat.injective <| by
  rw [aux_eq_lem_8105]
  refine (AuxStruct262.aux_eq_lem_11403 N r (aux_eq_lem_1066 A.1 B.1) _
    (AuxStruct262.aux_mem_lem_1195 N _ (N.fld_1620 (flat A.1) A.2 (flat B.1) B.2))).trans
    ((AuxStruct262.aux_lem_29655 N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.fld_1620 (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.fld_413 r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, aux_eq_lem_1066, aux_eq_lem_8105, aux_eq_lem_8105]

def AuxStruct262.aux_decl_196 : AuxStruct262.{0} ℤ where
  toAuxStruct328 := AuxStruct328.aux_decl_196 N.toAuxStruct328 n
  o := auxDef_13149 n N.o
  L := auxDef_421 N n
  aux_sym_2712 := aux_mem_lem_187 N n
  fin := aux_ne_lem_32 N n
  aux_sym_10104 := mem_of_matrix_lem_35 N n
  matrix_fld_12 := mem_of_matrix_lem_7 N n
  map_mem' := mem_of_matrix_lem_55 N n
  fld_1620 := aux_mem_lem_879 N n
  closed := mem_of_tendsto_nhds_lem_6 N n
  shift := auxDef_10719 N n
  shift_add := aux_eq_lem_5945 N n
  fld_217 := aux_lem_19065 N n
  fld_1308 := ennreal_card_le_lem_3 N n
  aux_sym_10422 := fun s {_ _} [_] [_] t A B => of_matrix_lem_88 N n s t A B
  matrix_fld_4 := fun s {_ _} [_] [_] t A B => of_matrix_lem_87 N n s t A B
  matrix_fld := fun r {_ _} [_] [_] [_] t s h A => of_matrix_lem_93 N n r t s h A
  fld_413 := fun r {_ _} [_] [_] A B => aux_lem_10322 N n r A B

end AuxStruct262

end aux_sym_5167.aux_sym_10058

end

end
