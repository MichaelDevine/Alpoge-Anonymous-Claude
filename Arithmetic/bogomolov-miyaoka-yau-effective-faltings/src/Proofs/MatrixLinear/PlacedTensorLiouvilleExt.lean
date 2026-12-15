module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticNs170

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u
set_option linter.unusedSectionVars false

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M N P : CoreArithmeticNs170.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem convex_measure_iff_lem {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem matrix_linear_eq_lem_22 (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem matrix_linear_eq_lem_200 (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem matrix_linear_eq_lem_212 : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem matrix_eq_lem_10 : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem matrix_eq_lem_12 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (arithmeticAction M.W t) := rfl
@[simp] theorem matrix_iff_lem_148 (t : Matrix κ ι R) (B : M.Sub κ) : (B.tensorLiouvilleDef_10 t).1 = B.1.comap (arithmeticAction M.W t) := rfl
theorem polynomial_rings_iff_lem_6 {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, arithmeticAction M.W t x = y := Iff.rfl
theorem matrix_linear_iff_of_matrix_lem {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.tensorLiouvilleDef_10 t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
theorem matrix_linear_iff_lem_678 {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.convex_measure_eq_lem_4092 B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem matrix_linear_iff_lem_6 {A : J → M.Sub ι} {x} : x ∈ (Sub.coreArithmeticDef_34 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem submodule_iff_lem_6 {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem matrix_linear_iff_lem_1240 {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.suppSumDef v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [matrix_sum_iff_lem_12]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [matrix_sum_iff_lem_12]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem matrix_linear_eq_lem_11370 (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem matrix_eq_lem_854 (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem submodule_matrix_iff_lem_2 (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.tensorLiouvilleDef_10 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem matrix_iff_lem_18 {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.tensorLiouvilleDef_10 t :=
  submodule_matrix_iff_lem_2 t A B
theorem matrix_le_lem_6 (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (submodule_matrix_iff_lem_2 t).monotone_l h
theorem matrix_le_lem_8 (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.tensorLiouvilleDef_10 t ≤ B.tensorLiouvilleDef_10 t :=
  (submodule_matrix_iff_lem_2 t).monotone_u h
theorem core_arithmetic_prop_of_matrix_lem_2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (submodule_matrix_iff_lem_2 t).l_sup
theorem matrix_eq_lem_32 (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).tensorLiouvilleDef_10 t = A.tensorLiouvilleDef_10 t ⊓ B.tensorLiouvilleDef_10 t :=
  (submodule_matrix_iff_lem_2 t).u_inf
@[simp] theorem matrix_eq_lem_58 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (submodule_matrix_iff_lem_2 t).l_bot
@[simp] theorem matrix_mem_lem (t : Matrix κ ι R) : (⊤ : M.Sub κ).tensorLiouvilleDef_10 t = ⊤ := (submodule_matrix_iff_lem_2 t).u_top
theorem matrix_eq_lem_46 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [polynomial_rings_eq_lem_878, Submodule.map_comp]
theorem submodule_matrix_abs_lt_lem (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.tensorLiouvilleDef_10 s).tensorLiouvilleDef_10 t = C.tensorLiouvilleDef_10 (s * t) :=
  Subtype.ext <| by simp [polynomial_rings_eq_lem_878, Submodule.comap_comp]
@[simp] theorem matrix_eq_lem [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem matrix_eq_lem_2506 [DecidableEq ι] (A : M.Sub ι) : A.tensorLiouvilleDef_10 (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem matrix_abs_lt_lem_54 (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem matrix_abs_lt_lem (B : M.Sub κ) : B.tensorLiouvilleDef_10 (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem submodule_matrix_eq_lem_14 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.tensorLiouvilleDef_10 t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem matrix_linear_eq_lem_28 (t : Matrix κ ι R) (B : M.Sub κ) : (B.tensorLiouvilleDef_10 t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← submodule_matrix_eq_lem_14, top_inf_eq]
theorem ideal_eq_of_mvpoly_poly_lem (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).tensorLiouvilleDef_10 t = A ⊔ (⊥ : M.Sub κ).tensorLiouvilleDef_10 t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem matrix_linear_eq_of_matrix_lem_1352 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.tensorLiouvilleDef_10 s := by
  refine le_antisymm (matrix_iff_lem_18.2 ?_) ?_
  · rw [submodule_matrix_abs_lt_lem, h', matrix_eq_lem_2506]
  · intro y hy
    exact ⟨_, hy, by rw [core_arithmetic_eq_lem_6568, h, core_arithmetic_eq_lem_248]⟩
theorem matrix_linear_iff_lem_450 {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [matrix_linear_iff_of_matrix_lem, matrix_linear_eq_lem_7196]
theorem matrix_linear_iff_lem_948 {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (IsCoreArithmeticExistsPred526 R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [polynomial_rings_iff_lem_6, matrix_linear_eq_lem_7196]
theorem matrix_linear_eq_lem_10700 (A : M.Sub ι) (B : M.Sub κ) : A.convex_measure_eq_lem_4092 B = A.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) ⊓ B.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr) :=
  Sub.ext fun _ => matrix_linear_iff_lem_678.trans (and_congr matrix_linear_iff_lem_450.symm matrix_linear_iff_lem_450.symm)
theorem submodule_eq_lem_2 (A : J → M.Sub ι) : Sub.coreArithmeticDef_34 A = Finset.univ.inf fun j => (A j).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [matrix_linear_iff_lem_6, matrix_eq_lem_854, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, matrix_linear_iff_lem_450]
    rfl
theorem submodule_le_lem_2 (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [submodule_iff_lem_6, matrix_eq_lem_854, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, matrix_linear_iff_lem_450]
    rfl
theorem matrix_linear_le_lem_498 {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.convex_measure_eq_lem_4092 B ≤ A'.convex_measure_eq_lem_4092 B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem matrix_linear_le_lem_38 {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.coreArithmeticDef_34 A ≤ Sub.coreArithmeticDef_34 B :=
  fun _ hx => matrix_linear_iff_lem_6.2 fun j => h j (matrix_linear_iff_lem_6.1 hx j)
theorem matrix_linear_le_lem_1692 {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => submodule_iff_lem_6.2 fun j => h (submodule_iff_lem_6.1 hx j)
theorem abs_le_lem_1920 (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.suppSumDef v ≤ V.suppSumDef v := matrix_le_lem_6 _ h
@[simp] theorem matrix_linear_eq_lem_12710 : (⊤ : M.Sub ι).convex_measure_eq_lem_4092 (⊤ : M.Sub κ) = ⊤ := by simp [matrix_linear_eq_lem_10700]
@[simp] theorem matrix_linear_eq_lem_288 : Sub.coreArithmeticDef_34 (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => matrix_linear_iff_lem_6.2 fun _ => trivial
@[simp] theorem matrix_linear_le_lem_1510 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => submodule_iff_lem_6.2 fun _ => trivial
@[simp] theorem abs_eq_zero_lem_34 : (⊥ : M.Sub ι).convex_measure_eq_lem_4092 (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem matrix_linear_eq_zero_lem_1442 : Sub.coreArithmeticDef_34 (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from matrix_linear_iff_lem_6.1 hx p.2) p.1
@[simp] theorem matrix_linear_eq_zero_lem_454 : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from submodule_iff_lem_6.1 hx i) ()
theorem matrix_linear_eq_lem_5138 (A A' : M.Sub ι) (B B' : M.Sub κ) : A.convex_measure_eq_lem_4092 B ⊓ A'.convex_measure_eq_lem_4092 B' = (A ⊓ A').convex_measure_eq_lem_4092 (B ⊓ B') := by
  simp only [matrix_linear_eq_lem_10700, matrix_eq_lem_32]; ac_rfl
theorem submodule_eq_lem_58 (A B : J → M.Sub ι) : (Sub.coreArithmeticDef_34 fun j => A j ⊓ B j) = Sub.coreArithmeticDef_34 A ⊓ Sub.coreArithmeticDef_34 B :=
  Sub.ext fun x => by simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_iff_lem_6, forall_and]
theorem submodule_eq_lem_288 (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, submodule_iff_lem_6, forall_and]
theorem submodule_eq_lem_424 (A B : J → M.Sub ι) : (Sub.coreArithmeticDef_34 fun j => A j ⊔ B j) = Sub.coreArithmeticDef_34 A ⊔ Sub.coreArithmeticDef_34 B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (matrix_linear_le_lem_38 fun _ => le_sup_left) (matrix_linear_le_lem_38 fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (matrix_linear_iff_lem_6.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, matrix_linear_iff_lem_6.2 ha, fun p => b p.2 p.1, matrix_linear_iff_lem_6.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem submodule_eq_lem_430 (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (matrix_linear_le_lem_1692 le_sup_left) (matrix_linear_le_lem_1692 le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (submodule_iff_lem_6.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), submodule_iff_lem_6.2 ha, fun i => b i (), submodule_iff_lem_6.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem matrix_linear_eq_lem_3912 (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').convex_measure_eq_lem_4092 (B ⊔ B') = A.convex_measure_eq_lem_4092 B ⊔ A'.convex_measure_eq_lem_4092 B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (matrix_linear_le_lem_498 le_sup_left le_sup_left) (matrix_linear_le_lem_498 le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem matrix_linear_eq_of_matrix_lem_1176 (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.suppSumDef v).map t = U.suppSumDef (t.mulVec v) := by
  rw [suppSumDef, matrix_eq_lem_46]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def polynomial_rings_eq_lem_6 (M : CoreArithmeticNs170.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  core_arithmetic_eq_lem_4674 t A := by simp only [BoundedLatticeHom.comp_apply, φ.core_arithmetic_eq_lem_4674, ψ.core_arithmetic_eq_lem_4674]
  matrix_fld_26 t A := by simp only [BoundedLatticeHom.comp_apply, φ.matrix_fld_26, ψ.matrix_fld_26]
@[simp] theorem matrix_linear_eq_lem_188 (A : M.Sub ι) : (Hom.polynomial_rings_eq_lem_6 M).app ι A = A := rfl
@[simp] theorem matrix_linear_eq_lem_36 (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem matrix_linear_eq_lem_1646 (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem matrix_linear_eq_lem_1716 (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem matrix_linear_eq_lem_13016 : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem matrix_linear_eq_lem_9968 : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem matrix_linear_eq_lem_10190 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem matrix_linear_le_lem_2032 (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem matrix_linear_eq_lem_1308 (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.convex_measure_eq_lem_4092 B) = (φ.app ι A).convex_measure_eq_lem_4092 (φ.app κ B) := by
  simp only [Sub.matrix_linear_eq_lem_10700, matrix_linear_eq_lem_1646, φ.matrix_fld_26]
theorem matrix_linear_eq_lem_9818 (A : J → M.Sub ι) : φ.app _ (Sub.coreArithmeticDef_34 A) = Sub.coreArithmeticDef_34 fun j => φ.app ι (A j) := by
  simp only [Sub.submodule_eq_lem_2, map_finset_inf, Function.comp_def, φ.matrix_fld_26]
theorem matrix_linear_eq_lem_890 (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.submodule_le_lem_2, map_finset_inf, Function.comp_def, φ.matrix_fld_26]
theorem matrix_linear_mem_lem_858 (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.suppSumDef v) = (φ.app Unit U).suppSumDef v := φ.core_arithmetic_eq_lem_4674 _ U
theorem abs_sum_exists_of_deg_lem {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, ConvexMeasureNs104 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : ConvexMeasureNs104 𝒰 ι A) : ConvexMeasureNs104 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [matrix_linear_eq_lem_9968]; exact .bot _
  | inf _ _ a b => rw [matrix_linear_eq_lem_1646]; exact a.inf b
  | sup _ _ a b => rw [matrix_linear_eq_lem_1716]; exact a.sup b
  | map t _ a => rw [φ.core_arithmetic_eq_lem_4674]; exact a.map t
  | comap t _ a => rw [φ.matrix_fld_26]; exact a.comap t
theorem matrix_linear_eq_lem_8108 {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : ConvexMeasureNs104 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [matrix_linear_eq_lem_9968, matrix_linear_eq_lem_9968]
  | inf _ _ a b => rw [matrix_linear_eq_lem_1646, matrix_linear_eq_lem_1646, a, b]
  | sup _ _ a b => rw [matrix_linear_eq_lem_1716, matrix_linear_eq_lem_1716, a, b]
  | map t _ a => rw [φ.core_arithmetic_eq_lem_4674, ψ.core_arithmetic_eq_lem_4674, a]
  | comap t _ a => rw [φ.matrix_fld_26, ψ.matrix_fld_26, a]
end Hom

namespace ConvexMeasureNs104
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : ConvexMeasureNs104 𝒰 ι ⊤ := by
  simpa using (ConvexMeasureNs104.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem convex_measure_mem_lem (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, ConvexMeasureNs104 𝒰 ι (A j)) : ConvexMeasureNs104 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem witt_subspace_eq_of_ideal_lem (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, ConvexMeasureNs104 𝒰 ι (A j)) : ConvexMeasureNs104 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem convex_measure_eq_lem_4092 {A : M.Sub ι} {B : M.Sub κ} (a : ConvexMeasureNs104 𝒰 ι A) (b : ConvexMeasureNs104 𝒰 κ B) : ConvexMeasureNs104 𝒰 _ (A.convex_measure_eq_lem_4092 B) := by
  rw [Sub.matrix_linear_eq_lem_10700]; exact (a.comap _).inf (b.comap _)
theorem coreArithmeticDef_34 {A : J → M.Sub ι} (h : ∀ j, ConvexMeasureNs104 𝒰 ι (A j)) : ConvexMeasureNs104 𝒰 _ (Sub.coreArithmeticDef_34 A) := by
  rw [Sub.submodule_eq_lem_2]; exact witt_subspace_eq_of_ideal_lem _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, ConvexMeasureNs104 𝒱 Unit U) {A : M.Sub ι} (hA : ConvexMeasureNs104 𝒰 ι A) : ConvexMeasureNs104 𝒱 ι A :=
  (Hom.polynomial_rings_eq_lem_6 M).abs_sum_exists_of_deg_lem h hA
end ConvexMeasureNs104

namespace ConvexMeasureNs1594
variable {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
@[simp] theorem convex_measure_mem_lem_4 (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem convex_measure_iff_lem_10 (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def matrixLinearDef_48 (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.convex_measure_mem_lem_4 g
  right_inv := a.convex_measure_iff_lem_10 g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem matrix_linear_eq_lem_2966 (g : G) (A : M.Sub ι) : a.matrixLinearDef_48 g ι A = (a.hom g).app ι A := rfl
def tensorLiouvilleDef_10 {H : Type} [Group H] (f : H →* G) : ConvexMeasureNs1594 H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end ConvexMeasureNs1594
end CoreArithmeticNs170

end PlacedTensorLiouville
