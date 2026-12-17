module

public import Proofs.Measure.MeasureMatrixFilter15
import Proofs.Matrix.MatrixEnnrealEqZero2
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
omit [Algebra R S] in
private theorem alg_hom_eq_lem_229 {W : Type u} [AddCommGroup W] [Module R W] [Algebra R S]
    [Module S W] [IsScalarTower R S W] {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) :
    aux_sym_47 W (t.map (algebraMap R S)) x = aux_sym_47 W t x := by
  ext k; simp [aux_sym_9294, algebraMap_smul]

section Over
variable (M : aux_sym_3844.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toAuxStruct26.AuxNs4933 (DistribSMul.toLinearMap R M.W s))

private def auxDef_8731 (s : S) : M.toAuxStruct26.subalgebraDef_25 := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem eq_of_matrix_lem_686 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (x : ι → M.W) : AuxStruct26.matrixLinearMapSumDef_5 (t.map (auxDef_8731 M h)) x = aux_sym_47 M.W t x := by
  ext k; simp [AuxStruct26.sum_eq_of_matrix_lem_36, aux_sym_9294, auxDef_8731]
private theorem aux_lem_442 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : Submodule S (ι → M.W)) : (A.map (aux_sym_47 M.W t)).restrictScalars R =
      (A.restrictScalars R).map (AuxStruct26.matrixLinearMapSumDef_5 (t.map (auxDef_8731 M h))) := by
  ext y; simp [Submodule.mem_map, eq_of_matrix_lem_686]
private theorem comap_of_matrix_submodule_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : Submodule S (κ → M.W)) : (B.comap (aux_sym_47 M.W t)).restrictScalars R =
      (B.restrictScalars R).comap (AuxStruct26.matrixLinearMapSumDef_5 (t.map (auxDef_8731 M h))) := by
  ext y; simp [eq_of_matrix_lem_686]
include h in
theorem aux_mem_lem_1016 : MatrixSubmoduleComapStruct S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := by simpa using M.bot_mem ι
  inf_mem hA hB := by
    simpa [Submodule.restrictScalars_inf] using M.inf_mem hA hB
  sup_mem hA hB := by
    simpa [Submodule.restrictScalars_sup] using M.sup_mem hA hB
  map_mem t A hA := show _ ∈ M.D _ from (aux_lem_442 M h t A).symm ▸ AuxStruct26.mem_of_matrix_lem_9 _ ⟨_, hA⟩
  aux_sym_6550 t B hB :=
    show _ ∈ M.D _ from (comap_of_matrix_submodule_lem_2 M h t B).symm ▸ AuxStruct26.comap_mem_of_matrix_lem _ ⟨_, hB⟩

def auxDef_12739 : AuxStruct26.{u} S := AuxStruct26.aux_decl_157 M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (aux_mem_lem_1016 M h)
def submoduleDef_44 {ι : Type} (A : (auxDef_12739 M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
private theorem aux_eq_lem_11804 {ι : Type} [Fintype ι] (A B : (auxDef_12739 M h).Sub ι) :
    submoduleDef_44 M h (A ⊔ B) = submoduleDef_44 M h A ⊔ submoduleDef_44 M h B :=
  Subtype.ext (Submodule.restrictScalars_sup R (show Submodule S (ι → M.W) from A.1)
    (show Submodule S (ι → M.W) from B.1))
private theorem eq_of_matrix_lem_522 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (A : (auxDef_12739 M h).Sub ι) :
    submoduleDef_44 M h (A.map t) = (submoduleDef_44 M h A).matrixDef_198 (t.map (auxDef_8731 M h)) :=
  Subtype.ext (aux_lem_442 M h t A.1)
private theorem eq_of_matrix_lem_773 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S)
    (B : (auxDef_12739 M h).Sub κ) :
    submoduleDef_44 M h (B.aux_sym_254 t) = (submoduleDef_44 M h B).matrixComapDef (t.map (auxDef_8731 M h)) :=
  Subtype.ext (comap_of_matrix_submodule_lem_2 M h t B.1)

theorem aux_lem_18962 : MatrixEnnrealNnrealStruct (auxDef_12739 M h) fun A B => M.rel (submoduleDef_44 M h A) (submoduleDef_44 M h B) where
  aux_sym_7315 hAB := M.aux_sym_7315 hAB
  fld_2898 A B := M.fld_2898 (submoduleDef_44 M h A) (submoduleDef_44 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    rw [aux_eq_lem_11804, eq_of_matrix_lem_522, eq_of_matrix_lem_773]
    exact AuxStruct318.eq_of_matrix_lem_599 M.toAuxStruct318 _ _ _

private def submoduleDef_9 {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) :
    (auxDef_12739 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem of_tendsto_nhds_lem_12 {ι : Type} [Fintype ι] {A : ℕ → (auxDef_12739 M h).Sub ι}
    {B : M.Sub ι}
    (hB : Tendsto (fun n => M.rel (submoduleDef_44 M h (A n)) B + M.rel B (submoduleDef_44 M h (A n))) atTop
      (𝓝 0)) : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1 := by
  intro s x hx
  let f := auxDef_8731 M h s
  refine (show B.linearMapDef_4 f ≤ B from M.strict (nonpos_iff_eq_zero.1
    (ge_of_tendsto' hB fun n => ?_))) (AuxStruct26.Sub.aux_iff_lem_152.2 ⟨x, hx, rfl⟩)
  have hA : (submoduleDef_44 M h (A n)).linearMapDef_4 f ≤ submoduleDef_44 M h (A n) := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_152.1 hy
    exact (A n).1.smul_mem s hz
  have h1 : M.rel (B.linearMapDef_4 f) ((submoduleDef_44 M h (A n)).linearMapDef_4 f) ≤ M.rel B (submoduleDef_44 M h (A n)) := by
    rw [← AuxStruct318.aux_eq_lem_15046 M.toAuxStruct318, AuxStruct318.aux_eq_lem_16451 M.toAuxStruct318]
    exact AuxStruct318.aux_le_lem_9646 M.toAuxStruct318 _ ((AuxStruct26.Sub.aux_lem_23800 f).le_u_l _)
  exact (AuxStruct318.aux_le_lem_7259 M.toAuxStruct318 _ ((submoduleDef_44 M h (A n)).linearMapDef_4 f) _).trans
    ((add_le_add h1 (AuxStruct318.aux_le_lem_5168 M.toAuxStruct318 hA _)).trans_eq (add_comm _ _))

theorem aux_lem_33264 :
    AuxStruct279 (AuxStruct318.aux_decl_157 (auxDef_12739 M h) (fun A B => M.rel (submoduleDef_44 M h A) (submoduleDef_44 M h B))
      (aux_lem_18962 M h)) where
  strict hAB := M.strict hAB
  complete :=
    { up := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.up (fun n => submoduleDef_44 M h (A n))
          hA hfin
        ⟨submoduleDef_9 M h B (of_tendsto_nhds_lem_12 M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩
      down := fun A hA hfin =>
        let ⟨B, hB0, hBt⟩ := M.complete.down (fun n => submoduleDef_44 M h (A n))
          hA hfin
        ⟨submoduleDef_9 M h B (of_tendsto_nhds_lem_12 M h (A := A) (by simpa [hB0] using hBt)),
          hB0, hBt⟩ }
  fin := M.fin

def auxDef_13381 : aux_sym_3844.{u} S := aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 (auxDef_12739 M h)
  (fun A B => M.rel (submoduleDef_44 M h A) (submoduleDef_44 M h B)) (aux_lem_18962 M h)) (aux_lem_33264 M h)
end Over

structure AuxNs1824 (M : aux_sym_3844.{u} R) (N : aux_sym_3844.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  fld_2093 : ∀ ι [Fintype ι] A, aux_sym_6360 (app ι A) = aux_sym_6360 A
  aux_sym_2216 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  matrix_fld_24 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.aux_sym_254 t) = (app κ B).aux_sym_254 (t.map (algebraMap R S))
private theorem matrix_eq_lem_196 {W : Type u} [AddCommGroup W] [Module R W] (q : R) (x : Unit → W) :
    aux_sym_47 W (Matrix.of fun _ _ : Unit => q) x = q • x := by
  ext; simp [aux_sym_9294]

section Fractions
variable (M : aux_sym_3844.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R}
  (hq : IsUnit (algebraMap R S q)) (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem aux_iff_lem_896 {V : Type u} [AddCommGroup V] [Module R V] [Module S V]
    [IsScalarTower R S V] {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q y, ← algebraMap_smul S r x, ← e, mul_comm, mul_smul]
  exact (hq.smul_left_cancel).symm
private theorem aux_lem_20365 : M.toAuxStruct26.AuxNs4933 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨(⊥ : Submodule R (Unit → M.W)).comap
    (aux_sym_47 M.W (Matrix.of fun _ (i : Unit ⊕ Unit) => Sum.elim (fun _ => -r) (fun _ => q) i)),
    M.aux_sym_6550 _ (M.bot_mem Unit), fun x => ?_⟩
  rw [DistribSMul.toLinearMap_apply, aux_iff_lem_896 hq e, Submodule.mem_comap,
    Submodule.mem_bot, funext_iff]
  simp [aux_sym_9294, neg_add_eq_zero]
  exact eq_comm
private theorem aux_mem_lem_1619 {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) :
    s • x ∈ A.1 := by
  classical
  have hinj : ∀ w : M.W, q • w = 0 → w = 0 := fun w hw =>
    hq.smul_left_cancel.1 (by rw [algebraMap_smul, hw, smul_zero])
  have hk : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (q • 1 : Matrix ι ι R) ⊥ = ⊥ :=
    eq_bot_iff.2 fun y (hy : aux_sym_47 M.W (q • 1 : Matrix ι ι R) y = 0) => by
      rw [aux_eq_lem_12521, aux_sym_324] at hy; exact funext fun i => hinj _ (congrFun hy i)
  have hle : A.map (q • 1 : Matrix ι ι R) ≤ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [aux_eq_lem_12521, aux_sym_324]
    exact A.1.smul_mem q hz
  have hr : r • x ∈ (A.map (q • 1 : Matrix ι ι R)).1 :=
    by rw [aux_eq_lem_8229 hle (eq_of_matrix_lem_640 hk A).ge]; exact A.1.smul_mem r hx
  obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 hr
  rw [aux_eq_lem_12521, aux_sym_324] at hzx
  exact ((funext fun i => (aux_iff_lem_896 hq e).2 (congrFun hzx i)) : z = s • x) ▸ hz
end Fractions
private theorem exists_of_alg_hom_lem_12 (M : aux_sym_3844.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : aux_sym_3844.{u} S, Nonempty (AuxNs1824 M N) := by
  have hd : ∀ s : S, M.toAuxStruct26.AuxNs4933 (DistribSMul.toLinearMap R M.W s) := fun s =>
    let ⟨_, _, hq, e⟩ := hf s; aux_lem_20365 M hq e
  have hs : ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), ∀ s : S, ∀ x ∈ A.1, s • x ∈ A.1 :=
    fun A s _ hx => let ⟨_, _, hq, e⟩ := hf s; aux_mem_lem_1619 M hq e A hx
  let e : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o (auxDef_13381 M hd).Sub ι := fun ι _ =>
      { toFun := fun A => submoduleDef_9 M hd A (hs A)
        invFun := submoduleDef_44 M hd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
  refine ⟨auxDef_13381 M hd, ⟨⟨e, fun _ _ _ => rfl,
    fun t A => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_),
    fun t B => Subtype.ext (Submodule.ext fun (y : _ → M.W) => ?_)⟩⟩⟩
  · show y ∈ A.1.map (aux_sym_47 M.W t) ↔ ∃ z ∈ A.1, aux_sym_47 M.W (t.map (algebraMap R S)) z = y
    simp only [Submodule.mem_map, alg_hom_eq_lem_229]
  · show aux_sym_47 M.W t y ∈ B.1 ↔ aux_sym_47 M.W (t.map (algebraMap R S)) y ∈ B.1
    rw [alg_hom_eq_lem_229]
private theorem alg_hom_bijective_of_matrix_lem {M : aux_sym_3844.{u} R} {q : R}
    (h : AuxStruct26.Sub.aux_sym_254 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    Function.Bijective (algebraMap R (Module.End R M.W) q) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a (ha : q • a = 0) => ?_, fun w => ?_⟩
  · have hx : (fun _ => a : Unit → M.W) ∈
        (AuxStruct26.Sub.aux_sym_254 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit)).1 :=
      (Submodule.mem_bot R).2 ((matrix_eq_lem_196 q _).trans (funext fun _ => ha))
    rw [h] at hx
    exact congrFun ((Submodule.mem_bot R).1 hx) ()
  have hw : (fun _ => w : Unit → M.W) ∈
      ((⊤ : M.Sub Unit).map (Matrix.of fun _ _ : Unit => q)).1 := by
    rw [aux_eq_lem_8229 le_top (eq_of_matrix_lem_640 h _).ge]; exact Submodule.mem_top
  obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hw
  exact ⟨y (), by simpa [matrix_eq_lem_196] using congrFun hy ()⟩

private theorem exists_of_matrix_localization_lem (M : aux_sym_3844.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, AuxStruct26.Sub.aux_sym_254 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : aux_sym_3844.{u} S, Nonempty (AuxNs1824 M N) := by
  let C := Subring.center (Module.End R M.W)
  let g : R →+* C := (algebraMap R (Module.End R M.W)).codRestrict C
    fun r => Subring.mem_center_iff.2 fun f => (Algebra.commutes r f).symm
  have hu : ∀ q : P, IsUnit (g q) := fun q => by
    have hb : IsUnit (algebraMap R (Module.End R M.W) q) :=
      (Module.End.isUnit_iff _).2 (alg_hom_bijective_of_matrix_lem (h q q.2))
    exact IsUnit.of_mul_eq_one (a := g q) ⟨↑hb.unit⁻¹,
      Set.units_inv_mem_center (a := hb.unit) (by rw [hb.unit_spec]; exact (g q).2)⟩
      (Subtype.ext hb.mul_val_inv)
  let φ : S →+* Module.End R M.W := C.subtype.comp (IsLocalization.lift (M := P) (S := S) hu)
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def]⟩
  refine exists_of_alg_hom_lem_12 M fun s => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective P s
  exact ⟨r, q, IsLocalization.map_units S q, IsLocalization.mk'_spec S r q⟩

private theorem exists_of_matrix_lem_2 (M : aux_sym_3844.{u} R) (q : R)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : AuxStruct26.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : aux_sym_3844.{u} S, Nonempty (AuxNs1824 M N) := by
  have aux_sym_2439 : ∀ w : M.W, q • w = 0 := fun w => by
    have hw : (fun _ => q • w) ∈ (AuxStruct26.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit)).1 :=
      ⟨fun _ => w, trivial, matrix_eq_lem_196 q _⟩
    rw [h] at hw
    exact congrFun ((Submodule.mem_bot R).1 hw) ()
  let g : R →+* Module.End R M.W := algebraMap R _
  have aux_sym_5181 : RingHom.ker (algebraMap R S) ≤ RingHom.ker g := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r (RingHom.mem_ker.1 hr)
    refine RingHom.mem_ker.2 (LinearMap.ext fun w => ?_)
    simp [g, aux_sym_2439]
  let φ := (algebraMap R S).liftOfSurjective hs ⟨g, aux_sym_5181⟩
  let _ : Module S M.W := Module.compHom M.W φ
  have _ : IsScalarTower R S M.W := ⟨fun r s w => by
    show φ (r • s) w = r • φ s w
    simp [φ, g, Algebra.smul_def, RingHom.liftOfSurjective, RingHom.liftOfRightInverse_comp_apply]⟩
  refine exists_of_alg_hom_lem_12 M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩

theorem exists_of_matrix_lem_9 (M : aux_sym_3844.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → AuxStruct26.Sub.aux_sym_254 (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : aux_sym_3844.{u} ℚ, Nonempty (AuxNs1824 M N) :=
  exists_of_matrix_localization_lem M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)

theorem zmod_exists_of_matrix_lem (M : aux_sym_3844.{u} ℤ) (n : ℕ)
    (h : AuxStruct26.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : aux_sym_3844.{u} (ZMod n), Nonempty (AuxNs1824 M N) :=
  exists_of_matrix_lem_2 M (n : ℤ)
    (ZMod.ringHom_surjective _)
    (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 (by simpa using hr)) h
end aux_sym_3844

end aux_sym_4249
