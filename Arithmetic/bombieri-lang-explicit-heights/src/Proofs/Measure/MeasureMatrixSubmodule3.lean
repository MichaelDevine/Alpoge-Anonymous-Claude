module

public import Proofs.Measure.MeasureMatrixFilter3
import Proofs.Matrix.MatrixEnnrealEqZero
import Proofs.Matrix.MatrixEnnrealNnrealEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : aux_sym_3844.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toAuxStruct26.AuxNs4933 (DistribSMul.toLinearMap R M.W s))
private def auxDef_8731 (s : S) : M.toAuxStruct26.subalgebraDef_25 := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem eq_of_matrix_lem_686 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    AuxStruct26.matrixLinearMapSumDef_5 (t.map (auxDef_8731 M h)) x = aux_sym_47 M.W t x := funext fun k => AuxStruct26.sum_eq_of_matrix_lem_36 _ x k
private theorem aux_lem_442 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (aux_sym_47 M.W t)).restrictScalars R = (A.restrictScalars R).map (AuxStruct26.matrixLinearMapSumDef_5 (t.map (auxDef_8731 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, eq_of_matrix_lem_686]
omit [SMulCommClass S R M.W] in
private theorem eq_of_submodule_lem_56 {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem comap_of_matrix_submodule_lem_2 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (aux_sym_47 M.W t)).restrictScalars R = (B.restrictScalars R).comap (AuxStruct26.matrixLinearMapSumDef_5 (t.map (auxDef_8731 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, eq_of_matrix_lem_686]
include h in
theorem aux_mem_lem_1016 : MatrixSubmoduleComapStruct S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, aux_lem_442 M h]
    exact AuxStruct26.mem_of_matrix_lem_9 _ ⟨_, hA⟩
  aux_sym_6550 t B hB := by
    rw [Set.mem_ofPred_eq, comap_of_matrix_submodule_lem_2 M h]
    exact AuxStruct26.comap_mem_of_matrix_lem _ ⟨_, hB⟩
def auxDef_12739 : AuxStruct26.{u} S := AuxStruct26.aux_decl_157 M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (aux_mem_lem_1016 M h)
def submoduleDef_44 {ι : Type} (A : (auxDef_12739 M h).Sub ι) : M.Sub ι := 
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem aux_lem_18962 : MatrixEnnrealNnrealStruct (auxDef_12739 M h) fun A B => M.rel (submoduleDef_44 M h A) (submoduleDef_44 M h B) where
  aux_sym_7315 hAB := M.aux_sym_7315 hAB
  fld_2898 A B := M.fld_2898 (submoduleDef_44 M h A) (submoduleDef_44 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : submoduleDef_44 M h (A.map t ⊔ B) = (submoduleDef_44 M h A).matrixDef_198 (t.map (auxDef_8731 M h)) ⊔ submoduleDef_44 M h B :=
      Subtype.ext ((eq_of_submodule_lem_56 (S := S) M _ _).trans (congrArg (· ⊔ (submoduleDef_44 M h B).1) (aux_lem_442 M h t A.1)))
    have e' : submoduleDef_44 M h (B.aux_sym_254 t) = (submoduleDef_44 M h B).matrixComapDef (t.map (auxDef_8731 M h)) :=
      Subtype.ext (comap_of_matrix_submodule_lem_2 M h t B.1)
    rw [e, e', M.toAuxStruct318.eq_of_matrix_lem_599]
private def submoduleDef_9 {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (auxDef_12739 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem le_of_tendsto_nhds_lem_13 {ι : Type} [Fintype ι] (f : M.toAuxStruct26.subalgebraDef_25) {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).linearMapDef_4 f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.linearMapDef_4 f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.aux_le_lem_7259 _ (A n) B).trans ?_))
  rw [add_comm, ← M.toAuxStruct318.aux_eq_lem_15046 (B.linearMapDef_4 f), M.toAuxStruct318.aux_eq_lem_16451]
  exact add_le_add le_rfl (M.toAuxStruct318.aux_le_lem_9646 B ((AuxStruct26.Sub.aux_lem_23800 f).le_u (hA n)))
theorem aux_lem_33264 :
    AuxStruct279 (AuxStruct318.aux_decl_157 (auxDef_12739 M h) (fun A B => M.rel (submoduleDef_44 M h A) (submoduleDef_44 M h B)) (aux_lem_18962 M h)) where
  strict e := M.strict e
  complete := AuxStruct318.of_tendsto_nhds_lem_20 fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.aux_lem_21994 (fun n => submoduleDef_44 M h (A n)) hA
    refine ⟨submoduleDef_9 M h B fun s x hx => le_of_tendsto_nhds_lem_13 M (auxDef_8731 M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def auxDef_13381 : aux_sym_3844.{u} S := aux_sym_3844.aux_decl_157 (AuxStruct318.aux_decl_157 (auxDef_12739 M h) (fun A B => M.rel (submoduleDef_44 M h A) (submoduleDef_44 M h B))
  (aux_lem_18962 M h)) (aux_lem_33264 M h)
end Over

structure AuxNs1824 (M : aux_sym_3844.{u} R) (N : aux_sym_3844.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  fld_2093 : ∀ ι [Fintype ι] A, aux_sym_6360 (app ι A) = aux_sym_6360 A
  aux_sym_2216 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  matrix_fld_24 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.aux_sym_254 t) = (app κ B).aux_sym_254 (t.map (algebraMap R S))
section Fractions
variable (M : aux_sym_3844.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem aux_iff_lem_896 {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem aux_lem_20365 : M.toAuxStruct26.AuxNs4933 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (AuxStruct26.Sub.aux_sym_254 (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_334, DistribSMul.toLinearMap_apply, aux_iff_lem_896 hq e]
  simp [funext_iff, aux_sym_9294, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem aux_mem_lem_1619 {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : AuxStruct26.Sub.aux_sym_254 (M := M.toAuxStruct26) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := AuxStruct26.Sub.aux_sym_334.1 (AuxStruct26.Sub.iff_of_matrix_lem.1 hy)
    rw [aux_eq_lem_12521, aux_sym_324, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact AuxStruct26.Sub.aux_sym_334.2 this
  have aux_sym_1139 : A.map (q • (1 : Matrix ι ι R)) = A :=
    aux_eq_lem_8229 ((AuxStruct26.Sub.aux_le_lem_6595 q 1 A).trans (AuxStruct26.Sub.aux_lem_78 A).le) (eq_of_matrix_lem_640 ker A).ge
  obtain ⟨a, ha, aux_sym_10896⟩ := AuxStruct26.Sub.aux_sym_206.1 (aux_sym_1139.ge (A.1.smul_mem r hx))
  rw [aux_eq_lem_12521, aux_sym_324, ← aux_iff_lem_896 hq e] at aux_sym_10896
  exact aux_sym_10896 ▸ ha
end Fractions
private theorem exists_of_alg_hom_lem_12 (M : aux_sym_3844.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : aux_sym_3844.{u} S, Nonempty (AuxNs1824 M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toAuxStruct26.AuxNs4933 (DistribSMul.toLinearMap R M.W s) := fun s => aux_lem_20365 M (hq s) (e s)
  have h_step_6925 : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      aux_sym_47 M.W (t.map (algebraMap R S)) x = aux_sym_47 M.W t x := fun t x => funext fun k => by simp [aux_sym_9294]
  refine ⟨auxDef_13381 M h, ⟨⟨fun ι _ =>
    { toFun A := submoduleDef_9 M h A fun s _ => aux_mem_lem_1619 M (hq s) (e s) A
      invFun := submoduleDef_44 M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => AuxStruct26.Sub.ext fun y => ?_, fun t A => AuxStruct26.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← h_step_6925 t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (h_step_6925 t x).symm)
private theorem exists_of_matrix_localization_lem (M : aux_sym_3844.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, AuxStruct26.Sub.aux_sym_254 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : aux_sym_3844.{u} S, Nonempty (AuxNs1824 M N) := by
  have aux_sym_10528 : ∀ (q : R) (x : Unit → M.W), aux_sym_47 M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [aux_sym_9294]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (AuxStruct26.Sub.aux_sym_334.1 ((h q q.2).le (AuxStruct26.Sub.iff_of_matrix_lem.2 (AuxStruct26.Sub.aux_sym_334.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [aux_sym_10528]
      exact funext fun _ => hw
    · have aux_sym_1139 := aux_eq_lem_8229 le_top (eq_of_matrix_lem_640 (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := AuxStruct26.Sub.aux_sym_206.1 (aux_sym_1139.ge (AuxStruct26.Sub.aux_lem_554 fun _ => w))
      rw [aux_sym_10528] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine exists_of_alg_hom_lem_12 M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem exists_of_matrix_lem_2 (M : aux_sym_3844.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : AuxStruct26.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : aux_sym_3844.{u} S, Nonempty (AuxNs1824 M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [aux_sym_9294] using congrFun (AuxStruct26.Sub.aux_sym_334.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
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
  exists_of_matrix_lem_2 M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end aux_sym_3844

end aux_sym_4249
