module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
import Proofs.MatrixLinear.MatrixLinearNs2622MatrixLinearNs506Part2
import Proofs.MatrixLinear.MatrixLinearNs2622OverInjSurjStructPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def MatrixLinearNs2004 (M : CoreArithmeticNs170.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem matrix_linear_iff_lem_938 {f : M.W →ₗ[R] M.W} : M.MatrixLinearNs2004 f ↔ ∃ Γ, MatrixLinearNs2622.MatrixLinearNs506 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem MatrixLinearNs2004.mul {f g : Module.End R M.W} (hf : M.MatrixLinearNs2004 f) (hg : M.MatrixLinearNs2004 g) : M.MatrixLinearNs2004 (f * g) :=
  (matrix_linear_iff_lem_938.1 hf).elim fun _ hΓ => (matrix_linear_iff_lem_938.1 hg).elim fun _ hΔ => matrix_linear_iff_lem_938.2 ⟨_, hΓ.mul hΔ⟩
theorem MatrixLinearNs2004.add {f g : Module.End R M.W} (hf : M.MatrixLinearNs2004 f) (hg : M.MatrixLinearNs2004 g) : M.MatrixLinearNs2004 (f + g) :=
  (matrix_linear_iff_lem_938.1 hf).elim fun _ hΓ => (matrix_linear_iff_lem_938.1 hg).elim fun _ hΔ => matrix_linear_iff_lem_938.2 ⟨_, hΓ.add hΔ⟩
theorem matrix_linear_eq_lem_9302 (r : R) : M.MatrixLinearNs2004 (algebraMap R (Module.End R M.W) r) :=
  matrix_linear_iff_lem_938.2 ⟨_, MatrixLinearNs2622.submodule_eq_lem_422 (M := M) r⟩
def matrixLinearDef_1282 (M : CoreArithmeticNs170.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.MatrixLinearNs2004 f}
  mul_mem' := MatrixLinearNs2004.mul
  add_mem' := MatrixLinearNs2004.add
  algebraMap_mem' := matrix_linear_eq_lem_9302
def matrix_linear_prop_lem_2 (f : M.matrixLinearDef_1282) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem matrix_linear_iff_lem_18 {f : M.matrixLinearDef_1282} {x} : x ∈ (matrix_linear_prop_lem_2 f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem matrix_linear_eq_lem_668 (f : M.matrixLinearDef_1282) : MatrixLinearNs2622.MatrixLinearNs506 (matrix_linear_prop_lem_2 f) f.1 :=
  fun _ => matrix_linear_iff_lem_18
theorem matrix_linear_mem_lem_2314 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  MatrixLinearNs2622.submodule_eq_lem_128 (matrix_linear_eq_lem_668 f).matrix_linear_iff_lem_1180 A ▸ (MatrixLinearNs2622.matrixLinearDef_1374 _ A).2
def Sub.matrixLinearDef_58 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), matrix_linear_mem_lem_2314 f A⟩
theorem matrix_linear_mem_lem_1404 (f : M.matrixLinearDef_1282) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  MatrixLinearNs2622.submodule_eq_lem_146 (matrix_linear_eq_lem_668 f).matrix_linear_iff_lem_1180 A ▸ (MatrixLinearNs2622.IsMatrixLinearIffPred102 _ A).2
def Sub.IsMatrixLinearIffPred130 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), matrix_linear_mem_lem_1404 f A⟩
theorem Sub.matrix_linear_iff_lem_84 {f : M.matrixLinearDef_1282} {A : M.Sub ι} {y} :
    y ∈ (A.matrixLinearDef_58 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.matrix_linear_iff_lem_148 {f : M.matrixLinearDef_1282} {A : M.Sub ι} {x} :
    x ∈ (A.IsMatrixLinearIffPred130 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.submodule_eq_lem_330 (f : M.matrixLinearDef_1282) : GaloisConnection (Sub.matrixLinearDef_58 (ι := ι) f) (Sub.IsMatrixLinearIffPred130 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.matrix_linear_eq_lem_2128 (f g : M.matrixLinearDef_1282) (A : M.Sub ι) :
    A.matrixLinearDef_58 (f * g) = (A.matrixLinearDef_58 g).matrixLinearDef_58 f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.matrix_linear_eq_lem_11784 (A : M.Sub ι) : A.matrixLinearDef_58 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.matrix_linear_le_lem_1668 (A : M.Sub ι) : A.matrixLinearDef_58 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.submodule_matrix_le_lem_6 (f g : M.matrixLinearDef_1282) (A : M.Sub ι) :
    A.matrixLinearDef_58 (f + g) ≤ A.matrixLinearDef_58 f ⊔ A.matrixLinearDef_58 g := by
  rw [Sub.convex_measure_iff_lem, Sub.matrix_linear_eq_lem_200]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem matrix_linear_eq_of_matrix_lem_1284 (f : M.matrixLinearDef_1282) (t : Matrix κ ι R) (x : ι → M.W) :
    arithmeticAction M.W t (fun i => f.1 (x i)) = fun k => f.1 (arithmeticAction M.W t x k) := by
  funext k
  simp only [matrix_sum_iff_lem_12, map_sum, map_smul]
theorem Sub.matrix_linear_eq_of_matrix_lem_478 (f : M.matrixLinearDef_1282) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).matrixLinearDef_58 f = (A.matrixLinearDef_58 f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.matrixLinearDef_58, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (matrix_linear_eq_of_matrix_lem_1284 f t x).symm)
theorem Sub.matrix_eq_lem_1242 (f : M.matrixLinearDef_1282) (U : M.Sub Unit) :
    (U.pow ι).matrixLinearDef_58 f = (U.matrixLinearDef_58 f).pow ι := by
  ext y
  simp only [Sub.matrix_linear_iff_lem_84, Sub.submodule_iff_lem_6]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
def matrixSumMatrixDef_36 (t : Matrix κ ι M.matrixLinearDef_1282) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem matrix_sum_iff_lem_4 (t : Matrix κ ι M.matrixLinearDef_1282) (x : ι → M.W) (k : κ) :
    matrixSumMatrixDef_36 t x k = ∑ i, (t k i).1 (x i) := by
  simp [matrixSumMatrixDef_36, LinearMap.sum_apply]
theorem matrix_linear_iff_of_matrix_lem_16 (t : Matrix κ ι M.matrixLinearDef_1282) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = matrixSumMatrixDef_36 t fun i => x (.inl i) :=
  ⟨_, (MatrixLinearNs2622.IsMatrixSumIffPred fun k i => matrix_linear_prop_lem_2 (t k i)).2, fun x => by
    simp only [MatrixLinearNs2622.sum_iff_lem_96 fun k i => matrix_linear_eq_lem_668 (t k i), funext_iff, matrix_sum_iff_lem_4]⟩
theorem matrix_linear_mem_of_matrix_lem_14 (t : Matrix κ ι M.matrixLinearDef_1282) (A : M.Sub ι) : A.1.map (matrixSumMatrixDef_36 t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, h⟩ := matrix_linear_iff_of_matrix_lem_16 t
  exact MatrixLinearNs2622.submodule_eq_lem_128 (G := ⟨Γ, hΓ⟩) h A ▸ (MatrixLinearNs2622.matrixLinearDef_1374 _ A).2
theorem matrix_linear_mem_of_matrix_lem_12 (t : Matrix κ ι M.matrixLinearDef_1282) (B : M.Sub κ) :
    B.1.comap (matrixSumMatrixDef_36 t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := matrix_linear_iff_of_matrix_lem_16 t
  exact MatrixLinearNs2622.submodule_eq_lem_146 (G := ⟨Γ, hΓ⟩) h B ▸ (MatrixLinearNs2622.IsMatrixLinearIffPred102 _ B).2
def Sub.matrixMatrixDef_174 (t : Matrix κ ι M.matrixLinearDef_1282) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (matrixSumMatrixDef_36 t), matrix_linear_mem_of_matrix_lem_14 t A⟩
def Sub.matrixDef_742 (t : Matrix κ ι M.matrixLinearDef_1282) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (matrixSumMatrixDef_36 t), matrix_linear_mem_of_matrix_lem_12 t B⟩
theorem matrix_linear_eq_lem_374 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.matrixLinearDef_1282, e * e = e ∧ Sub.matrixLinearDef_58 e ⊤ = A ∧ Sub.matrixLinearDef_58 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := MatrixLinearNs2622.matrix_linear_iff_lem_506 h
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => ((he w _).1 rfl).1
  have abs_iff_lem_174 : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    ((he a a).2 ⟨ha, by rw [sub_self]; exact B.1.zero_mem⟩).symm
  refine ⟨⟨e, matrix_linear_iff_lem_938.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => abs_iff_lem_174 _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => abs_iff_lem_174 _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ((he (y ()) _).1 rfl).2, fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 ((he _ 0).2 ⟨A.1.zero_mem, by rw [sub_zero]; exact hx⟩).symm⟩⟩
private theorem matrix_linear_eq_lem_1944 {e : M.matrixLinearDef_1282} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
private theorem artin_galois_eq_lem_84 {g : M.matrixLinearDef_1282} {w : M.W} :
    (fun _ : Unit => w) ∈ (Sub.matrixLinearDef_58 g (⊤ : M.Sub Unit)).1 ↔ ∃ u, g.1 u = w :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x (), congrFun hx ()⟩,
    fun ⟨u, hu⟩ => ⟨fun _ => u, by simp, funext fun _ => hu⟩⟩
theorem matrix_linear_eq_lem_4580 {e e' : M.matrixLinearDef_1282} (he : e * e = e) (matrix_linear_eq_zero_lem_1192 : e' * e' = e')
    (h₁ : Sub.matrixLinearDef_58 e (⊤ : M.Sub Unit) = Sub.matrixLinearDef_58 e' ⊤)
    (h₂ : Sub.matrixLinearDef_58 (1 - e) (⊤ : M.Sub Unit) = Sub.matrixLinearDef_58 (1 - e') ⊤) : e = e' := by
  have k : ∀ {g g' : M.matrixLinearDef_1282}, g' * g' = g' → Sub.matrixLinearDef_58 g (⊤ : M.Sub Unit) = Sub.matrixLinearDef_58 g' ⊤ →
      g' * g = g := fun {g g'} hg' h => Subtype.ext <| LinearMap.ext fun w => by
    obtain ⟨u, hu⟩ := artin_galois_eq_lem_84.1 (h ▸ (artin_galois_eq_lem_84 (g := g)).2 ⟨w, rfl⟩)
    show g'.1 (g.1 w) = g.1 w
    rw [← hu, matrix_linear_eq_lem_1944 hg']
  have h₃ := k (IsIdempotentElem.one_sub matrix_linear_eq_zero_lem_1192) h₂
  simpa [mul_sub, sub_mul, k matrix_linear_eq_zero_lem_1192 h₁] using h₃.symm
theorem matrix_linear_iff_lem_518 {e : M.matrixLinearDef_1282} (he : e * e = e) (S : M.Sub ι) :
    S.matrixLinearDef_58 e ≤ S ↔ S = S ⊓ Sub.matrixLinearDef_58 e ⊤ ⊔ S ⊓ Sub.matrixLinearDef_58 (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.convex_measure_iff_lem.2 ?_⟩
  · refine le_antisymm (Sub.convex_measure_iff_lem.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.convex_measure_iff_lem.1 hS ⟨x, hx, rfl⟩
    rw [Sub.matrix_linear_eq_lem_200, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.matrix_linear_eq_lem_200] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [matrix_linear_eq_lem_1944 he]
private theorem Sub.matrix_eq_lem_2732 (f : M.matrixLinearDef_1282ˣ) (A : M.Sub ι) :
    A.matrixLinearDef_58 f.1 = A.IsMatrixLinearIffPred130 f⁻¹.1 := by
  refine le_antisymm ((Sub.submodule_eq_lem_330 _).le_iff_le.1 ?_) ?_
  · rw [← Sub.matrix_linear_eq_lem_2128, Units.inv_mul, Sub.matrix_linear_eq_lem_11784]
  · have h := (Sub.submodule_eq_lem_330 f.1).monotone_l ((Sub.submodule_eq_lem_330 (f⁻¹).1).l_u_le A)
    rwa [← Sub.matrix_linear_eq_lem_2128, Units.mul_inv, Sub.matrix_linear_eq_lem_11784] at h
theorem convex_measure_eq_lem_2804 (f : M.matrixLinearDef_1282ˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.matrixLinearDef_58 f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.matrixLinearDef_58 f.1
        map_sup' := fun A B => (Sub.submodule_eq_lem_330 f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.matrix_eq_lem_2732] using (Sub.submodule_eq_lem_330 (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.matrix_eq_lem_2732] using (Sub.submodule_eq_lem_330 (f⁻¹).1).u_top
        map_bot' := (Sub.submodule_eq_lem_330 f.1).l_bot }
     core_arithmetic_eq_lem_4674 := fun t A => Sub.matrix_linear_eq_of_matrix_lem_478 f.1 t A
     matrix_fld_26 := fun t B => by
       show (B.tensorLiouvilleDef_10 t).matrixLinearDef_58 f.1 = (B.matrixLinearDef_58 f.1).tensorLiouvilleDef_10 t
       ext x
       simp only [Sub.matrix_eq_lem_2732, Sub.matrix_linear_iff_lem_148, Sub.matrix_linear_iff_of_matrix_lem, matrix_linear_eq_of_matrix_lem_1284] },
    fun _ _ _ => rfl⟩
private theorem matrix_linear_eq_lem_7028 (f : M.matrixLinearDef_1282) (A : M.Sub ι) :
    A.matrixLinearDef_58 f = MatrixLinearNs2622.matrixLinearDef_1374 (MatrixLinearNs2622.IsMatrixLinearIffPred76 ι (matrix_linear_prop_lem_2 f)) A :=
  Subtype.ext (MatrixLinearNs2622.submodule_eq_lem_128 (matrix_linear_eq_lem_668 f).matrix_linear_iff_lem_1180 A).symm
private theorem matrix_linear_eq_lem_3518 (f : M.matrixLinearDef_1282) (A : M.Sub ι) :
    A.IsMatrixLinearIffPred130 f = MatrixLinearNs2622.IsMatrixLinearIffPred102 (MatrixLinearNs2622.IsMatrixLinearIffPred76 ι (matrix_linear_prop_lem_2 f)) A :=
  Subtype.ext (MatrixLinearNs2622.submodule_eq_lem_146 (matrix_linear_eq_lem_668 f).matrix_linear_iff_lem_1180 A).symm
theorem Hom.matrix_linear_eq_lem_5664 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) : ∃ ψ : M.matrixLinearDef_1282 →ₐ[R] N.matrixLinearDef_1282,
    (∀ f, φ.app _ (matrix_linear_prop_lem_2 f) = matrix_linear_prop_lem_2 (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.matrixLinearDef_58 f) = (φ.app ι A).matrixLinearDef_58 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.IsMatrixLinearIffPred130 f) = (φ.app ι A).IsMatrixLinearIffPred130 (ψ f) := by
  have ex : ∀ f : M.matrixLinearDef_1282, ∃ g : N.matrixLinearDef_1282, MatrixLinearNs2622.MatrixLinearNs506 (φ.app _ (matrix_linear_prop_lem_2 f)) g.1 :=
    fun f => let ⟨g, hg⟩ := (matrix_linear_eq_lem_668 f).matrix_linear_exists_lem_20 φ; ⟨⟨g, matrix_linear_iff_lem_938.2 ⟨_, hg⟩⟩, hg⟩
  choose ψ hψ using ex
  have key : ∀ f g {Γ}, MatrixLinearNs2622.MatrixLinearNs506 Γ (f : M.matrixLinearDef_1282).1 →
      MatrixLinearNs2622.MatrixLinearNs506 (φ.app _ Γ) (g : N.matrixLinearDef_1282).1 → ψ f = g := fun f g _ h hg =>
    Subtype.ext ((hψ f).matrix_linear_eq_lem_18 ((matrix_linear_eq_lem_668 f).matrix_linear_eq_lem_106 h ▸ hg))
  have hcomm : ∀ r, ψ (algebraMap R M.matrixLinearDef_1282 r) = algebraMap R N.matrixLinearDef_1282 r := fun r =>
    key _ _ (MatrixLinearNs2622.submodule_eq_lem_422 r)
      (MatrixLinearNs2622.matrix_linear_eq_lem_13758 φ r ▸ MatrixLinearNs2622.submodule_eq_lem_422 r)
  have hg : ∀ f, φ.app _ (matrix_linear_prop_lem_2 f) = matrix_linear_prop_lem_2 (ψ f) := fun f => (hψ f).matrix_linear_eq_lem_106 (matrix_linear_eq_lem_668 (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using hcomm 1
            map_mul' f g := key _ _ ((matrix_linear_eq_lem_668 f).mul (matrix_linear_eq_lem_668 g))
              (MatrixLinearNs2622.matrix_linear_eq_lem_12808 φ _ _ ▸ (hψ f).mul (hψ g))
            map_zero' := by simpa using hcomm 0
            map_add' f g := key _ _ ((matrix_linear_eq_lem_668 f).add (matrix_linear_eq_lem_668 g))
              (MatrixLinearNs2622.matrix_linear_eq_lem_12786 φ _ _ ▸ (hψ f).add (hψ g))
            commutes' := hcomm }, hg, fun f ι _ A => ?_, fun f ι _ A => ?_⟩ <;>
  simp only [matrix_linear_eq_lem_7028, matrix_linear_eq_lem_3518, MatrixLinearNs2622.matrix_linear_eq_lem_12684, MatrixLinearNs2622.matrix_linear_eq_lem_9090,
    MatrixLinearNs2622.matrix_linear_eq_lem_3802, hg] <;> rfl
end CoreArithmeticNs170

end PlacedTensorLiouville
