module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExt
import Proofs.MatrixLinear.MatrixLinearNs2622MatrixLinearNs506
import Proofs.MatrixLinear.MatrixLinearNs2622OverInjSurjStruct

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
theorem MatrixLinearNs2004.mul {f g : Module.End R M.W} (hf : M.MatrixLinearNs2004 f) (hg : M.MatrixLinearNs2004 g) : M.MatrixLinearNs2004 (f * g) := by
  obtain ⟨Γ, hΓ⟩ := matrix_linear_iff_lem_938.1 hf
  obtain ⟨Δ, hΔ⟩ := matrix_linear_iff_lem_938.1 hg
  exact matrix_linear_iff_lem_938.2 ⟨_, hΓ.mul hΔ⟩
theorem MatrixLinearNs2004.add {f g : Module.End R M.W} (hf : M.MatrixLinearNs2004 f) (hg : M.MatrixLinearNs2004 g) : M.MatrixLinearNs2004 (f + g) := by
  obtain ⟨Γ, hΓ⟩ := matrix_linear_iff_lem_938.1 hf
  obtain ⟨Δ, hΔ⟩ := matrix_linear_iff_lem_938.1 hg
  exact matrix_linear_iff_lem_938.2 ⟨_, hΓ.add hΔ⟩
theorem matrix_linear_eq_lem_9302 (r : R) : M.MatrixLinearNs2004 (algebraMap R (Module.End R M.W) r) :=
  matrix_linear_iff_lem_938.2 ⟨_, MatrixLinearNs2622.submodule_eq_lem_422 r⟩
def matrixLinearDef_1282 (M : CoreArithmeticNs170.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.MatrixLinearNs2004 f}
  mul_mem' := MatrixLinearNs2004.mul
  add_mem' := MatrixLinearNs2004.add
  algebraMap_mem' := matrix_linear_eq_lem_9302
theorem matrix_linear_mem_lem_2314 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := matrix_linear_iff_lem_938.1 f.2
  exact MatrixLinearNs2622.submodule_eq_lem_128 hΓ.matrix_linear_iff_lem_1180 A ▸ Subtype.prop _
def Sub.matrixLinearDef_58 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), matrix_linear_mem_lem_2314 f A⟩
theorem matrix_linear_mem_lem_1404 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := matrix_linear_iff_lem_938.1 f.2
  exact MatrixLinearNs2622.submodule_eq_lem_146 hΓ.matrix_linear_iff_lem_1180 A ▸ Subtype.prop _
def Sub.IsMatrixLinearIffPred130 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), matrix_linear_mem_lem_1404 f A⟩
theorem Sub.matrix_linear_iff_lem_84 {f : M.matrixLinearDef_1282} {A : M.Sub ι} {y} :
    y ∈ (A.matrixLinearDef_58 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.matrix_linear_iff_lem_148 {f : M.matrixLinearDef_1282} {A : M.Sub ι} {x} :
    x ∈ (A.IsMatrixLinearIffPred130 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.submodule_eq_lem_330 (f : M.matrixLinearDef_1282) : GaloisConnection (Sub.matrixLinearDef_58 (ι := ι) f) (Sub.IsMatrixLinearIffPred130 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.matrix_linear_eq_lem_2128 (f g : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (f * g) = (A.matrixLinearDef_58 g).matrixLinearDef_58 f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.matrix_linear_eq_lem_11784 (A : M.Sub ι) : A.matrixLinearDef_58 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.matrix_linear_le_lem_1668 (A : M.Sub ι) : A.matrixLinearDef_58 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.submodule_matrix_le_lem_6 (f g : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (f + g) ≤ A.matrixLinearDef_58 f ⊔ A.matrixLinearDef_58 g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.matrix_linear_eq_of_matrix_lem_478 (f : M.matrixLinearDef_1282) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).matrixLinearDef_58 f = (A.matrixLinearDef_58 f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← MatrixLinearNs2622.matrix_linear_eq_of_matrix_lem_1426, Submodule.map_comp]
theorem Sub.matrix_eq_lem_1242 (f : M.matrixLinearDef_1282) (U : M.Sub Unit) : (U.pow ι).matrixLinearDef_58 f = (U.matrixLinearDef_58 f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.submodule_iff_lem_6.2 fun i => ⟨_, Sub.submodule_iff_lem_6.1 hx i, rfl⟩
  · choose x hx e using Sub.submodule_iff_lem_6.1 hy
    exact ⟨fun i => x i (), Sub.submodule_iff_lem_6.2 hx, funext fun i => congrFun (e i) ()⟩
def matrixSumMatrixDef_36 (t : Matrix κ ι M.matrixLinearDef_1282) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem matrix_sum_iff_lem_4 (t : Matrix κ ι M.matrixLinearDef_1282) (x : ι → M.W) (k : κ) : matrixSumMatrixDef_36 t x k = ∑ i, (t k i).1 (x i) := by
  simp [matrixSumMatrixDef_36]
theorem matrix_linear_iff_of_matrix_lem_16 (t : Matrix κ ι M.matrixLinearDef_1282) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = matrixSumMatrixDef_36 t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => matrix_linear_iff_lem_938.1 (t k i).2
  refine ⟨_, (MatrixLinearNs2622.IsMatrixSumIffPred Γ).2, fun x => (MatrixLinearNs2622.sum_iff_lem_96 hΓ x).trans ?_⟩
  simp only [funext_iff, matrix_sum_iff_lem_4]
theorem matrix_linear_mem_of_matrix_lem_14 (t : Matrix κ ι M.matrixLinearDef_1282) (A : M.Sub ι) : A.1.map (matrixSumMatrixDef_36 t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := matrix_linear_iff_of_matrix_lem_16 t
  exact MatrixLinearNs2622.submodule_eq_lem_128 (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem matrix_linear_mem_of_matrix_lem_12 (t : Matrix κ ι M.matrixLinearDef_1282) (B : M.Sub κ) : B.1.comap (matrixSumMatrixDef_36 t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := matrix_linear_iff_of_matrix_lem_16 t
  exact MatrixLinearNs2622.submodule_eq_lem_146 (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.matrixMatrixDef_174 (t : Matrix κ ι M.matrixLinearDef_1282) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (matrixSumMatrixDef_36 t), matrix_linear_mem_of_matrix_lem_14 t A⟩
def Sub.matrixDef_742 (t : Matrix κ ι M.matrixLinearDef_1282) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (matrixSumMatrixDef_36 t), matrix_linear_mem_of_matrix_lem_12 t B⟩
def matrix_linear_prop_lem_2 (f : M.matrixLinearDef_1282) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem matrix_linear_iff_lem_18 {f : M.matrixLinearDef_1282} {x} : x ∈ (matrix_linear_prop_lem_2 f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem matrix_linear_eq_lem_374 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.matrixLinearDef_1282, e * e = e ∧ Sub.matrixLinearDef_58 e ⊤ = A ∧ Sub.matrixLinearDef_58 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := MatrixLinearNs2622.matrix_linear_iff_lem_506 h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, matrix_linear_iff_lem_938.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem matrix_linear_eq_lem_1944 {e : M.matrixLinearDef_1282} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem matrix_linear_eq_lem_4580 {e e' : M.matrixLinearDef_1282} (he : e * e = e) (matrix_linear_eq_zero_lem_1192 : e' * e' = e')
    (h₁ : Sub.matrixLinearDef_58 e (⊤ : M.Sub Unit) = Sub.matrixLinearDef_58 e' ⊤)
    (h₂ : Sub.matrixLinearDef_58 (1 - e) (⊤ : M.Sub Unit) = Sub.matrixLinearDef_58 (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.matrix_linear_iff_lem_84.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.matrix_linear_iff_lem_84.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, matrix_linear_eq_lem_1944 matrix_linear_eq_zero_lem_1192]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, matrix_linear_eq_lem_1944 matrix_linear_eq_zero_lem_1192, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem matrix_linear_iff_lem_518 {e : M.matrixLinearDef_1282} (he : e * e = e) (S : M.Sub ι) :
    S.matrixLinearDef_58 e ≤ S ↔ S = S ⊓ Sub.matrixLinearDef_58 e ⊤ ⊔ S ⊓ Sub.matrixLinearDef_58 (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [matrix_linear_eq_lem_1944 he]) hy
private theorem Sub.matrix_eq_lem_2732 (f : M.matrixLinearDef_1282ˣ) (A : M.Sub ι) : A.matrixLinearDef_58 f.1 = A.IsMatrixLinearIffPred130 f⁻¹.1 := by
  refine le_antisymm ((Sub.submodule_eq_lem_330 _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.matrix_linear_eq_lem_2128, Units.inv_mul, Sub.matrix_linear_eq_lem_11784]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.matrix_linear_eq_of_matrix_lem_200 (f : M.matrixLinearDef_1282) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.tensorLiouvilleDef_10 t).IsMatrixLinearIffPred130 f = (B.IsMatrixLinearIffPred130 f).tensorLiouvilleDef_10 t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, MatrixLinearNs2622.matrix_linear_eq_of_matrix_lem_1426, Submodule.comap_comp]
theorem convex_measure_eq_lem_2804 (f : M.matrixLinearDef_1282ˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.matrixLinearDef_58 f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.matrixLinearDef_58 f.1, fun _ _ => (Sub.submodule_eq_lem_330 _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.submodule_eq_lem_330 _).l_bot⟩, fun t A => Sub.matrix_linear_eq_of_matrix_lem_478 _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.matrix_eq_lem_2732]
    exact (Sub.submodule_eq_lem_330 _).u_inf
  · exact (Sub.matrix_eq_lem_2732 f ⊤).trans (Sub.submodule_eq_lem_330 _).u_top
  · change (B.tensorLiouvilleDef_10 t).matrixLinearDef_58 f.1 = (B.matrixLinearDef_58 f.1).tensorLiouvilleDef_10 t
    simp only [Sub.matrix_eq_lem_2732, Sub.matrix_linear_eq_of_matrix_lem_200]
private theorem matrix_linear_eq_lem_668 (f : M.matrixLinearDef_1282) : MatrixLinearNs2622.MatrixLinearNs506 (matrix_linear_prop_lem_2 f) f.1 := fun _ => matrix_linear_iff_lem_18
private theorem matrix_linear_eq_lem_7028 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 f = MatrixLinearNs2622.matrixLinearDef_1374 (MatrixLinearNs2622.IsMatrixLinearIffPred76 ι (matrix_linear_prop_lem_2 f)) A :=
  Subtype.ext (MatrixLinearNs2622.submodule_eq_lem_128 (matrix_linear_eq_lem_668 f).matrix_linear_iff_lem_1180 A).symm
private theorem matrix_linear_eq_lem_3518 (f : M.matrixLinearDef_1282) (A : M.Sub ι) :
    A.IsMatrixLinearIffPred130 f = MatrixLinearNs2622.IsMatrixLinearIffPred102 (MatrixLinearNs2622.IsMatrixLinearIffPred76 ι (matrix_linear_prop_lem_2 f)) A :=
  Subtype.ext (MatrixLinearNs2622.submodule_eq_lem_146 (matrix_linear_eq_lem_668 f).matrix_linear_iff_lem_1180 A).symm
theorem Hom.matrix_linear_eq_lem_5664 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) : ∃ ψ : M.matrixLinearDef_1282 →ₐ[R] N.matrixLinearDef_1282,
    (∀ f, φ.app _ (matrix_linear_prop_lem_2 f) = matrix_linear_prop_lem_2 (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.matrixLinearDef_58 f) = (φ.app ι A).matrixLinearDef_58 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.IsMatrixLinearIffPred130 f) = (φ.app ι A).IsMatrixLinearIffPred130 (ψ f) := by
  choose g hg using fun f : M.matrixLinearDef_1282 => (matrix_linear_eq_lem_668 f).matrix_linear_exists_lem_20 φ
  let ψ : M.matrixLinearDef_1282 → N.matrixLinearDef_1282 := fun f => ⟨g f, matrix_linear_iff_lem_938.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.matrixLinearDef_1282} {f' : N.matrixLinearDef_1282} {Γ}, MatrixLinearNs2622.MatrixLinearNs506 Γ f.1 → MatrixLinearNs2622.MatrixLinearNs506 (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).matrix_linear_eq_lem_18 ((matrix_linear_eq_lem_668 _).matrix_linear_eq_lem_106 hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (MatrixLinearNs2622.submodule_eq_lem_422 r) (MatrixLinearNs2622.matrix_linear_eq_lem_13758 φ r ▸ MatrixLinearNs2622.submodule_eq_lem_422 r)
  have h_step_hyp_35536 : ∀ f, φ.app _ (matrix_linear_prop_lem_2 f) = matrix_linear_prop_lem_2 (ψ f) := fun f => (hg f).matrix_linear_eq_lem_106 (matrix_linear_eq_lem_668 (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((matrix_linear_eq_lem_668 f).mul (matrix_linear_eq_lem_668 f'))
              (MatrixLinearNs2622.matrix_linear_eq_lem_12808 φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((matrix_linear_eq_lem_668 f).add (matrix_linear_eq_lem_668 f'))
              (MatrixLinearNs2622.matrix_linear_eq_lem_12786 φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, h_step_hyp_35536, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [matrix_linear_eq_lem_7028, matrix_linear_eq_lem_7028, MatrixLinearNs2622.matrix_linear_eq_lem_12684, MatrixLinearNs2622.matrix_linear_eq_lem_3802, h_step_hyp_35536]
    rfl
  · rw [matrix_linear_eq_lem_3518, matrix_linear_eq_lem_3518, MatrixLinearNs2622.matrix_linear_eq_lem_9090, MatrixLinearNs2622.matrix_linear_eq_lem_3802, h_step_hyp_35536]
    rfl
end CoreArithmeticNs170

end PlacedTensorLiouville
