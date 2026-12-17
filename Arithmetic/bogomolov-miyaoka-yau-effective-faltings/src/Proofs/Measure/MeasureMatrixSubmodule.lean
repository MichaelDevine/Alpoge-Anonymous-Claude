module

public import Proofs.Measure.MeasureMatrixSubmoduleIff
import Proofs.Matrix.MatrixSubmoduleLinearMap5
import Proofs.Matrix.MatrixSubmoduleLinearMap27

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
def AuxNs4933 (M : AuxStruct26.{u} R) (f : M.W →ₗ[R] M.W) : Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
private theorem iff_of_linear_map_lem_2 {f : M.W →ₗ[R] M.W} : M.AuxNs4933 f ↔ ∃ Γ, AuxNs6161.AuxNs1349 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
theorem AuxNs4933.mul {f g : Module.End R M.W} (hf : M.AuxNs4933 f) (hg : M.AuxNs4933 g) : M.AuxNs4933 (f * g) := by
  obtain ⟨Γ, hΓ⟩ := iff_of_linear_map_lem_2.1 hf
  obtain ⟨Δ, hΔ⟩ := iff_of_linear_map_lem_2.1 hg
  exact iff_of_linear_map_lem_2.2 ⟨_, hΓ.mul hΔ⟩
theorem AuxNs4933.add {f g : Module.End R M.W} (hf : M.AuxNs4933 f) (hg : M.AuxNs4933 g) : M.AuxNs4933 (f + g) := by
  obtain ⟨Γ, hΓ⟩ := iff_of_linear_map_lem_2.1 hf
  obtain ⟨Δ, hΔ⟩ := iff_of_linear_map_lem_2.1 hg
  exact iff_of_linear_map_lem_2.2 ⟨_, hΓ.add hΔ⟩
theorem alg_hom_lem_143 (r : R) : M.AuxNs4933 (algebraMap R (Module.End R M.W) r) :=
  iff_of_linear_map_lem_2.2 ⟨_, AuxNs6161.alg_hom_lem_194 r⟩
def subalgebraDef_25 (M : AuxStruct26.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.AuxNs4933 f}
  mul_mem' := AuxNs4933.mul
  add_mem' := AuxNs4933.add
  algebraMap_mem' := alg_hom_lem_143
theorem linear_map_mem_lem_8 (f : M.subalgebraDef_25) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iff_of_linear_map_lem_2.1 f.2
  exact AuxNs6161.aux_eq_lem_4283 hΓ.aux_iff_lem_1924 A ▸ Subtype.prop _
def Sub.linearMapDef_4 (f : M.subalgebraDef_25) (A : M.Sub ι) : M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), linear_map_mem_lem_8 f A⟩
theorem linear_map_comap_mem_lem (f : M.subalgebraDef_25) (A : M.Sub ι) : A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iff_of_linear_map_lem_2.1 f.2
  exact AuxNs6161.comap_eq_lem_17 hΓ.aux_iff_lem_1924 A ▸ Subtype.prop _
def Sub.linearMapComapDef_2 (f : M.subalgebraDef_25) (A : M.Sub ι) : M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), linear_map_comap_mem_lem f A⟩
theorem Sub.aux_iff_lem_152 {f : M.subalgebraDef_25} {A : M.Sub ι} {y} :
    y ∈ (A.linearMapDef_4 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.aux_iff_lem_262 {f : M.subalgebraDef_25} {A : M.Sub ι} {x} :
    x ∈ (A.linearMapComapDef_2 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.aux_lem_23800 (f : M.subalgebraDef_25) : GaloisConnection (Sub.linearMapDef_4 (ι := ι) f) (Sub.linearMapComapDef_2 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.aux_eq_lem_2636 (f g : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (f * g) = (A.linearMapDef_4 g).linearMapDef_4 f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
theorem Sub.aux_eq_lem_13938 (A : M.Sub ι) : A.linearMapDef_4 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
theorem Sub.aux_sym_7480 (A : M.Sub ι) : A.linearMapDef_4 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
theorem Sub.aux_le_lem_6401 (f g : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 (f + g) ≤ A.linearMapDef_4 f ⊔ A.linearMapDef_4 g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
theorem Sub.eq_of_matrix_lem_313 (f : M.subalgebraDef_25) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).linearMapDef_4 f = (A.linearMapDef_4 f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← AuxNs6161.eq_of_matrix_linear_map_lem_20, Submodule.map_comp]
theorem Sub.aux_eq_lem_6720 (f : M.subalgebraDef_25) (U : M.Sub Unit) : (U.pow ι).linearMapDef_4 f = (U.linearMapDef_4 f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.aux_lem_614.2 fun i => ⟨_, Sub.aux_lem_614.1 hx i, rfl⟩
  · choose x hx e using Sub.aux_lem_614.1 hy
    exact ⟨fun i => x i (), Sub.aux_lem_614.2 hx, funext fun i => congrFun (e i) ()⟩
def matrixLinearMapSumDef_5 (t : Matrix κ ι M.subalgebraDef_25) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem sum_eq_of_matrix_lem_36 (t : Matrix κ ι M.subalgebraDef_25) (x : ι → M.W) (k : κ) : matrixLinearMapSumDef_5 t x k = ∑ i, (t k i).1 (x i) := by
  simp [matrixLinearMapSumDef_5]
theorem iff_of_matrix_lem_16 (t : Matrix κ ι M.subalgebraDef_25) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = matrixLinearMapSumDef_5 t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => iff_of_linear_map_lem_2.1 (t k i).2
  refine ⟨_, (AuxNs6161.matrixFinsetDef_6 Γ).2, fun x => (AuxNs6161.sum_iff_of_linear_map_lem hΓ x).trans ?_⟩
  simp only [funext_iff, sum_eq_of_matrix_lem_36]
theorem mem_of_matrix_lem_9 (t : Matrix κ ι M.subalgebraDef_25) (A : M.Sub ι) : A.1.map (matrixLinearMapSumDef_5 t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := iff_of_matrix_lem_16 t
  exact AuxNs6161.aux_eq_lem_4283 (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
theorem comap_mem_of_matrix_lem (t : Matrix κ ι M.subalgebraDef_25) (B : M.Sub κ) : B.1.comap (matrixLinearMapSumDef_5 t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := iff_of_matrix_lem_16 t
  exact AuxNs6161.comap_eq_lem_17 (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
def Sub.matrixDef_198 (t : Matrix κ ι M.subalgebraDef_25) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (matrixLinearMapSumDef_5 t), mem_of_matrix_lem_9 t A⟩
def Sub.matrixComapDef (t : Matrix κ ι M.subalgebraDef_25) (B : M.Sub κ) : M.Sub ι := ⟨B.1.comap (matrixLinearMapSumDef_5 t), comap_mem_of_matrix_lem t B⟩
def aux_sym_38 (f : M.subalgebraDef_25) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem aux_iff_lem_50 {f : M.subalgebraDef_25} {x} : x ∈ (aux_sym_38 f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
theorem aux_eq_lem_443 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.subalgebraDef_25, e * e = e ∧ Sub.linearMapDef_4 e ⊤ = A ∧ Sub.linearMapDef_4 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := AuxNs6161.aux_lem_13187 h
  have fix : ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill : ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, iff_of_linear_map_lem_2.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
private theorem aux_eq_lem_2423 {e : M.subalgebraDef_25} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
theorem aux_eq_lem_5428 {e e' : M.subalgebraDef_25} (he : e * e = e) (aux_sym_7719 : e' * e' = e')
    (h₁ : Sub.linearMapDef_4 e (⊤ : M.Sub Unit) = Sub.linearMapDef_4 e' ⊤)
    (h₂ : Sub.linearMapDef_4 (1 - e) (⊤ : M.Sub Unit) = Sub.linearMapDef_4 (1 - e') ⊤) : e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.aux_iff_lem_152.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.aux_iff_lem_152.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha : e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb : b () - e'.1 (b ()) = w - e.1 w := congrFun hb ()
  have fix : e'.1 (e.1 w) = e.1 w := by rw [← ha, aux_eq_lem_2423 aux_sym_7719]
  have kill : e'.1 (w - e.1 w) = 0 := by rw [← hb, map_sub, aux_eq_lem_2423 aux_sym_7719, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
theorem aux_iff_lem_872 {e : M.subalgebraDef_25} (he : e * e = e) (S : M.Sub ι) :
    S.linearMapDef_4 e ≤ S ↔ S = S ⊓ Sub.linearMapDef_4 e ⊤ ⊔ S ⊓ Sub.linearMapDef_4 (1 - e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : (fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      add_sub_cancel _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [aux_eq_lem_2423 he]) hy
private theorem Sub.aux_eq_lem_14872 (f : M.subalgebraDef_25ˣ) (A : M.Sub ι) : A.linearMapDef_4 f.1 = A.linearMapComapDef_2 f⁻¹.1 := by
  refine le_antisymm ((Sub.aux_lem_23800 _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.aux_eq_lem_2636, Units.inv_mul, Sub.aux_eq_lem_13938]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
private theorem Sub.eq_of_matrix_lem_138 (f : M.subalgebraDef_25) (t : Matrix κ ι R) (B : M.Sub κ) :
    (B.aux_sym_254 t).linearMapComapDef_2 f = (B.linearMapComapDef_2 f).aux_sym_254 t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, AuxNs6161.eq_of_matrix_linear_map_lem_20, Submodule.comap_comp]
theorem aux_eq_lem_6104 (f : M.subalgebraDef_25ˣ) : ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.linearMapDef_4 f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.linearMapDef_4 f.1, fun _ _ => (Sub.aux_lem_23800 _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.aux_lem_23800 _).l_bot⟩, fun t A => Sub.eq_of_matrix_lem_313 _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.aux_eq_lem_14872]
    exact (Sub.aux_lem_23800 _).u_inf
  · exact (Sub.aux_eq_lem_14872 f ⊤).trans (Sub.aux_lem_23800 _).u_top
  · change (B.aux_sym_254 t).linearMapDef_4 f.1 = (B.linearMapDef_4 f.1).aux_sym_254 t
    simp only [Sub.aux_eq_lem_14872, Sub.eq_of_matrix_lem_138]
private theorem aux_lem_1678 (f : M.subalgebraDef_25) : AuxNs6161.AuxNs1349 (aux_sym_38 f) f.1 := fun _ => aux_iff_lem_50
private theorem aux_eq_lem_8183 (f : M.subalgebraDef_25) (A : M.Sub ι) : A.linearMapDef_4 f = AuxNs6161.auxDef_12018 (AuxNs6161.finsetDef_260 ι (aux_sym_38 f)) A :=
  Subtype.ext (AuxNs6161.aux_eq_lem_4283 (aux_lem_1678 f).aux_iff_lem_1924 A).symm
private theorem aux_eq_lem_4261 (f : M.subalgebraDef_25) (A : M.Sub ι) :
    A.linearMapComapDef_2 f = AuxNs6161.auxDef_11524 (AuxNs6161.finsetDef_260 ι (aux_sym_38 f)) A :=
  Subtype.ext (AuxNs6161.comap_eq_lem_17 (aux_lem_1678 f).aux_iff_lem_1924 A).symm
theorem Hom.alg_hom_eq_lem_156 {N : AuxStruct26.{u} R} (φ : M.Hom N) : ∃ ψ : M.subalgebraDef_25 →ₐ[R] N.subalgebraDef_25,
    (∀ f, φ.app _ (aux_sym_38 f) = aux_sym_38 (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.linearMapDef_4 f) = (φ.app ι A).linearMapDef_4 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.linearMapComapDef_2 f) = (φ.app ι A).linearMapComapDef_2 (ψ f) := by
  choose g hg using fun f : M.subalgebraDef_25 => (aux_lem_1678 f).aux_sym_387 φ
  let ψ : M.subalgebraDef_25 → N.subalgebraDef_25 := fun f => ⟨g f, iff_of_linear_map_lem_2.2 ⟨_, hg f⟩⟩
  have spec : ∀ {f : M.subalgebraDef_25} {f' : N.subalgebraDef_25} {Γ}, AuxNs6161.AuxNs1349 Γ f.1 → AuxNs6161.AuxNs1349 (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).aux_eq_lem_20 ((aux_lem_1678 _).aux_eq_lem_120 hΓ ▸ h))
  have scalar : ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (AuxNs6161.alg_hom_lem_194 r) (AuxNs6161.aux_eq_lem_16272 φ r ▸ AuxNs6161.alg_hom_lem_194 r)
  have h_step_31331 : ∀ f, φ.app _ (aux_sym_38 f) = aux_sym_38 (ψ f) := fun f => (hg f).aux_eq_lem_120 (aux_lem_1678 (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((aux_lem_1678 f).mul (aux_lem_1678 f'))
              (AuxNs6161.aux_eq_lem_15173 φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((aux_lem_1678 f).add (aux_lem_1678 f'))
              (AuxNs6161.aux_eq_lem_15143 φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, h_step_31331, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [aux_eq_lem_8183, aux_eq_lem_8183, AuxNs6161.aux_eq_lem_14983, AuxNs6161.aux_eq_lem_4569, h_step_31331]
    rfl
  · rw [aux_eq_lem_4261, aux_eq_lem_4261, AuxNs6161.aux_eq_lem_10687, AuxNs6161.aux_eq_lem_4569, h_step_31331]
    rfl
end AuxStruct26

end aux_sym_4249
