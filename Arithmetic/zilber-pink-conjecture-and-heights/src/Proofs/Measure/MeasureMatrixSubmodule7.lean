module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2
import Proofs.Matrix.MatrixSubmoduleLinearMap41
import Proofs.Matrix.MatrixSubmoduleLinearMap53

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
theorem AuxNs4933.mul {f g : Module.End R M.W} (hf : M.AuxNs4933 f) (hg : M.AuxNs4933 g) : M.AuxNs4933 (f * g) :=
  (iff_of_linear_map_lem_2.1 hf).elim fun _ hΓ => (iff_of_linear_map_lem_2.1 hg).elim fun _ hΔ => iff_of_linear_map_lem_2.2 ⟨_, hΓ.mul hΔ⟩
theorem AuxNs4933.add {f g : Module.End R M.W} (hf : M.AuxNs4933 f) (hg : M.AuxNs4933 g) : M.AuxNs4933 (f + g) :=
  (iff_of_linear_map_lem_2.1 hf).elim fun _ hΓ => (iff_of_linear_map_lem_2.1 hg).elim fun _ hΔ => iff_of_linear_map_lem_2.2 ⟨_, hΓ.add hΔ⟩
theorem alg_hom_lem_143 (r : R) : M.AuxNs4933 (algebraMap R (Module.End R M.W) r) :=
  iff_of_linear_map_lem_2.2 ⟨_, AuxNs6161.alg_hom_lem_194 (M := M) r⟩
def subalgebraDef_25 (M : AuxStruct26.{u} R) : Subalgebra R (Module.End R M.W) where
  carrier := {f | M.AuxNs4933 f}
  mul_mem' := AuxNs4933.mul
  add_mem' := AuxNs4933.add
  algebraMap_mem' := alg_hom_lem_143
def aux_sym_38 (f : M.subalgebraDef_25) : M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
theorem aux_iff_lem_50 {f : M.subalgebraDef_25} {x} : x ∈ (aux_sym_38 f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) :=
  f.2.choose_spec.2 x
private theorem aux_lem_1678 (f : M.subalgebraDef_25) : AuxNs6161.AuxNs1349 (aux_sym_38 f) f.1 :=
  fun _ => aux_iff_lem_50
theorem linear_map_mem_lem_8 (f : M.subalgebraDef_25) (A : M.Sub ι) : A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  AuxNs6161.aux_eq_lem_4283 (aux_lem_1678 f).aux_iff_lem_1924 A ▸ (AuxNs6161.auxDef_12018 _ A).2
def Sub.linearMapDef_4 (f : M.subalgebraDef_25) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.map (LinearMap.compLeft f.1 ι), linear_map_mem_lem_8 f A⟩
theorem linear_map_comap_mem_lem (f : M.subalgebraDef_25) (A : M.Sub ι) :
    A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι :=
  AuxNs6161.comap_eq_lem_17 (aux_lem_1678 f).aux_iff_lem_1924 A ▸ (AuxNs6161.auxDef_11524 _ A).2
def Sub.linearMapComapDef_2 (f : M.subalgebraDef_25) (A : M.Sub ι) : M.Sub ι :=
  ⟨A.1.comap (LinearMap.compLeft f.1 ι), linear_map_comap_mem_lem f A⟩
theorem Sub.aux_iff_lem_152 {f : M.subalgebraDef_25} {A : M.Sub ι} {y} :
    y ∈ (A.linearMapDef_4 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
theorem Sub.aux_iff_lem_262 {f : M.subalgebraDef_25} {A : M.Sub ι} {x} :
    x ∈ (A.linearMapComapDef_2 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
theorem Sub.aux_lem_23800 (f : M.subalgebraDef_25) : GaloisConnection (Sub.linearMapDef_4 (ι := ι) f) (Sub.linearMapComapDef_2 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem Sub.aux_eq_lem_2636 (f g : M.subalgebraDef_25) (A : M.Sub ι) :
    A.linearMapDef_4 (f * g) = (A.linearMapDef_4 g).linearMapDef_4 f :=
  Subtype.ext (Submodule.map_comp (LinearMap.compLeft g.1 ι) (LinearMap.compLeft f.1 ι) A.1)
theorem Sub.aux_eq_lem_13938 (A : M.Sub ι) : A.linearMapDef_4 1 = A :=
  Subtype.ext (Submodule.map_id A.1)
theorem Sub.aux_sym_7480 (A : M.Sub ι) : A.linearMapDef_4 0 = ⊥ :=
  Subtype.ext (Submodule.map_zero A.1)
theorem Sub.aux_le_lem_6401 (f g : M.subalgebraDef_25) (A : M.Sub ι) :
    A.linearMapDef_4 (f + g) ≤ A.linearMapDef_4 f ⊔ A.linearMapDef_4 g := by
  rw [Sub.aux_iff_lem_16, Sub.aux_eq_lem_241]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.add_mem_sup (s := LinearMap.compLeft f.1 ι x) (t := LinearMap.compLeft g.1 ι x)
    ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
private theorem eq_of_matrix_lem_846 (f : M.subalgebraDef_25) (t : Matrix κ ι R) (x : ι → M.W) :
    aux_sym_47 M.W t (fun i => f.1 (x i)) = fun k => f.1 (aux_sym_47 M.W t x k) := by
  funext k
  simp only [aux_sym_9294, map_sum, map_smul]
theorem Sub.eq_of_matrix_lem_313 (f : M.subalgebraDef_25) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).linearMapDef_4 f = (A.linearMapDef_4 f).map t := by
  refine Subtype.ext ?_
  simp only [Sub.linearMapDef_4, Sub.map, ← Submodule.map_comp]
  exact congrArg (Submodule.map · A.1) (LinearMap.ext fun x => (eq_of_matrix_lem_846 f t x).symm)
theorem Sub.aux_eq_lem_6720 (f : M.subalgebraDef_25) (U : M.Sub Unit) :
    (U.pow ι).linearMapDef_4 f = (U.linearMapDef_4 f).pow ι := by
  ext y
  simp only [Sub.aux_iff_lem_152, Sub.aux_lem_614]
  refine ⟨fun ⟨x, hx, h⟩ i => ⟨fun _ => x i, hx i, by subst h; rfl⟩, fun h => ?_⟩
  choose u hu e using h
  exact ⟨fun i => u i (), hu, funext fun i => congrFun (e i) ()⟩
def matrixLinearMapSumDef_5 (t : Matrix κ ι M.subalgebraDef_25) : (ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
theorem sum_eq_of_matrix_lem_36 (t : Matrix κ ι M.subalgebraDef_25) (x : ι → M.W) (k : κ) :
    matrixLinearMapSumDef_5 t x k = ∑ i, (t k i).1 (x i) := by
  simp [matrixLinearMapSumDef_5, LinearMap.sum_apply]
theorem iff_of_matrix_lem_16 (t : Matrix κ ι M.subalgebraDef_25) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = matrixLinearMapSumDef_5 t fun i => x (.inl i) :=
  ⟨_, (AuxNs6161.matrixFinsetDef_6 fun k i => aux_sym_38 (t k i)).2, fun x => by
    simp only [AuxNs6161.sum_iff_of_linear_map_lem fun k i => aux_lem_1678 (t k i), funext_iff, sum_eq_of_matrix_lem_36]⟩
theorem mem_of_matrix_lem_9 (t : Matrix κ ι M.subalgebraDef_25) (A : M.Sub ι) : A.1.map (matrixLinearMapSumDef_5 t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, h⟩ := iff_of_matrix_lem_16 t
  exact AuxNs6161.aux_eq_lem_4283 (G := ⟨Γ, hΓ⟩) h A ▸ (AuxNs6161.auxDef_12018 _ A).2
theorem comap_mem_of_matrix_lem (t : Matrix κ ι M.subalgebraDef_25) (B : M.Sub κ) :
    B.1.comap (matrixLinearMapSumDef_5 t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, h⟩ := iff_of_matrix_lem_16 t
  exact AuxNs6161.comap_eq_lem_17 (G := ⟨Γ, hΓ⟩) h B ▸ (AuxNs6161.auxDef_11524 _ B).2
def Sub.matrixDef_198 (t : Matrix κ ι M.subalgebraDef_25) (A : M.Sub ι) : M.Sub κ :=
  ⟨A.1.map (matrixLinearMapSumDef_5 t), mem_of_matrix_lem_9 t A⟩
def Sub.matrixComapDef (t : Matrix κ ι M.subalgebraDef_25) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (matrixLinearMapSumDef_5 t), comap_mem_of_matrix_lem t B⟩
theorem aux_eq_lem_443 {A B : M.Sub Unit} (h : IsCompl A B) :
    ∃ e : M.subalgebraDef_25, e * e = e ∧ Sub.linearMapDef_4 e ⊤ = A ∧ Sub.linearMapDef_4 (1 - e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := AuxNs6161.aux_lem_13187 h
  have hA : ∀ w, (fun _ : Unit => e w) ∈ A.1 := fun w => ((he w _).1 rfl).1
  have aux_sym_8221 : ∀ a, (fun _ : Unit => a) ∈ A.1 → e a = a := fun a ha =>
    ((he a a).2 ⟨ha, by rw [sub_self]; exact B.1.zero_mem⟩).symm
  refine ⟨⟨e, iff_of_linear_map_lem_2.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => aux_sym_8221 _ (hA w)), ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ hA (y ()), fun hx => ⟨x, by simp, funext fun i => aux_sym_8221 _ hx⟩⟩
  · ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ ((he (y ()) _).1 rfl).2, fun hx => ⟨x, by simp, funext fun i =>
      sub_eq_self.2 ((he _ 0).2 ⟨A.1.zero_mem, by rw [sub_zero]; exact hx⟩).symm⟩⟩
private theorem aux_eq_lem_2423 {e : M.subalgebraDef_25} (he : e * e = e) (w : M.W) : e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
private theorem aux_lem_425 {g : M.subalgebraDef_25} {w : M.W} :
    (fun _ : Unit => w) ∈ (Sub.linearMapDef_4 g (⊤ : M.Sub Unit)).1 ↔ ∃ u, g.1 u = w :=
  ⟨fun ⟨x, _, hx⟩ => ⟨x (), congrFun hx ()⟩,
    fun ⟨u, hu⟩ => ⟨fun _ => u, by simp, funext fun _ => hu⟩⟩
theorem aux_eq_lem_5428 {e e' : M.subalgebraDef_25} (he : e * e = e) (aux_sym_7719 : e' * e' = e')
    (h₁ : Sub.linearMapDef_4 e (⊤ : M.Sub Unit) = Sub.linearMapDef_4 e' ⊤)
    (h₂ : Sub.linearMapDef_4 (1 - e) (⊤ : M.Sub Unit) = Sub.linearMapDef_4 (1 - e') ⊤) : e = e' := by
  have k : ∀ {g g' : M.subalgebraDef_25}, g' * g' = g' → Sub.linearMapDef_4 g (⊤ : M.Sub Unit) = Sub.linearMapDef_4 g' ⊤ →
      g' * g = g := fun {g g'} hg' h => Subtype.ext <| LinearMap.ext fun w => by
    obtain ⟨u, hu⟩ := aux_lem_425.1 (h ▸ (aux_lem_425 (g := g)).2 ⟨w, rfl⟩)
    show g'.1 (g.1 w) = g.1 w
    rw [← hu, aux_eq_lem_2423 hg']
  have h₃ := k (IsIdempotentElem.one_sub aux_sym_7719) h₂
  simpa [mul_sub, sub_mul, k aux_sym_7719 h₁] using h₃.symm
theorem aux_iff_lem_872 {e : M.subalgebraDef_25} (he : e * e = e) (S : M.Sub ι) :
    S.linearMapDef_4 e ≤ S ↔ S = S ⊓ Sub.linearMapDef_4 e ⊤ ⊔ S ⊓ Sub.linearMapDef_4 (1 - e) ⊤ := by
  refine ⟨fun hS => ?_, fun hS => Sub.aux_iff_lem_16.2 ?_⟩
  · refine le_antisymm (Sub.aux_iff_lem_16.2 fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex : LinearMap.compLeft e.1 ι x ∈ S.1 := Sub.aux_iff_lem_16.1 hS ⟨x, hx, rfl⟩
    rw [Sub.aux_eq_lem_241, show x = LinearMap.compLeft e.1 ι x + (x - LinearMap.compLeft e.1 ι x) by abel]
    exact Submodule.add_mem_sup ⟨hex, x, by simp, rfl⟩ ⟨S.1.sub_mem hx hex, x, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hS, Sub.aux_eq_lem_241] at hx
    obtain ⟨_, ⟨haS, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    refine (congrArg (· ∈ S.1) (funext fun i => ?_ : _ = LinearMap.compLeft e.1 ι y)).mpr haS
    simp [aux_eq_lem_2423 he]
private theorem Sub.aux_eq_lem_14872 (f : M.subalgebraDef_25ˣ) (A : M.Sub ι) :
    A.linearMapDef_4 f.1 = A.linearMapComapDef_2 f⁻¹.1 := by
  refine le_antisymm ((Sub.aux_lem_23800 _).le_iff_le.1 ?_) ?_
  · rw [← Sub.aux_eq_lem_2636, Units.inv_mul, Sub.aux_eq_lem_13938]
  · have h := (Sub.aux_lem_23800 f.1).monotone_l ((Sub.aux_lem_23800 (f⁻¹).1).l_u_le A)
    rwa [← Sub.aux_eq_lem_2636, Units.mul_inv, Sub.aux_eq_lem_13938] at h
theorem aux_eq_lem_6104 (f : M.subalgebraDef_25ˣ) :
    ∃ φ : M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.linearMapDef_4 f.1 :=
  ⟨{ app := fun ι _ =>
      { toFun := fun A => A.linearMapDef_4 f.1
        map_sup' := fun A B => (Sub.aux_lem_23800 f.1).l_sup
        map_inf' := fun A B => by simpa only [Sub.aux_eq_lem_14872] using (Sub.aux_lem_23800 (f⁻¹).1).u_inf
        map_top' := by simpa only [Sub.aux_eq_lem_14872] using (Sub.aux_lem_23800 (f⁻¹).1).u_top
        map_bot' := (Sub.aux_lem_23800 f.1).l_bot }
     aux_sym_2216 := fun t A => Sub.eq_of_matrix_lem_313 f.1 t A
     matrix_fld_24 := fun t B => by
       show (B.aux_sym_254 t).linearMapDef_4 f.1 = (B.linearMapDef_4 f.1).aux_sym_254 t
       ext x
       simp only [Sub.aux_eq_lem_14872, Sub.aux_iff_lem_262, Sub.iff_of_matrix_lem, eq_of_matrix_lem_846] },
    fun _ _ _ => rfl⟩
private theorem aux_eq_lem_8183 (f : M.subalgebraDef_25) (A : M.Sub ι) :
    A.linearMapDef_4 f = AuxNs6161.auxDef_12018 (AuxNs6161.finsetDef_260 ι (aux_sym_38 f)) A :=
  Subtype.ext (AuxNs6161.aux_eq_lem_4283 (aux_lem_1678 f).aux_iff_lem_1924 A).symm
private theorem aux_eq_lem_4261 (f : M.subalgebraDef_25) (A : M.Sub ι) :
    A.linearMapComapDef_2 f = AuxNs6161.auxDef_11524 (AuxNs6161.finsetDef_260 ι (aux_sym_38 f)) A :=
  Subtype.ext (AuxNs6161.comap_eq_lem_17 (aux_lem_1678 f).aux_iff_lem_1924 A).symm
theorem Hom.alg_hom_eq_lem_156 {N : AuxStruct26.{u} R} (φ : M.Hom N) : ∃ ψ : M.subalgebraDef_25 →ₐ[R] N.subalgebraDef_25,
    (∀ f, φ.app _ (aux_sym_38 f) = aux_sym_38 (ψ f)) ∧
    (∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.linearMapDef_4 f) = (φ.app ι A).linearMapDef_4 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A : M.Sub ι), φ.app ι (A.linearMapComapDef_2 f) = (φ.app ι A).linearMapComapDef_2 (ψ f) := by
  have ex : ∀ f : M.subalgebraDef_25, ∃ g : N.subalgebraDef_25, AuxNs6161.AuxNs1349 (φ.app _ (aux_sym_38 f)) g.1 :=
    fun f => let ⟨g, hg⟩ := (aux_lem_1678 f).aux_sym_387 φ; ⟨⟨g, iff_of_linear_map_lem_2.2 ⟨_, hg⟩⟩, hg⟩
  choose ψ hψ using ex
  have key : ∀ f g {Γ}, AuxNs6161.AuxNs1349 Γ (f : M.subalgebraDef_25).1 →
      AuxNs6161.AuxNs1349 (φ.app _ Γ) (g : N.subalgebraDef_25).1 → ψ f = g := fun f g _ h hg =>
    Subtype.ext ((hψ f).aux_eq_lem_20 ((aux_lem_1678 f).aux_eq_lem_120 h ▸ hg))
  have hcomm : ∀ r, ψ (algebraMap R M.subalgebraDef_25 r) = algebraMap R N.subalgebraDef_25 r := fun r =>
    key _ _ (AuxNs6161.alg_hom_lem_194 r)
      (AuxNs6161.aux_eq_lem_16272 φ r ▸ AuxNs6161.alg_hom_lem_194 r)
  have hg : ∀ f, φ.app _ (aux_sym_38 f) = aux_sym_38 (ψ f) := fun f => (hψ f).aux_eq_lem_120 (aux_lem_1678 (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using hcomm 1
            map_mul' f g := key _ _ ((aux_lem_1678 f).mul (aux_lem_1678 g))
              (AuxNs6161.aux_eq_lem_15173 φ _ _ ▸ (hψ f).mul (hψ g))
            map_zero' := by simpa using hcomm 0
            map_add' f g := key _ _ ((aux_lem_1678 f).add (aux_lem_1678 g))
              (AuxNs6161.aux_eq_lem_15143 φ _ _ ▸ (hψ f).add (hψ g))
            commutes' := hcomm }, hg, fun f ι _ A => ?_, fun f ι _ A => ?_⟩ <;>
  simp only [aux_eq_lem_8183, aux_eq_lem_4261, AuxNs6161.aux_eq_lem_14983, AuxNs6161.aux_eq_lem_10687,
    AuxNs6161.aux_eq_lem_4569, hg] <;> rfl
end AuxStruct26

end aux_sym_4249
