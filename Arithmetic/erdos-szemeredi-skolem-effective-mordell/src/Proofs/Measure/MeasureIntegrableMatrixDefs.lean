module

public import Proofs.General.AuxModule49
import Proofs.Matrix.MatrixTendstoNhdsMem2
import Proofs.Matrix.MatrixSubmoduleFilterEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

namespace aux_sym_223

structure AuxStruct247 (T : aux_sym_223) (Γ : Type) [Group Γ] where
  app : Γ → ∀ {ι : Type} [Fintype ι], T.Sub ι → T.Sub ι
  mem : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, app g S ∈ T.C ι
  one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, app 1 S = S
  mul : ∀ g h {ι} [Fintype ι], ∀ S ∈ T.C ι, app (g * h) S = app g (app h S)
  rel : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, T.rel (app g S) (app g S') = T.rel S S'
  o : ∀ g ι [Fintype ι], app g (T.o.pow ι) = T.o.pow ι
  sup : ∀ g {ι} [Fintype ι], ∀ S ∈ T.C ι, ∀ S' ∈ T.C ι, app g (S ⊔ S') = app g S ⊔ app g S'
  map : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, app g (S.map t) = (app g S).map t
  aux_sym_1331 : ∀ g {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S ⊓ B.aux_sym_254 t) = app g S ⊓ (app g B).aux_sym_254 t
  aux_sym_6126 : ∀ g {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, ∀ B ∈ T.C κ,
    app g (S.aux_sym_6126 B) = (app g S).aux_sym_6126 (app g B)
  aux_sym_9569 : ∀ g t {ι} [Fintype ι], ∀ S ∈ T.C ι, app g (T.aux_sym_9569 t S) = T.aux_sym_9569 t (app g S)

namespace AuxStruct247
variable {T : aux_sym_223} {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem aux_eq_lem_111 (g : Γ) (hS : S ∈ T.C ι) : a.app g⁻¹ (a.app g S) = S := by
  rw [← a.mul _ _ S hS, inv_mul_cancel, a.one S hS]
theorem aux_eq_lem_249 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul _ _ S hS, mul_inv_cancel, a.one S hS]
theorem aux_sym_85 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' :=
  ⟨fun h => T.strict (a.rel g S hS S' hS' ▸ T.aux_sym_7315 h),
    fun h => T.strict ((a.rel g S hS S' hS').trans (T.aux_sym_7315 h))⟩
theorem aux_decl_208 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  classical
  simpa only [AuxStruct26.Sub.aux_lem_27450] using a.aux_sym_1331 g 1 S hS S' hS'
theorem aux_decl_417 (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  simpa only [AuxStruct26.Sub.matrix_eq_lem_244] using a.map g (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι)
theorem aux_eq_lem_2441 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ aux_mem_lem_2553 S hS, a.o]
theorem aux_eq_lem_13498 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ aux_mem_lem_2553, a.o]
theorem aux_mem_lem_2427 (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.fld_1412 ι hS
  rw [aux_iff_lem_990 (a.mem g S hC), a.aux_eq_lem_2441 g hC]
  exact (T.fin S hS).2
theorem aux_sym_10069 (g : Γ) (hS : S ∈ T.L ι) : T.toAuxStruct262.aux_sym_10069 (a.app g S) = T.toAuxStruct262.aux_sym_10069 S := by
  rw [AuxStruct262.aux_sym_10069, AuxStruct262.aux_sym_10069, a.aux_eq_lem_2441 g (T.fld_1412 ι hS), a.aux_eq_lem_13498 g (T.fld_1412 ι hS)]
theorem aux_eq_lem_2090 (g : Γ) (t : ℝ) : a.app g (T.aux_sym_9569 t (T.o.pow ι)) = T.aux_sym_9569 t (T.o.pow ι) := by rw [a.aux_sym_9569 g t _ aux_mem_lem_2553, a.o]
theorem aux_lem_276 (g : Γ) (h : T.AuxNs94 S) : T.AuxNs94 (a.app g S) ∧ T.aux_sym_332 (a.app g S) = T.aux_sym_332 S := by
  refine ⟨⟨a.mem g S h.1, ?_, fun t ht => ?_⟩, ?_⟩
  · rw [← a.o g ι]
    exact (a.aux_sym_85 g h.1 aux_mem_lem_2553).2 h.2.1
  · rw [← a.aux_eq_lem_2090 g t, ← a.aux_decl_208 g h.1 (T.aux_sym_7336 t _ aux_mem_lem_2553), h.2.2 t ht, a.aux_sym_9569 g t S h.1]
  · rw [aux_sym_332, aux_sym_332, ← a.rel g S h.1 _ (T.aux_sym_7336 1 _ aux_mem_lem_2553), a.aux_eq_lem_2090]
private theorem aux_le_lem_650 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.aux_decl_279 (a.app g S) ≤ a.app g (T.aux_decl_279 S) :=
  let ⟨p, le, _⟩ := tendsto_nhds_le_lem_5 hS ho
  aux_lem_10835 (a.mem g S hS) (a.aux_lem_276 g p).1 ((a.aux_sym_85 g hS p.1).2 le)
theorem aux_decl_279 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.aux_decl_279 S) = T.aux_decl_279 (a.app g S) := by
  have ho' : a.app g S ≤ T.o.pow ι := a.o g ι ▸ (a.aux_sym_85 g hS aux_mem_lem_2553).2 ho
  have mem := (tendsto_nhds_le_lem_5 (a.mem g S hS) ho').1.1
  have back := a.aux_le_lem_650 g⁻¹ (a.mem g S hS) ho'
  rw [a.aux_eq_lem_111 g hS, ← a.aux_sym_85 g (tendsto_nhds_le_lem_5 hS ho).1.1 (a.mem _ _ mem), a.aux_eq_lem_249 g mem] at back
  exact le_antisymm back (a.aux_le_lem_650 g hS ho)
theorem aux_lem_1380 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.AuxNs4482 s S) :
    T.AuxNs4482 (a.app g '' s) (a.app g S) := by
  refine ⟨a.mem g S h.1, Set.forall_mem_image.2 fun A hA => (a.aux_sym_85 g h.1 (hs A hA)).2 (h.2.1 A hA),
    fun B hB low => ?_⟩
  have hB' := a.mem g⁻¹ B hB
  rw [← a.aux_eq_lem_249 g hB, a.aux_sym_85 g hB' h.1]
  refine h.2.2 _ hB' fun A hA => (a.aux_sym_85 g hB' (hs A hA)).1 ?_
  rw [a.aux_eq_lem_249 g hB]
  exact low _ ⟨A, hA, rfl⟩

def aux_decl_840 (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.aux_mem_lem_2427 g A.2⟩
theorem aux_eq_lem_8352 (g : Γ) (A B : T.L Unit) : a.aux_decl_840 g (A ⊓ B) = a.aux_decl_840 g A ⊓ a.aux_decl_840 g B :=
  Subtype.ext (a.aux_decl_208 g (T.fld_1412 _ A.2) (T.fld_1412 _ B.2))
theorem aux_eq_lem_11708 (g : Γ) (A : T.L Unit) : val (a.aux_decl_840 g A) = val A := a.aux_sym_10069 g A.2
theorem aux_eq_lem_11717 (g : Γ) (s : ℝ) (A : T.L Unit) : a.aux_decl_840 g (AuxNs3889.shift s A) = AuxNs3889.shift s (a.aux_decl_840 g A) := by
  have e : ∀ B : T.L Unit, (AuxNs3889.shift s B).1 = T.aux_sym_9569 (-s) B.1 := fun B => by rw [T.fld_178, neg_neg]; rfl
  exact Subtype.ext ((congrArg (a.app g) (e A)).trans ((a.aux_sym_9569 g _ _ (T.fld_1412 _ A.2)).trans (e (a.aux_decl_840 g A)).symm))
theorem aux_eq_lem_7144 (g : Γ) : a.aux_decl_840 g AuxNs3889.base = AuxNs3889.base := Subtype.ext (a.o g Unit)
theorem aux_le_lem_10219 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.aux_decl_840 g n.pt ≤ AuxNs3889.shift s (a.aux_decl_840 g n.pt) :=
  (AuxNs423.auxDef_64 _ (a.aux_eq_lem_8352 g) (a.aux_eq_lem_11708 g) (a.aux_eq_lem_11717 g) (a.aux_eq_lem_7144 g) n).chain s hs
theorem integrable_lem_100 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => AuxStruct315.rel (a.aux_decl_840 g n.pt) (AuxNs3889.shift r AuxNs3889.base)) (Set.Ioi 0) :=
  (AuxNs423.auxDef_64 _ (a.aux_eq_lem_8352 g) (a.aux_eq_lem_11708 g) (a.aux_eq_lem_11717 g) (a.aux_eq_lem_7144 g) n).aux_sym_4056
theorem integrable_lem_23 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => AuxStruct315.rel AuxNs3889.base (AuxNs3889.shift r (a.aux_decl_840 g n.pt))) (Set.Ioi 0) :=
  (AuxNs423.auxDef_64 _ (a.aux_eq_lem_8352 g) (a.aux_eq_lem_11708 g) (a.aux_eq_lem_11717 g) (a.aux_eq_lem_7144 g) n).aux_sym_2722
def aux_decl_812 (g : Γ) (n : T.X) : T.X := ⟨a.aux_decl_840 g n.pt, a.aux_le_lem_10219 g n, a.integrable_lem_100 g n, a.integrable_lem_23 g n⟩
theorem aux_eq_lem_14918 (n : T.X) : a.aux_decl_812 1 n = n := AuxNs423.ext (Subtype.ext (a.one _ (T.fld_1412 _ n.pt.2)))
theorem aux_eq_lem_12260 (g h : Γ) (n : T.X) : a.aux_decl_812 (g * h) n = a.aux_decl_812 g (a.aux_decl_812 h n) :=
  AuxNs423.ext (Subtype.ext (a.mul g h _ (T.fld_1412 _ n.pt.2)))
theorem aux_lem_24831 (g : Γ) : Isometry (a.aux_decl_812 g) :=
  AuxNs423.aux_lem_9229 _ (a.aux_eq_lem_8352 g) (a.aux_eq_lem_11708 g) (a.aux_eq_lem_11717 g) (a.aux_eq_lem_7144 g)
theorem aux_eq_lem_13819 (g : Γ) : a.aux_decl_812 g AuxNs423.o = AuxNs423.o := AuxNs423.ext (a.aux_eq_lem_7144 g)
def auxDef_183 : MulAction Γ T.X where
  smul := a.aux_decl_812
  one_smul := a.aux_eq_lem_14918
  mul_smul := a.aux_eq_lem_12260
theorem aux_eq_lem_8117 : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.aux_decl_812 g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.aux_decl_812 g
      invFun := a.aux_decl_812 g⁻¹
      left_inv := fun n => by rw [← aux_eq_lem_12260, inv_mul_cancel, aux_eq_lem_14918]
      right_inv := fun n => by rw [← aux_eq_lem_12260, mul_inv_cancel, aux_eq_lem_14918]
      isometry_toFun := a.aux_lem_24831 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.aux_eq_lem_12260 g h), fun _ _ => rfl⟩
end AuxStruct247

theorem aux_lem_23046 (T : aux_sym_223) {A : Type} (U : A → T.Sub Unit) (gen : T.toAuxStruct262.AuxStruct27 U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (aux_sym_10069 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), AuxNs3403 v →
      T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => U (ψ g (α i))) = T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.aux_sym_9569 t (U α) ∧ ∀ g, U (ψ g α') = T.aux_sym_9569 t (U (ψ g α))) :
    ∃ a : T.AuxStruct247 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, MatrixTendstoNs2.AuxNs393 U (U ∘ ψ g) := fun g =>
    { gen := gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        simpa only [ENNReal.coe_one, one_mul] using (aux_sym_8988.aux_eq_lem_13753 T.toAuxStruct262 T.toAuxStruct262 U (U ∘ ψ g) gen.1
          (fun α => gen.1 _) 1 (fun v α aux_sym_6589 => by rw [NNReal.coe_one, one_mul]; exact aux_sym_10069 g v α aux_sym_6589) e e').2
      base := base.imp fun _ h => ⟨h.1, h.2 g⟩
      shift := fun t α => (shift t α).imp fun _ h => ⟨h.1, h.2 g⟩ }
  have h_step_3587 : ∀ {ι : Type} [Fintype ι] {S : T.Sub ι}, S ∈ T.C ι → MatrixTendstoNs2.AuxNs504 U (U ∘ ψ 1) S S := fun hS => by
    rw [show U ∘ ψ 1 = U from funext one]
    exact .aux_sym_169 gen hS
  have h_step_40930 : ∀ g h {ι : Type} [Fintype ι] {S S' S'' : T.Sub ι}, MatrixTendstoNs2.AuxNs504 U (U ∘ ψ h) S S' →
      MatrixTendstoNs2.AuxNs504 U (U ∘ ψ g) S' S'' → MatrixTendstoNs2.AuxNs504 U (U ∘ ψ (g * h)) S S'' := fun g h _ _ _ _ _ h₁ h₂ => by
    rw [show U ∘ ψ (g * h) = (U ∘ ψ g) ∘ ψ h from funext (mul g h)]
    exact (c g).aux_lem_1479 h₁ h₂
  have aux_sym_1139 : ∀ g {ι : Type} [Fintype ι], ∀ S' ∈ T.C ι, ∃ S, MatrixTendstoNs2.AuxNs504 U (U ∘ ψ g) S S' := fun g _ _ S' hS' => by
    have h₁ := (c g⁻¹).aux_lem_3112 hS'
    have h₂ := (c g).aux_lem_3112 h₁.right
    have h := h_step_40930 g g⁻¹ h₁ h₂
    rw [mul_inv_cancel] at h
    exact ⟨_, (c 1).aux_lem_392 h (h_step_3587 hS') ▸ h₂⟩
  exact ⟨{
    app := fun g => (c g).aux_sym_387
    mem := fun g _ _ _ hS => ((c g).aux_lem_3112 hS).right
    one := fun _ hS => (c 1).aux_eq_lem_245 (h_step_3587 hS)
    mul := fun g h _ _ _ hS =>
      (c _).aux_eq_lem_245 (h_step_40930 g h ((c h).aux_lem_3112 hS) ((c g).aux_lem_3112 ((c h).aux_lem_3112 hS).right))
    rel := fun g _ _ _ hS _ hS' => (c g).aux_lem_343 ((c g).aux_lem_3112 hS) ((c g).aux_lem_3112 hS')
    o := fun g _ _ => (c g).aux_eq_lem_245 (c g).aux_lem_8472
    sup := fun g _ _ _ hS _ hS' => (c g).aux_eq_lem_245 (((c g).aux_lem_3112 hS).aux_decl_213 ((c g).aux_lem_3112 hS'))
    map := fun g _ _ _ _ t _ hS => (c g).aux_eq_lem_245 ((c g).of_matrix_lem_386 t ((c g).aux_lem_3112 hS))
    aux_sym_1331 := fun g _ _ _ _ t _ hS _ hB =>
      (c g).aux_eq_lem_245 ((c g).of_matrix_lem_293 (aux_sym_1139 g) t ((c g).aux_lem_3112 hS) ((c g).aux_lem_3112 hB))
    aux_sym_6126 := fun g _ _ _ _ _ hS _ hB => (c g).aux_eq_lem_245 (((c g).aux_lem_3112 hS).aux_sym_6126 ((c g).aux_lem_3112 hB))
    aux_sym_9569 := fun g t _ _ _ hS => (c g).aux_eq_lem_245 ((c g).aux_lem_32913 t ((c g).aux_lem_3112 hS)) },
    fun g α => (c g).aux_eq_lem_245 ((c g).aux_lem_20395 α)⟩
end aux_sym_223

end aux_sym_4249
