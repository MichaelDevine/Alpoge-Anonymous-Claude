module
public import Proofs.General.AuxModule49
import Proofs.Matrix.MatrixTendstoNhdsMem3
import Proofs.Matrix.MatrixSubmoduleFilterEq3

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
  rw [← a.mul g⁻¹ g S hS, inv_mul_cancel, a.one S hS]
theorem aux_eq_lem_249 (g : Γ) (hS : S ∈ T.C ι) : a.app g (a.app g⁻¹ S) = S := by
  rw [← a.mul g g⁻¹ S hS, mul_inv_cancel, a.one S hS]
theorem aux_sym_85 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g S ≤ a.app g S' ↔ S ≤ S' := by
  constructor <;> intro h <;> apply T.strict
  · rw [← a.rel g S hS S' hS']; exact T.aux_sym_7315 h
  · rw [a.rel g S hS S' hS']; exact T.aux_sym_7315 h
private theorem aux_iff_lem_572 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    S ≤ a.app g S' ↔ a.app g⁻¹ S ≤ S' := by
  rw [← a.aux_sym_85 g (a.mem _ _ hS) hS', a.aux_eq_lem_249 g hS]
theorem aux_decl_208 (g : Γ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : a.app g (S ⊓ S') = a.app g S ⊓ a.app g S' := by
  have hI := (T.C ι).inf_mem hS hS'
  have aux_sym_5952 := (T.C ι).inf_mem (a.mem g S hS) (a.mem g S' hS')
  refine le_antisymm (le_inf ((a.aux_sym_85 g hI hS).2 inf_le_left) ((a.aux_sym_85 g hI hS').2 inf_le_right)) ?_
  rw [a.aux_iff_lem_572 g aux_sym_5952 hI]
  exact le_inf ((a.aux_iff_lem_572 g aux_sym_5952 hS).1 inf_le_left) ((a.aux_iff_lem_572 g aux_sym_5952 hS').1 inf_le_right)
theorem aux_decl_417 (g : Γ) : a.app g (⊥ : T.Sub ι) = ⊥ := by
  have h := T.bot_mem' ι
  exact le_bot_iff.1 (((a.aux_sym_85 g h (a.mem _ _ h)).2 bot_le).trans_eq (a.aux_eq_lem_249 g h))
theorem aux_eq_lem_2441 (g : Γ) (hS : S ∈ T.C ι) : T.rel (T.o.pow ι) (a.app g S) = T.rel (T.o.pow ι) S := by
  rw [← a.rel g _ aux_mem_lem_2553 S hS, a.o]
theorem aux_eq_lem_13498 (g : Γ) (hS : S ∈ T.C ι) : T.rel (a.app g S) (T.o.pow ι) = T.rel S (T.o.pow ι) := by
  rw [← a.rel g S hS _ aux_mem_lem_2553, a.o]
theorem aux_mem_lem_2427 (g : Γ) (hS : S ∈ T.L ι) : a.app g S ∈ T.L ι := by
  have hC := T.fld_1412 ι hS
  rw [aux_iff_lem_990 (a.mem g S hC), a.aux_eq_lem_2441 g hC]
  exact (aux_iff_lem_990 hC).1 hS
theorem aux_sym_10069 (g : Γ) (hS : S ∈ T.L ι) : T.toAuxStruct262.aux_sym_10069 (a.app g S) = T.toAuxStruct262.aux_sym_10069 S := by
  rw [AuxStruct262.aux_sym_10069, AuxStruct262.aux_sym_10069, a.aux_eq_lem_2441 g (T.fld_1412 ι hS), a.aux_eq_lem_13498 g (T.fld_1412 ι hS)]
theorem aux_eq_lem_2090 (g : Γ) (t : ℝ) : a.app g (T.aux_sym_9569 t (T.o.pow ι)) = T.aux_sym_9569 t (T.o.pow ι) := by
  rw [a.aux_sym_9569 g t _ aux_mem_lem_2553, a.o]
theorem aux_lem_276 (g : Γ) (h : T.AuxNs94 S) : T.AuxNs94 (a.app g S) ∧ T.aux_sym_332 (a.app g S) = T.aux_sym_332 S := by
  obtain ⟨hS, ho, hw⟩ := h
  have hp : ∀ t, T.aux_sym_9569 t (T.o.pow ι) ∈ T.C ι := fun t => T.aux_sym_7336 t _ aux_mem_lem_2553
  refine ⟨⟨a.mem g S hS, ((a.aux_sym_85 g hS aux_mem_lem_2553).2 ho).trans (a.o g ι).le, fun t ht => ?_⟩, ?_⟩
  · rw [← a.aux_eq_lem_2090 g t, ← a.aux_decl_208 g hS (hp t), hw t ht, a.aux_sym_9569 g t S hS]
  · rw [aux_sym_223.aux_sym_332, aux_sym_223.aux_sym_332, ← a.rel g S hS _ (hp 1), a.aux_eq_lem_2090]
private theorem aux_le_lem_650 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : T.aux_decl_279 (a.app g S) ≤ a.app g (T.aux_decl_279 S) := by
  obtain ⟨hp, hle, -⟩ := tendsto_nhds_le_lem_5 hS ho
  exact aux_lem_10835 (a.mem g S hS) (a.aux_lem_276 g hp).1 ((a.aux_sym_85 g hS hp.1).2 hle)
theorem aux_decl_279 (g : Γ) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g (T.aux_decl_279 S) = T.aux_decl_279 (a.app g S) := by
  have hS' := a.mem g S hS
  have ho' : a.app g S ≤ T.o.pow ι := ((a.aux_sym_85 g hS aux_mem_lem_2553).2 ho).trans (a.o g ι).le
  have hp := (tendsto_nhds_le_lem_5 hS' ho').1.1
  have key := a.aux_le_lem_650 g⁻¹ hS' ho'
  rw [a.aux_eq_lem_111 g hS] at key
  refine le_antisymm ?_ (a.aux_le_lem_650 g hS ho)
  rw [← a.aux_eq_lem_249 g hp, a.aux_sym_85 g (tendsto_nhds_le_lem_5 hS ho).1.1 (a.mem _ _ hp)]
  exact key
theorem aux_lem_1380 (g : Γ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.AuxNs4482 s S) :
    T.AuxNs4482 (a.app g '' s) (a.app g S) := by
  obtain ⟨hS, low, h_step_50043⟩ := h
  refine ⟨a.mem g S hS, ?_, fun B hB hB' => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (a.aux_sym_85 g hS (hs A hA)).2 (low A hA)
  · rw [a.aux_iff_lem_572 g hB hS]
    exact h_step_50043 _ (a.mem _ _ hB) fun A hA => (a.aux_iff_lem_572 g hB (hs A hA)).1 (hB' _ ⟨A, hA, rfl⟩)

def aux_decl_840 (g : Γ) (A : T.L Unit) : T.L Unit := ⟨a.app g A.1, a.aux_mem_lem_2427 g A.2⟩
theorem aux_eq_lem_8352 (g : Γ) (A B : T.L Unit) : a.aux_decl_840 g (A ⊓ B) = a.aux_decl_840 g A ⊓ a.aux_decl_840 g B :=
  Subtype.ext (a.aux_decl_208 g (T.fld_1412 _ A.2) (T.fld_1412 _ B.2))
theorem aux_eq_lem_11708 (g : Γ) (A : T.L Unit) : val (a.aux_decl_840 g A) = val A := a.aux_sym_10069 g A.2
private theorem aux_eq_lem_526 (s : ℝ) (A : T.L Unit) : (AuxNs3889.shift s A).1 = T.aux_sym_9569 (-s) A.1 := by
  show (T.shift s Unit A).1 = _
  rw [T.fld_178, neg_neg]
theorem aux_eq_lem_11717 (g : Γ) (s : ℝ) (A : T.L Unit) : a.aux_decl_840 g (AuxNs3889.shift s A) = AuxNs3889.shift s (a.aux_decl_840 g A) := by
  apply Subtype.ext
  show a.app g (AuxNs3889.shift s A).1 = (AuxNs3889.shift s (a.aux_decl_840 g A)).1
  rw [aux_eq_lem_526, aux_eq_lem_526]
  exact a.aux_sym_9569 g _ _ (T.fld_1412 _ A.2)
theorem aux_eq_lem_7144 (g : Γ) : a.aux_decl_840 g AuxNs3889.base = AuxNs3889.base := Subtype.ext (a.o g Unit)
private theorem aux_eq_lem_6058 (g : Γ) (A B : T.L Unit) : AuxStruct315.rel (a.aux_decl_840 g A) (a.aux_decl_840 g B) = AuxStruct315.rel A B := by
  rw [AuxStruct315.rel, AuxStruct315.rel, ← a.aux_eq_lem_8352, a.aux_eq_lem_11708, a.aux_eq_lem_11708]
theorem aux_le_lem_10219 (g : Γ) (n : T.X) (s : ℝ) (hs : 0 ≤ s) :
    a.aux_decl_840 g n.pt ≤ AuxNs3889.shift s (a.aux_decl_840 g n.pt) := by
  rw [← a.aux_eq_lem_11717]
  exact (a.aux_sym_85 g (T.fld_1412 _ n.pt.2) (T.fld_1412 _ (AuxNs3889.shift s n.pt).2)).2 (n.chain s hs)
theorem integrable_lem_100 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => AuxStruct315.rel (a.aux_decl_840 g n.pt) (AuxNs3889.shift r AuxNs3889.base)) (Set.Ioi 0) := by
  refine n.aux_sym_4056.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.aux_eq_lem_6058 g n.pt, a.aux_eq_lem_11717, a.aux_eq_lem_7144]
theorem integrable_lem_23 (g : Γ) (n : T.X) : IntegrableOn
    (fun r => AuxStruct315.rel AuxNs3889.base (AuxNs3889.shift r (a.aux_decl_840 g n.pt))) (Set.Ioi 0) := by
  refine n.aux_sym_2722.congr_fun (fun r _ => ?_) measurableSet_Ioi
  dsimp only
  rw [← a.aux_eq_lem_6058 g AuxNs3889.base, a.aux_eq_lem_7144, a.aux_eq_lem_11717]
def aux_decl_812 (g : Γ) (n : T.X) : T.X := ⟨a.aux_decl_840 g n.pt, a.aux_le_lem_10219 g n, a.integrable_lem_100 g n, a.integrable_lem_23 g n⟩
theorem aux_eq_lem_14918 (n : T.X) : a.aux_decl_812 1 n = n := AuxNs423.ext (Subtype.ext (a.one _ (T.fld_1412 _ n.pt.2)))
theorem aux_eq_lem_12260 (g h : Γ) (n : T.X) : a.aux_decl_812 (g * h) n = a.aux_decl_812 g (a.aux_decl_812 h n) := AuxNs423.ext (Subtype.ext (a.mul g h _ (T.fld_1412 _ n.pt.2)))
theorem aux_lem_24831 (g : Γ) : Isometry (a.aux_decl_812 g) := Isometry.of_dist_eq fun n n' => by
  simp only [AuxNs423.integral_dist_eq_lem_3, AuxNs423.aux_sym_3447, aux_decl_812, ← a.aux_eq_lem_11717, a.aux_eq_lem_6058]
theorem aux_eq_lem_13819 (g : Γ) : a.aux_decl_812 g AuxNs423.o = AuxNs423.o := AuxNs423.ext (a.aux_eq_lem_7144 g)
def auxDef_183 : MulAction Γ T.X where
  smul := a.aux_decl_812
  one_smul := a.aux_eq_lem_14918
  mul_smul := a.aux_eq_lem_12260
theorem aux_eq_lem_8117 : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.aux_decl_812 g n :=
  ⟨{ toFun := fun g => ⟨⟨a.aux_decl_812 g, a.aux_decl_812 g⁻¹, fun n => by rw [← a.aux_eq_lem_12260, inv_mul_cancel, a.aux_eq_lem_14918],
       fun n => by rw [← a.aux_eq_lem_12260, mul_inv_cancel, a.aux_eq_lem_14918]⟩, a.aux_lem_24831 g⟩
     map_one' := IsometryEquiv.ext a.aux_eq_lem_14918
     map_mul' := fun g h => IsometryEquiv.ext (a.aux_eq_lem_12260 g h) }, fun _ _ => rfl⟩
end AuxStruct247

theorem aux_lem_23046 (T : aux_sym_223) {A : Type} (U : A → T.Sub Unit) (gen : T.toAuxStruct262.AuxStruct27 U)
    {Γ : Type} [Group Γ] (ψ : Γ → A → A) (one : ∀ α, U (ψ 1 α) = U α)
    (mul : ∀ g h α, U (ψ (g * h) α) = U (ψ g (ψ h α)))
    (aux_sym_10069 : ∀ g {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (α : κ → A), AuxNs3403 v →
      T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => U (ψ g (α i))) = T.toAuxStruct262.aux_sym_10069 (AuxStruct26.Sub.aux_decl_369 v fun i => U (α i)))
    (base : ∃ α, U α = T.o ∧ ∀ g, U (ψ g α) = T.o)
    (shift : ∀ t α, ∃ α', U α' = T.aux_sym_9569 t (U α) ∧ ∀ g, U (ψ g α') = T.aux_sym_9569 t (U (ψ g α))) :
    ∃ a : T.AuxStruct247 Γ, ∀ g α, a.app g (U α) = U (ψ g α) := by
  have c : ∀ g, MatrixTendstoNs2.AuxNs393 U fun α => U (ψ g α) := fun g =>
    { gen
      mem := fun α => gen.1 _
      isom := fun ι _ e e' => by
        have h := (aux_sym_8988.aux_eq_lem_13753 T.toAuxStruct262 T.toAuxStruct262 U (fun α => U (ψ g α)) gen.1 (fun α => gen.1 _) 1
          (fun v α aux_sym_6589 => by simpa using aux_sym_10069 g v α aux_sym_6589) e e').2
        simpa using h
      base := let ⟨α, h, h'⟩ := base; ⟨α, h, h' g⟩
      shift := fun t α => let ⟨α', h, h'⟩ := shift t α; ⟨α', h, h' g⟩ }
  have c1 : MatrixTendstoNs2.AuxNs393 U U := by
    have h := c 1
    rwa [show (fun α => U (ψ 1 α)) = U from funext one] at h
  have comp : ∀ g h, ((fun α => U (ψ g α)) ∘ ψ h) = fun α => U (ψ (g * h) α) :=
    fun g h => funext fun α => (mul g h α).symm
  have aux_sym_1139 : ∀ g {ι : Type} [Fintype ι], ∀ Y ∈ T.C ι, ∃ X, MatrixTendstoNs2.AuxNs504 U (fun α => U (ψ g α)) X Y := by
    intro g ι _ Y hY
    have h₁ := (c g⁻¹).aux_lem_3112 hY
    have h₂ := (c g).aux_lem_3112 h₁.right
    have h₃ := (c g).aux_lem_1479 (f := ψ g⁻¹) h₁ h₂
    rw [comp, mul_inv_cancel, show (fun α => U (ψ 1 α)) = U from funext one] at h₃
    exact ⟨_, c1.aux_lem_392 h₃ (MatrixTendstoNs2.AuxNs504.aux_sym_169 gen hY) ▸ h₂⟩
  refine ⟨{ app := fun g {ι} [Fintype ι] S => (c g).aux_sym_387 S
            mem := fun g {ι} [Fintype ι] S hS => ((c g).aux_lem_3112 hS).right
            one := fun {ι} [Fintype ι] S hS => (c 1).aux_eq_lem_245 (by
              rw [show (fun α => U (ψ 1 α)) = U from funext one]; exact MatrixTendstoNs2.AuxNs504.aux_sym_169 gen hS)
            mul := fun g h {ι} [Fintype ι] S hS => (c (g * h)).aux_eq_lem_245 (by
              have h' := (c g).aux_lem_1479 (f := ψ h) ((c h).aux_lem_3112 hS) ((c g).aux_lem_3112 ((c h).aux_lem_3112 hS).right)
              rwa [comp] at h')
            rel := fun g {ι} [Fintype ι] S hS S' hS' => (c g).aux_lem_343 ((c g).aux_lem_3112 hS) ((c g).aux_lem_3112 hS')
            o := fun g ι [Fintype ι] => (c g).aux_eq_lem_245 (c g).aux_lem_8472
            sup := fun g {ι} [Fintype ι] S hS S' hS' => (c g).aux_eq_lem_245 (((c g).aux_lem_3112 hS).aux_decl_213 ((c g).aux_lem_3112 hS'))
            map := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS => (c g).aux_eq_lem_245 ((c g).of_matrix_lem_386 t ((c g).aux_lem_3112 hS))
            aux_sym_1331 := fun g {ι κ} [Fintype ι] [Fintype κ] t S hS B hB =>
              (c g).aux_eq_lem_245 ((c g).of_matrix_lem_293 (aux_sym_1139 g) t ((c g).aux_lem_3112 hS) ((c g).aux_lem_3112 hB))
            aux_sym_6126 := fun g {ι κ} [Fintype ι] [Fintype κ] S hS B hB => (c g).aux_eq_lem_245 (((c g).aux_lem_3112 hS).aux_sym_6126 ((c g).aux_lem_3112 hB))
            aux_sym_9569 := fun g t {ι} [Fintype ι] S hS => (c g).aux_eq_lem_245 ((c g).aux_lem_32913 t ((c g).aux_lem_3112 hS)) },
    fun g α => (c g).aux_eq_lem_245 ((c g).aux_lem_20395 α)⟩
end aux_sym_223

end aux_sym_4249
