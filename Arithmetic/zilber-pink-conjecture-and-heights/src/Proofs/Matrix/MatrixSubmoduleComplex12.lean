import Proofs.MvPolynomial.MvpolyMatrixSubgroup13
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix55
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.Matrix.MatrixFinrankSubmoduleEq8
import Proofs.MvPolynomial.MvpolyMatrixComplexMem3
import Proofs.Matrix.MatrixDetRingHom31
import Proofs.Matrix.MatrixComplexFinsetMem2

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.B
open aux_sym_6671 hiding aux_sym_1032
open AuxNs1671 AuxNs1671.AuxNs6218 Function
open aux_sym_9078.F (aux_sym_4243)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r j M M' : ℕ} {B : AuxNs6218 g} {κ κ' : Type} [Fintype κ] [Fintype κ'] {θ : aux_sym_3583 B.D.n ℝ → κ → ℂ} {l : B.L r} {x z w : B.P r}

theorem submodule_lem_13 (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Surjective.countable (show Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem aux_lem_32782 : Countable (B.L r) :=
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := submodule_lem_13 (aux_sym_9078.AuxNs196 (g + r) ℚ)
  have : Countable (aux_sym_9078.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := submodule_lem_13 (aux_sym_3583 B.E.n ℚ)
  inferInstance
theorem aux_lem_1924 (x : B.P r) : (aux_sym_1032 M {x}).Countable := by
  have : Countable (aux_sym_5046 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (aux_sym_5527 B.D.n) := Units.val_injective.countable
  have : Countable (aux_sym_9078.AuxNs196 (g + r) ℤ) := inferInstanceAs (Countable (aux_sym_9078.aux_sym_6975 (g + r) → aux_sym_9078.aux_sym_6975 (g + r) → ℤ))
  have : Countable (aux_sym_9078.aux_sym_5458 (g + r)) := Subtype.countable
  refine (Set.countable_range fun c : aux_sym_9078.aux_sym_5458 (g + r) × aux_sym_5527 B.D.n => aux_sym_192 c.1 c.2 x).mono ?_
  rintro _ ⟨γ, -, δ, -, _, rfl, rfl⟩
  exact ⟨(γ, δ), rfl⟩
theorem aux_sym_4960 : aux_sym_2832.aux_sym_7288.aux_sym_9860 (⊥ : aux_sym_2832.Sub r) := fun _ u => (Submodule.mem_bot ℚ).1 u ▸ Matrix.isSymm_zero
theorem aux_lem_286 (𝔩 : aux_sym_9078.Lie (g + r)) : aux_sym_2832.aux_decl_215 g ⊥ ≤ 𝔩 :=
  LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h])
open aux_sym_2902.aux_sym_6279 aux_sym_4729.U in
theorem aux_eq_lem_16249 (lv : F.aux_sym_3085) (D : AuxStruct54) : ∀ j (E : AuxStruct54) (e : Fin j × Fin D.n ≃ Fin E.n), AuxNs3972.aux_sym_4191 e → ∀ δ : Fin j → aux_sym_5527 D.n,
    (∀ i, δ i ∈ D.aux_sym_5807 3) → ∃ η ∈ E.aux_sym_5807 3, ∀ p, aux_sym_47 η (AuxNs3972.aux_sym_3452 e p) = AuxNs3972.aux_sym_3452 e fun i => aux_sym_47 (δ i) (p i)
  | 0, _, e, _, _, _ => ⟨1, one_mem _, fun _ => funext fun k => (e.symm k).1.elim0⟩
  | j + 1, E', e', h', δ, m => by
    obtain ⟨E, e, h⟩ := AuxNs3972.aux_sym_9569 D j
    obtain ⟨η, u, v⟩ := aux_eq_lem_16249 lv D j E e h (Fin.tail δ) fun _ => m _
    refine ⟨_, (aux_iff_lem_81 (h.aux_sym_10405.2 h') lv dvd_rfl _).2 ⟨_, m 0, η, u, rfl⟩, fun p => ?_⟩
    rw [AuxNs3972.aux_eq_lem_11025 e, AuxNs3972.aux_eq_lem_11025 e, aux_eq_lem_1239, v]; rfl

variable (a : AuxStruct182) (y : AuxStruct44) (t : auxDef_6380) (l1 : finrankDef_40)
include a
theorem matrix_eq_lem_155 : ∀ j (γ : Fin j → aux_sym_9078.aux_sym_5458 (g + r)), (∀ i, aux_sym_2832.AuxNs3229 (γ i)) → ∃ η : aux_sym_9078.aux_sym_5458 (g * j + r * j), aux_sym_2832.AuxNs3229 η ∧
    ∀ p, (∀ i, p i ∈ aux_sym_2832.aux_sym_10858 g r) → aux_sym_9078.aux_sym_47 η.1 (aux_sym_2832.aux_sym_604.aux_sym_3452 j p) = aux_sym_2832.aux_sym_604.aux_sym_3452 j fun i => aux_sym_9078.aux_sym_47 (γ i).1 (p i)
  | 0, _, _ => ⟨1, aux_sym_2832.aux_sym_9218 (M := 1) a.l (one_mem _), fun _ _ => Matrix.ext fun i => i.elim0⟩
  | j + 1, γ, m => by
    obtain ⟨η, u, v⟩ := matrix_eq_lem_155 j (Fin.init γ) fun _ => m _
    obtain ⟨δ, s, -, q⟩ := (a.l.fld_172 (g * j) (r * j) g r).2.1 η _ u (m (Fin.last j))
    exact ⟨δ, s, fun p h => (q _ (aux_sym_2832.aux_sym_604.aux_mem_lem_1202 j (Fin.init p) fun _ => h _) _ (h _)).trans
      (congrArg (aux_sym_2832.aux_sym_2836 · _) (v _ fun _ => h _))⟩
theorem aux_mem_lem_717 (h : x ∈ B.X r) (u : z ∈ aux_sym_1032 M {x}) : x ∈ aux_sym_1032 M {z} := by
  obtain ⟨_, rfl, v, -⟩ := aux_mem_lem_1600 a (Set.singleton_subset_iff.2 h) u
  exact v
theorem aux_mem_lem_2618 {W} (h : W ⊆ B.X r) (u : z ∈ aux_sym_1032 M W) (v : w ∈ aux_sym_1032 M {z}) : w ∈ aux_sym_1032 M W :=
  aux_lem_19605 a h (aux_subset_lem_64 (Set.singleton_subset_iff.2 u) v)
theorem aux_eq_lem_8857 (h : x ∈ B.X r) : aux_sym_179 (aux_sym_2832.aux_decl_215 g ⊥, ⊥) x = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨aux_sym_2832.aux_mem_lem_1481 _ h.1, L.aux_lem_4089 h, by simp⟩, fun z u => Prod.ext ?_ ?_⟩
  · refine aux_sym_2832.aux_sym_1764.aux_lem_13777 (a.l.aux_sym_8447 g r _ u.1.1).1 (a.l.aux_sym_8447 g r _ h.1).1 (sub_eq_zero.1 ((Submodule.span_le (p := ⊥)).2 ?_ u.1.2))
    rintro _ ⟨A, v, rfl⟩
    rw [(LieSubalgebra.mem_bot A).1 (aux_lem_286 ⊥ v)]
    exact Matrix.map_zero _ Rat.cast_zero
  · exact (L.aux_sym_4129 _ _).symm.trans ((congrArg (· ∘ (B.e ∘ Sum.inr)) (sub_eq_zero.1 (L.aux_lem_2528.le u.2.2))).trans (L.aux_sym_4129 _ _))
include l1
omit a in
theorem aux_sym_2709 (h : x ∈ B.X r) : aux_sym_7570 (aux_sym_2974 ⊥ x) x := ((l1 g r B).1 ⊥ aux_sym_4960 x h).1
omit a in
theorem aux_sym_3220 (h : aux_sym_7570 l x) : aux_sym_5787 l x ∧ x ∈ aux_sym_179 l x ∧ aux_sym_179 l x ⊆ B.X r ∧ aux_sym_179 l x = {z | aux_sym_7570 l z} :=
  have u := ((l1 g r B).2 l x).1 h
  have v := ((l1 g r B).2 l x).2 u.1
  ⟨u.1, v.1, v.2.1, Set.ext u.2⟩
theorem aux_subset_lem_70 (h : aux_sym_7570 l x) : aux_sym_179 (aux_sym_2974 ⊥ x) x ⊆ aux_sym_179 l x := fun _ u =>
  have s := aux_le_lem_6824 a h (aux_lem_286 _)
  ⟨⟨u.1.1, aux_sym_2832.aux_lem_27600 s.1 u.1.2⟩, L.aux_subset_lem_45 s.2 u.2⟩
variable (L : aux_sym_8736 B r M θ)
include L
theorem aux_eq_zero_lem_1507 (h : x ∈ B.X r) : aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M {x}) ∧
    aux_sym_9078.F.dim (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) (aux_sym_1032 M {x}) = 0 := by
  obtain ⟨-, n, e, -⟩ := (l1 g r B).1 ⊥ aux_sym_4960 x h
  have := L.alg _ _ n
  rwa [aux_eq_lem_8857 a h, e, finrank_bot] at this
theorem aux_lem_11651 (h : x ∈ B.X r) (u : z ∈ aux_sym_1032 M {x}) : z ∈ B.X r := aux_sym_2832.aux_sym_220.aux_sym_840 (aux_eq_zero_lem_1507 a l1 L h).1.1 u
theorem aux_decl_279 {W} (c : aux_sym_9078.F.aux_sym_223 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) W) (h : x ∈ W) (u : z ∈ aux_sym_1032 M {x}) : z ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  have m := aux_lem_11651 a l1 L h.1 u
  exact ⟨m, fun f v => (aux_sym_2832.aux_lem_28813 (s v) ((L.sep x h.1 z m).2 u)).2 (h.2 f v)⟩
theorem aux_mem_lem_1958 {W P} (s : aux_sym_9078.F.auxDef_14139 (B.X r) (aux_sym_4243 (aux_sym_2838 (aux_sym_2832.co M) θ)) W) (h : P ⊆ B.X r) (c : W ⊆ aux_sym_1032 M P) :
    ∃ z ∈ P, W ⊆ aux_sym_251 M ⊥ z := by
  obtain ⟨𝒯, aux_sym_1403⟩ := L.mod
  have := aux_lem_32782 (B := B) (r := r)
  obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := aux_sym_122.of_complex_lem_625 a.G.f.fld_1557 aux_sym_1403 (𝒞 := aux_sym_251 M ⊥ '' P) s
    ((Set.countable_range fun l : B.L r => aux_sym_1032 M {z | aux_sym_7570 l z}).mono (by
      rintro _ ⟨z, u, rfl⟩
      exact ⟨_, congrArg _ (aux_sym_3220 l1 (aux_sym_2709 l1 (h u))).2.2.2.symm⟩))
    (by rintro _ ⟨z, u, rfl⟩; exact (L.alg _ _ (aux_sym_3220 l1 (aux_sym_2709 l1 (h u))).1).1.1) fun w m => by
      obtain ⟨z, u, -, v⟩ := aux_mem_lem_1600 a h (c m)
      exact ⟨_, ⟨z, u, rfl⟩, aux_subset_lem_64 (Set.singleton_subset_iff.2 (aux_sym_3220 l1 (aux_sym_2709 l1 (h u))).2.1) v⟩
  exact ⟨z, u, v⟩
include y t
theorem aux_mem_lem_836 (h : x ∈ B.X r) : IsLeast {S | aux_sym_1043 M ⊥ S ∧ x ∈ S} (aux_sym_251 M ⊥ x) := by
  refine ⟨⟨⟨_, _, aux_sym_2709 l1 h, aux_lem_286 _, rfl⟩, aux_mem_lem_2483 (aux_sym_3220 l1 (aux_sym_2709 l1 h)).2.1⟩, ?_⟩
  rintro _ ⟨⟨l, z, o, -, rfl⟩, γ, u, δ, v, w, m, rfl⟩
  obtain ⟨-, -, s, e⟩ := aux_sym_3220 l1 o
  refine (aux_subset_lem_64 fun p q => ?_).trans (aux_lem_19605 a s)
  obtain ⟨p', q', rfl⟩ := (aux_eq_lem_825 t l1 aux_sym_4960 (aux_sym_2832.aux_sym_9218 a.l u) (aux_sym_10111 y.lv _ L.aux_sym_5807.2.1 v) (s m)).2.1.ge q
  exact ⟨γ, u, δ, v, p', e.ge ((aux_sym_3220 l1 (e.le m)).2.2.2.le (aux_subset_lem_70 a l1 (e.le m) q')), rfl⟩
end AuxNs5875.B
