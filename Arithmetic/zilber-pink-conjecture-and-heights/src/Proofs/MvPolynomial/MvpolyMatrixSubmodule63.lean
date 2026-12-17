import Proofs.MvPolynomial.MvpolyMatrixSubmodule86
import Proofs.Polynomial.PolyMatrixSubmoduleEq21
import Proofs.Matrix.MatrixFinrankSubmoduleEq8

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.AuxNs6561
open Matrix aux_sym_6671 AuxNs1671 Set MvPolynomial
open aux_sym_2832.aux_sym_220 (aux_sym_840 aux_lem_14402 aux_sym_10057 aux_sym_124)
open aux_sym_3620 (AuxNs6792 AuxNs781 Le aux_sym_10407 E)
open AuxNs893.A (aux_lem_25890 aux_lem_32065 card_lem_120 aux_sym_2730 aux_sym_7783)
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4243)
open aux_sym_8303 (aux_lem_22682)
open aux_sym_4729.B (aux_lem_31587 aux_lem_19297 aux_lem_17697)
open AuxNs399.aux_sym_4628 (aux_sym_713 aux_lem_25816)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {P κ : Type} {X W Y : Set P} {θ : P → κ → ℂ} {ω δ : ℕ}
theorem aux_lem_14664 (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → ∃ Q, AuxNs781 univ δ Q ∧ eval (θ p) Q ≠ 0 ∧ ∀ q ∈ W, eval (θ q) Q = 0) :
    AuxNs6792 X θ univ δ W := ⟨{Q | AuxNs781 univ δ Q ∧ ∀ q ∈ W, eval (θ q) Q = 0}, fun _ h => h.1, Set.ext fun p =>
  ⟨fun m => ⟨s m, fun _ u => u.2 p m⟩, fun m => by_contra fun n => let ⟨Q, a, b, c⟩ := h p m.1 n; b (m.2 Q ⟨a, c⟩)⟩⟩
theorem aux_sym_347 [Fintype κ] (fx : aux_sym_3620.aux_sym_4831) {𝒯} (aux_sym_5355 : aux_sym_9078.F.AuxNs400 X θ 𝒯) (hX : aux_sym_9078.F.auxDef_14139 X (aux_sym_4243 θ) X) (l : Fintype.card κ + 2 ≤ ω)
    (dX : AuxNs893.AuxNs6861 θ (aux_sym_9078.F.dim X (aux_sym_4243 θ) X) ω X) (c : AuxNs6792 X θ univ δ W) (l1 : ω ^ aux_sym_2730 (Fintype.card κ) + 1 ≤ δ)
    (aux_sym_1247 : Fintype.card κ + 2 ≤ δ) (s : Y ⊆ W) (t : ∀ z ∈ W, ∃ y ∈ Y, aux_sym_5591 (θ y) (θ z)) :
    aux_sym_4729.B.AuxNs473 Y θ (δ ^ aux_sym_2730 (Fintype.card κ)) := fun U F Q h q => by
  classical
  obtain ⟨-, aux_sym_6544, aux_sym_1186, -⟩ := fx.fld_1254 _ _ _ (fx.fld_1818 _ _ _ _ _ aux_sym_5355).1
  have h_step_24890 : AuxNs6792 X θ univ δ {z ∈ X | θ z ∈ U} := aux_lem_14664 (fun _ u => u.1) fun p u n => by
    obtain ⟨f, f1, f2⟩ := not_forall₂.1 fun v => n ⟨u, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 v⟩
    have ev : ∀ v, eval v (∑ i, C (f fun j => if i = j then 1 else 0) * MvPolynomial.X i) = f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [mul_comm]
    exact ⟨_, ⟨⟨1, by omega, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, (ev _).trans_ne f2,
      fun z v => (ev _).trans ((Submodule.mem_dualAnnihilator f).1 f1 _ v.2)⟩
  have aux_sym_3048 := aux_lem_25890 c h_step_24890
  have aux_sym_7779 : Y ⊆ X := s.trans (aux_sym_840 (aux_lem_22682 c))
  refine ((ncard_coe_finset Q).ge.trans (ncard_le_ncard_of_injOn (fun x => {z ∈ X | aux_sym_5591 (θ x) (θ z)}) (fun x m => ?_)
    (fun x m x' m' e => (q x m).2.2 x' m' (e.ge ⟨aux_sym_7779 (q x' m').1, aux_sym_10057 _⟩).2) (aux_sym_6544 _ (aux_lem_22682 aux_sym_3048)).1)).trans
    (aux_lem_32065 fx aux_sym_5355 (card_lem_120 fx aux_sym_5355 hX l dX) l1 aux_sym_1247 aux_sym_3048).1
  have u := aux_sym_7779 (q x m).1
  have o : x ∈ {z ∈ X | aux_sym_5591 (θ x) (θ z)} := ⟨u, aux_sym_10057 _⟩
  have k : ∀ {Z}, aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) Z → x ∈ Z → {z ∈ X | aux_sym_5591 (θ x) (θ z)} ⊆ Z := fun z v w i => (aux_lem_14402 z u i.1 i.2).2 v
  refine ⟨⟨⟨aux_sym_124 aux_sym_5355.ne u, ⟨x, o⟩, fun Z Z' z z' v => (v o).imp (k z) (k z')⟩, k (aux_lem_22682 aux_sym_3048) ⟨s (q x m).1, u, (q x m).2.1⟩⟩,
    fun Z z v => ?_⟩
  obtain ⟨_, ⟨y, aux_sym_2778, rfl⟩, y2⟩ := (aux_sym_1186 ((fun y => {z ∈ X | aux_sym_5591 (θ y) (θ z)}) '' {y ∈ (F : Set P) | y ∈ Y})
    ((F.finite_toSet.subset (sep_subset _ _)).image _) (forall_mem_image.2 fun y i => aux_sym_124 aux_sym_5355.ne (aux_sym_7779 i.2))).2 Z z.1 fun w i => by
      obtain ⟨y, aux_sym_2778, y2⟩ := t w (z.2 i).1
      obtain ⟨y', a, b, d⟩ := h y aux_sym_2778 ((aux_lem_14402 (aux_lem_22682 h_step_24890) (aux_sym_7779 aux_sym_2778) (z.2 i).2.1 y2).1 (z.2 i).2).2
      exact ⟨_, ⟨y', ⟨a, b⟩, rfl⟩, (aux_lem_14402 (aux_sym_124 aux_sym_5355.ne (aux_sym_7779 b)) (aux_sym_7779 aux_sym_2778) (z.2 i).2.1 y2).2 ⟨aux_sym_7779 aux_sym_2778, d⟩⟩
  exact fun w i => (aux_lem_14402 (aux_sym_124 aux_sym_5355.ne u) (aux_sym_7779 aux_sym_2778.2) (y2 i).1 (y2 i).2).2 ((aux_lem_14402 (aux_sym_124 aux_sym_5355.ne u) (aux_sym_7779 aux_sym_2778.2) u (y2 (v o)).2).1 o)
end

theorem aux_sym_4680 {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {S : Set V} {z : ι → V} {b : ℕ}
    (h : ∀ i, (b.factorial : ℚ) • z i ∈ S) (x : ι → ℚ) : ∑ i, x i • z i ∈ Submodule.span ℚ S := sum_mem fun i _ => by
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero : (b.factorial : ℚ) ≠ 0) (z i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (h i)))
theorem aux_decl_456 {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (φ : aux_sym_3583 n ℚ →ₗ[ℚ] V) (x : aux_sym_3583 n ℚ) : φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul]

variable {n g r R N : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {e : AuxNs79 D μ₀ r B 𝔲}
theorem aux_lem_6211 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (s : aux_sym_4141 e R) (l : R.factorial * R ≤ N) : aux_sym_2832.aux_sym_1601 (e.aux_sym_6587 ⊤).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, rfl⟩ : A ∈ LinearMap.range e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range e.ρ, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (e.aux_sym_1028 x).2.2 y⟩⟩)).2 (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) h
  rw [aux_decl_456]
  refine aux_sym_4680 (b := R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := aux_sym_713 fun u : _ × _ => aux_lem_25816 aux_sym_1298 (s.2.2.2.2.1 i u.1 u.2)
  refine ⟨(e.aux_sym_6587 ⊤).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, trivial, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : aux_sym_9078.aux_sym_345 (1 : aux_sym_9078.aux_sym_5458 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem aux_sym_4762 (a : AuxStruct182) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (li : aux_sym_4729.B.aux_sym_556) (s : aux_sym_4141 e R) : aux_sym_2902.AuxNs4273 (e.aux_sym_6587 ⊤).2 (E 4 R) := by
  have h_step_33566 : aux_sym_3620.aux_sym_6058 R := s.2.2.1.1.1
  have aux_sym_533 : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (aux_sym_9078.aux_sym_6975 g × aux_sym_9078.aux_sym_6975 g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact aux_sym_10407 h_step_33566 (.mul (.add (.aux_decl_256 aux_sym_533) (.aux_decl_256 aux_sym_533)) (.add (.aux_decl_256 aux_sym_533) (.aux_decl_256 aux_sym_533)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (h_step_33566.E 1) cd
    ((Fintype.card_fin _).trans_le (aux_sym_3620.aux_sym_8093 1 s.2.2.1.2.1.2.1.1)) fun p j => aux_lem_31587 (aux_lem_25816 aux_sym_1298 (s.2.2.1.2.2.2 j p.1 p.2)) (aux_sym_3620.aux_le_lem_6896 1 R)
  generalize hP : (of fun (p : aux_sym_9078.aux_sym_6975 g × aux_sym_9078.aux_sym_6975 g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [aux_decl_456, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.aux_sym_10830.2.1 _).1 (AuxNs1671.L.aux_lem_24740 a (e.aux_sym_1028 (Pi.single i 1)).1)
  have h : ∀ i j, aux_sym_4729.aux_sym_4554 (E 3 R) (aux_sym_2902.aux_sym_297 B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [aux_sym_2902.aux_sym_297, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.aux_sym_10830.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine aux_lem_31587 (aux_lem_17697 (B := E 2 R * R) _ fun p => aux_lem_19297 (aux_sym_3620.aux_eq_lem_9873 1 1 R ▸ ht j p) ?_) (aux_sym_3620.aux_sym_302 (k := 2) h_step_33566 (.pow (.add
        (.mul (.aux_decl_256 le_rfl) (.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 2 R))) (.mul (.aux_decl_256 le_rfl) (.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 2 R)))) (.aux_decl_256 (aux_sym_3620.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact aux_lem_25816 aux_sym_1298 (s.2.2.2.2.1 i _ _)
    · simpa using aux_lem_31587 (aux_lem_25816 aux_sym_1298 (s.2.2.2.1 j i)) (aux_sym_3620.aux_le_lem_6896 3 R)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, y, u, rfl⟩
  obtain rfl : y = ∑ i, x i • c i := B.aux_sym_10830.1 (by
    rw [u, map_sum, aux_decl_456 e.ρ x]
    ext p q; simp [hc, aux_sym_2832.aux_sym_8626, Matrix.sum_apply])
  rw [show aux_sym_2902.aux_sym_297 B.e (∑ i, x i • c i) (e.α *ᵥ x) = ∑ i, x i • aux_sym_2902.aux_sym_297 B.e (c i) (e.α *ᵥ Pi.single i 1) from funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [aux_sym_2902.aux_sym_297, mulVec, dotProduct, mul_comm, Pi.single_apply]]
  refine aux_sym_4680 (b := E 3 R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := aux_sym_713 (h i)
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, hc i, rfl⟩), k, funext fun j => (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (aux_sym_3620.aux_sym_302 (k := 3) h_step_33566 (.mul (.aux_lem_357 (.aux_decl_256 le_rfl)) (.aux_decl_256 le_rfl))))⟩
end AuxNs5875.AuxNs6561
