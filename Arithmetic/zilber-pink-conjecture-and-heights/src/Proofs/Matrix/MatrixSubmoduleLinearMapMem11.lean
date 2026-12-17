import Proofs.MvPolynomial.MvpolyMatrixSubmodule58
import Proofs.MvPolynomial.MvpolyMatrixSubmodule63
import Proofs.Complex.ComplexLe4
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.Matrix.MatrixComplexFinset9

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q.AuxNs4861
open Matrix aux_sym_6671 AuxNs1671
open aux_sym_3620 (aux_sym_10407 E)
open aux_sym_4729.B (aux_lem_31587 aux_lem_19297 aux_lem_17697)
open AuxNs399.aux_sym_4628 (aux_sym_713 aux_lem_25816)
open AuxNs6561 (aux_decl_456)
open aux_sym_4729.K (aux_sym_6872 aux_sym_5 aux_sym_2733)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r R N : ℕ}
theorem aux_sym_4680 {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {T : Set (aux_sym_3583 n ℚ)} (φ : aux_sym_3583 n ℚ →ₗ[ℚ] V) (b : ℕ)
    (h : ∀ y ∈ T, (b.factorial : ℚ) • φ y ∈ S) {x : aux_sym_3583 n ℚ} (u : x ∈ Submodule.span ℚ T) : φ x ∈ Submodule.span ℚ S :=
  (Submodule.span_le (p := (Submodule.span ℚ S).comap φ)).2 (fun y v => by
    have := (Submodule.span ℚ S).smul_mem (b.factorial : ℚ)⁻¹ (Submodule.subset_span (h y v))
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero)] at this) u
theorem aux_decl_295 {k : ℕ} {y z : aux_sym_3583 n ℚ} (h_step_33566 : aux_sym_3620.aux_sym_6058 R) (l : n ≤ R) (h : aux_sym_4554 R y) (h' : ∀ i, aux_sym_4729.aux_sym_4554 (E k R) (z i)) :
    aux_sym_4729.aux_sym_4554 (E (k + 1) R) (∑ i, y i * z i) :=
  aux_lem_31587 (aux_lem_17697 (B := R * E k R) _ fun i => aux_lem_19297 (h i) (h' i)) (aux_sym_3620.aux_sym_302 h_step_33566 (.pow (.add (.mul (.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 k R)) (.aux_decl_256 le_rfl))
    (.mul (.aux_decl_256 (aux_sym_3620.aux_le_lem_6896 k R)) (.aux_decl_256 le_rfl))) (.aux_decl_256 ((Finset.card_fin n).trans_le (aux_sym_3620.aux_sym_8093 k l)))))

variable {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} {e : AuxNs79 D μ₀ r B 𝔲} {U : aux_sym_5898 n}
theorem aux_lem_6211 (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (s : aux_sym_4141 e R) (lie : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (sp : U ≤ Submodule.span ℚ {x ∈ U | aux_sym_4554 R x})
    (l : (E 1 R).factorial * E 1 R ≤ N) : aux_sym_2832.aux_sym_1601 (e.aux_sym_6587 U).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, u, rfl⟩ : A ∈ U.map e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩; exact ⟨_, lie x u y v, (e.aux_sym_1028 x).2.2 y⟩⟩)).2 (fun _ v => v) h
  refine aux_sym_4680 e.ρ (E 1 R) (fun y v => ?_) (sp u)
  obtain ⟨k, hk⟩ := aux_sym_713 (f := fun u : _ × _ => e.ρ y u.1 u.2) (b := E 1 R) fun u => by
    have := aux_decl_295 (k := 0) s.2.2.1.1.1 s.1.1 v.2 fun i => aux_lem_25816 aux_sym_1298 (s.2.2.2.2.1 i u.1 u.2)
    rwa [aux_decl_456 e.ρ y, Matrix.sum_apply]
  refine ⟨(e.aux_sym_6587 U).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, v.1, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : aux_sym_9078.aux_sym_345 (1 : aux_sym_9078.aux_sym_5458 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem aux_sym_4762 (a : AuxStruct182) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (li : aux_sym_4729.B.aux_sym_556) (s : aux_sym_4141 e R) (sp : U ≤ Submodule.span ℚ {x ∈ U | aux_sym_4554 R x}) :
    aux_sym_2902.AuxNs4273 (e.aux_sym_6587 U).2 (E 5 R) := by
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
  have aux_sym_5336 : ∀ x : aux_sym_3583 n ℚ, B.ρ (∑ i, x i • c i) = aux_sym_2832.aux_sym_8626 (e.ρ x) := fun x => by
    rw [map_sum, aux_decl_456 e.ρ x]
    ext p q; simp [hc, aux_sym_2832.aux_sym_8626, Matrix.sum_apply]
  have aux_sym_5555 : ∀ x : aux_sym_3583 n ℚ, Fintype.linearCombination ℚ (fun i => aux_sym_2902.aux_sym_297 B.e (c i) (e.α *ᵥ Pi.single i 1)) x =
      aux_sym_2902.aux_sym_297 B.e (∑ i, x i • c i) (e.α *ᵥ x) := fun x => funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [Fintype.linearCombination_apply, aux_sym_2902.aux_sym_297, mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, w, y, u, rfl⟩
  rw [show y = ∑ i, x i • c i from B.aux_sym_10830.1 (u.trans (aux_sym_5336 x).symm), ← aux_sym_5555]
  refine aux_sym_4680 _ (E 4 R) (fun y v => ?_) (sp w)
  obtain ⟨k, hk⟩ := aux_sym_713 fun j => aux_decl_295 h_step_33566 s.1.1 v.2 fun i => h i j
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, v.1, _, aux_sym_5336 y, aux_sym_5555 y⟩), k, funext fun j => by
    rw [Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply]; exact (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (aux_sym_3620.aux_sym_302 (k := 4) h_step_33566 (.mul (.aux_lem_357 (.aux_decl_256 le_rfl)) (.aux_decl_256 le_rfl))))⟩

theorem aux_sym_7318 (a : AuxStruct182) (l1 : finrankDef_40) (h_step_21256 : AuxNs3028) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (li : aux_sym_4729.B.aux_sym_556) (aux_sym_10448 : aux_sym_4729.AuxNs4685.auxDef_5249) {F : ℕ → ℕ} (G : aux_sym_4729.AuxStruct114 F) :
    auxDef_5043 (aux_sym_4729.aux_sym_8270 F) := by
  rintro n D μ₀ p g r B 𝔲 e R U aux_sym_3644 lie sp ⟨μ, m⟩
  have h_step_33566 : aux_sym_4729.aux_sym_6058 R := aux_sym_3644.2.2.1.1.1
  have no := (((l1 g r B).2 _ _).1 ((h_step_21256 n D μ₀ p g r B 𝔲 e).2.2.1 U lie μ m).1).1
  have aux_sym_4639 := aux_sym_3644.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := aux_sym_10448 B.E R h_step_33566 ⟨aux_sym_4639.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (aux_sym_4639.2.1.2 i j k))⟩
  obtain ⟨N, aux_sym_10678, N2⟩ := (hc _ _ (aux_sym_4762 a aux_sym_1298 li aux_sym_3644 sp)).1 _ no.2
  have : aux_sym_2733 (aux_sym_6872 G h_step_33566) (E 1 R) 1 := ⟨aux_le_lem_461 G (m := 0) h_step_33566 le_rfl⟩
  have : aux_sym_2733 (aux_sym_6872 G h_step_33566) (E 5 R) 1 := ⟨aux_le_lem_461 G (m := 0) h_step_33566 le_rfl⟩
  have : aux_sym_2733 (aux_sym_6872 G h_step_33566) c 4 := ⟨cl.trans (aux_sym_4729.K.aux_sym_4136 G (n := 4) (by norm_num) R)⟩
  exact ⟨aux_lem_6211 aux_sym_1298 aux_sym_3644 lie sp (aux_sym_5 (aux_sym_6872 G h_step_33566) _ 99), N, aux_sym_10678.trans (aux_sym_5 (aux_sym_6872 G h_step_33566) _ 99), N2⟩
end AuxNs5875.Q.AuxNs4861
