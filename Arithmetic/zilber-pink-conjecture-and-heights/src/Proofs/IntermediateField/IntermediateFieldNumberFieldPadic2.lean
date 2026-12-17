import Proofs.IntermediateField.IntermediateFieldPolyMatrix24
import Proofs.General.AuxLemmas1656

set_option autoImplicit false
open aux_sym_4729.AuxNs619 (aux_sym_9563 aux_sym_3759 aux_sym_3147 aux_sym_7410 aux_le_lem_1436 aux_sym_4611 aux_sym_5202)
variable {R₀ : ℕ} (B₀ : aux_sym_4729.aux_sym_6058 R₀)

section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_1065
open Matrix Module aux_sym_6671.L aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_3065.B Filter
open Algebra (adjoin)
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647)
open E (AuxStruct297 aux_sym_274 aux_sym_8136)
open aux_sym_2639 (aux_decl_579 aux_sym_8252 aux_sym_5717 mvpolyMatrixAevalDef Ext)
open aux_sym_6929 (aux_sym_8736 aux_sym_10744)
open aux_sym_3065 (AuxNs6127 aux_sym_2949 auxDef_1838 numberFieldFinrankDef_77 mvpolyMatrixRingHomDef_6 auxDef_146 primeDef_80 complexDef_482 submoduleComplexFinsetDef_5 auxDef_1862)
open aux_sym_10278 (aux_sym_9701)
theorem aux_lem_28079 (h_step_21356 : numberFieldFinrankDef_77) {c : ℕ} (h : aux_sym_4729.AuxNs4961.auxDef_648 c) : aux_sym_4729.AuxNs619.auxDef_496 c := fun k _ A τ r p₀ n aux_sym_6612 ⟨k', _, o⟩ u u' => by
  have := aux_sym_1319 k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (aux_sym_2949 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, aux_le_lem_4969 le_sup_left m⟩, o _ (aux_le_lem_4969 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) aux_sym_6612
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (h_step_21356 k).1] using f⟩
end aux_sym_6671.aux_sym_3199.aux_sym_1065
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_1065
open Matrix Module aux_sym_6671.L aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_3065.B Filter
open Algebra (adjoin)
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647)
open E (AuxStruct297 aux_sym_274 aux_sym_8136)
open aux_sym_2639 (aux_decl_579 aux_sym_8252 aux_sym_5717 mvpolyMatrixAevalDef Ext)
open aux_sym_6929 (aux_sym_8736 aux_sym_10744)
open aux_sym_3065 (AuxNs6127 aux_sym_2949 auxDef_1838 numberFieldFinrankDef_77 mvpolyMatrixRingHomDef_6 auxDef_146 primeDef_80 complexDef_482 submoduleComplexFinsetDef_5 auxDef_1862)
open aux_sym_10278 (aux_sym_9701)
variable {S : aux_sym_10109} (aux_sym_3308 : mvpolyMatrixRingHomDef_6) (ne : mvpolyMatrixAevalDef) (aux_sym_4826 : auxDef_146)
include aux_sym_3308 ne aux_sym_4826
theorem aux_lem_8764 (aux_sym_8261 : aux_sym_4729.AuxNs4961.complexDef_350) (D : AuxStruct54) (l : ℕ) [Fact l.Prime] {c : ℕ} (h : aux_sym_4729.AuxNs4961.primeDef_82 (Fin D.n) l (2 * D.n ^ 2) 1 c) :
    aux_sym_4729.AuxNs619.primeDef_52 D l c := by
  have q := aux_sym_8261 D.n 1
  simp only [aux_sym_4729.AuxNs4961.aux_sym_2926, one_mul, sub_self, add_zero] at q
  intro C k y R i G p aux_sym_9982
  obtain ⟨τ, u, v⟩ := aux_le_lem_8318 (S := K R (l ^ 2)) (ev R i) (fun _ => aux_le_lem_3046 _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero aux_sym_9982 τ
  obtain ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, aux_sym_6135, e0, aux_sym_1912, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => norm_of_prime_lem_2 (p g.2)) inferInstance
    (by simp) fun _ => ⟨aux_sym_1323, ⟨_, w⟩, aux_sym_1492⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, aux_sym_1912 _ trivial fun u v => (norm_of_prime_lem_2 b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ aux_sym_6135)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (aux_sym_1023 i aux_sym_4826 u o).ge).trans (aux_sym_4257 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
end aux_sym_6671.aux_sym_3199.aux_sym_1065
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
variable {S : aux_sym_10109}
theorem aux_lem_13987 {D : AuxStruct54} {c n : ℕ} (h : aux_sym_4729.AuxNs4961.auxDef_574 S D c n) : aux_sym_4729.AuxNs619.auxDef_2161 S D (c + 4 * (n ^ 2 + 1) + 1) := by
  intro y k η R N X a b aux_sym_3759 p q
  obtain ⟨r, aux_sym_6612, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (zmod_card_eq_lem_4 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos aux_sym_6612 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (aux_iff_lem_1104 (pow_pos aux_sym_3759 j) m).2 (h _ q O σ γ (pow_pos aux_sym_3759 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, aux_sym_3759.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (aux_iff_lem_440.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine aux_sym_4811 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (aux_le_lem_5854 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd aux_sym_3759 N.prod_primeFactors_dvd) _)
end aux_sym_6671.aux_sym_3065.B
end
end
section

set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.AuxNs176
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_4958 Polynomial Submodule
open Lie (aux_sym_1028)
open scoped ComplexOrder
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {T U V A B : aux_sym_5898 D.n} {v : aux_sym_3583 D.n ℚ}
theorem aux_lem_32626 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (D : AuxStruct54) : aux_sym_4729.AuxNs619.auxDef_9470 D (D.n.factorial * (1 + D.n ^ 2)) := by
  intro y hy
  obtain ⟨a, aux_sym_9440, b, aux_sym_9404, e⟩ := mem_sup.1 (aux_eq_lem_6613.le (aux_sym_2070.2 (aux_sym_27 hy).ge (aux_lem_32166 hy).2.2))
  have k := complex_lem_263 hy aux_sym_9440 aux_sym_9404 e
  generalize D.n.factorial * (1 + D.n ^ 2) = c at k
  obtain ⟨Q, q⟩ := aux_sym_138 (span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)})
  have l : Q ≤ aux_sym_5578 y := fun x m => aux_iff_lem_1369.1 (aux_sym_3800.1 (span_le.2 (fun _ => And.left) ((q x).1 m)))
  have d : _ ≤ aux_sym_13 Q := aux_decl_209 (fun _ => aux_sym_6671.aux_sym_2962.AuxNs5446.eq_of_complex_lem_251 a2) (W := span ℂ {z ∈ aux_sym_13 (aux_sym_5578 y) | aux_sym_9732 c (ad D.L ℂ z)}) (fun τ w m => by
    induction m using span_induction with
    | mem z m =>
      refine subset_span ⟨mem_of_ring_hom_complex_lem_6 τ m.1, ?_⟩
      rw [show ad D.L ℂ (τ ∘ z) = τ.toRingHom.mapMatrix.toIntAlgHom (ad D.L ℂ z) by ext; simp [ad, Matrix.sum_apply], aux_sym_9732,
        aeval_algHom_apply, m.2, map_zero]
    | zero => rw [show τ ∘ (0 : aux_sym_3583 D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ p r => rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _]; exact add_mem p r
    | smul s x _ p => rw [show τ ∘ (s • x) = τ s • τ ∘ x from funext fun _ => map_mul τ _ _]; exact smul_mem _ _ p)
    fun x m => by rw [← complex_eq_lem_441] at m ⊢; exact aux_decl_411 ((q x).2 m)
  have l' : Q ⊔ D.aux_sym_1508 (D.aux_decl_364 y) ≤ D.aux_decl_364 y := sup_le (l.trans inf_le_left) (aux_sym_3558 hy)
  have s : D.aux_decl_364 y ≤ Q ⊔ D.aux_sym_1508 (D.aux_decl_364 y) := sInf_le ⟨fun _ a _ b => mem_sup_right (aux_mem_lem_985 (l' a) (l' b)),
    aux_eq_lem_6613.ge (mem_sup.2 ⟨a, aux_sym_3800.1 ((smul_mem_iff _ I_ne_zero).1 ((smul_mem_iff _ (Nat.cast_ne_zero.2 D.n.factorial_ne_zero)).1
      (d (subset_span ⟨smul_mem _ _ (smul_mem _ _ (aux_sym_3800.2 aux_sym_9440)), k⟩)))), b, aux_sym_9404, e⟩)⟩
  refine aux_lem_4604 fun z m => (q z).1 ?_
  obtain ⟨u, u1, w, aux_sym_3055, rfl⟩ := mem_sup.1 (s m.1)
  rwa [aux_eq_zero_lem_682 hy aux_sym_3055 ((Submodule.add_mem_iff_right _ (l u1)).1 m).2, add_zero]
end aux_sym_6671.aux_sym_3199.AuxNs176
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_3199 Polynomial
open scoped Kronecker
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n}
theorem aux_lem_24505 (w : auxDef_375) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5655 : F.AuxNs5713) (D : AuxStruct54) :
    True ∧ aux_sym_4729.AuxNs619.auxDef_11944 D (4 * ((D.n + 1) ^ D.n * 2)) := ⟨trivial, fun y U 𝔢 h => by
    obtain ⟨m, hm, ρ, i, S, S', J, aux_sym_7014, aux_sym_619, aux_sym_2634, p⟩ := pre w a2 aux_sym_10256 aux_sym_5655 h
    obtain ⟨E, -⟩ := aux_sym_240 S S' aux_sym_7014 aux_sym_619 aux_sym_2634
    obtain ⟨τ, -, u⟩ := p.aux_sym_3782 E
    obtain ⟨r, c⟩ := aux_sym_2728 U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ)
    exact ⟨_, by simpa using hm, _, τ, _, r, u, c⟩⟩
end aux_sym_6671.aux_sym_4958
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_789
open Matrix Complex aux_sym_6671.L W aux_sym_4958
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {L : MatrixSumStruct n} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (ρ : aux_sym_3583 n ℚ →ₗ[ℚ] Matrix ι ι ℚ)
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n}
theorem aux_lem_33269 {S : aux_sym_10109} (pl : auxDef_6416) (ge : aux_sym_8992 S) {D : AuxStruct54} {U₀ : aux_sym_5898 D.n} {c : ℕ} (hc : aux_sym_4729.AuxNs619.auxDef_8302 S D U₀ c) : aux_sym_4729.AuxNs619.auxDef_5195 S D U₀ c := by
  intro y hy k η i ho U 𝔢 g ρ τ d r
  obtain ⟨p, b, T, pp, -, aux_sym_3389, le, hs, h⟩ := hc y hy k η i ho 0
  refine ⟨p * b, ⟨Nat.mul_pos pp.pos aux_sym_3389, fun A m cm a sp q O σ qp nd v s => ?_⟩, by exact_mod_cast le⟩
  have := Fact.mk qp
  obtain ⟨P⟩ := (pl q).1
  obtain ⟨e, ⟨e1, -, 𝔱, t1, t2, aux_sym_9222⟩, e2⟩ := h q P fun z => nd (z ▸ dvd_mul_right _ _)
  obtain ⟨aux_sym_5336, -, -, aux_sym_5555⟩ := ge D y k q P i U 𝔢 d
  obtain ⟨C, c1, c2⟩ := (aux_sym_8253 d.2.1).exists_isCompl
  obtain ⟨ρ', r1, r2⟩ : ∃ ρ' : aux_sym_3583 D.n ℚ →ₗ[ℚ] aux_sym_9078.AuxNs196 g ℚ, (∀ x : C, ρ' x = 0) ∧ ∀ x : U, ρ' x = ρ x :=
    ⟨LinearMap.ofIsCompl c2 0 (ρ ∘ₗ U.subtype), by simp, by simp⟩
  replace r1 : ∀ x ∈ 𝔢, ρ' x = 0 := fun x m => r1 ⟨x, c1 (d.2.2.2.1 m)⟩
  replace r2 : ∀ x ∈ U, ρ' x = ρ x := fun x m => r2 ⟨x, m⟩
  have x1 := aux_eq_lem_8464 (L := D.L) ρ' (V := 𝔢 ⊔ U) ((Submodule.forall_mem_sup _ _).2 fun a p b q => (Submodule.forall_mem_sup _ _).2
    fun a' p' b' q' => by
      rw [aux_sym_5935, add_mulVec, mulVec_add, mulVec_add, aux_iff_lem_1823.1 (d.2.2.2.1 p') b q, aux_eq_lem_10312 a b', aux_iff_lem_1823.1 (d.2.2.2.1 p) b' q']
      simp only [map_add, neg_zero, map_zero, r1 _ p, r1 _ p', r1 _ (d.1.1.1.2.1 a p a' p'), r2 _ q, r2 _ q',
        r2 _ (d.2.1.1.2.1 b q b' q'), zero_add, (r.2.2.2.1 b q).2 b' q'])
  have sl : aux_sym_9323 (S.C D) k y P ≤ aux_sym_13 (𝔢 ⊔ U) := d.2.2.1 ▸ inf_le_left
  have ul : aux_sym_13 U ≤ aux_sym_13 (𝔢 ⊔ U) := Submodule.span_mono (Set.image_mono (le_sup_right (a := 𝔢)))
  let R := reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))
  have ch : ∀ a : ℂ, a ∈ spectrum ℂ (A.map (algebraMap ℚ ℂ)) ↔ Polynomial.aeval a A.charpoly = 0 := fun a => by
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  refine aux_sym_7594 v s P hs (fun z => nd (z.mul_left _)) (t := fun x : Fin D.n × Fin D.n × Fin D.n => e x.1 x.2.1 x.2.2)
    (fun x => e2 _ _ _) A.charpoly_monic.ne_zero (fun φ f1 f2 a ha => aux_sym_216 aux_sym_5336 e1 t1 t2
      (fun s m => aux_sym_9222 s (Submodule.mem_sup_left m)) (aux_sym_6249 ρ' ℂ) (fun x p z q => x1 x (sl p) z (sl q)) (complex_eq_of_ring_hom_lem_19 ρ') φ
      (fun x m => ⟨aux_sym_472 f1 m, aux_sym_472 (fun x => φ.symm_apply_eq.2 (f1 x).symm) m⟩) (fun χ => Matrix.ext fun i j => f2 (χ, i, j))
      (A := (Algebra.ofId ℚ ℂ).mapMatrix A) ?_ (fun x p => ?_) (Matrix.ext fun i j => map_ratCast φ.symm _) ((ch a).2 ha))
    ((ch a).1 sp)
  · refine Algebra.adjoin_le (S := ((Algebra.adjoin ℂ _).restrictScalars ℚ).comap (Algebra.ofId ℚ ℂ).mapMatrix) ?_ m
    rintro _ ⟨x, p, rfl⟩
    have := Algebra.adjoin_le (S := (Algebra.adjoin ℂ (aux_sym_6249 ρ' ℂ '' aux_sym_9323 (S.C D) k y P)).comap R.symm.toAlgHom) ?_
      (aux_sym_5555 _ (R.toLinearMap ∘ₗ aux_sym_6249 ρ' ℂ) (fun x p => ⟨fun z q => (congrArg R (x1 x (ul p) z (ul q))).trans (by
        rw [map_sub, map_mul, map_mul]; rfl), fun q τ => (map_pow R (aux_sym_6249 ρ' ℂ (τ ∘ x)) 2).symm.trans (by
          rw [← complex_eq_of_ring_hom_lem_19, ← RingEquiv.mapMatrix_apply, ← map_pow, aux_sym_273 r r2 p q, map_zero, map_zero])⟩) _
        (Submodule.subset_span ⟨x, p, rfl⟩))
    · rw [← r2 x p]
      change R.symm (R (aux_sym_6249 ρ' ℂ (aux_sym_135 (aux_sym_8218 x)))) ∈ Algebra.adjoin ℂ _ at this
      rwa [R.symm_apply_apply, complex_eq_lem_268] at this
    rintro _ ⟨_, ⟨-, u⟩, rfl⟩
    obtain ⟨z, q, w, q', rfl⟩ := Submodule.mem_sup.1 u
    refine Algebra.subset_adjoin ⟨z, q, .symm ((R.symm_apply_apply (aux_sym_6249 ρ' ℂ (z + w))).trans ?_)⟩
    rw [map_add, show aux_sym_6249 ρ' ℂ w = 0 from aux_lem_4604 (W := LinearMap.ker _) (fun x m => by
      rw [LinearMap.mem_ker, complex_eq_lem_268, r1 x m, map_zero]) q', add_zero]
  · refine aux_lem_4604 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ _ ∘ₗ aux_sym_6249 ρ' ℂ) (LinearMap.mulRight ℂ _ ∘ₗ aux_sym_6249 ρ' ℂ))
      ((Submodule.forall_mem_sup _ _).2 fun a p b q => show _ * aux_sym_6249 ρ' ℂ _ = aux_sym_6249 ρ' ℂ _ * _ from ?_) (sl p)
    rw [complex_eq_lem_268, ← map_mul, ← map_mul, map_add, r1 a p, r2 b q, zero_add, cm b q]
end aux_sym_6671.aux_sym_3199.aux_sym_789
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199
open Matrix
theorem aux_lem_25689 {S : aux_sym_10109} (h_step_37381 : auxDef_6416) {D : AuxStruct54} {U₀ : aux_sym_5898 D.n} {c0 aux_sym_1771 : ℕ} (hc0 : aux_sym_4729.AuxNs619.auxDef_9656 D c0) (hct : aux_sym_4729.AuxNs619.auxDef_8302 S D U₀ aux_sym_1771) :
    aux_sym_4729.AuxNs619.auxDef_7565 S D U₀ (2 * detDef_22 D.L c0 + 4 * aux_sym_1771) := by
  have hdk := det_ne_zero_lem_9 D.L D.y₀ D.mem
  intro y hy k η aux_sym_7472 h_step_5250
  obtain ⟨p, b, s, hp, -, hb, hpb, -, hP⟩ := hct y hy k η aux_sym_7472 h_step_5250 1
  obtain ⟨p', b', s', hp', hpp', hb', h_step_55771, -, hP'⟩ := hct y hy k η aux_sym_7472 h_step_5250 p
  have hV := (hc0 y aux_sym_7472.1).2.2.1
  have hl : ∀ (l : ℕ) [Fact l.Prime], ∃ aux_sym_1749, (aux_sym_1749 = b ∨ aux_sym_1749 = b') ∧ ∃ O : ValuationSubring ℂ,
      (∀ q : ℚ, (q : ℂ) ∈ O → padicNorm l q ≤ 1) ∧ ∃ e : Fin D.n → aux_sym_5046 D.n ℂ, CompleteOrthogonalIdempotents e ∧
        (∀ χ, matrixDef_318 O ((aux_sym_1749 : ℂ) • e χ)) ∧ ∀ s ∈ aux_sym_13 (aux_sym_5578 y), ad D.L ℂ s ∈ Submodule.span ℂ (Set.range e) := by
    intro l _
    obtain ⟨P⟩ := (h_step_37381 l).1
    have hO : ∀ q : ℚ, (q : ℂ) ∈ P.O → padicNorm l q ≤ 1 := by
      intro q hq
      have h1 := (P.int (q : ℚ_[l])).1 (by rwa [map_ratCast])
      rw [Padic.eq_padicNorm] at h1
      exact_mod_cast h1
    by_cases aux_sym_2101 : l = p
    · obtain ⟨e, ⟨he, h_step_32639, 𝔱, -, -, aux_sym_2720⟩, -⟩ := hP' l P (fun h => hpp' (h.symm.trans aux_sym_2101))
      exact ⟨b', Or.inr rfl, P.O, hO, e, he, h_step_32639, fun s hs => aux_sym_2720 s (Submodule.mem_sup_right hs)⟩
    · obtain ⟨e, ⟨he, h_step_32639, 𝔱, -, -, aux_sym_2720⟩, -⟩ := hP l P aux_sym_2101
      exact ⟨b, Or.inl rfl, P.O, hO, e, he, h_step_32639, fun s hs => aux_sym_2720 s (Submodule.mem_sup_right hs)⟩
  obtain ⟨N, aux_sym_6804, h_step_41110, h_step_27890⟩ := eq_zero_of_det_submodule_lem D.L hdk (aux_sym_5578 y) c0 hV b b' hb hb' hl
  refine ⟨N, ⟨aux_sym_6804, h_step_27890⟩, ?_⟩
  have hη : 0 ≤ η := h_step_5250.1
  have hX2 : (2 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)); linarith
  have h_step_46079 : ∀ (q aux_sym_1749 : ℕ), q.Prime → (q : ℝ) * aux_sym_1749 ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ aux_sym_1771 →
      (aux_sym_1749 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ aux_sym_1771 := by
    intro q aux_sym_1749 hq h
    refine le_trans ?_ h
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
    nlinarith [Nat.cast_nonneg (α := ℝ) aux_sym_1749]
  have hK : (detDef_22 D.L c0 : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + η + 2) ^ detDef_22 D.L c0 := by
    calc (detDef_22 D.L c0 : ℝ) ≤ 2 ^ detDef_22 D.L c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hX2 _
  calc (N : ℝ) ≤ (detDef_22 D.L c0 : ℝ) ^ 2 * (b : ℝ) ^ 2 * (b' : ℝ) ^ 2 := by exact_mod_cast h_step_41110
    _ ≤ (((Module.finrank ℚ k : ℝ) + η + 2) ^ detDef_22 D.L c0) ^ 2 * (((Module.finrank ℚ k : ℝ) + η + 2) ^ aux_sym_1771) ^ 2 *
        (((Module.finrank ℚ k : ℝ) + η + 2) ^ aux_sym_1771) ^ 2 := by
        gcongr
        · exact h_step_46079 p b hp (by exact_mod_cast hpb)
        · exact h_step_46079 p' b' hp' (by exact_mod_cast h_step_55771)
    _ = ((Module.finrank ℚ k : ℝ) + η + 2) ^ (2 * detDef_22 D.L c0 + 4 * aux_sym_1771) := by ring

end aux_sym_6671.aux_sym_3199
end
end
section

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_3199
theorem aux_lem_26133 {S : aux_sym_10109} {D : AuxStruct54} {U₀ : aux_sym_5898 D.n} {aux_sym_8898 ce cc aux_sym_741 : ℕ} (hcs : aux_sym_4729.AuxNs619.auxDef_9656 D aux_sym_8898) (hce : aux_sym_4729.AuxNs619.auxDef_6674 S D ce)
    (hcc : aux_sym_4729.AuxNs619.auxDef_7565 S D U₀ cc) (hca : aux_sym_4729.AuxNs619.auxDef_2971 S D U₀ aux_sym_741) : aux_sym_4729.AuxNs619.auxDef_7109 S D U₀ (cc + ce + aux_sym_741) := by
  intro y hy k η aux_sym_7472 h_step_5250
  obtain ⟨⟨𝔢, U, h_step_31253⟩, -, -, h_step_45849⟩ := hcs y aux_sym_7472.1
  obtain ⟨N, hN, h_step_41110⟩ := hcc y hy k η aux_sym_7472 h_step_5250
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 aux_sym_7472 h_step_5250 h_step_31253.1
  obtain ⟨N'', h_step_48616, h_step_19158⟩ := hca y hy k η aux_sym_7472 h_step_5250 U 𝔢 h_step_31253
  refine ⟨N * N' * N'', (h_step_45849 𝔢 U h_step_31253).2.2 N N' N'' hN hN' h_step_48616, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_step_5250.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_step_41110 hN'le (by positivity) (pow_nonneg hX _)) h_step_19158 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))


end aux_sym_6671.aux_sym_3199
end
include B₀
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_1065
open Matrix Module aux_sym_6671.L aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_3065.B Filter
open Algebra (adjoin)
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647)
open E (AuxStruct297 aux_sym_274 aux_sym_8136)
open aux_sym_2639 (aux_decl_579 aux_sym_8252 aux_sym_5717 mvpolyMatrixAevalDef Ext)
open aux_sym_6929 (aux_sym_8736 aux_sym_10744)
open aux_sym_3065 (AuxNs6127 aux_sym_2949 auxDef_1838 numberFieldFinrankDef_77 mvpolyMatrixRingHomDef_6 auxDef_146 primeDef_80 complexDef_482 submoduleComplexFinsetDef_5 auxDef_1862)
open aux_sym_10278 (aux_sym_9701)
variable {S : aux_sym_10109} (aux_sym_3308 : mvpolyMatrixRingHomDef_6) (ne : mvpolyMatrixAevalDef) (aux_sym_4826 : auxDef_146)
include aux_sym_3308 ne aux_sym_4826
variable (aux_sym_1457 : aux_sym_8136 → auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_7536 : primeDef_80) (x : Ext S)
include aux_sym_1457 h_step_21356 aux_sym_7536 x
omit aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 x in
theorem aux_lem_25059 (I K a b b' c c' n : ℕ) (_ : I ≤ R₀) (_ : K ≤ R₀) (_ : a ≤ R₀) (_ : b ≤ R₀) (_ : b' ≤ R₀) (_ : c ≤ R₀) (_ : c' ≤ R₀)
    (_ : n ≤ R₀) : ∃ e, aux_sym_4729.AuxNs4961.aux_sym_2926 (fun _ : True => aux_le_lem_2576 I K a b b' c c' n) e ∧ e ≤ aux_sym_4729.A 30 R₀ :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (aux_le_lem_5854 (aux_sym_4811 x (aux_sym_4811 x (aux_sym_4811 x (aux_le_lem_4120 x (J.trans (aux_sym_7853 x I)) d) (aux_sym_4811 x s (aux_sym_4811 x t (aux_sym_4811 x t' (u.trans (aux_sym_7853 x K))))))
      (one_le_two.trans x')) x') c)
    aux_le_lem_4120 x p (B.trans (aux_le_lem_5854 (aux_le_lem_4120 x x' (aux_le_lem_4120 x (N.trans (aux_le_lem_5854 p c')) (N'.trans (aux_le_lem_5854 p c')))) n)), (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))⟩
end aux_sym_6671.aux_sym_3199.aux_sym_1065
end
end
section

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_1065
open Matrix Module aux_sym_6671.L aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_3065.B Filter
open Algebra (adjoin)
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647)
open E (AuxStruct297 aux_sym_274 aux_sym_8136)
open aux_sym_2639 (aux_decl_579 aux_sym_8252 aux_sym_5717 mvpolyMatrixAevalDef Ext)
open aux_sym_6929 (aux_sym_8736 aux_sym_10744)
open aux_sym_3065 (AuxNs6127 aux_sym_2949 auxDef_1838 numberFieldFinrankDef_77 mvpolyMatrixRingHomDef_6 auxDef_146 primeDef_80 complexDef_482 submoduleComplexFinsetDef_5 auxDef_1862)
open aux_sym_10278 (aux_sym_9701)
variable {S : aux_sym_10109} (aux_sym_3308 : mvpolyMatrixRingHomDef_6) (ne : mvpolyMatrixAevalDef) (aux_sym_4826 : auxDef_146)
include aux_sym_3308 ne aux_sym_4826
variable (aux_sym_1457 : aux_sym_8136 → auxDef_1838) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_7536 : primeDef_80) (x : Ext S)
include aux_sym_1457 h_step_21356 aux_sym_7536 x
theorem aux_lem_17342 (kf : aux_sym_4729.K.auxDef_9620) (aux_sym_8261 : aux_sym_4729.AuxNs4961.complexDef_350) (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (log : aux_sym_2639.auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (aux_sym_3817 : complexDef_482) (mk : auxDef_1862) (aux_sym_6360 : auxDef_13449)
    (aux_sym_734 : auxDef_6416) (aux_sym_6786 : complexDef_162) (aux_sym_5907 : auxDef_1551 S) (gen : aux_sym_8992 S) {D : AuxStruct54} {U₀ : aux_sym_5898 D.n} (i₀ : aux_sym_4729.AuxNs4961.PrimeStruct S D U₀ R₀) (e₀ : aux_sym_4729.AuxNs619.auxDef_9741 S D R₀) :
    aux_sym_9563 40 R₀ (aux_sym_4729.AuxNs619.auxDef_8302 S D U₀) := by
  have s := i₀.aux_sym_10991
  have n₀ := i₀.sz.1
  obtain ⟨r₀, r₁, _, r2, aux_sym_7269, ⟨c, c', c₂, ζ, z₀, c0, az, aux_sym_3262⟩, -⟩ := i₀.aux_sym_3262
  obtain ⟨-, ⟨c₀, c₃, aux_sym_3⟩, ⟨c₁, c₄, aux_sym_1573⟩, ⟨cp, h_step_17870, pl⟩, a, a₀, st⟩ := e₀
  obtain ⟨_, id⟩ := aux_sym_3817 D
  obtain ⟨_, aux_sym_6786⟩ := aux_sym_6786 D
  replace st := @aux_lem_8764 aux_sym_3308 ne aux_sym_4826 aux_sym_8261 D 3 _ _ st
  obtain ⟨b, b₀, aux_sym_5985⟩ : aux_sym_9563 6 R₀ (aux_sym_4729.AuxNs619.auxDef_2161 S D) := by
    obtain ⟨c, _, n, _, h⟩ := i₀.aux_sym_5212
    exact ⟨_, (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide)), @aux_lem_13987 _ _ _ _ h⟩
  replace pl := aux_lem_28079 h_step_21356 pl
  dsimp only [aux_sym_4729.AuxNs619.primeDef_52, aux_sym_4729.AuxNs619.auxDef_2161, aux_sym_4729.AuxNs619.auxDef_496, aux_sym_4729.AuxNs4961.aux_sym_2926] at st aux_sym_5985 pl
  obtain ⟨i⟩ := (aux_sym_734 3).1
  have aux_sym_7081 := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨-, -, -, -, -, -, -, f₀⟩ := kf R₀ {ζ} B₀ (by rintro _ rfl; exact z₀)
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := aux_sym_1319 F
  obtain ⟨f₁, f₂⟩ := f₀
  obtain ⟨r', r₂, r1, u'⟩ : ∃ r ≤ aux_sym_4729.A 1 R₀, 0 < r ∧ aux_sym_3065.AuxNs4222 r (aux_sym_2949 F) := ⟨_, by
    rw [Int.abs_eq_natAbs] at f₂; exact_mod_cast f₂, Int.natAbs_pos.2 (NumberField.discr_ne_zero F), (h_step_21356 F).2⟩
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  obtain ⟨e, h, e₁⟩ := aux_lem_25059 (aux_sym_4729.AuxNs4961.aux_sym_7269 (j := 10) B₀) (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀
    (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c' (D.n ^ 2) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
    (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | with_reducible (first | apply aux_sym_4729.AuxNs4961.ad B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_255 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_9569 B₀ | apply aux_sym_4729.AuxNs4961.aux_sym_3081 B₀ | apply aux_sym_4729.AuxNs619.aux_decl_298) | exact aux_sym_4729.AuxNs4961.aux_sym_2745 B₀ (by decide))
  refine ⟨e, e₁.trans_eq aux_sym_4729.AuxNs4961.aux_eq_lem_6854, fun y hy k η hi' hh' p₀ => ?_⟩
  obtain ⟨k₀, _, aux_sym_2730, hi, hh, aux_sym_6987⟩ := aux_sym_3 y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have aux_sym_5940 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) aux_sym_2730
  generalize hX : finrank ℚ k + η + 2 = X at aux_sym_6987 ⊢
  have aux_sym_9368 : 2 ≤ X := by linarith
  have aux_sym_9616 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 aux_sym_5940]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := aux_sym_5985 R _ _ hi hh M0 aux_sym_9616 ((aux_sym_7853 aux_sym_9368 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, aux_sym_6612, aux_sym_1252, aux_sym_1573⟩ := aux_sym_1573 y k₀ _ hi hh
  have o : AuxNs231 (K R (3 ^ 2 * r₀) ⊓ (aux_sym_2949 F).subgroupOf (aux_sym_2949 k₀)) := (aux_lem_21872 R M0).aux_decl_208 ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912⟩ := st R i.j _ (inf_le_left.trans (aux_sym_8480 (dvd_mul_right _ _))) (o.aux_sym_204 h_step_21356)
  have aux_sym_5270 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_7089, aux_sym_9087, aux_sym_4226⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.aux_decl_208 (aux_lem_21872 R (pow_pos three_pos j))).mono aux_sym_6135) (of_subgroup_lem_13 (h_step_21356 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      aux_sym_6135 ⟨⟨aux_sym_8480 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        aux_sym_8480 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have aux_sym_838 := aux_lt_lem_149 w aux_sym_5404 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, aux_sym_1112⟩ := mul_mem a1 (a2' aux_sym_8407)
  replace aux_sym_1912 := aux_sym_1912 g aux_sym_8407
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, aux_sym_3262, -, ce, -⟩ := aux_sym_3262 p w y γ aux_sym_6691 (aux_sym_7269 y hi.1 hy) ((aux_iff_lem_1104 (by omega) mk).1 (aux_sym_8480 (dvd_mul_left _ _) m1))
    (by omega) (aux_sym_9087 ▸ aux_iff_lem_440.1 aux_sym_1112 _ aux_sym_7081) (aux_sym_1573 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) aux_sym_5404) (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2)) (aux_sym_9087 ▸ mk)
  obtain ⟨θ, e1, e2, aux_sym_7858, ⟨n, n1, j', aux_sym_6544⟩, n', aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := ce x.ar.1
  obtain ⟨aux_sym_1305, -, g1, g2, ⟨_, -, aux_sym_8244⟩, -⟩ := aux_sym_3262.frob
  have aux_sym_403 : aux_sym_4062 δ *ᵥ z = z := aux_lem_31391 (W := (aux_sym_4062 δ).mulVecLin.eqLocus .id).2 (fun a h => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (g2 a h))) aux_sym_3262.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (aux_sym_4062 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aux_mem_lem_1247 (Rat.castHom ℝ) e1) ((aux_sym_6929.AuxNs1318.aux_lem_29620 (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) aux_sym_403)).symm
  obtain ⟨sep, -⟩ := id z aux_sym_3262.tor.1.1 θ n n' (p ^ j') aux_sym_7858.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_52353 D).1 𝔱 δ (Submodule.ext fun b =>
      aux_iff_lem_1823.trans (aux_sym_3262.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 aux_sym_8244.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) aux_sym_6544 aux_sym_9071 aux_sym_9878
  obtain ⟨β, 𝒮, h_step_31829, h_step_39726, h_step_6302, h_step_31205⟩ := small a2 w.hp.1 (aux_sym_10142 aux_sym_3262.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (aux_sym_4062 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((aux_sym_6929.AuxNs1318.aux_lem_29620 (Rat.castHom ℝ) aux_sym_7858.1).aux_sym_9261 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ aux_sym_6544.2.1.isUnit.map _)))) sep aux_sym_6544 aux_sym_9071 aux_sym_9878
  refine ⟨p, β, 𝒮, w.hp.1, aux_sym_7089, h_step_31829, ?_, h_step_6302, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at aux_sym_4226
    refine h X _ _ _ _ _ _ _ _ _ _ aux_sym_9368 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (aux_sym_1252.trans (aux_le_lem_5854 aux_sym_9616 c₁))
      (Real.log_le_self (by positivity)) aux_sym_4226 (by exact_mod_cast n1) (by exact_mod_cast aux_sym_1186) h_step_39726
    exact_mod_cast aux_sym_6438.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (aux_ne_zero_lem_1136 R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (h_step_21356 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := aux_sym_7536 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk aux_sym_3262
  obtain ⟨W, -, aux_sym_3055, -, aux_sym_9490, -⟩ := t l lp
  obtain ⟨W', -, aux_sym_4648, -, aux_sym_2875, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, aux_sym_5719, aux_sym_3314, v6⟩ := h_step_31205 l P W lp aux_sym_3055.1.1 aux_sym_3055.2.1 aux_sym_3055.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (aux_ne_zero_lem_1136 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := complex_lt_of_log_lem aux_sym_6360 P log h
  rw [← pow_mul, ← pow_mul] at aux_sym_1492 aux_sym_4257
  replace aux_sym_1492 := aux_mem_lem_1535 (v6 _ (pow_mem (aux_mem_lem_1247 (Rat.castHom ℂ) e2) _) _ (aux_sym_4688 P.j aux_sym_9490 (m * m'))) aux_sym_1492
  have aux_sym_4537 := complex_le_lem_33 aux_sym_6360 P (le_of_ring_hom_prime_lem_5 aux_sym_3308 ne aux_sym_4826 aux_sym_1457 h_step_21356 aux_sym_7536 x s hy R i.j hi hh aux_sym_1912 l P.j)
  rw [← aux_sym_1023 i.j aux_sym_4826 (aux_sym_8480 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 aux_sym_1305) (mul_pos o o')), aux_sym_5659 _ aux_sym_4648 aux_sym_2875, ← aux_sym_5659 P.j aux_sym_3055 aux_sym_9490] at aux_sym_4537
  rw [← (aux_sym_5907 D y k₀ l P hi).2.2 k aux_sym_2730 inferInstance] at aux_sym_1323 aux_sym_4537
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := aux_sym_6786 y hi.1
  obtain ⟨hu, aux_sym_6682, -⟩ := aux_sym_5907 D y k l P hi'
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨h_step_6848, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := complex_le_of_submodule_lem hu aux_sym_6682 rfl aux_sym_5336 aux_sym_5555 s1 s2 aux_sym_1323 (v1.aux_decl_157 aux_sym_1492) fun b q => (aux_sym_4537 b q).trans (complex_le_of_matrix_lem_3 aux_sym_4257)
  exact ⟨ε, ⟨v2, v3, h_step_6848, aux_sym_7014, aux_sym_619, fun s q => aux_sym_3314 _ (aux_mem_lem_1535 aux_sym_1492 (aux_sym_2634 s q))⟩, aux_sym_5719⟩
end aux_sym_6671.aux_sym_3199.aux_sym_1065
end
end
