import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
open ArtinGaloisNs1868.V Polynomial IntermediateField IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def wittWittMvpolyDef (W : ValuationSubring K) (f : L) : W[X] →+* L :=
  (aeval f : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom (algebraMap W K))

theorem artin_galois_eq_lem_4312 (f : L) (P : W[X]) : wittWittMvpolyDef W f P = aeval f (P.map (algebraMap W K)) := rfl

def artin_galois_eventually_lem_124 (W : ValuationSubring K) (f : L) : W[X] →+* K⟮f⟯ :=
  (aeval (AdjoinSimple.gen K f) : K[X] →ₐ[K] K⟮f⟯).toRingHom.comp (mapRingHom (algebraMap W K))

theorem artin_galois_mem_lem_930 (f : L) (P : W[X]) : (artin_galois_eventually_lem_124 W f P : L) = wittWittMvpolyDef W f P :=
  (aeval_algHom_apply K⟮f⟯.val (AdjoinSimple.gen K f) (P.map (algebraMap W K))).symm

theorem artin_galois_mem_lem_364 (V : Comp2 L W) {f : L} (hf : f ∈ V.V) (P : W[X]) :
    wittWittMvpolyDef W f P ∈ V.V ∧ V.zmodZmodDef (wittWittMvpolyDef W f P) = aeval (V.zmodZmodDef f) (P.map (residue W)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [V.zmod_le_lem_42 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a =>
    have h1 : wittWittMvpolyDef W f (monomial n a) = algebraMap K L a * f ^ n := by
      rw [artin_galois_eq_lem_4312, Polynomial.map_monomial, aeval_monomial]; rfl
    have ha : algebraMap K L a ∈ V.V := (V.above a).2 a.2
    rw [h1, Polynomial.map_monomial, aeval_monomial]
    refine ⟨mul_mem ha (pow_mem hf n), ?_⟩
    rw [V.zmod_le_lem_74 ha (pow_mem hf n), V.abs_sum_le_lem_66 hf, V.val_iff_lem_208]

theorem sum_eq_lem_1344 (V : Comp2 L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    (∑ i ∈ s, g i) ∈ V.V ∧ V.zmodZmodDef (∑ i ∈ s, g i) = ∑ i ∈ s, V.zmodZmodDef (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp [V.core_arithmetic_eq_zero_lem_196]⟩
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem h1 h2.1, by rw [V.zmod_le_lem_42 h1 h2.1, h2.2]⟩

theorem artin_galois_ne_zero_lem_390 (V : Comp2 L W) {f : L} (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.zmodZmodDef f))
    {P : W[X]} (hP : P.map (residue W) ≠ 0) : V.zmodZmodDef (wittWittMvpolyDef W f P) ≠ 0 := by
  rw [(artin_galois_mem_lem_364 V hf P).2]; exact fun h => hT ⟨_, hP, h⟩

theorem artin_galois_eq_zero_of_matrix_det_lem_2 {f : L} {d : ℕ} (β : Module.Basis (Fin d) K⟮f⟯ L) (p : Matrix (Fin d) (Fin d) W[X])
    (hp : ∀ a a', IsMatrixLinearEqPred782 f (β a * β a') ((p a a').map (algebraMap W K)))
    (V : Comp2 L W) (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.zmodZmodDef f))
    (hD : p.det.map (residue W) ≠ 0) (hβ : ∀ a, β a ∈ V.V) {w : L} (hw : w ∈ V.V) (q : Fin d → W[X])
    (hq : ∀ a, IsMatrixLinearEqPred782 f (w * β a) ((q a).map (algebraMap W K))) (polynomial_rings_eq_lem_1442 : ∀ a, (q a).map (residue W) = 0) :
    V.zmodZmodDef w = 0 := by
  classical
  set ι := artin_galois_eventually_lem_124 W f with hι
  have matrix_linear_mem_lem_1702 : ∀ a a', Algebra.trace K⟮f⟯ L (β a * β a') = ι (p a a') := fun a a' =>
    Subtype.ext ((hp a a').trans (artin_galois_mem_lem_930 f _).symm)
  have polynomial_rings_le_lem_1402 : ∀ a, Algebra.trace K⟮f⟯ L (w * β a) = ι (q a) := fun a =>
    Subtype.ext ((hq a).trans (artin_galois_mem_lem_930 f _).symm)
  set c := β.repr w with hc
  have hw' : w = ∑ a, c a • β a := (β.sum_repr w).symm
  have h1 : ∀ a', ι (q a') = ∑ a, ι (p a a') * c a := fun a' => by
    rw [← polynomial_rings_le_lem_1402, hw', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, matrix_linear_mem_lem_1702, smul_eq_mul, mul_comm]
  set M : Matrix (Fin d) (Fin d) K⟮f⟯ := (p.map ι).transpose with hM
  have h_ne_zero_hyp_806 : M.mulVec (fun a => c a) = fun a' => ι (q a') := funext fun a' => by
    rw [h1]; rfl
  have h2 : (ι p.det) • (fun a => c a) = fun a => ι (∑ a', p.transpose.adjugate a a' * q a') := by
    have e1 : M.adjugate.mulVec (M.mulVec (fun a => c a)) = M.det • (fun a => c a) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : M.det = ι p.det := by
      rw [hM, Matrix.det_transpose, RingHom.map_det]; rfl
    have matrix_linear_eq_lem_9940 : M.adjugate = p.transpose.adjugate.map ι := by
      rw [hM, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [← e2, ← e1, h_ne_zero_hyp_806, matrix_linear_eq_lem_9940]
    funext a
    simp [Matrix.mulVec, dotProduct, map_sum]
  set R : Fin d → W[X] := fun a => ∑ a', p.transpose.adjugate a a' * q a' with hR
  have h3 : wittWittMvpolyDef W f p.det * w = ∑ a, wittWittMvpolyDef W f (R a) * β a := by
    conv_lhs => rw [hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Algebra.smul_def, ← mul_assoc, ← artin_galois_mem_lem_930, ← artin_galois_mem_lem_930]
    change ((ι p.det : K⟮f⟯) : L) * ((c a : K⟮f⟯) : L) * β a = _
    rw [← IntermediateField.coe_mul, this]
  have h_step_hyp_14068 : ∀ a, (R a).map (residue W) = 0 := fun a => by
    simp [hR, Polynomial.map_sum, Polynomial.map_mul, polynomial_rings_eq_lem_1442]
  have hD' := artin_galois_mem_lem_364 V hf p.det
  have hlhs := V.zmod_le_lem_74 hD'.1 hw
  rw [h3] at hlhs
  have h_abs_hyp_36 : ∀ a, wittWittMvpolyDef W f (R a) * β a ∈ V.V ∧ V.zmodZmodDef (wittWittMvpolyDef W f (R a) * β a) = 0 := fun a => by
    have hr := artin_galois_mem_lem_364 V hf (R a)
    refine ⟨mul_mem hr.1 (hβ a), ?_⟩
    rw [V.zmod_le_lem_74 hr.1 (hβ a), hr.2, h_step_hyp_14068, map_zero, zero_mul]
  rw [(sum_eq_lem_1344 V _ _ fun a _ => (h_abs_hyp_36 a).1).2, Finset.sum_eq_zero fun a _ => (h_abs_hyp_36 a).2] at hlhs
  exact (mul_eq_zero.1 hlhs.symm).resolve_left (artin_galois_ne_zero_lem_390 V hf hT hD)

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs1648
