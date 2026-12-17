import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs3682
open aux_sym_6463.V Polynomial IntermediateField IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

def aux_sym_1036 (W : ValuationSubring K) (f : L) : W[X] →+* L :=
  (aeval f : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom (algebraMap W K))

theorem aeval_eq_of_poly_lem_20 (f : L) (P : W[X]) : aux_sym_1036 W f P = aeval f (P.map (algebraMap W K)) := rfl

def aux_sym_7362 (W : ValuationSubring K) (f : L) : W[X] →+* K⟮f⟯ :=
  (aeval (AdjoinSimple.gen K f) : K[X] →ₐ[K] K⟮f⟯).toRingHom.comp (mapRingHom (algebraMap W K))

theorem eq_of_poly_lem_198 (f : L) (P : W[X]) : (aux_sym_7362 W f P : L) = aux_sym_1036 W f P :=
  (aeval_algHom_apply K⟮f⟯.val (AdjoinSimple.gen K f) (P.map (algebraMap W K))).symm

theorem aeval_eq_of_poly_lem_15 (V : AuxNs5 L W) {f : L} (hf : f ∈ V.V) (P : W[X]) :
    aux_sym_1036 W f P ∈ V.V ∧ V.aux_sym_27 (aux_sym_1036 W f P) = aeval (V.aux_sym_27 f) (P.map (residue W)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [V.aux_sym_3771 hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a =>
    have h1 : aux_sym_1036 W f (monomial n a) = algebraMap K L a * f ^ n := by
      rw [aeval_eq_of_poly_lem_20, Polynomial.map_monomial, aeval_monomial]; rfl
    have ha : algebraMap K L a ∈ V.V := (V.above a).2 a.2
    rw [h1, Polynomial.map_monomial, aeval_monomial]
    refine ⟨mul_mem ha (pow_mem hf n), ?_⟩
    rw [V.aux_sym_6601 ha (pow_mem hf n), V.aux_eq_lem_5221 hf, V.aux_sym_4371]

theorem sum_lem_128 (V : AuxNs5 L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    (∑ i ∈ s, g i) ∈ V.V ∧ V.aux_sym_27 (∑ i ∈ s, g i) = ∑ i ∈ s, V.aux_sym_27 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zero_mem _, by simp [V.aux_sym_2057]⟩
  | insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨add_mem h1 h2.1, by rw [V.aux_sym_3771 h1 h2.1, h2.2]⟩

theorem ne_zero_of_poly_lem_15 (V : AuxNs5 L W) {f : L} (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.aux_sym_27 f))
    {P : W[X]} (hP : P.map (residue W) ≠ 0) : V.aux_sym_27 (aux_sym_1036 W f P) ≠ 0 := by
  rw [(aeval_eq_of_poly_lem_15 V hf P).2]; exact fun h => hT ⟨_, hP, h⟩

theorem eq_zero_of_poly_matrix_lem_4 {f : L} {d : ℕ} (β : Module.Basis (Fin d) K⟮f⟯ L) (p : Matrix (Fin d) (Fin d) W[X])
    (hp : ∀ a a', polyTraceAevalDef f (β a * β a') ((p a a').map (algebraMap W K)))
    (V : AuxNs5 L W) (hf : f ∈ V.V) (hT : Transcendental (ResidueField W) (V.aux_sym_27 f))
    (hD : p.det.map (residue W) ≠ 0) (hβ : ∀ a, β a ∈ V.V) {w : L} (hw : w ∈ V.V) (q : Fin d → W[X])
    (hq : ∀ a, polyTraceAevalDef f (w * β a) ((q a).map (algebraMap W K))) (aux_sym_2439 : ∀ a, (q a).map (residue W) = 0) :
    V.aux_sym_27 w = 0 := by
  classical
  set ι := aux_sym_7362 W f with hι
  have aux_sym_6778 : ∀ a a', Algebra.trace K⟮f⟯ L (β a * β a') = ι (p a a') := fun a a' =>
    Subtype.ext ((hp a a').trans (eq_of_poly_lem_198 f _).symm)
  have aux_sym_8012 : ∀ a, Algebra.trace K⟮f⟯ L (w * β a) = ι (q a) := fun a =>
    Subtype.ext ((hq a).trans (eq_of_poly_lem_198 f _).symm)
  set c := β.repr w with hc
  have hw' : w = ∑ a, c a • β a := (β.sum_repr w).symm
  have h1 : ∀ a', ι (q a') = ∑ a, ι (p a a') * c a := fun a' => by
    rw [← aux_sym_8012, hw', Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul, aux_sym_6778, smul_eq_mul, mul_comm]
  set M : Matrix (Fin d) (Fin d) K⟮f⟯ := (p.map ι).transpose with hM
  have h_step_22929 : M.mulVec (fun a => c a) = fun a' => ι (q a') := funext fun a' => by
    rw [h1]; rfl
  have h2 : (ι p.det) • (fun a => c a) = fun a => ι (∑ a', p.transpose.adjugate a a' * q a') := by
    have e1 : M.adjugate.mulVec (M.mulVec (fun a => c a)) = M.det • (fun a => c a) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 : M.det = ι p.det := by
      rw [hM, Matrix.det_transpose, RingHom.map_det]; rfl
    have aux_sym_7858 : M.adjugate = p.transpose.adjugate.map ι := by
      rw [hM, ← Matrix.transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]; rfl
    rw [← e2, ← e1, h_step_22929, aux_sym_7858]
    funext a
    simp [Matrix.mulVec, dotProduct, map_sum]
  set R : Fin d → W[X] := fun a => ∑ a', p.transpose.adjugate a a' * q a' with hR
  have h3 : aux_sym_1036 W f p.det * w = ∑ a, aux_sym_1036 W f (R a) * β a := by
    conv_lhs => rw [hw', Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Algebra.smul_def, ← mul_assoc, ← eq_of_poly_lem_198, ← eq_of_poly_lem_198]
    change ((ι p.det : K⟮f⟯) : L) * ((c a : K⟮f⟯) : L) * β a = _
    rw [← IntermediateField.coe_mul, this]
  have h_step_12408 : ∀ a, (R a).map (residue W) = 0 := fun a => by
    simp [hR, Polynomial.map_sum, Polynomial.map_mul, aux_sym_2439]
  have hD' := aeval_eq_of_poly_lem_15 V hf p.det
  have hlhs := V.aux_sym_6601 hD'.1 hw
  rw [h3] at hlhs
  have h_step_12338 : ∀ a, aux_sym_1036 W f (R a) * β a ∈ V.V ∧ V.aux_sym_27 (aux_sym_1036 W f (R a) * β a) = 0 := fun a => by
    have hr := aeval_eq_of_poly_lem_15 V hf (R a)
    refine ⟨mul_mem hr.1 (hβ a), ?_⟩
    rw [V.aux_sym_6601 hr.1 (hβ a), hr.2, h_step_12408, map_zero, zero_mul]
  rw [(sum_lem_128 V _ _ fun a _ => (h_step_12338 a).1).2, Finset.sum_eq_zero fun a _ => (h_step_12338 a).2] at hlhs
  exact (mul_eq_zero.1 hlhs.symm).resolve_left (ne_zero_of_poly_lem_15 V hf hT hD)

end aux_sym_5167.AuxNs99.AuxNs3682
