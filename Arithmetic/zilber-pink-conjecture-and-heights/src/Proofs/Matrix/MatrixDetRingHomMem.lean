import Proofs.Matrix.MatrixLinearMapComplexEq10
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.Matrix.MatrixDetRingHomEq25
import Proofs.Measure.MeasurableMeasureIntegrable162
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleIff4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64.aux_sym_5200
open Matrix Filter Topology aux_sym_6671.L aux_sym_6671.aux_sym_4702
open NormedSpace (exp)
open aux_sym_10665 (aux_sym_4497)

section
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {C : Submonoid 𝔸}
  (cl : IsClosed (C : Set 𝔸))
include cl
theorem aux_decl_235 {c : ℝ → 𝔸} {X : 𝔸} (d : HasDerivAt c X 0) (e : c 0 = exp 0) (m : ∀ᶠ t in 𝓝 0, c t ∈ C) : exp X ∈ C := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have k := (h.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm).tendsto_slope_zero_right
  simp only [Function.comp, e, h.localInverse_apply_image, sub_zero, zero_add] at k
  have t := (tendsto_nat_floor_div_atTop.comp tendsto_inv_nhdsGT_zero).smul k
  rw [one_smul] at t
  refine cl.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto X).comp t) ?_
  filter_upwards [(m.and ((e ▸ d.continuousAt.tendsto).eventually h.eventually_right_inverse)).filter_mono nhdsWithin_le_nhds,
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_gt_atTop 0] with i a b
  simp only [Function.comp, smul_smul, div_mul_cancel₀ _ b.ne', Nat.cast_smul_eq_nsmul, NormedSpace.exp_nsmul, a.2]
  exact pow_mem a.1 _
theorem exp_mem_of_eventually_nhds_lem {A : 𝔸} (m : ∀ᶠ t : ℝ in 𝓝 0, Ring.inverse (1 - t • A) * (1 + t • A) ∈ C) : exp (A + A) ∈ C := by
  have a := (hasDerivAt_id (0 : ℝ)).smul_const A
  have b := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : 𝔸ˣ)).comp_hasDerivAt_of_eq 0 (a.const_sub 1) (by simp)
  exact aux_decl_235 cl (by simpa using b.fun_mul (a.const_add 1)) (by simp) m
end

section
variable {n : ℕ} {L : MatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] {A : aux_sym_5046 n R}
def aux_sym_1371 (A : aux_sym_5046 n R) : aux_sym_5046 n R := (1 - A)⁻¹ * (1 + A)
variable (L R) in
def AuxNs1927 : Prop := ∀ x u v, ad L R x *ᵥ ad L R (ad L R x *ᵥ u) *ᵥ ad L R x *ᵥ v = 0
theorem aux_decl_282 (τ : R →+* S) (v : aux_sym_3583 n R) : ad L S (τ ∘ v) = (ad L R v).map τ := by ext; simp [ad, Matrix.sum_apply]
theorem AuxNs1927.aux_sym_9054 (h : AuxNs1927 L S) (τ : R →+* S) (i : Function.Injective τ) : AuxNs1927 L R := fun x u v => funext fun k => i (by
  have m : ∀ a b : aux_sym_3583 n R, ad L S (τ ∘ a) *ᵥ (τ ∘ b) = τ ∘ (ad L R a *ᵥ b) := fun a b => funext fun k => by
    rw [aux_decl_282]; exact (τ.map_mulVec _ _ k).symm
  have := congrFun (h (τ ∘ x) (τ ∘ u) (τ ∘ v)) k
  simp only [m] at this
  exact this.trans (map_zero τ).symm)
theorem eq_of_det_lem_18 (u : IsUnit (1 - A).det) : (1 - A) * aux_sym_1371 A = 1 + A := mul_nonsing_inv_cancel_left _ _ u
theorem eq_of_det_lem_23 (u : IsUnit (1 - A).det) {B C : aux_sym_5046 n R} (h : (1 - A) * B = (1 - A) * C) : B = C :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel h
theorem aux_eq_lem_12740 (u : IsUnit (1 - A).det) (u' : IsUnit (1 - -A).det) : aux_sym_1371 A * aux_sym_1371 (-A) = 1 := eq_of_det_lem_23 u (by
  rw [← mul_assoc, eq_of_det_lem_18 u, ← sub_neg_eq_add, eq_of_det_lem_18 u', mul_one, sub_eq_add_neg])
theorem aux_lem_18201 (u : IsUnit (1 - A).det) {B : aux_sym_5046 n R} (h : B * A = A * B) : aux_sym_1371 A * B = B * aux_sym_1371 A := eq_of_det_lem_23 u (by
  rw [← mul_assoc, eq_of_det_lem_18 u, ← mul_assoc, show (1 - A) * B = B * (1 - A) by rw [sub_mul, mul_sub, h, one_mul, mul_one],
    mul_assoc, eq_of_det_lem_18 u, add_mul, mul_add, h, one_mul, mul_one])
theorem det_eq_of_ring_hom_lem_2 (τ : R →+* S) : (1 - A.map τ).det = τ (1 - A).det := by rw [τ.map_det, map_sub, map_one]; rfl
theorem eq_of_det_ring_hom_lem (u : IsUnit (1 - A).det) (τ : R →+* S) : (aux_sym_1371 A).map τ = aux_sym_1371 (A.map τ) := by
  have u' : IsUnit (1 - A.map τ).det := det_eq_of_ring_hom_lem_2 τ ▸ u.map τ
  have := congrArg τ.mapMatrix (eq_of_det_lem_18 u)
  rw [map_mul, map_sub, map_add, map_one] at this
  exact eq_of_det_lem_23 u' (this.trans (eq_of_det_lem_18 u').symm)
theorem aux_lem_7636 (h : AuxNs1927 L R) {x : aux_sym_3583 n R} (u : IsUnit (1 - ad L R x).det) : aux_sym_6671.L.aux_sym_10576 L (aux_sym_1371 (ad L R x)) := fun a => by
  have s : ∀ a, ∃ b, a = (1 - ad L R x) *ᵥ b := fun a => ⟨(1 - ad L R x)⁻¹ *ᵥ a, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  have r : aux_sym_1371 (ad L R x) * (1 - ad L R x) = 1 + ad L R x := (aux_lem_18201 u (by noncomm_ring)).trans (eq_of_det_lem_18 u)
  refine eq_of_det_lem_23 u (ext_iff_mulVec.2 fun b => ?_)
  obtain ⟨a, rfl⟩ := s a
  obtain ⟨b, rfl⟩ := s b
  rw [← mul_assoc, eq_of_det_lem_18 u, mulVec_mulVec a, r, ← mul_assoc, mulVec_mulVec b (_ * _ * _), mul_assoc (_ * _), r]
  simp only [← mulVec_mulVec, sub_mulVec, add_mulVec, one_mulVec, aux_sym_5935, aux_sym_6328, mulVec_add, mulVec_sub, h x a b]
  rw [aux_sym_211 x a b]
  abel
end

theorem continuous_lem_152 {n : ℕ} {A : aux_sym_5046 n ℝ} (u : IsUnit (1 - A).det) : ContinuousAt aux_sym_1371 A :=
  ((continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt u.unit)).comp (f := fun A => 1 - A) (by fun_prop)).mul (by fun_prop)

open scoped Matrix.Norms.Operator in
theorem exp_mem_of_submonoid_eventually_lem {n : ℕ} {C : Submonoid (aux_sym_5046 n ℝ)} (cl : IsClosed (C : Set (aux_sym_5046 n ℝ))) {A : aux_sym_5046 n ℝ}
    (m : ∀ᶠ t : ℝ in 𝓝 0, aux_sym_1371 (t • A) ∈ C) : exp (A + A) ∈ C := exp_mem_of_eventually_nhds_lem cl (by simpa only [aux_sym_1371, nonsing_inv_eq_ringInverse] using m)

theorem aux_lem_168 (gp : aux_sym_10278.auxDef_144) {D : AuxStruct54} (h : AuxNs1927 D.L ℂ) (S : Submonoid (aux_sym_5046 D.n ℝ)) (hS : ∀ x d, IsUnit (1 - ad D.L ℚ x).det →
    AuxNs6498.aux_sym_10430 D D d (aux_sym_1371 (ad D.L ℚ x)) → (aux_sym_1371 (ad D.L ℚ x)).map (Rat.castHom ℝ) ∈ S) (v : aux_sym_3583 D.n ℝ) :
    exp (ad D.L ℝ v) ∈ closure (S : Set (aux_sym_5046 D.n ℝ)) := by
  have hr := h.aux_sym_9054 Complex.ofRealHom Complex.ofReal_injective
  have hq := hr.aux_sym_9054 (Rat.castHom ℝ) Rat.cast_injective
  have c : Continuous (ad D.L ℝ) := (aux_sym_5248 D.L ℝ).continuous_of_finiteDimensional
  have aux_sym_6568 : ∀ {p : aux_sym_3583 D.n ℝ → Prop}, (∀ᶠ x in 𝓝 0, p x) → ∀ᶠ x in 𝓝 0, p x ∧ p (-x) := fun e =>
    e.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually e)
  have e1 : ∀ᶠ x in 𝓝 0, IsUnit (1 - ad D.L ℝ x).det :=
    (((continuous_const.sub c).matrix_det.continuousAt (x := 0)).eventually_ne (by simp [aux_eq_zero_lem_1359])).mono fun _ => Ne.isUnit
  have e2 : ∀ᶠ x in 𝓝 0, aux_sym_4497 D (aux_sym_1371 (ad D.L ℝ x)) := by
    have t : Tendsto (fun x => aux_sym_1371 (ad D.L ℝ x)) (𝓝 0) (𝓝[{g | N.AuxNs120 D g}] 1) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [aux_eq_zero_lem_1359, aux_sym_1371, Function.comp_def] using ((continuous_lem_152 e1.self_of_nhds).comp c.continuousAt).tendsto, (aux_sym_6568 e1).mono fun x a =>
        ⟨isUnit_det_of_right_inverse (aux_eq_lem_12740 a.1 (aux_eq_lem_14178 (L := D.L) x ▸ a.2)), aux_lem_7636 hr a.1⟩⟩
    exact (t.eventually ((gp D).2.2.2.1 _ univ_mem)).mono fun x ⟨w, _, e⟩ => e ▸ ((gp D).2.2.1 _ ((gp D).2.1 w)).1
  have aux_sym_7858 : ∀ᶠ x in 𝓝 0, aux_sym_1371 (ad D.L ℝ x) ∈ S.topologicalClosure := by
    refine (aux_sym_6568 (e1.and e2)).eventually_nhds.mono fun x a => mem_closure_of_frequently_of_tendsto
      (((mem_closure_iff_frequently.1 (DenseRange.piMap (fun _ => Rat.denseRange_cast (𝕜 := ℝ)) x)).and_eventually a).mono ?_)
      ((continuous_lem_152 a.self_of_nhds.1.1).comp c.continuousAt).tendsto
    rintro _ ⟨⟨q, rfl⟩, b⟩
    have k : ∀ q : aux_sym_3583 D.n ℚ, IsUnit (1 - ad D.L ℝ (Rat.castHom ℝ ∘ q)).det ∧ aux_sym_4497 D (aux_sym_1371 (ad D.L ℝ (Rat.castHom ℝ ∘ q))) →
        IsUnit (1 - ad D.L ℚ q).det ∧ D.Hom D (aux_sym_1371 (ad D.L ℚ q)) := fun q b => by
      rw [aux_decl_282, det_eq_of_ring_hom_lem_2, isUnit_map_iff] at b
      exact ⟨b.1, aux_lem_7636 hq b.1, (eq_of_det_ring_hom_lem b.1 (Rat.castHom ℝ) ▸ b.2.2 :)⟩
    obtain ⟨u, a1⟩ := k q b.1
    obtain ⟨u', a2⟩ := k (-q) (by rw [show Rat.castHom ℝ ∘ (-q) = -(Rat.castHom ℝ ∘ q) from funext fun _ => map_neg _ _]; exact b.2)
    rw [aux_eq_lem_14178] at u' a2
    obtain ⟨d, hd⟩ := aux_sym_6671.aux_sym_7922.aux_exists_lem_109 a1 a2 (mul_eq_one_comm.1 (aux_eq_lem_12740 u u')) (aux_eq_lem_12740 u u')
    have := hS q d u hd
    rwa [eq_of_det_ring_hom_lem u, ← aux_decl_282] at this
  have := exp_mem_of_submonoid_eventually_lem S.isClosed_topologicalClosure (A := ad D.L ℝ ((2 : ℝ)⁻¹ • v)) (by
    simp only [← aux_sym_8511]
    exact ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (zero_smul ℝ ((2 : ℝ)⁻¹ • v))).eventually aux_sym_7858)
  rwa [← aux_sym_5935, ← two_smul ℝ, smul_inv_smul₀ two_ne_zero] at this

theorem aux_lem_1216 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (ch : N.aux_sym_8136) (gp : aux_sym_10278.auxDef_144) (aux_sym_1168 : aux_sym_3000.aux_sym_10087) : auxDef_13972 :=
    fun D 𝔱 ρ C M T o m one M0 aux_sym_7414 is => by
  have aux_sym_3129 : D.y₀ ∈ D.X := one.1.1.1
  obtain ⟨x, hx, rat⟩ : ∃ x, o.pr x = D.y₀ ∧ m.AuxNs243 aux_sym_4014 x := by
    obtain ⟨a, e, h, -⟩ := is.aux_sym_7313
    obtain ⟨s, hs⟩ := h (o.sec D.y₀)
    rw [(o.sc _ aux_sym_3129).1, show AuxNs6498.aux_sym_79 (D := D) (D' := D) 1 D.y₀ = D.y₀ by simp [AuxNs6498.aux_sym_79]] at hs
    by_cases z : ∀ i, T.ev (o.sec D.y₀) (m.z i) = 0
    · exact ⟨_, (o.sc _ aux_sym_3129).1, fun i => z i ▸ zero_mem _⟩
    obtain ⟨i₀, z⟩ := not_forall.1 z
    refine ⟨(Units.mk0 _ z)⁻¹ • o.sec D.y₀, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc _ aux_sym_3129).1, fun i => ?_⟩
    rw [show T.ev _ (m.z i) = _ * T.ev _ (m.z i) from m.aux_sym_7014 i _ _, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_div, hs i, hs i₀,
      mul_div_mul_left _ _ (left_ne_zero_of_mul (hs i₀ ▸ z)), ← Finset.prod_div_distrib]
    exact prod_mem fun j _ => aux_sym_2902.AuxStruct26.aux_lem_6553 aux_sym_1524 aux_sym_1033 aux_sym_9575 C M0 aux_sym_7414 (aux_sym_1168 D _ 𝔱 one.1).1 _ _
  refine ⟨x, hx, rat, fun d f hf h => ?_⟩
  have aux_sym_3843 : ∀ x, o.pr x ∈ D.X := fun x => o.im.1.le ⟨x, rfl⟩
  have aux_sym_7014 : ∀ x, T.ev x f = 0 ↔ T.ev (o.sec (o.pr x)) f = 0 := fun x => by
    obtain ⟨s, e⟩ := (o.im.2 _ x).1 (o.sc _ (aux_sym_3843 x)).1
    nth_rewrite 1 [e]
    rw [show T.ev (s • _) f = _ * T.ev _ f from hf s _, mul_eq_zero_iff_left (pow_ne_zero d s.ne_zero)]
  have cont : ContinuousOn (fun y => T.ev (o.sec y) f) D.X := by
    obtain ⟨A, a, b⟩ := T.aux_sym_10587 f
    obtain ⟨N, p, q⟩ := (o.op A).1 a
    obtain ⟨φ, c, e⟩ := ((o.aux_sym_4243 N d (fun y => T.ev (o.sec y) f) p).2 ⟨1, fun _ => 1, fun _ => f, fun _ => ⟨hf, fun g γ r e => b g (q g γ r e)⟩,
      fun y _ => by simp⟩).1.1
    exact (c.continuousOn.comp ((ch D).1 _ aux_sym_3129).1 (Set.mapsTo_image _ _)).congr e
  let S := ((Submonoid.centralizer {AuxNs6498.aux_sym_3395 ρ.ω}).comap o.mat).map ((Rat.castHom ℝ).mapMatrix.toMonoidHom.comp o.mat)
  by_contra aux_sym_1305
  refine (T.ind {f} ((linearIndepOn_singleton_iff aux_sym_4014).2 aux_sym_1305)).ne_zero rfl (funext fun x' => (aux_sym_7014 x').2 ?_)
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ aux_sym_3129).2.2.1 _ (aux_sym_3843 x')
  have a := aux_lem_168 gp (aux_sym_5908.aux_sym_5416 ρ.wt) S (fun q d u k => by
    obtain ⟨g, hg⟩ := (o.inj.2 _).2 ⟨d, k⟩
    refine ⟨g, ?_, congrArg (·.map (Rat.castHom ℝ)) hg⟩
    rintro _ rfl
    rw [hg]
    refine (aux_lem_18201 u ?_).symm
    simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg (Int.castRingHom ℚ).mapMatrix (ρ.aux_sym_5619.2.1 (Pi.single i 1))
    rw [map_mul, map_mul, show ad D.L ℤ (Pi.single i 1) = D.L.c i by
      simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl] at this
    exact this) v
  have b : o.pr x' ∈ closure {y ∈ D.X | T.ev (o.sec y) f = 0} := e ▸ map_mem_closure (f := (· *ᵥ D.y₀))
    (continuous_id.matrix_mulVec continuous_const) a (by
      rintro _ ⟨g, k, rfl⟩
      have e : o.pr (g • x) = _ := hx ▸ o.eqv g x
      exact (e ▸ ⟨aux_sym_3843 _, (aux_sym_7014 _).1 (h g (k _ rfl).symm)⟩ : AuxNs6498.aux_sym_79 (o.mat g) D.y₀ ∈ {y ∈ D.X | T.ev (o.sec y) f = 0}))
  exact ((cont _ (aux_sym_3843 x')).mono fun _ h => h.1).eq_const_of_mem_closure b fun _ h => h.2

end aux_sym_6671.AuxNs64.aux_sym_5200
