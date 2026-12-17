import Proofs.Matrix.MatrixDetSubalgebra2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N.MatrixTraceNs9
open Matrix Complex Filter Topology aux_sym_6671.AuxStruct54 aux_sym_2281.B aux_sym_6671.N.MatrixDetNs5
variable {D : AuxStruct54} (a : D.AuxNs3719)

section
variable (R : Type) [CommRing R]
def aux_sym_833 : (Fin a.m → R) →ₗ[R] aux_sym_3583 D.n R := Fintype.linearCombination R fun j i => (a.N j i : R)
variable {R}
theorem sum_eq_lem_858 (z : Fin a.m → R) : aux_sym_833 a R z = ∑ j, z j • fun i => (a.N j i : R) := Fintype.linearCombination_apply _ _ _
theorem aux_eq_lem_1482 (y : aux_sym_3583 D.n ℤ) : (ad D.L R fun i => y i) = (Int.castRingHom R).mapMatrix (ad D.L ℤ y) := by
  ext p q
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, smul_eq_mul, eq_intCast,
    Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem sum_eq_lem_315 (z : Fin a.m → R) : ad D.L R (aux_sym_833 a R z) = ∑ j, z j • (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N j)) := by
  rw [sum_eq_lem_858, aux_eq_lem_15803, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← aux_eq_lem_15803, aux_eq_lem_1482]
theorem aux_sym_209 (z : Fin a.m → R) : ad D.L R (aux_sym_833 a R z) ^ 3 = 0 := by
  simp only [pow_three', sum_eq_lem_315, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
    fun i j k => (a.aux_sym_1126 i j k).2, map_zero, smul_zero, Finset.sum_const_zero]
theorem aux_sym_1126 (z z' : Fin a.m → R) : ad D.L R (aux_sym_833 a R z) *ᵥ aux_sym_833 a R z' = 0 := by
  have : ∀ i j, (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N i)) *ᵥ (fun k => (a.N j k : R)) = 0 := fun i j => funext fun k =>
    ((Int.castRingHom R).map_mulVec _ _ k).symm.trans (by rw [(a.aux_sym_1126 i j i).1]; exact map_zero _)
  rw [sum_eq_lem_315, sum_eq_lem_858]
  simp only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, this, smul_zero, Finset.sum_const_zero]
end
theorem eq_of_complex_lem_381 (z : Fin a.m → ℂ) : a.aux_sym_4347 z = aux_sym_833 a ℂ z := (sum_eq_lem_858 a z).symm

theorem aux_sym_294 {t : Fin a.m → ℝ} (e : aux_sym_833 a ℝ t = 0) : t = 0 := by
  have i0 : LinearIndependent ℤ fun j i => (a.N j i : ℚ) := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 a.ind x (funext fun i => Int.cast_injective (α := ℚ) (by simpa using congrFun h i))
  refine funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1 i0)) t (funext fun i => ?_))
  simpa [sum_eq_lem_858] using congrFun e i

theorem aux_eq_zero_lem_563 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) {s t : Fin a.m → ℝ}
    (e : ad D.L ℝ y *ᵥ aux_sym_833 a ℝ s = ad D.L ℝ y ^ 2 *ᵥ aux_sym_833 a ℝ t) : t = 0 := by
  refine aux_sym_294 a (by_contra fun n => ?_)
  have p := (aux_lem_8533 h).2.dotProduct_mulVec_pos n
  have t0 : (ad D.L ℝ (aux_sym_833 a ℝ t) * ad D.L ℝ (aux_sym_833 a ℝ t)).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left ⟨3, aux_sym_209 a t⟩)).eq_zero
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← e, mulVec_add, dotProduct_neg,
    dotProduct_add, trace_eq_lem_82, t0, aux_eq_lem_10312 y, mulVec_smul, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (aux_eq_zero_lem_1453 (L := D.L) (aux_sym_833 a ℝ s)),
    neg_mulVec, neg_neg, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, aux_sym_1126] at p
  simp at p

theorem aux_eq_lem_14795 (A : aux_sym_5046 D.n ℝ) (v : aux_sym_3583 D.n ℝ) : A.map ofReal *ᵥ aux_sym_135 v = aux_sym_135 (A *ᵥ v) :=
  funext fun i => (ofRealHom.map_mulVec A v i).symm
theorem complex_eq_lem_55 (z : Fin a.m → ℂ) : aux_sym_833 a ℂ z = aux_sym_135 (aux_sym_833 a ℝ fun j => (z j).re) + I • aux_sym_135 (aux_sym_833 a ℝ fun j => (z j).im) :=
  funext fun i => by
    simp only [sum_eq_lem_858, aux_sym_135, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(a.N j i : ℂ)) * re_add_im (z j)

theorem inj {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) {z : Fin a.m → ℂ} (e : D.pm y *ᵥ aux_sym_833 a ℂ z = 0) : z = 0 := by
  rw [pm, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec, complex_eq_lem_55, aux_eq_lem_5369] at e
  simp only [mulVec_add, mulVec_smul, aux_eq_lem_14795, mulVec_mulVec, ← pow_two] at e
  have e1 := aux_eq_zero_lem_563 a h (s := fun j => (z j).re) (t := fun j => (z j).im) (funext fun i => by
    simpa [aux_sym_135] using congrArg im (congrFun e i))
  have e2 := aux_eq_zero_lem_563 a h (s := -fun j => (z j).im) (t := fun j => (z j).re) (funext fun i => by
    rw [map_neg, mulVec_neg]
    simpa [aux_sym_135] using congrArg re (congrFun e i))
  exact funext fun j => Complex.ext (congrFun e2 j) (congrFun e1 j)

theorem aux_sym_292 {x : aux_sym_3583 D.n ℝ} (h : x ∈ D.X) : ∃ (k : ℕ) (ξ : Fin k → aux_sym_3583 D.n ℂ) (l : aux_sym_3583 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)),
    (∀ i, D.pm x *ᵥ ξ i = ξ i) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ aux_sym_833 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l {w | D.pm x *ᵥ w = w} := by
  have s : D.pm x * D.pm x = D.pm x := aux_eq_lem_10830 (aux_sym_8728 h)
  let f := (D.pm x).mulVecLin ∘ₗ aux_sym_833 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let W' := W ⊓ LinearMap.eqLocus (D.pm x).mulVecLin LinearMap.id
  let b := Module.finBasis ℂ W'
  let T := f.coprod (W'.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ aux_sym_833 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e')))
  have aux_sym_6786 : ∀ w, D.pm x *ᵥ w = w → ∃ p, T p = w := fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    rw [mulVec_add, show D.pm x *ᵥ f z = f z from (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) s)] at e
    exact ⟨(z, b.equivFun ⟨w', m, add_left_cancel e⟩), congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  refine ⟨_, fun i => (b i).1, l, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p, fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := aux_sym_6786 w m
  obtain ⟨p', rfl⟩ := aux_sym_6786 w' m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

variable {k : ℕ} (ξ : Fin k → aux_sym_3583 D.n ℂ)
def G (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : aux_sym_5046 D.n ℂ := D.e2 (a.aux_sym_4347 p.1) * D.e2 (∑ i, p.2 i • ξ i)
theorem aux_eq_lem_2190 : D.e2 0 = 1 := by rw [e2, aux_eq_lem_15803, map_zero]; simp
theorem aux_sym_478 : G a ξ 0 = 1 := by simp [G, AuxNs3719.aux_sym_4347, aux_eq_lem_2190]
theorem of_subalgebra_complex_lem_10 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {p : X → (Fin a.m → ℂ) × (Fin k → ℂ)} (h : aux_sym_9621 𝓡 fun x => (p x).1)
    (h' : aux_sym_9621 𝓡 fun x => (p x).2) : aux_sym_5904 𝓡 fun x => G a ξ (p x) := (h.aux_decl_322 _).e2.mul (h'.aux_decl_322 _).e2
theorem aux_lem_6033 (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : AnalyticAt ℂ (F := aux_sym_6047 D.n) (G a ξ) p :=
  (of_subalgebra_complex_lem_10 a ξ (complex_analytic_iff_lem_4.2 analyticAt_fst) (complex_analytic_iff_lem_4.2 analyticAt_snd)).aux_sym_5420
theorem tendsto_nhds_lem_18 : Tendsto (G a ξ) (𝓝 0) (𝓝 1) := by
  rw [← aux_sym_478 a ξ]
  exact (aux_lem_6033 a ξ 0).continuousAt
variable {ξ}
theorem sum_eq_of_complex_lem {x : aux_sym_3583 D.n ℝ} (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (u : Fin k → ℂ) : D.pm x *ᵥ ∑ i, u i • ξ i = ∑ i, u i • ξ i := by
  simp only [mulVec_sum, mulVec_smul, hξ]
theorem of_complex_lem_183 (aux_sym_1524 : auxDef_11238) (z : Fin a.m → ℂ) : AuxNs120 D (D.e2 (a.aux_sym_4347 z)) := (aux_sym_1524 D).1 _ (eq_of_complex_lem_381 a z ▸ aux_sym_209 a z)
theorem aux_lem_22736 (aux_sym_1524 : auxDef_11238) {x : aux_sym_3583 D.n ℝ} (h : x ∈ D.X) (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    AuxNs120 D (G a ξ p) := aux_sym_2164 (of_complex_lem_183 a aux_sym_1524 _) ((aux_sym_1524 D).1 _ (((aux_sym_1524 D).2.2 x h).2.1 _ (sum_eq_of_complex_lem hξ _)))
theorem complex_deriv_eq_lem_29 (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    fderiv ℂ (F := aux_sym_6047 D.n) (G a ξ) 0 p = ad D.L ℂ (aux_sym_833 a ℂ p.1 + ∑ i, p.2 i • ξ i) := by
  have e : ∀ (t : ℂ) Z, D.e2 (t • Z) = 1 + t • (ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2) := fun t Z => by
    rw [e2, aux_eq_lem_15803, map_smul, ← aux_eq_lem_15803, _root_.smul_pow]
    module
  have i : (fun t : ℂ => t) ∈ subalgebraComplexAnalyticDef_2 (0 : ℂ) := analyticAt_id
  have n : ∀ Z, aux_sym_5904 (subalgebraComplexAnalyticDef_2 (0 : ℂ)) fun t => ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2 := fun Z =>
    (aux_sym_5904.const _).add (aux_sym_5904.smul i (aux_sym_5904.const _))
  refine (aux_decl_204 (F := aux_sym_6047 D.n) (c := (1 : aux_sym_5046 D.n ℂ)) (aux_lem_6033 a ξ 0).differentiableAt (((n (aux_sym_833 a ℂ p.1)).add (n (∑ i, p.2 i • ξ i))).add
    (aux_sym_5904.smul i ((n (aux_sym_833 a ℂ p.1)).mul (n (∑ i, p.2 i • ξ i))))).aux_sym_5420.differentiableAt fun t => ?_).trans ?_
  · have : ∀ A B : aux_sym_5046 D.n ℂ, (1 + t • A) * (1 + t • B) = 1 + t • (A + B + t • (A * B)) := fun A B => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine Eq.trans ?_ (this _ _)
    rw [zero_add, ← e, ← e, G, eq_of_complex_lem_381, Prod.smul_fst, map_smul, Finset.smul_sum]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_assoc]
    rfl
  · rw [aux_eq_lem_15803 (_ + _), map_add]
    simp only [zero_smul, add_zero]
    rfl

theorem slice : auxDef_4643 := fun ch aux_sym_1524 aux_sym_1032 D a x₀ h => by
  obtain ⟨k, ξ, l, hξ, hl, aux_sym_3428⟩ := aux_sym_292 a h
  obtain ⟨Φ, aux_sym_1240, aux_sym_10781, aux_sym_3847⟩ := aux_sym_1032 D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (aux_sym_1524 D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, complexDef_122 D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendsto_nhds_lem_18 a ξ).eventually (aux_sym_3847 _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (aux_lem_22736 a aux_sym_1524 h hξ p)
      ⟨y, e'⟩
  rw [← aux_sym_478 a ξ] at aux_sym_1240 aux_sym_10781
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (aux_sym_1240.hasStrictFDerivAt.comp 0 (aux_lem_6033 a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := aux_sym_6047 D.n) (G a ξ) 0 p)) = p
    rw [complex_deriv_eq_lem_29, aux_sym_10781 _ rfl, mulVec_add, sum_eq_of_complex_lem hξ, hl]
  refine ⟨k, ξ, hξ, fun O hO => ?_, _, ev.and S.eventually_left_inverse, fun p ⟨⟨y, t, e⟩, i⟩ p' ⟨⟨y', t', e'⟩, i'⟩ x u u' => ?_⟩
  · obtain ⟨y, t, e⟩ := ev.self_of_nhds
    rw [aux_sym_478] at t
    rw [(c _ _ aux_lem_2885 (aux_lem_778 h)).1 y t] at e
    have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
    rw [S.map_nhds_eq_of_equiv, ← e] at m
    filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (c1 x₀ h)) m,
      self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
    have := aux_sym_3428 (c2 y t.1).1 (c2 x hx).1 ((congrArg l e).trans f)
    exact ⟨p, o, (c _ _ ((aux_sym_1524 D).1 _ (n _ (c2 x hx).1)) (c2 x hx).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩
  · rw [← i, ← i', ← e, ← e', ← (c _ _ (aux_lem_22736 a aux_sym_1524 h hξ p) t).1 x u, ← (c _ _ (aux_lem_22736 a aux_sym_1524 h hξ p') t').1 x u']

end aux_sym_6671.N.MatrixTraceNs9
