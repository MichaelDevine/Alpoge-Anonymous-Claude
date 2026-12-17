import Proofs.Convex.ConvexMvpolyMatrix12

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.J
open Matrix Complex Filter Topology Metric aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.aux_sym_7103.P
open aux_sym_6671.W (aux_decl_266 aux_decl_190 Int AuxNs292 auxDef_194 aux_sym_8415 auxDef_2239 AuxStruct50 AuxNs79 aux_sym_2804 AuxNs5263 aux_sym_995 aux_sym_4831 aux_sym_10481 aux_sym_3402 aux_sym_816 aux_sym_1372 matrixDef_334)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230 aux_sym_911)
open aux_sym_6671.N.MatrixDetNs5 (subalgebraComplexAnalyticDef_2)
open MvPolynomial (eval aeval IsHomogeneous)

theorem aux_sym_5205 {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} {k : ℕ} (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (t a : ℂ) (x : κ → ℂ) : P.eval₂ (eval (t • x)) (t ^ k * a) = t ^ (P.natDegree * k) * P.eval₂ (eval x) a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))
  rw [aux_sym_4804.aux_lem_5346 (h m), e, Nat.add_sub_cancel_left]
  ring

section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
def AuxNs176 : Ideal (subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ)) where
  carrier := {h | ∃ b : Fin m → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, h.1 z = ∑ i, b i z * l i z}
  zero_mem' := ⟨0, fun _ => analyticAt_const, .of_forall fun _ => by simp⟩
  add_mem' := fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', fun i => (p i).add (p' i), (q.and q').mono fun z e =>
    (congrArg₂ (· + ·) e.1 e.2).trans (by simp [add_mul, Finset.sum_add_distrib])⟩
  smul_mem' := fun a _ ⟨b, p, q⟩ => ⟨fun i => a.1 * b i, fun i => AnalyticAt.mul a.2 (p i), q.mono fun z e =>
    (congrArg (a.1 z * ·) e).trans (by simp [Finset.mul_sum, mul_assoc])⟩
theorem aux_sym_1750 {f g : subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ)} (h : ∀ᶠ z in 𝓝 0, f.1 z = g.1 z) :
    Ideal.Quotient.mkₐ ℂ (AuxNs176 l) f = Ideal.Quotient.mkₐ ℂ (AuxNs176 l) g :=
  Ideal.Quotient.eq.2 ⟨0, fun _ => analyticAt_const, h.mono fun z e => (sub_eq_zero.2 e).trans (by simp)⟩
theorem aux_sym_10394 {f : subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ)} (h : f.1 0 ≠ 0) : IsUnit (Ideal.Quotient.mkₐ ℂ (AuxNs176 l) f) :=
  .of_mul_eq_one (Ideal.Quotient.mkₐ ℂ (AuxNs176 l) ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ((map_mul _ _ _).symm.trans ((aux_sym_1750 l (g := 1)
    (((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀)).trans (map_one _)))
def aux_sym_390 (z : Fin N → ℂ) : subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ) →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (subalgebraComplexAnalyticDef_2 0).val
theorem ideal_complex_of_mvpoly_lem {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} (p : P.Monic) {u : κ → subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ)} {T : subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ)}
    {s : κ → ℂ} (hu : ∀ i, u i - algebraMap ℂ _ (s i) ∈ AuxNs176 l) (t : T.1 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun i => (u i).1 z) (T.1 z) = 0) : IsNilpotent (Ideal.Quotient.mkₐ ℂ (AuxNs176 l) T) := by
  obtain ⟨r, r1, r2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (p.map (eval s)).ne_zero 0
  rw [Polynomial.C_0, sub_zero] at r1 r2
  have e := aux_sym_1750 l (f := P.eval₂ (aeval u).toRingHom T) (g := 0) (h.mono fun z q => (Polynomial.hom_eval₂ _ _ (aux_sym_390 z).toRingHom _).trans
    ((congrArg (P.eval₂ · _) (RingHom.ext (aeval_eq_of_mvpoly_lem_45 (aux_sym_390 z) u))).trans q))
  have e' := (Polynomial.hom_eval₂ P _ (Ideal.Quotient.mkₐ ℂ (AuxNs176 l)).toRingHom T).symm.trans (e.trans (map_zero _))
  rw [show (Ideal.Quotient.mkₐ ℂ (AuxNs176 l)).toRingHom.comp (aeval u).toRingHom = (algebraMap ℂ _).comp (eval s) from
    RingHom.ext fun Q => (aeval_eq_of_mvpoly_lem_45 (Ideal.Quotient.mkₐ ℂ (AuxNs176 l)) u Q).trans ((congrArg (aeval · Q) (funext fun i =>
      Ideal.Quotient.eq.2 (hu i))).trans (aeval_eq_of_mvpoly_lem_45 (Algebra.ofId ℂ _) s Q).symm), ← Polynomial.eval₂_map, ← Polynomial.aeval_def, r1,
    map_mul, Polynomial.aeval_X_pow] at e'
  refine ⟨_, (IsUnit.mul_left_eq_zero ?_).1 e'⟩
  refine (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (AuxNs176 l)) T r).symm ▸ aux_sym_10394 l fun q => r2 (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  exact (congrArg (Polynomial.aeval · r) t.symm).trans ((Polynomial.aeval_algHom_apply (aux_sym_390 0) T r).trans q)
theorem complex_analytic_eq_of_matrix_lem {F : Fin N → subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ)} {g : Matrix (Fin N) (Fin N) (subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ))}
    (n : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (AuxNs176 l) (F j))) (h : ∀ j, ∀ᶠ z in 𝓝 0, (F j).1 z = ∑ i, z i * (g j i).1 z)
    (d : ∀ j i, fderiv ℂ (F j).1 0 (Pi.single i 1) = (1 : aux_sym_5046 N ℂ) j i) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin N → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z := by
  let x : Fin N → subalgebraComplexAnalyticDef_2 (0 : Fin N → ℂ) := fun j => ⟨fun z => z j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0⟩
  have aux_sym_6713 : (aux_sym_390 0).mapMatrix g = 1 := Matrix.ext fun j i => by
    rw [← d, (EventuallyEq.fderiv_eq (h j)).trans (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).fun_mul
      (AnalyticAt.differentiableAt (g j i).2).hasFDerivAt).fderiv]
    simp [Pi.single_apply, aux_sym_390]
  have u := aux_sym_10394 l (f := g.det) (((aux_sym_390 0).map_det g).trans_ne (by rw [aux_sym_6713, det_one]; exact one_ne_zero))
  have : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (AuxNs176 l) (x j)) := fun j => by
    refine (u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 ?_
    rw [← map_mul, show g.det * x j = ∑ i, g.adjugate j i * (g *ᵥ x) i from
      congrFun ((smul_mulVec _ _ _).trans (congrArg _ (one_mulVec x))).symm j |>.trans
        (congrFun ((congrArg (· *ᵥ x) (adjugate_mul g).symm).trans (mulVec_mulVec _ _ _).symm) j), map_sum]
    refine isNilpotent_sum fun i _ => ?_
    rw [map_mul, ← aux_sym_1750 l (f := F i) (g := (g *ᵥ x) i) ((h i).mono fun z e => e.trans
      ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (map_sum (aux_sym_390 z) (fun p => g i p * x p) _).symm))]
    exact (Commute.all _ _).isNilpotent_mul_left (n i)
  choose μ hμ using this
  obtain ⟨ν, hν⟩ := Finite.exists_le μ
  exact ⟨ν, fun j => Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mkₐ ℂ (AuxNs176 l)) (x j) ν).trans
    (pow_eq_zero_of_le (hν j) (hμ j)))⟩
end

variable {D : AuxStruct54} {M w : ℕ} {y : aux_sym_3583 D.n ℝ} (c : AuxStruct68 D)
theorem aux_sym_3038 (aux_sym_10261 : auxDef_369) {κ : Type} {s : aux_sym_3583 D.n ℝ → κ → ℂ} (p : 0 < M) (d : 3 ∣ M) (h : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f s)
    (hy : y ∈ D.X) : s y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, b⟩ := aux_sym_10261 D M p d
  obtain ⟨k, wt⟩ : ∃ k, AuxStruct23.aux_sym_7418 D M θ k := b.full
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨P, p1, p2, aux_sym_838⟩ := h k _ (aux_lem_8273 (of_complex_lem_817 wt i) w)
  refine (p1.map (eval 0)).ne_zero (Polynomial.funext fun a => ?_)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / θ y i ^ w) wt.1
  have := aux_sym_5205 (fun m => (p2 m).1) t (θ y i ^ w) (s y)
  rw [show P.eval₂ (eval (s y)) (θ y i ^ w) = 0 from aux_sym_838 y hy, mul_zero, ht, z, smul_zero,
    div_mul_cancel₀ _ (pow_ne_zero w (show θ y i ≠ 0 from hi))] at this
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact this
theorem aux_lem_30349 (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (aux_sym_1403 : aux_sym_298.auxDef_229) (aux_sym_10261 : auxDef_369) (wz : aux_sym_2902.auxDef_628) (he : convexComplexSumDef) {m : ℕ} {s : aux_sym_3583 D.n ℝ → Fin m → ℂ}
    (p : 0 < M) (d : 3 ∣ M) (aux_sym_6643 : 0 < w) (o : ∀ i, D.aux_sym_8435 (s · i)) (h : ∀ k f, D.AuxStruct153 M (w * k) f → Int D.X Set.univ k f s) (hy : y ∈ D.X)
    {i₀ : Fin m} (n : s y i₀ ≠ 0) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin c.N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
      ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * aux_sym_4565 y c (fun x => s y i₀ * s x i - s y i * s x i₀) z := by
  obtain ⟨r, θ, 𝒯, b⟩ := aux_sym_10261 D M p d
  obtain ⟨k, wt⟩ : ∃ k, AuxStruct23.aux_sym_7418 D M θ k := b.full
  obtain ⟨I, hI⟩ := (wz D M _ θ 𝒯 p d b c y hy).2
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := convex_mem_lem_3 c hy
  have aux_sym_5420 := fun f (a : D.aux_sym_8435 f) => aux_sym_9451 c aux_sym_1403 hy (complex_deriv_lem_163 c a)
  have aux_sym_7933 : ∀ f, aux_sym_4565 y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (aux_eq_lem_10926 c hy).2
  obtain ⟨A, hA⟩ : ∃ A, A * (of fun i => aux_sym_7230 c (fun x => θ x (I i)) y) = 1 := ⟨_, nonsing_inv_mul _ hI.isUnit⟩
  have aux_sym_5389 := fun j => of_matrix_complex_lem_52 (θ := fun x i => θ x (I i)) (fun i => of_complex_lem_817 wt (I i)) A j
  have aux_sym_849 : ∀ j : Fin c.N, (A *ᵥ fun i => θ y (I i)) j.succ = 0 := fun j =>
    (congrFun₂ hA j.succ 0).trans (one_apply_ne j.succ_ne_zero)
  have : ∀ j : Fin c.N, ∃ g : Fin c.N → subalgebraComplexAnalyticDef_2 (0 : Fin c.N → ℂ), ∀ᶠ z in 𝓝 0,
      aux_sym_4565 y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z = ∑ i, z i * (g i).1 z := fun j => by
    obtain ⟨a, C, e, q⟩ := (aux_sym_5389 j.succ).1
    obtain ⟨g, g1, g2⟩ := he _ _ (e + 1) _ aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 e.succ_pos (of_norm_lem_43 c hc ce hy a (C := |C|) fun x m => (q x m).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (aux_sym_95 x) e.le_succ) (by positivity) (abs_nonneg C)))
    exact ⟨fun i => ⟨g i, aux_sym_9451 c aux_sym_1403 hy (g1 i).1⟩, (aux_sym_9003.eventually_mem aux_sym_4882).mono fun z m => by rw [g2 z m, aux_sym_7933, aux_sym_849, zero_add]⟩
  choose g hg using this
  have s0 : ∀ᶠ z in 𝓝 0, aux_sym_4565 y c (s · i₀) z ≠ 0 := (aux_sym_5420 _ (o i₀)).continuousAt.eventually_ne ((aux_sym_7933 _).trans_ne n)
  have aux_sym_5436 := (aux_sym_5420 _ (o i₀)).inv ((aux_sym_7933 _).trans_ne n)
  let t : subalgebraComplexAnalyticDef_2 (0 : Fin c.N → ℂ) := s y i₀ • ⟨_, aux_sym_5436⟩
  refine complex_analytic_eq_of_matrix_lem _ (F := fun j => ⟨_, aux_sym_5420 _ (aux_sym_5389 j.succ).1.1⟩) (g := of g) (fun j => ?_) hg fun j i => ?_
  · obtain ⟨P, p1, p2, aux_sym_838⟩ := h k _ (aux_lem_8273 (aux_sym_5389 j.succ) w)
    have := ideal_complex_of_mvpoly_lem (fun i => aux_sym_4565 y c fun x => s y i₀ * s x i - s y i * s x i₀) p1 (u := fun i => t * ⟨_, aux_sym_5420 _ (o i)⟩)
      (T := t ^ k * ⟨_, aux_sym_5420 _ (aux_sym_5389 j.succ).1.1⟩ ^ w) (s := s y) (fun i => ⟨Pi.single i (aux_sym_4565 y c (s · i₀))⁻¹, fun i' => by
        rcases eq_or_ne i' i with rfl | q
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne q]; exact analyticAt_const, s0.mono fun z q => by
        rw [Finset.sum_eq_single i (fun _ _ q => by rw [Pi.single_eq_of_ne q]; exact zero_mul _) (by simp), Pi.single_eq_same]
        change s y i₀ * (aux_sym_4565 y c (s · i₀) z)⁻¹ * aux_sym_4565 y c (s · i) z - s y i =
          (aux_sym_4565 y c (s · i₀) z)⁻¹ * (s y i₀ * aux_sym_4565 y c (s · i) z - s y i * aux_sym_4565 y c (s · i₀) z)
        field_simp⟩) (mul_eq_zero_of_right _ ((pow_eq_zero_iff aux_sym_6643.ne').2
          ((aux_sym_7933 fun x => (A *ᵥ fun i => θ x (I i)) j.succ).trans (aux_sym_849 j))))
      ((aux_sym_9003.eventually_mem aux_sym_4882).mono fun z m => (aux_sym_5205 (fun m => (p2 m).1) (t.1 z)
        (aux_sym_4565 y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z ^ w) (s (c.pt (c.cd y + z)))).trans
        (mul_eq_zero_of_right _ (aux_sym_838 _ (c.bij.1 _ m).1)))
    rw [map_mul, map_pow, map_pow] at this
    exact ((((aux_sym_10394 _ (f := t) (mul_ne_zero n (inv_ne_zero ((aux_sym_7933 (s · i₀)).trans_ne n)))).pow k).isNilpotent_unit_mul_of_commute_iff
      (.all _ _)).1 this).of_pow
  · refine Eq.trans ?_ ((congrFun₂ hA j.succ i.succ).trans (by simp [one_apply]))
    have aux_sym_5884 := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (aux_sym_5420 _ (b.aux_sym_5811 (I p)).1).differentiableAt.hasFDerivAt.const_mul (A j.succ p)
    refine (congrArg (fun l : _ →L[ℂ] ℂ => l (Pi.single i 1)) aux_sym_5884.fderiv).trans ((ContinuousLinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (fun l : _ →L[ℂ] ℂ => A j.succ p * l (Pi.single i 1)) (aux_lem_6283 c fun x => θ x (I p))

omit c in
theorem aux_sym_3864 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (fr : Lie.auxDef_12162) (lv : F.aux_sym_3085) (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_1403 : aux_sym_298.auxDef_229)
    (aux_sym_6249 : aux_sym_4547) (aux_sym_3836 : AuxNs317.auxDef_7998) (aux_sym_4960 : auxDef_11178) (wz : aux_sym_2902.auxDef_628) (he : convexComplexSumDef) (aux_sym_10261 : auxDef_369) (dg : convexComplexAnalyticDef) (aux_sym_3644 : normDef_24) : auxDef_1437 := fun n => by
  obtain ⟨c₁, -, H⟩ := aux_sym_3644 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d aux_sym_6643 fs h k hk y hy g aux_sym_9350 => ?_⟩
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (aux_sym_3038 aux_sym_10261 p d h hy)
  obtain ⟨μ, hμ⟩ := aux_lem_30349 c hc ce aux_sym_1403 aux_sym_10261 wz he p d aux_sym_6643 (fun i => (fs i).1.1) h hy n0
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337, aux_sym_4882⟩ := convex_mem_lem_3 c hy
  obtain ⟨G, g1, g2, aux_sym_8244⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 (by positivity) (fun i => by
    have f : D.AuxStruct153 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(aux_sym_10006 D).sub_mem ((aux_sym_10006 D).smul_mem (fs i).1 _)
      ((aux_sym_10006 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := aux_sym_6938 ch aux_sym_1524 cn aux_sym_6249 aux_sym_3836 aux_sym_4960 p d f
    exact of_norm_lem_43 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (aux_sym_95 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := aux_lem_20123 c hy (aux_sym_298.aux_sym_3719.aux_sym_6549 c hc ce fr) g1
  have mG : aux_sym_8265 y c G ∈ aux_sym_10006 D := ⟨of_complex_deriv_lem_2 c g1.1, C, _, hC⟩
  have aux_sym_3888 := (aux_sym_9451 c aux_sym_1403 hy g1.1).differentiableAt
  have h_step_36976 := ((aux_sym_9451 c aux_sym_1403 hy (complex_deriv_lem_163 c aux_sym_9350)).differentiableAt.fun_mul ((aux_sym_3888.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => aux_sym_4565 y c g z * (G z ^ 2)⁻¹) 0 = a at h_step_36976
  have dA : Differentiable ℂ fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := aux_sym_2337.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (aux_eq_lem_10926 c (x := x) (f := 0) m).1)
  have aux_sym_7235 : aux_sym_8265 y c (fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ aux_sym_10006 D :=
    ⟨of_complex_deriv_lem_2 c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => eq_of_complex_lem_288 c (y := y) (G := fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖aux_sym_8265 y c (fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize aux_sym_8265 y c (fun z => aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at aux_sym_7235 hA hC'
  have aux_sym_442 := mul_mem (_root_.pow_mem mG 2) aux_sym_7235
  obtain ⟨f1, f2, aux_sym_2616⟩ := H D hn M ((aux_decl_190 D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d aux_sym_442.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : aux_decl_190 D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, aux_sym_9078.aux_sym_5591 (s x) (s y) → ∀ γ ∈ D.aux_sym_5807 M, aux_sym_47 γ x ≠ y → aux_sym_8265 y c G (aux_sym_47 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 i) m
    refine aux_sym_8244 _ (aux_eq_lem_10926 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(aux_eq_lem_10926 c m').2, show s (aux_sym_47 γ x) j = _ from (fs j).2 γ i x m, show s (aux_sym_47 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have aux_sym_7014 : ∀ γ : D.aux_sym_5807 M, γ ≠ 1 → aux_sym_8265 y c G (aux_sym_47 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (aux_decl_202 lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, aux_sym_10665.aux_sym_120 D 1 k f x = f x := fun f x m => by
    rw [aux_sym_10665.aux_sym_120, aux_sym_324, show aux_sym_364 D 1 = 1 from aux_eq_lem_9070, aux_eq_lem_13875 cn m, one_pow, div_one]
  have aux_sym_7933 : ∀ f, aux_sym_4565 y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (aux_eq_lem_10926 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [aux_sym_7014 γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← aux_sym_7933 A, hA _ aux_sym_4882, aux_sym_8265, sub_self, map_zero, add_zero, aux_sym_7933]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ aux_sym_298.MatrixDetNs28.aux_decl_369 c hc ce v
    have aux_sym_10448 := fun γ : D.aux_sym_5807 M => fun f m => ((aux_lem_1976 cn aux_sym_1771 lv D).2.2 γ k f (aux_sym_298.aux_sym_9507.aux_lem_7335 γ.2)).1 m
    have fd : ∀ f, D.aux_sym_8435 f → aux_decl_266 D (c.B *ᵥ u) f y = fderiv ℂ (aux_sym_4565 y c f) 0 u := fun f o => by rw [aux_eq_lem_3546 c o hy, aux_lem_6283]
    have aux_sym_3724 := fun f (o : D.aux_sym_8435 f) => (aux_sym_9451 c aux_sym_1403 hy (complex_deriv_lem_163 c o)).differentiableAt.hasFDerivAt
    refine ((aux_sym_2616 y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (aux_sym_10448 γ _ aux_sym_442).1, (((aux_sym_3724 _ (aux_mem_lem_2071 c (aux_sym_298.aux_sym_9507.aux_lem_7335 γ.2) mG).1).pow 2).fun_mul (aux_sym_3724 _ (aux_sym_10448 γ _ aux_sym_7235).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (aux_sym_4565 y c (aux_sym_10665.aux_sym_120 D γ k (aux_sym_8265 y c G ^ 2 * A))) _ 0).fderiv,
        aux_sym_7933, aux_sym_7014 γ q]
      simp
    rw [fd _ (aux_sym_10448 1 _ aux_sym_442).1, fd _ aux_sym_9350, ((aux_sym_3888.hasFDerivAt.pow 2).fun_mul h_step_36976 |>.congr_of_eventuallyEq
      ((aux_sym_3888.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (aux_sym_4565 y c g) _ 0).fderiv,
      ((aux_sym_3888.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (aux_sym_4565 y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((aux_sym_9003.eventually_mem aux_sym_4882).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (eq_of_complex_lem_288 c m) (hA z m))) :
          HasFDerivAt (aux_sym_4565 y c (aux_sym_10665.aux_sym_120 D (1 : D.aux_sym_5807 M) k (aux_sym_8265 y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← aux_sym_10662, inv_mul_cancel, aux_sym_324]⟩]

end aux_sym_6671.aux_sym_10278.J
