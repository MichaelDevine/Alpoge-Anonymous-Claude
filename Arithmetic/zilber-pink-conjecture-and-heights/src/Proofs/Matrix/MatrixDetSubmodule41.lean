import Proofs.Matrix.MatrixDetFinrank26
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEqZero7
import Proofs.Matrix.MatrixSubmoduleLinearMap16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.Q
open Matrix Complex aux_sym_6671.aux_sym_4504 aux_sym_6671.L Filter Topology
open NormedSpace (exp)
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ} {a b : aux_sym_3583 D.n ℂ}

def aux_sym_3197 (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (y : aux_sym_3583 D.n ℝ) : Submodule ℂ (aux_sym_3583 D.n ℂ) :=
  LinearMap.ker (ad D.L ℂ (aux_sym_135 (aux_sym_8218 (aux_sym_7755 t)))).mulVecLin ⊓
  ⨅ x ∈ D.aux_sym_179 U y, (aux_sym_13 U).comap (D.pm x).mulVecLin
theorem complex_iff_lem_23 : a ∈ aux_sym_3197 U t y ↔ ad D.L ℂ (aux_sym_135 (aux_sym_8218 (aux_sym_7755 t))) *ᵥ a = 0 ∧ ∀ x ∈ D.aux_sym_179 U y, D.pm x *ᵥ a ∈ aux_sym_13 U := by simp [aux_sym_3197]
theorem aux_iff_lem_1049 : a ∈ aux_sym_3197 U t y ↔ a ∈ aux_sym_4045 D U t y := by
  rw [complex_iff_lem_23, show aux_sym_135 (aux_sym_8218 (aux_sym_7755 t)) = fun i => (t i : ℂ) from funext fun i => by simp [aux_sym_135, aux_sym_8218, aux_sym_7755], aux_sym_4045, aux_lem_5686, Set.mem_setOf]
theorem aux_lem_1289 (h : x ∈ aux_sym_4713 U) : aux_sym_135 x ∈ aux_sym_13 U := aux_lem_5686.le (Submodule.subset_span ⟨x, h, rfl⟩)
theorem aux_lem_4604 {M : Type} [AddCommGroup M] [Module ℂ M] (f : aux_sym_3583 D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M} (h : ∀ u ∈ aux_sym_4713 U, f (aux_sym_135 u) ∈ W)
    (m : a ∈ aux_sym_13 U) : f a ∈ W := (aux_lem_5686.ge.trans (Submodule.span_le.2 (Set.image_subset_iff.2 h) : _ ≤ W.comap f)) m
theorem aux_iff_lem_1483 (o : D.aux_sym_5787 U y) : ∃ π : aux_sym_5046 D.n ℝ, π * π = π ∧ (∀ v, π.map ofReal *ᵥ v = 0 ↔ v ∈ aux_sym_13 U) ∧ (∀ w, π *ᵥ w = 0 ↔ w ∈ aux_sym_4713 U) ∧
    ∀ u ∈ aux_sym_4713 U, Commute π (ad D.L ℝ u) := by
  obtain ⟨N, v, p⟩ := aux_exists_lem_403 o
  have P : H.AuxNs2096.aux_sym_1158 D (aux_sym_4713 U) N _ := ⟨aux_sym_2902.aux_sym_463.aux_decl_233 p, fun a _ m => aux_sym_2902.aux_sym_463.aux_decl_287 p a m, aux_eq_zero_lem_1310 o⟩
  have aux_sym_3759 := (aux_sym_2902.aux_sym_463.aux_decl_421 p).ne'
  generalize aux_sym_9078.matrixDef_73 v = e at P
  have k : ∀ w, (1 - (N : ℝ)⁻¹ • e) *ᵥ w = 0 ↔ w ∈ aux_sym_4713 U := fun w => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun q => q ▸ Submodule.smul_mem _ _ (P.mem w), fun m => by rw [P.aux_sym_35 m, inv_smul_smul₀ aux_sym_3759]⟩
  refine ⟨_, by rw [mul_sub, mul_one, mul_smul_comm, (ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, (k _).2 (P.mem w), zero_mulVec] : _ * e = 0), smul_zero, sub_zero], fun v => ⟨fun q => ?_,
      aux_lem_4604 (mulVecLin _) (W := ⊥) fun u m => (eq_of_matrix_lem_759 _ u).symm.trans (by rw [(k u).2 m]; rfl)⟩, k, fun u m =>
    (Commute.one_left _).sub_left ((P.aux_decl_411 (aux_lem_13239 o.2.1 u m)).smul_left _)⟩
  rw [aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 v, mulVec_add, mulVec_smul, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759] at q
  rw [aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 v]
  exact add_mem (aux_lem_1289 ((k _).1 ((aux_sym_298.aux_sym_9507.aux_eq_lem_7149 _ _).symm.trans (by rw [q, map_zero])))) (Submodule.smul_mem _ _
    (aux_lem_1289 ((k _).1 ((aux_sym_298.aux_sym_9507.aux_eq_lem_3167 _ _).symm.trans (by rw [q, map_zero])))))
open scoped Matrix.Norms.Operator in
theorem complex_mem_lem_26 (G : AuxStruct27 D U t y) (h : a ∈ aux_sym_13 U) (k : b ∈ aux_sym_3197 U t y) : ad D.L ℂ a *ᵥ b ∈ aux_sym_3197 U t y := by
  refine aux_lem_4604 ((mulVecBilin ℂ ℂ).flip b ∘ₗ aux_sym_5248 D.L ℂ) (fun u m => ?_) h
  obtain ⟨l, hl⟩ := (aux_sym_5248 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun z e => aux_sym_578 fun w => by
    rw [trace_eq_lem_82, show ad D.L ℂ z = 0 from e, mul_zero, trace_zero])
  replace hl : ∀ z, l (ad D.L ℂ z) = z := LinearMap.congr_fun hl
  obtain ⟨π, -, p, -⟩ := aux_iff_lem_1483 (aux_lem_4423 G.1)
  refine complex_iff_lem_23.2 ⟨(aux_sym_211 _ _ b).trans (by
    rw [(complex_iff_lem_23.1 (aux_iff_lem_1049.2 (mem_of_complex_lem_141 G (aux_lem_1289 m)))).1, (complex_iff_lem_23.1 k).1, aux_eq_zero_lem_1359]; simp), fun x n => ?_⟩
  have := H.AuxNs2578.aux_sym_9322 (((π.map ofReal * D.pm x).mulVecLin ∘ₗ l).restrictScalars ℝ) (ad D.L ℂ (aux_sym_135 u)) (ad D.L ℂ b) fun s => by
    have e : s • ad D.L ℂ (aux_sym_135 u) = (ad D.L ℝ (s • u)).map ofReal := by
      rw [← complex_eq_lem_106, show aux_sym_135 (s • u) = (s : ℂ) • aux_sym_135 u from funext fun _ => ofReal_mul _ _, aux_sym_8511, coe_smul]
    have c : ∀ A : aux_sym_5046 D.n ℝ, exp (A.map ofReal) = (exp A).map ofReal := fun A => (NormedSpace.map_exp (ofRealHom.mapMatrix : aux_sym_5046 D.n ℝ →+* aux_sym_5046 D.n ℂ)
      (continuous_id.matrix_map continuous_ofReal) A).symm
    have i := exp_eq_lem_88 (ad D.L ℂ (aux_sym_135 (s • u)))
    have i' := mul_eq_one_comm.1 i
    have g := exp_lem_16 (L := D.L) (aux_sym_135 (s • u))
    have st := aux_lem_13239 G.1.2.1 _ ((aux_sym_4713 U).smul_mem s m)
    have q := (complex_iff_lem_23.1 k).2 _ ⟨exp_mem_lem_9 (s • u) n.1, sub_mem (exp_mem_of_submodule_lem st x (sub_add_cancel x y ▸ add_mem n.2 G.1.2.2)) G.1.2.2⟩
    rw [aux_eq_lem_16556, eq_of_matrix_lem_759, ← c, ← complex_eq_lem_106, g.aux_decl_427 i, aux_eq_lem_10122 i',
      ← aux_eq_lem_16556] at q
    replace q := aux_lem_4604 (exp (-ad D.L ℂ (aux_sym_135 (s • u)))).mulVecLin (fun w r => by
      rw [mulVecLin_apply, ← aux_eq_lem_14178, show -aux_sym_135 (s • u) = aux_sym_135 (-(s • u)) from funext fun _ => (ofReal_neg _).symm, complex_eq_lem_106, c,
        ← eq_of_matrix_lem_759]
      exact aux_lem_1289 (exp_mem_of_submodule_lem (aux_lem_13239 G.1.2.1 _ (neg_mem ((aux_sym_4713 U).smul_mem s m))) w r)) q
    rw [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, ← mul_assoc, i', one_mul, ← p, mulVec_mulVec, ← mul_assoc,
      ← mulVec_mulVec] at q
    rw [smul_neg, e, ← complex_eq_lem_106]
    exact (congrArg (fun M => _ *ᵥ l M) ((g.aux_decl_130 i).aux_eq_lem_13733 i' b).symm).trans ((congrArg _ (hl _)).trans q)
  rw [← aux_eq_lem_5927] at this
  replace this := (congrArg ((π.map ofReal * D.pm x) *ᵥ ·) (hl _)).symm.trans this
  rwa [← mulVec_mulVec, p, aux_eq_lem_10312, mulVec_neg, neg_mem_iff] at this
theorem aux_sym_2831 (G : AuxStruct27 D U t y) (h : a ∈ aux_sym_3197 U t y) (k : b ∈ aux_sym_3197 U t y) : ad D.L ℂ a *ᵥ b ∈ aux_sym_3197 U t y := by
  refine complex_iff_lem_23.2 ⟨(aux_sym_211 _ _ b).trans (by rw [(complex_iff_lem_23.1 h).1, (complex_iff_lem_23.1 k).1, aux_eq_zero_lem_1359]; simp), fun x n => ?_⟩
  have h1 := (complex_iff_lem_23.1 h).2 x n
  have aux_sym_5336 := (complex_iff_lem_23.1 k).2 x n
  have z : ∀ a, aux_decl_427 D.L (aux_sym_135 x) *ᵥ aux_decl_427 D.L (aux_sym_135 x) *ᵥ (a - D.pm x *ᵥ a) = -(aux_decl_427 D.L (aux_sym_135 x) *ᵥ (a - D.pm x *ᵥ a)) := fun a => by
    have c : ∀ v, aux_decl_427 D.L (aux_sym_135 x) *ᵥ aux_decl_427 D.L (aux_sym_135 x) *ᵥ aux_decl_427 D.L (aux_sym_135 x) *ᵥ v = aux_decl_427 D.L (aux_sym_135 x) *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, (aux_lem_30361 (connectedComponentIn_subset _ _ n.1) : AuxNs307 D.L (aux_sym_135 x))]
    simp only [aux_eq_lem_16556, complexDef_267, ← mulVec_mulVec, mulVec_sub, mulVec_smul, mulVec_add, c, smul_mulVec, add_mulVec]
    module
  have d : ∀ a b, aux_decl_427 D.L (aux_sym_135 x) *ᵥ ad D.L ℂ a *ᵥ b = ad D.L ℂ (aux_decl_427 D.L (aux_sym_135 x) *ᵥ a) *ᵥ b + ad D.L ℂ a *ᵥ aux_decl_427 D.L (aux_sym_135 x) *ᵥ b :=
    fun a b => by rw [complex_eq_lem_507, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
  have w := add_mem ((complex_iff_lem_23.1 (complex_mem_lem_26 G h1 k)).2 x n) (neg_mem ((complex_iff_lem_23.1 (complex_mem_lem_26 G aux_sym_5336 (sub_mem h (aux_iff_lem_1049.2 (mem_of_complex_lem_141 G h1))))).2 x n))
  have aux_sym_3384 := z a
  have aux_sym_10669 := z b
  rw [← mulVec_neg, ← aux_eq_lem_10312] at w
  rw [← add_sub_cancel (D.pm x *ᵥ a) a, aux_sym_5935, add_mulVec, mulVec_add, ← congrArg (ad D.L ℂ (a - _) *ᵥ ·)
    (add_sub_cancel (D.pm x *ᵥ b) b), mulVec_add, mulVec_add, ← add_assoc]
  generalize a - D.pm x *ᵥ a = f, b - D.pm x *ᵥ b = f' at aux_sym_3384 aux_sym_10669 w ⊢
  have c := congrArg (· *ᵥ ad D.L ℂ f *ᵥ f') (aux_lem_30361 (connectedComponentIn_subset _ _ n.1) : AuxNs307 D.L (aux_sym_135 x))
  simp only [← mulVec_mulVec, d, mulVec_add, aux_sym_3384, aux_sym_10669, aux_eq_lem_14178, neg_mulVec, mulVec_neg] at c
  rwa [show D.pm x *ᵥ ad D.L ℂ f *ᵥ f' = 0 by
    simp only [aux_eq_lem_16556, complexDef_267, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_add, aux_sym_3384, aux_sym_10669, aux_eq_lem_14178, neg_mulVec, mulVec_neg]
    linear_combination (norm := module) (-6⁻¹ : ℂ) • c, add_zero]
theorem det_lem_62 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (f : V →ₗ[ℝ] aux_sym_5046 n ℝ)
    (A : aux_sym_5046 n ℝ) : AnalyticOnNhd ℝ (fun v => (f v + A).det) Set.univ := fun v _ => aux_sym_298.MvpolyMatrixNs34.AuxNs5896.det fun i j =>
  (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 (entryLinearMap ℝ ℝ i j ∘ₗ f) v).add analyticAt_const
theorem det_iff_lem_2 {n : ℕ} {R : Type} [Field R] {π A : aux_sym_5046 n R} (i : π * π = π) (c : Commute π A) :
    (A * π + (1 - π)).det ≠ 0 ↔ ∀ z, A *ᵥ z = 0 → π *ᵥ z = 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h z e => by_contra fun n => h ⟨_, n, by
    rw [mulVec_mulVec, add_mul, mul_assoc, sub_mul, i, one_mul, sub_self, add_zero, ← c.eq, ← mulVec_mulVec, e, mulVec_zero]⟩,
    fun h ⟨z, n, e⟩ => n ?_⟩
  have k := congrArg (π *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, mul_one, i, sub_self, add_zero, ← mul_assoc, c.eq, mulVec_zero] at k
  rw [mul_assoc, i] at k
  rwa [add_mulVec, k, zero_add, sub_mulVec, one_mulVec, ← i, ← mulVec_mulVec, h _ ((mulVec_mulVec _ _ _).trans k),
    sub_zero] at e
open scoped Matrix.Norms.Operator in
theorem aux_sym_8710 {V : Submodule ℝ (aux_sym_3583 D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ v ∈ V, ∃ k ∈ V, ad D.L ℝ y *ᵥ k = 0 ∧ t.1 = exp (ad D.L ℝ v) *ᵥ k := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := exp_eq_of_linear_map_lem_2 (aux_sym_5248 D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← aux_eq_lem_15803, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, aux_eq_lem_10312 (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  simp only [map_zero, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, aux_eq_zero_lem_1359,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine .of_forall fun v => ?_
  have k := add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))
  exact ⟨_, s y m v v.2, _, k, by
    rw [mulVec_add, mulVec_add, aux_sym_6513, zero_add]
    exact (congrArg _ (aux_eq_lem_12914 (x := ad D.L ℝ y *ᵥ v) h ⟨_, rfl⟩)).trans (add_neg_cancel _),
    congrArg Subtype.val (hπ _ (exp_mem_of_submodule_lem (s _ (s y m v v.2)) _ k))⟩
theorem aux_decl_774 (V : Submodule ℝ (aux_sym_3583 D.n ℝ)) {π : aux_sym_5046 D.n ℝ} (i : π * π = π) (c : ∀ u ∈ V, Commute π (ad D.L ℝ u)) {a : V}
    (h : ∀ z, ad D.L ℝ a *ᵥ z = 0 → π *ᵥ z = 0) : (∀ᶠ v : V in 𝓝 a, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0) ∧
      ∀ b, ∃ᶠ v : V in 𝓝 b, ∀ z, ad D.L ℝ v *ᵥ z = 0 → π *ᵥ z = 0 := by
  have aux_sym_5420 : AnalyticOnNhd ℝ (fun v : V => (ad D.L ℝ v * π + (1 - π)).det) Set.univ :=
    det_lem_62 (LinearMap.mulRight ℝ π ∘ₗ aux_sym_5248 D.L ℝ ∘ₗ V.subtype) (1 - π)
  simp only [← fun v : V => det_iff_lem_2 i (c v v.2)] at h ⊢
  exact ⟨aux_sym_5420.continuous.continuousAt.eventually_ne h, fun b => not_eventually.1 fun e =>
    h (congrFun (aux_sym_5420.eq_of_eventuallyEq analyticOnNhd_const e) a)⟩
theorem aux_decl_173 (G : AuxStruct27 D U t y) : ∃ b ∈ aux_sym_4713 U, ad D.L ℝ y *ᵥ b = 0 ∧
    ∀ v, ad D.L ℂ (aux_sym_135 b) *ᵥ v = 0 → v ∈ aux_sym_13 U ∧ D.aux_sym_905 y *ᵥ v = 0 := by
  obtain ⟨π, i, -, p, c⟩ := aux_iff_lem_1483 (aux_lem_4423 G.1)
  obtain ⟨⟨m, aux_sym_6786, my⟩, -, -, -, a, a1, a2⟩ := G
  have s := aux_lem_13239 aux_sym_6786
  have aux_sym_1945 : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ m).1
  obtain ⟨u, n, v, v1, k, aux_sym_5336, aux_sym_5555, e⟩ := (((aux_decl_774 _ i c (a := ⟨_, aux_sym_7515 a1⟩) fun z e => (p z).2 (aux_sym_2070.2
    (show (⊥ : aux_sym_5898 D.n).comap (ad D.L ℚ a).mulVecLin ≤ U from a2) (comap_iff_of_matrix_lem.2 (by
      rw [← aux_eq_lem_11692, e]; exact zero_mem _)))).2 _).and_eventually (aux_sym_8710 m s my)).exists
  obtain ⟨⟨b, aux_sym_8407, aux_sym_6691⟩, n1, aux_sym_6544⟩ := (((aux_decl_774 (aux_sym_4713 U ⊓ LinearMap.ker (ad D.L ℝ y).mulVecLin) (π := -ad D.L ℝ y ^ 2) (by
    linear_combination (norm := noncomm_ring) aux_sym_1945 * ad D.L ℝ y) (fun k e => (Commute.pow_left (sub_eq_zero.1
      ((aux_eq_lem_5927 y k).symm.trans ((congrArg _ e.2).trans aux_eq_zero_lem_1359))) 2).neg_left) (a := ⟨y, my, aux_sym_6513 y⟩) fun z q => by
        rw [neg_mulVec, pow_two, ← mulVec_mulVec, q, mulVec_zero, neg_zero]).2 _).and_eventually (aux_decl_774 (aux_sym_4713 U ⊓ LinearMap.ker
          (ad D.L ℝ y).mulVecLin) i (fun k e => c k e.1) (a := ⟨k, aux_sym_5336, aux_sym_5555⟩) fun w q => by
    have := exp_mem_of_submodule_lem (s _ (neg_mem v1)) _ ((p _).1 (n (exp (ad D.L ℝ v) *ᵥ w) (by rw [e, ← (exp_lem_16 v).aux_sym_1028, q, mulVec_zero])))
    rwa [mulVec_mulVec, aux_eq_lem_14178, mul_eq_one_comm.1 (exp_eq_lem_88 _), one_mulVec, ← p] at this).1).exists
  have r : ∀ z, ad D.L ℝ b *ᵥ z = 0 → aux_sym_135 z ∈ aux_sym_13 U ⊓ LinearMap.ker (D.aux_sym_905 y).mulVecLin := fun z e =>
    ⟨aux_lem_1289 ((p z).1 (aux_sym_6544 z e)), (aux_sym_298.aux_sym_9507.complex_eq_lem_298 y z).trans (by
      rw [← neg_neg (ad D.L ℝ y), ← aux_sym_1945, pow_succ', ← mul_neg, ← mulVec_mulVec, n1 z e, mulVec_zero]; rfl)⟩
  refine ⟨b, aux_sym_8407, aux_sym_6691, fun v q => ?_⟩
  rw [aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 v, mulVec_add, mulVec_smul, aux_sym_298.aux_sym_9507.complex_eq_lem_298, aux_sym_298.aux_sym_9507.complex_eq_lem_298] at q
  have := add_mem (r _ ((aux_sym_298.aux_sym_9507.aux_eq_lem_7149 _ _).symm.trans (by rw [q, map_zero]))) (Submodule.smul_mem _ I
    (r _ ((aux_sym_298.aux_sym_9507.aux_eq_lem_3167 _ _).symm.trans (by rw [q, map_zero]))))
  rwa [← aux_sym_298.aux_sym_9507.eq_of_complex_lem_1115 v] at this
theorem complex_eq_zero_lem_22 (G : AuxStruct27 D U t y) (h : a ∈ aux_sym_13 U) (k : ∀ u ∈ U, ad D.L ℂ (aux_sym_135 (aux_sym_8218 u)) *ᵥ a = 0)
    (e : ad D.L ℂ (aux_sym_135 (aux_sym_8218 (aux_sym_7755 t))) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  have aux_sym_4184 : ∀ (φ : ℂ →ₗ[ℚ] ℚ) u v, ad D.L ℂ (aux_sym_135 (aux_sym_8218 u)) *ᵥ v = 0 → ad D.L ℚ u *ᵥ (φ ∘ v) = 0 := fun φ u v e => funext fun i => by
    have := congrArg φ (congrFun e i)
    rw [complex_eq_lem_106, aux_eq_lem_11692] at this
    simpa [mulVec, dotProduct, aux_sym_4062, ← Rat.smul_def] using this
  exact aux_lem_4604 ((mulVecBilin ℂ ℂ).flip b ∘ₗ aux_sym_5248 D.L ℂ) (U := U ⊓ D.aux_sym_5619 U) (W := ⊥) (fun u m => aux_lem_4604 (mulVecLin _)
    (U := LinearMap.ker (ad D.L ℚ (aux_sym_7755 t)).mulVecLin) (W := ⊥) (fun w r => (aux_sym_298.aux_sym_9507.complex_eq_lem_298 u w).trans (by
      rw [show ad D.L ℝ u *ᵥ w = 0 from mem_of_submodule_lem_51 (W := ⊥) (fun x a z c => by
        rw [G.2.2.2.1 x a.1 (fun a' q => by rw [aux_eq_lem_10312, aux_iff_lem_1823.1 a.2 a' q, neg_zero]) z c]
        exact funext fun _ => Rat.cast_zero) u m w r]
      rfl)) (aux_lem_3956.2 fun φ => aux_sym_4184 φ _ b e)) (aux_lem_3956.2 fun φ => ⟨aux_lem_3956.1 h φ, aux_iff_lem_1823.2 fun u m => aux_sym_4184 φ u a (k u m)⟩)
theorem eq_zero_of_complex_lem_109 (o : D.aux_sym_5787 U y) (h : a ∈ aux_sym_13 U) (k : ∀ u ∈ U, aux_sym_135 (aux_sym_8218 u) ⬝ᵥ aux_sym_9261 D.L ℂ *ᵥ a = 0) : a = 0 :=
  funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => Rat.cast_eq_zero.1 (congrFun (aux_eq_zero_lem_1310 o _
    (aux_sym_7515 (aux_lem_3956.1 h φ)) (aux_eq_zero_lem_1400 fun u m => by
      have := congrArg φ (k u m)
      rw [dotProduct_mulVec, show aux_sym_135 (aux_sym_8218 u) ᵥ* aux_sym_9261 D.L ℂ = fun i => ((u ᵥ* aux_sym_9261 D.L ℚ) i : ℂ) from funext fun i => by
        simp [aux_sym_135, aux_sym_8218, aux_sym_9261, vecMul, dotProduct]] at this
      rw [aux_eq_lem_3627, dotProduct_mulVec]
      simpa [dotProduct, ← Rat.smul_def] using this)) i)

end aux_sym_6671.aux_sym_5162.Q
