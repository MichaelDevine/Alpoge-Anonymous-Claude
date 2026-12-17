import Proofs.Padic.PadicMvpolyPoly2
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.IntermediateField.IntermediateFieldMatrixTrace3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module Filter Topology aux_sym_6671.aux_sym_2902 MvPolynomial
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open E (AuxStruct297 AuxNs181 aux_sym_7106 aux_sym_274 aux_sym_3254)
open scoped IntermediateField
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {k : AuxStruct297} {S : aux_sym_10109} {C : D.AuxNs171} {U 𝔱 : aux_sym_5898 D.n} {ε : aux_sym_5046 D.n (auxDef_8242 l)}
  {g : aux_sym_5046 D.n ℚ_[l]}
omit [Fact l.Prime] in
theorem aux_mem_lem_482 (c : D.aux_sym_5619 𝔱 = 𝔱) {z} (u : z ∈ aux_sym_4713 𝔱) : ∀ a ∈ 𝔱, aux_sym_8701 D z a := fun a v =>
  aux_iff_lem_1689.1 (c.symm ▸ aux_sym_7515 v : aux_sym_8218 a ∈ aux_sym_4713 (D.aux_sym_5619 𝔱)) z u
omit [Fact l.Prime] in
theorem aux_iff_lem_1994 (aux_sym_5791 : F.aux_sym_10759) {δ : aux_sym_5046 D.n ℚ} (h : D.aux_sym_7570 𝔱 x) (c : D.aux_sym_5619 𝔱 = 𝔱) (f : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∀ z ∈ D.X, W.aux_sym_816 δ z = z ↔ z = x := by
  have a : ∀ z, W.aux_sym_816 δ z = z ↔ z ∈ aux_sym_4713 𝔱 := fun z => ⟨fun e => aux_lem_33201.2 fun φ => (f _).2 ((eq_of_matrix_linear_map_lem_13 φ δ z).symm.trans
    (congrArg _ e)), fun u => (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (eq_of_matrix_lem_481 δ b).trans (congrArg aux_sym_8218 ((f b).1 v))) u⟩
  have b : ∀ z ∈ aux_sym_4713 𝔱, aux_sym_2902.AuxNs2409 D 𝔱 0 z := fun z u => ⟨aux_lem_11929 ▸ zero_mem _, fun c' v _ => aux_mem_lem_482 c u c' v⟩
  exact fun z u => (a z).trans ⟨fun v => aux_sym_463.aux_eq_lem_4048 aux_sym_5791 (aux_lem_4423 h) ⟨u, sub_mem v h.2.2⟩ (b z v) (b x h.2.2), fun e => e ▸ h.2.2⟩
theorem aux_eq_lem_2135 (h : aux_sym_9993 D g) {X} (c : X ∈ aux_decl_138 D.L (auxDef_8242 l)) : g.map (aux_sym_1197 l) * X = X * g.map (aux_sym_1197 l) := aux_lem_31827 (fun ω w => by
  rw [← eq_of_matrix_ring_hom_lem_15 (aux_sym_1197 l), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (·.map (aux_sym_1197 l)) (h ω (aux_sym_3892.1 w))) c
theorem mem_of_submodule_lem_113 {V : Set (aux_sym_3583 D.n ℚ_[l])} {a} (h : a ∈ Submodule.span ℚ_[l] V) : ε *ᵥ (aux_sym_1197 l ∘ a) ∈ aux_sym_130 ε V :=
  (Submodule.span_le (p := ((aux_sym_130 ε V).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (auxDef_8242 l)).compLeft _))).2 (fun _ => aux_mem_lem_2184) h
omit [Fact l.Prime] in
theorem of_complex_lem_913 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (s : W.auxDef_194 D) {K : Type} [Field K] [CharZero K] {ε : aux_sym_5046 D.n K} (c : ε ∈ aux_decl_138 D.L K) (z : ε ≠ 0)
    (σ₀ : ℂ ≃+* K) {v : aux_sym_3583 D.n ℂ} (h : ∀ σ : ℂ ≃+* K, ε *ᵥ (σ ∘ v) = 0) : v = 0 := by
  have c' := aux_sym_10330 σ₀.symm.toRingHom c
  let f := (ε.map σ₀.symm).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft (Fin D.n)
  have q : ∀ x, f (aux_sym_7755 x) = ε.map σ₀.symm *ᵥ LT.A.aux_sym_364 x := fun x => congrArg _ (funext fun _ => Rat.cast_intCast _)
  refine LT.A.aux_decl_209 a2 (Θ := ε.map σ₀.symm) (fun a b e => aux_injective_lem_79 (LinearMap.ker_eq_bot (f := f).1 ((s.2 _ fun a b (u : _ *ᵥ aux_sym_10744 ℂ b = 0) =>
    show _ *ᵥ aux_sym_10744 ℂ _ = 0 from ?_).resolve_right fun t => z (Matrix.map_injective σ₀.symm.injective ?_))
      ((q a).trans (e.trans (q b).symm)))) v fun σ => ?_
  · rw [← aux_sym_2247, ← aux_eq_lem_13835]
    exact (aux_eq_lem_14165 c' _ _).trans ((congrArg _ u).trans (mulVec_zero _))
  · refine (ext_iff_mulVec.2 fun w => ?_).trans (Matrix.map_zero _ (map_zero _)).symm
    exact (aux_sym_9875 (V := LinearMap.ker (ε.map σ₀.symm).mulVecLin) (fun v => t.ge (Submodule.mem_top (x := v))) w).trans (zero_mulVec w).symm
  · have := (aux_eq_lem_2050 σ₀.symm.toRingHom _ _).symm.trans (congrArg _ (h (σ.trans σ₀)))
    exact (congrArg _ (funext fun i => (σ₀.symm_apply_apply _).symm)).trans (this.trans (funext fun _ => map_zero _))
variable (ε C k y) in
def aux_sym_4990 : Set (aux_sym_5046 D.n (auxDef_8242 l)) := {s | ∃ g ∈ aux_sym_6952 l C k y, s = aux_sym_2 ε (g.map (aux_sym_1197 l))}
theorem aux_decl_443 (aux_sym_1794 : auxDef_9550) (aux_sym_4724 : matrixSubmoduleSubmonoidDef) (aux_sym_8261 : mvpolyMatrixAevalDef) (aux_sym_3795 : auxDef_306) (ht : AuxNs2521.mvpolySubmoduleComplexDef_9 S) (h : (S.C D).AuxStruct101 k y) (pr : AuxNs369 D ε)
    (aux_sym_4243 : Top.AuxNs781 D (D.aux_sym_1508 (D.aux_decl_364 y))) {m : ℕ} (hm : ∀ s ∈ aux_sym_4990 y k (S.C D) ε, (spectrum (auxDef_8242 l) s).ncard ≤ m) :
    ∃ h_step_11544, aux_sym_130 ε (aux_decl_27 l (S.C D) k y) ≤ h_step_11544 ∧ h_step_11544 ≤ LinearMap.range ε.mulVecLin ⊓ aux_sym_9307 D.L (aux_sym_130 ε (aux_decl_27 l (S.C D) k y)) ∧ Lie.Sub D.L h_step_11544 ∧
      (∀ σ : ℂ ≃+* auxDef_8242 l, ∃ (s : ℕ) (Z : Fin s → aux_sym_3583 D.n ℂ) (b : _), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
        b = ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • aux_sym_135 y))) ∧ b ∈ h_step_11544 ∧ ad D.L _ b ^ 3 = ad D.L _ b) ∧
      ∀ b ∈ h_step_11544, (spectrum (auxDef_8242 l) (ad D.L _ b)).ncard ≤ m := by
  have c := aux_sym_3892.2 pr.2.1
  have i := pr.1
  have cm := fun g (u : g ∈ aux_sym_6952 l (S.C D) k y) => aux_eq_lem_2135 (aux_lem_11543 aux_sym_3795 u) c
  obtain ⟨𝒮, h_step_2388⟩ := aux_sym_1794 (auxDef_8242 l) D.n ⟨⟨aux_sym_4990 y k (S.C D) ε, by
    rintro _ _ ⟨g, u, rfl⟩ ⟨g', u', rfl⟩
    exact ⟨_, aux_mem_lem_2042 u u', by rw [Matrix.map_mul, aux_eq_lem_1333 i (cm g u)]⟩⟩, 1, aux_mem_lem_2392 h.1, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), aux_eq_lem_9902]⟩
  replace h_step_2388 : ∀ g, g ∈ 𝒮 ↔ aux_sym_1100 (aux_sym_4990 y k (S.C D) ε) g := h_step_2388
  let 𝒢 : Submonoid (aux_sym_5046 D.n (auxDef_8242 l)) := ⟨⟨{s | aux_sym_10576 D.L s ∧ s * ε = ε * s ∧ s ∈ 𝒮 ∧ ∃ s' ∈ 𝒮, s * s' = 1},
    fun {a b} ⟨a1, a2, a3, a', aux_sym_6438, aux_sym_6135⟩ ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, b', aux_sym_9087, aux_sym_7089⟩ => ⟨a1.mul aux_sym_8407, Commute.mul_left a2 aux_sym_6691, mul_mem a3 aux_sym_5404, _, mul_mem aux_sym_9087 aux_sym_6438,
      by rw [mul_assoc, ← mul_assoc b, aux_sym_7089, one_mul, aux_sym_6135]⟩⟩, (submonoidDef_6 D.L).one_mem.2, Commute.one_left ε, one_mem _, 1, one_mem _, mul_one 1⟩
  let T : Set (aux_sym_3583 D.n (auxDef_8242 l)) := {b | ε *ᵥ b = b ∧ ∃ g : ℕ → _, (∀ j, g j ∈ 𝒢) ∧
    Tendsto (fun j => (aux_sym_1197 l (l ^ (j + 1)))⁻¹ • (g j - 1)) atTop (𝓝 (ad D.L _ b))}
  have aux_sym_4428 : ∀ V : aux_sym_6650 D.n (auxDef_8242 l), (∀ s ∈ 𝒢, ∀ v ∈ V, s *ᵥ v ∈ V) → Submodule.span _ T ≤ aux_sym_9307 D.L V := fun V e =>
    Submodule.span_le.2 fun b ⟨_, g, u, t⟩ => aux_iff_lem_1782.2 fun v w => mem_of_submodule_tendsto_lem t fun j => sub_mem (e _ (u j) v w) w
  have g1 : ∀ g ∈ aux_sym_6952 l (S.C D) k y, aux_sym_2 ε (g.map (aux_sym_1197 l)) ∈ 𝒢 := fun g u => by
    obtain ⟨g', u', e⟩ := aux_eq_lem_14744 u
    exact ⟨aux_lem_4978 c i (of_ring_hom_lem_115 (aux_sym_1197 l) (aux_lem_21427 u)), (aux_eq_lem_11598 i (cm g u)).trans (aux_eq_lem_14089 i).symm, (h_step_2388 _).2 fun Q q => q _ ⟨g, u, rfl⟩, _,
      (h_step_2388 _).2 fun Q q => q _ ⟨g', u', rfl⟩, by
        rw [← aux_eq_lem_1333 i (cm g u), ← Matrix.map_mul, mul_eq_one_comm.1 e, Matrix.map_one _ (map_zero _) (map_one _), aux_eq_lem_9902]⟩
  refine ⟨Submodule.span _ T, aux_sym_6709 (aux_le_lem_10230 (V := ((Submodule.span _ T).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (auxDef_8242 l)).compLeft _)) fun ω w g u a ⟨e, e0, t⟩ => show ε *ᵥ (aux_sym_1197 l ∘ _) ∈ Submodule.span _ T from ?_),
    le_inf (Submodule.span_le.2 fun b u => ⟨b, u.1⟩) (aux_sym_4428 _ fun s u => ?_), fun a u => aux_iff_lem_1782.1 (aux_sym_4428 _ (fun s u => ?_) u),
    fun σ => ?_, fun b u => ?_⟩
  · obtain ⟨z, q⟩ := eq_of_linear_map_lem_69 D.mem c i pr.2.2 (aux_mem_lem_1184 (aux_sym_3892.2 w))
    rw [aux_eq_lem_2050, mulVec_mulVec, show (aux_sym_274 ω).map _ = _ from eq_of_matrix_ring_hom_lem_15 _ ω, q, smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨by rw [mulVec_mulVec, i], fun j => aux_sym_2 ε ((g ^ (e * l ^ (j + 1))).map (aux_sym_1197 l)),
      fun j => g1 _ (pow_mem (S := (⟨⟨aux_sym_6952 l (S.C D) k y, aux_mem_lem_2042⟩, aux_mem_lem_2392 h.1⟩ : Submonoid _)) u _), ?_⟩)
    rw [aux_eq_lem_2242 c, ← aux_eq_lem_10227]
    refine (aux_decl_118 tendsto_const_nhds ((((continuous_id.matrix_map aux_lem_1604).tendsto _).comp t).comp (tendsto_add_atTop_nat 1))).congr fun j => ?_
    beta_reduce
    rw [aux_sym_2, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, ← mul_sub_one, ← mul_smul_comm]
    exact congrArg _ (Matrix.ext fun p q => by simp [one_apply, apply_ite (aux_sym_1197 l)])
  · refine show s ∈ E.PadicMatrixNs.aux_sym_3340 _ _ from ((h_step_2388 s).1 u.2.2.1).aux_sym_378 ?_
    rintro _ ⟨g, u, rfl⟩
    refine fun v m => Submodule.mem_comap.1 (aux_sym_6709 (N := Submodule.comap (mulVecLin (aux_sym_2 ε (g.map (aux_sym_1197 l)))) _) (fun a w => ?_) m)
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, aux_eq_lem_11598 i (cm g u), ← mulVec_mulVec, ← aux_eq_lem_2050]
    exact aux_mem_lem_2184 (aux_mem_lem_165 aux_sym_3795 u a w)
  · obtain ⟨a1, a2, a3, s', aux_sym_6438, aux_sym_6135⟩ := id u
    have aux_sym_1912 := mul_eq_one_comm.1 aux_sym_6135
    refine (Submodule.span_le (s := T) (p := Submodule.comap s.mulVecLin (Submodule.span _ T))).2 fun b ⟨e, g, v, t⟩ => Submodule.subset_span ⟨by
      rw [mulVecLin_apply, mulVec_mulVec, ← a2, ← mulVec_mulVec, e], fun j => s * g j * s', fun j => mul_mem (mul_mem u (v j))
        ⟨a1.aux_decl_130 aux_sym_6135, by rw [← mul_one (s' * ε), ← aux_sym_6135, ← mul_assoc, mul_assoc s', ← a2, ← mul_assoc, aux_sym_1912, one_mul], aux_sym_6438, s, a3, aux_sym_1912⟩, ?_⟩
    rw [mulVecLin_apply, a1.aux_eq_lem_13733 aux_sym_6135]
    refine (aux_decl_118 (aux_decl_118 tendsto_const_nhds t) tendsto_const_nhds).congr fun j => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, aux_sym_6135]
  · obtain ⟨s, Z, b, aux_sym_5944, e, aux_sym_5404, H⟩ := aux_sym_3163 ht h σ
    obtain ⟨A, A1, A2⟩ := aux_sym_4391 (D.aux_sym_1508 (D.aux_decl_364 y))
    choose f hf using fun j => aux_sym_9875 (V := aux_sym_3555 D.L (aux_sym_3042 (auxDef_8242 l) A)) (fun v => aux_lem_21184 (by
      rintro _ ⟨ω, w, a, u, rfl⟩
      rw [← A2 a u, ← aux_sym_2247, ← aux_sym_2247]
      exact aux_mem_lem_700 (aux_mem_lem_1184 (aux_sym_3892.2 w)) _) v (aux_sym_4243.2 trivial)) (Pi.single j 1)
    let F := LinearMap.mulLeft _ ε ∘ₗ (transposeLinearEquiv _ _ (auxDef_8242 l) _).toLinearMap ∘ₗ (ofLinearEquiv (auxDef_8242 l)).toLinearMap ∘ₗ LinearMap.pi f
    have hF : ∀ g, (∀ X ∈ aux_decl_138 D.L (auxDef_8242 l), g * X = X * g) → F (g * aux_sym_3042 _ A) + (1 - ε) = aux_sym_2 ε g := fun g q =>
      congrArg (ε * · + (1 - ε)) (Matrix.ext fun p j => (congrFun (hf j g q) p).trans (by simp))
    have h_step_37139 : ad D.L _ (ε *ᵥ b) ^ 3 = ad D.L _ (ε *ᵥ b) := by
      rw [aux_eq_lem_2242 c, Commute.mul_pow (aux_sym_3892.1 c b), aux_sym_5404, pow_three, i, i]
    have m : ∀ z ≠ 0, aux_sym_255 (ad D.L _ (ε *ᵥ b)) z ∈ 𝒮 := fun z z0 => (h_step_2388 _).2 (by
      rw [aux_eq_lem_2242 c, ← aux_eq_lem_8257 i (aux_sym_3892.1 c b), ← hF _ fun X q => aux_eq_lem_11522 (aux_sym_3892.1 q b).symm]
      exact (H A A1 z z0).map F _ fun _ ⟨g, u, e⟩ => ⟨g, u, e ▸ hF _ fun X => aux_eq_lem_2135 (aux_lem_11543 aux_sym_3795 u)⟩)
    exact ⟨s, Z, _, fun i => (aux_sym_5944 i).2, congrArg _ e, Submodule.subset_span ⟨by rw [mulVec_mulVec, i], _, fun j => ⟨aux_lem_7313 h_step_37139 (aux_sym_4070 j).2,
      aux_eq_lem_11522 (aux_sym_3892.1 c _).symm, m _ (aux_sym_4070 j).2, _, m _ (inv_ne_zero (aux_sym_4070 j).2), aux_eq_lem_7765 h_step_37139 (aux_sym_4070 j).2⟩, tendsto_nhds_of_norm_lem _ aux_sym_4070 tendsto_nhds_lem_34⟩, h_step_37139⟩
  · obtain ⟨𝒬, q⟩ := aux_sym_8261 D.n m
    refine aux_sym_4724 _ _ m 𝒢 _ (fun j => (aux_sym_4070 j).1) tendsto_nhds_lem_34 (fun s u => (q _ s).2 fun Q v => ?_) _
      (Submodule.span_mono (Set.image_subset_iff.2 fun _ u => u.2) (Submodule.apply_mem_span_image_of_mem_span (aux_sym_5248 D.L _) u))
    simp only [aeval_def, eval₂_eq_eval_map] at q ⊢
    exact (h_step_2388 s).1 u.2.2.1 _ fun a w => (q _ a).1 (hm a w) Q v
theorem norm_le_lem_265 (aux_sym_8261 : mvpolyMatrixAevalDef) (g₀ : aux_sym_5046 D.n ℚ_[l]) : ∃ J, ∀ g : aux_sym_5046 D.n ℚ_[l], ‖g - g₀‖ ≤ ‖(l : ℚ_[l])‖ ^ J →
    (spectrum (auxDef_8242 l) (aux_sym_2 ε (g₀.map (aux_sym_1197 l)))).ncard ≤ (spectrum (auxDef_8242 l) (aux_sym_2 ε (g.map (aux_sym_1197 l)))).ncard := by
  rcases e : (spectrum (auxDef_8242 l) (aux_sym_2 ε (g₀.map (aux_sym_1197 l)))).ncard with _ | m
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, q⟩ := aux_sym_8261 D.n m
  simp only [aeval_def, eval₂_eq_eval_map] at q
  obtain ⟨Q, u⟩ := not_forall.1 ((q _ _).not.1 (m.lt_succ_self.trans_eq e.symm).not_ge)
  obtain ⟨r, p, b⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun ((continuous_eval (map (algebraMap ℤ (auxDef_8242 l)) Q)).comp (continuous_pi
    fun i : Fin D.n × Fin D.n => (((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map aux_lem_1604)).add
      (continuous_const (y := 1 - ε))).matrix_elem i.1 i.2)) (continuous_const (y := 0))) g₀ (Classical.not_imp.1 u).2
  obtain ⟨J, j⟩ := (aux_decl_442 (l := l) 1 p).exists
  exact ⟨J, fun g d => not_le.1 fun w => b (mem_ball_iff_norm.2 (d.trans_lt (mul_one (‖(l : ℚ_[l])‖ ^ J) ▸ j)))
    ((q _ _).1 w Q (Classical.not_imp.1 u).1)⟩
theorem aux_le_lem_4845 (c : ε ∈ aux_decl_138 D.L (auxDef_8242 l)) (i : ε * ε = ε) {a v} (m : g ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a}) (z : v ≠ 0)
    (e : g *ᵥ v = v) (e' : ad D.L ℚ_[l] a *ᵥ v = 0) :
    (spectrum (auxDef_8242 l) (aux_sym_2 ε (g.map (aux_sym_1197 l)))).ncard ≤ (spectrum (auxDef_8242 l) (ad D.L _ (ε *ᵥ (aux_sym_1197 l ∘ a)))).ncard := by
  obtain ⟨P, t, e1, e2⟩ : ∃ (P : Polynomial (auxDef_8242 l)) (t : ℚ_[l]), g *ᵥ v = t • v ∧
      ε * g.map (aux_sym_1197 l) + aux_sym_1197 l t • (1 - ε) = Polynomial.aeval (ε * ad D.L _ (aux_sym_1197 l ∘ a)) P ∧ g.map (aux_sym_1197 l) * ε = ε * g.map (aux_sym_1197 l) := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem g m => exact ⟨.X, 0, by rw [m, e', zero_smul], by rw [m, aux_eq_lem_10227, map_zero, zero_smul, add_zero, Polynomial.aeval_X],
        by rw [m, aux_eq_lem_10227, aux_sym_3892.1 c]⟩
    | algebraMap t =>
      have : (algebraMap ℚ_[l] (aux_sym_5046 D.n ℚ_[l]) t).map (aux_sym_1197 l) = aux_sym_1197 l t • 1 := Matrix.ext fun p q => by
        rw [map_apply, algebraMap_matrix_apply, Matrix.smul_apply, one_apply]
        split_ifs
        exacts [(mul_one _).symm, (map_zero _).trans (mul_zero _).symm]
      exact ⟨Polynomial.C (aux_sym_1197 l t), t, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by
        rw [this, Polynomial.aeval_C, mul_smul_comm, ← smul_add, mul_one, add_sub_cancel, Algebra.algebraMap_eq_smul_one (aux_sym_1197 l t)],
        by rw [this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    | add a b _ _ p q =>
      obtain ⟨P, t, p1, p2, aux_sym_838⟩ := p
      obtain ⟨Q, s, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q
      rw [Matrix.map_add _ (map_add _)]
      exact ⟨P + Q, t + s, by rw [add_mulVec, p1, aux_sym_1323, add_smul], by rw [map_add, map_add, ← p2, ← aux_sym_1492, mul_add, add_smul]; abel,
        by rw [add_mul, mul_add, aux_sym_838, aux_sym_4257]⟩
    | mul a b _ _ p q =>
      obtain ⟨P, t, p1, p2, aux_sym_838⟩ := p
      obtain ⟨Q, s, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q
      have h : ε * a.map (aux_sym_1197 l) * ε = ε * a.map (aux_sym_1197 l) := by rw [mul_assoc, aux_sym_838, ← mul_assoc, i]
      rw [Matrix.map_mul]
      refine ⟨P * Q, t * s, by rw [← mulVec_mulVec, aux_sym_1323, mulVec_smul, p1, smul_smul, mul_comm], ?_, Commute.mul_left aux_sym_838 aux_sym_4257⟩
      rw [map_mul, map_mul, ← p2, ← aux_sym_1492]
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
  obtain rfl : t = 1 := smul_left_injective _ z (e1.symm.trans (e.trans (one_smul _ v).symm))
  haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 z).choose⟩
  rw [map_one, one_smul] at e2
  rw [aux_sym_2, e2.1, aux_eq_lem_2242 c, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)]
  exact Set.ncard_image_le (finite_spectrum _)

theorem aux_sym_8372 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_8421 : aux_sym_3388) (aux_sym_3795 : auxDef_306) (aux_sym_1794 : auxDef_9550) (aux_sym_4724 : matrixSubmoduleSubmonoidDef) (aux_sym_8261 : mvpolyMatrixAevalDef) (aux_sym_6360 : auxDef_13449)
    (aux_sym_4045 : auxDef_8059) (fr : complexDef_568) (aux_sym_8675 : AuxNs2521.primeDef_121) (aux_sym_3262 : AuxNs2424.auxDef_591 S) (ht : AuxNs2521.mvpolySubmoduleComplexDef_9 S) (aux_sym_1573 : E.auxDef_1748 S) (iso : auxDef_388 S) : auxDef_8819 S := by
  intro D U₀ y k l _ ε aux_sym_10991 cr mt aux_sym_6281 aux_sym_10199 pr h_step_11407
  have c := aux_sym_3892.2 pr.2.1
  have aux_sym_9127 : l.Prime := Fact.out
  obtain ⟨r₀, _, r2, aux_sym_10448⟩ := aux_sym_8675 D U₀ aux_sym_10991
  obtain ⟨c₀, c', ζ, -, az, H⟩ := aux_sym_3262 D (let ⟨_, E, p, a, _⟩ := aux_sym_10991; ⟨E, p, a⟩) r₀ r2
  have := aux_sym_10199.2.1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨k₁, aux_sym_5336, aux_sym_7635, n1⟩ := aux_sym_4045 D _ (k ⊔ ℚ⟮ζ⟯) y (r₀ * l ^ 2) (aux_lem_15314 aux_sym_10199 le_sup_left inferInstance) (Nat.mul_pos (by omega) (aux_sym_17 2))
  obtain ⟨g₀, ⟨u₀, ⟨σ₀, f₀, m₀⟩, t₀⟩, e₀⟩ := Nat.sSup_mem (s := (fun g => (spectrum (auxDef_8242 l) (aux_sym_2 ε (g.map (aux_sym_1197 l)))).ncard) '' aux_sym_6952 l (S.C D) k₁ y)
    ⟨_, 1, aux_mem_lem_2392 aux_sym_10199.1, rfl⟩ ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ aux_le_lem_3046 _⟩
  obtain ⟨h_step_11544, h1, h2, h3, h4, h5⟩ := aux_decl_443 aux_sym_1794 aux_sym_4724 aux_sym_8261 aux_sym_3795 ht aux_sym_7635 pr (by rw [mt, ((aux_sym_5655 D U₀ y).2 aux_sym_6281.1.1).2.1]; exact aux_sym_10991.1)
    fun _ ⟨g, u, e⟩ => e₀.ge.trans' (le_csSup ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ aux_le_lem_3046 _⟩ ⟨g, u, congrArg (fun s => (spectrum (auxDef_8242 l) s).ncard) e.symm⟩)
  obtain ⟨J, aux_sym_5952⟩ := norm_le_lem_265 (ε := ε) aux_sym_8261 g₀
  obtain ⟨k₂, aux_sym_5555, aux_sym_4725, aux_sym_6544⟩ := aux_sym_4045 D _ k₁ y (l ^ J) aux_sym_7635 (aux_sym_17 J)
  obtain ⟨η, hη⟩ := aux_exists_lem_182 aux_sym_7635
  obtain ⟨r, aux_sym_6612, -, hg⟩ := (aux_sym_1573 D).choose_spec y k₁ η aux_sym_7635 hη
  obtain ⟨p, v, cp, pd, aux_sym_6865⟩ := fr k₂ σ₀ (r * (c'.factorial * (15 * l))) aux_sym_4725.2.1 (by have := aux_sym_9127.pos; positivity)
  rw [v.hp.1.dvd_mul, v.hp.1.dvd_mul, not_or, not_or, v.hp.1.dvd_factorial, ← v.hp.1.coprime_iff_not_dvd (n := 15 * l)] at pd
  have fv1 : ∀ a ∈ k₁, v.σ a = a := fun a u => (aux_sym_6865 a (aux_sym_5555 u)).trans (f₀ a u)
  obtain ⟨γ, mγ⟩ := (aux_sym_8421 D _ k₁ y aux_sym_7635).2.1 v.σ fv1
  obtain ⟨g, tg⟩ := aux_exists_lem_238 (l := l) mγ
  have gg : g ∈ aux_sym_6952 l (S.C D) k₁ y := ⟨γ, ⟨_, fv1, mγ⟩, tg⟩
  have aux_sym_9490 := ((S.C D).wf _ _ _ _ mγ).2.2.2.1
  obtain ⟨E, e, x, w, 𝔱, δ₀, δ, L, -⟩ := H p v y γ cp (aux_sym_10448 y aux_sym_10199.1 (mt ▸ (aux_lem_32166 aux_sym_10199.1).2.2)) (aux_lem_30736 (aux_sym_9490 _ _ (Nat.mul_pos (by omega)
    (aux_sym_17 2)) (dvd_mul_right _ _)) (aux_sym_9260 (dvd_mul_right _ _) (n1 γ ⟨_, fv1, mγ⟩))) (not_le.1 pd.2.1)
    (fv1 ζ (aux_sym_5336 (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ)))) (hg p v pd.1 fv1) mγ
  have aux_sym_1771 : D.aux_sym_5619 𝔱 = 𝔱 := Submodule.ext fun b => aux_iff_lem_1823.trans (L.tor.2.1 b).symm
  have lv : ∀ i, aux_sym_7836.AuxNs34 p (15 ^ 3 * l ^ i) := fun i => ⟨Nat.mul_pos (by norm_num) (aux_sym_17 i), Dvd.dvd.mul_right (by decide) _,
    Nat.Coprime.mul_left (pd.2.2.coprime_mul_right_right.symm.pow_left 3) (pd.2.2.coprime_mul_left_right.symm.pow_left i)⟩
  have aux_sym_4323 : ∀ j, w (15 ^ 3 * l ^ j) ∈ D.aux_sym_5807 3 ∧ aux_sym_2711 (l ^ j) (w (15 ^ 3 * l ^ j)).1 (w (15 ^ 3 * l ^ (j + 1))).1 := fun j =>
    ⟨(L.aux_sym_6375 _ (lv j)).1, aux_sym_9260 (dvd_mul_left _ _) ((L.aux_sym_6375 _ (lv j)).2 _ (lv _) (mul_dvd_mul_left _ (pow_dvd_pow l j.le_succ)))⟩
  obtain ⟨W, aux_sym_8043⟩ := aux_exists_lem_420 (l := l) fun j => (aux_sym_4323 j).2
  have aux_sym_6175 := (aux_lem_15090 aux_sym_4323 aux_sym_8043).1
  obtain ⟨aux_sym_10936, h_step_20328, aux_sym_9400⟩ := aux_lem_273 aux_sym_6175
  obtain ⟨N, -, aux_sym_2809⟩ := L.reg.2
  obtain ⟨k₃, aux_sym_5959, -⟩ := (iso D cr).choose_spec x δ₀ N L.reg.1 aux_sym_2809 L.tor.1.1 (aux_iff_lem_1994 aux_sym_5791 L.tor.1 aux_sym_1771 L.tor.2.2)
  have := aux_sym_7635.2.1
  have := aux_sym_5959.2.1
  have le : ∀ k' : AuxStruct297, FiniteDimensional ℚ k' → aux_decl_27 l (S.C D) k' y = aux_decl_27 l (S.C D) k y := fun k' f =>
    (aux_le_lem_5210 aux_sym_6360 aux_sym_10199.2.1).antisymm (aux_le_lem_5210 aux_sym_6360 f)
  rw [le k₁ aux_sym_7635.2.1] at h1 h2
  obtain ⟨⟨a, la⟩, lq⟩ := aux_sym_6360 _ D.L l g ⟨_, D.mem⟩ (aux_lem_3888 gg)
  have fx : ∀ t ∈ 𝔱, g *ᵥ W *ᵥ aux_sym_9275 t = W *ᵥ aux_sym_9275 t := fun t u => (mulVec_mulVec _ _ _).trans (aux_sym_7292.on (aux_sym_7292.mul tg aux_sym_8043) aux_sym_8043 (fun A q j i => by
    have := dvd_add (aux_lem_32960 (aux_sym_9490 _ _ (lv j).1 (dvd_mul_left _ _)) ((w (15 ^ 3 * l ^ j)).1 *ᵥ A) i)
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (L.fix _ (lv j) A q i))
    rwa [← Pi.add_apply, sub_add_sub_cancel, mulVec_mulVec] at this) u)
  obtain ⟨t, u, t0⟩ := (Submodule.ne_bot_iff 𝔱).1 fun z => aux_sym_6281.1.2 (eq_bot_iff.2 fun b _ => z.le ((L.tor.2.1 b).2 fun a u => by
    rw [(Submodule.mem_bot ℚ).1 (z.le u), aux_eq_zero_lem_1359, zero_mulVec]))
  have aux_sym_4537 : ∀ b ∈ h_step_11544, (spectrum (auxDef_8242 l) (ad D.L _ b)).ncard ≤ (spectrum (auxDef_8242 l) (ad D.L _ (ε *ᵥ (aux_sym_1197 l ∘ a)))).ncard := fun b q => by
    obtain ⟨u', m', e'⟩ := (S.C D).inv _ _ _ _ m₀
    obtain ⟨g', t'⟩ := aux_exists_lem_238 (l := l) m'
    have i' := mul_eq_one_comm.1 (((aux_sym_7292.mul t' t₀).eq (.const 1) fun j => e' _ (aux_sym_17 j)).trans aux_eq_lem_7853)
    refine ((h5 b q).trans (aux_sym_5952 g ?_)).trans (aux_le_lem_4845 c pr.1 ((lq a la).2.2 (aux_lem_33421 (j := 0) (norm_le_lem_80 (fun u q =>
      ⟨_, Nat.mul_pos (by omega) (aux_sym_17 2), dvd_mul_left _ _, n1 u q⟩) gg))) (fun z => t0 (funext fun i => Rat.cast_eq_zero.1
        (congrFun (show aux_sym_9275 (l := l) t = 0 by rw [← one_mulVec (aux_sym_9275 t), ← h_step_20328, ← mulVec_mulVec, z, mulVec_zero]) i))) (fx t u)
          (aux_eq_zero_lem_641 la (fx t u)))
    rw [show g - g₀ = g₀ * (g' * g - 1) by rw [mul_sub, ← mul_assoc, i', one_mul, mul_one]]
    exact (aux_sym_1545 ((aux_sym_10707 zero_le_one).2 (aux_sym_7292.aux_sym_2926 t₀)) _).trans ((aux_sym_10707 (by positivity)).2 (norm_le_lem_80 (fun u q => ⟨_, aux_sym_17 J, dvd_rfl, aux_sym_6544 u q⟩)
      ⟨_, ⟨v.σ.trans σ₀.symm, fun z q => σ₀.symm_apply_eq.2 (aux_sym_6865 z q), (S.C D).mul _ _ _ _ _ _ _ mγ m'⟩, aux_sym_7292.mul t' tg⟩))
  have a0 : ε *ᵥ (aux_sym_1197 l ∘ a) ∈ h_step_11407 := aux_mem_lem_2184 (le k₁ aux_sym_7635.2.1 ▸ lie_mem' gg la)
  refine ⟨k₁ ⊔ k₃, p, v, E, x, fun j => w (15 ^ 3 * l ^ j), 𝔱, W, h_step_11544, _, ⟨a0, ?_⟩, ⟨⟨aux_sym_10991, cr, mt, aux_sym_6281, pd.2.2⟩,
    ⟨aux_lem_15314 aux_sym_7635 le_sup_left inferInstance, aux_lem_15314 aux_sym_5959 le_sup_right inferInstance, L.tor.1, aux_sym_1771⟩, fun j => ⟨(aux_sym_4323 j).1, (aux_sym_4323 j).2, by
      rw [mul_pow, ← pow_mul, mul_comm j]; exact (L.step _ (lv _)).2⟩, aux_sym_8043.congr fun _ => (aux_eq_lem_2241 _).symm⟩, le _ inferInstance,
    fun z => ?_, h1, h2, h3, fun σ => let ⟨s, Z, _, a, b, c, _⟩ := h4 σ; ⟨s, Z, a, b ▸ c⟩, aux_sym_4537⟩
  · have := submodule_mem_lem_28 (U := 𝔱) (y := W⁻¹ *ᵥ a) fun t u => by
      rw [← one_mulVec (aux_sym_10744 _ t), ← h_step_20328, ← mulVec_mulVec, ← aux_sym_10576.aux_sym_1028 aux_sym_9400.2, aux_eq_lem_10312, show _ *ᵥ W *ᵥ aux_sym_10744 _ t = 0 from aux_eq_zero_lem_641 la (fx t u),
        neg_zero, mulVec_zero]
    rw [← one_mulVec a, ← aux_sym_10936, ← mulVec_mulVec]
    rw [aux_sym_1771] at this
    generalize W⁻¹ *ᵥ a = b at this
    exact mem_of_submodule_lem_113 (Submodule.apply_mem_span_image_of_mem_span W.mulVecLin this)
  · rw [(Submodule.mem_bot _).1 (z.le a0), aux_eq_zero_lem_1359] at aux_sym_4537
    haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 t0).choose⟩
    rw [spectrum.zero_eq, Set.ncard_singleton] at aux_sym_4537
    have aux_sym_3129 := of_complex_lem_913 a2 (aux_lem_29400 cr) c (fun z => pr.2.2.1.1 (by simp [z])) (aux_sym_6671.E.AuxNs4533.aux_lem_11617 l).some (v := -I • aux_sym_135 y) fun σ => by
      obtain ⟨s, Z, b, aux_sym_5944, e, m, aux_sym_5404⟩ := h4 σ
      have aux_sym_3389 : b = 0 := by_contra fun z => by
        have u : ∀ t : auxDef_8242 l, t ≠ 0 → IsUnit (algebraMap _ _ t - ad D.L _ b) := fun t t0 => by_contra fun q => t0
          ((Set.ncard_le_one (finite_spectrum _)).1 (aux_sym_4537 b m) t q 0 (spectrum.zero_mem _ fun q => z
            ((mulVec_injective_iff_isUnit.2 q) ((aux_sym_6513 b).trans (mulVec_zero _).symm))))
        refine z (aux_eq_zero_lem_300 D.mem (((u 1 one_ne_zero).mul (u (-1) (by simp))).mul_right_eq_zero.1 ?_))
        rw [map_neg, map_one, ← sub_eq_zero.2 aux_sym_5404]
        noncomm_ring
      have q := list_prod_mem_of_submonoid_lem aux_sym_5944 (P := submonoidDef_6 D.L ⊓ Submonoid.centralizer (aux_decl_138 D.L ℂ)) fun i a => ⟨a, fun X q => ((Commute.one_right X).add_right
        (aux_sym_3892.1 q (Z i))).add_right ((Commute.pow_right (aux_sym_3892.1 q (Z i)) 2).smul_right _)⟩
      have aux_sym_1492 := congrArg (·.map σ.toRingHom) (q.2 _ (aux_sym_10330 σ.symm.toRingHom c))
      simp only [Matrix.map_mul] at aux_sym_1492
      rw [show (ε.map σ.symm.toRingHom).map σ.toRingHom = ε from Matrix.ext fun _ _ => σ.apply_symm_apply _] at aux_sym_1492
      refine mulVec_injective_iff_isUnit.2 (of_ring_hom_lem_197 σ.toRingHom q.1).1 ?_
      rw [mulVec_zero, mulVec_mulVec, ← aux_sym_1492, ← mulVec_mulVec, ← aux_sym_3389, e]
      exact congrArg _ (aux_eq_lem_2050 σ.toRingHom _ _).symm
    refine aux_sym_6281.1.2 (mt ▸ le_bot_iff.1 (sInf_le ⟨(aux_sym_122.aux_lem_18342 aux_sym_10199.1).2.1, ?_⟩))
    rw [show y = 0 from funext fun i => by simpa [aux_sym_135] using congrFun aux_sym_3129 i]
    exact zero_mem _
end aux_sym_6671.E7
