import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.Polynomial.PolyMatrixSubmodule15
import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule20
import Proofs.Matrix.MatrixLinearMapRingHom12

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_10729
open Matrix aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.LT.A.K aux_sym_6671.aux_sym_2639.R Filter Topology
open Algebra (adjoin commute_of_mem_adjoin_singleton_of_commute commute_of_mem_adjoin_self)
open aux_sym_2639 (aux_sym_6650 aux_sym_9307 aux_decl_579 aux_sym_251 AuxNs369)
open aux_sym_10278 (aux_sym_9701)
variable {n : ℕ} {L : MatrixSumStruct n} {A B M N X e ω : aux_sym_5046 n ℂ} {S W : aux_sym_6650 n ℂ} {a b u v w x : aux_sym_3583 n ℂ} {μ : ℂ}

theorem aux_lem_6418 (h : ∀ μ ∈ spectrum ℂ A, μ = 0) : IsNilpotent A := by
  have e := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun μ m => h μ (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))] at e
  exact ⟨A.charpoly.roots.card, by simpa using (congrArg (Polynomial.aeval A) e).symm.trans A.aeval_self_charpoly⟩
theorem aux_eq_zero_lem_275 (h : IsNilpotent N) (e : N *ᵥ v = μ • v) : N *ᵥ v = 0 := by
  obtain ⟨k, h⟩ := h
  have := aux_sym_5461 N (.X ^ k) μ v e
  simp only [map_pow, Polynomial.aeval_X, h, zero_mulVec, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [e]
  exact smul_eq_zero.2 ((smul_eq_zero.1 this.symm).imp_left eq_zero_of_pow_eq_zero)
theorem aux_sym_7829 (c : Commute A B) (v : aux_sym_3583 n ℂ) : A *ᵥ B *ᵥ v = B *ᵥ A *ᵥ v := by
  rw [mulVec_mulVec, c.eq, mulVec_mulVec]
theorem complex_ne_zero_lem_88 (c : Commute B A) (m : μ ∈ spectrum ℂ B) : ∃ w, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ χ : ℂ, A *ᵥ w = χ • w := by
  obtain ⟨v, z, e⟩ := aux_iff_lem_723.1 m
  obtain ⟨w, p, q⟩ := aux_ne_zero_lem_544 (A := A) (W := LinearMap.eqLocus B.mulVecLin (μ • (.id : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_3583 n ℂ)))
    (fun w (k : B *ᵥ w = μ • w) => show B *ᵥ A *ᵥ w = μ • A *ᵥ w by rw [aux_sym_7829 c, k, mulVec_smul]) e z
  exact ⟨w, q.1, p, q.2⟩
theorem aux_sym_62 (c : Commute A B) (h : ∀ z : ℂ, aux_decl_579 (A + z • B) ≤ aux_decl_579 A) : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (B - M) := by
  obtain ⟨P, hP⟩ : ∃ P : Set (ℂ × ℂ), ∀ p, p ∈ P ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v := ⟨setOf _, fun _ => Iff.rfl⟩
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((hP p).1 m).elim fun v k =>
    ⟨aux_iff_lem_723.2 ⟨v, k.1, k.2.1⟩, aux_iff_lem_723.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨z, hz⟩ := (f.image2 (fun p q : ℂ × ℂ => (p.1 - q.1) / (q.2 - p.2)) f).exists_notMem
  have i : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f)
    ((Set.ncard_le_ncard_of_injOn (fun p => p.1 + z * p.2) (fun p m => ((hP p).1 m).elim fun v k => aux_iff_lem_723.2 ⟨v, k.1, by
      rw [add_mulVec, smul_mulVec, k.2.1, k.2.2, add_smul, mul_smul]⟩) (fun p m q m' (t : _ + _ = _ + _) => by
        have : q.2 = p.2 := by_contra fun k => hz ⟨p, m, q, m', (div_eq_iff (sub_ne_zero.2 k)).2 (by linear_combination t)⟩
        exact Prod.ext (by rw [this] at t; exact add_right_cancel t) this.symm) (A + z • B).finite_spectrum).trans
      ((h z).trans (Set.ncard_le_ncard (fun χ m => by
        obtain ⟨w, a, b, l, d⟩ := complex_ne_zero_lem_88 c m
        exact ⟨(χ, l), (hP _).2 ⟨w, a, b, d⟩, rfl⟩) (f.image _))))) f
  obtain ⟨M, m, k⟩ := aux_lem_24774 A fun χ => (Function.invFunOn Prod.fst P χ).2
  refine ⟨M, m, aux_lem_6418 fun μ t => ?_⟩
  obtain ⟨w, a, b, χ, d⟩ := complex_ne_zero_lem_88 (c.symm.sub_left (commute_of_mem_adjoin_self m).symm) t
  rw [sub_mulVec, k χ w d, sub_eq_iff_eq_add, ← add_smul] at b
  exact add_eq_right.1 (congrArg Prod.snd (i.leftInvOn_invFunOn ((hP (χ, _)).2 ⟨w, a, d, b⟩))).symm
theorem aux_sym_5331 (aux_sym_8599 : Commute X A) (cN : Commute N A) (k : IsNilpotent N) (h : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (X - M))
    (h' : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (N + X - M)) : (N * X).trace = 0 := by
  obtain ⟨M, m, h⟩ := h
  obtain ⟨M', m', h'⟩ := h'
  have z : ∀ {P Q : aux_sym_5046 n ℂ}, Commute P Q → IsNilpotent Q → (P * Q).trace = 0 := fun c q =>
    (isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left q)).eq_zero
  have c := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m
  have c' := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m'
  have d := c' (c (.refl A)).symm
  have t1 := z ((Commute.refl X).sub_right (c aux_sym_8599)) h
  have aux_sym_9222 := z ((Commute.refl _).sub_right (c' (cN.add_left aux_sym_8599))) h'
  have aux_sym_9739 := z ((c (cN.add_left aux_sym_8599)).symm.sub_right d) h'
  have aux_sym_7625 := z ((c' aux_sym_8599).symm.sub_right d.symm) h
  simp only [mul_sub, mul_add, add_mul, trace_add, trace_sub, trace_mul_comm X N, (c aux_sym_8599).eq, (c' aux_sym_8599).eq, (c' cN).eq, d.eq,
    z (c cN).symm k, z (c' cN).symm k, z (.refl N) k] at t1 aux_sym_9222 aux_sym_9739 aux_sym_7625
  linear_combination (aux_sym_9222 - t1 + aux_sym_7625 - aux_sym_9739) / 2
theorem aux_sym_10206 (d : aux_sym_235 A) (d' : aux_sym_235 B) (c : Commute B A) (h : ∀ (μ ν : ℂ) v, A *ᵥ v = μ • v → B *ᵥ v = ν • v → M *ᵥ v = 0) : M = 0 := by
  classical
  refine d.ext fun μ v e => ?_
  obtain ⟨P, m, k⟩ := aux_lem_24774 A fun t => if t = μ then 1 else 0
  have p : A * P = μ • P := d.ext fun t w f => by
    rw [← mulVec_mulVec, smul_mulVec, k t w f, mulVec_smul, f]
    by_cases q : t = μ <;> simp [q]
  have q : M * P = 0 := d'.ext fun ν w f => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact h μ ν _ (by rw [mulVec_mulVec, p, smul_mulVec]) (by
      rw [aux_sym_7829 (commute_of_mem_adjoin_singleton_of_commute m c), f, mulVec_smul])
  simpa [← mulVec_mulVec, k μ v e] using congrArg (· *ᵥ v) q
theorem aux_sym_215 (h : ∀ᶠ t in 𝓝 (0 : ℂ), (A + t • B).det = 0) : (A + B).det = 0 := by
  have d : Differentiable ℂ fun t : ℂ => (A + t • B).det := by
    simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) h) 1
open scoped Matrix.Norms.Operator in
theorem aux_sym_10587 (a : aux_sym_3583 n ℂ →ₗ[ℂ] aux_sym_5046 n ℂ) (h : ∀ v, M *ᵥ v + a v *ᵥ u = v) : ∀ᶠ x in 𝓝 u, ∃ v, NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v) = x := by
  let B : aux_sym_5046 n ℂ →L[ℂ] aux_sym_3583 n ℂ →L[ℂ] aux_sym_3583 n ℂ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : aux_sym_5046 n ℂ →L[ℂ] aux_sym_5046 n ℂ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  obtain ⟨f, f1, f2⟩ : ∃ f : aux_sym_3583 n ℂ →L[ℂ] aux_sym_3583 n ℂ, (∀ v, f v = M *ᵥ v + a v *ᵥ u) ∧
      HasStrictFDerivAt (fun v => NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v)) f 0 := ⟨_, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 (h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply
      ((B M).hasStrictFDerivAt.const_add u) :)⟩
  have := f2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, (f1 v).trans (h v)⟩)
  rw [map_zero, NormedSpace.exp_zero, mulVec_zero, add_zero, one_mulVec] at this
  exact this.ge range_mem_map

variable (L S) in
def aux_sym_10149 : aux_sym_6650 n ℂ := ⨅ a ∈ S, LinearMap.ker (ad L ℂ a).mulVecLin
theorem complex_iff_lem_39 : x ∈ aux_sym_10149 L S ↔ ∀ a ∈ S, ad L ℂ a *ᵥ x = 0 := by
  simp only [aux_sym_10149, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
theorem aux_eq_zero_lem_1496 (s : aux_sym_5784 L S) (m : x ∈ aux_sym_10149 L S) (h : ∀ y ∈ aux_sym_10149 L S, aux_decl_12 L x y = 0) : x = 0 := by
  obtain ⟨c, c1, c2, aux_sym_10146⟩ := s.inv
  exact aux_sym_10146 x (h _ (complex_iff_lem_39.2 fun a k => aux_sym_10146 _ (by
    rw [show c (ad L ℂ a *ᵥ c x) = 0 from (c1 a x).trans (complex_iff_lem_39.1 m _ (c2 a k)), aux_decl_12, mulVec_zero, dotProduct_zero])))
theorem aux_sym_3714 (d : aux_sym_235 (ad L ℂ a)) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) (k : ad L ℂ a *ᵥ x = 0)
    (h : ∀ y ∈ W, ad L ℂ a *ᵥ y = 0 → aux_decl_12 L x y = 0) : ∀ y ∈ W, aux_decl_12 L x y = 0 := by
  intro y m
  obtain ⟨M, p, q⟩ := d.aux_sym_9828
  have := h _ (sub_mem m (aux_sym_472 p N _ (N y m))) (q y).1
  rwa [aux_decl_12, mulVec_sub, dotProduct_sub, (q y).2, sub_eq_add_neg, ← aux_eq_lem_8861, k, zero_dotProduct, add_zero] at this
variable (L S e) in
def aux_sym_1158 : Prop := e * e = e ∧ (∀ a b, aux_decl_12 L (e *ᵥ a) b = aux_decl_12 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = S
theorem aux_sym_1158.aux_sym_208 (p : aux_sym_1158 L e S) : x ∈ S ↔ e *ᵥ x = x := by
  exact ⟨fun m => (p.2.2.ge m).elim fun y k => by rw [← k, mulVecLin_apply, mulVec_mulVec, p.1], fun k => p.2.2.le ⟨x, k⟩⟩
theorem aux_sym_1158.le (p : aux_sym_1158 L e S) (x : aux_sym_3583 n ℂ) : e *ᵥ x ∈ S := by
  exact p.2.2.le ⟨x, rfl⟩
theorem aux_sym_1158.aux_sym_1126 (p : aux_sym_1158 L e W) (s : aux_sym_5784 L S) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) : Commute (ad L ℂ a) e := by
  refine ext_iff_mulVec.2 fun x => s.ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← p.aux_sym_208.1 (N _ (p.le x)), p.2.1, p.2.1, aux_decl_12, aux_decl_12, aux_eq_lem_8861, aux_eq_lem_8861]
  exact congrArg _ ((p.2.1 _ _).trans (congrArg _ (p.aux_sym_208.1 (N _ (p.le y)))))
theorem aux_lem_4019 (x : aux_sym_3583 n ℚ) : ad L ℂ (aux_sym_5937 n x) = aux_sym_9701 (ad L ℚ x) := by
  change ad L ℂ (fun i => (x i : ℂ)) = _
  ext i j; simp [ad, aux_sym_9701, Matrix.sum_apply]
theorem aux_decl_26 (φ : ℂ →ₗ[ℚ] ℚ) {x : aux_sym_3583 n ℚ} (h : ad L ℂ (aux_sym_5937 n x) *ᵥ w = 0) : ad L ℚ x *ᵥ (φ ∘ w) = 0 := by
  rw [aux_lem_4019] at h
  exact funext fun i => by simpa [aux_sym_9701, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem linear_map_complex_mem_lem (s : aux_sym_5784 L S) (d : aux_sym_235 (ad L ℂ a)) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : x ∈ S)
    (r : ∀ w, ad L ℂ x *ᵥ w = 0 → w ∈ S ⊔ aux_sym_10149 L S) (h : ∀ t ∈ S, ad L ℂ a *ᵥ t = 0 → ad L ℂ t *ᵥ b = 0) :
    b ∈ S ⊓ LinearMap.ker (ad L ℂ a).mulVecLin ⊔ aux_sym_10149 L S := by
  obtain ⟨e, aux_sym_9551 : aux_sym_1158 L e S⟩ := proj (M := S) fun w => s.aux_sym_3183
  obtain ⟨g, aux_sym_6909 : aux_sym_1158 L g (S ⊔ aux_sym_10149 L S)⟩ := proj (L := L) (M := S ⊔ aux_sym_10149 L S) fun w k t => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 k
    obtain rfl := s.aux_sym_3183 p fun z o => by
      have := t z (Submodule.mem_sup_left o)
      rwa [aux_decl_12, add_dotProduct, show c ⬝ᵥ _ = 0 from s.aux_sym_5201 c (complex_iff_lem_39.1 q) z o, add_zero] at this
    exact aux_eq_zero_lem_1496 s (add_mem (zero_mem _) q) fun z o => t z (Submodule.mem_sup_right o)
  have cg : ∀ z ∈ S, Commute (ad L ℂ z) g := fun z k => aux_sym_6909.aux_sym_1126 s fun y o => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    rw [mulVec_add, complex_iff_lem_39.1 q z k, add_zero]
    exact Submodule.mem_sup_left (s.sub z k y p)
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_decl_456 s.sub (fun w => s.aux_sym_3183) N
  replace aux_sym_8753 : ∀ y ∈ S, ad L ℂ a *ᵥ y = ad L ℂ u *ᵥ y := fun y k => by
    rw [← sub_eq_zero, ← sub_mulVec, ← aux_sym_6328, (aux_sym_8753 y k).2]
  have aux_sym_10939 := (aux_sym_8753 u u1).trans (aux_sym_6513 u)
  suffices k : b - g *ᵥ b = 0 by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (aux_sym_6909.aux_sym_208.2 (sub_eq_zero.1 k).symm)
    refine Submodule.add_mem_sup ⟨p, (aux_sym_8753 y p).trans ?_⟩ q
    rw [← h u u1 aux_sym_10939, mulVec_add, complex_iff_lem_39.1 q u u1, add_zero]
  by_contra z
  obtain ⟨M, p, q⟩ := d.aux_sym_9828
  have ce := aux_sym_9551.aux_sym_1126 s N
  have o := aux_sym_10587 (M := 1 - M * ad L ℂ a * e) (u := u) (aux_sym_5248 L ℂ ∘ₗ (-(M * e)).mulVecLin) fun v => by
    change _ + ad L ℂ (-(M * e) *ᵥ v) *ᵥ u = v
    rw [aux_eq_lem_10312, neg_mulVec, mulVec_neg, neg_neg, ← mulVec_mulVec, ← aux_sym_8753 _ (aux_sym_472 p N _ (aux_sym_9551.le v)), ← (q _).2, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
  have t : Tendsto (fun t : ℂ => u + t • (x - u)) (𝓝 0) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have gg : g * (1 - g) = 0 := by rw [mul_sub, mul_one, aux_sym_6909.1, sub_self]
  obtain ⟨w, aux_sym_6643, k⟩ := exists_mulVec_eq_zero_iff.2 (aux_sym_215 (A := g + ad L ℂ u * (1 - g)) (B := ad L ℂ (x - u) * (1 - g))
    ((t.eventually o).mono fun t ⟨v, k⟩ => by
      obtain ⟨y, aux_sym_2778, k⟩ : ∃ y ∈ S, NormedSpace.exp (ad L ℂ y) *ᵥ (u + (1 - M * ad L ℂ a * e) *ᵥ v) = u + t • (x - u) :=
        ⟨-(M * e) *ᵥ v, by rw [neg_mulVec, ← mulVec_mulVec]; exact neg_mem (aux_sym_472 p N _ (aux_sym_9551.le v)), k⟩
      have aux_sym_6713 : g *ᵥ NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b) = 0 := by
        rw [← aux_sym_7829 (cg y aux_sym_2778).exp_left, mulVec_sub, mulVec_mulVec, aux_sym_6909.1, sub_self, mulVec_zero]
      refine exists_mulVec_eq_zero_iff.1 ⟨NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b), fun k => z (by
        rw [← one_mulVec (b - _), ← mul_eq_one_comm.1 (exp_eq_lem_88 (ad L ℂ y)), ← mulVec_mulVec, k, mulVec_zero]), ?_⟩
      rw [add_assoc, ← smul_mul_assoc, ← add_mul, ← aux_sym_8511, ← aux_sym_5935, ← aux_sym_9551.aux_sym_208.1 (add_mem u1 (S.smul_mem t (sub_mem m u1))), ← k,
        ← aux_sym_7829 (aux_sym_9551.aux_sym_1126 s (s.sub y aux_sym_2778)).exp_left, add_mulVec, aux_sym_6713, zero_add, ← mulVec_mulVec, sub_mulVec 1 g, aux_sym_6713, sub_zero, one_mulVec,
        ← aux_sym_10576.aux_sym_1028 (exp_lem_16 y), mulVec_sub, aux_sym_7829 (cg _ (aux_sym_9551.le _)), h _ (aux_sym_9551.le _) (by
          rw [mulVec_add, aux_sym_9551.aux_sym_208.1 u1, mulVec_add, aux_sym_10939, zero_add, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
            aux_sym_9551.aux_sym_208.1 (aux_sym_472 p N _ (N _ (aux_sym_9551.le v))), (q _).1]), mulVec_zero, sub_zero, mulVec_zero]))
  rw [add_assoc, ← add_mul, ← aux_sym_5935, add_sub_cancel] at k
  have aux_sym_6713 := congrArg (g *ᵥ ·) k
  simp only [mulVec_mulVec, mul_add, ← mul_assoc, ← (cg x m).eq, aux_sym_6909.1, mulVec_zero] at aux_sym_6713
  rw [mul_assoc, gg, mul_zero, add_zero] at aux_sym_6713
  rw [add_mulVec, ← mulVec_mulVec, sub_mulVec, aux_sym_6713, zero_add, sub_zero, one_mulVec] at k
  exact aux_sym_6643 ((aux_sym_6909.aux_sym_208.1 (r w k)).symm.trans aux_sym_6713)

variable {D : AuxStruct54} {V : aux_sym_5898 D.n}
theorem aux_lem_12789 : aux_sym_13 (D.aux_sym_5619 V) = aux_sym_10149 D.L (aux_sym_13 V) := by
  refine le_antisymm (fun x m => complex_iff_lem_39.2 fun a k => (aux_lem_4604 (S := ⊥)).2 (fun y (z : y = 0) => (congrArg _ z).trans (map_zero (aux_sym_5937 D.n)))
    (aux_mem_lem_556 (W' := ⊥) (fun a k b m => aux_iff_lem_1823.1 m a k) a k x m)) fun x m => aux_lem_3956.2 fun φ => aux_iff_lem_1823.2 fun a k =>
      aux_decl_26 φ (complex_iff_lem_39.1 m _ (aux_lem_15541 k))
theorem complex_eq_zero_lem_30 {a : aux_sym_3583 D.n ℂ} {X : aux_sym_5046 D.n ℂ} (m : X ∈ aux_sym_299 D (ad D.L ℂ a)) : ∃ ω, (∀ x, Commute ω (ad D.L ℂ x)) ∧
    ∀ b, ad D.L ℂ a *ᵥ b = 0 → X *ᵥ b = ω *ᵥ b := by
  induction m using Algebra.adjoin_induction with
  | mem X m =>
    obtain rfl | ⟨ω, k, rfl⟩ := m
    · exact ⟨0, fun _ => .zero_left _, fun b k => k.trans (zero_mulVec b).symm⟩
    · refine ⟨_, fun x => (aux_lem_4604 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (aux_sym_9701 ω) ∘ₗ aux_sym_5248 D.L ℂ)
        (LinearMap.mulRight ℂ (aux_sym_9701 ω) ∘ₗ aux_sym_5248 D.L ℂ))).2 (fun x _ => ?_) (aux_lem_3956.2 fun _ => trivial), fun _ _ => rfl⟩
      change aux_sym_9701 ω * ad D.L ℂ _ = ad D.L ℂ _ * aux_sym_9701 ω
      rw [aux_lem_4019]
      exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans ((congrArg aux_sym_9701 (k x)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))
  | algebraMap r => exact ⟨_, fun _ => Algebra.commute_algebraMap_left r _, fun _ _ => rfl⟩
  | add X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω + ω', fun x => (p.1 x).add_left (q.1 x), fun b k => by
      rw [add_mulVec, add_mulVec, p.2 b k, q.2 b k]⟩
  | mul X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω * ω', fun x => (p.1 x).mul_left (q.1 x), fun b k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, q.2 b k, p.2 _ (by rw [← aux_sym_7829 (q.1 a), k, mulVec_zero])]⟩
theorem aux_lem_5220 (aux_sym_5655 : F.AuxNs5713) : linearMapComplexDef_21 := by
  intro D U y a aux_sym_1530 ⟨x, m, r⟩ ⟨N, d, k⟩
  have s := aux_lem_3347 aux_sym_1530.1 ((aux_sym_5655 D _ y).2 aux_sym_1530).2.1.ge
  replace d := aux_lem_7463 d
  rw [aux_lem_12789]
  refine ⟨fun b h t p => ?_, fun b h => linear_map_complex_mem_lem s d (aux_iff_lem_794.1 N) (aux_lem_15541 m) (fun w z => ?_) fun t p q => h t ⟨p, q⟩⟩
  · obtain ⟨ω, c, e⟩ := complex_eq_zero_lem_30 (k t p.1 p.2)
    have o : ∀ b, ad D.L ℂ (ω *ᵥ b) = ω * ad D.L ℂ b := fun b => ext_iff_mulVec.2 fun v => by
      rw [aux_eq_lem_10312, ← aux_sym_7829 (c v), aux_eq_lem_10312 v, mulVec_neg, neg_neg, mulVec_mulVec]
    refine s.aux_sym_115 fun v => aux_sym_3714 (W := ⊤) d (fun _ _ => trivial) (by rw [e b h, ← aux_sym_7829 (c a), h, mulVec_zero])
      (fun v _ q => self_eq_neg.1 ((aux_eq_lem_8861 t b v).trans (congrArg _ ?_))) v trivial
    rw [aux_decl_12, e b h, e v q, trace_eq_lem_82, trace_eq_lem_82, o, o, ← mul_assoc, (c b).eq]
  · rw [← aux_lem_12789]
    refine (aux_lem_4604 (W := aux_sym_251 D U ⊔ D.aux_sym_5619 (aux_sym_251 D U))).2 (fun v o => ?_) (aux_lem_3956.2 fun φ => r _ (aux_decl_26 φ z))
    obtain ⟨v, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    exact (map_add (aux_sym_5937 D.n) v c).symm ▸ Submodule.add_mem_sup (aux_lem_15541 p) (aux_lem_15541 q)
theorem aux_lem_959 (aux_sym_5655 : F.AuxNs5713) (aux_sym_6077 : submoduleComplexFinsetDef_5) : complexDef_296 := by
  refine fun D U y a aux_sym_1530 N sep h => ⟨N, sep, fun b m k => ?_⟩
  have s := aux_lem_3347 aux_sym_1530.1 ((aux_sym_5655 D _ y).2 aux_sym_1530).2.1.ge
  have d := aux_lem_7463 sep
  replace N := aux_iff_lem_794.1 N
  generalize aux_sym_13 (aux_sym_251 D U) = S at *
  obtain ⟨-, E, e1, e2, aux_sym_7858, -⟩ := aux_sym_6077 D
  have c : ∀ ε ∈ E, ∀ x, Commute ε (ad D.L ℂ x) := fun ε p => ((e1 ε).1 p).2.1
  have c' : ∀ ε ∈ E, ∀ b, ad D.L ℂ a *ᵥ b = 0 → Commute (ε * ad D.L ℂ a) (ε * ad D.L ℂ b) := fun ε p b k =>
    ((Commute.refl ε).mul_right (c ε p b)).mul_left ((c ε p a).symm.mul_right (aux_sym_3017 k))
  have o := fun ε p b (m : b ∈ S) k => aux_sym_62 (c' ε p b k) fun z => by
    rw [← mul_smul_comm, ← mul_add, ← aux_sym_8511, ← aux_sym_5935]
    exact h ε ((e1 ε).1 p) _ (S.smul_mem z m)
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := aux_mem_lem_1789 D.mem b
  have z : ∀ v, ad D.L ℂ b *ᵥ v = 0 → ad D.L ℂ v *ᵥ (b - t) = 0 := fun v q => aux_eq_zero_lem_1820 (by
    rw [aux_sym_6328, sub_mulVec, q, aux_eq_zero_lem_175 D.mem t1 q, sub_self])
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_decl_456 (z := b - t) s.sub (fun w => s.aux_sym_3183) fun w q => by
    rw [aux_sym_6328, sub_mulVec]; exact sub_mem (s.sub b m w q) (aux_sym_472 t1 (s.sub b m) w q)
  obtain rfl := sub_eq_zero.1 (aux_eq_zero_lem_1496 s (complex_iff_lem_39.2 fun w q => aux_eq_zero_lem_1820 (aux_sym_8753 w q).2) fun v q => by
    rw [aux_decl_12, aux_eq_lem_3627, mulVec_sub, dotProduct_sub]
    exact sub_eq_zero.2 ((aux_eq_zero_lem_2174 (z v (complex_iff_lem_39.1 q b m)) aux_sym_9222).trans (s.aux_sym_5201 v (complex_iff_lem_39.1 q) u u1).symm))
  have k' := z a (aux_eq_zero_lem_1820 k)
  obtain rfl := sub_eq_zero.1 (s.aux_sym_3183 u1 (aux_sym_3714 d N k' fun v p q => by
    rw [aux_decl_12, trace_eq_lem_82, ← one_mul (_ * _), ← e2, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun ε r => .trans (congrArg _ ?_) (aux_sym_5331 (c' ε r v q).symm (c' ε r _ k').symm
      ((c ε r _).isNilpotent_mul_left aux_sym_9222) (o ε r v p q) (by
        rw [← mul_add, ← aux_sym_5935]; exact o ε r _ (add_mem u1 p) (by rw [mulVec_add, k', q, add_zero])))
    rw [(c ε r _).symm.mul_mul_mul_comm, ((e1 ε).1 r).1]))
  rw [← mul_one (ad D.L ℂ b), ← e2, Finset.mul_sum]
  refine sum_mem fun ε r => ?_
  have i := ((e1 ε).1 r).1
  have g : ε ∈ aux_sym_299 D (ad D.L ℂ a) := (Submodule.span_le (p := (aux_sym_299 D (ad D.L ℂ a)).toSubmodule)).2
    (fun _ q => Algebra.subset_adjoin (.inr q)) (aux_sym_7858.le (Submodule.subset_span r))
  obtain ⟨M, p, q⟩ := o ε r b m k
  obtain ⟨ψ, f⟩ := aux_exists_lem_476 p
  have l : ∀ x (μ : ℂ) v, ad D.L ℂ x *ᵥ v = μ • v → (ε * ad D.L ℂ x) *ᵥ ε *ᵥ v = μ • ε *ᵥ v := fun x μ v j => by
    rw [← mulVec_mulVec, ← aux_sym_7829 (c ε r x), mulVec_mulVec _ ε, i, j, mulVec_smul]
  have := aux_sym_10206 (M := (ε * ad D.L ℂ b - M) * ε) d t2 (aux_sym_3017 k).symm fun μ ν v j j' => by
    rw [← mulVec_mulVec]
    exact aux_eq_zero_lem_275 (μ := ν - ψ μ) q (by rw [sub_mulVec, l b ν v j', f μ _ (l a μ v j), sub_smul])
  rw [sub_mul, (c ε r b).eq, mul_assoc, i, sub_eq_zero] at this
  exact this ▸ mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem g (Algebra.subset_adjoin (.inl rfl)))) p) g

end aux_sym_6671.aux_sym_3065.aux_sym_10729
