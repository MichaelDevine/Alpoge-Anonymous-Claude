import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs4467
open Matrix Complex Filter Topology aux_sym_6671.L
open NormedSpace (exp)
variable {D : AuxStruct54} {e : aux_sym_5046 D.n ℝ} {u v : aux_sym_3583 D.n ℝ}

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem aux_sym_9322 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ δ) 0 :=
  (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const δ 0)).congr_deriv (by simp)
open scoped Matrix.Norms.Operator in
theorem aux_sym_3501 {n : ℕ} (A : aux_sym_5046 n ℝ) (x : aux_sym_3583 n ℝ) (l : aux_sym_3583 n ℝ →ₗ[ℝ] F) :
    HasDerivAt (fun t : ℝ => l (exp (t • A) *ᵥ x)) (l (A *ᵥ x)) 0 := aux_sym_9322 A (l ∘ₗ toLin'.toLinearMap.flip x)
end

variable (D) in
abbrev aux_decl_187 : Submodule ℝ (aux_sym_3583 D.n ℝ) := Submodule.span ℝ D.X
variable (D) in
def aux_sym_3535 (v : aux_sym_3583 D.n ℝ) : Prop := ∀ y ∈ D.X, ad D.L ℝ y *ᵥ v = 0
theorem aux_mem_lem_1004 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem aux_decl_445 {g g' : aux_sym_5046 D.n ℝ} (a : aux_sym_10576 D.L g) (i : g * g' = 1) (h : u ∈ D.X) (k : g *ᵥ u ∈ D.X) (aux_sym_6589 : v ∈ D.X) : g *ᵥ v ∈ D.X :=
  (aux_eq_lem_12938 k).le ((isPreconnected_connectedComponentIn.image (g *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn ⟨u, h, rfl⟩
      (by rintro _ ⟨w, m, rfl⟩; exact a.aux_sym_8060 i (aux_sym_10142 m)) ⟨v, aux_sym_6589, rfl⟩)
theorem aux_decl_323 (Z : aux_sym_3583 D.n ℝ) (h : v ∈ aux_decl_187 D) : ad D.L ℝ Z *ᵥ v ∈ aux_decl_187 D :=
  (Submodule.span_le (p := (aux_decl_187 D).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y hy =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (aux_decl_187 D) _).1 fun l hl => (aux_sym_3501 _ y l).unique
      ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun t => (Submodule.mem_dualAnnihilator l).1 hl _
        (Submodule.subset_span (by rw [← aux_sym_8511]; exact exp_mem_lem_9 _ hy))))) h
theorem aux_mem_lem_72 (Z : aux_sym_3583 D.n ℝ) (h : v ∈ aux_decl_187 D) : ad D.L ℝ v *ᵥ Z ∈ aux_decl_187 D := by rw [aux_eq_lem_10312]; exact neg_mem (aux_decl_323 Z h)
theorem aux_sym_3535.aux_decl_187 (h : aux_sym_3535 D v) (hu : u ∈ aux_decl_187 D) : ad D.L ℝ v *ᵥ u = 0 :=
  (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ v).mulVecLin)).2
    (fun y hy => show ad D.L ℝ v *ᵥ y = 0 by rw [aux_eq_lem_10312, h y hy, neg_zero]) hu
theorem aux_sym_3535.aux_sym_1028 (h : aux_sym_3535 D v) (Z : aux_sym_3583 D.n ℝ) : aux_sym_3535 D (ad D.L ℝ Z *ᵥ v) := fun y hy => by
  rw [aux_sym_211, h y hy, mulVec_zero, add_zero, aux_eq_lem_10312, h.aux_decl_187 (aux_mem_lem_72 Z (Submodule.subset_span hy)), neg_zero]
theorem aux_sym_3535.aux_sym_256 (h : aux_sym_3535 D v) (k : v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v = 0) : v = 0 := by_contra fun z =>
  ((aux_lem_13689 D.mem).dotProduct_mulVec_pos z).ne' (by
    rw [aux_sym_9137, neg_mulVec, ← mulVec_mulVec, aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h _ aux_mem_lem_1004,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, star_trivial, k, neg_zero])
theorem aux_sym_2866 (h : aux_sym_3535 D v) (k : v ∈ aux_decl_187 D) : v = 0 := h.aux_sym_256 (by
  rw [trace_eq_lem_82, show ad D.L ℝ v * ad D.L ℝ v = 0 from mulVec_injective (funext fun z => by
    rw [← mulVec_mulVec, h.aux_decl_187 (aux_mem_lem_72 z k), zero_mulVec]), trace_zero])
theorem ex (D : AuxStruct54) : ∃ e, submoduleDef_111 D e := by
  have o : ∀ w ∈ (toBilin' (aux_sym_9261 D.L ℝ)).orthogonal (aux_decl_187 D), aux_sym_3535 D w := fun w h y hy =>
    eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero_iff.1 fun z => by
      rw [dotProduct_comm, ← neg_eq_zero, ← aux_eq_lem_8861, ← toBilin'_apply']
      exact h _ (aux_mem_lem_72 z (Submodule.subset_span hy)))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (aux_sym_9261 D.L ℝ)) (W := aux_decl_187 D) fun a b h => by
    rwa [toBilin'_apply', aux_eq_lem_3627, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => aux_sym_2866 (o v b) a)
  refine ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c (aux_decl_187 D).subtype 0), fun y hy => (LinearMap.toMatrix'_mulVec _ _).trans
    (LinearMap.ofIsCompl_apply_left c ⟨y, Submodule.subset_span hy⟩), fun v => ?_⟩
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  rw [LinearMap.toMatrix'_mulVec, map_add, LinearMap.ofIsCompl_apply_left c ⟨a, p⟩, LinearMap.ofIsCompl_apply_right c ⟨b, q⟩]
  simpa using ⟨p, o b q⟩

section
variable {R : Type} [Field R] [CharZero R] {S T : aux_sym_5046 D.n R}
variable (D) in
def aux_sym_9224 (T : aux_sym_5046 D.n R) : Prop := ∀ x, ad D.L R x * T = T * ad D.L R x
theorem aux_sym_9224.ad (b : aux_sym_9224 D T) (x : aux_sym_3583 D.n R) : ad D.L R (T *ᵥ x) = T * ad D.L R x := mulVec_injective (funext fun z => by
  rw [aux_eq_lem_10312, mulVec_mulVec, b, ← mulVec_mulVec, aux_eq_lem_10312 z, mulVec_neg, neg_neg, mulVec_mulVec])
theorem aux_sym_9224.aux_lem_290 (a : aux_sym_9224 D S) (b : aux_sym_9224 D T) : S * T = T * S := mulVec_injective (funext fun x => aux_injective_lem_139 D.mem (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, a.ad (T *ᵥ x), b.ad (S *ᵥ x), a.ad, ← a (T *ᵥ x), b.ad, mul_assoc, a]))
theorem aux_sym_9224.aux_sym_9261 (b : aux_sym_9224 D T) : Tᵀ * aux_sym_9261 D.L R = aux_sym_9261 D.L R * T := aux_lem_10768 fun p q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec p, vecMul_transpose, trace_eq_lem_82, trace_eq_lem_82, b.ad, b.ad, ← mul_assoc, b]
theorem aux_sym_9224.map (b : aux_sym_9224 D T) {R' : Type} [Field R'] (φ : R →+* R') : aux_sym_9224 D (T.map φ) := fun x => by
  have c : ∀ i, (D.L.c i).map (Int.cast : ℤ → R') * T.map φ = T.map φ * (D.L.c i).map (Int.cast : ℤ → R') := fun i => by
    have k : (D.L.c i).map (Int.cast : ℤ → R') = (aux_sym_6671.ad D.L R (Pi.single i 1)).map φ := by
      ext p q; simp [aux_sym_6671.ad, Pi.single_apply]
    rw [k, ← Matrix.map_mul, b, Matrix.map_mul]
  simp only [aux_sym_6671.ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, c]
end

theorem aux_lem_4573 {n : ℕ} {Q m m' : aux_sym_5046 n ℝ} (h : Q.PosDef) (s : mᵀ * Q = Q * m') (t : (m * m').trace = 0) : m = 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := aux_lem_15494 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have it : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have k : (P' * m * P)ᴴ = P' * m' * P := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * s * P - Pᵀ * mᵀ * P'ᵀ * i' + it * P' * m' * P
  have z : P' * m * P = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [k, show P' * m * P * (P' * m' * P) = P' * (m * m') * P by
      linear_combination (norm := noncomm_ring) P' * m * i * m' * P, trace_mul_cycle, i, one_mul, t])
  linear_combination (norm := noncomm_ring) P * z * P' - i * m * P * P' - m * i

variable (h : submoduleDef_111 D e)
include h
theorem val (a : u ∈ aux_decl_187 D) (b : aux_sym_3535 D (v - u)) : e *ᵥ v = u := sub_eq_zero.1 (aux_sym_2866 (fun y hy => by
  rw [show e *ᵥ v - u = v - u - (v - e *ᵥ v) by abel, mulVec_sub, b y hy, (h.2 v).2 y hy, sub_zero]) (sub_mem (h.2 v).1 a))
theorem aux_lem_290 {T : aux_sym_5046 D.n ℝ} (a : ∀ u ∈ aux_decl_187 D, T *ᵥ u ∈ aux_decl_187 D) (b : ∀ v, aux_sym_3535 D v → aux_sym_3535 D (T *ᵥ v)) : T * e = e * T :=
  mulVec_injective (funext fun v => (mulVec_mulVec _ _ _).symm.trans ((val h (a _ (h.2 v).1) (by
    rw [← mulVec_sub]; exact b _ (h.2 v).2)).symm.trans (mulVec_mulVec v e T)))
theorem aux_sym_119 : aux_sym_9224 D e := fun Z => aux_lem_290 h (fun _ => aux_decl_323 Z) fun _ k => k.aux_sym_1028 Z
theorem aux_sym_273 : e * e = e := mulVec_injective (funext fun v => (mulVec_mulVec v e e).symm.trans
  (val h (h.2 v).1 fun y _ => by rw [sub_self, mulVec_zero]))
theorem aux_sym_299 (h_step_11558 : auxDef_6945) (i j : Fin D.n) : IsAlgebraic ℚ (e i j) := by
  have t : Tendsto (fun σ : ℂ ≃+* ℂ => e.map (σ.toRingHom.comp ofRealHom)) aux_sym_10648 (𝓝 (e.map ofRealHom)) :=
    tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => tendsto_inf_right (tendsto_iInf' (e p q : ℂ) tendsto_comap)
  refine (isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective).1 (h_step_11558 _ (((((continuous_const (y := 1)).sub
    ((continuous_id.sub (continuous_const (y := e.map ofRealHom))).pow 2)).matrix_det.tendsto _).comp t).eventually_ne
      (show _ ≠ (0 : ℂ) by simp) |>.mono fun σ d => ?_))
  have s : ∀ φ : ℝ →+* ℂ, e.map φ * e.map φ = e.map φ := fun φ => by rw [← Matrix.map_mul, aux_sym_273 h]
  have c := ((aux_sym_119 h).map (σ.toRingHom.comp ofRealHom)).aux_lem_290 ((aux_sym_119 h).map ofRealHom)
  have hA := s (σ.toRingHom.comp ofRealHom)
  have hE := s ofRealHom
  refine congrFun (congrFun (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero.1
    (show (1 - (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) ^ 2) *
      (e.map (σ.toRingHom.comp ofRealHom) - e.map ofRealHom) = 0 from ?_))) i) j
  generalize e.map (σ.toRingHom.comp ofRealHom) = A at c hA ⊢
  generalize e.map ofRealHom = E at c hE ⊢
  linear_combination (norm := noncomm_ring) c - hA * A - hA + hA * E + hA * E - A * c - A * hE + E * hA - hE * A - hE * A -
    E * c + hE * E + hE
theorem aux_sym_5026 {g : aux_sym_5046 D.n ℝ} (a : aux_sym_10665.aux_sym_4497 D g) : g * e = e * g := by
  have i := mul_nonsing_inv g a.1.1
  refine aux_lem_290 h (fun u k => (Submodule.span_le (p := (aux_decl_187 D).comap g.mulVecLin)).2
    (fun y hy => Submodule.subset_span (a.2 y hy)) k) fun v k y hy => ?_
  have := aux_sym_10576.aux_sym_1028 a.1.2 (g⁻¹ *ᵥ y) v
  rwa [k _ (aux_decl_445 (aux_sym_10576.aux_decl_130 a.1.2 i) (mul_eq_one_comm.1 i) (a.2 _ hy) (by
    rwa [mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]) hy), mulVec_zero, mulVec_mulVec y, i, one_mulVec, eq_comm] at this
theorem aux_sym_10867 {U : aux_sym_5898 D.n} (t : D.AuxNs458 U D.y₀) {x : aux_sym_3583 D.n ℚ} (m : x ∈ U) (z : e *ᵥ aux_sym_8218 x = 0) : x = 0 := by
  have k : ∀ c, aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 c = aux_sym_8218 (aux_sym_9261 D.L ℚ *ᵥ c) := fun c => funext fun i => by simp [aux_sym_8218, aux_sym_9261, mulVec, dotProduct]
  have aux_sym_822 : aux_sym_3535 D (aux_sym_8218 x) := fun y hy => by simpa only [z, sub_zero] using (h.2 (aux_sym_8218 x)).2 y hy
  let V : aux_sym_5898 D.n :=
    { carrier := {a | ∀ c, aux_sym_3535 D (aux_sym_8218 c) → a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ c = 0}
      add_mem' := fun a b c p => by rw [add_dotProduct, a c p, b c p, add_zero]
      zero_mem' := fun c _ => zero_dotProduct _
      smul_mem' := fun r a b c p => by rw [smul_dotProduct, b c p, smul_zero] }
  have := t.2 V (fun a _ b q c p => by rw [aux_eq_lem_8861, q _ (by rw [← aux_eq_lem_7051]; exact p.aux_sym_1028 _), neg_zero]) (by
    rintro _ ⟨-, w, rfl⟩
    refine aux_lem_33201.2 fun φ c p => ?_
    have := congrArg φ (aux_eq_lem_8861 (L := D.L) D.y₀ w (aux_sym_8218 c))
    rw [p _ aux_mem_lem_1004, mulVec_zero, dotProduct_zero, neg_zero, map_zero, k, dotProduct, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by
      rw [aux_sym_8218, mul_comm _ (_ : ℝ), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]; rfl).trans this) m x aux_sym_822
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (aux_sym_822.aux_sym_256 (by
    rw [k]; simpa [aux_sym_8218, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) this)) i)
theorem aux_sym_115 {a : aux_sym_5046 D.n ℝ} (m : a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X))
    (t : ∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) : e * a = 0 := by
  obtain ⟨b, p, q⟩ : ∃ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), aᵀ * aux_sym_9137 D.L D.y₀ = aux_sym_9137 D.L D.y₀ * b := by
    clear t
    induction m using Algebra.adjoin_induction with
    | mem _ m =>
      obtain ⟨y, hy, rfl⟩ := m
      refine ⟨-ad D.L ℝ (aux_sym_2332 D.L D.y₀ *ᵥ y), neg_mem ((Submodule.span_le (p := (Subalgebra.toSubmodule
        (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (aux_sym_5248 D.L ℝ))).2 (fun y hy => Algebra.subset_adjoin ⟨y, hy, rfl⟩) ?_), ?_⟩
      · rw [aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem (Submodule.subset_span hy) (Submodule.smul_mem _ _ (aux_mem_lem_72 _ (Submodule.subset_span aux_mem_lem_1004)))
      · rw [aux_sym_9137, neg_mul_neg, mul_assoc, aux_lem_19859 D.mem.1, aux_decl_268 D.mem, mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, mul_assoc]
    | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨b + c, add_mem p.1 q.1, by
        rw [transpose_add, add_mul, mul_add, p.2, q.2]⟩
    | mul _ _ _ _ p q => exact p.elim fun b p => q.elim fun c q => ⟨c * b, mul_mem q.1 p.1, by
        rw [transpose_mul, mul_assoc, p.2, ← mul_assoc, q.2, mul_assoc]⟩
  refine aux_lem_4573 (m' := b * e) (aux_lem_13689 D.mem) ?_ ?_
  · rw [transpose_mul, mul_assoc, ← mul_assoc _ b, ← q, mul_assoc, aux_sym_9137, mul_neg, ← mul_assoc eᵀ, (aux_sym_119 h).aux_sym_9261, neg_mul, mul_assoc,
      mul_assoc, aux_sym_2332, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, (Commute.pow_left (aux_sym_119 h _) 2).eq]
  · rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, aux_sym_273 h, t b p]
omit h
theorem aux_sym_2 (h_step_11558 : auxDef_6945) : aux_sym_6966 := fun D => (ex D).imp fun _ h =>
  ⟨h, aux_sym_299 h h_step_11558, fun _ => aux_sym_5026 h, fun _ t _ => ⟨fun _ => aux_sym_10867 h t, fun _ => aux_sym_115 h⟩⟩

end aux_sym_6671.aux_sym_2962.AuxNs4467
