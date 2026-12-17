import Proofs.Derivation.DerivationMvpolyPolyDefs4
import Proofs.MvPolynomial.MvpolyMatrixDet241
import Proofs.Matrix.MatrixTraceLinearMapEq3
import Proofs.MvPolynomial.MvpolyMatrixDetEq75
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7103.P
open Matrix Complex Filter Topology aux_sym_2281.B aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_2902.Ab aux_sym_6671.H
open aux_sym_6671.aux_sym_2902 (aux_decl_357 SL)
open aux_sym_6671.aux_sym_2902.MvpolyMatrixNs39 (aux_sym_7230)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_298.MatrixDetNs28 (aux_sym_7739 aux_decl_12 det_eq_of_matrix_lem_27 eq_of_complex_lem_231 complex_eq_lem_383 complex_eq_lem_137 aux_sym_1307)
variable {D : AuxStruct54} (c : AuxStruct68 D) (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224) (cn : auxDef_10560) {x y : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℝ} {α β : aux_sym_5046 D.n ℚ} {k : ℕ}
  {f f' : aux_sym_3583 D.n ℝ → ℂ} {F F' : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ}

theorem aux_lem_29521 (e : ∀ x ∈ D.X, f x = f' x) (hy : y ∈ D.X) : aux_sym_7230 c f y = aux_sym_7230 c f' y := by
  have : (fun v => f (c.pt v)) =ᶠ[𝓝 (c.cd y)] fun v => f' (c.pt v) :=
    (c.op.1.eventually_mem (c.bij.2 y hy).1).mono fun v h => e _ (c.bij.1 v h).1
  rw [aux_sym_7230, aux_sym_7230, e y hy, this.fderiv_eq]
theorem aux_lem_10752 (F : Fin (c.N + 1) → aux_sym_3583 D.n ℝ → ℂ) (y : aux_sym_3583 D.n ℝ) : aux_decl_357 c F y = (of fun i => aux_sym_7230 c (F i) y).det := rfl
theorem aux_eq_lem_1532 (e : ∀ i, ∀ x ∈ D.X, F i x = F' i x) (hy : y ∈ D.X) : aux_decl_357 c F y = aux_decl_357 c F' y :=
  congrArg det (congrArg of (funext fun i => aux_lem_29521 c (e i) hy))
theorem aux_sym_5026 (h : D.AuxNs199 D α) : aux_sym_4497 D (aux_sym_4062 α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.matrix_subset_lem h).1.1), L.aux_eq_lem_6556 h.2.2⟩, h.2.2.2⟩
theorem aux_eq_lem_4380 (α : aux_sym_5046 D.n ℚ) : (aux_sym_4062 α).map ofReal = aux_decl_38 α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem aux_decl_812 (h : D.AuxNs199 D α) (hx : x ∈ D.X) : aux_sym_192 D α x ∈ D.X := h.2.2.2 x hx
theorem aux_lem_29333 (α β : aux_sym_5046 D.n ℚ) (x : aux_sym_3583 D.n ℝ) : aux_sym_192 D (α * β) x = aux_sym_192 D α (aux_sym_192 D β x) :=
  (congrArg (· *ᵥ x) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aux_eq_lem_12289 (α β : aux_sym_5046 D.n ℚ) : aux_decl_38 (α * β) = aux_decl_38 α * aux_decl_38 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_767 (γ : aux_sym_5527 D.n) : aux_sym_273 (aux_sym_5088 γ) k f = aux_sym_10665.aux_sym_120 D γ k f := funext fun x =>
  congrArg₂ (fun a b => f a / D.aux_sym_9256 b x ^ k) (congrFun (aux_sym_122.aux_eq_lem_9447 γ) x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem of_complex_lem_817 {M : ℕ} {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} (w : AuxStruct23.aux_sym_7418 D M θ k) (i : κ) : D.AuxStruct153 M k fun x => θ x i :=
  mul_one k ▸ (w.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
theorem aux_lem_8273 {M : ℕ} (h : D.AuxStruct153 M k f) (n : ℕ) : D.AuxStruct153 M (n * k) fun x => f x ^ n :=
  ⟨(aux_sym_10006 D).pow_mem h.1 n, fun γ i y hy => by simp only [h.2 γ i y hy]; ring⟩
theorem aux_sym_2698 {ι β : Type} [DecidableEq ι] (P : β → Prop) {F : ι → β} {f : β} (h : ∀ i, P (F i)) (h' : P f) (j i : ι) :
    P (Function.update F j f i) := (Function.forall_update_iff _ fun _ f => P f).2 ⟨h', fun _ _ => h _⟩ i
theorem aux_sym_8598 {k j : ℕ} (h : 0 < k) : k * j = j + (k - 1) * j := by
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ k from h)]
theorem aux_lem_5968 (wo : aux_sym_298.complexDef_385) {M : ℕ} (h : ∀ i, D.AuxStruct153 M k (F i)) : D.AuxStruct153 M ((c.N + 1) * k + 1) (aux_decl_357 c F) := wo D c M k F h

section
include cn
theorem aux_sym_7843 (a : aux_sym_4497 D g) (hy : y ∈ D.X) : D.aux_sym_9256 (g.map ofReal) y ≠ 0 ∧
    ∀ g', D.aux_sym_9256 (g' * g.map ofReal) y = D.aux_sym_9256 g' (g *ᵥ y) * D.aux_sym_9256 (g.map ofReal) y :=
  ((cn D).1 _ (aux_lem_19037 a.1) y hy _ (((cn D).2.1 _ a).2 y hy)).imp_right And.left
theorem aux_sym_6258 (h : D.AuxNs199 D α) (hy : y ∈ D.X) : D.aux_sym_9256 (aux_decl_38 α) y ≠ 0 := aux_eq_lem_4380 α ▸ (aux_sym_7843 cn (aux_sym_5026 h) hy).1
theorem aux_eq_lem_482 (h : D.AuxNs199 D β) (hx : x ∈ D.X) : aux_sym_273 (α * β) k f x = aux_sym_273 β k (aux_sym_273 α k f) x := by
  have := (aux_sym_7843 cn (aux_sym_5026 h) hx).2 (aux_decl_38 α)
  rw [aux_eq_lem_4380] at this
  rw [aux_sym_273, aux_sym_273, aux_sym_273, aux_lem_29333, aux_eq_lem_12289, this, mul_pow, div_div]; rfl
theorem aux_eq_lem_11283 {M : ℕ} {γ : aux_sym_5527 D.n} (h : D.AuxStruct153 M k f) (i : γ ∈ D.aux_sym_5807 M) (hx : x ∈ D.X) : aux_sym_10665.aux_sym_120 D γ k f x = f x := by
  rw [aux_sym_10665.aux_sym_120, h.2 γ i x hx]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_sym_298.aux_sym_9507.aux_lem_7335 i) hx).1)
end

include hc ce
theorem aux_sym_211 (a : aux_sym_4497 D g) (hy : y ∈ D.X) {A : aux_sym_5046 c.N ℂ} (e : D.pm (g *ᵥ y) * c.B * A = g.map ofReal * (D.pm y * c.B)) :
    D.aux_sym_9256 (g.map ofReal) y * A.det = 1 := by
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have u := aux_lem_19037 a.1
  have ga := aux_eq_lem_7295 a.1 (c.pt v)
  generalize g.map ofReal = g' at *
  have aux_sym_7858 : ∀ η w, D.aux_sym_905 D.y₀ *ᵥ η = I • η →
      aux_decl_12 D (g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = aux_decl_12 D η (c.B *ᵥ w) := fun η w e0 => by
    have f := aux_sym_298.MatrixDetNs28.aux_sym_288 c hc ce h e0
    have f' : D.aux_sym_905 (g *ᵥ c.pt v) *ᵥ g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η := by
      rw [mulVec_mulVec, ← ga, ← mulVec_mulVec, f, mulVec_smul]
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := aux_sym_298.aux_sym_9507.aux_sym_6643 (E := (D.aux_sym_905 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) aux_sym_298.aux_sym_9507.aux_sym_1400
      (aux_sym_298.aux_sym_9507.aux_sym_8728 D.mem) (aux_sym_298.aux_sym_9507.shift (aux_sym_1307 c v)) (aux_sym_1307 c w)
    have z' : ∀ x, aux_decl_12 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← complex_eq_lem_383, z, map_zero]
    have h1 : D.pm (g *ᵥ c.pt v) *ᵥ c.B *ᵥ A *ᵥ w = g' *ᵥ D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
      rw [mulVec_mulVec, mulVec_mulVec, e]; simp only [← mulVec_mulVec]
    have h2 : ∀ s t, aux_decl_12 D (g' *ᵥ s) (g' *ᵥ t) = aux_decl_12 D s t := fun s t => by
      rw [complex_eq_lem_137, L.aux_sym_10576.aux_sym_9261 u.2 (mul_nonsing_inv _ u.1)]; exact (toBilin'_apply' _ _ _).symm
    rw [← aux_sym_298.aux_sym_9507.aux_eq_lem_10497 f', ← eq_of_complex_lem_231, h1, h2, eq_of_complex_lem_231, aux_sym_298.aux_sym_9507.aux_eq_lem_10497 f]
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨G, g2, g1⟩ := aux_sym_53 c hc ce aux_sym_4150
  rw [c.op.2.2.2.2] at g1 g2
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.aux_sym_68 D.y₀ * g' * D.e2 (c.B *ᵥ v) * D.aux_sym_68 D.y₀ + (1 - D.aux_sym_68 D.y₀))ᵀ * aux_sym_9261 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = aux_sym_9261 D.L ℂ := aux_lem_10768 fun u x => by
    have b : ∀ s w, aux_decl_12 D (D.aux_sym_68 D.y₀ *ᵥ s) (c.B *ᵥ w) = aux_decl_12 D s (c.B *ᵥ w) := fun s w => by
      rw [← eq_of_complex_lem_231, aux_sym_298.aux_sym_9507.eq_of_complex_lem_754 (aux_sym_1307 c w)]
    have a := aux_sym_7858 _ (G *ᵥ x) (aux_sym_298.aux_sym_9507.eq_of_complex_lem_411 D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← complex_eq_lem_137, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = aux_decl_12 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, eq_of_complex_lem_231, aux_sym_298.aux_sym_9507.aux_eq_lem_10497 (aux_sym_298.aux_sym_9507.eq_of_complex_lem_411 D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [AuxStruct54.aux_sym_9256, aux_sym_298.aux_sym_3719.aux_lem_31147 c h]
  exact mul_right_cancel₀ (det_ne_zero_lem_7 D.mem) (this.trans (one_mul _).symm)

theorem det_complex_eq_lem_12 (a : aux_sym_4497 D g) (hy : y ∈ D.X) : ∃ T : aux_sym_5046 c.N ℂ, D.aux_sym_9256 (g.map ofReal) y * T.det = 1 ∧
    D.pm (g *ᵥ y) * c.B * T = g.map ofReal * (D.pm y * c.B) ∧ ∀ h, D.aux_sym_8435 h → ∃ r, ∀ f, D.aux_sym_8435 f →
      aux_sym_7230 c (fun x => h x * f (g *ᵥ x)) y = aux_sym_7230 c f (g *ᵥ y) ᵥ* aux_sym_7739 (h y) r (h y • T) := by
  obtain ⟨G, g1, g2⟩ := aux_sym_53 c hc ce (a.2 y hy)
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 y hy
  have aux_sym_3391 := aux_sym_1508 c hc ce a m1 (G := G) (by rw [aux_sym_1112]; exact g1)
  rw [aux_sym_1112] at aux_sym_3391
  have e : D.pm (g *ᵥ y) * c.B * (G * (g.map ofReal * (D.pm y * c.B))) = g.map ofReal * (D.pm y * c.B) := by
    rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← aux_eq_lem_10161 a.1]
    exact ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec, aux_eq_lem_4174 hy]
  generalize G * (g.map ofReal * (D.pm y * c.B)) = T at aux_sym_3391 e
  have d := fun f (a : D.aux_sym_8435 f) y hy => (((aux_sym_8271 c).1 a).differentiableAt (c.op.1.mem_nhds (c.bij.2 y hy).1)).hasFDerivAt
  refine ⟨T, aux_sym_211 c hc ce a hy e, e, fun h o => ⟨fun q => fderiv ℂ (fun v => h (c.pt v)) (c.cd y) (Pi.single q 1), fun f o' => ?_⟩⟩
  refine Eq.trans ?_ (congrFun (aux_sym_298.MatrixDetNs28.eq_of_matrix_complex_lem_265 (fun _ => f (g *ᵥ y))
    (fun _ => fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y))) _ _ _) 0).symm
  have b := (d h o y hy).mul (HasFDerivAt.comp (g := fun v => f (c.pt v)) (c.cd y)
    (by rw [aux_sym_1112]; exact d f o' _ (a.2 y hy)) aux_sym_3391)
  rw [aux_sym_7230, (b.congr_of_eventuallyEq (f₁ := fun v => h (c.pt v) * f (g *ᵥ c.pt v)) ((c.op.1.eventually_mem m1).mono fun v aux_sym_6589 => by
    simp only [Pi.mul_apply, Function.comp, (c.bij.2 _ (a.2 _ (c.bij.1 v aux_sym_6589).1)).2.1])).fderiv, mul_comm]
  refine congrArg (Fin.cons _) (funext fun q => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp, aux_sym_1112, (c.bij.2 _ (a.2 y hy)).2.1, smul_mulVec, map_smul]
  exact add_comm _ _

theorem aux_eq_lem_8597 (a : aux_sym_4497 D g) (hy : y ∈ D.X) (o : D.aux_sym_8435 f) (o' : ∀ i, D.aux_sym_8435 (F i)) :
    aux_decl_357 c (fun i x => f x * F i (g *ᵥ x)) y * D.aux_sym_9256 (g.map ofReal) y = f y ^ (c.N + 1) * aux_decl_357 c F (g *ᵥ y) := by
  obtain ⟨T, j, -, h⟩ := det_complex_eq_lem_12 c hc ce a hy
  obtain ⟨r, h⟩ := h f o
  rw [aux_lem_10752, aux_lem_10752, show (of fun i => aux_sym_7230 c (fun x => f x * F i (g *ᵥ x)) y) =
    (of fun i => aux_sym_7230 c (F i) (g *ᵥ y)) * aux_sym_7739 (f y) r (f y • T) from funext fun i => h _ (o' i), det_mul, det_eq_of_matrix_lem_27, det_smul,
    Fintype.card_fin]
  linear_combination f y ^ (c.N + 1) * (of fun i => aux_sym_7230 c (F i) (g *ᵥ y)).det * j

include cn
theorem aux_eq_lem_6319 (hy : y ∈ D.X) (o : D.aux_sym_8435 f) (o' : ∀ i, D.aux_sym_8435 (F i)) :
    aux_decl_357 c (fun i x => f x * F i x) y = f y ^ (c.N + 1) * aux_decl_357 c F y := by
  have := aux_eq_lem_8597 c hc ce (g := 1) ⟨⟨by simp, by simp⟩, by simp⟩ hy o o'
  rw [Matrix.map_one _ ofReal_zero ofReal_one, aux_eq_lem_13875 cn hy, mul_one] at this
  simpa only [one_mulVec] using this
omit hc ce in
theorem aux_lem_29863 (h : D.AuxNs199 D α) (k : ℕ) : D.aux_sym_8435 fun x => 1 / D.aux_sym_9256 (aux_decl_38 α) x ^ k :=
  aux_lem_2751 (f := fun _ => 1) ((aux_sym_10006 D).one_mem).1 (mem_of_complex_lem_2 cn _).1 (fun _ => aux_sym_6258 cn h) k
theorem aux_eq_lem_2836 (h : D.AuxNs199 D α) (hy : y ∈ D.X) (o : ∀ i, D.aux_sym_8435 (F i)) :
    aux_decl_357 c (fun i => aux_sym_273 α k (F i)) y = aux_sym_273 α ((c.N + 1) * k + 1) (aux_decl_357 c F) y := by
  have := aux_eq_lem_8597 c hc ce (aux_sym_5026 h) hy (aux_lem_29863 cn h k) o
  have j := aux_sym_6258 cn h hy
  rw [aux_eq_lem_4380] at this
  rw [aux_eq_lem_1532 c (F := fun i => aux_sym_273 α k (F i)) (F' := fun i x => 1 / D.aux_sym_9256 (aux_decl_38 α) x ^ k * F i (aux_sym_4062 α *ᵥ x))
    (fun i x _ => (one_div_mul_eq_div _ _).symm) hy,
    eq_div_of_mul_eq j this, aux_sym_273, pow_succ _ (_ * k), pow_mul', _root_.one_div_pow, one_div_mul_eq_div, div_div]
  rfl

omit hc ce cn in
theorem aux_lt_lem_659 (lv : aux_sym_6671.F.aux_sym_3085) (wo : aux_sym_298.complexDef_385) (sl : SL) {C : D.AuxNs171} (w : AuxStruct23.aux_sym_7418 D 3 (C.θ 3) k) (h : D.AuxNs199 D α) : ∃ M, 0 < M ∧ 3 ∣ M ∧
    (∀ i, D.AuxStruct153 M k (aux_sym_273 α k (aux_sym_5344 C i))) ∧ ∀ a, D.AuxStruct153 M (k * ((c.N + 1) * k + 1)) (aux_sym_1749 C c k α a) := by
  obtain ⟨M, p, s⟩ := (sl D α h).1 3 three_pos
  have a1 : ∀ i, D.AuxStruct153 (3 * M) k (aux_sym_5344 C i) := fun i => of_complex_lem_968 lv (dvd_mul_right _ _) (of_complex_lem_817 w i)
  have a2 : ∀ i, D.AuxStruct153 (3 * M) k (aux_sym_273 α k (aux_sym_5344 C i)) := fun i => of_complex_lem_968 lv (dvd_mul_left _ _) (s k (aux_sym_5344 C i) (of_complex_lem_817 w i))
  refine ⟨3 * M, by positivity, dvd_mul_right _ _, a2, fun a => ?_⟩
  have a3 : ∀ i, D.AuxStruct153 (3 * M) k ((aux_sym_5344 C ∘ a.1) i) := fun i => a1 (a.1 i)
  have := aux_lem_6664 (aux_lem_5968 c wo (aux_sym_2698 _ a3 (a2 a.2.2) a.2.1)) (aux_lem_8273 (aux_lem_5968 c wo a3) (k - 1))
  rw [aux_sym_8598 w.1]
  unfold aux_sym_1749
  exact this

omit c in
theorem aux_sym_2756 (lv : aux_sym_6671.F.aux_sym_3085) (wo : aux_sym_298.complexDef_385) (sl : SL) : aux_sym_10922 := fun D C c k w α h a => by
  obtain ⟨M, -, -, a1, a2⟩ := aux_lt_lem_659 c lv wo sl w h
  refine ⟨(a2 a).1, fun γ i x hx => ⟨?_, ?_⟩⟩
  · refine congrArg (· * _) (aux_eq_lem_1532 c (fun j y hy => ?_) hx)
    rcases eq_or_ne j a.2.1 with rfl | n
    · rw [Function.update_self, Function.update_self, aux_eq_lem_482 cn h hy, aux_eq_lem_767, aux_sym_273, aux_sym_273, 
        aux_eq_lem_11283 cn (f := aux_sym_5344 C a.2.2) (of_complex_lem_817 w _) i (aux_decl_812 h hy)]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  have g := (lv D 3).2 γ (aux_sym_298.aux_sym_9507.aux_lem_7335 i)
  have t : ∀ i, ∀ y ∈ D.X, aux_sym_5344 C i y = aux_sym_273 (aux_sym_5088 γ) k (aux_sym_5344 C i) y := fun j y hy => by
    rw [aux_eq_lem_767]; exact (aux_eq_lem_11283 cn (of_complex_lem_817 w j) i hy).symm
  have e1 := aux_eq_lem_2836 c hc ce cn (k := k) (F := aux_sym_5344 C ∘ a.1) g hx fun _ => (of_complex_lem_817 w _).1.1
  have e2 := aux_eq_lem_2836 c hc ce cn (k := k) (F := Function.update (aux_sym_5344 C ∘ a.1) a.2.1 (aux_sym_273 α k (aux_sym_5344 C a.2.2))) g hx
    ((Function.forall_update_iff _ fun _ f => D.aux_sym_8435 f).2 ⟨(a1 _).1.1, fun _ _ => (of_complex_lem_817 w _).1.1⟩)
  rw [aux_sym_1749, (aux_eq_lem_1532 c (F := aux_sym_5344 C ∘ a.1) (fun j => t (a.1 j)) hx).trans e1, (aux_eq_lem_1532 c (F := Function.update (aux_sym_5344 C ∘ a.1) a.2.1
    (aux_sym_273 (α * aux_sym_5088 γ) k (aux_sym_5344 C a.2.2))) (fun j y hy => ?_) hx).trans e2, aux_eq_lem_767, aux_eq_lem_767, aux_sym_10665.aux_sym_120, aux_sym_10665.aux_sym_120,
    aux_sym_10665.aux_sym_120, aux_sym_1749, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← mul_one_add, Nat.add_sub_cancel' (show 1 ≤ k from w.1), mul_comm k]
  rcases eq_or_ne j a.2.1 with rfl | n
  · rw [Function.update_self, Function.update_self, aux_eq_lem_482 cn g hy]
  · rw [Function.update_of_ne n, Function.update_of_ne n]; exact t _ y hy

end aux_sym_6671.aux_sym_7103.P
