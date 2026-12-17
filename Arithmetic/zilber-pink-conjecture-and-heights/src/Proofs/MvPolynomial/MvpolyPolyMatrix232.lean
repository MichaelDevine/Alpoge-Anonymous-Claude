import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem17
import Proofs.Matrix.MatrixDetComplex83
import Proofs.MvPolynomial.MvpolyMatrixComplex61
set_option autoImplicit false
noncomputable section

namespace aux_sym_6671.aux_sym_6966.Q
open Matrix Complex Filter Topology Asymptotics MvPolynomial
open aux_sym_7836 (aux_sym_83)
open W (AuxNs188 Le)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10665 (aux_sym_120 aux_sym_364 auxDef_10560)
open aux_sym_6671.aux_sym_10665.P (aux_sym_10006 aux_sym_10662 aux_sym_324 aux_sym_9938 aux_sym_8275 aux_sym_1428 aux_sym_8271 continuous_lem_21 mem_of_complex_lem_2)
open Z.aux_sym_9554 (aux_decl_416 aux_lem_30049 aux_lem_12720)
open aux_sym_7103.P (of_complex_lem_817)
variable {D : AuxStruct54} {f g : aux_sym_3583 D.n ℝ → ℂ} {x : aux_sym_3583 D.n ℝ} {m m' : ℕ} {ι κ : Type}

theorem aux_lem_136 (a : aux_sym_83 D f x m) (b : aux_sym_83 D g x m') : aux_sym_83 D (fun y => f y * g y) x (m + m') :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem aux_sym_210 (a : ContinuousWithinAt f D.X x) : aux_sym_83 D f x 0 := (a.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem prod_of_finset_lem_6 (t : Finset ι) {F : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i ∈ t, aux_sym_83 D (F i) x m) :
    aux_sym_83 D (fun y => ∏ i ∈ t, F i y) x (t.card * m) :=
  (IsBigO.finsetProd h).congr_right fun _ => by rw [Finset.prod_const, ← pow_mul, mul_comm]
theorem aux_lem_108 (a : aux_sym_83 D f x m) (r : ℕ) : aux_sym_83 D (fun y => f y ^ r) x (r * m) :=
  (IsBigO.pow a r).congr_right fun _ => by rw [← pow_mul, mul_comm]
theorem aux_lem_603 (t : Finset ι) {F : ι → aux_sym_3583 D.n ℝ → ℂ} (h : ∀ i ∈ t, ContinuousWithinAt (F i) D.X x) {i : ι} (q : i ∈ t)
    (a : aux_sym_83 D (F i) x m) : aux_sym_83 D (fun y => ∏ i ∈ t, F i y) x m := by
  classical
  exact (aux_lem_136 a (prod_of_finset_lem_6 (t.erase i) fun j e => aux_sym_210 (h j (Finset.mem_of_mem_erase e)))).congr_left
    fun y => Finset.mul_prod_erase t (F · y) q
theorem of_matrix_lem_229 {D₀ : AuxStruct54} (A : Matrix (Fin D.n) (Fin D₀.n) ℝ) (h : ∀ y ∈ D₀.X, A *ᵥ y ∈ D.X) {x : aux_sym_3583 D₀.n ℝ}
    (a : aux_sym_83 D f (A *ᵥ x) m) : aux_sym_83 D₀ (fun y => f (A *ᵥ y)) x m :=
  (IsBigO.comp_tendsto a (A.mulVecLin.toContinuousLinearMap.continuous.continuousWithinAt.tendsto_nhdsWithin h)).trans
    ((A.mulVecLin.toContinuousLinearMap.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).norm_norm.pow m)
theorem of_complex_lem_481 (c : AuxStruct68 D) {a b : ι → aux_sym_3583 D.n ℝ → ℂ} (ha : ∀ i, D.aux_sym_8435 (a i)) (hb : ∀ i, D.aux_sym_8435 (b i))
    (n : ∀ x ∈ D.X, ∃ i, b i x ≠ 0) (e : ∀ x ∈ D.X, ∀ i, f x * b i x = a i x) : D.aux_sym_8435 f := (aux_sym_8271 c).2 fun v h => by
  obtain ⟨i, z⟩ := n _ (c.bij.1 v h).1
  have d : DifferentiableWithinAt ℂ (fun v => a i (c.pt v) / b i (c.pt v)) c.Ω v := by
    simp only [div_eq_mul_inv]
    exact ((aux_sym_8271 c).1 (ha i) v h).mul (((aux_sym_8271 c).1 (hb i) v h).inv z)
  exact d.congr_of_eventuallyEq
    (((((aux_sym_8271 c).1 (hb i) v h).continuousWithinAt.tendsto.eventually_ne z).and eventually_mem_nhdsWithin).mono
      fun w q => eq_div_of_mul_eq q.1 (e _ (c.bij.1 w q.2).1 i)) (eq_div_of_mul_eq z (e _ (c.bij.1 v h).1 i))
variable [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {B : ℝ} {w : ℕ}
theorem aux_mem_lem_1297 (t : ∀ i, (fun y => θ y i) ∈ D.aux_sym_4913) (h : D.aux_sym_8435 f) (l : ∀ x ∈ D.X, Le B w (f x) (θ x)) : f ∈ D.aux_sym_4913 := by
  obtain ⟨A, e, -, b⟩ := aux_lem_30049 t
  refine ⟨h, Real.exp B * A ^ w, e * w, fun y hy => ((l y hy).2 (.refl ℂ)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b y hy) w) (Real.exp_pos _).le
theorem aux_decl_388 (aux_sym_10256 : F.aux_sym_3740) (t : ∀ i, (fun y => θ y i) ∈ D.aux_sym_4913) {P : Polynomial (MvPolynomial κ ℂ)} (h : P.Monic) :
    {φ : D.X → ℂ | (∃ f ∈ D.aux_sym_4913, (fun x : D.X => f x) = φ) ∧ ∀ x : D.X, P.eval₂ (eval (θ x)) (φ x) = 0}.Finite := by
  let T : Subalgebra ℂ (D.X → ℂ) := (aux_sym_10006 D).map (Pi.algHom ℂ _ fun x : D.X => Pi.evalAlgHom ℂ _ x.1)
  haveI : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  haveI : NoZeroDivisors T := ⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
    exact (aux_sym_7103.P.aux_sym_4779 aux_sym_10256 a ha b hb fun x q => congrFun (congrArg Subtype.val e) ⟨x, q⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 x.2)) fun z => Subtype.ext (funext fun x => z x.1 x.2)⟩
  haveI := NoZeroDivisors.to_isDomain T
  let j : MvPolynomial κ ℂ →+* T := (aeval fun i => (⟨_, _, t i, rfl⟩ : T)).toRingHom
  refine ((Polynomial.finite_setOf_isRoot (h.map j).ne_zero).image Subtype.val).subset ?_
  rintro _ ⟨⟨f, a, rfl⟩, e⟩
  refine ⟨⟨_, f, a, rfl⟩, (Polynomial.eval_map _ _).trans (Subtype.ext (funext fun x => ?_)), rfl⟩
  refine (Polynomial.hom_eval₂ P j ((Pi.evalRingHom _ x).comp T.val.toRingHom) _).trans (Eq.trans ?_ (e x))
  congr 1
  exact ringHom_ext (fun r => by simp [j]) fun i => by simp [j]

theorem aux_sym_10011 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_6198 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_10256 : F.aux_sym_3740) : auxDef_10340 := by
  intro D κ _ θ N k w n B ψ t h r aux_sym_6612
  classical
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have m := fun i => aux_mem_lem_1297 (fun i => (t i).1) (h i).1 fun _ => of_complex_lem_918 (h i).2
  have ms := fun γ (q : γ ∈ D.aux_sym_5807 N) i => ((aux_sym_6198 D).2.2 γ (k * w) _ (aux_decl_416 q)).1 (m i)
  have e0 : ∀ γ ∈ D.aux_sym_5807 N, ∀ x ∈ D.X, (D.aux_sym_9256 (aux_sym_364 D γ) x ^ k)⁻¹ • θ (aux_sym_47 γ x) = θ x ∧
      ∀ i, (D.aux_sym_9256 (aux_sym_364 D γ) x ^ k)⁻¹ ^ w * ψ i (aux_sym_47 γ x) = aux_sym_120 D γ (k * w) (ψ i) x := fun γ q x hx =>
    ⟨by rw [aux_lem_12720 t q hx, inv_smul_smul₀ (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 q) hx).1)],
      fun i => by rw [aux_sym_120, inv_pow, ← pow_mul, inv_mul_eq_div]⟩
  let F : aux_sym_5527 D.n → Fin n → D.X → ℂ := fun γ i x => aux_sym_120 D γ (k * w) (ψ i) x
  have fin : (F '' D.aux_sym_5807 N).Finite := by
    choose P p1 p2 aux_sym_838 _ using fun i => (h i).2
    refine (Set.Finite.pi' fun i => aux_decl_388 aux_sym_10256 (fun i => (t i).1) (p1 i)).subset ?_
    rintro _ ⟨γ, q, rfl⟩ i
    refine ⟨⟨_, ms γ q i, rfl⟩, fun x => ?_⟩
    have := (W.AuxNs6496.aux_sym_3318 (RingHom.id ℂ) (fun n => (p2 i n).1) (D.aux_sym_9256 (aux_sym_364 D γ) x ^ k)⁻¹ _ _).trans
      (mul_eq_zero_of_right _ (aux_sym_838 i _ (aux_sym_9938 (aux_decl_416 q) x.2)))
    rw [(e0 γ q x x.2).2] at this
    rw [← (e0 γ q x x.2).1]
    exact this
  choose! g g1 g2 using fun φ (q : φ ∈ fin.toFinset) => fin.mem_toFinset.1 q
  have cc : ∀ γ, ∀ δ ∈ D.aux_sym_5807 N, ∀ i, ∀ x ∈ D.X, aux_sym_120 D γ (k * w) (ψ i) (aux_sym_47 δ x) =
      D.aux_sym_9256 (aux_sym_364 D δ) x ^ (k * w) * aux_sym_120 D (γ * δ) (k * w) (ψ i) x := fun γ δ q i x hx => by
    rw [aux_sym_120, aux_sym_120, aux_sym_10662, aux_sym_1428, (aux_sym_8275 cn (aux_decl_416 q) hx).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 q) hx).1)]
  have c1 : ∀ γ γ', F γ = F γ' → ∀ δ ∈ D.aux_sym_5807 N, F (γ * δ) = F (γ' * δ) := fun γ γ' e δ q => funext fun i => funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 q) x.2).1) ((cc γ δ q i x x.2).symm.trans
      ((congrFun (congrFun e i) ⟨_, aux_sym_9938 (aux_decl_416 q) x.2⟩).trans (cc γ' δ q i x x.2)))
  have c2 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.aux_sym_5807 N, F (g φ * δ) ∈ fin.toFinset := fun φ a δ q =>
    fin.mem_toFinset.2 ⟨_, mul_mem (g1 φ a) q, rfl⟩
  have aux_sym_10146 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.aux_sym_5807 N, F (g (F (g φ * δ)) * δ⁻¹) = φ := fun φ a δ q => by
    rw [c1 _ _ (g2 _ (c2 φ a δ q)) _ (inv_mem q), mul_inv_cancel_right, g2 φ a]
  refine ⟨fin.toFinset.card, fun x => (∏ φ ∈ fin.toFinset, ∏ i, aux_sym_120 D (g φ) (k * w) (ψ i) x) ^ r,
    Finset.card_pos.2 ⟨_, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩, ⟨?_, fun δ q x hx => ?_⟩, fun x hx => ⟨?_, fun z => ?_,
      fun m o => aux_lem_108 (prod_of_finset_lem_6 _ fun φ a => ?_) r⟩⟩
  · exact aux_sym_10665.P.aux_sym_9876 ((aux_sym_10006 D).pow_mem ((aux_sym_10006 D).prod_mem fun φ a => (aux_sym_10006 D).prod_mem (t := Finset.univ) fun i _ =>
      ms _ (g1 φ a) i) r) fun y _ => by simp only [Pi.pow_apply, Finset.prod_apply]
  · simp only [cc _ δ q _ x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow, ← pow_mul]
    refine congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg (· ^ r) (Finset.prod_nbij' (fun φ => F (g φ * δ))
      (fun φ => F (g φ * δ⁻¹)) (fun φ a => c2 φ a δ q) (fun φ a => c2 φ a _ (inv_mem q)) (fun φ a => aux_sym_10146 φ a δ q)
      (fun φ a => by simpa only [inv_inv] using aux_sym_10146 φ a _ (inv_mem q)) fun φ a => Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (congrFun (g2 _ (c2 φ a δ q)) i) ⟨x, hx⟩).symm
  · have := aux_lem_194 (prod_of_finset_lem fin.toFinset fun φ a => prod_of_finset_lem Finset.univ fun i _ => (congrArg₂ (Le B w) ((e0 _ (g1 φ a) x hx).2 i)
      (e0 _ (g1 φ a) x hx).1).mp (aux_lem_6993 (of_complex_lem_918 (h i).2 (aux_sym_9938 (aux_decl_416 (g1 φ a)) hx)) _)) r
    rwa [Finset.card_fin, ← mul_assoc _ (n : ℝ), ← mul_assoc _ n] at this
  · obtain ⟨φ, a, z⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero z)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    exact ⟨_, g1 φ a, i, (div_eq_zero_iff.1 z).resolve_right (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 (g1 φ a)) hx).1)⟩
  · obtain ⟨i, o⟩ := o _ (g1 φ a)
    exact aux_lem_603 _ (fun i _ => continuous_lem_21 c (ms _ (g1 φ a) i).1 x hx) (Finset.mem_univ i) ((aux_lem_136 (of_matrix_lem_229 _
      (fun y => aux_sym_9938 (aux_decl_416 (g1 φ a))) o) (aux_sym_210 (((continuous_lem_21 c (mem_of_complex_lem_2 cn _).1 x hx).pow _).inv₀
        (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 (g1 φ a)) hx).1)))).congr_left fun y => (div_eq_mul_inv _ _).symm)

theorem aux_sym_1139 (C : D.AuxNs171) {σ y y' u N} (p : 0 < N) (d : 3 ∣ N) (h : C.AuxNs1714 σ y y' u) : ∀ x' ∈ D.X, ∃ x, C.aux_sym_2561 σ u N x x' := by
  obtain ⟨u', -, a, b⟩ := (aux_sym_2902.aux_lem_419 D (aux_sym_2902.auxDef_13783 C) σ y y' u h).1
  exact fun x' q => ((C.lin N _ _ _ _ p d a).choose_spec.2 x' q).1.imp fun x e => (b N p x x').2 e

theorem aux_sym_5331 {j : ℕ} (A : Matrix κ κ ℂ) (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) :
    ∃ P' : MvPolynomial κ ℂ, P'.IsHomogeneous j ∧ ∀ (z z' : κ → ℂ) (a : ℂ), A *ᵥ z' = a • (fun i => σ (z i)) →
      eval z' P' = a ^ j * σ (eval z P) := by
  refine ⟨aeval A.toMvPolynomial (map (σ : ℂ →+* ℂ) P), one_mul j ▸ (h.map _).aeval _ A.toMvPolynomial_isHomogeneous,
    fun z z' a b => ?_⟩
  have g : ∀ p : MvPolynomial κ ℂ, aeval z' p = eval z' p := fun _ => rfl
  rw [aux_sym_2902.MvpolyMatrixNs39.aux_lem_7174, ← Z.AuxNs34.aux_eq_lem_10476 (h.map _), ← b]
  exact (comp_aeval_apply _ (aeval z') _).trans (congrArg (fun y : κ → ℂ => eval y (map (σ : ℂ →+* ℂ) P))
    (funext fun i => (g _).trans (by rw [toMvPolynomial_eval_eq_apply])))

theorem aux_sym_10475 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) : complexDef_552 := by
  intro D C N k p d wt
  obtain ⟨c, -⟩ := aux_sym_1771 D
  obtain ⟨r, aux_sym_6612, full⟩ := (C.base N p d).1.full
  have aux_sym_1455 := (C.base 3 three_pos dvd_rfl).1
  refine ⟨r, aux_sym_6612, fun σ y y' u κ B f aux_sym_2634 mk aux_sym_4243 le => ?_⟩
  obtain ⟨A, -, hA⟩ := C.lin N σ y y' u p d mk
  have aux_sym_6746 : ∀ i, D.AuxStruct153 N (k * (r * κ)) fun x => C.θ 3 x i ^ (r * κ) := fun i =>
    Z.AuxNs34.aux_sym_7250 ⟨aux_sym_1455.aux_sym_5811 i, fun γ g => (of_complex_lem_817 wt i).2 γ (aux_sym_2902.aux_sym_10111 d g)⟩ _
  have T : ∀ f, D.AuxStruct153 N (k * (r * κ)) f → ∃ f', D.AuxStruct153 N (k * (r * κ)) f' ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      A *ᵥ C.θ N x' = a • (fun i => σ (C.θ N x i)) → f' x' = a ^ (k * κ) * σ (f x) := fun f q => by
    rw [mul_left_comm] at q ⊢
    obtain ⟨P, h, e⟩ := (full _ _).1 q
    obtain ⟨P', h', e'⟩ := aux_sym_5331 A σ h
    exact ⟨_, (full _ _).2 ⟨P', h', fun _ _ => rfl⟩, fun x hx x' a b => (e' _ _ a b).trans (by rw [e x hx])⟩
  obtain ⟨F, hF, aux_sym_8653⟩ := T f aux_sym_4243
  choose G hG h_step_37178 using fun i => T _ (aux_sym_6746 i)
  have key : ∀ x x', C.aux_sym_2561 σ u N x x' → ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ (∃ i, G i x' ≠ 0) ∧ x ∈ D.X ∧
      ∀ i, s ^ (r * κ) * σ (f x) * G i x' = F x' * C.θ 3 x' i ^ (r * κ) := fun x x' ⟨v, a, b⟩ => by
    obtain ⟨hx, -, s, s0, e⟩ := (C.ex 3 σ three_pos dvd_rfl aux_sym_2634).2 x x' v a (C.wf _ _ _ _ a).2.2.1
    obtain ⟨t, t0, e'⟩ := (hA x hx).2 x' v a b
    obtain ⟨i, n⟩ := Function.ne_iff.1 (aux_sym_1455.model.ne x hx)
    refine ⟨s, s0, e, ⟨i, (h_step_37178 i x hx x' t e').trans_ne (mul_ne_zero (pow_ne_zero _ t0)
      ((map_ne_zero σ).2 (pow_ne_zero _ n)))⟩, hx, fun i => ?_⟩
    rw [h_step_37178 i x hx x' t e', aux_sym_8653 x hx x' t e', e, Pi.smul_apply, smul_eq_mul, map_pow, mul_pow]
    ring
  choose! b hb using aux_sym_1139 C p d mk
  choose! s s0 s1 s2 aux_sym_7098 aux_sym_9858 using fun x' q => key _ x' (hb x' q)
  refine ⟨fun x' => s x' ^ (r * κ) * σ (f (b x')), ⟨aux_mem_lem_1297 aux_sym_1455.aux_sym_5811 (of_complex_lem_481 c (fun i => (Z.AuxNs34.aux_lem_6664 hF (aux_sym_6746 i)).1.1)
    (fun i => (hG i).1.1) s2 aux_sym_9858) fun x q => (congrArg (Le B _ _) (s1 x q)).mpr (aux_lem_6993 (of_ring_hom_complex_lem_24 (le _ (aux_sym_7098 x q)) σ) _),
      fun γ g x q => ?_⟩, fun x x' h => ?_⟩
  · obtain ⟨i, n⟩ := s2 x q
    have := aux_sym_9858 _ (aux_sym_9938 (aux_decl_416 g) q) i
    rw [(hG i).2 γ g x q, hF.2 γ g x q, show C.θ 3 (aux_sym_47 γ x) i ^ (r * κ) = _ from (aux_sym_6746 i).2 γ g x q,
      mul_mul_mul_comm _ (F x), ← aux_sym_9858 x q i] at this
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (aux_sym_8275 cn (aux_decl_416 g) q).1) n) (this.trans (mul_mul_mul_comm _ _ _ _))
  · obtain ⟨t, t0, t1, ⟨i, n⟩, -, aux_sym_8421⟩ := key x x' h
    exact ⟨t, t0, t1, mul_right_cancel₀ n ((aux_sym_9858 x' (C.wf _ _ _ _ h.choose_spec.1).2.1 i).trans (aux_sym_8421 i).symm)⟩

end aux_sym_6671.aux_sym_6966.Q
