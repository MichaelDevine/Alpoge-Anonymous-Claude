import Proofs.NumberField.NumberFieldMvpolyMatrixEq41
import Proofs.Polynomial.PolyMatrixDetEq55
import Proofs.Padic.PadicMatrixDet
import Proofs.Valuation.ValuationPadicMatrix
import Proofs.MvPolynomial.MvpolyPowerSeriesAlgHomIff
import Proofs.MvPolynomial.MvpolyPolyMatrixEq81

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_9049
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.aux_sym_10933 aux_sym_6671.aux_sym_4504.aux_sym_6424 aux_sym_6671.aux_sym_4504.K Filter Topology
open aux_sym_6671.aux_sym_4504.A hiding aux_sym_6537
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open aux_sym_7836 (aux_sym_3395)
open MvPolynomial (eval aeval vanishingIdeal)
variable {D : AuxStruct54} {C : D.AuxNs171} {p d N : ℕ} {β : aux_sym_5046 D.n ℚ} {U : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ}

theorem aux_sym_364 {n : ℕ} (B : aux_sym_5046 n ℤ) (a : aux_sym_3583 n ℤ) : aux_sym_3395 B *ᵥ aux_sym_7755 a = aux_sym_7755 (B *ᵥ a) := funext fun i => ((Int.castRingHom ℚ).map_mulVec B a i).symm
theorem den [Fact p.Prime] (h3 : 3 < p) {v} (h : D.AuxNs244 U N v) (u : aux_sym_10430 D D d β) (c : d.Coprime p) {η} (g : η ∈ aux_sym_2902 D p)
    (k : aux_sym_4055 p β * η ∈ aux_sym_8795 D p 3) (s : ∀ a ∈ U, η *ᵥ aux_sym_10311 p a ∈ Submodule.span (aux_sym_1633 p) (aux_sym_10311 p '' (U : Set (aux_sym_3583 D.n ℚ)))) :
    D.AuxNs313 (U.map β.mulVecLin) N := by
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  obtain ⟨π, hπ⟩ : ∃ π, (N : ℚ) • π = aux_sym_3395 v := ⟨_, smul_inv_smul₀ n0 _⟩
  have e1 : ∀ j, aux_sym_7755 (Pi.single j 1 : aux_sym_3583 D.n ℤ) = Pi.single j 1 := fun j => funext fun i => by simp [aux_sym_7755, Pi.single_apply]
  have p0 := fun j => h.2 (Pi.single j 1)
  simp only [← aux_sym_364, ← hπ, e1, smul_mulVec, ← smul_sub, smul_dotProduct, smul_eq_zero_iff_right n0, U.smul_mem_iff n0] at p0
  have p1 : ∀ a, π *ᵥ a ∈ U := fun a => by
    rw [pi_eq_sum_univ' a, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul]; exact U.smul_mem _ (p0 j).1
  have p2 : ∀ x ∈ U, πᵀ *ᵥ aux_sym_9261 D.L ℚ *ᵥ x = aux_sym_9261 D.L ℚ *ᵥ x := fun x m => funext fun j => by
    have := (p0 j).2 x m
    rw [sub_dotProduct, sub_eq_zero, single_one_dotProduct, mulVec_single_one] at this
    exact this.symm
  have aux_sym_5271 := (L.det_ne_zero_lem_7 (R := ℚ) D.mem).isUnit
  have aux_sym_838 : πᵀ * (aux_sym_9261 D.L ℚ * π) = aux_sym_9261 D.L ℚ * π := mulVec_injective (funext fun a => by simp only [← mulVec_mulVec, p2 _ (p1 a)])
  have aux_sym_2364 : πᵀ * aux_sym_9261 D.L ℚ = aux_sym_9261 D.L ℚ * π := by
    have := congrArg transpose aux_sym_838
    rw [transpose_mul, transpose_mul, transpose_transpose, L.aux_eq_lem_13520, mul_assoc] at this
    exact this.symm.trans aux_sym_838
  have aux_sym_7726 : ∀ x ∈ U, π *ᵥ x = x := fun x m => mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 aux_sym_5271) (by
    rw [mulVec_mulVec, ← aux_sym_2364, ← mulVec_mulVec, p2 x m])
  have aux_sym_5119 : aux_sym_9261 D.L (aux_sym_1633 p) = aux_sym_4055 p (aux_sym_9261 D.L ℚ) := Matrix.ext fun _ _ => (map_intCast (aux_sym_7115 p) _).symm
  have r := aux_eq_lem_4967 h3 g
  have q := aux_sym_3763 (K := aux_sym_4055 p (aux_sym_9261 D.L ℚ)) (v := aux_sym_4055 p π) ((aux_sym_7115 p).map_det (aux_sym_9261 D.L ℚ) ▸ aux_sym_5271.map (aux_sym_7115 p) :) ((aux_eq_lem_7517 πᵀ _).symm.trans (by rw [aux_sym_2364, aux_eq_lem_7517]))
    (by rw [← aux_sym_5119]; nth_rw 2 [← L.aux_sym_10576.aux_sym_9261 (B.aux_lem_20668 h3 g).2 r]; rw [mul_assoc _ η, r, mul_one]) (aux_eq_lem_16587 h3 g)
    ((aux_eq_lem_7517 _ _).symm.trans (congrArg _ (mulVec_injective (funext fun a => (mulVec_mulVec _ _ _).symm.trans (aux_sym_7726 _ (p1 a))))))
    (Matrix.ext_of_mulVec_single fun j => by
      rw [show (Pi.single j 1 : aux_sym_3583 D.n (aux_sym_1633 p)) = aux_sym_10311 p (Pi.single j 1) from funext fun i =>
        (Pi.apply_single (fun _ => aux_sym_7115 p) (fun _ => map_zero _) j 1 i).trans (by rw [map_one]) |>.symm]
      simp only [← mulVec_mulVec, aux_eq_lem_14197]
      exact Submodule.span_le (p := LinearMap.eqLocus (aux_sym_4055 p π).mulVecLin .id).2 (Set.forall_mem_image.2 fun x m =>
        (aux_eq_lem_14197 π x).trans (congrArg _ (aux_sym_7726 x m))) (s _ (p1 _)))
  obtain ⟨d0, i, hm, -, ⟨A, a⟩, A', a'⟩ := aux_iff_lem_2089.1 u
  have z : aux_sym_3395 (A * v * A') = ((d * d : ℕ) : ℚ) • (β * aux_sym_3395 v * β⁻¹) := by
    rw [aux_eq_lem_7136, aux_eq_lem_7136, a, a', smul_mul_assoc, smul_mul_smul_comm, Nat.cast_mul]
  obtain ⟨B', b⟩ := aux_eq_lem_1360 aux_decl_168 (mul_pos d0 d0) z (Nat.lt_pow_self (aux_decl_168 (p := p)).one_lt).le fun l => by
    have := ((K.aux_lem_12701 (q := l) k).aux_lem_3202 (aux_lem_23385 v)).aux_lem_3202 (aux_iff_lem_890.1 k.2.2 l)
    have w : η * aux_sym_4055 p (aux_sym_7836.aux_sym_3395 v) * η⁻¹ = aux_sym_4055 p (aux_sym_7836.aux_sym_3395 v) := by
      rw [← hπ, Nat.cast_smul_eq_nsmul, aux_eq_lem_4272, map_nsmul, mul_smul_comm, smul_mul_assoc, ← aux_eq_lem_4272, q]
    rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ η, mul_assoc (aux_sym_4055 p β), w, aux_eq_lem_13502 u, ← aux_eq_lem_7517, ← aux_eq_lem_7517] at this
  obtain ⟨m, n, e⟩ := Nat.isCoprime_iff_coprime.2 ((c.mul_left c).pow_right (d * d))
  obtain ⟨B, b⟩ : ∃ B, aux_sym_3395 B = β * aux_sym_3395 v * β⁻¹ := ⟨m • (A * v * A') + n • B', by
    rw [show aux_sym_3395 (m • (A * v * A') + n • B') = (m : ℚ) • aux_sym_3395 (A * v * A') + (n : ℚ) • aux_sym_3395 B' from Matrix.ext fun _ _ => by
        simp only [aux_sym_3395, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul], z, b,
      smul_smul, smul_smul, ← add_smul, show (m : ℚ) * _ + n * _ = 1 by exact_mod_cast e, one_smul]⟩
  refine ⟨h.1, fun a => ⟨B *ᵥ a, ?_⟩⟩
  rw [← aux_sym_364, b, ← hπ, ← mulVec_mulVec, ← mulVec_mulVec, smul_mulVec]
  refine ⟨⟨_, U.smul_mem _ (p1 _), rfl⟩, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  nth_rw 1 [← one_mulVec (aux_sym_7755 a)]
  rw [← i, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, ← vecMul_transpose, ← dotProduct_mulVec, mulVecLin_apply, mulVec_mulVec x,
    mulVec_mulVec x, ← mul_assoc, L.aux_sym_10576.aux_sym_9261 hm.1 i, ← smul_sub, smul_dotProduct, sub_dotProduct, ← vecMul_transpose π, ← dotProduct_mulVec,
    p2 x m, sub_self, smul_zero]
theorem aux_sym_8219 (h : D.aux_sym_7570 U y) : D.aux_sym_179 U y = D.aux_sym_179 U 0 := Set.ext fun x => and_congr_right fun _ => by
  rw [sub_zero]; exact (aux_sym_4713 U).sub_mem_iff_left h.2.2
variable (C U) in
def aux_sym_5085 (v : Fin (C.r 3) → ℂ) : Prop := ∀ F ∈ vanishingIdeal ℂ (AuxStruct23.aux_decl_458 (fun _ => 1) (C.θ 3) (D.aux_sym_179 U 0)), ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0
theorem aux_sym_5536 {σ τ : Type} (x : τ → ℂ) (g : σ → MvPolynomial τ ℂ) (P) : eval x (aeval g P) = eval (fun k => eval x (g k)) P :=
  DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := (eval x).comp (aeval g : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
theorem aux_sym_2024 {ι κ : Type} {n : ℕ} (ε : Option (Option ι) ≃ Fin (n + 1)) {S : Set (κ → ℂ)} (h : AuxStruct23.aux_sym_9784 S n) (i) (I : Option ι → κ) :
    ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧ ∀ v : κ → ℂ, v i ≠ 0 → (∀ F ∈ vanishingIdeal ℂ S, ∀ s : ℂ, s ≠ 0 → eval (s • v) F = 0) →
      eval (fun j => v (I j) / v i) R = 0 := by
  obtain ⟨R, aux_sym_6612, r⟩ := h fun k => .X ((ε.symm k).elim i I)
  obtain ⟨w, hw⟩ : ∃ w, eval w (R * .X (ε none)) ≠ 0 := not_forall.1 fun h => mul_ne_zero aux_sym_6612 (MvPolynomial.X_ne_zero (ε none))
    (MvPolynomial.funext fun w => by rw [h w, map_zero])
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hw
  refine ⟨aeval (fun k => (.C (w (ε none)) * (ε.symm k).elim 1 .X : MvPolynomial (Option ι) ℂ)) R, fun z => hw.1 ?_, fun v v0 z => ?_⟩
  · have := congrArg (eval fun j => w (ε (some j)) / w (ε none)) z
    rw [aux_sym_5536, map_zero] at this
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [mul_div_cancel₀ _ hw.2]
  · have := z _ r _ (div_ne_zero hw.2 v0)
    rw [aux_sym_5536] at this
    rw [aux_sym_5536]
    refine (congrArg (eval · R) (funext fun k => ?_)).trans this
    obtain ⟨_ | k, rfl⟩ := ε.surjective k <;> simp [v0, div_mul_eq_mul_div, mul_div_assoc]
theorem rel (rk : AuxStruct23.auxDef_13554) {ι : Type} [Fintype ι] (i) (I : Option ι → Fin (C.r 3)) (U) : ∃ R : MvPolynomial (Option ι) ℂ, R ≠ 0 ∧
    ∀ y, D.aux_sym_7570 U y → D.aux_sym_5355 U y = Nat.card ι → ∀ v, v i ≠ 0 → aux_sym_5085 C U v → eval (fun j => v (I j) / v i) R = 0 := by
  by_cases h : ∃ y, D.aux_sym_7570 U y ∧ D.aux_sym_5355 U y = Nat.card ι
  · obtain ⟨y, a, b⟩ := h
    have r := rk D 3 _ (C.θ 3) _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1 U y (L.aux_lem_4423 a)
    rw [aux_sym_8219 a] at r
    exact (aux_sym_2024 (Fintype.equivFinOfCardEq (by simp [b])) r i I).imp fun R u => ⟨u.1, fun _ _ _ => u.2⟩
  · exact ⟨1, one_ne_zero, fun y a b => (h ⟨y, a, b⟩).elim⟩
theorem aux_lem_168 {e : Loc p} {Λ} {Z₀ : aux_sym_3583 e.s.N e.w.V} (l : AuxNs1402 e.H e.μ Λ Z₀) {t : e.w.V} (t0 : t ≠ 0) (P : MvPolynomial _ ℂ)
    (h : ∀ Z, AuxNs1402 e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → eval (e.w.V.subtype ∘ Z) P = 0) (Z) (z : AuxNs1402 e.H e.μ Λ Z) : eval Z P = 0 := by
  have ev : ∀ s, (aeval (fun i => Polynomial.C (Z₀ i : ℂ) + Polynomial.C (Z i - Z₀ i) * .X) P).eval s =
      eval (fun i => Z₀ i + (Z i - Z₀ i) * s) P := fun s => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := (Polynomial.evalRingHom s).comp (aeval _ : _ →ₐ[ℂ] _).toRingHom) (by simp) (by simp)) P
  obtain ⟨j, hj⟩ := Q.le_of_complex_lem_36 e (fun i => Z i - Z₀ i) one_pos
  have := ev 1
  rw [Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (t : ℂ) * p ^ j * k)
    (fun _ _ q => Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero (fun u => t0 (Subtype.ext u)) (pow_ne_zero j
      (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero))) q)) fun k => (ev _).trans (Eq.trans (congrArg (eval · P) (funext fun i => ?_))
      (h (fun i => Z₀ i + t * (k * ⟨_, (e.aux_sym_3482 _).2 (hj i)⟩)) (fun i n => by_contra fun m => n (Subtype.ext ?_)) fun i => by simp)))] at this
  · simpa using this.symm
  · simp
    ring
  · simp [show Z₀ i = 0 from by_contra fun u => m (l i u), show Z i = 0 from by_contra fun u => m (z i u)]

theorem aux_sym_105 (aux_sym_5542 : mvpolyTendstoNhdsDef_3) {e : Loc p} (v : AuxNs4262 p e.w.V) (γ : AuxStruct77 e.H e.μ e.w.V) (Λ : aux_sym_5566.AuxStruct24 e.l) {κ : Type} [Fintype κ]
    (G : κ → MvPowerSeries (Fin e.s.m) e.w.V) (i : Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec)
    (M : ℕ → aux_sym_5046 e.s.N e.w.V) (a : ∀ n, auxDef_3608 e.H ⊤ (1 + (p : e.w.V) ^ (n + 2) • M n))
    (r : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ, R ≠ 0 ∧ ∀ n Z (ev : _ →ₐ[e.w.V] e.w.V),
      AuxNs1402 e.H e.μ Λ Z → (∀ i, (p : e.w.V) ^ 2 ∣ Z i) → AuxNs6441 e.H e.μ (ex e.H (-aux_sym_240 e fun k => p * ev (.X k)) *
        (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) → eval (fun j => (ev (G (I j))).1) R = 0) :
    ∃ n n', n < n' ∧ ∃ Z₀ t, AuxNs1402 e.H e.μ Λ Z₀ ∧ t ≠ 0 ∧ ∀ Z, AuxNs1402 e.H e.μ Λ Z → (∀ i, t ∣ Z i - Z₀ i) → ∃ Z' W, AuxNs1402 e.H e.μ Λ Z' ∧
      AuxNs1402 e.H e.μ ⊤ W ∧ AuxNs6441 e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n + 2) • M n) * ex e.H Z) ∧
        AuxNs6441 e.H e.μ (ex e.H (-W) * (1 + (p : e.w.V) ^ (n' + 2) • M n') * ex e.H Z') := by
  classical
  obtain ⟨_, j, hj⟩ := e.cp
  obtain ⟨ω, hω⟩ : ∃ ω : e.w.V →+* ℂ_[p], ∀ a, ω a = j a := ⟨j.toRingHom.comp e.w.V.subtype, fun _ => rfl⟩
  have h_step_9067 : ∀ a, ‖ω a‖ = e.v.ν a := fun a => by rw [hω, hj]
  have h_step_7130 : Function.Injective ω := fun a b h => Subtype.ext (j.injective (by rwa [← hω, ← hω]))
  obtain ⟨τ, h_step_31902⟩ := h_step_7130.hasLeftInverse
  have h_step_21510 : ∀ a, ‖a‖ ≤ 1 → ω (τ a) = a := fun a h => by
    obtain ⟨a, rfl⟩ := j.surjective a
    lift a to e.w.V using (e.aux_sym_3482 a).2 (hj a ▸ h)
    rw [← hω, h_step_31902]
  have h_step_23458 : τ 0 = 0 := map_zero ω ▸ h_step_31902 0
  have h_step_5878 : ∀ {ι : Type} [Fintype ι] (w w' : ι → ℂ_[p]), ‖w‖ ≤ 1 → ‖w'‖ ≤ 1 → ∀ k, e.v.ν (τ (w k) - τ (w' k) : e.w.V) ≤ ‖w - w'‖ :=
    fun w w' h h' k => by
      rw [← h_step_9067, map_sub, h_step_21510 _ ((norm_le_pi_norm w k).trans h), h_step_21510 _ ((norm_le_pi_norm w' k).trans h')]
      exact norm_le_pi_norm (w - w') k
  obtain ⟨ev, e1, e2⟩ := aux_sym_5617 v e.s.m
  choose ζ W h using fun n => aux_sym_38 v γ (dvd_pow_self (p : e.w.V) (n + 1).succ_ne_zero) (a n) Λ
  obtain ⟨L, L1, L2⟩ : ∃ L : ({k // e.H.wt (e.s.low k).1 ∈ Λ} → ℂ_[p]) × ({k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p]) →L[ℂ_[p]]
      Fin e.s.m → ℂ_[p], (∀ {w k} m, L w k = w.1 ⟨k, m⟩) ∧ ∀ {w k} m, L w k = w.2 ⟨k, m⟩ :=
    ⟨.pi fun k => if m : e.H.wt (e.s.low k).1 ∈ Λ then .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∈ Λ})) (.fst _ _ _)
      else .comp (.proj (⟨k, m⟩ : {k // e.H.wt (e.s.low k).1 ∉ Λ})) (.snd _ _ _),
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_pos m]; rfl,
      fun m => by rw [ContinuousLinearMap.pi_apply, dif_neg m]; rfl⟩
  obtain ⟨z, aux_sym_7014, aux_sym_619⟩ : ∃ z : _ → aux_sym_3583 e.s.N e.w.V, (∀ x, AuxNs1402 e.H e.μ Λ (z x)) ∧ ∀ x, z x = aux_sym_240 e fun k => p ^ 2 * τ (L (x, 0) k) :=
    ⟨_, fun x => aux_lem_28061 fun k n => by_contra fun m => n (by rw [show L (x, 0) k = 0 from L2 m, h_step_23458, mul_zero]), fun _ => rfl⟩
  choose c hc using fun n x k => ((h n _ (aux_sym_7014 x)).2.2.2.1 (e.s.low k).1).2.1
  have p2 := pow_ne_zero 2 (aux_decl_421 (e := e))
  have key : ∀ n x, (aux_sym_240 e fun k => p * (p * τ (L (x, fun k => ω (p ^ n * c n x k.1)) k))) = W n (z x) := fun n x =>
    aux_eq_lem_6075 (h n _ (aux_sym_7014 x)).2.1 fun k => by
      by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
      · rw [((h n _ (aux_sym_7014 x)).2.2.2.1 _).1 m, aux_sym_619, aux_eq_lem_2991, sq, mul_assoc]
        exact congrArg (fun a => _ * (_ * τ a)) ((L1 m).trans (L1 (w := (x, 0)) m).symm)
      · rw [L2 m]
        dsimp only
        rw [h_step_31902, eq_add_of_sub_eq (hc n x k), aux_sym_619, aux_eq_lem_2991,
          show L (x, 0) k = 0 from L2 m, h_step_23458]
        ring
  have aux_sym_1289 : ∀ t x x', (∀ k, t ∣ τ (x k) - τ (x' k)) → ∀ i, (p : e.w.V) ^ 2 * t ∣ z x i - z x' i := fun t x x' u => by
    rw [aux_sym_619, aux_sym_619]
    refine aux_lem_3781 fun k => mul_sub ((p : e.w.V) ^ 2) _ _ ▸ mul_dvd_mul_left _ ?_
    by_cases m : e.H.wt (e.s.low k).1 ∈ Λ
    · rw [show L (x, 0) k = x ⟨k, m⟩ from L1 m, show L (x', 0) k = x' ⟨k, m⟩ from L1 m]
      exact u _
    · rw [show L (x, 0) k = L (x', 0) k from (L2 m).trans (L2 (w := (x', 0)) m).symm, sub_self]
      exact dvd_zero t
  have aux_sym_10535 : ‖ω p‖ < 1 := (h_step_9067 _).trans_lt (aux_lem_102.trans_lt (aux_decl_233 (e := e)))
  have sd : HasStrictFDerivAt (fun w a => ω (ev (τ ∘ w) (G a))) (LinearMap.toContinuousLinearMap (of fun a k =>
      ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin) (L 0) := by
    rw [map_zero, hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c c0
    filter_upwards [Metric.closedBall_mem_nhds (0, 0) (lt_min c0 one_pos)] with w m
    obtain ⟨m1, aux_sym_1112⟩ := max_le_iff.1 (show max ‖w.1‖ ‖w.2‖ ≤ _ from mem_closedBall_zero_iff.1 m)
    rw [le_min_iff] at m1 aux_sym_1112
    have n := fun w m k => h_step_5878 (ι := Fin e.s.m) w 0 m (norm_zero.trans_le one_pos.le) k
    simp only [Pi.zero_apply, h_step_23458, sub_zero] at n
    obtain ⟨ρ, h_step_16186, aux_sym_5470⟩ := aux_sym_5 (f := Sum.elim (τ ∘ w.1) (τ ∘ w.2)) c0.le (Sum.forall.2 ⟨fun k => (n _ m1.2 k).trans m1.1,
      fun k => (n _ aux_sym_1112.2 k).trans aux_sym_1112.1⟩)
    obtain ⟨t, t1, t2⟩ := aux_sym_5 (norm_nonneg _) (h_step_5878 _ _ m1.2 aux_sym_1112.2)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => le_trans (Eq.trans_le ?_ (aux_iff_lem_35.1 (e2 (G a) ρ t (τ ∘ w.1) (τ ∘ w.2)
      fun k => ⟨aux_sym_5470 (.inl k), aux_sym_5470 (.inr k), t2 k⟩))) ((map_mul e.v.ν ρ.1 t).trans_le (mul_le_mul h_step_16186 t1 (e.v.ν.nonneg _) c0.le))
    rw [← h_step_9067, map_sub ω, map_sub ω, map_sum ω]
    refine congrArg (fun s => ‖ω (ev (τ ∘ w.1) (G a)) - ω (ev (τ ∘ w.2) (G a)) - s‖) (show ∑ k, ω (p * MvPowerSeries.coeff
      (Finsupp.single k 1) (G a)) * (w.1 k - w.2 k) = _ from Finset.sum_congr rfl fun k _ => ?_)
    exact (by
      rw [map_mul ω _ (_ - _), map_sub, Function.comp_apply, Function.comp_apply, h_step_21510 _ ((norm_le_pi_norm _ k).trans m1.2),
        h_step_21510 _ ((norm_le_pi_norm _ k).trans aux_sym_1112.2)])
  have aux_sym_9412 : Function.Injective (of fun a k => ω (p * MvPowerSeries.coeff (Finsupp.single k 1) (G a))).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun w u => by
      have : j.symm ∘ w = 0 := i (funext fun a => j.injective (mul_left_cancel₀ ((h_step_7130.ne_iff' (map_zero ω)).2 aux_decl_421) (by
        have := congrFun u a
        simp only [mulVecLin_apply, mulVec, dotProduct, of_apply, map_mul, mul_assoc, ← Finset.mul_sum, hω (MvPowerSeries.coeff _ _)] at this
        simpa only [mulVec, dotProduct, of_apply, map_sum, map_mul, Function.comp_apply, RingEquiv.apply_symm_apply, Pi.zero_apply,
          mul_zero, map_zero, Finset.sum_const_zero] using this)))
      exact funext fun k => j.symm.injective ((congrFun this k).trans (map_zero _).symm)
  have iL : Function.Injective L := fun a b u => Prod.ext (funext fun k => (L1 k.2).symm.trans ((congrFun u k).trans (L1 k.2)))
    (funext fun k => (L2 k.2).symm.trans ((congrFun u k).trans (L2 k.2)))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → _ → {k // e.H.wt (e.s.low k).1 ∉ Λ} → ℂ_[p], ∀ n x, φ n x = fun k => ω (p ^ n * c n x k.1) :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hφ] at key
  have lp : ∀ n, LipschitzOnWith (‖ω p‖₊ ^ n) (φ n) (Metric.ball 0 1) := fun n => lipschitzOnWith_iff_dist_le_mul.2 fun x m x' m' => by
    obtain ⟨t, t1, t2⟩ := aux_sym_5 (norm_nonneg _) (h_step_5878 _ _ (mem_ball_zero_iff.1 m).le (mem_ball_zero_iff.1 m').le)
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have := ((h n _ (aux_sym_7014 x)).2.2.2.2 _ _ (aux_sym_7014 x')).1 (aux_sym_1289 t x x' t2) (e.s.low k).1
    rw [Pi.sub_apply, hc, hc, ← mul_sub, mul_dvd_mul_iff_left (pow_ne_zero _ aux_decl_421)] at this
    rw [Pi.sub_apply, hφ, hφ, ← map_sub, ← mul_sub, map_mul, map_pow, norm_mul, norm_pow, h_step_9067 (_ - _)]
    exact mul_le_mul_of_nonneg_left ((aux_iff_lem_35.1 ((dvd_mul_left t _).trans this)).trans t1) (by positivity)
  have aux_sym_7933 : ∀ n, ‖φ n 0‖ ≤ (‖ω p‖₊ ^ n : NNReal) := fun n => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    simp only [hφ]
    rw [map_mul, map_pow, norm_mul, norm_pow, h_step_9067 (c _ _ _)]
    exact mul_le_of_le_one_right (by positivity) (aux_decl_395 _)
  have aux_sym_1168 : ∀ I : Option {k // e.H.wt (e.s.low k).1 ∈ Λ} → κ, ∃ R : MvPolynomial _ ℂ_[p], R ≠ 0 ∧ ∀ n, ∀ x ∈ Metric.ball 0 (1 : ℝ),
      eval ((fun a => ω (ev (τ ∘ L (x, φ n x)) (G a))) ∘ I) R = 0 := fun I => (r I).elim fun R u =>
    ⟨R.map j.toRingHom, ((MvPolynomial.map_injective j.toRingHom j.injective).ne_iff' (map_zero _)).2 u.1, fun n x _ => by
      have := congrArg j.toRingHom (u.2 n _ (ev (τ ∘ L (x, φ n x))) (h n _ (aux_sym_7014 x)).1 (fun i => by
        have := aux_lem_3781 (e := e) (w' := 0) (w := fun k => p ^ 2 * τ (L (x, 0) k)) (t := p ^ 2) (fun k => by simp) i
        rw [← aux_sym_619, show aux_sym_240 e (0 : Fin e.s.m → e.w.V) = 0 by simp [aux_sym_240], Pi.zero_apply, sub_zero] at this
        exact sub_add_cancel (ζ n (z x) i) (z x i) ▸ dvd_add ((pow_dvd_pow _ (by omega)).trans ((h n _ (aux_sym_7014 x)).2.2.2.1 i).2.2) this)
        (by simp only [e1, Function.comp_apply, key]; exact (h n _ (aux_sym_7014 x)).2.2.1))
      rw [MvPolynomial.map_eval, map_zero] at this
      exact (congrArg (eval · _) (funext fun a => hω _)).trans this⟩
  have pi : ∃ n n', n ≠ n' ∧ ∃ x ∈ Metric.ball 0 (1 : ℝ), φ n =ᶠ[𝓝 x] φ n' := aux_sym_5542 ℂ_[p] _ _ κ _ _ φ _ 1 one_pos
    (sd.comp 0 L.hasStrictFDerivAt) (aux_sym_9412.comp iL) (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one aux_sym_10535) (fun n => ⟨lp n, aux_sym_7933 n⟩) aux_sym_1168
  obtain ⟨n, n', ne, x, x1, aux_sym_9368⟩ := pi
  wlog l : n < n' generalizing n n'
  · exact this n' n ne.symm aux_sym_9368.symm (by omega)
  obtain ⟨δ, δ0, h_step_52365⟩ := Metric.eventually_nhds_iff.1 aux_sym_9368
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one δ0 aux_sym_10535
  refine ⟨n, n', l, _, p ^ 2 * p ^ k, (h n _ (aux_sym_7014 x)).1, mul_ne_zero p2 (pow_ne_zero k aux_decl_421), fun Z l d => ?_⟩
  obtain ⟨y, aux_sym_2778, rfl, y2⟩ := ((h n _ (aux_sym_7014 x)).2.2.2.2 _ Z l).2 d
  choose b hb using y2
  have aux_sym_4166 : ∃ x', z x' = y ∧ dist x' x < δ := ⟨fun q => ω (τ (x q) + p ^ k * b (e.s.low q).1), (aux_sym_619 _).trans (aux_eq_lem_6075 aux_sym_2778 fun q => by
    by_cases m : e.H.wt (e.s.low q).1 ∈ Λ
    · rw [eq_add_of_sub_eq (hb _), aux_sym_619, aux_eq_lem_2991, L1 m, L1 m]
      dsimp only
      rw [h_step_31902]
      ring
    · rw [L2 m]
      exact ((congrArg _ h_step_23458).trans (mul_zero _)).trans (by_contra fun u => m (aux_sym_2778 _ (Ne.symm u)).2)), (dist_pi_lt_iff δ0).2 fun q => by
      rw [dist_eq_norm, map_add, h_step_21510 _ ((norm_le_pi_norm x q).trans (mem_ball_zero_iff.1 x1).le), add_sub_cancel_left, map_mul, map_pow,
        norm_mul, norm_pow, h_step_9067 (b _)]
      exact (mul_le_of_le_one_right (by positivity) (aux_decl_395 _)).trans_lt hk⟩
  obtain ⟨x', rfl, u⟩ := aux_sym_4166
  exact ⟨_, _, (h n' _ aux_sym_2778).1, (h n _ aux_sym_2778).2.1, (h n _ aux_sym_2778).2.2.1, by rw [← key, h_step_52365 u, key]; exact (h n' _ aux_sym_2778).2.2.1⟩

end aux_sym_6671.aux_sym_5162.aux_sym_9049
