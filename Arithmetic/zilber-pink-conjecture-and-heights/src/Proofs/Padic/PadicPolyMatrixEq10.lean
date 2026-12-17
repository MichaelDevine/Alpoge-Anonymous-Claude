import Proofs.Padic.PadicMatrixLocalRingLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.B
open Matrix AuxStruct54 K Polynomial IsLocalRing
open L (aux_sym_10576)
open Lie (AuxNs120)
open aux_sym_7836 (aux_sym_3395 AuxNs4060)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open E (aux_sym_274)

theorem aux_decl_345 {p : ℕ} [i : Fact p.Prime] (e : Loc p) : ∃ ι : ℚ_[p] →+* ℂ, ∀ x, e.v.ν (ι x) = ‖x‖ := by
  obtain ⟨i', J, h⟩ := e.cp
  obtain rfl : i = i' := rfl
  refine ⟨J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p]), fun x => ?_⟩
  rw [h, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, J.apply_symm_apply, norm_algebraMap']
variable {p n l : ℕ} [Fact p.Prime]
theorem norm_eq_lem_97 {z : ℤ} (h : z ≠ 0) (l : z.natAbs < p) : ‖(z : ℚ_[p])‖ = 1 :=
  (Padic.norm_int_le_one z).eq_of_not_lt fun c => (Nat.le_of_dvd (Int.natAbs_pos.2 h)
    (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 c))).not_gt l

theorem ring_hom_prime_lt_lem {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Loc p) (ι : ℚ_[p] →+* ℂ), c < p →
    (∀ x, e.v.ν (ι x) = ‖x‖) → e.v.σ a = a → ∃ x, ι x = a ∧ a ∈ e.w.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d • a := ⟨_, rfl⟩
  rw [← hθ] at i
  have f1 : aeval θ (derivative (minpoly ℤ θ)) ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ θ)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  obtain ⟨Δ, h_step_1397, i'⟩ := (IsIntegral.of_mem_of_fg _ i.fg_adjoin_singleton _
    (aeval_mem_adjoin_singleton ℤ θ (p := derivative (minpoly ℤ θ)))).isAlgebraic.inv.exists_integral_multiple
  have aux_sym_1305 := minpoly.aeval ℤ θ
  generalize minpoly ℤ θ = f at aux_sym_1305 f1 i'
  refine ⟨d.natAbs + Δ.natAbs, fun p _ e ι l n s => ?_⟩
  have aux_sym_1850 : ∀ x : ℂ, IsIntegral ℤ x → ∃ y : e.w.V, (y : ℂ) = x := fun x h => IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := e.w.V))
  obtain ⟨θ, rfl⟩ := aux_sym_1850 θ i
  obtain ⟨w, hw⟩ := aux_sym_1850 _ i'
  let j : ℤ_[p] →+* e.w.V := (ι.comp PadicInt.Coe.ringHom).codRestrict _ fun z => (e.aux_sym_3482 _).2 ((n _).trans_le z.2)
  have r : ∀ z, residue _ (j z) = 0 ↔ ‖z‖ < 1 := fun z => by
    rw [residue_eq_zero_iff, e.w.V.valuation_lt_one_iff, ← aux_lem_2012]; exact iff_of_eq (congrArg (· < 1) (n z))
  have ev : ∀ g : ℤ[X], ((aeval θ g : e.w.V) : ℂ) = aeval (θ : ℂ) g := fun g => (aeval_algHom_apply e.w.V.subtype.toIntAlgHom θ g).symm
  have aux_sym_6713 : aeval θ f = 0 := Subtype.ext ((ev f).trans aux_sym_1305)
  have g1 : IsUnit (aeval θ (derivative f)) := isUnit_of_mul_isUnit_right (x := w) (by
    rw [show w * _ = j Δ from Subtype.ext (by
      rw [map_intCast, MulMemClass.coe_mul, hw, ev, zsmul_eq_mul, inv_mul_cancel_right₀ f1]; rfl)]
    exact (PadicInt.isUnit_iff.2 (norm_eq_lem_97 h_step_1397 (by omega))).map j)
  haveI : CharP (ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero aux_decl_168).2 (by
    rw [← map_natCast ((residue _).comp j)]; exact (r p).2 Padic.norm_p_lt_one)
  obtain ⟨m, hm⟩ := (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (show residue _ θ ^ p = _ by
    obtain ⟨_, t⟩ := aux_eq_lem_10707 e θ 1
    rw [pow_one p] at t
    exact t.symm.trans (congrArg _ (Subtype.ext (show e.v.σ _ = _ by rw [hθ, map_zsmul, s])))))
  have k : ∀ g : ℤ[X], residue _ (j (aeval (m : ℤ_[p]) g)) = residue _ (aeval θ g) := fun g =>
    (aeval_algHom_apply ((residue _).comp j).toIntAlgHom _ g).symm.trans ((congrArg (aeval · g) ((map_intCast _ m).trans hm)).trans
      (aeval_algHom_apply (residue _).toIntAlgHom θ g))
  have u : ‖aeval (m : ℤ_[p]) (derivative f)‖ = 1 := (PadicInt.norm_le_one _).eq_of_not_lt fun c =>
    (g1.map (residue _)).ne_zero ((k _).symm.trans ((r _).2 c))
  obtain ⟨z, aux_sym_7014, aux_sym_619, -⟩ := hensels_lemma (F := f) (a := (m : ℤ_[p])) (by
    rw [u, one_pow]; exact (r _).1 (by rw [k, aux_sym_6713, map_zero]))
  obtain rfl : θ = j z := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := f.map (algebraMap ℤ _)) ((eval_map_algebraMap _ _).trans aux_sym_6713)
    ((eval_map_algebraMap _ _).trans ((aeval_algHom_apply j.toIntAlgHom z f).trans (by rw [aux_sym_7014, map_zero]))) (fun c =>
      (c.map (residue _)).ne_zero (by
        have := (r _).2 (aux_sym_619.trans_eq u)
        rw [map_sub, map_sub, map_intCast, map_intCast, hm, sub_eq_zero] at this
        rw [map_sub, this, sub_self])) (by rwa [derivative_map, eval_map_algebraMap])
  have x : ι (z / d) = a := by
    rw [map_div₀, map_intCast, div_eq_iff (Int.cast_ne_zero.2 d0), mul_comm, ← zsmul_eq_mul]; exact hθ
  exact ⟨_, x, (e.aux_sym_3482 _).2 (by rw [← x, n, norm_div, norm_eq_lem_97 d0 (by omega), div_one]; exact z.2)⟩

variable {H : AuxNs4060 n l}
theorem aux_eq_lem_5265 {t : aux_sym_5046 n ℚ_[p]} (h : t ∈ aux_sym_5566.T H ⊤) : ∃ (ν : Fin l → ℤ) (d : aux_sym_3583 n ℚ_[p]), t = diagonal d ∧
    ∀ i, ‖d i‖ = (p : ℝ)⁻¹ ^ (H.wt i ⬝ᵥ ν) := by
  have p0 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)
  induction h using Submonoid.closure_induction with
  | mem g h =>
    obtain ⟨ν, z, -, -, rfl⟩ := h
    exact ⟨z.1.valuation • ν, _, rfl, fun i => by
      rw [Units.val_zpow_eq_zpow_val, norm_zpow, Padic.norm_eq_zpow_neg_valuation z.ne_zero, dotProduct_smul, smul_eq_mul,
        _root_.zpow_mul, ← _root_.inv_zpow']⟩
  | one => exact ⟨0, 1, diagonal_one.symm, fun i => by simp⟩
  | mul a b _ _ h h' =>
    obtain ⟨ν, d, rfl, e⟩ := h
    obtain ⟨ν', d', rfl, e'⟩ := h'
    exact ⟨ν + ν', _, diagonal_mul_diagonal _ _, fun i => by rw [norm_mul, e, e', dotProduct_add, zpow_add₀ p0]⟩
theorem complex_eq_lem_570 (σ : aux_sym_5566.Std H) (ν : Fin l → ℤ) : ∃ h : aux_sym_3583 n ℂ, aux_sym_5566.AuxStruct67 H h ∧ ad H.L ℂ h = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by
  have γ : aux_sym_5566.AuxStruct77 H ℂ := σ.aux_sym_1573 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨h, e⟩ := γ.aux_decl_300 (δ := diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ)) fun i => Matrix.ext fun k j => by
    rw [diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', L.aux_sym_8511, aux_sym_5566.aux_sym_7816, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    by_cases c : H.L.c i k j = 0
    · simp [c]
    · rw [H.aux_sym_8744 i j k c, add_dotProduct, Int.cast_add]; ring
  exact ⟨h, fun i o => γ.aux_decl_429 (S := {0}) (fun a b c => by
    rw [← e]; exact diagonal_apply_ne _ fun z => c (by rw [z, sub_self]; rfl)) o, e.symm⟩
theorem eq_of_complex_lem_1076 (σ : aux_sym_5566.Std H) {g : aux_sym_5046 n ℂ} (a : aux_sym_10576 H.L g) (f : ∀ x, aux_sym_5566.AuxStruct67 H x → g *ᵥ x = x) : diagonal g.diag = g :=
  IsDiag.diagonal_diag fun i j o => by
    by_cases z : H.wt j = 0
    · have := congrFun (f (Pi.single j 1) fun k c => Pi.single_eq_of_ne (fun e : k = j => c (by rw [e]; exact z)) _) i
      rwa [mulVec_single_one, Pi.single_eq_of_ne o] at this
    by_contra c
    refine o (H.one j i (funext fun k => ?_) z).symm
    obtain ⟨h, h1, h2⟩ := complex_eq_lem_570 σ (Pi.single k 1)
    have := congrFun₂ (a h) i j
    rw [f h h1, h2, mul_diagonal, diagonal_mul, mul_comm] at this
    simpa using mul_right_cancel₀ c this
theorem aux_lem_26692 {R : Type} [CommRing R] {L L' : MatrixSumStruct n} {P Q g : aux_sym_5046 n R} (i : P * Q = 1) (e : ∀ x, P * ad L R x = ad L' R (P *ᵥ x) * P)
    (h : aux_sym_10576 L' g) : aux_sym_10576 L (Q * g * P) := fun x => (IsUnit.of_mul_eq_one _ i).mul_left_cancel (by
  have k : P * (Q * g * P) = g * P := by rw [← mul_assoc, ← mul_assoc, i, one_mul]
  rw [← mul_assoc, k, ← mul_assoc P, e, mul_assoc _ P (_ * P), k, mulVec_mulVec, k, mul_assoc, e, ← mul_assoc, h, mulVec_mulVec,
    mul_assoc])

variable {D : AuxStruct54}
variable (D p) in
def aux_sym_11009 : Submonoid (aux_sym_5046 D.n ℚ) where
  carrier := {β | (∃ j, aux_sym_10430 D D (p ^ j) β) ∧ aux_sym_4055 p β ∈ aux_sym_8795 D p 3}
  one_mem' := ⟨⟨0, aux_lem_5485⟩, by rw [aux_eq_lem_7028]; exact aux_mem_lem_2615⟩
  mul_mem' := fun ⟨⟨i, a⟩, b⟩ ⟨⟨j, a'⟩, b'⟩ => ⟨⟨i + j, by rw [pow_add]; exact aux_lem_5129 a a'⟩, by rw [aux_eq_lem_7517]; exact aux_lem_15787 b b'⟩
theorem aux_le_lem_5130 (aux_sym_1539 : E.auxDef_6171) (aux_sym_6833 : E.AuxStruct65 D) (h3 : 3 < p) :
    U D.L ℚ_[p] ≤ ((aux_sym_11009 p D).map (Rat.castHom ℚ_[p]).mapMatrix).topologicalClosure := by
  refine Submonoid.closure_le.2 ?_
  rintro _ ⟨Z, z, rfl⟩
  refine (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun ε ε0 => ?_
  obtain ⟨α, ⟨a1, ⟨j, a2, a3, A, A', aux_sym_6438, aux_sym_6135⟩, aux_sym_1912⟩, a7⟩ := aux_sym_1539 D p 3 Z aux_sym_6833 three_pos (aux_sym_10146 h3) z ε ε0
  have k := aux_iff_lem_2089.2 ⟨a2, mul_nonsing_inv _ a3.isUnit, a1, aux_lem_16098 a1 a3, ⟨A, aux_sym_6438⟩, A', aux_sym_6135⟩
  exact ⟨_, ⟨α, ⟨⟨j, k⟩, aux_mem_lem_856 k aux_sym_1912⟩, rfl⟩, (dist_pi_lt_iff ε0).2 fun i => (dist_pi_lt_iff ε0).2 fun j =>
    (dist_eq_norm' _ _).trans_lt (a7 i j)⟩
theorem coprime_exists_of_norm_lem {d : ℕ} {α : aux_sym_5046 D.n ℚ} (h : aux_sym_10430 D D d α) (i : ∀ i j, ‖(α i j : ℚ_[p])‖ ≤ 1) : ∃ d', Nat.Coprime d' p ∧ aux_sym_10430 D D d' α := by
  obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 h
  obtain ⟨d, A, d0, d1, e⟩ := aux_lem_29426 (p := 0) {⟨⟨p, aux_decl_168⟩, aux_decl_168.ne_zero⟩} one_pos (α := α) (by
    rintro _ rfl; rw [Nat.cast_one, norm_one]; exact i)
  have c := (aux_decl_168.coprime_iff_not_dvd.2 (d1 _ rfl)).symm
  rw [Nat.cast_one, one_smul] at e
  have k := congrArg det (aux_sym_10576.aux_sym_9261 h2.1 h1)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_left_eq_self₀, or_iff_left (L.det_ne_zero_lem_7 D.mem)] at k
  obtain ⟨s, hs⟩ : ∃ s : ℤ, α.det = s := (mul_self_eq_one_iff.1 k).elim (fun e => ⟨1, by simpa using e⟩) fun e => ⟨-1, by simpa using e⟩
  have z : ∀ (s : ℤ) (A : aux_sym_5046 D.n ℤ), aux_sym_3395 (s • A) = (s : ℚ) • aux_sym_3395 A := fun s A => Matrix.ext fun _ _ => Int.cast_mul _ _
  refine ⟨d * d ^ (Fintype.card (Fin D.n) - 1), c.mul_left (c.pow_left _), aux_iff_lem_2089.2 ⟨by positivity, h1, h2, h3,
    ⟨(d ^ (Fintype.card (Fin D.n) - 1) : ℤ) • A, ?_⟩, (d * s) • A.adjugate, ?_⟩⟩
  · rw [z, ← e, smul_smul, mul_comm]; norm_cast
  · rw [z, show aux_sym_3395 A.adjugate = (aux_sym_3395 A).adjugate from (Int.castRingHom ℚ).map_adjugate A, ← e, adjugate_smul,
      inv_eq_right_inv (B := α.det • α.adjugate) (by rw [mul_smul_comm, mul_adjugate, smul_smul, k, one_smul]), smul_smul, smul_smul, hs]
    congr 1
    push_cast
    ring

theorem norm_le_lem_112 (aux_sym_1539 : E.auxDef_6171) (aux_sym_6833 : E.AuxStruct65 D) (h3 : 3 < p) {v : aux_sym_5046 D.n ℚ_[p]} (h : v ∈ U D.L ℚ_[p]) (A B : aux_sym_5046 D.n ℚ_[p])
    (k : ∀ i j, ‖(A * v * B) i j‖ ≤ 1) : ∃ γ ∈ aux_sym_11009 p D, ∀ i j, ‖(A * aux_sym_274 γ * B : aux_sym_5046 D.n ℚ_[p]) i j‖ ≤ 1 := by
  have o : IsOpen (⋂ i, ⋂ j, (fun x : aux_sym_5046 D.n ℚ_[p] => (A * x * B) i j) ⁻¹' Metric.closedBall 0 1) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j)
  obtain ⟨_, x1, γ, aux_sym_9368, rfl⟩ := _root_.mem_closure_iff.1 (aux_le_lem_5130 aux_sym_1539 aux_sym_6833 h3 h) _ o
    (Set.mem_iInter₂.2 fun i j => Set.mem_preimage.2 (mem_closedBall_zero_iff.2 (k i j)))
  exact ⟨γ, aux_sym_9368, fun i j => mem_closedBall_zero_iff.1 (Set.mem_preimage.1 (Set.mem_iInter₂.1 x1 i j))⟩
theorem aux_sym_299 {R : Type} [Ring R] {A V B P Q U T W : R} (i : P * Q = 1) (u : P * U = V * P) (b : B * P = P * (T * W)) :
    P * (Q * A * P * (U * T)) * W * Q = A * V * B := by
  linear_combination (norm := noncomm_ring) i * A * P * U * T * W * Q + A * u * T * W * Q - A * V * b * Q + A * V * B * i
theorem mem_of_complex_lem_49 {V : ValuationSubring ℂ} {d : aux_sym_3583 n ℂ} (h : ∀ i, d i ∈ V) : diagonal d ∈ V.toSubring.matrix := fun i j => by
  show diagonal d i j ∈ V
  rw [diagonal_apply]
  split_ifs
  exacts [h i, zero_mem V]
theorem aux_decl_816 {𝔱 : aux_sym_5898 n} {β : aux_sym_5046 n ℚ} (h : ∀ a ∈ 𝔱, β *ᵥ a = a) {x : aux_sym_3583 n ℂ} (m : x ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 𝔱 : Set (aux_sym_3583 n ℝ)))) :
    aux_decl_38 β *ᵥ x = x := by
  refine LinearMap.mem_eqLocus.1 ((Submodule.span_le (p := LinearMap.eqLocus (aux_decl_38 β).mulVecLin .id)).2 ?_ m)
  rintro _ ⟨y, m, rfl⟩
  have : aux_sym_4062 β *ᵥ y = y := LinearMap.mem_eqLocus.1 ((L.aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 β).mulVecLin .id)).2
    (fun a m => (L.eq_of_matrix_lem_481 β a).trans (congrArg aux_sym_8218 (h a m))) m)
  have e : aux_decl_38 β = (aux_sym_4062 β).map Complex.ofReal := Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
  show aux_decl_38 β *ᵥ aux_sym_135 y = aux_sym_135 y
  rw [e, ← L.eq_of_matrix_lem_759, this]
theorem complex_eq_of_submodule_lem_2 {C : D.AuxNs171} (e : aux_sym_6649 D C p) {H : AuxNs4060 D.n l} (σ : aux_sym_5566.Std H) {P Q : aux_sym_5046 D.n ℂ} (i₀ : P * Q = 1)
    (e₀ : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P)
    (aux_sym_741 : ∀ x, aux_sym_5566.AuxStruct67 H x → P *ᵥ x ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 e.𝔱 : Set (aux_sym_3583 D.n ℝ)))) (ν : Fin l → ℤ) :
    ∃ β ∈ aux_sym_11009 p D, ∃ w, aux_decl_38 β * P = P * diagonal w ∧ ∀ i, w i / (p : ℂ) ^ (H.wt i ⬝ᵥ ν) ∈ e.w.V := by
  obtain ⟨h₀, h1, h2⟩ := complex_eq_lem_570 σ ν
  have eg : ad D.L ℂ (P *ᵥ h₀) * P = P * diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : ℂ) := by rw [← e₀, h2]
  have aux_sym_4410 := mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ i₀)
  have ev : ∀ (A : aux_sym_5046 D.n ℂ) w, A * P = P * diagonal w → ∀ i, A *ᵥ P *ᵥ Pi.single i 1 = w i • P *ᵥ Pi.single i 1 := fun A w k i => by
    rw [mulVec_mulVec, k, ← mulVec_mulVec, diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul', mulVec_smul]
  obtain ⟨β, ⟨j, h_step_39726⟩, h_step_6302, h_step_31205, h_step_55954⟩ := e.aux_sym_9828.aux_sym_7026 _ (aux_sym_741 _ h1) fun x μ x0 c => by
    obtain ⟨x, rfl⟩ : ∃ y, P *ᵥ y = x := ⟨Q *ᵥ x, by rw [mulVec_mulVec, i₀, one_mulVec]⟩
    obtain ⟨i, c'⟩ := Function.ne_iff.1 (show x ≠ 0 from fun z => x0 (by rw [z, mulVec_zero]))
    rw [mulVec_mulVec, eg, ← mulVec_mulVec, ← mulVec_smul] at c
    exact ⟨_, mul_right_cancel₀ c' ((congrFun (aux_sym_4410 c) i).symm.trans (mulVec_diagonal _ _ i))⟩
  have dg : aux_decl_38 β * P = P * diagonal (Q * aux_decl_38 β * P).diag := by
    rw [eq_of_complex_lem_1076 σ (aux_lem_26692 (g := aux_decl_38 β) i₀ e₀ (aux_lem_29620 (Rat.castHom ℂ) h_step_39726.2.1.1)) fun x m => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, aux_decl_816 h_step_6302 (aux_sym_741 x m), mulVec_mulVec, mul_eq_one_comm.1 i₀, one_mulVec], ← mul_assoc,
      ← mul_assoc, i₀, one_mul]
  refine ⟨β, ⟨⟨j, h_step_39726⟩, aux_mem_lem_856 h_step_39726 h_step_31205⟩, _, dg, fun i => (e.w.V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, map_zpow₀, h_step_55954 _ _ _ (fun z => one_ne_zero (α := ℂ) (Pi.single_eq_zero_iff.1 (aux_sym_4410 (z.trans (mulVec_zero _).symm))))
    (ev _ _ eg i) (ev _ _ dg i)]
  exact div_self_le_one _

theorem aux_sym_9389 (rel : aux_sym_5566.auxDef_3761) (aut : aux_sym_5566.auxDef_11238) (aux_sym_5282 : aux_sym_5566.subringDef_31) (aux_sym_1539 : E.auxDef_6171) (aux_sym_8571 : auxDef_13442) : auxDef_8805 := fun D C g s => by
  have aux_sym_6833 := (aux_sym_8571 D _ s g.aux_sym_7269).1
  obtain ⟨σ, u₀, al, e₀, aux_sym_741⟩ := g.aux_sym_8571
  obtain ⟨c₁, -, rel⟩ := rel _ _ _ σ
  obtain ⟨c₂, -, aut⟩ := aut _ _ _ σ
  obtain ⟨c₃, -, aux_sym_5282⟩ := aux_sym_5282 _ _ _ σ
  obtain ⟨𝒟, -, aut⟩ := aut ⊤
  obtain ⟨Q₀, i₀, h_step_41827⟩ : ∃ Q₀, g.P₀ * Q₀ = 1 ∧ ∀ i j, IsAlgebraic ℚ (Q₀ i j) := by
    obtain ⟨P, e⟩ : ∃ P : aux_sym_5046 D.n (algebraicClosure ℚ ℂ), (algebraMap _ ℂ).mapMatrix P = g.P₀ :=
      ⟨fun i j => ⟨_, mem_algebraicClosure_iff.2 (al i j)⟩, rfl⟩
    rw [← e, isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_map_iff] at u₀
    exact ⟨(algebraMap _ ℂ).mapMatrix P⁻¹, by rw [← e, ← map_mul, mul_nonsing_inv _ u₀, map_one],
      fun i j => mem_algebraicClosure_iff.1 (P⁻¹ i j).2⟩
  choose c hc using fun x : Fin D.n × Fin D.n => ring_hom_prime_lt_lem (al x.1 x.2)
  choose c' hc' using fun x : Fin D.n × Fin D.n => ring_hom_prime_lt_lem (h_step_41827 x.1 x.2)
  refine ⟨c₁ + c₂ + c₃ + Finset.univ.sup c + Finset.univ.sup c' + 3, by positivity, fun p _ e eg l d α h => ?_⟩
  subst eg
  have h3 : 3 < p := by omega
  obtain ⟨ι, hι⟩ := aux_decl_345 e.toLoc
  have aux_sym_8277 : e.v.σ.mapMatrix Q₀ = Q₀ := right_inv_eq_right_inv (by
    rw [← show e.v.σ.mapMatrix _ = e.toAuxStruct292.P₀ from Matrix.ext e.fix.2.2, ← map_mul]
    exact (congrArg _ i₀).trans (map_one _)) i₀
  choose P aux_sym_918 aux_sym_3199 using fun i j => hc (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (e.fix.2.2 i j)
  choose Q aux_sym_4884 aux_sym_6486 using fun i j => hc' (i, j) p e.toLoc ι ((Finset.le_sup (Finset.mem_univ _)).trans_lt (by omega)) hι (congrFun₂ aux_sym_8277 i j)
  obtain ⟨P, aux_sym_918⟩ : ∃ P, ι.mapMatrix P = e.toAuxStruct292.P₀ := ⟨P, Matrix.ext aux_sym_918⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, ι.mapMatrix Q = Q₀ := ⟨Q, Matrix.ext aux_sym_4884⟩
  rw [← aux_sym_918] at e₀ aux_sym_741 i₀ aux_sym_3199
  have aux_sym_9412 : Function.Injective (ι.mapMatrix (m := Fin D.n)) := Matrix.map_injective ι.injective
  have i₁ : P * Q = 1 := aux_sym_9412 (by rw [map_mul, i₀, map_one])
  have e₁ : ∀ x, P * ad e.toAuxStruct292.H₀.L _ x = ad D.L _ (P *ᵥ x) * P := fun x => aux_sym_9412 (by
    rw [map_mul, map_mul, ι.mapMatrix_apply (ad _ _ _), ι.mapMatrix_apply (ad _ _ _), aux_eq_lem_10227, aux_eq_lem_10227, e₀]
    exact congrArg (ad D.L ℂ · * _) (funext (ι.map_mulVec P x)).symm)
  let φ := (Rat.castHom ℚ_[p]).mapMatrix (m := Fin D.n)
  have aux_sym_5816 : ∀ β, ι.mapMatrix (φ β) = aux_decl_38 β := fun β => Matrix.ext fun _ _ => map_ratCast ι _
  have ok : ∀ c, c < p → aux_sym_5566.AuxNs149 c (e.w.V.comap ι).toSubring := fun c l => ⟨_, (e.aux_sym_3482 _).2 ((hι _).trans_le (by
    rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 (aux_decl_168.coprime_iff_not_dvd.2 (mt aux_decl_168.dvd_factorial.1 l.not_ge)), inv_one])),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
  have h_step_33489 : ∀ c, c < p → aux_sym_5566.AuxNs149 c (⊤ : Subring ℚ_[p]) := fun c l => (ok c l).imp fun _ h => ⟨trivial, h.2⟩
  obtain ⟨r1, r2, -⟩ := rel ⊤ _ _ (h_step_33489 c₁ (by omega))
  obtain ⟨-, aux_sym_1252, -⟩ := rel ⊤ _ _ (ok c₁ (by omega))
  obtain ⟨δ, -, k, aux_sym_5336, aux_sym_5555⟩ := ((aut _ (h_step_33489 c₂ (by omega)) (Q * φ α * P)).1 ⟨((IsUnit.of_mul_eq_one_right _ i₁).mul
    ((IsUnit.of_mul_eq_one _ (aux_eq_lem_8832 h)).map φ)).mul (.of_mul_eq_one _ i₁), aux_lem_26692 i₁ e₁ (aux_lem_29620 _ h.2.1.1)⟩).exists
  obtain ⟨k', aux_sym_3657, aux_sym_9236⟩ := (r2 k (r1 ▸ aux_sym_5336)).2.2
  obtain ⟨u, u1, t, t1, k₀, aux_sym_4183, rfl⟩ := (aux_sym_5282 ⊤ _ _ (ok c₃ (by omega)) k' aux_sym_3657).2
  obtain ⟨k₁, aux_sym_7150, aux_sym_9378⟩ := (aux_sym_1252 k₀ aux_sym_4183).2.2
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := ok c₂ (by omega)
  have m₁ : ι.mapMatrix (Q * φ α * P * (u * t)) ∈ e.w.V.toSubring.matrix := by
    rw [← one_smul ℚ_[p] (Q * φ α * P), ← aux_sym_6691, mul_smul, aux_sym_5555, ← smul_mul_assoc, mul_assoc, ← mul_one (u * t), ← aux_sym_9378, ← mul_assoc (u * t),
      ← mul_assoc k, aux_sym_9236, one_mul, map_mul]
    exact mul_mem (fun i j => (e.w.V.comap ι).toSubring.mul_mem aux_sym_8407 (intCast_mem _ _)) (aux_sym_1252 k₁ aux_sym_7150).2.1
  obtain ⟨v, v1, v2⟩ := eq_of_matrix_lem_217 i₁ e₁ (subring_le_lem_4 σ _ u1)
  obtain ⟨ν, τ, rfl, t2⟩ := aux_eq_lem_5265 t1
  obtain ⟨β, h_step_39726, w, dg, h_step_6302⟩ := complex_eq_of_submodule_lem_2 e σ i₀ e₀ aux_sym_741 ν
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_decl_168.ne_zero
  have h_step_23458 : ∀ i, ι (τ i) ≠ 0 := fun i => (_root_.map_ne_zero ι).2 (norm_ne_zero_iff.1 ((t2 i).trans_ne
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.2 aux_decl_168.ne_zero)))))
  have m₂ : (diagonal fun i => w i / ι (τ i)) ∈ e.w.V.toSubring.matrix := mem_of_complex_lem_49 fun i => by
    rw [← div_mul_div_cancel₀ (zpow_ne_zero (e.toAuxStruct292.H₀.wt i ⬝ᵥ ν) p0)]
    refine mul_mem (h_step_6302 i) ((e.aux_sym_3482 _).2 ?_)
    rw [map_div₀, map_zpow₀, hι, t2, e.v.hp.2]
    exact div_self_le_one _
  have aux_sym_7320 : ι.mapMatrix P ∈ e.w.V.toSubring.matrix := aux_sym_3199
  have aux_sym_10036 : ι.mapMatrix Q ∈ e.w.V.toSubring.matrix := aux_sym_6486
  have m₃ := mul_mem (mul_mem (mul_mem aux_sym_7320 m₁) m₂) aux_sym_10036
  rw [map_mul, map_mul, map_mul, map_mul, aux_sym_299 (V := ι.mapMatrix v) (B := ι.mapMatrix (φ β)) i₀ (by rw [← map_mul, v2, map_mul]) (by
    rw [aux_sym_5816, dg, ι.mapMatrix_apply (diagonal τ), diagonal_map (map_zero ι), diagonal_mul_diagonal]
    exact congrArg (fun d => _ * diagonal d) (funext fun i => (mul_div_cancel₀ (w i) (h_step_23458 i)).symm)), ← map_mul, ← map_mul] at m₃
  obtain ⟨γ, aux_sym_9368, x1⟩ := norm_le_lem_112 aux_sym_1539 aux_sym_6833 h3 v1 (φ α) (φ β) fun i j => (hι _).symm.trans_le ((e.aux_sym_3482 _).1 (m₃ i j))
  obtain ⟨⟨j, aux_sym_2778⟩, y2⟩ := mul_mem aux_sym_9368 h_step_39726
  obtain ⟨d', aux_sym_7014, aux_sym_619⟩ := coprime_exists_of_norm_lem (p := p) (aux_lem_5129 h aux_sym_2778) fun i j => by
    have : ‖(φ α * φ γ * φ β) i j‖ ≤ 1 := x1 i j
    rw [← map_mul, ← map_mul, mul_assoc] at this
    exact this
  exact ⟨d', _, j, _, aux_sym_7014, aux_sym_619, aux_lem_33225 aux_sym_2778, aux_lem_19064 three_pos (by rw [← aux_eq_lem_13502 aux_sym_2778, aux_eq_lem_7028]; exact (aux_lem_17792 h3 y2).2.1),
    by rw [mul_assoc, aux_eq_lem_8832 aux_sym_2778, mul_one]⟩

end aux_sym_6671.aux_sym_4504.B
