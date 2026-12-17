import Proofs.General.AuxLemmas242
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation3
import Proofs.Matrix.MatrixLinearMapSubringEq3
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation48

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.K
open Matrix Complex aux_sym_9078
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_178 aux_sym_106 aux_sym_10798 finsetCardDef_52)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958 aux_sym_5701 aux_sym_5800 aux_sym_6212)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem ring_hom_subring_eq_lem {A : Type} [CommRing A] (j φ : A →+* ℂ) (hj : Function.Injective j) (w : A) (h1 : j w ≠ 0)
    (h2 : φ w ≠ 0) : ∃ (A' : Subring ℂ) (ψ : A' →+* ℂ),
      (∀ x, (∀ O : ValuationSubring ℂ, (∀ a, j a ∈ O) → (j w)⁻¹ ∈ O → x ∈ O) → x ∈ A') ∧ ∀ a, val ψ (j a) = φ a := by
  let R := Localization.Away w
  let j' : R →+* ℂ := IsLocalization.Away.lift w (g := j) h1.isUnit
  let φ' : R →+* ℂ := IsLocalization.Away.lift w (g := φ) h2.isUnit
  have e1 : ∀ a, j' (algebraMap A R a) = j a := IsLocalization.Away.lift_eq w _
  have e2 : ∀ a, φ' (algebraMap A R a) = φ a := IsLocalization.Away.lift_eq w _
  let aux_sym_8124 : R →+* aux_sym_3096.IC (Set.range j') := j'.codRestrict _ fun x => aux_sym_3096.aux_iff_lem_1163.2 fun O h => h _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := aux_sym_3096.AuxNs4558.ext _ _ ℂ aux_sym_8124 φ' (fun b => by
    obtain ⟨Q, hQ, h0⟩ := (aux_sym_3096.iff_of_ring_hom_lem_21 j').1 b.2
    exact ⟨Q, hQ, Subtype.ext ((Polynomial.hom_eval₂ Q aux_sym_8124 (aux_sym_3096.IC _).subtype _).trans h0)⟩) fun x hx => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj w x
      have a1 := congrArg j' h
      have a2 := congrArg φ' h
      rw [map_mul, show j' x = 0 from congrArg Subtype.val hx, zero_mul, e1, ← map_zero j] at a1
      rw [map_mul, map_pow, e2, e2, ← hj a1, map_zero] at a2
      exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero n h2)
  refine ⟨_, ψ, fun x hx => aux_sym_3096.aux_iff_lem_1163.2 fun O h => hx O (fun a => h _ ⟨_, e1 a⟩) (h _ ⟨IsLocalization.Away.invSelf w, ?_⟩),
    fun a => by rw [← e1, ← e2]; exact (aux_sym_3096.aux_sym_12 ψ (aux_sym_8124 _)).trans (RingHom.congr_fun hψ _)⟩
  have := congrArg j' (IsLocalization.Away.mul_invSelf (S := R) w)
  rw [map_mul, e1, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem aux_lem_7641 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a) (h1 : a ≤ 1) {k Y : ℕ} (h : k ≤ Y) :
    a ^ Y * a⁻¹ ^ k ≤ 1 :=
  (mul_le_mul' (pow_le_pow_of_le_one zero_le' h1 h) le_rfl).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow])

theorem mem_of_complex_lem_182 {l : ℕ} (hl : 0 < l) (k : ℤ) (O : ValuationSubring ℂ) : aux_sym_10798 (2 * l) k ∈ O :=
  (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le' (n := 32 * l ^ 2) (by positivity)).1 (by
    rw [← map_pow, aux_eq_lem_2448 hl, map_one])).le

theorem ring_hom_complex_ne_zero_lem_4 (aux_sym_4960 : auxDef_1105) (tr : aux_sym_10769) (r : ℕ) : ∃ E : ℕ, ∀ g M m (c₀ : aux_sym_6119 g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ aux_sym_10858 g r,
    aux_sym_2832.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : aux_sym_3063 g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.aux_sym_138 (aux_sym_2832.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, aux_sym_4240 T (N * ξ i) X (2 ^ X)) → w ≠ 0 → aux_sym_4240 T w 1 1 → 0 < D →
    (∃ U, finsetDef_90 U ∧ ∀ c ∈ U, ∃ f, aux_sym_4958 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : AuxStruct24 (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = aux_sym_2578 L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ aux_decl_700 T ∧ aux_sym_4240 T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, aux_sym_10943⟩ := aux_sym_10943 aux_sym_4960 tr
  obtain ⟨e', gb⟩ := aux_decl_234 aux_sym_4960 tr
  refine ⟨(e + e') * (r ^ 2 + 1), ?_⟩
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx aux_sym_3759 h_step_871 hξ aux_sym_6643 hw aux_sym_1531 ⟨U, hU, inv⟩ hY L a y hL ha hy
  have aux_sym_5827 : j w ≠ 0 := (map_ne_zero j).2 aux_sym_6643
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = aux_sym_1037 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have aux_sym_10678 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have aux_sym_8407 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O aux_sym_10678)).2 (aux_sym_3096.le_of_valuation_lem_427 _ N)
    have aux_sym_6691 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O aux_sym_5827)).2 ((O.valuation_le_one_iff _).2 h2))
    have aux_sym_5404 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O aux_sym_10678), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact aux_sym_10943 g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ aux_sym_8407) aux_sym_6691) (fun c => hx c ▸ (aux_sym_5404 _).trans
        ((le_self_pow₀ aux_sym_8407 aux_sym_1531.ne').trans (le_mul_of_one_le_right' aux_sym_6691))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, aux_sym_2110⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O aux_sym_5827) X), mul_one, ← map_pow,
        ← map_pow j, ← aux_sym_2110, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (aux_sym_3096.le_of_mvpoly_lem_130 aux_sym_8407 aux_sym_5404 (aux_sym_3096.aux_sym_2249.aux_decl_233 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize h_step_42058 : e' * (r ^ 2 + 1) = E' at hY
  have aux_sym_3897 : (2 * N) ^ Y * w ^ Y * y ∈ aux_decl_700 T := aux_sym_3096.aux_iff_lem_131.2 fun O hO => by
    obtain ⟨O, rfl⟩ := aux_sym_6397.comap_eq_of_ring_hom_lem_3 j O
    have h2 : j w ∈ O := aux_sym_3096.aux_iff_lem_131.1 hw.1 _ hO
    have := (vb O (fun i => aux_sym_3096.aux_iff_lem_131.1 (hξ i).1 _ hO) h2 _ r (sum_lem_19 M ha)).1
    rw [aux_eq_lem_3701 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (aux_lem_7641 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (aux_lem_7641 (pos O aux_sym_10678) (aux_sym_3096.le_of_valuation_lem_427 _ N) (show D * E ≤ Y by omega)))
      (aux_lem_7641 (pos O aux_sym_5827) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨aux_sym_3897, mul_mem hw.1 aux_sym_3897, fun φ ρ r1 r2 => ?_⟩
  by_cases aux_sym_1305 : val φ w = 0
  · rw [aux_sym_3096.aux_lem_585 φ hw.aux_sym_6480 (aux_sym_3096.aux_mem_lem_2043 aux_sym_3897), aux_sym_1305, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := ring_hom_subring_eq_lem (j.comp (aux_sym_4464 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.aux_sym_6480⟩ aux_sym_5827
    (by rwa [← aux_sym_3096.aux_lem_9595])
  replace hψ : ∀ b ∈ aux_sym_4464 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (aux_sym_3096.aux_lem_9595 φ hb).symm⟩
  have aux_sym_7933 : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : aux_sym_4464 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : AuxStruct24 (g + r), aux_sym_2578 (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : AuxStruct24 g, 1 ≤ O.valuation (aux_sym_2578 (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • aux_decl_220 m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => aux_sym_3096.aux_eq_lem_8125 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, aux_sym_3096.aux_mem_lem_207 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).aux_sym_6480⟩) (h1 ⟨w, hw.aux_sym_6480⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N aux_sym_3759.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      aux_sym_3096.aux_eq_lem_8125 aux_sym_5827 (h1 ⟨w, hw.aux_sym_6480⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have aux_sym_9707 : ∀ a, aux_sym_2578 (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have h_step_40291 : ∀ i, ξ i ∈ aux_sym_4464 T := fun i => aux_sym_3096.aux_mem_lem_2309 aux_sym_3759 (hξ i).aux_sym_6480
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 aux_sym_1305
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have h_step_39726 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (aux_sym_6212 X) (one_le_pow₀ r1)
  have h_step_6302 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (aux_sym_3096.aux_lem_351 φ aux_sym_3759 (h_step_40291 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, aux_sym_7273, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have h_step_31205 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ h_step_39726 aux_sym_1531.ne').trans (le_mul_of_one_le_left (by positivity) (aux_sym_6212 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ aux_sym_7273))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (h_step_39726.trans h_step_31205)) aux_sym_9707 (fun k => by
      have aux_sym_5491 := mem _ fun O _ _ => mem_of_complex_lem_182 aux_sym_7933 k O
      exact ⟨aux_sym_5491, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← aux_sym_3096.aux_lem_531 ψ aux_sym_5491, aux_eq_lem_2448 aux_sym_7933, aux_sym_3096.aux_lem_319]) (by positivity))⟩)
    (fun p hp q hq => by simp only [aux_sym_3096.aux_lem_585 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, aux_sym_3096.aux_lem_585 ψ (natCast_mem A _) hp, aux_sym_3096.aux_eq_lem_4,
        aux_sym_3096.sum_lem_4 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, aux_sym_9707 _⟩,
        (aux_sym_3096.aux_lem_9595 ψ (aux_sym_9707 _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (h_step_40291 _)).2]; exact (h_step_6302 _).trans h_step_31205)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, aux_sym_2110⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) aux_sym_2110
      simp only [aux_sym_3096.aux_lem_585 φ (h_step_40291 _) (aux_sym_3096.aux_sym_8037 _ h_step_40291 f), aux_sym_3096.aux_sym_10227 φ h_step_40291, aux_sym_3096.aux_lem_531 φ hw.aux_sym_6480, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (h_step_40291 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ h_step_39726 h_step_6302⟩ _ r (sum_lem_19 M ha)).1
  have aux_sym_10926 := aux_sym_9707 ((M : ℤ) • a)
  rw [aux_eq_lem_3701 hM, ← hy] at this aux_sym_10926
  rw [h_step_42058, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have aux_sym_10311 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ aux_sym_4464 T := mul_mem hw.aux_sym_6480 (mul_mem (natCast_mem _ _) (pow_mem hw.aux_sym_6480 Y))
  rw [← (hψ _ (mul_mem hw.aux_sym_6480 (aux_sym_3096.aux_mem_lem_2043 aux_sym_3897))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, aux_sym_3096.aux_lem_585 ψ (hψ _ aux_sym_10311).1 aux_sym_10926, (hψ _ aux_sym_10311).2, aux_sym_3096.aux_lem_585 φ hw.aux_sym_6480 (mul_mem (natCast_mem _ _)
    (pow_mem hw.aux_sym_6480 Y)), aux_sym_3096.aux_lem_585 φ (natCast_mem _ _) (pow_mem hw.aux_sym_6480 Y), aux_sym_3096.aux_lem_531 φ hw.aux_sym_6480, aux_sym_3096.aux_eq_lem_4, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_step_871) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at h_step_39726
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]

end aux_sym_2832.aux_sym_7288.K
