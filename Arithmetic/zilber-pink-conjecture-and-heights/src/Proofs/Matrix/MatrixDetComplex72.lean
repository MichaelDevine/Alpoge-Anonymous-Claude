import Proofs.Matrix.MatrixDetFinrank20
import Proofs.Matrix.MatrixComplexDerivEq2
import Proofs.Matrix.MatrixRingHomComplexEq6
import Proofs.Matrix.MatrixTraceSubmodule8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 hiding aux_sym_9701 aux_sym_1372 aux_sym_7755
open W (aux_sym_1830)
open W.aux_sym_3091
variable {g : ℕ} {τ : aux_sym_3628 g} {s : ℂ} {B : ℝ}

theorem aux_lem_31490 {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) : aux_sym_1830 0 z :=
  ⟨IsIntegral.of_pow hn (h ▸ isIntegral_one), fun σ => by
    rw [norm_eq_one_of_pow_eq_one (by rw [← map_pow, h, map_one]) hn.ne', Real.exp_zero]⟩
theorem aux_lem_16600 (q : ℚ) : aux_sym_1830 0 (ex q) := aux_lem_31490 q.den_pos (by
  rw [← zpow_natCast, ← eq_of_complex_lem_256, ← aux_lem_5761 q.num]
  congr 1
  exact_mod_cast congrArg (Rat.cast : ℚ → ℂ) (Rat.den_mul_eq_num q))
theorem sum_of_complex_lem_25 {ι : Type} [Fintype ι] {B' : ℝ} (f : ι → ℂ) (h : ∀ i, aux_sym_1830 B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    aux_sym_1830 (B' + B) (∑ i, f i) := by
  simpa using aux_sym_378 (B' := B') Finset.univ (fun _ => 1) f (fun i _ => h i) (by simpa using hc)
theorem of_exp_lem_5 (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : aux_sym_1830 B n :=
  ⟨isIntegral_algebraMap (R := ℤ) (x := n), fun σ => by rwa [map_intCast, Complex.norm_intCast]⟩
theorem aux_le_lem_9885 (R k : ℕ) : (R : ℝ) ^ k ≤ Real.exp (k * R) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg R) (by linarith [Real.add_one_le_exp (R : ℝ)]) k
theorem aux_lem_11084 (R k : ℕ) : aux_sym_1830 (k * R) ((R : ℂ) ^ k) := by
  simpa using of_exp_lem_5 (B := k * R) (R ^ k) (by simpa using aux_le_lem_9885 R k)
theorem of_complex_lem_668 {x : ℂ} {n : ℕ} (hn : 0 < n) (hB : 0 ≤ B) (h : aux_sym_1830 B (x ^ n)) : aux_sym_1830 B x :=
  ⟨IsIntegral.of_pow hn h.1, fun σ => by
    have := h.2 σ
    rw [map_pow, norm_pow] at this
    exact le_of_pow_le_pow_left₀ hn.ne' (Real.exp_pos _).le (this.trans (le_self_pow₀ (Real.one_le_exp hB) hn.ne'))⟩
theorem aux_decl_80 (C k : ℕ) {x : ℝ} (h : 2 ≤ x) : C * x ^ k ≤ x ^ (C + k) := by
  rw [pow_add]
  have : (C : ℝ) ≤ 2 ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
  exact mul_le_mul_of_nonneg_right (this.trans (pow_le_pow_left₀ zero_le_two h C)) (by positivity)

def AuxNs366 (s : ℂ) (B : ℝ) (τ : aux_sym_3628 g) : Prop := ∀ y : aux_sym_6975 g → ℚ, aux_sym_1830 B (s * aux_sym_5344 τ y)

theorem all (d : aux_sym_7320.auxDef_7556) (hτ : τ ∈ aux_sym_5808 g) {M : ℕ} (hM : 0 < M) (s0 : s ≠ 0) (h : ∀ i, aux_sym_1830 B (s * aux_sym_9136 (2 * M) τ i)) :
    AuxNs366 (2 ^ g * s) (6 * g + B) τ := fun y => by
  obtain ⟨t1, t2⟩ := (d g).2 τ hτ
  obtain ⟨d1, d2, -⟩ := aux_sym_2859.aux_decl_271 _ (-J (Fin g) ℤ) (-aux_sym_822 τ) (aux_sym_7320.auxDef_4665 τ) s s0
  have hh : ∀ c, aux_sym_1830 B ((s • aux_sym_7320.auxDef_4665 τ) (aux_sym_2859.aux_sym_8482 c)) := fun c => by
    have := h fun i => ⟨c i * M, by have := (c i).2; nlinarith⟩
    rw [aux_sym_9136, ← t2] at this
    change aux_sym_1830 B (s * aux_sym_7320.auxDef_4665 τ (aux_sym_2859.aux_sym_8482 c))
    convert this using 3
    ext i
    have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    simp only [aux_sym_2859.aux_sym_8482]
    push_cast
    field_simp
  choose m hm using fun i => Finset.dvd_prod_of_mem (fun i => (y i).den) (Finset.mem_univ i)
  have p : 0 < ∏ i, (y i).den := Finset.prod_pos fun i _ => (y i).den_pos
  have e : (s • aux_sym_7320.auxDef_4665 τ) (aux_sym_2859.aux_sym_53 (∏ i, (y i).den) fun i => (y i).num * m i) = s * aux_sym_5344 τ y := by
    rw [← t2, Pi.smul_apply, smul_eq_mul]
    congr 2
    ext i
    have m0 : (m i : ℝ) ≠ 0 := by
      have := hm i ▸ p
      exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
    rw [aux_sym_2859.aux_sym_53, hm i, Rat.cast_def]
    push_cast
    rw [mul_div_mul_right _ _ m0]
  rw [mul_assoc, ← e]
  refine ⟨aux_sym_2859.D.int (d1 t1) (d2 g (aux_sym_7320.aux_decl_328 g τ hτ)) (fun c => (hh c).1) p _, fun σ => ?_⟩
  have := aux_sym_2859.D.aux_decl_198 (d1 t1) (d2 g (aux_sym_7320.aux_decl_328 g τ hτ)) σ (fun c => (hh c).2 σ) p fun i => (y i).num * m i
  rw [map_mul, norm_mul, map_pow, map_ofNat, norm_pow, Complex.norm_ofNat, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans ?_
  rw [← mul_assoc, ← pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  convert aux_le_lem_9885 2 (g + Fintype.card (aux_sym_6975 g)) using 2
  simp
  ring

def aux_sym_8275 {R : ℕ} (k : Fin g → Fin R) : Fin g → ℤ := fun j => (k j : ℕ)
theorem aux_lem_4925 {R : ℕ} (hR : 0 < R) (n : ℤ) : ∑ k : Fin R, ex (n * (k : ℕ) / R) = if (R : ℤ) ∣ n then (R : ℂ) else 0 := by
  have aux_sym_6612 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e : ∀ k : ℕ, ex (n * k / R) = ex (n / R) ^ k := fun k => by
    rw [← zpow_natCast, ← eq_of_complex_lem_256]; congr 1; push_cast; ring
  simp only [e]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have : ex (n / R) = 1 := by rw [← aux_lem_5761 m, hm]; congr 1; push_cast; field_simp
    simp [this]
  · rw [Fin.sum_univ_eq_sum_range (fun k => ex (n / R) ^ k), geom_sum_eq, ← e, mul_div_cancel_right₀ _ aux_sym_6612, aux_lem_5761, sub_self,
      zero_div]
    intro h1
    obtain ⟨m, hm⟩ := eq_of_complex_lem_160 h1
    rw [div_eq_iff aux_sym_6612] at hm
    exact h ⟨m, by rw [mul_comm]; exact_mod_cast hm⟩
theorem aux_sym_8686 {R : ℕ} (hR : 0 < R) (n : Fin g → ℤ) :
    ∑ k : Fin g → Fin R, ex (AuxNs6879.aux_sym_7755 n ⬝ᵥ AuxNs6879.aux_sym_7755 (aux_sym_8275 k) / R) = if ∀ j, (R : ℤ) ∣ n j then (R : ℂ) ^ g else 0 := by
  have := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin R))) fun j k => ex (n j * (k : ℕ) / R)
  simp only [aux_lem_4925 hR, Fintype.piFinset_univ, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  convert this.symm using 2
  simp only [ex, dotProduct, Finset.sum_div, Finset.mul_sum, exp_sum, aux_eq_lem_4516, aux_sym_8275, Int.cast_natCast]
theorem aux_decl_324 {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (w : Fin g → ℤ) :
    (R : ℂ) ^ g * F w = ∑ k : Fin g → Fin R, ∑ r : Fin g → Fin R, F (aux_sym_8275 r) * ex (AuxNs6879.aux_sym_7755 (w - aux_sym_8275 r) ⬝ᵥ AuxNs6879.aux_sym_7755 (aux_sym_8275 k) / R) := by
  have aux_sym_6736 : (0 : ℤ) < R := Int.natCast_pos.2 hR
  obtain ⟨c, m, hc⟩ : ∃ (c : Fin g → Fin R) (m : Fin g → ℤ), w = aux_sym_8275 c + (R : ℤ) • m :=
    ⟨fun i => ⟨(w i % R).toNat, (Int.toNat_lt (Int.emod_nonneg _ aux_sym_6736.ne')).2 (Int.emod_lt_of_pos _ aux_sym_6736)⟩, fun i => w i / R,
      funext fun i => by simp [aux_sym_8275, Int.toNat_of_nonneg (Int.emod_nonneg _ aux_sym_6736.ne'), Int.emod_add_mul_ediv]⟩
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, aux_sym_8686 hR]
  rw [Finset.sum_eq_single c, if_pos fun j => ⟨m j, by simp [hc]⟩, hc, hp, mul_comm]
  · refine fun r _ hr => (congrArg _ (if_neg fun H => hr (funext fun j => Fin.ext ?_))).trans (mul_zero _)
    have := (H j).sub (dvd_mul_right (R : ℤ) (m j))
    have := Int.eq_zero_of_abs_lt_dvd this (by
      have := (r j).2; have := (c j).2
      simp only [hc, aux_sym_8275, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_lt]; omega)
    simp only [hc, aux_sym_8275, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    omega
  · simp

def E (τ : aux_sym_3628 g) (v : Fin g → ℂ) : ℂ := ex (v ⬝ᵥ τ *ᵥ v / 2)
theorem aux_sym_5201 (hτ : τ ∈ aux_sym_5808 g) (h : AuxNs366 s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, aux_sym_1830 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) :
    aux_sym_1830 (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → aux_sym_6975 g → ℚ := fun k => Sum.elim (fun j => (aux_sym_8275 k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - aux_sym_8275 p.2 j) * aux_sym_8275 p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ))) =
      ∑ p, F (aux_sym_8275 p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, aux_decl_324 hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← aux_lem_32162, ← aux_lem_32162]
    congr 2
    change _ = _ + ((AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (AuxNs6879.aux_sym_7755 w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [aux_eq_lem_4516]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((norm_of_complex_lem_19 hτ _).of_norm.mul_left _).mul_left _]
  refine sum_of_complex_lem_25 _ (fun p => ?_) (by convert aux_le_lem_9885 R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [aux_eq_lem_7111, auxDef_12410] using mul (mul (hF (aux_sym_8275 p.2)) (aux_lem_16600 (q p))) (h (y p.1))

theorem split {N : ℕ} (hN : 0 < N) {G : (Fin g → ℤ) → ℂ} (hG : Summable G) :
    ∑' n, G n = ∑ r : Fin g → Fin N, ∑' m, G (aux_sym_8275 r + (N : ℤ) • m) := by
  have : NeZero N := ⟨hN.ne'⟩
  let e : (Fin g → Fin N) × (Fin g → ℤ) ≃ (Fin g → ℤ) := (Equiv.prodComm _ _).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => (Int.divModEquiv N).symm))
  rw [← e.tsum_eq, Summable.tsum_prod (f := fun c => G (e c)) (e.summable_iff.2 hG), tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => tsum_congr fun m => congrArg G (funext fun j => ?_)
  simp [e, aux_sym_8275, Int.divModEquiv, mul_comm, add_comm]

theorem aux_sym_9805 (hτ : τ ∈ aux_sym_5808 g) (h : AuxNs366 s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : aux_sym_3628 g} (h' : τ' ∈ aux_sym_5808 g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((AuxNs6879.aux_sym_9701 X)ᵀ * τ * AuxNs6879.aux_sym_9701 X + AuxNs6879.aux_sym_9701 S)) (c : aux_sym_6119 g M) :
    aux_sym_1830 (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * aux_sym_9136 M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [aux_sym_9136, aux_eq_lem_7111, auxDef_12410, split hN (norm_of_complex_lem_19 h' _).of_norm, Finset.mul_sum]
  refine sum_of_complex_lem_25 _ (fun r => ?_) (by simpa using aux_le_lem_9885 N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (aux_sym_8275 r + (N : ℤ) • m) - aux_sym_8275 (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ aux_sym_8275 (c ∘ .inl)) +
    N ^ 2 * (aux_sym_8275 (c ∘ .inr) ⬝ᵥ aux_sym_8275 (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have h_step_33492 : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine eq_of_complex_lem_13 (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ aux_sym_8275 (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert aux_sym_5201 hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : AuxNs6879.aux_sym_7755 (aux_sym_8275 r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • AuxNs6879.aux_sym_7755 (u m) := by
      ext j; simp [u, aux_eq_lem_4516, aux_sym_8275]; field_simp
    have e2 : ∀ f : Fin g → aux_sym_6975 g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • AuxNs6879.aux_sym_7755 (aux_sym_8275 (c ∘ f)) := fun f => by
      ext j; simp [aux_eq_lem_4516, aux_sym_8275]; field_simp
    have aux_sym_7858 : (AuxNs6879.aux_sym_7755 (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • AuxNs6879.aux_sym_9701 X *ᵥ AuxNs6879.aux_sym_7755 (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [eq_of_matrix_lem_315, this, mulVec_add, mulVec_smul]
      ext j; simp [aux_eq_lem_4516]; field_simp; ring
    rw [inj.extend_apply, E, aux_sym_7858, term, e1, e2, e2, ← aux_lem_32162, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (AuxNs6879.aux_sym_9701 X)ᵀ, vecMul_transpose, eq_of_matrix_lem_315 S, aux_eq_lem_15892]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact aux_lem_16600 _
    · rw [Function.extend_apply' _ _ _ H]
      exact aux_sym_256
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, h_step_33492]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩

end aux_sym_6671.aux_sym_10278.T
