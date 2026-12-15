import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs790CombinatoricsGraphNs6
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs790
open Matrix Complex

section Basic
variable {ι : Type}

private lemma tensor_liouville_eq_lem_242 (s t : ℝ) : complexAnalyticDef_42 (s + t) = complexAnalyticDef_42 s * complexAnalyticDef_42 t := by
  unfold complexAnalyticDef_42; rw [← Complex.exp_add]; push_cast; ring_nf

private lemma exp_norm_eq_lem_42 (t : ℝ) : ‖complexAnalyticDef_42 t‖ = 1 := by
  unfold complexAnalyticDef_42
  rw [Complex.norm_exp]
  simp

private lemma artin_galois_eq_lem_1710 (z : ℤ) : complexAnalyticDef_42 z = 1 := by
  unfold complexAnalyticDef_42
  have : (2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ)) = (z : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

private lemma matrix_eq_lem_74 (z : ℤ) (t : ℝ) : complexAnalyticDef_42 (z * t) = complexAnalyticDef_42 t ^ z := by
  unfold complexAnalyticDef_42
  rw [← Complex.exp_int_mul]; push_cast; ring_nf

private lemma matrix_linear_eq_of_matrix_lem_854 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : artinGaloisDef_26 E (x + y) z = artinGaloisDef_26 E x z + artinGaloisDef_26 E y z := by
  simp [artinGaloisDef_26, add_dotProduct]

private lemma matrix_linear_eq_of_matrix_lem_1306 [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) : artinGaloisDef_26 E x (y + z) = artinGaloisDef_26 E x y + artinGaloisDef_26 E x z := by
  simp [artinGaloisDef_26, mulVec_add, dotProduct_add]

private lemma artin_galois_eq_of_matrix_lem_52 [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    artinGaloisDef_26 E (matrix_linear_exists_lem M x) (matrix_linear_exists_lem N y) = ((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / (M * N) := by
  simp only [artinGaloisDef_26, matrix_linear_exists_lem, dotProduct, mulVec, Matrix.map_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma artin_galois_lt_lem_932 (N : ℕ) (x y : ι → ℤ) : matrix_linear_exists_lem N (x + y) = matrix_linear_exists_lem N x + matrix_linear_exists_lem N y := by
  ext i; simp [matrix_linear_exists_lem, add_div]

private lemma artin_galois_eq_lem_8738 {N n : ℕ} (hn : N = 2 * n) (hN : 0 < N) (x : ι → ℤ) :
    matrix_linear_exists_lem N ((n : ℤ) • x) = matrix_linear_exists_lem 2 x := by
  have core_arithmetic_le_lem_1142 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  ext i; simp only [matrix_linear_exists_lem, Pi.smul_apply, smul_eq_mul, hn]; push_cast
  field_simp

private lemma norm_eq_of_matrix_lem_28 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : CoreArithmeticNs1748 E J θ) (p : ι → ℝ) (d : ι → ℤ) : ‖θ (p + artinGaloisDef_98 d)‖ = ‖θ p‖ := by
  have h2 : ‖complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 d) p / 2) * θ (p + artinGaloisDef_98 d)‖ = ‖θ p‖ := by
    have e : complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 d) p / 2) * θ (p + artinGaloisDef_98 d) = SchemesCurvesNs116 E (artinGaloisDef_98 d) θ p := rfl
    rcases hθ.convex_measure_exists_lem_240 d with h' | h' <;> simp [e, h']
  rwa [norm_mul, exp_norm_eq_lem_42, one_mul] at h2

private lemma norm_eq_of_matrix_zmod_lem [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ}
    (hθ : CoreArithmeticNs1748 E J θ) (a a' : ι → ℤ) (h : ∀ i, (a i : ZMod 2) = a' i) :
    ‖θ (matrix_linear_exists_lem 2 a)‖ = ‖θ (matrix_linear_exists_lem 2 a')‖ := by
  have hd : ∀ i, ∃ d : ℤ, a i = a' i + 2 * d := by
    intro i
    obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (a' i) (a i) 2).1 (h i).symm
    exact ⟨d, by push_cast at hd; linarith⟩
  choose d hd using hd
  have : matrix_linear_exists_lem 2 a = matrix_linear_exists_lem 2 a' + artinGaloisDef_98 d := by
    ext i; simp only [matrix_linear_exists_lem, artinGaloisDef_98, Pi.add_apply, hd i]; push_cast; ring
  rw [this, norm_eq_of_matrix_lem_28 hθ]

private lemma artin_galois_mem_lem_332 (K : IntermediateField ℚ ℂ) {N : ℕ} (hK : complexAnalyticDef_42 (1 / (2 * N ^ 2)) ∈ K) (hN : 0 < N)
    (z : ℤ) (q : ℕ) (hq : q ∣ 2 * N ^ 2) : complexAnalyticDef_42 (z / q) ∈ K := by
  obtain ⟨r, hr⟩ := hq
  have polynomial_rings_eq_lem_1442 : (q : ℝ) ≠ 0 := by
    rintro h0; simp at h0; subst h0; simp at hr; omega
  have : (z : ℝ) / q = ((z * r : ℤ) : ℝ) * (1 / (2 * N ^ 2)) := by
    have hr' : (2 * (N : ℝ) ^ 2) = q * r := by exact_mod_cast hr
    rw [hr']; push_cast
    have hr0 : (r : ℝ) ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hr'; have : (0 : ℝ) < 2 * N ^ 2 := by positivity
      linarith
    field_simp
  rw [this, matrix_eq_lem_74]
  exact zpow_mem hK _

private lemma norm_eq_lem_174 (K : IntermediateField ℚ ℂ) (τ : K ≃ₐ[ℚ] K) (x : K) (q : ℕ) (hq : 0 < q)
    (z : ℤ) (hx : (x : ℂ) = complexAnalyticDef_42 (z / q)) : ‖(τ x : ℂ)‖ = 1 := by
  have h1 : x ^ q = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hx, IntermediateField.coe_one, ← zpow_natCast, ← matrix_eq_lem_74]
    have polynomial_rings_eq_lem_1442 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have : ((q : ℤ) : ℝ) * ((z : ℝ) / q) = ((z : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, artin_galois_eq_lem_1710]
  have h2 : (τ x) ^ q = 1 := by rw [← map_pow, h1, map_one]
  apply Complex.norm_eq_one_of_pow_eq_one (n := q) _ hq.ne'
  rw [← IntermediateField.coe_pow, h2, IntermediateField.coe_one]

private lemma zmod_prop_of_coprime_lem {d M : ℤ} {q : ℕ} (h : IsCoprime d M) (hq : (q : ℤ) ∣ M) :
    IsUnit (d : ZMod q) := by
  obtain ⟨x, y, hxy⟩ := h
  have h' := congrArg (Int.cast : ℤ → ZMod q) hxy
  push_cast at h'
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd M q).2 hq, mul_zero, add_zero] at h'
  exact ⟨⟨_, _, by rw [mul_comm]; exact h', h'⟩, rfl⟩

private lemma schemes_curves_eq_of_matrix_lem_28 [Fintype ι] (q : ℕ) (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    (fun i => (((u *ᵥ x) i : ℤ) : ZMod q)) = u.map (Int.cast : ℤ → ZMod q) *ᵥ fun i => (x i : ZMod q) := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod q)) u x i

private lemma zmod_eq_lem_872 (q : ℕ) [NeZero q] (x : ι → ZMod q) :
    (fun i => (((x i).val : ℤ) : ZMod q)) = x := by
  funext i; simp

private lemma inj_prop_of_matrix_lem [Fintype ι] [DecidableEq ι] {q : ℕ} (U : Matrix ι ι (ZMod q))
    (hU : IsUnit U.det) : Function.Injective (U *ᵥ ·) := by
  intro x y hxy
  have := congrArg (U⁻¹ *ᵥ ·) hxy
  simpa [mulVec_mulVec, nonsing_inv_mul U hU] using this

private lemma artin_galois_eq_of_matrix_lem_104 [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {N n : ℕ}
    (hn : N = 2 * n) (hN : 0 < N) {σ' : ℂ ≃+* ℂ} {u : Matrix ι ι ℤ} {κ : ℂ} {e : ι → ℤ}
    (hc : ∀ a, σ' (θ (matrix_linear_exists_lem N a)) = κ * SchemesCurvesNs116 E (matrix_linear_exists_lem 2 e) θ (matrix_linear_exists_lem N (u *ᵥ a))) (a : ι → ℤ) :
    σ' (θ (matrix_linear_exists_lem 2 a)) = κ * complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem 2 e) (matrix_linear_exists_lem 2 (u *ᵥ a)) / 2) * θ (matrix_linear_exists_lem 2 (u *ᵥ a + e)) := by
  have h := hc ((n : ℤ) • a)
  rw [artin_galois_eq_lem_8738 hn hN, mulVec_smul, artin_galois_eq_lem_8738 hn hN] at h
  rw [h, SchemesCurvesNs116, artin_galois_lt_lem_932]; ring

private lemma norm_eq_of_matrix_det_lem [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : CoreArithmeticNs1748 E J θ) (coeff_ne_zero_of_val_lem : ∃ a, θ (matrix_linear_exists_lem 2 a) ≠ 0) {u : Matrix ι ι ℤ} {M : ℤ}
    (hcop : IsCoprime u.det M) (hM : (2 : ℤ) ∣ M) {κ : ℂ} {e : ι → ℤ}
    (hr : ∀ a, ‖θ (matrix_linear_exists_lem 2 a)‖ = ‖κ‖ * ‖θ (matrix_linear_exists_lem 2 (u *ᵥ a + e))‖) : ‖κ‖ = 1 := by
  set U := u.map (Int.cast : ℤ → ZMod 2)
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod 2)) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom (ZMod 2)).mapMatrix u).det from rfl, ← this]
    exact zmod_prop_of_coprime_lem hcop (by exact_mod_cast hM)
  set g : (ι → ZMod 2) → ℝ := fun x => ‖θ (matrix_linear_exists_lem 2 fun i => ((x i).val : ℤ))‖
  have hg : ∀ a : ι → ℤ, g (fun i => (a i : ZMod 2)) = ‖θ (matrix_linear_exists_lem 2 a)‖ := fun a =>
    norm_eq_of_matrix_zmod_lem hθ _ _ fun i => by simp
  set f : (ι → ZMod 2) → (ι → ZMod 2) := fun x => U *ᵥ x + fun i => (e i : ZMod 2)
  have hf : Function.Bijective f := by
    refine Finite.injective_iff_bijective.1 fun x y hxy => inj_prop_of_matrix_lem U hU ?_
    simpa [f] using hxy
  have core_arithmetic_exists_lem_630 : ∀ x, g x = ‖κ‖ * g (f x) := by
    intro x
    have := hr fun i => ((x i).val : ℤ)
    rw [← hg (u *ᵥ _ + e)] at this
    convert this using 3
    funext i
    simp only [f, Pi.add_apply, Int.cast_add]
    rw [congrFun (schemes_curves_eq_of_matrix_lem_28 2 u _) i, zmod_eq_lem_872]
  have hsum : ∑ x, g x = ‖κ‖ * ∑ x, g x := by
    conv_lhs => rw [Finset.sum_congr rfl fun x _ => core_arithmetic_exists_lem_630 x]
    rw [← Finset.mul_sum, hf.sum_comp g]
  have hpos : 0 < ∑ x, g x := by
    obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
    refine Finset.sum_pos' (fun x _ => norm_nonneg _) ⟨fun i => (a i : ZMod 2), Finset.mem_univ _, ?_⟩
    rw [hg a]; exact norm_pos_iff.2 ha
  have : (‖κ‖ - 1) * ∑ x, g x = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

private lemma artin_galois_eq_of_matrix_lem_58 [Fintype ι] (E : Matrix ι ι ℤ) (M N : ℕ) (x y : ι → ℤ) :
    complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem M x) (matrix_linear_exists_lem N y) / 2) = complexAnalyticDef_42 (((x ⬝ᵥ E *ᵥ y : ℤ) : ℝ) / ((2 * M * N : ℕ) : ℝ)) := by
  rw [artin_galois_eq_of_matrix_lem_52]; push_cast; ring_nf

private lemma artin_galois_mem_lem_202 {G : Type*} [Group G] [Finite G] (S : Submonoid G) {x : G}
    (hx : x ∈ S) : x⁻¹ ∈ S := by
  have h1 := orderOf_pos x
  have : x⁻¹ = x ^ (orderOf x - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel h1, pow_orderOf_eq_one]
  rw [this]; exact S.pow_mem hx _

end Basic

section Group
variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ)
  (k K : IntermediateField ℚ ℂ) (N m : ℕ) (L : AddSubgroup (ι → ℤ)) (hΦ : ∀ a b, MatrixLinearNs1182 E θ N a b ∈ K)

private def ConvexMeasureFixedNs (σ : K ≃ₐ[ℚ] K) : Prop := ∀ x : K, (x : ℂ) ∈ k → σ x = x

private def CoreArithmeticNs3170 (γ : (K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) : Prop :=
  ConvexMeasureFixedNs k K γ.1 ∧ (∀ a ∈ L, ∃ a' ∈ L, γ.2 (zmodZmodDef N (m • a)) = zmodZmodDef N (m • a')) ∧
  ∀ a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : K), (∀ τ, ConvexMeasureFixedNs k K τ → ‖(τ c : ℂ)‖ = 1) ∧
    ∀ b, γ.1 ⟨_, hΦ a b⟩ = c * ⟨_, hΦ a' (γ.2 b)⟩

private def zmodDef_98 :
    Submonoid ((K ≃ₐ[ℚ] K) × ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))) where
  carrier := {γ | CoreArithmeticNs3170 E θ k K N m L hΦ γ}
  one_mem' := by
    refine ⟨fun x _ => rfl, fun a ha => ⟨a, ha, rfl⟩, fun a => ⟨a, 1, fun τ _ => by simp, fun b => ?_⟩⟩
    simp
  mul_mem' := by
    rintro ⟨σ₁, v₁⟩ ⟨σ₂, v₂⟩ ⟨hf₁, hL₁, hT₁⟩ ⟨hf₂, hL₂, hT₂⟩
    refine ⟨fun x hx => ?_, fun a ha => ?_, fun a => ?_⟩
    · simp only [Prod.fst_mul, AlgEquiv.mul_apply]
      rw [hf₂ x hx, hf₁ x hx]
    · obtain ⟨a₂, ha₂, e₂⟩ := hL₂ a ha
      obtain ⟨a₁, ha₁, e₁⟩ := hL₁ a₂ ha₂
      exact ⟨a₁, ha₁, by simp only [Prod.snd_mul, LinearEquiv.mul_apply]; rw [e₂, e₁]⟩
    · obtain ⟨a₂, c₂, hc₂, e₂⟩ := hT₂ a
      obtain ⟨a₁, c₁, hc₁, e₁⟩ := hT₁ a₂
      refine ⟨a₁, σ₁ c₂ * c₁, fun τ hτ => ?_, fun b => ?_⟩
      · have h_step_hyp_54162 : ConvexMeasureFixedNs k K (τ * σ₁) := fun x hx => by
          rw [AlgEquiv.mul_apply, hf₁ x hx, hτ x hx]
        rw [map_mul, IntermediateField.coe_mul, norm_mul, ← AlgEquiv.mul_apply, hc₂ _ h_step_hyp_54162, hc₁ _ hτ,
          one_mul]
      · simp only [Prod.fst_mul, Prod.snd_mul, AlgEquiv.mul_apply, LinearEquiv.mul_apply]
        rw [e₂, map_mul, e₁, mul_assoc]

omit [DecidableEq ι] in
private lemma zmod_eq_of_matrix_lem_10 (u : Matrix ι ι ℤ) (x : ι → ℤ) :
    zmodZmodDef N (u *ᵥ x) = u.map (Int.cast : ℤ → ZMod (2 * N ^ 2)) *ᵥ zmodZmodDef N x :=
  schemes_curves_eq_of_matrix_lem_28 _ u x

private lemma core_arithmetic_eventually_of_abs_lem (h0 : CoreArithmeticNs100) (h_step_hyp_34306 : MatrixStruct112) {J : Matrix ι ι ℝ} {η : ℝ} (hθ : CoreArithmeticNs1748 E J θ)
    (hD : CombinatoricsGraphNs12 k θ η) (hN : 0 < N) (matrix_linear_eq_of_mvpoly_poly_lem_12 : Even N) (h_le_hyp_14978 : k ≤ K) (hK : complexAnalyticDef_42 (1 / (2 * N ^ 2)) ∈ K)
    (hlift : ∀ σ : K ≃ₐ[ℚ] K, ∃ σ' : ℂ ≃+* ℂ, ∀ x : K, σ' x = σ x)
    (h_step_hyp_49662 : CoreArithmeticNs92 E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L)) (σ : K ≃ₐ[ℚ] K) (hσ : ConvexMeasureFixedNs k K σ) :
    ∃ v, CoreArithmeticNs3170 E θ k K N m L hΦ (σ, v) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 2 * n := by obtain ⟨n, hn⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12; exact ⟨n, by omega⟩
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have h_mem_hyp_3622 : ∀ x ∈ k, σ' x = x := fun x hx => by
    rw [hσ' ⟨x, h_le_hyp_14978 hx⟩, hσ ⟨x, h_le_hyp_14978 hx⟩ hx]
  obtain ⟨u, hcomp, h_log_le_hyp_706⟩ := h_step_hyp_49662 σ' h_mem_hyp_3622 N hN
  have hcop := (h0 ι E θ σ' u N hN).2 hθ.matrix_linear_eq_of_mvpoly_poly_lem_274.threeSiteGhzOrWittVar hcomp
  obtain ⟨⟨κ, e, hc1⟩, norm_le_lem_26⟩ := hcomp
  set U : Matrix ι ι (ZMod (2 * N ^ 2)) := u.map Int.cast
  have hU : IsUnit U.det := by
    have := RingHom.map_det (Int.castRingHom (ZMod (2 * N ^ 2))) u
    simp only [eq_intCast] at this
    rw [show U.det = ((Int.castRingHom _).mapMatrix u).det from rfl, ← this]
    exact zmod_prop_of_coprime_lem hcop (by push_cast; exact dvd_refl _)
  let v : (ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)) := AddEquiv.toIntLinearEquiv
    { toFun := (U *ᵥ ·), invFun := (U⁻¹ *ᵥ ·),
      left_inv := fun x => by simp [mulVec_mulVec, nonsing_inv_mul U hU],
      right_inv := fun x => by simp [mulVec_mulVec, mul_nonsing_inv U hU],
      map_add' := mulVec_add U }
  have core_arithmetic_eq_lem_15176 : ∀ b, v b = U *ᵥ b := fun _ => rfl
  have hh : ∀ a, θ (matrix_linear_exists_lem 2 a) = κ * complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem 2 e) (matrix_linear_exists_lem 2 (u *ᵥ a)) / 2) * θ (matrix_linear_exists_lem 2 (u *ᵥ a + e)) :=
    fun a => by rw [← artin_galois_eq_of_matrix_lem_104 hn hN hc1, h_mem_hyp_3622 _ (hD.mem a)]
  have hκ : ‖κ‖ = 1 := by
    refine norm_eq_of_matrix_det_lem hθ hD.ne hcop (M := 2 * (N : ℤ) ^ 2) (e := e) ⟨_, rfl⟩ fun a => ?_
    conv_lhs => rw [hh a]
    rw [norm_mul, norm_mul, exp_norm_eq_lem_42, mul_one]
  have h_dvd_hyp_98 : 2 * 2 * 2 ∣ 2 * N ^ 2 := ⟨n ^ 2, by rw [hn]; ring⟩
  have h4 : 2 * 2 * N ∣ 2 * N ^ 2 := ⟨n, by rw [hn]; ring⟩
  obtain ⟨a₀, ha₀⟩ := hD.ne
  obtain ⟨h_step_hyp_11688, h_step_hyp_2726⟩ : ∃ z, complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem 2 e) (matrix_linear_exists_lem 2 (u *ᵥ a₀)) / 2) = z := ⟨_, rfl⟩
  have hh₀ := hh a₀
  rw [h_step_hyp_2726] at hh₀
  have h_step_hyp_62874 : h_step_hyp_11688 = complexAnalyticDef_42 (((e ⬝ᵥ E *ᵥ (u *ᵥ a₀) : ℤ) : ℝ) / ((2 * 2 * 2 : ℕ) : ℝ)) := by
    rw [← h_step_hyp_2726, artin_galois_eq_of_matrix_lem_58]
  have h_norm_hyp_150 : h_step_hyp_11688 ∈ K := by rw [h_step_hyp_62874]; exact artin_galois_mem_lem_332 K hK hN _ _ h_dvd_hyp_98
  have coeff_ne_zero_of_val_lem : h_step_hyp_11688 * θ (matrix_linear_exists_lem 2 (u *ᵥ a₀ + e)) ≠ 0 := by
    intro h_deriv_hyp_28; apply ha₀; rw [hh₀, mul_assoc, h_deriv_hyp_28, mul_zero]
  have h_mem_hyp_1908 : κ ∈ K := by
    have : κ = θ (matrix_linear_exists_lem 2 a₀) * (h_step_hyp_11688 * θ (matrix_linear_exists_lem 2 (u *ᵥ a₀ + e)))⁻¹ := by
      rw [hh₀, mul_assoc κ, mul_inv_cancel_right₀ coeff_ne_zero_of_val_lem]
    rw [this]
    exact mul_mem (h_le_hyp_14978 (hD.mem a₀)) (inv_mem (mul_mem h_norm_hyp_150 (h_le_hyp_14978 (hD.mem _))))
  have h_step_hyp_33666 : ∀ τ : K ≃ₐ[ℚ] K, ConvexMeasureFixedNs k K τ → ‖(τ ⟨κ, h_mem_hyp_1908⟩ : ℂ)‖ = 1 := by
    intro τ hτ
    have hrel : (⟨θ (matrix_linear_exists_lem 2 a₀), h_le_hyp_14978 (hD.mem a₀)⟩ : K) =
        ⟨κ, h_mem_hyp_1908⟩ * (⟨h_step_hyp_11688, h_norm_hyp_150⟩ * ⟨θ (matrix_linear_exists_lem 2 (u *ᵥ a₀ + e)), h_le_hyp_14978 (hD.mem _)⟩) :=
      Subtype.ext (by simp only [IntermediateField.coe_mul]; rw [hh₀, mul_assoc])
    have := congrArg (fun x => ‖((τ x : K) : ℂ)‖) hrel
    simp only [map_mul, IntermediateField.coe_mul, norm_mul] at this
    rw [hτ ⟨θ (matrix_linear_exists_lem 2 a₀), _⟩ (hD.mem a₀), hτ ⟨θ (matrix_linear_exists_lem 2 (u *ᵥ a₀ + e)), _⟩ (hD.mem _),
      norm_eq_lem_174 K τ ⟨h_step_hyp_11688, h_norm_hyp_150⟩ 8 (by norm_num) _ h_step_hyp_62874] at this
    have h1 : ‖θ (matrix_linear_exists_lem 2 a₀)‖ = ‖θ (matrix_linear_exists_lem 2 (u *ᵥ a₀ + e))‖ := by
      conv_lhs => rw [hh a₀]
      rw [norm_mul, norm_mul, exp_norm_eq_lem_42, hκ]; ring
    have h2 : ‖θ (matrix_linear_exists_lem 2 (u *ᵥ a₀ + e))‖ ≠ 0 := by rw [← h1]; exact norm_ne_zero_iff.2 ha₀
    have h3 : (‖((τ ⟨κ, h_mem_hyp_1908⟩ : K) : ℂ)‖ - 1) * ‖θ (matrix_linear_exists_lem 2 (u *ᵥ a₀ + e))‖ = 0 := by
      linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd h h2
  refine ⟨v, hσ, fun a ha => ⟨u *ᵥ a, h_log_le_hyp_706 a ha, ?_⟩, fun a => ?_⟩
  · rw [core_arithmetic_eq_lem_15176, ← zmod_eq_of_matrix_lem_10, mulVec_smul]
  obtain ⟨x, hx⟩ : ∃ x : ι → ℤ, x = fun i => ((a i).val : ℤ) := ⟨_, rfl⟩
  have h_norm_lt_hyp_52 : complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem 2 e) (matrix_linear_exists_lem N (u *ᵥ x)) / 2) =
      complexAnalyticDef_42 (((e ⬝ᵥ E *ᵥ (u *ᵥ x) : ℤ) : ℝ) / ((2 * 2 * N : ℕ) : ℝ)) := artin_galois_eq_of_matrix_lem_58 _ _ _ _ _
  have h_step_hyp_2360 : complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem 2 e) (matrix_linear_exists_lem N (u *ᵥ x)) / 2) ∈ K := by
    rw [h_norm_lt_hyp_52]; exact artin_galois_mem_lem_332 K hK hN _ _ h4
  refine ⟨zmodZmodDef N (u *ᵥ x + (n : ℤ) • e), ⟨κ, h_mem_hyp_1908⟩ * ⟨_, h_step_hyp_2360⟩, fun τ hτ => ?_, fun b => ?_⟩
  · rw [map_mul, IntermediateField.coe_mul, norm_mul, h_step_hyp_33666 τ hτ,
      norm_eq_lem_174 K τ _ (2 * 2 * N) (by positivity) _ h_norm_lt_hyp_52, one_mul]
  obtain ⟨y, hy⟩ : ∃ y : ι → ℤ, y = fun i => ((b i).val : ℤ) := ⟨_, rfl⟩
  have hb : v b = zmodZmodDef N (u *ᵥ y) := by
    rw [core_arithmetic_eq_lem_15176, zmod_eq_of_matrix_lem_10, hy]; congr 1; exact (zmod_eq_lem_872 _ b).symm
  apply Subtype.ext
  simp only [IntermediateField.coe_mul]
  rw [← hσ', hb, (h_step_hyp_34306 ι E J θ hθ).1 N hN]
  have L1 : σ' (θ (matrix_linear_exists_lem N y + matrix_linear_exists_lem N x)) = κ * SchemesCurvesNs116 E (matrix_linear_exists_lem 2 e) θ (matrix_linear_exists_lem N (u *ᵥ y) + matrix_linear_exists_lem N (u *ᵥ x)) := by
    rw [← artin_galois_lt_lem_932, hc1, mulVec_add, artin_galois_lt_lem_932]
  have ArtinGaloisNs1956 : matrix_linear_exists_lem N (u *ᵥ x + (n : ℤ) • e) = matrix_linear_exists_lem N (u *ᵥ x) + matrix_linear_exists_lem 2 e := by rw [artin_galois_lt_lem_932, artin_galois_eq_lem_8738 hn hN]
  have hP : MatrixLinearNs1182 E θ N a b = complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N x) (matrix_linear_exists_lem N y) / 2) * θ (matrix_linear_exists_lem N y + matrix_linear_exists_lem N x) := by
    rw [hx, hy]; rfl
  change σ' (MatrixLinearNs1182 E θ N a b) = _
  rw [hP, map_mul, norm_le_lem_26, L1, ArtinGaloisNs1956]
  simp only [SchemesCurvesNs116, matrix_linear_eq_of_matrix_lem_854, matrix_linear_eq_of_matrix_lem_1306, add_div, tensor_liouville_eq_lem_242, add_assoc]
  ring

end Group

theorem IsComplexAnalyticEqPred190 : CoreArithmeticNs100 → MatrixStruct112 → MatrixZmodStruct := by
  intro h0 h_step_hyp_34306 ι _ _ E J θ k K _ η N m L hΦ hθ hD hN matrix_linear_eq_of_mvpoly_poly_lem_12 h_le_hyp_14978 hK hlift h_step_hyp_49662
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective _ DFunLike.coe_injective
  refine ⟨{ zmodDef_98 E θ k K N m L hΦ with inv_mem' := fun hx => artin_galois_mem_lem_202 _ hx },
    fun σ hσ => core_arithmetic_eventually_of_abs_lem E θ k K N m L hΦ h0 h_step_hyp_34306 hθ hD hN matrix_linear_eq_of_mvpoly_poly_lem_12 h_le_hyp_14978 hK hlift h_step_hyp_49662 σ hσ,
    fun γ hγ => ?_⟩
  obtain ⟨-, hL, hT⟩ := hγ
  refine ⟨hL, fun a => ?_⟩
  obtain ⟨a', c, hc, he⟩ := hT a
  exact ⟨a', c, by simpa using hc 1 fun _ _ => rfl, fun b => by rw [he b]; rfl⟩

end MatrixLinearNs790
