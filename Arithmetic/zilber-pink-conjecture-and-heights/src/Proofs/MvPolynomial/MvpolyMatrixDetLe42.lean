import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.MvPolynomial.MvpolyMatrixDet216
import Proofs.MvPolynomial.MvpolyMatrixDetDefs15
import Proofs.Matrix.MatrixDetComplexEq45
import Proofs.Matrix.MatrixDetComplex13
import Proofs.Matrix.MatrixDetRingHom14
import Proofs.MvPolynomial.MvpolyPolyMatrixEq41
import Proofs.Matrix.MatrixComplexFinsetEq9
import Proofs.Matrix.MatrixComplexContinuous3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B
open Matrix Complex aux_sym_6671 MvPolynomial
open aux_sym_9078 (aux_sym_3628 aux_sym_6119 aux_sym_5808 aux_sym_9136 aux_sym_472 AuxNs5727 aux_sym_4076 den aux_lem_18853 aux_lem_15994 aux_lem_5356)
open AuxNs383.AuxNs1785 (det_norm_eq_lem_4 aux_le_lem_3249 exp_le_lem_255 mvpoly_complex_mem_of_finset_lem_4)
open aux_sym_10278 (aux_sym_4578 aux_sym_8984)
open aux_sym_6671.aux_sym_10665 (aux_sym_364 aux_decl_156)
variable {g M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

theorem aux_decl_373 (l : AuxNs5727 g M 𝒯) : ∃ C₁ C₂ C₃ δ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < δ ∧ ∀ τ ∈ aux_sym_5808 g,
    1 ≤ C₁ * (‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det) ∧ ∃ t : ℝ, 0 ≤ t ∧ ‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det ≤ C₃ * (1 + t) ^ g ∧
      ∀ T ∈ 𝒯, ‖aux_sym_4076 M T τ‖ ≤ C₂ * Real.exp (-(δ * t)) * ‖aux_sym_9136 M τ‖ ^ 4 ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id l
  obtain ⟨B, aux_sym_9577, hB⟩ := aux_le_lem_3249 (g := g) aux_sym_9078.aux_lem_11003 hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  refine ⟨B / δ ^ 4, |D| / δ ^ 4 ^ g, |D| ^ 4 * B, δ, by positivity, by positivity, by positivity, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t
  replace r := (aux_sym_9078.aux_lem_18559 g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, aux_sym_8407, aux_sym_6691⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have e : ‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det = ‖aux_sym_9136 M (aux_sym_9078.aux_sym_47 γ.1 τ)‖ ^ 4 * ((aux_sym_9078.aux_sym_47 γ.1 τ).map im).det := by
    rw [← (det_norm_eq_lem_4 (AuxNs383.AuxStruct247.aux_sym_10528 aux_lem_18853) γ t).2.2, pow_mul ‖aux_sym_9136 M (aux_sym_9078.aux_sym_47 γ.1 τ)‖ 2 2, (aux_lem_5356 g M 𝒯 l).2.2.2.2.2.2.1 γ τ t]
    ring
  refine ⟨?_, _, t0, ?_, fun T hT => ?_⟩
  · rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
    exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans (le_mul_of_one_le_right (by positivity) aux_sym_8407)
  · rw [e, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) aux_sym_6691 r.1.2.det_pos.le (by positivity)
  · obtain ⟨π, ζ, z, tt, aux_sym_1403⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := aux_sym_1403 τ t
    have aux_sym_7014 : ∀ i, ‖aux_sym_9136 M (aux_sym_9078.aux_sym_47 γ.1 τ) (π i)‖ = ‖s‖ * ‖aux_sym_9136 M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have aux_sym_619 := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, aux_sym_7014, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at aux_sym_619
    have aux_sym_2634 : δ ≤ ‖s‖ * ‖aux_sym_9136 M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (aux_sym_7014 i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    rw [aux_sym_4076, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le aux_sym_2634 _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (aux_sym_619.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le)) (by positivity)
theorem norm_le_lem_292 (l : AuxNs5727 g M 𝒯) {T} (hT : T ∈ 𝒯) {k : ℕ} {P : MvPolynomial (aux_sym_6119 g M) ℂ} (h : P.IsHomogeneous k) :
    ∃ K : ℝ, ∀ τ ∈ aux_sym_5808 g, ‖eval (aux_sym_9136 M τ) ((∏ i ∈ T, X i) * P)‖ ^ 4 * (τ.map im).det ^ (4 ^ g + k) ≤ K := by
  obtain ⟨_, C₂, C₃, δ, -, p2, aux_sym_838, δ0, s⟩ := aux_decl_373 l
  obtain ⟨C, hC⟩ := ((aux_lem_5356 g M 𝒯 l).2.2.2.2.2.2.2 k P h).bdd
  obtain ⟨K, hK⟩ := exp_le_lem_255 δ0 (g * (4 ^ g + k))
  refine ⟨(C₂ * C) ^ 4 * C₃ ^ (4 ^ g + k) * K, fun τ u => ?_⟩
  obtain ⟨-, t, t0, a1, a2⟩ := s τ u
  have d := u.2.det_pos
  have e0 := Real.exp_pos (-(δ * t))
  have e1 : Real.exp (-(δ * t)) ^ 4 ≤ Real.exp (-(δ * t)) :=
    pow_le_of_le_one e0.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) four_ne_zero
  rw [map_mul, show eval (aux_sym_9136 M τ) (∏ i ∈ T, X i) = aux_sym_4076 M T τ by simp [aux_sym_4076], norm_mul]
  calc _ ≤ (C₂ * Real.exp (-(δ * t)) * ‖aux_sym_9136 M τ‖ ^ 4 ^ g * (C * ‖aux_sym_9136 M τ‖ ^ k)) ^ 4 * (τ.map im).det ^ (4 ^ g + k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (a2 T hT) (hC τ u) (norm_nonneg _) (by positivity)) 4) (by positivity)
    _ = (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) ^ 4 * (‖aux_sym_9136 M τ‖ ^ 4 * (τ.map im).det) ^ (4 ^ g + k)) := by
        generalize 4 ^ g = q
        ring
    _ ≤ (C₂ * C) ^ 4 * (Real.exp (-(δ * t)) * (C₃ * (1 + t) ^ g) ^ (4 ^ g + k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul e1 (pow_le_pow_left₀ (by positivity) a1 _) (by positivity) e0.le) (by positivity)
    _ ≤ _ := by
        rw [mul_pow C₃, ← pow_mul, mul_left_comm (Real.exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hK t t0) (by positivity)

variable {D : AuxStruct54} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {p b : ℕ} {𝒥 : aux_sym_3583 D.n ℝ → ℂ} (aux_sym_5344 : aux_sym_4578 D 1 τ p 1 𝒥) (m : ∀ y ∈ D.X, τ y ∈ aux_sym_5808 g)
theorem aux_sym_773 {y : aux_sym_3583 D.n ℝ} (u : y ∈ D.X) : y ∈ W.aux_sym_4831 D (W.aux_sym_1372 1) :=
  ⟨u, (congrArg (· *ᵥ y) (Matrix.map_one _ Rat.cast_zero Rat.cast_one)).trans (one_mulVec y)⟩
include aux_sym_5344 m
theorem det_norm_ne_zero_lem : ∃ C > 0, ∀ y ∈ D.X, 𝒥 y ≠ 0 ∧ ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = C * ((τ y).map im).det :=
  aux_sym_5344.aux_sym_2804.imp fun C h => ⟨h.1, fun y u =>
    have e := (h.2 y (aux_sym_773 u)).trans (congrArg _ (pow_one _))
    ⟨fun z => (mul_pos h.1 (m y u).2.det_pos).ne (by rw [← e, z]; simp), e⟩⟩
theorem of_complex_lem_382 {u : aux_sym_3628 g → ℂ} (h : aux_sym_9078.matrixComplexDerivDef_4 u) : D.aux_sym_8435 fun y => u (τ y) := by
  choose f a e using aux_sym_5344.aux_sym_5811.2
  choose φ c d using a
  have k : ∀ y ∈ D.X, (of fun i j => φ i j (D.co D.y₀ y)) = τ y := fun y v => Matrix.ext fun i j =>
    ((e i j y (aux_sym_773 v)).trans (d i j y v)).symm
  exact ⟨_, h.comp (differentiableOn_pi.2 fun i => differentiableOn_pi.2 (c i)) (Set.forall_mem_image.2 fun y v =>
    (congrArg (· ∈ aux_sym_5808 g) (k y v)).mpr (m y v)), fun y v => congrArg u (k y v).symm⟩
theorem eq_of_complex_lem_552 (l : AuxNs5727 g M 𝒯) (h3 : 3 ∣ M) (aux_sym_8738 : Even b) (aux_sym_9404 : aux_sym_8984 g M b) {γ δ} (v : δ ∈ aux_sym_472 g M) (t : aux_decl_789 τ γ δ) {y} (u : y ∈ D.X) {s : ℂ}
    (e : aux_sym_9136 M (aux_sym_9078.aux_sym_47 δ.1 (τ y)) = s • aux_sym_9136 M (τ y)) : s ^ (2 * b) * 𝒥 (aux_sym_47 γ y) ^ b = D.aux_sym_9256 (aux_sym_364 D γ) y ^ (p * b) * 𝒥 y ^ b := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  have d : ((3 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h3.mul_left 2)
  have c : aux_sym_10278.aux_sym_3395 γ * 1 = 1 * aux_sym_10278.aux_sym_3395 γ := (mul_one _).trans (one_mul _).symm
  rw [aux_sym_9404 δ s _ (m y u) v e, pow_mul, ← mul_pow (_ ^ p)]
  rcases bs.aux_sym_6874 δ v with h | h
  · rw [← aux_sym_5344.eqv γ t.1 δ (fun i j => d.trans (h i j)) c (fun y u => t.2 y u.1) y (aux_sym_773 u), pow_one, mul_pow, mul_comm]
  · have n : ∀ σ, den (-δ.1) σ = -den δ.1 σ := fun σ => by
      rw [den, den, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]; rfl
    rw [← aux_sym_5344.eqv γ t.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => d.trans ((h i j).neg_right.trans (dvd_of_eq (by
      simp only [Matrix.sub_apply, Matrix.neg_apply]; ring)))) c (fun y u => (t.2 y u.1).trans (by
        rw [aux_sym_9078.aux_sym_47, aux_sym_9078.aux_sym_47, n, inv_eq_right_inv ((neg_mul_neg _ _).trans (mul_nonsing_inv _
          ((((aux_lem_15994 g).2.1 δ).2 _ (m y u.1)).1.isUnit))), mul_neg, ← neg_mul, Matrix.map_neg _ Int.cast_neg, neg_add, ← neg_mul]
        exact congrArg₂ (fun A B => (A * _ + B) * _) (neg_neg _).symm (neg_neg _).symm)) y (aux_sym_773 u), pow_one, n, det_neg, mul_pow, mul_pow,
      pow_right_comm, aux_sym_8738.neg_one_pow, one_pow, one_mul, mul_comm]
omit aux_sym_5344 m

theorem aux_sym_1290 (lv : F.aux_sym_3085) {Λ} (h : aux_sym_2064 τ M Λ) : Λ ≤ D.aux_sym_5807 1 := fun γ u =>
  ((h.1 γ).1 u).elim fun _ v => AuxStruct23.aux_mem_lem_1826 lv (AuxStruct23.aux_decl_416 lv v.2.1)

theorem aux_sym_9767 (lv : F.aux_sym_3085) : auxDef_1810 := by
  rintro aux_sym_3798 D g _ c τ M 𝒯 Λ p b 𝒥 aux_sym_4565 l h3 la - aux_sym_3389 aux_sym_8738 aux_sym_9404 aux_sym_5344 ω _ ⟨𝒢, hG, rfl⟩
  have m := fun y u => (aux_sym_4565 y u).1.1
  obtain ⟨C, C0, hC⟩ := det_norm_ne_zero_lem aux_sym_5344 m
  obtain ⟨st, -, -, -, -, -, -, aux_sym_10778⟩ := aux_lem_5356 g M 𝒯 l
  have key : ∀ P ∈ 𝒢, ∀ T ∈ 𝒯, ∃ f, (∃ k ≤ p * b * (ω + 4 ^ g), AuxNs2025 D.L D.y₀ Λ k f) ∧
      {x ∈ D.X | eval (aux_sym_9136 M (τ x)) ((∏ i ∈ T, X i) * P) = 0} = aux_sym_3459 D f := fun P hP T hT => by
    obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := (hG P hP).1
    obtain ⟨K, hK⟩ := norm_le_lem_292 l hT aux_sym_5555
    have a := aux_sym_10778 _ _ ((mvpoly_complex_mem_of_finset_lem_4 l hT).mul aux_sym_5555)
    refine ((aux_sym_3798 D Λ (aux_sym_1290 lv la) (p * b * (4 ^ g + k)) _).2 ?_).imp fun f h => ⟨⟨_, Nat.mul_le_mul_left _ (by omega), h.1⟩, h.2⟩
    generalize (∏ i ∈ T, X i) * P = Q, 4 ^ g + k = n at a hK ⊢
    refine ⟨fun x => eval (aux_sym_9136 M (τ x)) Q ^ (2 * b) * 𝒥 x ^ (b * n), (AuxStruct23.aux_sym_5811 D).mul_mem ((AuxStruct23.aux_sym_5811 D).pow_mem (of_complex_lem_382 aux_sym_5344 m a.aux_sym_5811) _)
      ((AuxStruct23.aux_sym_5811 D).pow_mem aux_sym_5344.aux_sym_5811.1 _), fun γ v y u => ?_, ⟨(C ^ n * K) ^ b, fun y u => ?_⟩, Set.ext fun y => and_congr_right fun u => by
        simp only [mul_eq_zero, pow_ne_zero _ (hC y u).1, or_false, pow_eq_zero_iff (mul_ne_zero two_ne_zero aux_sym_3389.ne')]⟩
    · obtain ⟨δ, w, t⟩ := (la.1 γ).1 v
      obtain ⟨s, -, e⟩ := (st δ).1 w _ (m y u)
      have e1 := a.inv _ (m y u) _ (m _ (AuxStruct23.aux_sym_9938 lv t.1 u)) s ((congrArg (aux_sym_9136 M) (t.2 y u)).trans e)
      have e2 := congrArg (· ^ n) (eq_of_complex_lem_552 aux_sym_5344 m l h3 aux_sym_8738 aux_sym_9404 w t u e)
      beta_reduce at e1 e2 ⊢
      rw [e1]
      linear_combination eval (aux_sym_9136 M (τ y)) Q ^ (2 * b) * e2
    · have d := (m y u).2.det_pos
      refine le_of_eq_of_le (b := (C ^ n * (‖eval (aux_sym_9136 M (τ y)) Q‖ ^ 4 * ((τ y).map im).det ^ n)) ^ b) ?_
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (m y u)) (by positivity)) _)
      rw [mul_left_comm, ← mul_pow C, ← (hC y u).2, norm_mul, norm_pow, norm_pow]
      ring
  choose! f f1 f2 using key
  refine ⟨Set.image2 f 𝒢 𝒯, Set.forall_mem_image2.2 f1, Set.ext fun y => and_congr_right fun u => Iff.trans ?_ Set.forall_mem_image2.symm⟩
  refine (and_iff_right (m y u)).trans (forall₂_congr fun P hP => ⟨fun e T hT => ((f2 P hP T hT).le ⟨u, by
    rw [map_mul, e, mul_zero]⟩).2, fun e => ?_⟩)
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  obtain ⟨T, hT, n⟩ := bs.aux_sym_4076 _ (m y u)
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans ((f2 P hP T hT).ge ⟨u, e T hT⟩).2)).resolve_left (by simpa only [map_prod, eval_X] using n)

theorem aux_sym_3797 (lv : F.aux_sym_3085) (fr : AuxStruct23.auxDef_9268) (aux_sym_8060 : aux_sym_2281.auxDef_2992) (aux_sym_7649 : aux_sym_2281.auxDef_12162) : auxDef_6073 := by
  intro aux_sym_3798 D g _ c τ M 𝒯 Λ p b 𝒥 aux_sym_4565 l h3 la p0 aux_sym_3389 aux_sym_8738 aux_sym_9404 aux_sym_5344 k f₀ hf
  have m := fun y u => (aux_sym_4565 y u).1.1
  obtain ⟨C, C0, hC⟩ := det_norm_ne_zero_lem aux_sym_5344 m
  obtain ⟨f, f1, f2, ⟨C₀, aux_sym_2616⟩, aux_sym_9157⟩ := (aux_sym_3798 D Λ (aux_sym_1290 lv la) k _).1 ⟨f₀, hf, rfl⟩
  obtain ⟨φ, a1, a2⟩ : D.aux_sym_8435 fun x => f x ^ (p * b) / 𝒥 x ^ (b * k) := (AuxStruct23.aux_sym_5811 D).mul_mem ((AuxStruct23.aux_sym_5811 D).pow_mem f1 _)
    (AuxStruct23.aux_lem_14905 ((AuxStruct23.aux_sym_5811 D).pow_mem aux_sym_5344.aux_sym_5811.1 _) fun y u => pow_ne_zero _ (hC y u).1)
  obtain ⟨B₀, T, d, _, -, aux_sym_5420, -, h⟩ := fr D
  obtain ⟨B, _, _, aux_sym_8407, -, -, aux_sym_6691⟩ := aux_sym_7649 _ _ _ _ _ c D.mem
  have e := fun y u => (h y u).2.2.2.2.2 _ (aux_sym_6691 _ _ (aux_sym_4565 y u)).1
  have e1 : ∀ y ∈ D.X, φ (T (B (τ y))) = f y ^ (p * b) / 𝒥 y ^ (b * k) := fun y u => (congrArg φ (e y u).1).trans (a2 y u).symm
  have on : ∀ σ ∈ aux_sym_9078.aux_sym_108 c.aux_sym_260, ∃ y ∈ D.X, τ y = σ := fun σ u => (aux_sym_8060 _ _ _ _ _ c D.mem σ u).imp fun y v =>
    ⟨v.1, (aux_lem_18853 g).2.1 (m y v.1) u.1 ((aux_sym_4565 y v.1).2.trans v.2.2.symm)⟩
  refine ⟨fun σ => φ (T (B σ)), ⟨a1.comp (f := fun σ => T (B (of σ))) (fun σ u => ?_) fun σ u => ?_, fun σ u σ' u' s hs => ?_, ?_⟩,
    fun y u => ?_⟩
  · obtain ⟨y, v, w⟩ := on _ u
    exact ((aux_sym_5420 _).2 (w ▸ (e y v).2.elim fun _ z => z.2.2.trans_ne z.1)).differentiableAt.comp_differentiableWithinAt σ
      (differentiableOn_pi.2 (fun i => differentiableOn_pi.2 (aux_sym_8407 i)) σ u)
  · obtain ⟨y, v, w⟩ := on _ u
    exact ⟨y, v, (e y v).1.symm.trans (congrArg (fun σ => T (B σ)) w)⟩
  · obtain ⟨y, v, rfl⟩ := on _ u
    obtain ⟨y', v', rfl⟩ := on _ u'
    obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := id l
    obtain ⟨δ, w, x⟩ := bs.sep _ u.1 _ u'.1 ⟨s, fun z => (aux_lem_5356 g M 𝒯 l).2.2.2.1 _ u'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, t⟩ := la.2 δ w y v y' v' x
    have v1 := AuxStruct23.aux_sym_9938 lv t.1 v
    have e2 := congrArg (· ^ k) (eq_of_complex_lem_552 aux_sym_5344 m l h3 aux_sym_8738 aux_sym_9404 w t v (x ▸ hs))
    beta_reduce at e2 ⊢
    rw [x, ← t.2 y v, e1 _ v1, e1 y v, f2 γ ((la.1 γ).2 ⟨δ, w, t⟩) y v, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero _ (hC _ v1).1) (pow_ne_zero _ (hC y v).1)]
    linear_combination (-f y ^ (p * b)) * e2
  · obtain ⟨C₁, _, _, _, p1, -, -, -, s⟩ := aux_decl_373 l
    refine ⟨√(|C₀| ^ (p * b) * (C₁ / C) ^ (b * k)), fun σ u => ?_⟩
    obtain ⟨y, v, rfl⟩ := on _ u
    have aux_sym_6713 : 0 ≤ aux_decl_156 D y := norm_nonneg _
    have n0 := norm_pos_iff.2 (hC y v).1
    beta_reduce
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by positivity), e1 y v, mul_assoc (_ ^ _)]
    refine (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (s _ u.1).1 (n := b * k))).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((aux_sym_2616 y v).trans (le_abs_self _)) _) (by positivity)))
    rw [show ((τ y).map im).det = ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p / C from eq_div_of_mul_eq C0.ne' ((mul_comm _ _).trans (hC y v).2.symm),
      norm_div, norm_pow, norm_pow, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    ring
  · beta_reduce
    rw [e1 y u, aux_sym_9157, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (hC y u).1), pow_eq_zero_iff (mul_pos p0 aux_sym_3389).ne']
    exact (and_iff_right u).symm
end aux_sym_4729.B
