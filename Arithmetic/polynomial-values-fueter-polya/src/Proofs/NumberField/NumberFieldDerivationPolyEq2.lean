module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation64
public import Proofs.NumberField.NumberFieldPolyFinrank15

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

namespace AuxNs684

section h_step_22373
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem eq_of_poly_lem_293 (p : F[X]) : aux_decl_498 (C p) = C (derivative p) := by
  ext1 i; rw [coeff_eq_of_poly_lem_24, coeff_C, coeff_C]; split_ifs <;> simp

theorem eq_of_poly_lem_66 (n : ℕ) (a : F[X]) : aux_decl_498 (monomial n a) = monomial n (derivative a) := by
  ext1 i; rw [coeff_eq_of_poly_lem_24, coeff_monomial, coeff_monomial]; split_ifs <;> simp

def polyDef_63 (B R : F[X]) (E : F[X][X]) (m : ℕ) (A : F[X][X]) : F[X][X] :=
  aux_decl_498 A * (C B * C R) + derivative A * (E * C B) -
    A * (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))

def polyDef_70 (B R : F[X]) (E A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | m + 1 => polyDef_63 B R E m (polyDef_70 B R E A m)

variable {t y : K} {D : Derivation F K K}

theorem aux_sym_93 (hD : D t = 1) (p : F[X]) : D (aeval t p) = aeval t (derivative p) := by
  rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]

theorem poly_alg_hom_lem_4 (hD : D t = 1) (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) = (aux_decl_498 A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, eq_of_poly_lem_29, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [eq_of_poly_lem_66, derivative_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, map_natCast,
      aux_sym_93 hD, nsmul_eq_mul]
    ring

theorem poly_lem_134 (B R : F[X]) (m : ℕ) :
    B * R * derivative (B ^ (m + 1) * R ^ m) =
      (((m : F[X]) + 1) * (derivative B * R) + m * (B * derivative R)) * (B ^ (m + 1) * R ^ m) := by
  rcases m with _ | m
  · simp; ring
  · simp only [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring

theorem poly_alg_hom_eq_lem_41 (hD : D t = 1) {B R : F[X]} {E A : F[X][X]} {f : K}
    (hR : aeval t R * D y = E.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)
    (hf : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) (m : ℕ) :
    aeval t (B ^ (m + 1) * R ^ m) * D^[m] f = (polyDef_70 B R E A m).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  induction m with
  | zero => simpa [polyDef_70] using hf
  | succ m ih =>
    have h2 := congrArg D ih
    rw [Derivation.leibniz, poly_alg_hom_lem_4 hD, aux_sym_93 hD, smul_eq_mul, smul_eq_mul] at h2
    have h4 := congrArg (aeval t) (poly_lem_134 B R m)
    simp only [map_mul, map_add, map_natCast, map_one] at h4
    rw [Function.iterate_succ_apply', polyDef_70, polyDef_63]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_natCast, eval₂_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h2 ih hR ⊢
    simp only [map_mul, map_pow] at h2 ih h4 ⊢
    linear_combination (aeval t B * aeval t R) * h2 + (aeval t B * eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y (derivative (polyDef_70 B R E A m))) * hR -
      (D^[m] f) * h4 - (((m : K) + 1) * (aeval t (derivative B) * aeval t R) + m * (aeval t B * aeval t (derivative R))) * ih
end h_step_22373

section Step
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]


theorem aux_lem_9464 {B R : F[X]} {E A : F[X][X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : AuxNs2775 z 1 (C B)) (hR : AuxNs2775 z 1 (C R)) (hE : AuxNs2775 z 1 E)
    (h_step_10505 : auxDef_682 (C B) s) (aux_sym_2682 : auxDef_682 (C R) s) (aux_sym_6275 : auxDef_682 E s)
    (hA : AuxNs2775 x N A) (dA : auxDef_682 A d) :
    auxDef_682 (polyDef_63 B R E m A) (d + (s + s)) ∧
    AuxNs2775 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (polyDef_63 B R E m A) := by
  set L := d + (s + s) + 1 with hL
  have h_step_28295 : auxDef_682 (C (derivative B)) s := by rw [← eq_of_poly_lem_293]; exact of_poly_lem_157 h_step_10505
  have h_step_55361 : auxDef_682 (C (derivative R)) s := by rw [← eq_of_poly_lem_293]; exact of_poly_lem_157 aux_sym_2682
  have hB' : AuxNs2775 z (s * 1) (C (derivative B)) := by rw [← eq_of_poly_lem_293]; exact hB.aux_decl_498 h_step_10505
  have hR' : AuxNs2775 z (s * 1) (C (derivative R)) := by rw [← eq_of_poly_lem_293]; exact hR.aux_decl_498 aux_sym_2682
  have aux_sym_1133 : auxDef_682 (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))
      (0 + (s + s)) := by
    rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
    exact of_poly_lem_156 (of_poly_lem_39 (poly_lem_42 _) (of_poly_lem_39 h_step_28295 aux_sym_2682))
      (of_poly_lem_39 (poly_lem_42 _) (of_poly_lem_39 h_step_10505 h_step_55361))
  refine ⟨?_, ?_⟩
  · unfold polyDef_63
    refine of_poly_lem_120 (of_poly_lem_156 (of_poly_lem_39 (of_poly_lem_157 dA) (of_poly_lem_39 h_step_10505 aux_sym_2682))
      (of_poly_lem_39 (of_poly_lem_44 dA) (of_poly_lem_39 aux_sym_6275 h_step_10505))) (of_poly_lem_206 (of_poly_lem_39 dA aux_sym_1133) (by omega))
  · have t1 := (hA.aux_decl_498 dA).mul (hB.mul hR h_step_10505 aux_sym_2682) (of_poly_lem_157 dA) (of_poly_lem_39 h_step_10505 aux_sym_2682)
    have t2 := (hA.aux_lem_224 dA).mul (hE.mul hB aux_sym_6275 h_step_10505) (of_poly_lem_44 dA) (of_poly_lem_39 aux_sym_6275 h_step_10505)
    have hM : AuxNs2775 (fun p : κ × κ => z p.1 * z p.2) ((2 * m + 1) * L ^ 3)
        (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R))) := by
      rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
      refine (((hB'.mul hR h_step_28295 aux_sym_2682).aux_lem_143 (m + 1)).add ((hB.mul hR' h_step_10505 h_step_55361).aux_lem_143 m)).mono ?_
      calc (m + 1) * ((s + s + 1) * ((s + s + 1) * (s * 1 * 1))) + m * ((s + s + 1) * ((s + s + 1) * (1 * (s * 1))))
          ≤ (m + 1) * (L * (L * L)) + m * (L * (L * L)) := by gcongr <;> omega
        _ = (2 * m + 1) * L ^ 3 := by ring
    have aux_sym_9222 := hA.mul hM dA aux_sym_1133
    unfold polyDef_63
    refine ((t1.add t2).aux_sym_60 aux_sym_9222).mono ?_
    calc (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (0 + (s + s)) + 1) * ((d + (0 + (s + s)) + 1) * (N * ((2 * m + 1) * L ^ 3)))
        ≤ L * (L * (L * N * (L * (L * 1)))) + L * (L * (L * N * (L * (L * 1)))) +
          L * (L * (N * ((2 * m + 1) * L ^ 3))) := by gcongr <;> omega
      _ = (2 * m + 3) * L ^ 5 * N := by ring
end Step

section Iterate
variable {F : Type} [Field F] [NumberField F]
open Height

def auxDef_7336 (g s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * auxDef_7336 g s m

omit [NumberField F] in
theorem of_poly_lem_219 {ι κ : Type} [Fintype ι] [Fintype κ] {B R : F[X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : AuxNs2775 z 1 (C B)) (hR : AuxNs2775 z 1 (C R)) (h_step_10505 : auxDef_682 (C B) s) (aux_sym_2682 : auxDef_682 (C R) s)
    (hQ : AuxNs2775 x N (C (B ^ (m + 1) * R ^ m))) (aux_sym_10281 : auxDef_682 (C (B ^ (m + 1) * R ^ m)) d) :
    auxDef_682 (C (B ^ (m + 1 + 1) * R ^ (m + 1))) (d + (s + s)) ∧
    AuxNs2775 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (C (B ^ (m + 1 + 1) * R ^ (m + 1))) := by
  have e : C (B ^ (m + 1 + 1) * R ^ (m + 1)) = C (B ^ (m + 1) * R ^ m) * (C B * C R) := by
    rw [← map_mul, ← map_mul]; ring_nf
  rw [e]
  refine ⟨of_poly_lem_39 aux_sym_10281 (of_poly_lem_39 h_step_10505 aux_sym_2682), (hQ.mul (hB.mul hR h_step_10505 aux_sym_2682) aux_sym_10281 (of_poly_lem_39 h_step_10505 aux_sym_2682)).mono ?_⟩
  set L := d + (s + s) + 1 with hL
  have aux_sym_9303 : 1 ≤ L := by omega
  calc L * (L * (N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) ≤ L * (L * (N * (L * (L * (1 * 1))))) := by
        gcongr <;> omega
    _ = L ^ 4 * N := by ring
    _ ≤ L ^ 5 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right aux_sym_9303 (by norm_num))
    _ ≤ (2 * m + 3) * L ^ 5 * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem aux_lem_18750 {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] {B R : F[X]} {E A : F[X][X]} {g s : ℕ}
    {x₀ : ι₀ → F} {z : κ → F} (hB : AuxNs2775 z 1 (C B)) (hR : AuxNs2775 z 1 (C R)) (hE : AuxNs2775 z 1 E)
    (h_step_10505 : auxDef_682 (C B) s) (aux_sym_2682 : auxDef_682 (C R) s) (aux_sym_6275 : auxDef_682 E s) (hA : AuxNs2775 x₀ 1 A) (dA : auxDef_682 A g)
    (hB₀ : AuxNs2775 x₀ 1 (C B)) (h_step_53835 : auxDef_682 (C B) g) (hx₀ : ∃ k, x₀ k = 1) (hz : ∃ k, z k = 1) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F),
      Fintype.card ι = Fintype.card ι₀ * (Fintype.card κ * Fintype.card κ) ^ m ∧
      logHeight x = logHeight x₀ + m * (2 * logHeight z) ∧ (∃ k, x k = 1) ∧
      auxDef_682 (polyDef_70 B R E A m) (g + m * (s + s)) ∧ AuxNs2775 x (auxDef_7336 g s m) (polyDef_70 B R E A m) ∧
      auxDef_682 (C (B ^ (m + 1) * R ^ m)) (g + m * (s + s)) ∧
      AuxNs2775 x (auxDef_7336 g s m) (C (B ^ (m + 1) * R ^ m)) := by
  induction m with
  | zero => exact ⟨ι₀, inferInstance, x₀, by simp, by simp, hx₀, by simpa [polyDef_70] using dA,
      by simpa [polyDef_70, auxDef_7336] using hA, by simpa using h_step_53835, by simpa [auxDef_7336] using hB₀⟩
  | succ m ih =>
    obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_step_19913, h_step_5902, aux_sym_10281, hQ⟩ := ih
    obtain ⟨aux_sym_8706, h_step_49685⟩ := hz
    have st := aux_lem_9464 (m := m) hB hR hE h_step_10505 aux_sym_2682 aux_sym_6275 h_step_5902 h_step_19913
    have sq := of_poly_lem_219 hB hR h_step_10505 aux_sym_2682 hQ aux_sym_10281
    refine ⟨ι × (κ × κ), inferInstance, fun p => x p.1 * (z p.2.1 * z p.2.2), ?_, ?_,
      ⟨(k, (aux_sym_8706, aux_sym_8706)), by simp [hk, h_step_49685]⟩, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, hcard, pow_succ]; ring
    · have hx0 : x ≠ 0 := fun h => by simp [h] at hk
      have h_step_18726 : z ≠ 0 := fun h => by simp [h] at h_step_49685
      have hw0 : (fun q : κ × κ => z q.1 * z q.2) ≠ 0 := fun h => by
        have := congrFun h (aux_sym_8706, aux_sym_8706); simp [h_step_49685] at this
      rw [logHeight_fun_mul_eq hx0 hw0, logHeight_fun_mul_eq h_step_18726 h_step_18726, hh]; push_cast; ring
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact st.1
    · simpa [polyDef_70, auxDef_7336, show g + m * (s + s) + (s + s) + 1 = g + m * (s + s) + (s + s) + 1 from rfl,
        mul_assoc] using st.2
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact sq.1
    · simpa [auxDef_7336, mul_assoc] using sq.2
end Iterate
theorem aux_le_lem_3647 (g s : ℕ) (m : ℕ) : auxDef_7336 g s m ≤ (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
  induction m with
  | zero => simp [auxDef_7336]
  | succ m ih =>
    simp only [auxDef_7336]
    have hf : (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by
      calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ (3 * (m + 2)) * ((m + 2) * (g + 2 * s + 1)) ^ 5 := by
            gcongr
            · omega
            · nlinarith
        _ = 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by ring
    have hm : (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
      gcongr; omega
    calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * auxDef_7336 g s m
        ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) * (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m :=
          Nat.mul_le_mul hf (ih.trans hm)
      _ = _ := by ring

theorem aux_le_lem_6064 (g s : ℕ) : ∀ m, 1 ≤ auxDef_7336 g s m
  | 0 => le_rfl
  | m + 1 => by
    simp only [auxDef_7336]; have := aux_le_lem_6064 g s m
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end AuxNs684

open AuxNs684

def aux_sym_9263 (g c : ℕ) : ℕ := 100 * (g + c + 1) ^ 5

private lemma aux_eq_zero_lem_431 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma coeff_le_lem_25 {F : Type} [Field F] [NumberField F] (p : F[X]) {b : ℝ} (h0 : 0 ≤ b)
    (hp : ∀ j, ht (p.coeff j) ≤ b) (i j : ℕ) : ht (((C p).coeff i).coeff j) ≤ b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [coeff_C_zero]; exact hp j
  · rw [coeff_C_of_ne_zero hi]; simpa [aux_eq_zero_lem_431] using h0

private lemma aux_sym_2988 (g c m : ℕ) : g + m * ((g + c) + (g + c)) ≤ aux_sym_9263 g c * (m + 1) := by
  unfold aux_sym_9263
  have h : g + c + 1 ≤ (g + c + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  nlinarith [Nat.mul_le_mul_right (m + 1) h]

private lemma aux_le_lem_4588 {aux_sym_4890 H L m c1 c2 aux_sym_10146 : ℝ} (hS1 : 1 ≤ aux_sym_4890) (hH : 0 ≤ H) (h_step_14704 : 0 ≤ L) (hm0 : 0 ≤ m)
    (h1 : c1 ≤ 3 * aux_sym_4890 ^ 2 + m * (16 * aux_sym_4890 ^ 4)) (h2 : c2 ≤ m * (3 + 6 * L + 15 * aux_sym_4890))
    (h3 : aux_sym_10146 ≤ 2 * aux_sym_4890 ^ 2 * H + m * (6 * aux_sym_4890 ^ 3 * (1 + H))) :
    c1 + c2 + aux_sym_10146 ≤ 100 * aux_sym_4890 ^ 5 * (m + 1) * (1 + H + L) := by
  have p2 : aux_sym_4890 ^ 2 ≤ aux_sym_4890 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_838 : aux_sym_4890 ^ 3 ≤ aux_sym_4890 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have aux_sym_2364 : aux_sym_4890 ^ 4 ≤ aux_sym_4890 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p1 : aux_sym_4890 ≤ aux_sym_4890 ^ 5 := by simpa using pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 5)
  have p0 : 1 ≤ aux_sym_4890 ^ 5 := one_le_pow₀ hS1
  have aux_sym_1323 : m * aux_sym_4890 ^ 4 ≤ m * aux_sym_4890 ^ 5 := mul_le_mul_of_nonneg_left aux_sym_2364 hm0
  have aux_sym_1492 : m * aux_sym_4890 ≤ m * aux_sym_4890 ^ 5 := mul_le_mul_of_nonneg_left p1 hm0
  have aux_sym_4257 : m * aux_sym_4890 ^ 3 ≤ m * aux_sym_4890 ^ 5 := mul_le_mul_of_nonneg_left aux_sym_838 hm0
  have aux_sym_9620 : m * 1 ≤ m * aux_sym_4890 ^ 5 := mul_le_mul_of_nonneg_left p0 hm0
  have aux_sym_4065 : (m * L) * 1 ≤ (m * L) * aux_sym_4890 ^ 5 := mul_le_mul_of_nonneg_left p0 (mul_nonneg hm0 h_step_14704)
  have aux_sym_3922 : aux_sym_4890 ^ 2 * H ≤ aux_sym_4890 ^ 5 * H := mul_le_mul_of_nonneg_right p2 hH
  have h_step_35026 : (m * H) * aux_sym_4890 ^ 3 ≤ (m * H) * aux_sym_4890 ^ 5 := mul_le_mul_of_nonneg_left aux_sym_838 (mul_nonneg hm0 hH)
  have r1 : 0 ≤ aux_sym_4890 ^ 5 * L := by positivity
  have r2 : 0 ≤ m * H * aux_sym_4890 ^ 5 := by positivity
  have aux_sym_1252 : 0 ≤ aux_sym_4890 ^ 5 * H := by positivity
  have aux_sym_8663 : 0 ≤ m * aux_sym_4890 ^ 5 := by positivity
  have aux_sym_1726 : 0 ≤ m * L * aux_sym_4890 ^ 5 := by positivity
  have aux_sym_9842 : 0 ≤ aux_sym_4890 ^ 5 := by positivity
  linarith

theorem log_of_number_field_derivation_lem {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {D : Derivation F K K} (hD : D t = 1) {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hf : aux_sym_96 F t y g H f)
    (hy : aux_sym_96 F t y c (c * (1 + H)) (D y)) (m : ℕ) :
    aux_sym_96 F t y (aux_sym_9263 g c * (m + 1)) (aux_sym_9263 g c * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f) := by
  classical
  obtain ⟨A, B, hB0, dA, h_step_10505, h_step_17840, h_step_4549, hfe⟩ := hf
  obtain ⟨E, R, h_step_12408, aux_sym_6275, aux_sym_2682, h_step_29080, hRh, h_step_25185⟩ := hy
  set s := g + c with hs
  have h_step_55253 : auxDef_682 (C B) g := of_poly_lem_10 h_step_10505
  have h_step_19973 : ∀ k, auxDef_682 (![A, C B] k) g := by intro k; fin_cases k <;> simpa
  have h_step_43703 : ∀ k, auxDef_682 (![E, C B, C R] k) s := by
    intro k; fin_cases k
    · exact of_poly_lem_206 aux_sym_6275 (by omega)
    · exact of_poly_lem_206 h_step_55253 (by omega)
    · exact of_poly_lem_206 (of_poly_lem_10 aux_sym_2682) (by omega)
  have hA := of_poly_lem_123 ![A, C B] h_step_19973 0
  have hB₀ := of_poly_lem_123 ![A, C B] h_step_19973 1
  have hE := of_poly_lem_123 ![E, C B, C R] h_step_43703 0
  have hB := of_poly_lem_123 ![E, C B, C R] h_step_43703 1
  have hR := of_poly_lem_123 ![E, C B, C R] h_step_43703 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA hB₀ hE hB hR
  obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_step_19913, h_step_5902, aux_sym_10281, hQ⟩ := aux_lem_18750 hB hR hE (h_step_43703 1) (h_step_43703 2) (h_step_43703 0) hA dA
    hB₀ h_step_55253 ⟨none, rfl⟩ ⟨none, rfl⟩ m
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set aux_sym_4890 : ℝ := (s : ℝ) + 1 with h_step_34500
  have hS1 : 1 ≤ aux_sym_4890 := by simp [h_step_34500]
  set L := Real.log ((m : ℝ) + 1) with h_step_47527
  have h_step_14704 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : (g : ℝ) + 1 ≤ aux_sym_4890 := by simp [h_step_34500, hs]
  have hc : (c : ℝ) + 1 ≤ aux_sym_4890 := by simp [h_step_34500, hs]
  have hc1 : Real.log (Fintype.card ι) ≤ 3 * aux_sym_4890 ^ 2 + m * (16 * aux_sym_4890 ^ 4) := by
    rw [hcard]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (0 : ℝ) < 2 * ((g + 1) * (g + 1)) + 1 := by positivity
    have h2 : (0 : ℝ) < (3 * ((s + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) := by positivity
    rw [Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow]
    have e1 := Real.log_le_self h1.le
    have e2 := Real.log_le_self h2.le
    have aux_sym_7858 : 2 * (((g : ℝ) + 1) * (g + 1)) + 1 ≤ 3 * aux_sym_4890 ^ 2 := by nlinarith
    have aux_sym_755 : (3 * (((s : ℝ) + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) ≤ 16 * aux_sym_4890 ^ 4 := by
      rw [← h_step_34500]; nlinarith [pow_le_pow_left₀ zero_le_one hS1 2]
    nlinarith
  have aux_sym_514 : Real.log (auxDef_7336 g s m) ≤ m * (3 + 6 * L + 15 * aux_sym_4890) := by
    have hb := aux_le_lem_3647 g s m
    have hb1 := aux_le_lem_6064 g s m
    have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5 := by positivity
    calc Real.log (auxDef_7336 g s m) ≤ Real.log ((3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5) ^ m) := by
          apply Real.log_le_log (by exact_mod_cast hb1)
          exact_mod_cast hb
      _ = m * (Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1)) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ m * (3 + 6 * L + 15 * aux_sym_4890) := by
          have e1 : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans le_rfl
          have e2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (g : ℝ) + 2 * s + 1)
          have aux_sym_7858 : (g : ℝ) + 2 * s + 1 ≤ 3 * aux_sym_4890 := by simp [h_step_34500, hs]; nlinarith
          have : Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1) ≤ 3 + 6 * L + 15 * aux_sym_4890 := by linarith
          exact mul_le_mul_of_nonneg_left this hm0
  have h_step_15124 : ∀ k i j, ht (((![E, C B, C R] k).coeff i).coeff j) ≤ (c + 1) * (1 + H) := by
    intro k i j
    have h_step_39626 : (c : ℝ) * (1 + H) ≤ (c + 1) * (1 + H) := by nlinarith
    have h_step_47210 : H ≤ (c + 1) * (1 + H) := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have h0 : (0 : ℝ) ≤ (c + 1) * (1 + H) := by positivity
    fin_cases k
    · exact (h_step_29080 i j).trans h_step_39626
    · exact coeff_le_lem_25 B h0 (fun j => (h_step_4549 j).trans h_step_47210) i j
    · exact coeff_le_lem_25 R h0 (fun j => (hRh j).trans h_step_39626) i j
  have hx0 : ∀ k i j, ht (((![A, C B] k).coeff i).coeff j) ≤ H := by
    intro k i j
    fin_cases k
    · exact h_step_17840 i j
    · exact coeff_le_lem_25 B hH h_step_4549 i j
  have hc3 : Height.logHeight x / finrank ℚ F ≤ 2 * aux_sym_4890 ^ 2 * H + m * (6 * aux_sym_4890 ^ 3 * (1 + H)) := by
    have a1 := finrank_le_of_poly_coeff_lem ![A, C B] g hx0
    have a2 := finrank_le_of_poly_coeff_lem ![E, C B, C R] s h_step_15124
    rw [hh, add_div, mul_div_assoc, mul_div_assoc]
    push_cast at a1 a2
    have aux_sym_8407 : 2 * ((g : ℝ) + 1) ^ 2 * H ≤ 2 * aux_sym_4890 ^ 2 * H := by gcongr
    have aux_sym_6691 : 2 * (3 * ((s : ℝ) + 1) ^ 2 * ((c + 1) * (1 + H))) ≤ 6 * aux_sym_4890 ^ 3 * (1 + H) := by
      rw [← h_step_34500]
      have : aux_sym_4890 ^ 2 * ((c + 1) * (1 + H)) ≤ aux_sym_4890 ^ 2 * (aux_sym_4890 * (1 + H)) := by gcongr
      nlinarith
    have aux_sym_5404 : 2 * (Height.logHeight (aux_sym_6014 ![E, C B, C R] s) / finrank ℚ F) ≤ 6 * aux_sym_4890 ^ 3 * (1 + H) := by linarith
    have aux_sym_9087 := mul_le_mul_of_nonneg_left aux_sym_5404 hm0
    linarith
  have hbound : ∀ u, AuxNs3122 x (auxDef_7336 g s m) u →
      ht u ≤ (aux_sym_9263 g c : ℝ) * ((m : ℝ) + 1) * (1 + H + L) := by
    intro u hu
    refine (finrank_log_le_lem_6 (aux_le_lem_6064 g s m) hk hu).trans ?_
    have hP : (aux_sym_9263 g c : ℝ) = 100 * aux_sym_4890 ^ 5 := by simp [aux_sym_9263, h_step_34500, hs]
    rw [hP]
    exact aux_le_lem_4588 hS1 hH h_step_14704 hm0 hc1 aux_sym_514 hc3
  refine ⟨polyDef_70 B R E A m, B ^ (m + 1) * R ^ m, mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ h_step_12408), ?_, ?_,
    fun i j => ?_, fun j => ?_, poly_alg_hom_eq_lem_41 hD h_step_25185 hfe m⟩
  · exact of_poly_lem_206 h_step_19913 (aux_sym_2988 g c m)
  · have := aux_sym_10281.2 0
    rw [coeff_C_zero] at this
    exact this.trans (aux_sym_2988 g c m)
  · exact hbound _ (h_step_5902 i j)
  · have := hQ 0 j
    rw [coeff_C_zero] at this
    exact hbound _ this

end AuxNs3019.AuxNs6255
