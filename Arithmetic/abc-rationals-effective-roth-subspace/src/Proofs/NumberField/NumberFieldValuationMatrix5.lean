import Proofs.Galois.GaloisNumberFieldValuationLe3

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs2209
open NumberField IsDedekindDomain AuxNs1358

namespace NumberFieldValuationNs

section finrankEventuallyLogDef
variable {L : Type} [Field L] [NumberField L]

def aux_sym_134 (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h

theorem aux_eq_lem_14568 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    aux_sym_134 S (f + g) (f' + g') = aux_sym_134 S f f' + aux_sym_134 S g g' := by
  simp only [aux_sym_134, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem eq_of_alg_hom_finset_lem_2 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    aux_sym_134 S (f - g) (f' - g') = aux_sym_134 S f f' - aux_sym_134 S g g' := by
  simp only [aux_sym_134, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

theorem sum_eq_of_alg_hom_finset_lem_2 (S : Finset Nat.Primes) {ι : Type} (t : Finset ι)
    (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : aux_sym_134 S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t,
        aux_sym_134 S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [aux_sym_134]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
                          aux_eq_lem_14568, ih]

theorem le_of_alg_hom_finset_lem_4 (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ}
    {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : aux_sym_134 S f f' ≤ aux_sym_134 S g g' :=
  add_le_add (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _))
        (Finset.sum_le_sum fun h _ => hf' h)

def algHomDef_223 (w : Nat.Primes → aux_sym_8528.numberFieldDef_206 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ :=
  fun q h => aux_sym_8528.aux_sym_4704 (w q) q (h y)

def algHomDef_42 (w : Nat.Primes → aux_sym_8528.numberFieldDef_206 L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) →
    ℝ :=
  fun q h => max (aux_sym_8528.aux_sym_4704 (w q) q (h y)) 0

def ringHomAlgHomComplexDef_8 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖

def ringHomAlgHomComplexDef_7 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0

theorem alg_hom_norm_of_ring_hom_lem (w : Nat.Primes → aux_sym_8528.numberFieldDef_206 L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L)
    (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (aux_sym_8528.aux_sym_4704 (w q) q (h y)) = 0) :
    aux_sym_8528.numberFieldRingHomAlgHomDef_2 w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      aux_sym_134 S (fun q h => φ (aux_sym_8528.aux_sym_4704 (w q) q (h y)))
          (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold aux_sym_8528.numberFieldRingHomAlgHomDef_2 aux_sym_134
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra h_step_32101
  exact hq (by simp [hS q h_step_32101])

end finrankEventuallyLogDef

section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}

def matrixDetAlgHomDef_3 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (aux_sym_8744 : Fin d → Fin s → L) (A : Fin s → Fin d)
    (W : aux_sym_8528.numberFieldDef_206 L) (q : ℕ)
    (P : Fin d → aux_sym_8528.numberFieldDef_206 F) : ℝ :=
  ∑ a, (aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 W q) (σ (A a) x₀) - auxDef_5749 W (σ (A a) x₀)
      (aux_sym_8528.aux_sym_5622 (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + aux_sym_8528.aux_sym_4704 W q (d.factorial :
        L)) + 1 else 0) -
    aux_sym_8528.aux_sym_4704 W q (Matrix.of fun a => aux_sym_8744 (A a)).det

theorem matrix_det_le_lem_21 (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (aux_sym_8744 : Fin d → Fin s → L) (A : Fin s → Fin d)
    {w : aux_sym_8528.numberFieldDef_206 L}
    {q : ℕ} (hw : aux_sym_8528.auxDef_100 w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → aux_sym_8528.numberFieldDef_206 F) :
    ∑ a, (max (aux_sym_8528.aux_sym_4704 w q (h (σ (A a) x₀))) 0 + aux_sym_8528.aux_sym_4704 w q (h
        (1 - σ (A a) x₀))) -
        ∑ a, auxDef_5749 (aux_sym_1199 h w) (σ (A a) x₀) (aux_sym_8528.aux_sym_5622 (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + aux_sym_8528.aux_sym_4704 w q
            (d.factorial : L)) + 1 else 0) -
        aux_sym_8528.aux_sym_4704 w q (h (Matrix.of fun a => aux_sym_8744 (A a)).det) ≤
      matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 h w) q P := by
  have h_step_19795 : ∀ y : L, max (aux_sym_8528.aux_sym_4704 w q (h y)) 0 + aux_sym_8528.aux_sym_4704 w q (h
      (1 - y)) ≤
      aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 (aux_sym_1199 h w) q) y := by
    intro y
    have := aux_le_lem_9558 (aux_lem_8768 h hw) y
    rwa [aux_eq_lem_13412, aux_eq_lem_13412] at this
  have hsum : ∑ a, (max (aux_sym_8528.aux_sym_4704 w q (h (σ (A a) x₀))) 0 +
      aux_sym_8528.aux_sym_4704 w q (h (1 - σ (A a) x₀))) -
      ∑ a, auxDef_5749 (aux_sym_1199 h w) (σ (A a) x₀) (aux_sym_8528.aux_sym_5622 (P (A a)) (q : F)).toNat ≤
      ∑ a, (aux_sym_8528.auxDef_2750 (aux_sym_8528.aux_sym_4704 (aux_sym_1199 h w) q) (σ (A a) x₀) -
        auxDef_5749 (aux_sym_1199 h w) (σ (A a) x₀) (aux_sym_8528.aux_sym_5622 (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [h_step_19795 (σ (A a) x₀)]
  unfold matrixDetAlgHomDef_3
  simp only [aux_eq_lem_13412, map_natCast]
  linarith

def matrixDetRingHomDef_15 (x : Fin d → L) (aux_sym_8744 : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, aux_sym_8528.auxDef_2750 (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
    (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => aux_sym_8744 (A a)).det‖

theorem matrix_det_le_of_alg_hom_lem (x : Fin d → L) (aux_sym_8744 : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ)
    (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ
            (h (Matrix.of fun a => aux_sym_8744 (A a)).det)‖ ≤
      matrixDetRingHomDef_15 x aux_sym_8744 A (τ.comp (h : L →+* L)) := by
  have h_step_19795 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ
      (h (1 - x (A a)))‖ - Real.log 2 ≤ aux_sym_8528.auxDef_2750
          (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖)
          (x (A a)) :=
    fun a => norm_log_le_of_ring_hom_lem_2 (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_step_19795 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
  unfold matrixDetRingHomDef_15
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => aux_sym_8744 (A a)).det‖ =
      ‖τ (h (Matrix.of fun a => aux_sym_8744 (A a)).det)‖ := rfl
  rw [this]
  linarith

theorem eq_of_alg_hom_lem_154 (τ : F →ₐ[ℚ] L) {P : aux_sym_8528.numberFieldDef_206 F} {W : aux_sym_8528.numberFieldDef_206 L}
    (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    auxDef_5749 W (τ x₀) (aux_sym_8528.aux_sym_5622 P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) =
          1 then 1 - 1 / (aux_sym_8528.aux_sym_5622 P (q : F) : ℝ) else 1 := by
  have e1 := iff_of_alg_hom_lem_4 hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact iff_of_alg_hom_lem_4 hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((aux_sym_8528.aux_sym_5622 P (q : F)).toNat : ℕ) : ℝ) = (aux_sym_8528.aux_sym_5622 P (q : F)
      : ℝ) := by
    have h0 : ((aux_sym_8528.aux_sym_5622 P (q : F)).toNat : ℤ) = aux_sym_8528.aux_sym_5622 P (q : F) :=
      Int.toNat_of_nonneg (aux_lem_29087 (aux_sym_5099 P q))
    exact_mod_cast h0
  unfold auxDef_5749
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]

end Local

theorem log_sum_le_of_finset_lem_24 (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_step_12338 : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have aux_sym_5417 := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h_step_1349 : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) aux_sym_5417
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G :=
          mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log
              (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have h_step_40890 : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const,
        nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) *
        (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum h_step_12338
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S,
        (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]

end NumberFieldValuationNs

open NumberFieldValuationNs in
theorem aux_lem_25505 : aux_sym_8528.auxDef_9935 := by
  intro h_step_45446 hFI hIP h_step_23698 h_step_15425 h_step_14678 h_step_29835 h_step_10372 h_step_10155 L F _ _ _ _ _ d s σ x₀ ζ aux_sym_8744 A hd hgen aux_sym_6395
  classical
  have aux_sym_1538 : 0 < d := hd ▸ Module.finrank_pos
  have h_step_21523 : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrank_alg_hom_le_of_galois_lem_4 (σ ⟨0, aux_sym_1538⟩)
  have h_step_54421 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast aux_sym_1538.trans_le h_step_21523
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, aux_sym_1538⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, aux_sym_1538⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => aux_lem_5192 (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    aux_lem_6134 ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔
      (aux_sym_1199 h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, aux_lem_31913]
    rfl
  choose H h_step_49496 h_step_53716 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    aux_lem_5742 h_step_45446 hFI hIP h_step_23698 h_step_15425 σ x₀ ζ aux_sym_8744 A hgen aux_sym_6395 h_step_21523 (aux_lem_8768 h (hw₀ q)) (P q h)
        (hPc q h)
  choose aux_sym_9131 _ h_step_6270 using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose aux_sym_6592 h_step_51944 h_step_48652 using fun h : L ≃ₐ[ℚ] L =>
    matrix_det_ne_zero_of_number_field_lem h_step_15425 ζ (fun i => σ i x₀) aux_sym_8744 A hgen.ne aux_sym_6395 (τ₀.comp (h : L →+* L))
  obtain ⟨h_step_12041, -, h_step_31222⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => matrixDetRingHomDef_15 (fun i => σ i x₀) aux_sym_8744 A (τ₀.comp (h : L →+* L)))
        Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → aux_sym_8528.AuxNs323 d | aux_sym_8528.aux_sym_343 ζ
      (fun i => σ i x₀) aux_sym_8744 J ≠ 0},
      auxDef_10676 (aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 J)) ∪
      (⋃ b ∈ {b : aux_sym_8528.AuxNs323 d | b.aux_sym_363 ζ (fun i => σ i x₀) ≠ 0},
      auxDef_10676 (b.aux_sym_363 ζ (fun i => σ i x₀))) ∪
      (auxDef_10676 (Matrix.of fun a => aux_sym_8744 (A a)).det ∪ auxDef_10676 ((d.factorial : ℕ) : L)) ∪ ⋃ i,
      (auxDef_10676 (σ i x₀) ∪ auxDef_10676 (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J aux_sym_5952 => aux_lem_13993 aux_sym_5952).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => aux_lem_13993 hb)).union
      ((aux_lem_13993 aux_sym_6395).union (aux_lem_13993 hfac))).union
      (Set.finite_iUnion fun i => (aux_lem_13993 (hgen.ne i).1).union
          (aux_lem_13993 (hsub i)))
  set S := hfin.toFinset with hS
  have h_step_8908 : ∀ q ∉ S, ∀ J, aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 J ≠ 0 →
      q ∉ auxDef_10676 (aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 J) :=
    fun q hq J aux_sym_5952 hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) aux_sym_5952 hb)))))
  have h_step_43592 : ∀ q ∉ S, ∀ b : aux_sym_8528.AuxNs323 d, b.aux_sym_363 ζ (fun i => σ i x₀) ≠ 0 →
      q ∉ auxDef_10676 (b.aux_sym_363 ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have h_step_14594 : ∀ q ∉ S, q ∉ auxDef_10676 (Matrix.of fun a => aux_sym_8744 (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have h_step_13286 : ∀ q ∉ S, q ∉ auxDef_10676 ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have h_step_15048 : ∀ q ∉ S, ∀ i, q ∉ auxDef_10676 (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have h_step_12466 : ∀ q ∉ S, ∀ i, q ∉ auxDef_10676 (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2
        (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have aux_sym_6647 : ∀ y : L, (∀ q ∉ S, q ∉ auxDef_10676 y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L,
      aux_sym_8528.aux_sym_4704 (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← aux_eq_lem_13412]
    exact aux_eq_zero_lem_771 (aux_lem_8768 h (hw₀ q)) (hy q hq)
  refine ⟨fun q => aux_sym_1199 (aux_sym_9131 q) (w₀ q), fun q => H q (aux_sym_9131 q), τ₀.comp (h_step_12041 : L →+* L),
    aux_sym_6592 h_step_12041, fun q => ⟨aux_lem_8768 _ (hw₀ q), h_step_49496 q (aux_sym_9131 q)⟩, (h_step_51944 h_step_12041).1,
    (h_step_51944 h_step_12041).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-aux_sym_8528.aux_sym_4704 (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) q (aux_sym_8528.aux_sym_343 ζ
          (fun i => σ i x₀) aux_sym_8744 (H q (aux_sym_9131 q))) -
        aux_sym_8528.auxDef_5966 ζ
            (fun i => σ i x₀) (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) (H q (aux_sym_9131 q))) * Real.log
            (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra h_step_32101
    apply hq
    have aux_sym_5952 := (h_step_49496 q (aux_sym_9131 q)).1
    have hO := aux_lem_8768 (aux_sym_9131 q) (hw₀ q)
    have h1 := aux_eq_zero_lem_771 hO (h_step_8908 q h_step_32101 _ aux_sym_5952)
    have h2 : aux_sym_8528.auxDef_5966 ζ
        (fun i => σ i x₀) (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) (H q (aux_sym_9131 q)) = 0 := by
      unfold aux_sym_8528.auxDef_5966
      have aux_sym_3246 : ∀ a, (aux_sym_1199 (aux_sym_9131 q) (w₀ q)).valuation L
          ((H q (aux_sym_9131 q) a).aux_sym_363 ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra aux_sym_6589
          exact h_step_43592 q h_step_32101 _ (aux_ne_zero_lem_772 aux_sym_5952 a) ⟨_, hO, aux_sym_6589⟩
      simp only [aux_sym_3246, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have h_step_24792 : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have aux_sym_6716 : aux_sym_134 S (fun q h => matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 h (w₀ q)) q (P q h))
      (fun h => matrixDetRingHomDef_15 (fun i => σ i x₀) aux_sym_8744 A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-aux_sym_8528.aux_sym_4704 (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) q
        (aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 (H q (aux_sym_9131 q))) -
        aux_sym_8528.auxDef_5966 ζ
            (fun i => σ i x₀) (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) (H q (aux_sym_9131 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (h_step_12041 : L →+* L))
            (aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 (aux_sym_6592 h_step_12041))‖) := by
    unfold aux_sym_134
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) q
              (P q (aux_sym_9131 q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) q
              (P q (aux_sym_9131 q)) :=
              Finset.sum_le_sum fun h _ => h_step_6270 q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have aux_sym_5417 := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) q
            (P q (aux_sym_9131 q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 aux_sym_5417
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_step_53716 q (aux_sym_9131 q)) aux_sym_5417) h_step_54421.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, matrixDetRingHomDef_15 (fun i => σ i x₀) aux_sym_8744 A (τ₀.comp (h_step_12041 : L →+* L)) :=
            Finset.sum_le_sum fun h _ => h_step_31222 h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * matrixDetRingHomDef_15 (fun i => σ i x₀) aux_sym_8744 A
            (τ₀.comp (h_step_12041 : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (h_step_48652 h_step_12041) h_step_54421.le
  have aux_sym_7381 : aux_sym_134 S ((∑ a, (algHomDef_42 w₀ (σ (A a) x₀) + algHomDef_223 w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        auxDef_5749 (aux_sym_1199 h (w₀ q)) (σ (A a) x₀) (aux_sym_8528.aux_sym_5622 (P q h (A a)) ((q : ℕ) :
            F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + aux_sym_8528.aux_sym_4704 (w₀ q) q (d.factorial : L)) + 1 else 0) -
      algHomDef_223 w₀ (Matrix.of fun a => aux_sym_8744 (A a)).det)
      ((∑ a, (ringHomAlgHomComplexDef_7 τ₀ (σ (A a) x₀) + ringHomAlgHomComplexDef_8 τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - ringHomAlgHomComplexDef_8 τ₀
      (Matrix.of fun a => aux_sym_8744 (A a)).det) ≤
          aux_sym_134 S (fun q h => matrixDetAlgHomDef_3 σ x₀ aux_sym_8744 A (aux_sym_1199 h (w₀ q)) q (P q h))
        (fun h => matrixDetRingHomDef_15 (fun i => σ i x₀) aux_sym_8744 A (τ₀.comp (h : L →+* L))) := by
    refine le_of_alg_hom_finset_lem_4 S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, algHomDef_42, algHomDef_223]
      exact matrix_det_le_lem_21 σ x₀ aux_sym_8744 A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, ringHomAlgHomComplexDef_7, ringHomAlgHomComplexDef_8,
        Finset.sum_const_zero, sub_zero]
      exact matrix_det_le_of_alg_hom_lem (fun i => σ i x₀) aux_sym_8744 A τ₀ h
  rw [eq_of_alg_hom_finset_lem_2, eq_of_alg_hom_finset_lem_2, eq_of_alg_hom_finset_lem_2, sum_eq_of_alg_hom_finset_lem_2, sum_eq_of_alg_hom_finset_lem_2] at aux_sym_7381
  simp only [aux_eq_lem_14568] at aux_sym_7381
  have aux_sym_4735 : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * aux_sym_4157.ht x₀ ≤
      aux_sym_134 S (algHomDef_42 w₀ (σ (A a) x₀)) (ringHomAlgHomComplexDef_7 τ₀ (σ (A a) x₀)) := by
    intro a
    have e := alg_hom_norm_of_ring_hom_lem w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [aux_sym_6647 _ (fun q hq => h_step_15048 q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * aux_sym_8528.numberFieldRingHomAlgHomDef_2 w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (h_step_10372 h_step_29835 L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) h_step_54421.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have aux_sym_2947 : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ auxDef_10676 y) →
      aux_sym_134 S (algHomDef_223 w₀ y) (ringHomAlgHomComplexDef_8 τ₀ y) = 0 := by
    intro y hy hyS
    have e := alg_hom_norm_of_ring_hom_lem w₀ τ₀ id y S (fun q hq h => by simp [aux_sym_6647 _ hyS q hq h])
    rw [h_step_14678 L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have aux_sym_3652 : ∀ a, aux_sym_134 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      auxDef_5749 (aux_sym_1199 h (w₀ q)) (σ (A a) x₀) (aux_sym_8528.aux_sym_5622 (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ Nat.card (L ≃ₐ[ℚ] L) * (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := h_step_10155 h_step_29835 L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1
        (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ h_step_54421, hd] at e
    have he : aux_sym_134 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        auxDef_5749 (aux_sym_1199 h (w₀ q)) (σ (A a) x₀) (aux_sym_8528.aux_sym_5622 (P q h (A a)) ((q : ℕ) :
            F)).toNat)
        (fun _ => 0) = ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L,
          (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) =
              1 then 1 - 1 / (aux_sym_8528.aux_sym_5622 (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) *
                  Real.log (q : ℕ) := by
      unfold aux_sym_134
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [eq_of_alg_hom_lem_154 (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have h_step_53619 : ∑ q ∈ S, aux_sym_8528.aux_sym_4704 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) =
      Real.log (d.factorial : ℝ) := by
    have e := aux_sym_2947 _ hfac h_step_13286
    unfold aux_sym_134 algHomDef_223 ringHomAlgHomComplexDef_8 at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        h_step_24792] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (∑ q ∈ S, aux_sym_8528.aux_sym_4704 (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) - Real.log
            (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left h_step_54421.ne']
  have aux_sym_6491 : aux_sym_134 S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + aux_sym_8528.aux_sym_4704 (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 *
          s * Real.log 2) := by
    have hc := log_sum_le_of_finset_lem_24 S (Nat.card (L ≃ₐ[ℚ] L)) s
        (fun q => aux_sym_8528.aux_sym_4704 (w₀ q) q (d.factorial : L))
      (fun q => aux_le_lem_9444 (hw₀ q) (aux_sym_5099 _ _))
    rw [h_step_53619] at hc
    unfold aux_sym_134
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_24792]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h_step_54421.le
    linarith
  have h_step_29221 : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * aux_sym_4157.ht x₀) ≤ ∑ a : Fin s,
      (aux_sym_134 S (algHomDef_42 w₀ (σ (A a) x₀)) (ringHomAlgHomComplexDef_7 τ₀ (σ (A a) x₀)) +
        aux_sym_134 S (algHomDef_223 w₀ (1 - σ (A a) x₀)) (ringHomAlgHomComplexDef_8 τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (aux_sym_4735 a).trans_eq (add_zero _).symm |>.trans_eq
          (congrArg _ (aux_sym_2947 _ (hsub (A a)) fun q hq => h_step_12466 q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have h_step_6461 : ∑ a : Fin s, aux_sym_134 S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      auxDef_5749 (aux_sym_1199 h (w₀ q)) (σ (A a) x₀) (aux_sym_8528.aux_sym_5622 (P q h (A a)) ((q : ℕ) :
          F)).toNat)
      (fun _ => 0) ≤ s * (Nat.card (L ≃ₐ[ℚ] L) *
          (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => aux_sym_3652 a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have aux_sym_4384 := aux_sym_2947 _ aux_sym_6395 h_step_14594
  have h_step_7688 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
      (s * (aux_sym_4157.ht x₀ - (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
          (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-aux_sym_8528.aux_sym_4704 (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) q
        (aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 (H q (aux_sym_9131 q))) -
        aux_sym_8528.auxDef_5966 ζ
            (fun i => σ i x₀) (aux_sym_1199 (aux_sym_9131 q) (w₀ q)) (H q (aux_sym_9131 q))) * Real.log
        (q : ℕ) + Real.log ‖(τ₀.comp (h_step_12041 : L →+* L))
            (aux_sym_8528.aux_sym_343 ζ (fun i => σ i x₀) aux_sym_8744 (aux_sym_6592 h_step_12041))‖) := by
    have h_step_35653 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) *
        (s * (aux_sym_4157.ht x₀ - (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d)) - ((s + 1) *
            (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * aux_sym_4157.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [h_step_35653]
    refine le_trans ?_ (aux_sym_7381.trans aux_sym_6716)
    rw [aux_sym_4384, sub_zero]
    exact sub_le_sub (sub_le_sub h_step_29221 h_step_6461) aux_sym_6491
  have h_step_26588 := le_of_mul_le_mul_left h_step_7688 h_step_54421
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h_step_49339 : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := h_step_54421.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤
        (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have aux_sym_8244 := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have aux_sym_10718 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have aux_sym_1654 := mul_le_mul_of_nonneg_left aux_sym_7560 hsn
    nlinarith
  have h_step_3286 : (s : ℝ) * (aux_sym_4157.ht x₀ - aux_sym_4157.finrankIdealLogDef_6 x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (aux_sym_4157.ht x₀ - (aux_sym_4157.finrankIdealLogDef_6 x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [h_step_3286]
  linarith

end aux_sym_4781.aux_sym_9190.AuxNs2209
