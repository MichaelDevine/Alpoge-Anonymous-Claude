module
public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

section Divisibility

variable {R : Type*} [CommMonoid R] {q x y : R} {a b c : ℕ}

private lemma aux_lem_7528 (hx : q ^ a ∣ x) (hy : q ^ b ∣ y) : q ^ (a + b) ∣ x * y := by
  rw [pow_add]
  exact mul_dvd_mul hx hy

private lemma aux_lem_18551 (hx : q ^ a ∣ x) (hy : q ^ b ∣ y) (h : c ≤ a + b) :
    q ^ c ∣ x * y :=
  (pow_dvd_pow q h).trans (aux_lem_7528 hx hy)

private lemma aux_lem_622 (hx : q ^ a ∣ x) (h : c ≤ a) : q ^ c ∣ x :=
  (pow_dvd_pow q h).trans hx

private lemma aux_lem_11314 (hx : q ^ a ∣ x) (k : ℕ) : q ^ (a * k) ∣ x ^ k := by
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd hx k

end Divisibility

variable {p : ℕ} [Fact p.Prime]

private lemma aux_lem_18678 {y : ℤ_[p]} {j : ℕ}
    (h : (p : ℤ_[p]) ^ (2 * j + 1) ∣ y ^ 2) : (p : ℤ_[p]) ^ (j + 1) ∣ y := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_pow PadicInt.prime_p] at h
  rw [pow_dvd_iff_le_emultiplicity]
  generalize emultiplicity (p : ℤ_[p]) y = m at h ⊢
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe m => norm_cast at h ⊢; omega

private lemma aux_lem_10462 {y z : ℤ_[p]} {j : ℕ}
    (h : (p : ℤ_[p]) ^ (2 * j + 2) ∣ y ^ 2 * z) (hz : ¬ (p : ℤ_[p]) ^ 2 ∣ z) :
    (p : ℤ_[p]) ^ (j + 1) ∣ y := by
  rw [← emultiplicity_lt_iff_not_dvd] at hz
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul PadicInt.prime_p,
    emultiplicity_pow PadicInt.prime_p] at h
  rw [pow_dvd_iff_le_emultiplicity]
  generalize emultiplicity (p : ℤ_[p]) y = m at h ⊢
  generalize emultiplicity (p : ℤ_[p]) z = e at h hz
  induction m using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    induction e using ENat.recTopCoe with
    | top => exact absurd hz (by simp)
    | coe e => norm_cast at h hz ⊢; omega

private lemma of_weierstrass_lem_2 {W : WeierstrassCurve ℤ_[p]} {n : ℕ}
    (h : HasStarOrdersInternal W (n + 1)) : HasStarOrdersInternal W n := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₂₂⟩ := h
  exact ⟨⟨h₁, h₂, aux_lem_622 h₃ (by omega), aux_lem_622 h₄ (by omega),
    aux_lem_622 h₆ (by omega)⟩, h₂₂⟩

private lemma of_weierstrass_lem_19 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]}
    (h : HasStarOrdersInternal W 1) (h' : HasStarOrdersInternal ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) 1) :
    (p : ℤ_[p]) ^ 2 ∣ r ∧ (p : ℤ_[p]) ^ 2 ∣ t := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := h
  obtain ⟨⟨-, h₂', h₃', h_step_31931, h_step_8865⟩, -⟩ := h'
  simp only [variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆, inv_one,
    Units.val_one, one_pow, one_mul] at h₂' h₃' h_step_31931 h_step_8865
  set q : ℤ_[p] := (p : ℤ_[p])
  have hq : Prime q := PadicInt.prime_p
  have hq₁ : q ∣ W.a₁ := by simpa using h₁
  have hq₂ : q ∣ W.a₂ := by simpa using h₂
  have h_step_19041 : q ∣ W.a₃ := (dvd_pow_self q (by norm_num)).trans h₃
  have h_step_4182 : q ∣ W.a₄ := (dvd_pow_self q (by norm_num)).trans h₄
  have h_step_4844 : q ∣ W.a₆ := (dvd_pow_self q (by norm_num)).trans h₆
  have h_step_17548 := (dvd_pow_self q (by norm_num)).trans h₃'
  have h_step_30100 := (dvd_pow_self q (by norm_num)).trans h_step_31931
  have h_step_36392 := (dvd_pow_self q (by norm_num)).trans h_step_8865
  have h2t : q ∣ 2 * t := by
    have e : 2 * t = (W.a₃ + r * W.a₁ + 2 * t) - W.a₃ - r * W.a₁ := by ring
    rw [e]
    exact dvd_sub (dvd_sub h_step_17548 h_step_19041) (hq₁.mul_left r)
  have h_step_25094 : q ∣ 3 * r ^ 2 := by
    have e : 3 * r ^ 2 = (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 -
        2 * s * t) - W.a₄ - 2 * r * W.a₂ + t * W.a₁ + s * (W.a₃ + r * W.a₁ + 2 * t) := by ring
    rw [e]
    exact dvd_add (dvd_add (dvd_sub (dvd_sub h_step_30100 h_step_4182) (hq₂.mul_left _)) (hq₁.mul_left _))
      (h_step_17548.mul_left _)
  have aux_sym_1417 : q ∣ r ^ 3 - t ^ 2 := by
    have e : r ^ 3 - t ^ 2 = (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 -
        r * t * W.a₁) - W.a₆ - r * W.a₄ - r ^ 2 * W.a₂ + t * W.a₃ + r * t * W.a₁ := by ring
    rw [e]
    exact dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub h_step_36392 h_step_4844) (h_step_4182.mul_left _))
      (hq₂.mul_left _)) (h_step_19041.mul_left _)) (hq₁.mul_left _)
  have hr₁ : q ∣ r ∧ q ∣ t := by
    rcases hq.dvd_or_dvd h2t with h2 | ht
    · have h3 : ¬ q ∣ 3 := fun h3 ↦ hq.not_isUnit <| isUnit_of_dvd_one <| by
        rw [show (1 : ℤ_[p]) = 3 - 2 by norm_num]
        exact dvd_sub h3 h2
      have hr := hq.dvd_of_dvd_pow ((hq.dvd_or_dvd h_step_25094).resolve_left h3)
      exact ⟨hr, hq.dvd_of_dvd_pow (by simpa using dvd_sub (dvd_pow hr three_ne_zero) aux_sym_1417)⟩
    · exact ⟨hq.dvd_of_dvd_pow (by simpa using dvd_add aux_sym_1417 (dvd_pow ht two_ne_zero)), ht⟩
  have hs : q ^ 1 ∣ s := by
    rw [pow_one]
    refine hq.dvd_of_dvd_pow (n := 2) ?_
    have e : s ^ 2 = 3 * r - s * W.a₁ - ((W.a₂ - s * W.a₁ + 3 * r - s ^ 2) - W.a₂) := by ring
    rw [e]
    exact dvd_sub (dvd_sub (hr₁.1.mul_left 3) (hq₁.mul_left s))
      (dvd_sub (by simpa using h₂') hq₂)
  have hr : q ^ 1 ∣ r := by simpa using hr₁.1
  have ht : q ^ 1 ∣ t := by simpa using hr₁.2
  have ht₂ : q ^ 2 ∣ t := by
    refine aux_lem_18678 (j := 1) ?_
    have e : t ^ 2 = r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁ -
        ((W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) - W.a₆) := by
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (aux_lem_18551 hr h₄ (by omega))
      (aux_lem_18551 (aux_lem_11314 hr 2) h₂ (by omega)))
      (aux_lem_622 (aux_lem_11314 hr 3) (by omega)))
      (aux_lem_18551 ht h₃ (by omega)))
      (aux_lem_18551 (aux_lem_7528 hr ht) h₁ (by omega)))
      (aux_lem_622 (dvd_sub h_step_8865 h₆) (by omega))
  have hA : q ^ 4 ∣ r ^ 2 * W.a₂ + r ^ 3 := by
    have e : r ^ 2 * W.a₂ + r ^ 3 = ((W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 -
        r * t * W.a₁) - W.a₆) - r * W.a₄ + t * W.a₃ + t ^ 2 + r * t * W.a₁ := by ring
    rw [e]
    exact dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub h_step_8865 h₆) (aux_lem_18551 hr h₄ (by omega)))
      (aux_lem_18551 ht₂ h₃ (by omega))) (aux_lem_622 (aux_lem_11314 ht₂ 2) le_rfl))
      (aux_lem_18551 (aux_lem_7528 hr ht₂) h₁ (by omega))
  have hB : q ^ 3 ∣ 2 * r * W.a₂ + 3 * r ^ 2 := by
    have e : 2 * r * W.a₂ + 3 * r ^ 2 = ((W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ +
        3 * r ^ 2 - 2 * s * t) - W.a₄) + s * W.a₃ + (t + r * s) * W.a₁ + 2 * s * t := by ring
    rw [e]
    exact dvd_add (dvd_add (dvd_add (aux_lem_622 (dvd_sub h_step_31931 h₄) (by omega))
      (aux_lem_18551 hs h₃ (by omega)))
      (aux_lem_18551 (dvd_add ht₂ (aux_lem_18551 hr hs le_rfl)) h₁ (by omega)))
      (aux_lem_18551 (hs.mul_left 2) ht₂ (by omega))
  obtain ⟨x, rfl⟩ := hr₁.1
  obtain ⟨e, he⟩ := hq₂
  have hq₀ : q ≠ 0 := hq.ne_zero
  rw [he] at hA hB
  have hA' : q ∣ x ^ 2 * (e + x) := by
    rw [show q ^ 4 = q ^ 3 * q by ring, show (q * x) ^ 2 * (q * e) + (q * x) ^ 3 =
      q ^ 3 * (x ^ 2 * (e + x)) by ring] at hA
    exact (mul_dvd_mul_iff_left (pow_ne_zero 3 hq₀)).mp hA
  have hB' : q ∣ x * (2 * e + 3 * x) := by
    rw [show q ^ 3 = q ^ 2 * q by ring, show 2 * (q * x) * (q * e) + 3 * (q * x) ^ 2 =
      q ^ 2 * (x * (2 * e + 3 * x)) by ring] at hB
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hq₀)).mp hB
  have hx : q ∣ x := by
    by_contra hx
    have h₁ : q ∣ e + x := (hq.dvd_or_dvd hA').resolve_left fun h ↦ hx (hq.dvd_of_dvd_pow h)
    have h₂ : q ∣ 2 * e + 3 * x := (hq.dvd_or_dvd hB').resolve_left hx
    have h₃ := dvd_sub h₂ (h₁.mul_left 2)
    rw [show 2 * e + 3 * x - 2 * (e + x) = x by ring] at h₃
    exact hx h₃
  exact ⟨by rw [pow_two]; exact mul_dvd_mul_left q hx, ht₂⟩

private lemma of_weierstrass_lem_53 {W : WeierstrassCurve ℤ_[p]} {r s t : ℤ_[p]} {n : ℕ}
    (hn : 1 ≤ n) (h : HasStarOrdersInternal W n)
    (h' : HasStarOrdersInternal ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W) n) :
    (p : ℤ_[p]) ^ ((n + 3) / 2) ∣ r ∧ (p : ℤ_[p]) ^ ((n + 4) / 2) ∣ t := by
  induction n, hn using Nat.le_induction with
  | base => exact of_weierstrass_lem_19 h h'
  | succ n hn ih =>
    obtain ⟨hr, ht⟩ := ih (of_weierstrass_lem_2 h) (of_weierstrass_lem_2 h')
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, h₂₂⟩ := h
    obtain ⟨-, -, -, -, h_step_8865⟩ := h'.1
    simp only [variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul] at h_step_8865
    have hd := dvd_sub h_step_8865 h₆
    rw [show W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ - W.a₆ =
      r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁ by ring] at hd
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    ·
      refine ⟨aux_lem_622 (aux_lem_10462 (j := k + 1) ?_ h₂₂) (by omega),
        aux_lem_622 ht (by omega)⟩
      · rw [show r ^ 2 * W.a₂ = r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 -
          r * t * W.a₁ - r * W.a₄ - r ^ 3 + t * W.a₃ + t ^ 2 + r * t * W.a₁ by ring]
        exact dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (aux_lem_622 hd (by omega))
          (aux_lem_18551 hr h₄ (by omega)))
          (aux_lem_622 (aux_lem_11314 hr 3) (by omega)))
          (aux_lem_18551 ht h₃ (by omega)))
          (aux_lem_622 (aux_lem_11314 ht 2) (by omega)))
          (aux_lem_18551 (aux_lem_7528 hr ht) h₁ (by omega))
    ·
      refine ⟨aux_lem_622 hr (by omega),
        aux_lem_622 (aux_lem_18678 (j := k + 2) ?_) (by omega)⟩
      · rw [show t ^ 2 = r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - r * t * W.a₁ -
          (r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) by ring]
        exact dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (aux_lem_18551 hr h₄ (by omega))
          (aux_lem_18551 (aux_lem_11314 hr 2) h₂ (by omega)))
          (aux_lem_622 (aux_lem_11314 hr 3) (by omega)))
          (aux_lem_18551 ht h₃ (by omega)))
          (aux_lem_18551 (aux_lem_7528 hr ht) h₁ (by omega)))
          (aux_lem_622 hd (by omega))

private lemma of_weierstrass_lem_58 {W : WeierstrassCurve ℤ_[p]} {k : ℕ}
    (h : HasStarOrdersInternal W (k + k)) :
    (p : ℤ_[p]) ^ (k + k + 5) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ + W.b₈ := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := h
  rw [show W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ + W.b₈ =
    W.a₁ ^ 2 * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 by rw [b₈]; ring]
  exact dvd_add (dvd_sub (aux_lem_18551 (aux_lem_11314 h₁ 2) h₆ (by omega))
    (aux_lem_18551 (aux_lem_7528 h₁ h₃) h₄ (by omega)))
    (aux_lem_18551 h₂ (aux_lem_11314 h₃ 2) (by omega))

theorem aux_lem_15007 : weierstrassPrimeDef_50 := by
  intro p _ W W' n ⟨r, s, t, hW'⟩ hn h h' hW
  obtain ⟨hr, -⟩ := of_weierstrass_lem_53 (r := r) (s := s) (t := t) hn h (hW' ▸ h')
  unfold SatisfiesStarConditionInternal at hW ⊢
  split_ifs at hW ⊢ with hodd
  ·
    obtain ⟨k, rfl⟩ := hodd
    have hb : W'.b₆ = W.b₆ + (2 * r * W.b₄ + r ^ 2 * W.b₂ + 4 * r ^ 3) := by
      rw [hW', variableChange_b₆]
      simp only [inv_one, Units.val_one, one_pow, one_mul]
      ring
    obtain ⟨⟨h₁, h₂, h₃, h₄, -⟩, -⟩ := h
    have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ :=
      dvd_add (aux_lem_622 (aux_lem_11314 h₁ 2) (by omega)) (h₂.mul_left 4)
    have h_step_11590 : (p : ℤ_[p]) ^ (k + 3) ∣ W.b₄ :=
      dvd_add ((aux_lem_622 h₄ (by omega)).mul_left 2)
        (aux_lem_18551 h₁ h₃ (by omega))
    have hd : (p : ℤ_[p]) ^ (2 * k + 1 + 4) ∣ 2 * r * W.b₄ + r ^ 2 * W.b₂ + 4 * r ^ 3 :=
      dvd_add (dvd_add (aux_lem_18551 (hr.mul_left 2) h_step_11590 (by omega))
        (aux_lem_18551 (aux_lem_11314 hr 2) hb₂ (by omega)))
        ((aux_lem_622 (aux_lem_11314 hr 3) (by omega)).mul_left 4)
    rwa [hb, dvd_add_left hd]
  ·
    obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have hb : W'.b₈ = W.b₈ + (3 * r * W.b₆ + 3 * r ^ 2 * W.b₄ + r ^ 3 * W.b₂ + 3 * r ^ 4) := by
      rw [hW', variableChange_b₈]
      simp only [inv_one, Units.val_one, one_pow, one_mul]
      ring
    have hE := of_weierstrass_lem_58 h
    have h_step_42058 := of_weierstrass_lem_58 h'
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, -⟩ := h
    have hb₂ : (p : ℤ_[p]) ^ 1 ∣ W.b₂ :=
      dvd_add (aux_lem_622 (aux_lem_11314 h₁ 2) (by omega)) (h₂.mul_left 4)
    have h_step_11590 : (p : ℤ_[p]) ^ (k + 2) ∣ W.b₄ :=
      dvd_add ((aux_lem_622 h₄ (by omega)).mul_left 2)
        (aux_lem_18551 h₁ h₃ (by omega))
    have h_step_44475 : (p : ℤ_[p]) ^ (k + k + 3) ∣ W.b₆ :=
      dvd_add (aux_lem_622 (aux_lem_11314 h₃ 2) (by omega)) (h₆.mul_left 4)
    have hd : (p : ℤ_[p]) ^ (k + k + 5) ∣
        3 * r * W.b₆ + 3 * r ^ 2 * W.b₄ + r ^ 3 * W.b₂ + 3 * r ^ 4 :=
      dvd_add (dvd_add (dvd_add (aux_lem_18551 (hr.mul_left 3) h_step_44475 (by omega))
        (aux_lem_18551 ((aux_lem_11314 hr 2).mul_left 3) h_step_11590 (by omega)))
        (aux_lem_18551 (aux_lem_11314 hr 3) hb₂ (by omega)))
        ((aux_lem_622 (aux_lem_11314 hr 4) (by omega)).mul_left 3)
    intro hD'
    rw [hb, dvd_add_right hD', dvd_add_left hd] at h_step_42058
    exact hW ((dvd_add_left h_step_42058).mp hE)

end AuxNs3019.AuxNs531
