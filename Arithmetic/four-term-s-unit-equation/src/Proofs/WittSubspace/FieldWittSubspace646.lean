import Proofs.AbelianHeights.FieldArtinGaloisLe

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open NumberField IsDedekindDomain ArtinGaloisNs780
open Classical Height Module

namespace WittSubspaceNs1092

def wittSubspaceDef_646 {R : Type} [CommRing R] (X Y : R) : Fin 4 → R :=
  ![2 * X ^ 4 * Y ^ 2, 2 * Y ^ 2, -(Y ^ 4 * (X + 1) ^ 4), -((X + 1) ^ 4)]

def polynomialRingsDef_1168 {R : Type} [CommRing R] (X Y : R) : Prop := (X + 1) ^ 2 * (Y + 1) ^ 2 = 2 * X * Y

def Lw {R : Type} [CommRing R] (W : R) : R := (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1)

def IsValPrimeSpectrumNePred2 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (t : Fin 4 → F) : Prop :=
  ∀ v ∉ S, v.valuation F (t 0) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (t j)

theorem witt_subspace_eq_lem_2242 {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) : (A ^ 2 + B ^ 2) ^ 4 = 2 * C ^ 4 * E ^ 4 := by
  linear_combination ((A ^ 2 + B ^ 2) ^ 3 + (A ^ 2 + B ^ 2) ^ 2 * (α * C * E)
    + (A ^ 2 + B ^ 2) * (α * C * E) ^ 2 + (α * C * E) ^ 3) * h1 + C ^ 4 * E ^ 4 * hα

theorem witt_subspace_eq_lem_3426 {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    (A ^ 2 + B ^ 2) ^ 2 * (C ^ 2 + E ^ 2) ^ 2 = 2 * A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2 := by
  linear_combination ((A ^ 2 + B ^ 2) * (C ^ 2 + E ^ 2) + α ^ 2 * A * B * C * E)
    * ((C ^ 2 + E ^ 2) * h1 + α * C * E * h2) + (A * B * C * E) ^ 2 * hα

theorem witt_subspace_exists_lem_128 (K : Type) [Field K] [CharZero K] (u : Fin 4 → K) (hu : ∀ j, u j ≠ 0) (h : IsPolynomialRingsEqPred1046 u) :
    ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), X ≠ 0 ∧ Y ≠ 0 ∧ lam ≠ 0 ∧ polynomialRingsDef_1168 X Y ∧
      ∀ j, u (σ j) = lam * wittSubspaceDef_646 X Y j := by
  obtain ⟨σ, α, A, B, C, E, hα, h_step_hyp_51472, h_step_hyp_54350, h_step_hyp_4288, h_exp_hyp_182, h1, h2⟩ := h
  have hA : A ≠ 0 := by
    rintro rfl; exact hu (σ 0) (by linear_combination -h_step_hyp_51472)
  have hB : B ≠ 0 := by
    rintro rfl; exact hu (σ 1) (by linear_combination -h_step_hyp_54350)
  have hC : C ≠ 0 := by
    rintro rfl; exact hu (σ 2) (by linear_combination h_step_hyp_4288)
  have hE : E ≠ 0 := by
    rintro rfl; exact hu (σ 3) (by linear_combination h_exp_hyp_182)
  have h4 := witt_subspace_eq_lem_2242 α A B C E hα h1
  have hg := witt_subspace_eq_lem_3426 α A B C E hα h1 h2
  refine ⟨σ, (A / B) ^ 2, (C / E) ^ 2, B ^ 8 / (2 * ((C / E) ^ 2) ^ 2),
    by positivity, by positivity,
    div_ne_zero (pow_ne_zero _ hB) (mul_ne_zero two_ne_zero (by positivity)), ?_, ?_⟩
  · unfold polynomialRingsDef_1168
    field_simp
    linear_combination hg
  · intro j
    fin_cases j
    · simp only [wittSubspaceDef_646]
      simp
      rw [← h_step_hyp_51472]
      field_simp
    · simp only [wittSubspaceDef_646]
      simp
      rw [← h_step_hyp_54350]
      field_simp
    · simp only [wittSubspaceDef_646]
      simp
      rw [← neg_eq_iff_eq_neg.mpr h_step_hyp_4288]
      field_simp
      linear_combination h4
    · simp only [wittSubspaceDef_646]
      simp
      rw [← neg_eq_iff_eq_neg.mpr h_exp_hyp_182]
      field_simp
      linear_combination h4

theorem witt_subspace_ne_zero_lem_224 {K : Type} [Field K] [CharZero K] (X Y : K) (hY : Y ≠ 0) (hG : polynomialRingsDef_1168 X Y) : X + 1 ≠ 0 := by
  intro h
  have hX : X = -1 := by linear_combination h
  unfold polynomialRingsDef_1168 at hG
  rw [hX] at hG
  have : (2 : K) * Y = 0 := by linear_combination hG
  rcases mul_eq_zero.1 this with h2 | h2
  · exact two_ne_zero h2
  · exact hY h2

theorem witt_subspace_eq_lem_658 {K : Type} [Field K] (X Y lam : K) (hY : Y ≠ 0) (hl : lam ≠ 0)
    (hX1 : X + 1 ≠ 0) :
    4 * (lam * wittSubspaceDef_646 X Y 0) * (lam * wittSubspaceDef_646 X Y 1) / ((lam * wittSubspaceDef_646 X Y 2) * (lam * wittSubspaceDef_646 X Y 3)) =
      (2 * X / (X + 1) ^ 2) ^ 4 := by
  simp only [wittSubspaceDef_646, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring

theorem witt_subspace_eq_lem_752 {K : Type} [Field K] [CharZero K] (X Y lam : K) (hY : Y ≠ 0)
    (hl : lam ≠ 0) (hX1 : X + 1 ≠ 0) :
    ((2 * X / (X + 1) ^ 2) ^ 4 + 4 - (lam * wittSubspaceDef_646 X Y 0 + lam * wittSubspaceDef_646 X Y 1) ^ 2 /
        ((lam * wittSubspaceDef_646 X Y 2) * (lam * wittSubspaceDef_646 X Y 3))) / 4 =
      2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
        4 * (2 * X / (X + 1) ^ 2) := by
  simp only [wittSubspaceDef_646, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  field_simp
  ring

theorem witt_subspace_eq_lem_754 {K : Type} [Field K] [CharZero K] (W c r : K) (hr : r = W ^ 4)
    (hc : c = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W) (hL : Lw W ≠ 0) :
    W = -(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64) := by
  have h4 : (2 * c ^ 2 - 40 * c + 34 * r + 64) = 4 * Lw W := by
    subst hr hc; unfold Lw; ring
  have coeff_ne_zero_of_val_lem : (2 * c ^ 2 - 40 * c + 34 * r + 64) ≠ 0 := by
    rw [h4]; exact mul_ne_zero (by norm_num) hL
  rw [eq_div_iff coeff_ne_zero_of_val_lem]
  subst hr hc
  ring

theorem witt_subspace_eq_zero_lem_234 {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : polynomialRingsDef_1168 X Y) (hF : ∀ j, lam * wittSubspaceDef_646 X Y j ∈ Set.range ι) :
    2 * X / (X + 1) ^ 2 ∈ Set.range ι ∨ Lw (2 * X / (X + 1) ^ 2) = 0 := by
  have hX1 := witt_subspace_ne_zero_lem_224 X Y hY hG
  obtain ⟨s0, h0⟩ := hF 0
  obtain ⟨s1, h1⟩ := hF 1
  obtain ⟨s2, h2⟩ := hF 2
  obtain ⟨witt_subspace_eq_lem_2272, h3⟩ := hF 3
  by_cases hL : Lw (2 * X / (X + 1) ^ 2) = 0
  · exact Or.inr hL
  left
  obtain ⟨r, hr⟩ : ∃ r : F, ι r = (2 * X / (X + 1) ^ 2) ^ 4 :=
    ⟨4 * s0 * s1 / (s2 * witt_subspace_eq_lem_2272), by
      simp only [map_div₀, map_mul, map_ofNat, h0, h1, h2, h3]
      exact witt_subspace_eq_lem_658 X Y lam hY hl hX1⟩
  obtain ⟨c, hc⟩ : ∃ c : F, ι c = 2 * (2 * X / (X + 1) ^ 2) ^ 3 - 5 * (2 * X / (X + 1) ^ 2) ^ 2 +
      4 * (2 * X / (X + 1) ^ 2) :=
    ⟨(r + 4 - (s0 + s1) ^ 2 / (s2 * witt_subspace_eq_lem_2272)) / 4, by
      simp only [map_div₀, map_mul, map_add, map_sub, map_pow, map_ofNat, h0, h1, h2, h3, hr]
      exact witt_subspace_eq_lem_752 X Y lam hY hl hX1⟩
  refine ⟨-(5 * c ^ 2 - 4 * c * r - 16 * c - 45 * r) / (2 * c ^ 2 - 40 * c + 34 * r + 64), ?_⟩
  simp only [map_div₀, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat, hr, hc]
  exact (witt_subspace_eq_lem_754 _ _ _ rfl rfl hL).symm

theorem witt_subspace_mem_lem_498 {F K : Type} [Field F] [Field K] (ι : F →+* K) (Z : K) (IsConvexMeasureExistsPred82 : Z ≠ 0)
    (he : Z + Z⁻¹ ∈ Set.range ι) (h4 : Z ^ 4 ∈ Set.range ι) : Z ∈ Set.range ι ∨ Z ^ 8 = 1 := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := h4
  have h2 : Z ^ 2 = ι a * Z - 1 := by
    rw [ha]; field_simp; ring
  have h_eq_hyp_1048 : Z ^ 4 = (ι a ^ 3 - 2 * ι a) * Z - ι a ^ 2 + 1 := by
    linear_combination (Z ^ 2 + ι a * Z + ι a ^ 2 - 1) * h2
  by_cases hc : ι a ^ 3 - 2 * ι a = 0
  · right
    linear_combination (Z ^ 4 + (ι a ^ 3 - 2 * ι a) * Z + (1 - ι a ^ 2)) * h_eq_hyp_1048 +
      ((ι a ^ 3 - 2 * ι a) * Z ^ 2 + 2 * (1 - ι a ^ 2) * Z + ι a) * hc
  · left
    have hc' : ι a * ι a * ι a - (ι a + ι a) ≠ 0 := by
      intro h; apply hc; linear_combination h
    refine ⟨(b + a * a - 1) / (a * a * a - (a + a)), ?_⟩
    rw [map_div₀]
    simp only [map_sub, map_add, map_mul, map_one, hb]
    rw [div_eq_iff hc']
    linear_combination h_eq_hyp_1048

theorem witt_subspace_mem_lem_632 {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (X Y lam : K) (hX : X ≠ 0)
    (hY : Y ≠ 0) (hl : lam ≠ 0) (hG : polynomialRingsDef_1168 X Y) (hF : ∀ j, lam * wittSubspaceDef_646 X Y j ∈ Set.range ι)
    (hW : 2 * X / (X + 1) ^ 2 ∈ Set.range ι) :
    (X ∈ Set.range ι ∨ X ^ 8 = 1) ∧ (Y ∈ Set.range ι ∨ Y ^ 8 = 1) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hX1 : X + 1 ≠ 0 := by
    intro h
    have hg := hG
    unfold polynomialRingsDef_1168 at hg
    rw [h] at hg
    have h0 : 2 * X * Y = 0 := by rw [← hg]; ring
    simp [hX, hY] at h0
  obtain ⟨w, hw⟩ := hW
  obtain ⟨a0, h0⟩ := hF 0
  obtain ⟨a1, h1⟩ := hF 1
  obtain ⟨a2, h2'⟩ := hF 2
  obtain ⟨a3, h3⟩ := hF 3
  simp only [wittSubspaceDef_646] at h0 h1 h2' h3
  simp at h0 h1 h2' h3
  constructor
  · apply witt_subspace_mem_lem_498 ι X hX
    · refine ⟨2 / w - 2, ?_⟩
      rw [map_sub, map_div₀, hw, map_ofNat]
      field_simp
      ring
    · refine ⟨a0 / a1, ?_⟩
      rw [map_div₀, h0, h1]
      field_simp
  · apply witt_subspace_mem_lem_498 ι Y hY
    · refine ⟨w - 2, ?_⟩
      rw [map_sub, hw, map_ofNat]
      field_simp
      unfold polynomialRingsDef_1168 at hG
      linear_combination -hG
    · refine ⟨a2 / a3, ?_⟩
      rw [map_div₀, h2', h3]
      field_simp

theorem abs_eq_zero_of_poly_lem_4 {K : Type} [Field K] (q : Polynomial K) (h : q.eval 0 ≠ 0) :
    {x : K | q.eval x = 0}.Finite :=
  Polynomial.finite_setOfPred_isRoot (fun h0 => h (by rw [h0, Polynomial.eval_zero]))

theorem abs_eq_zero_lem_204 {K : Type} [Field K] (a b c : K) (hc : c ≠ 0) :
    {x : K | a * x ^ 2 + b * x + c = 0}.Finite := by
  refine (abs_eq_zero_of_poly_lem_4 (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c) (by simpa using hc)).subset ?_
  intro x hx
  simpa using hx

theorem poly_abs_eq_zero_lem_6 (K : Type) [Field K] [CharZero K] : {w : K | Lw w = 0}.Finite := by
  refine (abs_eq_zero_of_poly_lem_4 ((Polynomial.X ^ 2 + Polynomial.C 2) *
    (Polynomial.X ^ 2 - Polynomial.C 4 * Polynomial.X + Polynomial.C 8) *
    (Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 1))
    (by norm_num)).subset ?_
  intro w hw
  simpa [Lw] using hw

theorem poly_abs_ne_zero_lem (K : Type) [Field K] : {x : K | x ^ 8 = 1}.Finite := by
  refine (abs_eq_zero_of_poly_lem_4 (Polynomial.X ^ 8 - Polynomial.C 1) (by simp)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp [hx]

theorem abs_ne_zero_lem_98 (K : Type) [Field K] [CharZero K] :
    {p : K × K | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ polynomialRingsDef_1168 p.1 p.2 ∧
      (Lw (2 * p.1 / (p.1 + 1) ^ 2) = 0 ∨ p.1 ^ 8 = 1 ∨ p.2 ^ 8 = 1)}.Finite := by
  have hR := poly_abs_eq_zero_lem_6 K
  have hU := poly_abs_ne_zero_lem K
  have hU' : {x : K | x ^ 8 = 1 ∧ x ≠ -1}.Finite := hU.subset (fun x hx => hx.1)
  have h_step_hyp_14068 : ∀ w : K, w ∈ {w : K | Lw w = 0} → w ≠ 0 := by
    intro w hw h0
    rw [Set.mem_ofPred_eq, h0] at hw
    norm_num [Lw] at hw
  have hsq : ∀ y : K, y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1} → (y + 1) ^ 2 ≠ 0 := by
    intro y hy
    refine pow_ne_zero 2 (fun h => hy.2 ?_)
    linear_combination h
  have hA : ((⋃ w ∈ {w : K | Lw w = 0}, {x : K | w * x ^ 2 + (2 * w - 2) * x + w = 0}) ∪
      {x : K | x ^ 8 = 1} ∪ ⋃ y ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {x : K | (y + 1) ^ 2 * x ^ 2 + (2 * (y + 1) ^ 2 - 2 * y) * x + (y + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w hw => abs_eq_zero_lem_204 _ _ _ (h_step_hyp_14068 w hw)).union hU).union
      (hU'.biUnion fun y hy => abs_eq_zero_lem_204 _ _ _ (hsq y hy))
  have hB : ((⋃ w ∈ {w : K | Lw w = 0}, {y : K | 1 * y ^ 2 + (2 - w) * y + 1 = 0}) ∪
      {y : K | y ^ 8 = 1} ∪ ⋃ x ∈ {x : K | x ^ 8 = 1 ∧ x ≠ -1},
        {y : K | (x + 1) ^ 2 * y ^ 2 + (2 * (x + 1) ^ 2 - 2 * x) * y + (x + 1) ^ 2 = 0}).Finite :=
    ((hR.biUnion fun w _ => abs_eq_zero_lem_204 _ _ _ one_ne_zero).union hU).union
      (hU'.biUnion fun x hx => abs_eq_zero_lem_204 _ _ _ (hsq x hx))
  refine (hA.prod hB).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hc⟩
  simp only at hx hy hG hc
  unfold polynomialRingsDef_1168 at hG
  have hx1 : x + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hy1 : y + 1 ≠ 0 := by
    intro h
    have h' : 2 * x * y = 0 := by rw [← hG, h]; ring
    simp [hx, hy] at h'
  have hW : 2 * x / (x + 1) ^ 2 * (x + 1) ^ 2 = 2 * x := div_mul_cancel₀ _ (pow_ne_zero 2 hx1)
  rw [Set.mem_prod]
  rcases hc with hL | h_dvd_hyp_98 | h_dvd_hyp_98
  · refine ⟨Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion (x := 2 * x / (x + 1) ^ 2)
      hL ?_)), Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_biUnion
      (x := 2 * x / (x + 1) ^ 2) hL ?_))⟩
    · simp only [Set.mem_ofPred_eq]
      linear_combination hW
    · simp only [Set.mem_ofPred_eq]
      have h' : (x + 1) ^ 2 * (1 * y ^ 2 + (2 - 2 * x / (x + 1) ^ 2) * y + 1) = 0 := by
        linear_combination hG - y * hW
      exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero 2 hx1)
  · refine ⟨Set.mem_union_left _ (Set.mem_union_right _ h_dvd_hyp_98), Set.mem_union_right _
      (Set.mem_biUnion (x := x) ⟨h_dvd_hyp_98, fun h => hx1 (by rw [h]; ring)⟩ ?_)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG
  · refine ⟨Set.mem_union_right _
      (Set.mem_biUnion (x := y) ⟨h_dvd_hyp_98, fun h => hy1 (by rw [h]; ring)⟩ ?_),
      Set.mem_union_left _ (Set.mem_union_right _ h_dvd_hyp_98)⟩
    simp only [Set.mem_ofPred_eq]
    linear_combination hG

theorem witt_subspace_eq_lem_1930 {F : Type} [Field F] (s : Fin 4 → F) (π τ : Equiv.Perm (Fin 4))
    (c k x y x' y' : F) (hs : ∀ j, s (π j) = c * wittSubspaceDef_646 x y j)
    (hτ : ∀ j, wittSubspaceDef_646 x y (τ j) = k * wittSubspaceDef_646 x' y' j) :
    ∀ j, s ((π * τ) j) = (c * k) * wittSubspaceDef_646 x' y' j := by
  intro j
  rw [Equiv.Perm.mul_apply, hs, hτ, mul_assoc]

theorem witt_subspace_eq_lem_1536 {F : Type} [Field F] (x y : F) (hx : x ≠ 0) :
    ∀ j, wittSubspaceDef_646 x y (Equiv.swap 0 1 j) = x ^ 4 * wittSubspaceDef_646 x⁻¹ y j := by
  intro j
  fin_cases j <;> simp [wittSubspaceDef_646, Equiv.swap_apply_of_ne_of_ne] <;> field_simp <;> ring

theorem witt_subspace_prop_lem_300 {F : Type} [Field F] (x y : F) (hx : x ≠ 0) (hG : polynomialRingsDef_1168 x y) :
    polynomialRingsDef_1168 x⁻¹ y := by
  unfold polynomialRingsDef_1168 at hG ⊢
  have h : x⁻¹ + 1 = (x + 1) * x⁻¹ := by field_simp; ring
  rw [h, mul_pow, mul_right_comm, hG]
  field_simp

theorem witt_subspace_eq_lem_2654 {F : Type} [Field F] (x y : F) (h2 : (2 : F) ≠ 0) (hx : x ≠ 0)
    (hx1 : x + 1 ≠ 0) (hG : polynomialRingsDef_1168 x y) :
    ∀ j, wittSubspaceDef_646 x y ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) j) =
      (-(x + 1) ^ 4 / (2 * x ^ 2)) * wittSubspaceDef_646 y x j := by
  unfold polynomialRingsDef_1168 at hG
  intro j
  fin_cases j <;> simp [wittSubspaceDef_646, Equiv.swap_apply_of_ne_of_ne, Equiv.Perm.mul_apply] <;> field_simp
  all_goals linear_combination (-((x + 1) ^ 2 * (y + 1) ^ 2 + 2 * x * y)) * hG

theorem witt_subspace_exists_lem_150 {F : Type} [Field F] (x y : F) (hG : polynomialRingsDef_1168 x y) : polynomialRingsDef_1168 y x := by
  unfold polynomialRingsDef_1168 at hG ⊢
  linear_combination hG

theorem witt_subspace_exists_lem_172 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (c x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) (hG : polynomialRingsDef_1168 x y)
    (hs : ∀ j, s (σ j) = c * wittSubspaceDef_646 x y j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ polynomialRingsDef_1168 x' y' ∧
      ∀ j, s (π j) = c * wittSubspaceDef_646 x' y' j := by
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold polynomialRingsDef_1168 at hG
    rw [← hG, h]
    ring
  have hk : (-(x + 1) ^ 4 / (2 * x ^ 2)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hx1)) (mul_ne_zero h2 (pow_ne_zero _ hx))
  have h_le_hyp_13608 := witt_subspace_eq_lem_1930 s σ _ c _ x y y x hs (witt_subspace_eq_lem_2654 x y h2 hx hx1 hG)
  obtain ⟨k, rfl⟩ : ∃ k, σ k = i := ⟨σ.symm i, by simp⟩
  fin_cases k
  · exact ⟨σ, c, x, y, rfl, hc, hx, hy, hG, hs⟩
  · exact ⟨σ * Equiv.swap 0 1, c * x ^ 4, x⁻¹, y, by simp, mul_ne_zero hc (pow_ne_zero _ hx),
      inv_ne_zero hx, hy, witt_subspace_prop_lem_300 x y hx hG,
      witt_subspace_eq_lem_1930 s σ _ c _ x y x⁻¹ y hs (witt_subspace_eq_lem_1536 x y hx)⟩
  · exact ⟨_, _, y, x, by simp [Equiv.swap_apply_of_ne_of_ne], mul_ne_zero hc hk, hy, hx,
      witt_subspace_exists_lem_150 x y hG, h_le_hyp_13608⟩
  · exact ⟨_, _, y⁻¹, x, by simp [Equiv.swap_apply_of_ne_of_ne],
      mul_ne_zero (mul_ne_zero hc hk) (pow_ne_zero _ hy), inv_ne_zero hy, hx,
      witt_subspace_prop_lem_300 y x hy (witt_subspace_exists_lem_150 x y hG),
      witt_subspace_eq_lem_1930 s _ _ _ _ y x y⁻¹ x h_le_hyp_13608 (witt_subspace_eq_lem_1536 y x hy)⟩

theorem witt_subspace_exists_lem_96 {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (s : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (x y : F) (lam : K) (hx : x ≠ 0) (hy : y ≠ 0) (hl : lam ≠ 0)
    (hG : polynomialRingsDef_1168 (ι x) (ι y)) (hs : ∀ j, ι (s (σ j)) = lam * wittSubspaceDef_646 (ι x) (ι y) j) (i : Fin 4) :
    ∃ (π : Equiv.Perm (Fin 4)) (c x' y' : F), π 0 = i ∧ c ≠ 0 ∧ x' ≠ 0 ∧ y' ≠ 0 ∧ polynomialRingsDef_1168 x' y' ∧
      ∀ j, s (π j) = c * wittSubspaceDef_646 x' y' j := by
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' := congrArg ι h
    rw [map_ofNat, map_zero] at h'
    exact two_ne_zero h'
  have hι : Function.Injective ι := ι.injective
  have hG' : polynomialRingsDef_1168 x y := by
    unfold polynomialRingsDef_1168 at hG ⊢
    apply hι
    simp only [map_mul, map_pow, map_add, map_one, map_ofNat]
    exact hG
  have mvpoly_poly_coeff_eq_lem_106 : ∀ j, ι (wittSubspaceDef_646 x y j) = wittSubspaceDef_646 (ι x) (ι y) j := by
    intro j
    have h_step_hyp_10410 : ι 2 = 2 := map_ofNat ι 2
    fin_cases j <;> simp [wittSubspaceDef_646, h_step_hyp_10410]
  have hx1 : x + 1 ≠ 0 := by
    intro h
    apply mul_ne_zero (mul_ne_zero h2 hx) hy
    unfold polynomialRingsDef_1168 at hG'
    rw [← hG', h]
    ring
  have h3 : wittSubspaceDef_646 x y 3 ≠ 0 := by
    simp [wittSubspaceDef_646, hx1]
  have val_fld_4140 : lam = ι (s (σ 3) / wittSubspaceDef_646 x y 3) := by
    rw [map_div₀, hs 3, mvpoly_poly_coeff_eq_lem_106, mul_div_assoc, div_self, mul_one]
    rw [← mvpoly_poly_coeff_eq_lem_106]
    exact (map_ne_zero ι).2 h3
  have hsF : ∀ j, s (σ j) = s (σ 3) / wittSubspaceDef_646 x y 3 * wittSubspaceDef_646 x y j := by
    intro j
    apply hι
    rw [map_mul, ← val_fld_4140, mvpoly_poly_coeff_eq_lem_106, hs j]
  have hc : s (σ 3) / wittSubspaceDef_646 x y 3 ≠ 0 := by
    intro h
    apply hl
    rw [val_fld_4140, h, map_zero]
  exact witt_subspace_exists_lem_172 h2 s σ _ x y hx hy hc hG' hsF i

theorem witt_subspace_prop_of_prime_spectrum_val_lem_2 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (s : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (c x y : F) (i : Fin 4) (hπ : π 0 = i) (hc : c ≠ 0)
    (hs : ∀ j, s (π j) = c * wittSubspaceDef_646 x y j)
    (h : ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    IsValPrimeSpectrumNePred2 S (wittSubspaceDef_646 x y) := by
  intro v core_arithmetic_eq_lem_15176 heq
  have key : (Finset.univ.sup fun j => v.valuation F (s j)) =
      v.valuation F c * Finset.univ.sup fun j => v.valuation F (wittSubspaceDef_646 x y j) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      have hj : s j = c * wittSubspaceDef_646 x y (π.symm j) := by
        rw [← hs, Equiv.apply_symm_apply]
      rw [hj, map_mul]
      exact mul_le_mul_right
        (Finset.le_sup (f := fun j => v.valuation F (wittSubspaceDef_646 x y j)) (Finset.mem_univ _)) _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j => v.valuation F (wittSubspaceDef_646 x y j))
      rw [hj, ← map_mul, ← hs]
      exact Finset.le_sup (f := fun j => v.valuation F (s j)) (Finset.mem_univ (π j))
  apply h v core_arithmetic_eq_lem_15176
  rw [← hπ, hs 0, map_mul, heq, key, mul_left_comm]

theorem witt_subspace_eq_lem_438 {F : Type} [Field F] [CharZero F] (x y : F) (hy : y ≠ 0)
    (hG : polynomialRingsDef_1168 x y) :
    -x * (2 * x ^ 2 + 3 * x + 2) = ((x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y)) ^ 2 := by
  unfold polynomialRingsDef_1168 at hG
  have h_step_hyp_55360 : (2 * y) ≠ 0 := mul_ne_zero two_ne_zero hy
  rw [div_pow, eq_div_iff (pow_ne_zero 2 h_step_hyp_55360)]
  linear_combination (-((x + 1) ^ 2 * (y - 1) ^ 2 + 2 * x * y)) * hG

theorem val_eq_of_prime_spectrum_lem_38 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {z : F} (hz : z ≠ 0) : ∃ k : ℤ, v.valuation F z = WithZero.exp k :=
  ⟨WithZero.log (v.valuation F z), (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hz)).symm⟩

theorem val_exists_of_prime_spectrum_lem_4 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hG : polynomialRingsDef_1168 x y) (h2 : v.valuation F 2 = 1) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0) :
    (v.valuation F x < 1 → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (-(2 * m : ℤ)) ∧
      v.valuation F (wittSubspaceDef_646 x y 0) =
        WithZero.exp (-(8 * m : ℤ)) * Finset.univ.sup fun j => v.valuation F (wittSubspaceDef_646 x y j)) ∧
    (1 < v.valuation F x → ∃ m : ℕ, 0 < m ∧ v.valuation F x = WithZero.exp (2 * m : ℤ)) ∧
    (v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1 → ∃ m : ℕ, 0 < m ∧
      v.valuation F (2 * x ^ 2 + 3 * x + 2) = WithZero.exp (-(2 * m : ℤ))) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have hV3 : v.valuation F 3 ≤ 1 := by
    have h3 : (3 : F) = 1 + 2 := by norm_num
    rw [h3]
    exact Valuation.map_add_le _ (by rw [map_one]) h2.le
  have hsq := witt_subspace_eq_lem_438 x y hy hG
  have hs0 : (x + 1) ^ 2 * (y ^ 2 - 1) / (2 * y) ≠ 0 := by
    intro h
    have h0 : -x * (2 * x ^ 2 + 3 * x + 2) ≠ 0 := mul_ne_zero (neg_ne_zero.2 hx) hg
    rw [hsq, h] at h0
    exact h0 (by ring)
  obtain ⟨card_le_lem_444, hkx⟩ := val_eq_of_prime_spectrum_lem_38 v hx
  obtain ⟨convex_measure_eq_lem_6468, h_lt_hyp_224⟩ := val_eq_of_prime_spectrum_lem_38 v hg
  obtain ⟨sumDef_80, matrix_linear_exists_of_surj_lem⟩ := val_eq_of_prime_spectrum_lem_38 v hs0
  have hsum : card_le_lem_444 + convex_measure_eq_lem_6468 = 2 * sumDef_80 := by
    have h := congrArg (v.valuation F) hsq
    rw [map_pow, Valuation.map_mul, Valuation.map_neg, hkx, h_lt_hyp_224, matrix_linear_exists_of_surj_lem, ← WithZero.exp_add,
      ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    simpa [nsmul_eq_mul] using h
  have h_eq_hyp_4680 : v.valuation F (3 * x) ≤ WithZero.exp card_le_lem_444 := by
    rw [Valuation.map_mul, hkx]
    exact mul_le_of_le_one_left' hV3
  have hx2 : v.valuation F (2 * x ^ 2) = WithZero.exp (2 * card_le_lem_444) := by
    rw [Valuation.map_mul, map_pow, h2, one_mul, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]
    norm_num
  have hA : card_le_lem_444 < 0 → convex_measure_eq_lem_6468 = 0 := by
    intro hk
    have hlt : v.valuation F (2 * x ^ 2 + 3 * x) < v.valuation F 2 := by
      rw [h2]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [hx2, e0, WithZero.exp_lt_exp]; omega
      · exact lt_of_le_of_lt h_eq_hyp_4680 (by rw [e0, WithZero.exp_lt_exp]; exact hk)
    have h_step_hyp_8528 := Valuation.map_add_eq_of_lt_right _ hlt
    rw [h2, h_lt_hyp_224, e0, WithZero.exp_inj] at h_step_hyp_8528
    exact h_step_hyp_8528
  have hB : 0 < card_le_lem_444 → convex_measure_eq_lem_6468 = 2 * card_le_lem_444 := by
    intro hk
    have hlt : v.valuation F (3 * x + 2) < v.valuation F (2 * x ^ 2) := by
      rw [hx2]
      refine Valuation.map_add_lt _ ?_ ?_
      · exact lt_of_le_of_lt h_eq_hyp_4680 (by rw [WithZero.exp_lt_exp]; omega)
      · rw [h2, e0, WithZero.exp_lt_exp]; omega
    have h_step_hyp_8528 := Valuation.map_add_eq_of_lt_left _ hlt
    rw [← add_assoc, h_lt_hyp_224, hx2, WithZero.exp_inj] at h_step_hyp_8528
    exact h_step_hyp_8528
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun hlt => ?_⟩
  · have hk : card_le_lem_444 < 0 := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hA hk
    refine ⟨(-sumDef_80).toNat, by omega, ?_, ?_⟩
    · rw [hkx, WithZero.exp_inj]; omega
    have hx1 : v.valuation F     (x + 1) = 1 := by
      rw [Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]
    have h_step_hyp_25874 := congrArg (v.valuation F) (show (x + 1) ^ 2 * (y + 1) ^ 2 = 2 * x * y from hG)
    rw [Valuation.map_mul, map_pow, map_pow, hx1, one_pow, one_mul, Valuation.map_mul,
      Valuation.map_mul, h2,     one_mul] at h_step_hyp_25874
    obtain ⟨matrix_linear_eventually_of_submodule_lem_4, h_mvpoly_poly_hyp_4⟩ := val_eq_of_prime_spectrum_lem_38 v hy
    have hy1 : v.valuation F     y = 1 := by
      rcases lt_trichotomy matrix_linear_eventually_of_submodule_lem_4 0 with h | h | h
      · have hy' : v.valuation   F y < v.valuation F 1 := by
          rw [h_mvpoly_poly_hyp_4, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ hy', map_one, one_pow, hkx, h_mvpoly_poly_hyp_4,
          ← WithZero.exp_add,    e0, WithZero.exp_inj] at h_step_hyp_25874
        omega
      · rw [h_mvpoly_poly_hyp_4, h]; rfl
      · have hy' : v.valuation   F 1 < v.valuation F y := by
          rw [h_mvpoly_poly_hyp_4, map_one,  e0, WithZero.exp_lt_exp]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ hy', hkx, h_mvpoly_poly_hyp_4, ← WithZero.exp_add,
          ← WithZero.exp_nsmul,  WithZero.exp_inj, nsmul_eq_mul] at h_step_hyp_25874
        push_cast at h_step_hyp_25874
        omega
    have abs_sum_le_lem_246 : v.valuation F (wittSubspaceDef_646 x y 0) = WithZero.exp (4 * card_le_lem_444) := by
      simp only [wittSubspaceDef_646, Matrix.cons_val_zero]
      rw [Valuation.map_mul,     Valuation.map_mul, map_pow, map_pow, h2, hy1, hkx, one_pow,
        one_mul, mul_one, ←      WithZero.exp_nsmul, nsmul_eq_mul]
      norm_num
    have hv1 : v.valuation F     (wittSubspaceDef_646 x y 1) = 1 := by
      simp [wittSubspaceDef_646, h2, hy1]
    have matrix_linear_eq_lem_4296 : v.valuation F (wittSubspaceDef_646 x y 2) = 1 := by
      simp [wittSubspaceDef_646, hy1, hx1]
    have h_log_le_hyp_782 : v.valuation F (wittSubspaceDef_646 x y 3) = 1 := by
      simp [wittSubspaceDef_646, hx1]
    have hsup : (Finset.univ.sup fun j => v.valuation F (wittSubspaceDef_646 x y j)) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ => ?_) (hv1.symm.le.trans
        (Finset.le_sup (f :=     fun j => v.valuation F (wittSubspaceDef_646 x y j)) (Finset.mem_univ 1)))
      fin_cases j
      · simp only [Fin.zero_eta, abs_sum_le_lem_246, e0, WithZero.exp_le_exp]; omega
      · exact (show v.valuation  F (wittSubspaceDef_646 x y 1) ≤ 1 from hv1.le)
      · exact (show v.valuation  F (wittSubspaceDef_646 x y 2) ≤ 1 from matrix_linear_eq_lem_4296.le)
      · exact (show v.valuation  F (wittSubspaceDef_646 x y 3) ≤ 1 from h_log_le_hyp_782.le)
    rw [hsup, mul_one, abs_sum_le_lem_246,  WithZero.exp_inj]
    omega
  · have hk : 0 < card_le_lem_444 := by rw [hkx, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hg0 := hB hk
    refine ⟨(card_le_lem_444 / 2).toNat, by omega, ?_⟩
    rw [hkx, WithZero.exp_inj];  omega
  · have hk : convex_measure_eq_lem_6468 < 0 := by rw [h_lt_hyp_224, e0, WithZero.exp_lt_exp] at hlt; exact hlt
    have hx0 : card_le_lem_444 = 0 := by
      rcases lt_trichotomy card_le_lem_444 0 with h | h | h
      · have := hA h; omega
      · exact h
      · have := hB h; omega
    refine ⟨(-sumDef_80).toNat, by omega, ?_⟩
    rw [h_lt_hyp_224, WithZero.exp_inj]; omega

theorem fin_place_ideal_norm_le_of_prime_spectrum_val_lem {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) (k : ℕ) (hx : x ≠ 0) (h : v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have core_arithmetic_eq_lem_15176 : WithZero.exp (k : ℤ) ≤ v.valuation F x⁻¹ := by
    rw [map_inv₀]
    have h1 : WithZero.exp (k : ℤ) = (WithZero.exp (-(k : ℤ)))⁻¹ := by
      rw [WithZero.exp_neg, inv_inv]
    rw [h1]
    have coeff_ne_zero_of_val_lem : WithZero.exp (-(k : ℤ)) ≠ 0 := WithZero.exp_ne_zero
    exact (inv_le_inv₀ (zero_lt_iff.mpr coeff_ne_zero_of_val_lem) (zero_lt_iff.mpr h0)).mpr h
  have hN : (1 : NNReal) < (Ideal.absNorm v.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have artin_galois_eq_lem_782 : FinitePlace.mk v x⁻¹ =
      (WithZeroMulInt.toNNReal hN.ne_zero (v.valuation F x⁻¹) : ℝ) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  have hmono := (WithZeroMulInt.toNNReal_strictMono hN).monotone core_arithmetic_eq_lem_15176
  have matrix_linear_eq_lem_5150 : WithZeroMulInt.toNNReal hN.ne_zero (WithZero.exp (k : ℤ)) =
      (Ideal.absNorm v.asIdeal : NNReal) ^ k := by
    rw [WithZeroMulInt.toNNReal_neg_apply hN.ne_zero (x := WithZero.exp (k : ℤ))
      (by exact WithZero.coe_ne_zero)]
    exact zpow_natCast _ k
  rw [matrix_linear_eq_lem_5150] at hmono
  have hle : ((Ideal.absNorm v.asIdeal : ℝ)) ^ k ≤ FinitePlace.mk v x⁻¹ := by
    rw [artin_galois_eq_lem_782]; exact_mod_cast hmono
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    have : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast hN
    linarith
  calc (k : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      = Real.log ((Ideal.absNorm v.asIdeal : ℝ) ^ k) := by rw [Real.log_pow]
    _ ≤ Real.log (FinitePlace.mk v x⁻¹) := Real.log_le_log (pow_pos hpos k) hle
    _ ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
        rw [Real.posLog_apply]; exact le_max_right _ _

theorem log_height_le_of_prime_spectrum_val_lem {F : Type} [Field F] [NumberField F] (x : F) (k : ℕ)
    (P : HeightOneSpectrum (𝓞 F) → Prop) (hx : x ≠ 0)
    (hP : ∀ v, P v → v.valuation F x ≤ WithZero.exp (-(k : ℤ))) :
    (k : ℝ) * count_2 P ≤ logHeight₁ x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using zero_le_logHeight₁ x
  set g : FinitePlace F → ℝ := fun w => Real.posLog (w x⁻¹) with h_step_hyp_44526
  set f : FinitePlace F → ℝ := fun w =>
    if P w.maximalIdeal then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with h_step_hyp_3754
  have hfg : ∀ w, (k : ℝ) * f w ≤ g w := by
    intro w
    simp only [h_step_hyp_3754, h_step_hyp_44526]
    split_ifs with hp
    · have := fin_place_ideal_norm_le_of_prime_spectrum_val_lem w.maximalIdeal x k hx (hP _ hp)
      rwa [FinitePlace.mk_maximalIdeal] at this
    · simp [Real.posLog_nonneg]
  have h_finrank_le_hyp_114 : ∀ w, f w ≠ 0 → 0 < f w := by
    intro w hw
    simp only [h_step_hyp_3754] at hw ⊢
    split_ifs at hw ⊢ with hp
    · apply Real.log_pos
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    · exact absurd rfl hw
  have hgs : (Function.support g).Finite := by
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h1
    apply hw
    simp only [h_step_hyp_44526]
    rw [h1, Real.posLog_one]
  have matrix_eq_lem_1888 : (Function.support fun w => (k : ℝ) * f w).Finite := by
    refine hgs.subset ?_
    intro w hw
    simp only [Function.mem_support] at hw ⊢
    have h1 : 0 < f w := h_finrank_le_hyp_114 w (right_ne_zero_of_mul hw)
    have h2 := hfg w
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h3 : 0 < (k : ℝ) * f w := mul_pos hk' h1
    intro h0
    linarith
  have h_card_hyp_132 : count_2 P = ∑ᶠ w, f w := by
    unfold count_2
    simp_rw [finsum_eq_if]
    exact (finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F))).symm
  have h_mem_hyp_368 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  calc (k : ℝ) * count_2 P = ∑ᶠ w, (k : ℝ) * f w := by rw [h_card_hyp_132, mul_finsum]
    _ ≤ ∑ᶠ w, g w := finsum_le_finsum matrix_eq_lem_1888 hgs hfg
    _ ≤ logHeight₁ x⁻¹ := by
        rw [NumberField.logHeight₁_eq]
        linarith
    _ = logHeight₁ x := logHeight₁_inv x

theorem log_height_le_lem_126 (F : Type) [Field F] [NumberField F] :
    ∃ C : ℝ, ∀ x : F, logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + C := by
  refine ⟨2 * ((totalWeight F : ℝ) * Real.log 2) + 2 * logHeight₁ (2 : F) + logHeight₁ (3 : F),
    fun x => ?_⟩
  have e : (2 : F) * x ^ 2 + 3 * x + 2 = x * (2 * x + 3) + 2 := by ring
  rw [e]
  have h1 := logHeight₁_add_le (x * (2 * x + 3)) (2 : F)
  have h2 := logHeight₁_mul_le x (2 * x + 3)
  have h3 := logHeight₁_add_le (2 * x) (3 : F)
  have h4 := logHeight₁_mul_le (2 : F) x
  linarith

theorem witt_subspace_le_of_prime_spectrum_abs_lem {F : Type} [Field F] [NumberField F]
    (P Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : {v | Q v}.Finite) (h : ∀ v, P v → Q v) :
    count_2 P ≤ count_2 Q := by
  have hP : {v | P v}.Finite := hQ.subset fun v core_arithmetic_eq_lem_15176 => h v core_arithmetic_eq_lem_15176
  have hd : Disjoint {v | P v} ({v | Q v} \ {v | P v}) := Set.disjoint_sdiff_right
  have hu : {v | P v} ∪ ({v | Q v} \ {v | P v}) = {v | Q v} :=
    Set.union_sdiff_cancel fun v core_arithmetic_eq_lem_15176 => h v core_arithmetic_eq_lem_15176
  have e := finsum_mem_union
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hd hP
    (hQ.subset Set.sdiff_subset)
  rw [hu] at e
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | Q v} \ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith

theorem witt_subspace_le_of_prime_spectrum_abs_lem_2 {F : Type} [Field F] [NumberField F] (P Q : HeightOneSpectrum (𝓞 F) → Prop)
    (hP : {v | P v}.Finite) (hQ : {v | Q v}.Finite) :
    count_2 (fun v => P v ∨ Q v) ≤ count_2 P + count_2 Q := by
  have e := finsum_mem_union_inter
    (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal)) hP hQ
  have h0 : 0 ≤ ∑ᶠ (v) (_ : v ∈ {v | P v} ∩ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  change ∑ᶠ (v) (_ : v ∈ {v | P v} ∪ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ (v) (_ : v ∈ {v | P v}), Real.log (Ideal.absNorm v.asIdeal) +
      ∑ᶠ (v) (_ : v ∈ {v | Q v}), Real.log (Ideal.absNorm v.asIdeal)
  linarith

theorem prime_spectrum_val_abs_ne_lem_2 {F : Type} [Field F] [NumberField F] (x : F) (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v core_arithmetic_eq_lem_15176
  have h0 : 0 < v.valuation F x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
  rcases lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
  · right
    show 1 < v.valuation F x⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ h0).2 h
  · exact Or.inl h

theorem prime_spectrum_log_height_val_ne_zero_lem (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS : S.Finite) :
    ∃ C : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → polynomialRingsDef_1168 x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 → IsValPrimeSpectrumNePred2 S (wittSubspaceDef_646 x y) →
      count_2 (fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + C := by
  obtain ⟨C1, val_fld_5610⟩ := log_height_le_lem_126 F
  obtain ⟨A, hA⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1) := ⟨_, fun v => Iff.rfl⟩
  have h_step_hyp_352 : {v | A v}.Finite :=
    (hS.union (prime_spectrum_val_abs_ne_lem_2 (2 : F) two_ne_zero)).subset fun v core_arithmetic_eq_lem_15176 => (hA v).1 core_arithmetic_eq_lem_15176
  refine ⟨count_2 A + C1 / 2, ?_⟩
  intro x y hx hy hG hg h_dvd_hyp_98
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v core_arithmetic_eq_lem_15176 => by
    rw [hA, not_or, not_not] at core_arithmetic_eq_lem_15176; exact core_arithmetic_eq_lem_15176
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨CombinatoricsGraphNs1094, h_step_hyp_8710⟩ : ∃ CombinatoricsGraphNs1094 : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, CombinatoricsGraphNs1094 v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have h_le_hyp_776 : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_det_lt_hyp_2, hlt⟩ := (IsConvexMeasureExistsPred82 v).1 core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_2832, h2⟩ := hoff v h_det_lt_hyp_2
    obtain ⟨m, hm, hxm, h_val_hyp_110⟩ := (val_exists_of_prime_spectrum_lem_4 v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at h_val_hyp_110
      exact h_dvd_hyp_98 v h_mem_hyp_2832 h_val_hyp_110
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_det_lt_hyp_2, hlt⟩ := (hPl v).1 core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_2832, h2⟩ := hoff v h_det_lt_hyp_2
    obtain ⟨m, hm, hxm⟩ := (val_exists_of_prime_spectrum_lem_4 v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have h_eq_hyp_696 : ∀ v, CombinatoricsGraphNs1094 v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨h_det_lt_hyp_2, hlt⟩ := (h_step_hyp_8710 v).1 core_arithmetic_eq_lem_15176
    obtain ⟨h_mem_hyp_2832, h2⟩ := hoff v h_det_lt_hyp_2
    obtain ⟨m, hm, hgm⟩ := (val_exists_of_prime_spectrum_lem_4 v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have h_eq_hyp_2230 := log_height_le_of_prime_spectrum_val_lem x 4 Z hx h_le_hyp_776
  have h_step_hyp_54798 := log_height_le_of_prime_spectrum_val_lem x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have polyCoeffSumDef_2 := log_height_le_of_prime_spectrum_val_lem _ 2 CombinatoricsGraphNs1094 hg h_eq_hyp_696
  rw [logHeight₁_inv] at h_step_hyp_54798
  have hI := val_fld_5610 x
  have hxf := prime_spectrum_val_abs_ne_lem_2 x hx
  have h_step_hyp_11460 : {v | Z v}.Finite := hxf.subset fun v core_arithmetic_eq_lem_15176 => ne_of_lt ((IsConvexMeasureExistsPred82 v).1 core_arithmetic_eq_lem_15176).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v core_arithmetic_eq_lem_15176 => ne_of_gt ((hPl v).1 core_arithmetic_eq_lem_15176).2
  have hGf : {v | CombinatoricsGraphNs1094 v}.Finite :=
    (prime_spectrum_val_abs_ne_lem_2 _ hg).subset fun v core_arithmetic_eq_lem_15176 => ne_of_lt ((h_step_hyp_8710 v).1 core_arithmetic_eq_lem_15176).2
  have h_abs_eq_hyp_20 : {v | Pl v ∨ CombinatoricsGraphNs1094 v}.Finite := (hPf.union hGf).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  have h_abs_eq_hyp_24 : {v | Z v ∨ (Pl v ∨ CombinatoricsGraphNs1094 v)}.Finite := (h_step_hyp_11460.union h_abs_eq_hyp_20).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  have h_abs_eq_hyp_22 : {v | A v ∨ (Z v ∨ (Pl v ∨ CombinatoricsGraphNs1094 v))}.Finite := (h_step_hyp_352.union h_abs_eq_hyp_24).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ CombinatoricsGraphNs1094 v)) := by
    intro v core_arithmetic_eq_lem_15176
    by_cases h_det_lt_hyp_2 : A v
    · exact Or.inl h_det_lt_hyp_2
    right
    rcases core_arithmetic_eq_lem_15176 with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨h_det_lt_hyp_2, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((IsConvexMeasureExistsPred82 v).2 ⟨h_det_lt_hyp_2, hx1⟩)
      · refine Or.inr (Or.inr ((h_step_hyp_8710 v).2 ⟨h_det_lt_hyp_2, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := witt_subspace_le_of_prime_spectrum_abs_lem _ _ h_abs_eq_hyp_22 hcov
  have h2 := witt_subspace_le_of_prime_spectrum_abs_lem_2 A _ h_step_hyp_352 h_abs_eq_hyp_24
  have h3 := witt_subspace_le_of_prime_spectrum_abs_lem_2 Z _ h_step_hyp_11460 h_abs_eq_hyp_20
  have h4 := witt_subspace_le_of_prime_spectrum_abs_lem_2 Pl CombinatoricsGraphNs1094 hPf hGf
  push_cast at h_eq_hyp_2230 h_step_hyp_54798 polyCoeffSumDef_2
  linarith

def polyDef_62 : Polynomial ℤ :=
  Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
    + Polynomial.C 2 * Polynomial.X + Polynomial.C 0

theorem poly_eq_lem_68 : polyDef_62.map (Int.castRingHom ℚ) =
    Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 3 * Polynomial.X ^ 2
      + Polynomial.C 2 * Polynomial.X + Polynomial.C 0 := by
  simp [polyDef_62, Polynomial.C_ofNat]

theorem poly_separable_nat_deg_eq_lem : (polyDef_62.map (Int.castRingHom ℚ)).natDegree = 3 := by
  rw [poly_eq_lem_68]
  exact Polynomial.natDegree_cubic (by norm_num)

theorem poly_separable_coeff_le_lem : (polyDef_62.map (Int.castRingHom ℚ)).Separable := by
  rw [poly_eq_lem_68]
  refine ⟨Polynomial.C (-9 / 7) * Polynomial.X + Polynomial.C (-18 / 7),
    Polynomial.C (3 / 7) * Polynomial.X ^ 2 + Polynomial.C (15 / 14) * Polynomial.X
      + Polynomial.C (1 / 2), ?_⟩
  apply Polynomial.funext
  intro r
  simp
  ring

theorem poly_coeff_abs_le_lem_2 : ∀ i, |polyDef_62.coeff i| ≤ ((3 : ℕ) : ℤ) := by
  intro i
  simp only [polyDef_62, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs <;> (try omega) <;> norm_num

theorem poly_eq_lem_72 {F : Type} [Field F] [CharZero F] (x : F) :
    Polynomial.aeval x (polyDef_62.map (Int.castRingHom ℚ)) = x * (2 * x ^ 2 + 3 * x + 2) := by
  rw [poly_eq_lem_68]
  simp
  ring

theorem log_height_ne_zero_of_prime_spectrum_lem (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : IsSeparableCoeffNatDegLePred6 A) (F : Type) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    ∃ B : ℝ, ∀ x y : F, x ≠ 0 → y ≠ 0 → polynomialRingsDef_1168 x y → 2 * x ^ 2 + 3 * x + 2 ≠ 0 →
      IsValPrimeSpectrumNePred2 S (wittSubspaceDef_646 x y) → logHeight₁ x ≤ B := by
  obtain ⟨C, hC⟩ := prime_spectrum_log_height_val_ne_zero_lem F S hS
  have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨36 / 5 * (C + (finrank ℚ F : ℝ) *
    ((A polyDef_62.natDegree 3 (finrank ℚ F) 8 : ℝ) * (1 + Real.log |(discr F : ℝ)|))),
    fun x y hx hy hG hg hO => ?_⟩
  have h1 := hC x y hx hy hG hg hO
  have coeff_ne_zero_of_val_lem : Polynomial.aeval x (polyDef_62.map (Int.castRingHom ℚ)) ≠ 0 := by
    rw [poly_eq_lem_72]
    exact mul_ne_zero hx hg
  have h2 := hA polyDef_62 poly_separable_coeff_le_lem 3 (finrank ℚ F) 8 poly_coeff_abs_le_lem_2 F rfl x coeff_ne_zero_of_val_lem
  rw [poly_separable_nat_deg_eq_lem, poly_eq_lem_72] at h2
  unfold ht at h2
  have key := mul_le_mul_of_nonneg_right h2 h_lt_hyp_842.le
  rw [mul_assoc, div_mul_cancel₀ _ h_lt_hyp_842.ne', add_mul, div_mul_cancel₀ _ h_lt_hyp_842.ne'] at key
  have hc : ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 := by norm_num
  rw [hc] at key
  linarith

theorem abs_finite_lem {K : Type} [Field K] [CharZero K] (x : K) :
    {y : K | polynomialRingsDef_1168 x y}.Finite := by
  let q : Polynomial K := Polynomial.C ((x + 1) ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (x + 1) ^ 2 - 2 * x) * Polynomial.X + Polynomial.C ((x + 1) ^ 2)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ y, q.eval y = (x + 1) ^ 2 * (y + 1) ^ 2 - 2 * x * y := by
    intro y
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hq : q ≠ 0 := by
    intro h0
    have e0 := matrix_linear_eq_of_mvpoly_poly_lem_12 0
    have e1 := matrix_linear_eq_of_mvpoly_poly_lem_12 1
    rw [h0, Polynomial.eval_zero] at e0 e1
    have hx2 : (x + 1) ^ 2 = 0 := by linear_combination -e0
    have hx1 : x + 1 = 0 := by simpa using hx2
    have hx : x = -1 := by linear_combination hx1
    subst hx
    norm_num at e1
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq, polynomialRingsDef_1168] at hy
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, matrix_linear_eq_of_mvpoly_poly_lem_12]
  linear_combination hy

theorem abs_eq_zero_lem_76 {K : Type} [Field K] [CharZero K] :
    {x : K | 2 * x ^ 2 + 3 * x + 2 = 0}.Finite := by
  let q : Polynomial K := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X
    + Polynomial.C 2
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x, q.eval x = 2 * x ^ 2 + 3 * x + 2 := by
    intro x
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
  have hq : q ≠ 0 := by
    intro h0
    have e0 := matrix_linear_eq_of_mvpoly_poly_lem_12 0
    rw [h0, Polynomial.eval_zero] at e0
    norm_num at e0
  refine (q.roots.toFinset.finite_toSet).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hq, Polynomial.IsRoot.def, matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact hx


theorem abs_ne_zero_of_prime_spectrum_lem (A : ℕ → ℕ → ℕ → ℕ → ℕ) (hA : IsSeparableCoeffNatDegLePred6 A) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite) :
    {p : F × F | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ polynomialRingsDef_1168 p.1 p.2 ∧ IsValPrimeSpectrumNePred2 S (wittSubspaceDef_646 p.1 p.2)}.Finite := by
  obtain ⟨B, hB⟩ := log_height_ne_zero_of_prime_spectrum_lem A hA F S hS
  have hX : {x : F | logHeight₁ x ≤ B ∨ 2 * x ^ 2 + 3 * x + 2 = 0}.Finite :=
    ((NumberField.finite_setOfPred_logHeight₁_le F B).union abs_eq_zero_lem_76).subset
      fun x hx => hx
  refine (hX.biUnion fun x _ => (Set.finite_singleton x).prod (abs_finite_lem x)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, hG, hO⟩
  refine Set.mem_biUnion (x := x) ?_ (Set.mk_mem_prod rfl hG)
  by_cases hg : 2 * x ^ 2 + 3 * x + 2 = 0
  · exact Or.inr hg
  · exact Or.inl (hB x y hx hy hG hg hO)

theorem abs_exists_lem_278 {F K : Type} [Field F] [Field K] (ι : F →+* K) (T : Set (K × K))
    (hT : T.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧
      ∀ j, ι (s (σ j)) = lam * wittSubspaceDef_646 X Y j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ T).Finite := Set.finite_univ.prod hT
  refine Set.Finite.of_finite_image (f := fun (s : Fin 4 → F) (k : Fin 4) => ι (s k))
    ((hfin.image (fun q : Equiv.Perm (Fin 4) × (K × K) => fun k =>
      (wittSubspaceDef_646 q.2.1 q.2.2 (q.1.symm 0))⁻¹ * wittSubspaceDef_646 q.2.1 q.2.2 (q.1.symm k))).subset ?_) ?_
  · rintro _ ⟨s, ⟨h0, σ, X, Y, lam, hXY, hs⟩, rfl⟩
    refine ⟨(σ, (X, Y)), ⟨Set.mem_univ _, hXY⟩, ?_⟩
    have h_deriv_hyp_28 := hs (σ.symm 0)
    rw [Equiv.apply_symm_apply, h0, map_one] at h_deriv_hyp_28
    have hl : lam = (wittSubspaceDef_646 X Y (σ.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left h_deriv_hyp_28.symm
    funext k
    have hk := hs (σ.symm k)
    rw [Equiv.apply_symm_apply] at hk
    simp only [hk, hl]
  · intro a _ b _ hab
    funext k
    exact ι.injective (congrFun hab k)

theorem abs_exists_lem_288 {F : Type} [Field F] (G : Set (F × F)) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧
      ∀ j, s (π j) = c * wittSubspaceDef_646 p.1 p.2 j}.Finite := by
  have hfin : ((Set.univ : Set (Equiv.Perm (Fin 4))) ×ˢ G).Finite := Set.finite_univ.prod hG
  refine (hfin.image (fun q : Equiv.Perm (Fin 4) × (F × F) => fun k =>
      (wittSubspaceDef_646 q.2.1 q.2.2 (q.1.symm 0))⁻¹ * wittSubspaceDef_646 q.2.1 q.2.2 (q.1.symm k))).subset ?_
  rintro s ⟨h0, π, c, p, hp, hs⟩
  refine ⟨(π, p), ⟨Set.mem_univ _, hp⟩, ?_⟩
  have h_deriv_hyp_28 := hs (π.symm 0)
  rw [Equiv.apply_symm_apply, h0] at h_deriv_hyp_28
  have hc : c = (wittSubspaceDef_646 p.1 p.2 (π.symm 0))⁻¹ := eq_inv_of_mul_eq_one_left h_deriv_hyp_28.symm
  funext k
  have hk := hs (π.symm k)
  rw [Equiv.apply_symm_apply] at hk
  simp only [hk, hc]

theorem abs_exists_lem_164 {F K : Type} [Field F] [Field K] [CharZero K] (ι : F →+* K) (T : Set (K × K))
    (G : Set (F × F)) (hT : T.Finite) (hG : G.Finite) :
    {s : Fin 4 → F | s 0 = 1 ∧ (∀ j, s j ≠ 0) ∧
      ((∃ (σ : Equiv.Perm (Fin 4)) (X Y lam : K), (X, Y) ∈ T ∧ ∀ j, ι (s (σ j)) = lam * wittSubspaceDef_646 X Y j) ∨
        ∃ (π : Equiv.Perm (Fin 4)) (c : F) (p : F × F), p ∈ G ∧ ∀ j, s (π j) = c * wittSubspaceDef_646 p.1 p.2 j)}.Finite := by
  refine ((abs_exists_lem_278 ι T hT).union (abs_exists_lem_288 G hG)).subset ?_
  rintro s ⟨h0, -, h | h⟩
  · exact Or.inl ⟨h0, h⟩
  · exact Or.inr ⟨h0, h⟩

end WittSubspaceNs1092

theorem WittSubspaceNs1092 : IsAbelianHeightsEqPred382 := by
  intro A hA F _ _ S i hS
  refine (WittSubspaceNs1092.abs_exists_lem_164 (algebraMap F (AlgebraicClosure F)) _ _
    (WittSubspaceNs1092.abs_ne_zero_lem_98 (AlgebraicClosure F))
    (WittSubspaceNs1092.abs_ne_zero_of_prime_spectrum_lem A hA F S hS)).subset ?_
  rintro s ⟨h0, hP, hY, hloc⟩
  have coeff_ne_zero_of_val_lem : ∀ j, algebraMap F (AlgebraicClosure F) (s j) ≠ 0 := fun j =>
    (map_ne_zero _).2 (hP.2.1 j)
  obtain ⟨σ, X, Y, lam, hX, h_mem_hyp_2608, hl, hG, hs⟩ := WittSubspaceNs1092.witt_subspace_exists_lem_128 _ _ coeff_ne_zero_of_val_lem hY
  refine ⟨h0, hP.2.1, ?_⟩
  have hF : ∀ j, lam * WittSubspaceNs1092.wittSubspaceDef_646 X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)) :=
    fun j => ⟨s (σ j), hs j⟩
  rcases WittSubspaceNs1092.witt_subspace_eq_zero_lem_234 _ X Y lam hX h_mem_hyp_2608 hl hG hF with hW | hL
  · obtain ⟨hx, hy⟩ := WittSubspaceNs1092.witt_subspace_mem_lem_632 _ X Y lam hX h_mem_hyp_2608 hl hG hF hW
    by_cases hE : X ^ 8 = 1 ∨ Y ^ 8 = 1
    · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, h_mem_hyp_2608, hG, Or.inr hE⟩, hs⟩
    · rw [not_or] at hE
      obtain ⟨x, rfl⟩ := hx.resolve_right hE.1
      obtain ⟨y, rfl⟩ := hy.resolve_right hE.2
      obtain ⟨π, c, x', y', hπ, hc, hx', hy', hg, hs'⟩ := WittSubspaceNs1092.witt_subspace_exists_lem_96 _ s σ x y lam
        (by rintro rfl; exact hX (map_zero _)) (by rintro rfl; exact h_mem_hyp_2608 (map_zero _)) hl hG hs i
      exact Or.inr ⟨π, c, (x', y'),
        ⟨hx', hy', hg, WittSubspaceNs1092.witt_subspace_prop_of_prime_spectrum_val_lem_2 S s π c x' y' i hπ hc hs' hloc⟩, hs'⟩
  · exact Or.inl ⟨σ, X, Y, lam, ⟨hX, h_mem_hyp_2608, hG, Or.inl hL⟩, hs⟩

end Arithmetic2.LevelSeven.Field
