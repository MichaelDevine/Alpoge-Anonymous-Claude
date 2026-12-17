module
public import Proofs.NumberField.NumberFieldMvpolyCard6

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs1452
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_6479

section Value
variable {G : ℕ → ℕ} {g₁ : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} (z : AuxStruct13 K F)

private theorem aux_eq_lem_12001 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem aux_eq_lem_10059 : z.val 1 = 1 := by rw [aux_eq_lem_12001 z (one_mem _)]; exact map_one z.φ

private theorem aux_eq_zero_lem_891 : z.val 0 = 0 := by rw [aux_eq_lem_12001 z (zero_mem _)]; exact map_zero z.φ

private theorem aux_eq_lem_4885 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [aux_eq_lem_12001 z ha, aux_eq_lem_12001 z hc, aux_eq_lem_12001 z (mul_mem ha hc), ← map_mul]; rfl

private theorem aux_lem_6743 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← aux_eq_lem_4885 z ha ha', mul_inv_cancel₀ h0, aux_eq_lem_10059]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem aeval_eq_of_mvpoly_lem_124 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_step_40291 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_step_40291 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_step_40291 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_step_40291 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_step_40291) = fun i => z.val (ξ i) := funext fun i => (aux_eq_lem_12001 z (hξ i)).symm
  rw [aux_eq_lem_12001 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem aux_mem_lem_1526 (hG : aux_sym_8606 G) (hz : auxDef_12161 (G g₁) y z) {c : K} (hc : aux_sym_9536 g₁ y c) :
    c ∈ z.A := by
  have hg : g₁ ≤ G g₁ := by
    have h1 : g₁ < (g₁ + 2) ^ (g₁ + 2) :=
      lt_of_lt_of_le (by omega : g₁ < g₁ + 2) (Nat.le_self_pow (by omega) _)
    exact (h1.trans_le (hG.2 g₁)).le
  obtain ⟨H, hH, ⟨hd, hs⟩, aux_sym_6589⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, aux_sym_6589⟩

theorem aux_eq_lem_3892 (hG : aux_sym_8606 G) (hz : auxDef_12161 (G g₁) y z) {a c : K}
    (ha : aux_sym_9536 g₁ y a) (hc : aux_sym_9536 g₁ y c) : z.val (a * c) = z.val a * z.val c :=
  aux_eq_lem_4885 z (aux_mem_lem_1526 z hG hz ha) (aux_mem_lem_1526 z hG hz hc)

theorem aux_ne_zero_lem_179 (hG : aux_sym_8606 G) (hz : auxDef_12161 (G g₁) y z) {c : K}
    (hc : aux_sym_9536 g₁ y c) (hci : aux_sym_9536 g₁ y c⁻¹) (h0 : c ≠ 0) :
    z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 :=
  aux_lem_6743 z (aux_mem_lem_1526 z hG hz hc) (aux_mem_lem_1526 z hG hz hci) h0

end Value

section AuxNs2209
variable {F : Type} [Field F] [NumberField F]

private theorem le_of_place_lem_116 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

omit [NumberField F] in
private theorem eq_of_place_lem_18 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem eq_of_place_lem_84 (w : FinitePlace F) (S : ℝ) : aux_decl_754 w.1 S = 1 := by
  have h : IsNonarchimedean (w.1 : F → ℝ) := fun a b => FinitePlace.add_le w a b
  simp only [aux_decl_754, h, ite_true]

omit [NumberField F] in
theorem eq_of_place_lem_99 (w : InfinitePlace F) (S : ℝ) : aux_decl_754 w.1 S = S := by
  suffices hn : ¬ IsNonarchimedean (w.1 : F → ℝ) by simp only [aux_decl_754, hn, ite_false]
  intro h
  have h1 := h 1 1
  have h2 : w.1 ((1 : F) + 1) = 2 := by
    have := eq_of_place_lem_18 w 2
    norm_num at this
    rw [one_add_one_eq_two]
    exact this
  rw [h2, map_one, max_self] at h1
  norm_num at h1

omit [NumberField F] in
theorem le_of_place_lem_121 (w : InfinitePlace F) {S R N : ℕ} (hS : S ≤ R) (hN : 0 < N)
    {a X : ℝ} (hX : 0 ≤ X) (h : w (N : F) * a ≤ aux_decl_754 w.1 S * X) : a ≤ R * X := by
  rw [eq_of_place_lem_99, eq_of_place_lem_18] at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSR : (S : ℝ) * X ≤ R * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hX
  rcases le_or_gt 0 a with ha | ha
  · nlinarith
  · nlinarith

private theorem le_of_place_lem_14 (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_step_44574 : N ≤ S) :
    w (S.factorial : F) ≤ w (N : F) := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN h_step_44574
  rw [hq, Nat.cast_mul, map_mul]
  calc w (N : F) * w (q : F) ≤ w (N : F) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_place_lem_116 w q) (apply_nonneg _ _)
    _ = w (N : F) := mul_one _

theorem le_of_place_lem_118 (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_step_44574 : N ≤ S)
    {a X : ℝ} (ha : 0 ≤ a) (h : w (N : F) * a ≤ aux_decl_754 w.1 S * X) : w (S.factorial : F) * a ≤ X := by
  rw [eq_of_place_lem_84, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (le_of_place_lem_14 w hN h_step_44574) ha).trans h

theorem eq_of_place_lem_67 (w : FinitePlace F) {S : ℕ} (h : w (S.factorial : F) = 1)
    {N : ℕ} (hN : 0 < N) (h_step_44574 : N ≤ S) : w (N : F) = 1 :=
  le_antisymm (le_of_place_lem_116 w N) (h ▸ le_of_place_lem_14 w hN h_step_44574)

end AuxNs2209

private theorem aeval_eq_of_mvpoly_lem_132 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) :
    aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
theorem aeval_ne_zero_of_number_field_place_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K} (aux_sym_2965 : AuxNs302 P T g₁ m k u f) {F : Type}
    [Field F] [NumberField F] (z : AuxStruct13 P.K F) (hz : auxDef_12161 (G g₁) (P.x ∘ T) z)
    (w : FinitePlace F) (hD : ¬ AuxNs6103.numberFieldPlaceAevalDef_2 P (fun b => z.val (P.x b)) w) (b : Fin (P.M + 1))
    (hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) :
    ∃ j, aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 ∧
      w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹) ≤ 1 := by
  set y : Fin (P.M + 1) → F := fun b' => z.val (P.x b') with hy
  have hmem : ∀ {c : P.K}, aux_sym_9536 g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    aux_mem_lem_1526 z hG hz hc
  obtain ⟨j, hj⟩ : ∃ j, ∀ b', w (y b') ^ P.deg j ≤ w (aeval y (P.g j)) := by
    simpa only [AuxNs6103.numberFieldPlaceAevalDef_2, not_forall, not_exists, not_lt] using hD
  have hyb : 1 ≤ w (y b) := by
    have h0 := hb 0
    rwa [P.x_zero, aux_eq_lem_10059, map_one] at h0
  have h_step_44736 : y b ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    norm_num at hyb
  have hinv : z.val (P.x b)⁻¹ = (y b)⁻¹ :=
    (aux_lem_6743 z (hmem (aux_sym_2965.coord b).1) (hmem (aux_sym_2965.coord b).2) (P.x_ne b)).1
  have h_step_28292 : ∀ i, z.val (P.x i / P.x b) = (y b)⁻¹ * y i := fun i => by
    rw [div_eq_mul_inv, aux_eq_lem_4885 z (hmem (aux_sym_2965.coord i).1) (hmem (aux_sym_2965.coord b).2), hinv, mul_comm]
  have aux_sym_1515 :
      z.val (aeval (fun i => P.x i / P.x b) (P.g j)) = (y b)⁻¹ ^ P.deg j * aeval y (P.g j) := by
    rw [aeval_eq_of_mvpoly_lem_124 z _ (fun i => hmem (aux_sym_2965.ratio i b)) (P.g j)]
    simp only [h_step_28292]
    exact aeval_eq_of_mvpoly_lem_132 (P.homogeneous j) _ y
  have aux_sym_3753 : 1 ≤ w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))) := by
    rw [aux_sym_1515, map_mul, map_pow, map_inv₀]
    have hpos : 0 < w (y b) ^ P.deg j := pow_pos (lt_of_lt_of_le one_pos hyb) _
    rw [inv_pow, ← div_eq_inv_mul, one_le_div hpos]
    exact hj b
  have aux_sym_8036 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 := by
    intro h
    rw [h, aux_eq_zero_lem_891, map_zero] at aux_sym_3753
    norm_num at aux_sym_3753
  refine ⟨j, aux_sym_8036, ?_⟩
  rw [(aux_ne_zero_lem_179 z hG hz (aux_sym_2965.form j b).1 (aux_sym_2965.form j b).2 aux_sym_8036).1, map_inv₀]
  exact inv_le_one_of_one_le₀ aux_sym_3753

end aux_sym_5167.AuxNs890.AuxNs1452
