module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open Finset

namespace AuxNs6447

section AuxNs6858

variable {R M : Type} [CommRing R] [Algebra ℚ R] (S : AuxNs4650 R M)

theorem aux_mem_lem_26 {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} (h : a ∈ S.V α ρ) (hα : α = α') (hρ : ρ ≤ ρ') :
    a ∈ S.V α' ρ' :=
  hα ▸ S.mono α ρ ρ' hρ h

theorem aux_mem_lem_2316 {a : R} (h : a ∈ S.V 0 0) (m : ℕ) : a ^ m ∈ S.V 0 0 := by
  induction m with
  | zero => simpa using S.one_mem
  | succ m ih => simpa [pow_succ] using S.mul_mem 0 0 0 0 _ _ ih h

end AuxNs6858

section Poly

variable {A M J : Type} [CommRing A] [Algebra ℚ A] {S : AuxNs4650 A M} {wt : J → M → ℤ}
  {S' : AuxNs4650 (MvPolynomial J A) M}

theorem aux_mem_lem_841 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : MvPolynomial.C x ∈ S'.V α ρ := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_C]
  split_ifs with hβ
  · subst hβ
    simpa using h
  · exact zero_mem _

theorem aux_mem_lem_1690 (hS' : ∀ α ρ H, H ∈ S'.V α ρ ↔ S.Poly wt H α ρ) (j : J) :
    MvPolynomial.X j ∈ S'.V (-wt j) 0 := by
  classical
  rw [hS']
  intro β
  rw [MvPolynomial.coeff_X]
  split_ifs with hβ
  · subst hβ
    simpa using S.one_mem
  · exact zero_mem _

end Poly

section Series

variable {A M : Type} [CommRing A] [Algebra ℚ A] {S : AuxNs4650 A M} {s : ℕ}
  {S' : AuxNs4650 (PowerSeries A) M}

theorem power_series_mem_lem (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.AuxNs347 s f α ρ) {x : A} {α : M → ℤ} {ρ : ℝ}
    (h : x ∈ S.V α ρ) : PowerSeries.C x ∈ S'.V α ρ := by
  rw [hS']
  intro m
  rw [PowerSeries.coeff_C]
  split_ifs with hm
  · subst hm
    simpa using h
  · exact zero_mem _

theorem aux_mem_lem_108 (hS' : ∀ α ρ f, f ∈ S'.V α ρ ↔ S.AuxNs347 s f α ρ) {a : A} (h : a ∈ S.V 0 0) :
    powerSeriesDef_32 a ∈ S'.V 0 0 := by
  rw [hS']
  intro m
  rw [powerSeriesDef_32, PowerSeries.coeff_mk]
  exact S.mono _ _ _ (by positivity) (Submodule.smul_mem _ _ (aux_mem_lem_2316 S h m))

theorem power_series_eq_lem_20 (a : A) : PowerSeries.constantCoeff (powerSeriesDef_32 a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesDef_32, PowerSeries.coeff_mk]
  simp

end Series

section AuxNs5165

variable {B ι J : Type} [CommRing B] [Fintype ι] [DecidableEq ι] [Fintype J]

theorem det_of_matrix_lem_10 (x : B) (Z Z' : Matrix ι ι B) (h : ∀ a b, x ∣ Z a b - Z' a b) : x ∣ Z.det - Z'.det := by
  have e : ∀ y z : B, x ∣ y - z ↔
      Ideal.Quotient.mk (Ideal.span {x}) y = Ideal.Quotient.mk (Ideal.span {x}) z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact (e _ _).1 (h a b)

theorem matrix_det_mem_lem_3 (x θ κ : B) (γ δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ)
    (h : ∀ l, ∀ j < n, x ∣ θ * γ l j - κ * δ l j) :
    x ∣ θ ^ Fintype.card ι * (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j).det -
      κ ^ Fintype.card ι * (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det := by
  rw [← Matrix.det_smul, ← Matrix.det_smul]
  apply det_of_matrix_lem_10
  intro a b
  have hsum : ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b =
      θ * ∑ l, ∑ j ∈ range n, γ l j * W l j a b - κ * ∑ l, ∑ j ∈ range n, δ l j * W l j a b := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, sub_mul, mul_assoc]
  have h_step_1308 : (θ • (κ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, γ l j • W l j)) a b -
      (κ • (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j)) a b =
      ∑ l, ∑ j ∈ range n, (θ * γ l j - κ * δ l j) * W l j a b := by
    rw [hsum]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
    ring
  rw [h_step_1308]
  exact Finset.dvd_sum fun l _ => Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (h l j (Finset.mem_range.1 hj)) _

theorem det_eq_lem_57 (θ : PowerSeries B) (δ : J → ℕ → PowerSeries B)
    (W : J → ℕ → Matrix ι ι (PowerSeries B)) (n : ℕ) (hθ : PowerSeries.constantCoeff θ = 1)
    (hδ : ∀ l, ∀ j < n, PowerSeries.constantCoeff (δ l j) = 0) :
    PowerSeries.constantCoeff (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det = 1 := by
  have aux_sym_5060 : (PowerSeries.constantCoeff (R := B)).mapMatrix
      (θ • (1 : Matrix ι ι _) + ∑ l, ∑ j ∈ range n, δ l j • W l j) = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, map_add, map_mul, map_sum, hθ, one_mul]
    rw [Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j hj => by
      rw [hδ l j (Finset.mem_range.1 hj), zero_mul], add_zero]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [RingHom.map_det, aux_sym_5060, Matrix.det_one]

end AuxNs5165

section Quotient

variable {B : Type} [CommRing B]

theorem aux_lem_26487 (x : B) {K Θ N₀ h_step_22076 c E₀ h_step_38048 T₀ h_step_50218 f h_step_42486 h_step_54303 h_step_46270 h_step_13225 : B} (hK : IsUnit K) (hN : IsUnit N₀)
    (h₁ : x ∣ h_step_22076 * h_step_42486 - h_step_38048 * h_step_50218) (h₂ : x ∣ N₀ * h_step_54303 - E₀ * T₀) (h₃ : x ∣ Θ * h_step_42486 - K * h_step_46270)
    (h₄ : x ∣ Θ * h_step_54303 - K * h_step_13225) (h₅ : h_step_50218 = f * T₀) (h₆ : h_step_22076 = c * N₀) :
    x ∣ h_step_38048 * h_step_13225 * f - c * h_step_46270 * E₀ := by
  set π := Ideal.Quotient.mk (Ideal.span {x})
  have e : ∀ y z : B, x ∣ y - z ↔ π y = π z := fun y z => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  rw [e] at h₁ h₂ h₃ h₄ ⊢
  have hu : IsUnit (π K * π N₀) := (hK.map π).mul (hN.map π)
  apply_fun π at h₅ h₆
  simp only [map_mul] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  apply hu.mul_left_cancel
  linear_combination (-(π h_step_38048 * π f * π N₀)) * h₄ + (π Θ * π h_step_38048 * π f) * h₂ - (π Θ * π h_step_38048 * π E₀) * h₅ -
    (π Θ * π E₀) * h₁ + (π E₀ * π h_step_22076) * h₃ + (π E₀ * π K * π h_step_46270) * h₆

end Quotient

theorem det_lem_55 (h_step_24698 : matrixDetSumDef_12) {B M ι J : Type} [CommRing B] [Algebra ℚ B] [Fintype ι] [DecidableEq ι]
    [Fintype J] (S : AuxNs4650 B M) (θ : B) (δ : J → ℕ → B) (W : J → ℕ → Matrix ι ι B) (n : ℕ) (r : ℝ)
    (wt : J → ℕ → M → ℤ) (hθ : θ ∈ S.V 0 r) (hδ : ∀ l, ∀ j < n, δ l j ∈ S.V (-wt l j) r)
    (hW : ∀ l j a b, W l j a b ∈ S.V (wt l j) 3) :
    (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j).det ∈ S.V 0 (Fintype.card ι * (r + 3)) := by
  have h_step_1308 : ∀ a b, (θ • (1 : Matrix ι ι B) + ∑ l, ∑ j ∈ range n, δ l j • W l j) a b ∈ S.V 0 (r + 3) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine add_mem ?_ (sum_mem fun l _ => sum_mem fun j hj => ?_)
    · have h₁ : (1 : Matrix ι ι B) a b ∈ S.V 0 0 := by
        rw [Matrix.one_apply]
        split_ifs
        · exact S.one_mem
        · exact zero_mem _
      exact aux_mem_lem_26 S (S.mul_mem _ _ _ _ _ _ hθ h₁) (by simp) (by norm_num)
    · exact aux_mem_lem_26 S (S.mul_mem _ _ _ _ _ _ (hδ l j (mem_range.1 hj)) (hW l j a b)) (by simp) le_rfl
  have h := h_step_24698 B M S ι _ 0 0 (fun _ => r + 3) 0 fun a b => aux_mem_lem_26 S (h_step_1308 a b) (by simp) (by simp)
  exact aux_mem_lem_26 S h (by simp) (le_of_eq (by simp; ring))

end AuxNs6447

open AuxNs6447 in
theorem aux_lem_1830 : AuxNs6447 := by
  classical
  intro h_step_39889 h_step_9196 h_step_24698 h_step_7441 h_step_28819 h_step_39576 h_step_35283 k K _ _ _ _ hK 𝓑 ι M _ _ _ P p
  obtain ⟨Γ, A, W, κ, γ, χ, hB, aux_sym_2075, hsize⟩ := h_step_39889 k K hK 𝓑 ι M P p (Fintype.card 𝓑.AuxNs73)
  obtain ⟨⟨T, hT, -⟩, -⟩ := h_step_9196 k K 𝓑 ι P
  have hmul : ∀ x y : P.L, mvpolyPowerSeriesDef P p (x * y) = mvpolyPowerSeriesDef P p x * mvpolyPowerSeriesDef P p y := by
    have h_step_8167 : ∀ x, mvpolyPowerSeriesDef P p x = PowerSeries.map (MvPolynomial.aeval fun a =>
        ∑ j, MvPolynomial.C (aux_sym_317 P (.inr (p j)) a) * MvPolynomial.X j).toRingHom (T x) := by
      intro x
      ext m
      simp [mvpolyPowerSeriesDef, aux_sym_6637, PowerSeries.coeff_map, hT]
    intro x y
    rw [h_step_8167, h_step_8167, h_step_8167, map_mul, map_mul]
  have ht : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have hN₀ : aux_decl_270 P 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    rw [Nat.cast_zero, zero_sub, neg_ne_zero, map_ne_zero]
    exact ht
  have hκ : IsUnit κ := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hB.const]; exact isUnit_one)
  have h_step_41139 : ∀ l j, PowerSeries.constantCoeff (γ l j) = 0 := by
    intro l j
    obtain ⟨q, hq⟩ := hB.principal 1 l j
    have hT₀ : PowerSeries.constantCoeff
        (powerSeriesDef_25 (MvPolynomial.X l : MvPolynomial M P.L) (j + 1 + 0)) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeriesDef_25, PowerSeries.coeff_monomial]
      simp
    have h := congrArg PowerSeries.constantCoeff hq
    rw [Finset.sum_range_one, map_sub, map_mul, hT₀, mul_zero, sub_zero, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow one_ne_zero, zero_mul] at h
    exact h
  refine ⟨Γ ∪ (range (Fintype.card 𝓑.AuxNs73 + 1)).image fun e => aux_decl_270 P e / aux_decl_270 P 0, fun η hη => ?_⟩
  set s : ℕ := ⌈8 / η⌉₊ + 1 with hs
  set c : ℝ := 1 + (𝓑.m + 1) * (Fintype.card M * 9 * s + 3) with hc
  refine ⟨⌈4 * c / η⌉₊, fun e he D hD S hS => ?_⟩
  have h_step_1760 : FinsetStruct5 P p Γ S :=
    ⟨fun g hg => hS.aux_sym_4185 g (Finset.mem_union_left _ hg), hS.aux_sym_7139, hS.diff⟩
  obtain ⟨hA, hW⟩ := hsize S h_step_1760
  obtain ⟨S', hS'⟩ := h_step_7441 P.L M S M fun i => Pi.single i 1
  obtain ⟨S'', hS''⟩ := h_step_28819 (MvPolynomial M P.L) M S' s
  have hX : ∀ i, MvPolynomial.X i ∈ S'.V (Pi.single i (-1)) 0 := fun i => by
    simpa [Pi.single_neg] using aux_mem_lem_1690 hS' i
  obtain ⟨θ, δ, hθ₀, hθs, hδ⟩ := h_step_39576 (MvPolynomial M P.L) M S' MvPolynomial.X
    (fun l j i j' => MvPolynomial.C (A l j i j')) κ γ χ 3 s (2 * D) (Nat.succ_pos _) hB hX
    (fun l k i j => aux_mem_lem_841 hS' (aux_mem_lem_26 S (hA l k i j) rfl (by norm_num)))
  have hθ : θ ∈ S''.V 0 (Fintype.card M * 9 * s) :=
    (hS'' _ _ _).2 fun m => aux_mem_lem_26 S' (hθs m) rfl (le_of_eq (by push_cast; ring))
  have h_step_353 : ∀ l, ∀ j < 2 * D, δ l j ∈ S''.V (-Pi.single l ((j : ℤ) + 1)) (Fintype.card M * 9 * s) :=
    fun l j hj => (hS'' _ _ _).2 fun m =>
      aux_mem_lem_26 S' ((hδ l j hj).1 m) (by rw [← Pi.single_neg]) (le_of_eq (by push_cast; ring))
  have hδ₀ : ∀ l, ∀ j < 2 * D, PowerSeries.constantCoeff (δ l j) = 0 := by
    intro l j hj
    obtain ⟨q, hq⟩ := (hδ l j hj).2
    have h := congrArg PowerSeries.constantCoeff hq
    rw [map_sub, map_mul, map_mul, hθ₀, h_step_41139, hB.const, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega), zero_mul] at h
    linear_combination -h
  have aux_sym_6395 : ∀ e' ≤ Fintype.card 𝓑.AuxNs73, (θ • (1 : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) _) +
      ∑ l, ∑ j ∈ range (2 * D), δ l j • (W e' l j).map fun a => PowerSeries.C (MvPolynomial.C a)).det ∈
      S''.V 0 ((𝓑.m + 1) * (Fintype.card M * 9 * s + 3)) := fun e' aux_sym_7719 =>
    aux_mem_lem_26 S'' (det_lem_55 h_step_24698 S'' θ δ _ (2 * D) _ (fun l j => Pi.single l ((j : ℤ) + 1)) hθ h_step_353
      fun l j a b => by simpa using power_series_mem_lem hS'' (aux_mem_lem_841 hS' (hW e' aux_sym_7719 l j a b))) rfl
      (le_of_eq (by simp))
  have aux_sym_4200 : ∀ e' : ℕ, powerSeriesDef_32 (∑ i, MvPolynomial.C (((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹) *
      MvPolynomial.X i) ∈ S''.V 0 0 := by
    intro e'
    refine aux_mem_lem_108 hS'' (sum_mem fun i _ => ?_)
    have hinv : ((e' : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 := by
      have hmem : (e' : P.L) - P.x (.inr (p i)) 𝓑.t ∈ P.aux_sym_60 (insert (.inr (p i)) (Set.range Sum.inl)) :=
        sub_mem (natCast_mem _ e') (IntermediateField.subset_adjoin _ _
          (Set.mem_biUnion (Set.mem_insert _ _) ⟨𝓑.t, rfl⟩))
      have h := neg_mem (hS.aux_sym_7139 i _ hmem)
      rw [map_sub, Derivation.map_natCast, P.fld_2950] at h
      simp only [↓reduceIte, 𝓑.fld_969, map_one] at h
      convert h using 1
      ring
    exact aux_mem_lem_26 S' (S'.mul_mem _ _ _ _ _ _ (aux_mem_lem_841 hS' hinv) (hX i))
      (by rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]) (by norm_num)
  have hφ : aux_decl_270 P e / aux_decl_270 P 0 ∈ S.V 0 1 :=
    hS.aux_sym_4185 _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_of_le he))))
  have hP := S''.mul_mem _ _ _ _ _ _ (S''.mul_mem _ _ _ _ _ _ (power_series_mem_lem hS'' (aux_mem_lem_841 hS' hφ))
    (aux_sym_6395 e he)) (aux_sym_4200 0)
  have hQ := S''.mul_mem _ _ _ _ _ _ (aux_sym_4200 e) (aux_sym_6395 0 (Nat.zero_le _))
  have h_step_3933 : IsUnit (PowerSeries.C (MvPolynomial.C (aux_decl_270 P 0)) : PowerSeries (MvPolynomial M P.L)) :=
    ((isUnit_iff_ne_zero.2 hN₀).map _).map _
  have key := aux_lem_26487 _ (hκ.pow _) h_step_3933 (aux_sym_2075 e (2 * D)) (aux_sym_2075 0 (2 * D))
    (matrix_det_mem_lem_3 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (matrix_det_mem_lem_3 _ θ κ γ δ _ (2 * D) fun l j hj => (hδ l j hj).2)
    (by rw [← hmul, div_mul_cancel₀ _ hN₀])
    (by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hN₀])
  have H := h_step_35283 (MvPolynomial M P.L) M S' s D c _ _ _
    (by rw [map_mul, power_series_eq_lem_20, det_eq_lem_57 _ _ _ _ hθ₀ hδ₀, one_mul]) key
    ((hS'' _ _ _).1 (aux_mem_lem_26 S'' hP (by simp) (le_of_eq (by simp [hc]))))
    ((hS'' _ _ _).1 (aux_mem_lem_26 S'' hQ (by simp) (by simp [hc])))
  rw [← hS']
  have hH : aux_sym_6637 (fun i => aux_sym_317 P (.inr (p i))) (mvpolyDef_171 P e D) =
      matrixDetDef_10 (fun m => PowerSeries.coeff m (mvpolyPowerSeriesDef P p (aux_decl_270 P e / aux_decl_270 P 0))) D := by
    rw [mvpolyDef_171, matrixDetDef_10, matrixDetDef_10, aux_sym_6637, AlgHom.map_det]
    congr 1
    ext i j
    simp [mvpolyPowerSeriesDef, aux_sym_6637]
  rw [hH]
  refine aux_mem_lem_26 S' H rfl ?_
  have h_step_41461 : 8 / η < s := by
    rw [hs]
    push_cast
    linarith [Nat.le_ceil (8 / η)]
  have h_step_24146 : 8 < η * s := by rwa [div_lt_iff₀ hη, mul_comm] at h_step_41461
  have h_step_41802 : 4 * c ≤ η * D := by rw [← div_le_iff₀' hη]; exact Nat.ceil_le.1 hD
  have h_step_30092 : (0 : ℝ) < s := by positivity
  have h_step_19176 : (0 : ℝ) ≤ D := by positivity
  have h₁ : 2 * D * c ≤ η * D ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left h_step_41802 h_step_19176]
  have h₂ : 2 * D * (2 * D / s) ≤ η * D ^ 2 / 2 := by
    rw [show (2 : ℝ) * D * (2 * D / s) = 4 * D ^ 2 / s by ring, div_le_iff₀ h_step_30092]
    nlinarith [mul_le_mul_of_nonneg_right h_step_24146.le (sq_nonneg (D : ℝ))]
  rw [mul_add]
  linarith

end AuxNs3019.AuxNs6255
