module
public import Proofs.Derivation.DerivationMatrixDet10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open Fintype (card)

private lemma aux_lem_30828 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : aux_sym_270 X b P) : aux_sym_270 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma aux_sym_7553 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma aux_le_lem_9428 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : aux_sym_4185 a k ≤ aux_sym_4185 a k' :=
  Nat.pow_le_pow_right (by omega) h

private lemma aux_le_lem_8321 (a : ℕ) : aux_sym_4185 a 3 + aux_sym_4185 a 2 ≤ aux_sym_4185 a 5 := by
  unfold aux_sym_4185
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma aux_lem_20275 {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.AuxNs1374 a X L k) (ha : a ≤ L') (hle : L' + aux_sym_4185 a k' ≤ L + aux_sym_4185 a k) : 𝒢.AuxNs1374 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (aux_lem_30828 (by have := h.2.2.1; omega) (aux_sym_7553 hle) hS)⟩

private lemma aux_sym_290 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [aux_sym_5167.V.AuxStruct13.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ

private lemma aux_lem_319 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [aux_sym_5167.V.AuxStruct13.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ

private lemma eq_zero_of_submodule_lem {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]

private def sumDef_51 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0

private lemma sum_eq_lem_326 {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ sumDef_51 col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, sumDef_51, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]

private lemma aux_eq_lem_589 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : sumDef_51 col x (col t) = x t := by
  unfold sumDef_51
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp

private lemma aux_eq_zero_lem_2146 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : sumDef_51 col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl

private lemma aux_eq_lem_13258 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    sumDef_51 col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact aux_eq_lem_589 hcol _ t
  · rw [aux_eq_zero_lem_2146 col _ hl, hz l hl]

private lemma aux_lem_7012 {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, h_step_26873, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, h_step_26873, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have h_step_21558 : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp h_step_21558)).ne_zero

private lemma det_eq_of_matrix_lem_8 {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (aux_sym_2016 : Fin m → k)
    (hc : B.submatrix id I *ᵥ aux_sym_2016 = -fun r => B r l₀) (aux_sym_6395 : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    aux_sym_2016 i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ aux_sym_2016) = (B.submatrix id I).det • aux_sym_2016 := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3

private lemma det_le_of_matrix_lem_19 {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ auxDef_7287 B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _

theorem aux_lem_8600 : auxDef_10061 := by
  intro h_step_3579 h_step_8352 hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 h_step_6138 hF hΨ hH heq aux_sym_8036
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have h_step_4123 : a ≤ L := hR.2.1
  have hc : L + aux_sym_4185 a 3 + aux_sym_4185 a 2 ≤ L + aux_sym_4185 a 5 := by have := aux_le_lem_8321 a; omega
  have h_step_47396 : 𝒢.AuxNs1374 a X L 4 :=
    aux_lem_20275 hR h_step_4123 (by have := aux_le_lem_9428 a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.AuxNs1374 a X (L + aux_sym_4185 a 3) 2 := aux_lem_20275 hR (by omega) hc
  obtain ⟨h_step_55217, m, ℓ, hlen, h_step_16811, hind, h_step_18499⟩ := hIB 𝒢 a X L j κ ν v Ψ h_step_47396 hν h_step_6138.le hF hΨ
  obtain ⟨h_step_39051, h_step_513, -⟩ := h_step_8352 ℚ 𝒢 a X (L + aux_sym_4185 a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.aux_sym_8954 X L' f → 𝒢.aux_sym_8954 X L'' f :=
    fun {L' L''} f h1 h2 => (h_step_3579 ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have aux_sym_8159 := (h_step_3579 ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have aux_sym_6647 : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) 0 := by
    simpa using aux_sym_8159 0 hR.1 h_step_4123 hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [mvpolyCoeffSumDef_18]⟩
  have aux_sym_3753 : 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 1) 1 := by
    simpa using aux_sym_8159 1 hR.1 h_step_4123 hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [mvpolyCoeffSumDef_18] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + aux_sym_4185 a 1 ≤ L + aux_sym_4185 a 3 := by have := aux_le_lem_9428 a (show 1 ≤ 3 by norm_num); omega
  have h_step_8262 : L + aux_sym_4185 a 1 ≤ L + aux_sym_4185 a 5 := by have := aux_le_lem_9428 a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => derivationListDef_3 v (ℓ i) (Ψ l)
  have h_step_25144 : ∀ i l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (R i l) := fun i l => h_step_55217 (ℓ i) (hlen i).le l
  let aux_sym_9292 : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have h_step_18936 : Submodule.span ℚ (Set.range aux_sym_9292.row) = 𝒢.submoduleListDef_2 v Ψ j := h_step_18499
  have h_step_43463 : LinearIndependent ℚ aux_sym_9292.row := hind
  have h_step_42508 : Module.finrank ℚ (𝒢.submoduleListDef_2 v Ψ j) = m := by
    rw [← h_step_18936, finrank_span_eq_card h_step_43463, Fintype.card_fin]
  have h_step_30586 : Submodule.span 𝒢.K (Set.range R.row) = aux_decl_581 v Ψ j := h_step_16811
  obtain ⟨m', B, h_step_12421, h_step_8328, h_step_4549⟩ := hH
  obtain rfl : m = m' := by rw [← h_step_42508, ← h_step_8328, finrank_span_eq_card h_step_12421, Fintype.card_fin]
  obtain ⟨I, h_step_37491, h_step_54332⟩ := aux_lem_7012 B h_step_12421
  have h_step_52370 : m < card ν := by
    have := Submodule.finrank_lt aux_sym_8036
    rwa [h_step_42508, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (h_step_37491 e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have h_step_30371 : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have h_step_47872 : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have h_step_865 : ∀ r t, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (M r t) := by
    rintro (_ | k) t
    · rw [h_step_47872]
      split_ifs
      · exact hmono _ h13 aux_sym_3753
      · exact hmono _ h13 aux_sym_6647
    · exact h_step_25144 k (col t)
  have h_step_36895 : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, h_step_35872, h_step_38202⟩ := h_step_513 (Option (Fin m)) M h_step_36895 h_step_865
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have h_step_40880 : ∀ k t, N (some k) t = aux_sym_9292 k (col t) := fun _ _ => rfl
  have h_step_35956 : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [h_step_47872]
    split_ifs
    · exact aux_lem_319 𝒢
    · exact aux_sym_290 𝒢
  have h_step_32509 : ∀ x : ν → ℚ, (∀ k, aux_sym_9292 k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine eq_zero_of_submodule_lem (u := aux_sym_9292.row) hx ?_
    rw [h_step_18936, ← h_step_8328]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h_step_54332))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, h_step_35956] using this
      have hsome : ∀ k, ∑ i, aux_sym_9292 k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, h_step_40880, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ sumDef_51 I (fun i => x (some i)) = 0 :=
        h_step_32509 _ fun k => by rw [sum_eq_lem_326]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [sum_eq_lem_326] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have h_step_33273 : IsUnit M.det := by
    by_contra aux_sym_6395
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M aux_sym_6395
    have h1 : N⁻¹ = 0 := by
      rw [← h_step_38202, h0]
      ext r t
      simp [aux_sym_290]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have h_step_24407 : M * M⁻¹ = 1 := mul_nonsing_inv M h_step_33273
  let y : ν → 𝒢.K := sumDef_51 col fun t => M⁻¹ t none
  let c : ν → ℚ := sumDef_51 col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, aux_eq_lem_589 hcol]
      rw [← h_step_38202]
      rfl
    · simp only [y, c, aux_eq_zero_lem_2146 col _ hl, aux_sym_290]
  have h_step_9160 : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [sum_eq_lem_326]
    have := congr_fun (congr_fun h_step_24407 (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun h_step_24407 none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_step_47872, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (aux_eq_lem_589 hcol _ none).trans this
  have h_step_3828 : ∀ k, aux_sym_9292 k ⬝ᵥ c = 0 := by
    intro k
    rw [sum_eq_lem_326]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [h_step_35956, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (aux_eq_lem_589 hcol _ none).trans this
  have h_step_19269 : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [h_step_30586]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := eq_zero_of_submodule_lem (u := R.row) h_step_9160 h_step_19269
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have h_step_48738 : ∀ r l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 3) (S r l) := by
      rintro (_ | k') l
      · exact h_step_55217 (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact h_step_25144 k' l
    have h_step_54617 : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.submoduleListDef_2 v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← h_step_18936]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← h_step_18936]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_step_39051 _ _ S hν h_step_48738, rank_eq_finrank_span_row, h_step_54617, h_step_42508]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← h_step_39051 _ _ R hν h_step_25144, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card h_step_43463).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have aux_sym_2511 : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have h_step_18726 : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, aux_eq_zero_lem_2146 col _ hl, map_zero]
    have h_step_55658 : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have h_step_10338 : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := eq_zero_of_submodule_lem h_step_9160 (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [h_step_9160 k, map_zero]
      have h_step_48525 : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - h_step_48525
    have h_step_15245 : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr h_step_33273)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, h_step_47872, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact h_step_55658
      · have := h_step_10338 k
        rw [← aux_eq_lem_13258 hcol z h_step_18726, sum_eq_lem_326] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun h_step_15245 t
    · exact h_step_18726 l hl
  have h_step_17897 : ∀ l, 𝒢.aux_sym_8954 X (L + aux_sym_4185 a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from aux_eq_lem_589 hcol _ t]
      exact hmono _ hc (h_step_35872 t none)
    · rw [show y l = 0 from aux_eq_zero_lem_2146 col _ hl]
      exact hmono _ h_step_8262 aux_sym_6647
  have aux_sym_8602 : 0 ≤ h := (logHeight_nonneg _).trans h_step_4549
  have h_step_51065 : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := h_step_32509 c h_step_3828 r
    rw [← aux_eq_lem_13258 hcol c (fun l hl => aux_eq_zero_lem_2146 col _ hl), sum_eq_lem_326,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have h_step_43670 : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact aux_sym_8602
      · change logHeight₁ (c (I i)) ≤ h
        rw [det_eq_of_matrix_lem_8 B I l₀ _ h_step_51065 h_step_54332 i]
        exact (det_le_of_matrix_lem_19 B I _).trans h_step_4549
    · rw [show c l = 0 from aux_eq_zero_lem_2146 col _ hl, logHeight₁_zero]
      exact aux_sym_8602
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨h_step_17897 l, h_step_43670 l, fun i => aux_sym_2511 i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this

end aux_sym_5167.V.AuxNs1303
