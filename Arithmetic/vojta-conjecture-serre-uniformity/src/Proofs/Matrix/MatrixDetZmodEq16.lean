module
public import Proofs.Matrix.MatrixDetZmod7
public import Proofs.Matrix.MatrixDetZmodEq13

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : auxDef_10244 p}
  {F : matrixZmodDef_42 p → matrixZmodDef_42 p → ℍ → ℂ} {ψ : matrixZmodDef_42 p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → aux_sym_540 p}
  {m : matrixZmodDef_42 p → Fin r → Fin r → aux_sym_540 p} {R : matrixZmodDef_42 p → ℍ → ℍ → ℂ}

private theorem aux_lem_7597 (S : Finset SL(2, ℤ)) (hS : ∀ g ∈ S, -g ∈ S) :
    ∃ H ⊆ S, 2 * H.card = S.card ∧ ∀ g ∈ H, -g ∉ H := by
  classical
  let P : SL(2, ℤ) → Prop := fun g => 0 < g.1 1 0 ∨ g.1 1 0 = 0 ∧ 0 < g.1 1 1
  have hP : ∀ g, P (-g) ↔ ¬ P g := by
    intro g
    have aux_sym_6395 := g.2
    rw [Matrix.det_fin_two] at aux_sym_6395
    have aux_sym_8036 : g.1 1 0 ≠ 0 ∨ g.1 1 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at aux_sym_6395
      simp at aux_sym_6395
    simp only [P, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    omega
  refine ⟨S.filter P, Finset.filter_subset _ _, ?_, fun g hg hng =>
    (hP g).mp (Finset.mem_filter.mp hng).2 (Finset.mem_filter.mp hg).2⟩
  have hcard : (S.filter fun g => ¬ P g).card = (S.filter P).card := by
    refine Finset.card_nbij' (fun g => -g) (fun g => -g) ?_ ?_ (fun g _ => neg_neg g)
      (fun g _ => neg_neg g)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, (hP g).mpr hg'.2⟩)
    · intro g hg
      have hg' := Finset.mem_filter.mp (Finset.mem_coe.mp hg)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS g hg'.1, fun h => (hP g).mp h hg'.2⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) P
  omega

private theorem finset_card_eq_lem_25 (aux_sym_5952 : complexDef_569) (hS : cardDef_88) (τ w : ℍ) :
    ∃ G : Finset SL(2, ℤ), (∀ g ∈ G, g • τ = w ∧ -g ∉ G) ∧
      G.card = if aux_sym_10519 w = aux_sym_10519 τ then auxDef_3303 τ else 0 := by
  classical
  split_ifs with hj
  swap
  · exact ⟨∅, by simp, rfl⟩
  obtain ⟨g₀, hg₀⟩ := (aux_sym_5952.2 τ w).mp hj.symm
  have hcard : Nat.card {g : SL(2, ℤ) // g • τ = τ} = 2 * auxDef_3303 τ := hS τ
  have hfin : Finite {g : SL(2, ℤ) // g • τ = τ} := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard]
    unfold auxDef_3303
    split_ifs <;> simp
  have h_step_30417 : {g : SL(2, ℤ) | g • τ = τ}.Finite := hfin
  obtain ⟨H, h_step_8873, hH, hneg⟩ := aux_lem_7597 h_step_30417.toFinset fun g hg => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg ⊢
    rwa [ModularGroup.SL_neg_smul]
  have h_step_24792 : h_step_30417.toFinset.card = 2 * auxDef_3303 τ := by
    rw [← hcard, ← Set.ncard_eq_toFinset_card _ h_step_30417]
    rfl
  refine ⟨H.image (g₀ * ·), ?_, ?_⟩
  · intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    refine ⟨?_, fun hc => ?_⟩
    · have : u • τ = τ := by simpa using h_step_8873 hu
      rw [mul_smul, this, hg₀]
    · obtain ⟨v, aux_sym_6589, hvu⟩ := Finset.mem_image.mp hc
      rw [← mul_neg, mul_right_inj] at hvu
      exact hneg u hu (hvu ▸ aux_sym_6589)
  · rw [Finset.card_image_of_injective _ (mul_right_injective g₀)]
    omega

private def matrixDef_27 (x : ℕ × ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.2.2 : ℤ), -x.2.1; 0, x.1]

private theorem of_complex_lem_949 {τ₁ τ₂ : ℍ} {x : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hd : 0 < x.2.2)
    {g : SL(2, ℤ)} (hg : g • τ₁ = ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) :
    aux_sym_9908 (matrixDef_27 x * g.1) τ₁ τ₂ := by
  have aux_sym_6739 : 0 < ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2).im := by
    have := τ₂.im_pos
    suffices 0 < (x.1 : ℝ) * τ₂.im / x.2.2 by simpa [Complex.div_natCast_im]
    positivity
  have hw := congrArg (fun z : ℍ => (z : ℂ)) hg
  simp only [ofComplex_apply_of_im_pos aux_sym_6739, coe_specialLinearGroup_apply, algebraMap_int_eq,
    eq_intCast, Complex.ofReal_intCast] at hw
  have hden : (g.1 1 0 : ℂ) * τ₁ + g.1 1 1 ≠ 0 := by
    intro h0
    rw [← hw, h0, div_zero, Complex.zero_im] at aux_sym_6739
    exact lt_irrefl _ aux_sym_6739
  have hd' : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_eq_div_iff hden hd'] at hw
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, g.2, matrixDef_27, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    positivity
  · suffices (((x.2.2 : ℂ) * g.1 0 0 - x.2.1 * g.1 1 0) * τ₁ + (x.2.2 * g.1 0 1 - x.2.1 * g.1 1 1) =
        (x.1 * g.1 1 0 * τ₁ + x.1 * g.1 1 1) * τ₂) by
      simpa [matrixDef_27, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]
    linear_combination hw

private theorem aux_eq_lem_9508 {x x' : ℕ × ℕ × ℕ} (ha : 0 < x.1) (hb : x.2.1 < x.2.2)
    (hb' : x'.2.1 < x'.2.2) {g g' : SL(2, ℤ)} (h : matrixDef_27 x * g.1 = matrixDef_27 x' * g'.1) :
    x = x' ∧ g = g' := by
  have hu : matrixDef_27 x * (g * g'⁻¹).1 = matrixDef_27 x' := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_one]
  rw [← mul_inv_eq_one (a := g)]
  generalize g * g'⁻¹ = u at hu
  have aux_sym_6981 : x.2.2 * u.1 0 0 + -(x.2.1 * u.1 1 0) = x'.2.2 := by
    simpa [matrixDef_27, Matrix.mul_apply] using congrFun (congrFun hu 0) 0
  have h_step_39727 : x.2.2 * u.1 0 1 + -(x.2.1 * u.1 1 1) = -x'.2.1 := by
    simpa [matrixDef_27, Matrix.mul_apply] using congrFun (congrFun hu 0) 1
  have aux_sym_10327 : u.1 1 0 = 0 := by
    simpa [matrixDef_27, Matrix.mul_apply, ha.ne'] using congrFun (congrFun hu 1) 0
  have h_step_19138 : x.1 * u.1 1 1 = x'.1 := by
    simpa [matrixDef_27, Matrix.mul_apply] using congrFun (congrFun hu 1) 1
  have aux_sym_6395 := u.2
  rw [Matrix.det_fin_two, aux_sym_10327, mul_zero, sub_zero] at aux_sym_6395
  have ha' : (0 : ℤ) < x.1 := by exact_mod_cast ha
  have h_step_3543 : u.1 1 1 = 1 := by
    have h0 : (0 : ℤ) ≤ x'.1 := by positivity
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' aux_sym_6395 with h1 | h1
    · exact h1.2
    · rw [h1.2] at h_step_19138
      omega
  rw [h_step_3543, mul_one] at aux_sym_6395 h_step_19138 h_step_39727
  rw [aux_sym_6395, aux_sym_10327] at aux_sym_6981
  have h_step_7411 : u.1 0 1 = 0 := by
    have h1 : (x.2.1 : ℤ) < x.2.2 := by exact_mod_cast hb
    have h2 : (x'.2.1 : ℤ) < x'.2.2 := by exact_mod_cast hb'
    have h3 : (0 : ℤ) ≤ x.2.1 := by positivity
    have h4 : (0 : ℤ) ≤ x'.2.1 := by positivity
    rcases lt_trichotomy (u.1 0 1) 0 with hn | hz | hpos
    · nlinarith
    · exact hz
    · nlinarith
  rw [h_step_7411] at h_step_39727
  refine ⟨Prod.ext (by omega) (Prod.ext (by omega) (by omega)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h_step_3543, h_step_7411, aux_sym_10327, aux_sym_6395]

private theorem zmod_eq_of_matrix_lem (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    auxDef_5051 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) (X * g.1) = auxDef_5051 c ψ X := by
  classical
  have hiff : (∃ (k : ℤ) (u : SL(2, ℤ)), X * g.1 = (p * k) • u.1) ↔
      ∃ (k : ℤ) (u : SL(2, ℤ)), X = (p * k) • u.1 := by
    constructor
    · rintro ⟨k, u, hu⟩
      refine ⟨k, u * g⁻¹, ?_⟩
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.smul_mul, ← hu, Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.mul_one]
    · rintro ⟨k, u, rfl⟩
      exact ⟨k, u * g, by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul]⟩
  obtain ⟨-, -, -, -, -, -, -, hinv, -⟩ := H.2.2 ψ hψ
  have h1 := hinv 1 (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g) (-X.det)
    (X.map ((↑) : ℤ → ZMod p))
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at h1
  have aux_sym_5060 : (X * g.1).map ((↑) : ℤ → ZMod p) =
      X.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  unfold auxDef_5051
  rw [Matrix.det_mul, g.2, mul_one, aux_sym_5060]
  exact if_congr hiff rfl h1

private theorem sum_lem_172 (H : AuxNs5506 t N₀ m₀ c F) (x : ℕ × ℕ × ℕ)
    (g : SL(2, ℤ)) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_42 p => ψ.det = t), auxDef_5051 c ψ (matrixDef_27 x * g.1) =
      aux_sym_1679 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2] := by
  have hadj : (!![(x.1 : ℤ), x.2.1; 0, x.2.2] : Matrix (Fin 2) (Fin 2) ℤ).adjugate =
      matrixDef_27 x := by
    simp [matrixDef_27, Matrix.adjugate_fin_two_of]
  let u : SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g
  unfold aux_sym_1679
  rw [hadj]
  symm
  refine Finset.sum_nbij' (fun ψ => ψ * u.1) (fun ψ => ψ * (u⁻¹).1) ?_ ?_ ?_ ?_ ?_
  · intro ψ hψ
    simpa [Matrix.det_mul, u.2] using hψ
  · intro ψ hψ
    simpa [Matrix.det_mul, (u⁻¹).2, -Matrix.SpecialLinearGroup.coe_inv] using hψ
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ _
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  · intro ψ hψ
    exact (zmod_eq_of_matrix_lem H (Finset.mem_filter.mp hψ).2 _ g).symm

private theorem eq_zero_of_matrix_det_lem_6 (H : AuxNs5506 t N₀ m₀ c F) (hψ : ψ.det = t)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : 0 < X.det) :
    0 ≤ auxDef_5051 c ψ X ∧ (¬ AuxNs3584 ψ X → auxDef_5051 c ψ X = 0) := by
  obtain ⟨-, -, -, aux_sym_8976, -, -, hw, -⟩ := H.2.2 ψ hψ
  unfold auxDef_5051
  split_ifs
  · simp
  rcases lt_or_ge (m₀ : ℤ) X.det with hm | hm
  · simp [aux_sym_8976 _ _ (neg_lt_neg hm)]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hX.le
  have aux_sym_6395 : ((k : ℕ) : ZMod p) = (X.map ((↑) : ℤ → ZMod p)).det := by
    have := (Int.castRingHom (ZMod p)).map_det X
    rw [hk] at this
    simpa using this
  obtain ⟨h1, h2⟩ := hw k _ (by omega) (by omega) aux_sym_6395
  rw [hk]
  have h0 : 0 ≤ matrixZmodExpDef ψ (X.map ((↑) : ℤ → ZMod p)) k := by
    unfold matrixZmodExpDef
    positivity
  have hc : 0 ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := by
    have : (0 : ℝ) ≤ c ψ (-(k : ℤ)) (X.map ((↑) : ℤ → ZMod p)) := le_trans (by positivity) h1
    exact_mod_cast this
  refine ⟨hc, fun hM => le_antisymm ?_ hc⟩
  rw [AuxNs3584, not_or] at hM
  have hM1 : ¬ matrixTraceZmodDef_2 (X.map ((↑) : ℤ → ZMod p)) ψ = 0 := hM.1
  rw [matrixZmodExpDef_2, ite_eq_right hM1, ite_eq_right hM.2, add_zero, mul_zero] at h2
  exact_mod_cast h2

private theorem matrix_complex_eq_lem_32 (aux_sym_5952 : complexDef_569) (hS : cardDef_88) (H : AuxNs5506 t N₀ m₀ c F)
    (τ₁ τ₂ : ℍ) :
    ∃ s : Finset (Matrix (Fin 2) (Fin 2) ℤ), (∀ X ∈ s, aux_sym_9908 X τ₁ τ₂ ∧ -X ∉ s) ∧
      ∑ k ∈ Finset.Icc 1 m₀, ∑ x ∈ finsetDef_423 k,
        (24 * aux_sym_1679 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat *
          (if aux_sym_10519 (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2)) = aux_sym_10519 τ₁ then auxDef_3303 τ₁ else 0) =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_42 p => ψ.det = t),
        (24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat := by
  classical
  choose G hG hcard using fun x : ℕ × ℕ × ℕ =>
    finset_card_eq_lem_25 aux_sym_5952 hS τ₁ (ofComplex ((x.1 * (τ₂ : ℂ) + x.2.1) / x.2.2))
  let I : Finset (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) :=
    (Finset.Icc 1 m₀).sigma fun k => (finsetDef_423 k).sigma G
  let f : (Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) → Matrix (Fin 2) (Fin 2) ℤ :=
    fun i => matrixDef_27 i.2.1 * i.2.2.1
  have hI : ∀ i ∈ I, 0 < i.2.1.1 ∧ i.2.1.2.1 < i.2.1.2.2 ∧ i.2.1.1 * i.2.1.2.2 = i.1 ∧
      i.2.2 ∈ G i.2.1 := by
    intro i hi
    simp only [I, Finset.mem_sigma, finsetDef_423, Finset.mem_filter, Finset.mem_Icc] at hi
    obtain ⟨⟨hk, -⟩, ⟨-, hx, hb⟩, hg⟩ := hi
    exact ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx; omega, hb, hx, hg⟩
  have h_step_6688 : ∀ i ∈ I, aux_sym_9908 (f i) τ₁ τ₂ := fun i hi =>
    of_complex_lem_949 (hI i hi).1 (Nat.zero_lt_of_lt (hI i hi).2.1) (hG _ _ (hI i hi).2.2.2).1
  have hinj : Set.InjOn f I := by
    rintro ⟨k, x, g⟩ hi ⟨k', x', g'⟩ hi' h
    obtain ⟨ha, hb, hk, -⟩ := hI _ hi
    obtain ⟨-, hb', hk', -⟩ := hI _ hi'
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_9508 ha hb hb' h
    obtain rfl : k = k' := hk.symm.trans hk'
    rfl
  refine ⟨I.image f, fun X hX => ?_, ?_⟩
  · obtain ⟨⟨k, x, g⟩, hi, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨h_step_6688 _ hi, fun hc => ?_⟩
    obtain ⟨⟨k', x', g'⟩, hi', h⟩ := Finset.mem_image.mp hc
    obtain ⟨-, hb, -, hg⟩ := hI _ hi
    obtain ⟨ha', hb', -, hg'⟩ := hI _ hi'
    have h' : matrixDef_27 x' * g'.1 = matrixDef_27 x * (-g).1 := by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg]
      exact h
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_9508 ha' hb' hb h'
    exact (hG _ _ hg).2 hg'
  have hpos : ∀ ψ : matrixZmodDef_42 p, ψ.det = t → ∀ i ∈ I, 0 ≤ auxDef_5051 c ψ (f i) := fun ψ hψ i hi =>
    (eq_zero_of_matrix_det_lem_6 H hψ (h_step_6688 i hi).1).1
  apply Nat.cast_injective (R := ℤ)
  have hR : ∀ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_42 p => ψ.det = t),
      ((24 * ∑ X ∈ I.image f, auxDef_5051 c ψ X).toNat : ℤ) =
        ∑ i ∈ I, 24 * auxDef_5051 c ψ (f i) := by
    intro ψ hψ
    rw [Finset.sum_image hinj, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (hpos ψ (Finset.mem_filter.mp hψ).2))), Finset.mul_sum]
  rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl hR, Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.cast_sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h_step_12338 : ∀ g ∈ G x, ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZmodDef_42 p => ψ.det = t),
      24 * auxDef_5051 c ψ (f ⟨k, x, g⟩) =
        ((24 * aux_sym_1679 c t !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℤ) := by
    intro g hg
    have hi : (⟨k, x, g⟩ : Σ _ : ℕ, Σ _ : ℕ × ℕ × ℕ, SL(2, ℤ)) ∈ I := by
      simp only [I, Finset.mem_sigma]
      exact ⟨hk, hx, hg⟩
    rw [← sum_lem_172 H x g, Int.toNat_of_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun ψ hψ => hpos ψ (Finset.mem_filter.mp hψ).2 _ hi)), Finset.mul_sum]
  rw [Finset.sum_congr rfl h_step_12338, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_mul, mul_comm]

theorem AuxNs4997.aux_sym_356 (hF : matrixZmodPrimeDef_12) (aux_sym_5952 : complexDef_569) (hO : complexDef_539) (hS : cardDef_88)
    (H : AuxNs5506 t N₀ m₀ c F) (ht : t ≠ 0)
    (h : AuxNs4997 c m₀ N₀ t A r b β n m R) (ψ : matrixZmodDef_42 p) (τ₁ τ₂ : ℍ) (hψ : ψ.det = t)
    (hX : ∀ X, aux_sym_9908 X τ₁ τ₂ → AuxNs3584 ψ X → ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) :
    R ψ τ₁ τ₂ ≠ 0 := by
  obtain ⟨s, hs, hsum⟩ := matrix_complex_eq_lem_32 aux_sym_5952 hS H τ₁ τ₂
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have aux_sym_8200 := sum_prod_eq_of_complex_lem_2 (Finset.univ.filter fun ψ : matrixZmodDef_42 p => ψ.det = t)
    (fun ψ (z : ℂ) => R ψ τ₁ (ofComplex z)) τ₂
    fun ψ hψ => h.complex_analytic_of_det_lem_2 (Finset.mem_filter.mp hψ).2 τ₁ τ₂
  simp only [h.prod_eq aux_sym_5952 H ht τ₁] at aux_sym_8200
  rw [complex_finset_eq_lem_6 hO τ₁ τ₂ (pow_ne_zero _ hp0), hsum] at aux_sym_8200
  have hle := le_of_finset_sum_lem_6 _ _ (fun ψ => (24 * ∑ X ∈ s, auxDef_5051 c ψ X).toNat)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩)
    (fun ψ' hψ' => h.complex_sum_le_of_matrix_lem_7 hF H (Finset.mem_filter.mp hψ').2 τ₁ τ₂ s hs)
    aux_sym_8200.ge
  have aux_sym_6647 : ∑ X ∈ s, auxDef_5051 c ψ X = 0 := by
    refine Finset.sum_eq_zero fun X hXs => ?_
    by_cases hM : AuxNs3584 ψ X
    · exact ite_eq_left (hX X (hs X hXs).1 hM)
    · exact (eq_zero_of_matrix_det_lem_6 H hψ (hs X hXs).1.1).2 hM
  simp only [aux_sym_6647, mul_zero, Int.toNat_zero, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  simpa using ((h.complex_analytic_of_det_lem_2 hψ τ₁ τ₂).analyticOrderAt_eq_zero).mp hle

end AuxNs3019
