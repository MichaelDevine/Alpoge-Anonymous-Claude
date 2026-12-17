module
public import Proofs.NumberField.NumberFieldMatrixRingHom8
import Proofs.Polynomial.PolyMatrixDet34

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical
open AuxNs3019.PolyMatrixNs32

variable {p : ℕ} [Fact p.Prime]

private def auxDef_6361 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma aux_eq_lem_1015 : auxDef_5059 = auxDef_6361 160 := rfl

private lemma aux_le_lem_6703 (k : ℕ) (hk : 3 ≤ k) : 100 ≤ auxDef_6361 k := by
  unfold auxDef_6361
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 100 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

omit [Fact p.Prime] in
private lemma aux_le_lem_9488 (h : auxDef_5059 ≤ p) : 100 ≤ p := by
  rw [aux_eq_lem_1015] at h
  have := aux_le_lem_6703 160 (by norm_num)
  omega

private lemma eq_of_weierstrass_number_field_lem_2 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (h : auxDef_8123 (φ W.c₄) (φ W.c₆) τ μ) :
    φ (aux_sym_4971 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, aux_sym_10106⟩ := h
  have hrel := congrArg φ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  rw [h4, aux_sym_10106] at hrel
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have aux_sym_6653 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have h_step_4909 : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hD]; linear_combination hrel / 1728
  unfold aux_sym_4971
  rw [map_div₀, map_pow, h_step_4909, h4]
  field_simp

private def zmodDef_24 (g : SL(2, ZMod p)) : Prop :=
  (g 1 0).val < (-g 1 0).val ∨ g 1 0 = 0 ∧ (g 0 0).val < (-g 0 0).val

private noncomputable def matrixZmodFinsetDef_8 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset SL(2, ZMod p) :=
  (matrixZmodFinsetDef_7 J).filter zmodDef_24

private lemma iff_of_zmod_lem_10 {t : ZMod p} (hp : 3 ≤ p) (ht : t ≠ 0) :
    t.val < (-t).val ↔ ¬ (-t).val < t.val := by
  have : NeZero t := ⟨ht⟩
  have aux_sym_6589 : (-t).val = p - t.val := ZMod.val_neg_of_ne_zero t
  have hlt : t.val < p := ZMod.val_lt t
  have hpos : 0 < t.val := by
    rcases Nat.eq_zero_or_pos t.val with h | h
    · exact absurd ((ZMod.val_eq_zero t).mp h) ht
    · exact h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [aux_sym_6589]
  omega

private lemma iff_of_zmod_lem_15 (hp : 3 ≤ p) (g : SL(2, ZMod p)) :
    zmodDef_24 (-g) ↔ ¬ zmodDef_24 g := by
  have hneg : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [SpecialLinearGroup.coe_neg]
  unfold zmodDef_24
  rw [hneg, hneg, neg_neg, neg_neg]
  by_cases h_step_42554 : g 1 0 = 0
  · have h_step_44196 : g 0 0 ≠ 0 := by
      intro h0
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h0
      have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := h_step_42554
      rw [this, h'] at hd
      simp at hd
    simp only [h_step_42554, neg_zero, lt_self_iff_false, false_or, true_and]
    have := iff_of_zmod_lem_10 hp h_step_44196
    tauto
  · have := iff_of_zmod_lem_10 hp h_step_42554
    have hn : -g 1 0 ≠ 0 := neg_ne_zero.mpr h_step_42554
    simp only [h_step_42554, hn, false_and, or_false]
    tauto

private lemma mem_of_matrix_zmod_lem_6 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodFinsetDef_7 J) : -g ∈ matrixZmodFinsetDef_7 J := by
  unfold matrixZmodFinsetDef_7 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [SpecialLinearGroup.coe_neg]
  rcases hg with h | h
  · left
    rw [Matrix.neg_mul, Matrix.mul_neg, h]
  · right
    rw [Matrix.neg_mul, Matrix.mul_neg, h]

private lemma sum_eq_of_matrix_zmod_lem_4 (hp : 3 ≤ p) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : (Fin 3 → ZMod p) → ℂ)
    (hf : aux_sym_9481 ρ (-1) f = f) :
    matrixZmodComplexDef_8 ρ J f = 2 • ∑ g ∈ matrixZmodFinsetDef_8 J, aux_sym_9481 ρ g f := by
  have hF : ∀ g : SL(2, ZMod p), aux_sym_9481 ρ (-g) f = aux_sym_9481 ρ g f := fun g => by
    rw [← mul_neg_one, eq_of_zmod_complex_lem_4, hf]
  unfold matrixZmodComplexDef_8 matrixZmodFinsetDef_8
  rw [← Finset.sum_filter_add_sum_filter_not (matrixZmodFinsetDef_7 J) zmodDef_24, two_nsmul]
  congr 1
  refine Finset.sum_nbij' (fun g => -g) (fun g => -g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨mem_of_matrix_zmod_lem_6 hg.1, (iff_of_zmod_lem_15 hp g).mpr hg.2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    refine ⟨mem_of_matrix_zmod_lem_6 hg.1, ?_⟩
    rw [iff_of_zmod_lem_15 hp]
    exact not_not.mpr hg.2
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hF g).symm

private lemma eq_of_matrix_zmod_lem_25 (h_step_9608 : matrixZmodPrimeDef_13) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p) (hT : auxDef_9115 p n s k)
    (hκ : complexExpSumDef_7 n κ) (hρ : matrixZmodComplexDef_7 ρ) (τ : ℍ) :
    aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) = aux_sym_5297 κ τ := by
  have hk : Even k := by
    rcases hT with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> decide
  have aux_sym_5060 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := (h_step_9608 p n s k κ ρ hp hT hκ hρ).1 (-1) τ x
  rw [ModularForm.SL_slash_apply, aux_sym_5060, ModularGroup.SL_neg_smul, one_smul] at h
  have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) (τ : ℂ) = -1 := by
    simp [UpperHalfPlane.denom]
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := Even.neg_one_zpow ((Int.even_coe_nat k).2 hk).neg
  rw [hden, hz, mul_one] at h
  simp only [aux_sym_4133, aux_sym_9481] at h ⊢
  have h' : (∑ y, (∏ i, ρ (-1) (x i) (y i)) * aux_sym_5297 κ τ y) * ModularForm.eta τ ^ s =
      aux_sym_5297 κ τ x * ModularForm.eta τ ^ s := by
    rw [Finset.sum_mul, h]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact mul_right_cancel₀ he h'

private lemma ne_zero_of_matrix_ring_hom_lem (h_step_35719 : matrixZmodPrimeDef_17) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hp : auxDef_5059 ≤ p) (hT : auxDef_9115 p n s k)
    (hκ : complexExpSumDef_7 n κ) (hρ : matrixZmodComplexDef_7 ρ) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (haJ : a ᵥ* J = c • a) (h_step_47458 : b ᵥ* J = -c • b) (γ : SL(2, ZMod p))
    (hγ : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0) (K : Type) [Field K]
    (χ : aux_sym_540 p →+* K) (u : (Fin 3 → ZMod p) → aux_sym_540 p) (hχ : χ p ≠ 0)
    (hu : ∀ z, (u z : ℂ) = p ^ 6 *
      ∑ g ∈ matrixZmodFinsetDef_8 J, aux_sym_9481 ρ (g * γ) (fun y => (zmodSumDef_3 n κ y : ℂ)) z) :
    ∃ z, χ (u z) ≠ 0 := by
  classical
  have h_step_7970 := aux_le_lem_9488 hp
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hT.1
  have h_step_8955 : n ≤ 19 := by omega
  have h_step_17377 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_ne_zero_lem_13 (p := p) (m := 48) (by omega) (by omega)
  have h_step_48447 : (p : K) ≠ 0 := by simpa using hχ
  obtain ⟨aux_sym_6778, aux_sym_6395⟩ := det_trace_eq_zero_of_matrix_lem_3 (by omega) hc ha hb haJ h_step_47458
  have h_step_4689 : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h_step_658 : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  set J' : Matrix (Fin 2) (Fin 2) (ZMod p) := (γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1 with hJ'
  have h_step_2570 : J'.trace = 0 := by
    rw [hJ', Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_step_4689, Matrix.one_mul, aux_sym_6778]
  have hdet' : J'.det = -c ^ 2 := by
    rw [hJ', Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, aux_sym_6395]
    ring
  have hsplit : matrixDetTraceDef_9 J' :=
    ⟨h_step_2570, by rw [hdet']; exact neg_ne_zero.2 (pow_ne_zero 2 hc), c, by rw [hdet']; ring⟩
  have h_step_870 : ∀ g ∈ matrixZmodFinsetDef_7 J,
      (γ⁻¹ * g * γ : SL(2, ZMod p)) ∈ matrixZmodFinsetDef_7 J' := fun g hg =>
    zmod_mem_of_matrix_lem γ hg
  set R' : Finset SL(2, ZMod p) := (matrixZmodFinsetDef_8 J).image fun g => γ⁻¹ * g * γ with hR'
  have h_step_43538 : R' ⊆ matrixZmodFinsetDef_7 J' := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact h_step_870 g₀ (Finset.mem_filter.1 hg₀).1
  have h_step_8712 : ∀ g ∈ matrixZmodFinsetDef_7 J', g ∈ R' ∨ -g ∈ R' := by
    intro g hg
    have h0 := zmod_mem_of_matrix_lem γ⁻¹ hg
    have h_step_16957 : ((γ⁻¹ : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)).1 * J' * (γ⁻¹ : SL(2, ZMod p)).1 = J := by
      rw [inv_inv, hJ']
      rw [show γ.1 * ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) * (γ⁻¹ : SL(2, ZMod p)).1 =
        (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) * J * (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) by
          simp only [Matrix.mul_assoc], h_step_4689, Matrix.one_mul, Matrix.mul_one]
    rw [h_step_16957, inv_inv] at h0
    by_cases hf : zmodDef_24 (γ * g * γ⁻¹)
    · left
      refine Finset.mem_image.2 ⟨γ * g * γ⁻¹, Finset.mem_filter.2 ⟨h0, hf⟩, ?_⟩
      simp [mul_assoc]
    · right
      have hf' : zmodDef_24 (-(γ * g * γ⁻¹)) := (iff_of_zmod_lem_15 (by omega) _).2 hf
      refine Finset.mem_image.2 ⟨-(γ * g * γ⁻¹),
        Finset.mem_filter.2 ⟨mem_of_matrix_zmod_lem_6 h0, hf'⟩, ?_⟩
      simp [mul_assoc]
  have h_step_16968 : ∀ g ∈ R', -g ∉ R' := by
    intro g hg hng
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, hg₂, he₂⟩ := Finset.mem_image.1 hng
    have h12 : g₂ = -g₁ := by
      have h' : γ⁻¹ * g₂ * γ = γ⁻¹ * (-g₁) * γ := by rw [he₂]; simp
      exact mul_left_cancel (mul_right_cancel h')
    rw [h12] at hg₂
    exact ((iff_of_zmod_lem_15 (by omega) g₁).1 (Finset.mem_filter.1 hg₂).2)
      (Finset.mem_filter.1 hg₁).2
  set e : (Fin 3 → ZMod p) → ℂ := fun y => ((zmodSumDef_3 n κ y : ℤ) : ℂ) with he
  set V : Finset (Fin 3 → ZMod p) := (finsetDef_107 n).image fun w i => (w i : ZMod p) with hV
  have h_step_28032 : ∀ x, e x ∈ aux_sym_540 p := fun x => intCast_mem _ _
  have h_step_11756 : ∀ x ∉ V, e x = 0 := fun x hx => by
    simp only [he, zmod_sum_eq_lem_5 h_step_8955 hκ x, Int.cast_eq_zero]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have h_step_37747 : ∀ x ∈ V, aux_decl_974 χ (e x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have aux_sym_1515 : zmodSumDef_3 n κ (fun i => (w i : ZMod p)) = κ w := by
      rw [zmod_sum_eq_lem_5 h_step_8955 hκ, Finset.sum_eq_single w]
      · simp
      · intro w' hw' aux_sym_8036
        exact ite_eq_right_iff.2 fun hc' => absurd (eq_of_zmod_lem_166 (by omega) hw' hw hc') aux_sym_8036
      · intro hw'
        exact absurd hw hw'
    simp only [he, aux_sym_1515, complex_eq_lem_77]
    rcases aux_sym_4954 hκ hw with h1 | h1 <;> simp [h1]
  have h_step_33802 : V.card ≤ 36 := Finset.card_image_le.trans (card_le_lem_109 hn).1
  have h_step_30291 : V.Nonempty := (Finset.card_pos.1 (card_le_lem_109 hn).2).image _
  set ν : ZMod p := 2 * n with h_step_7405
  have h_step_17130 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (aux_iff_lem_931.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := zmod_ne_zero_lem_13 (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  let ψ : AddChar (ZMod p) K :=
    { toFun := fun t => aux_decl_974 χ (zmodComplexDef_9 t)
      map_zero_eq_one' := by simp only [zmod_eq_lem_132, aux_eq_lem_9408]
      map_add_eq_mul' := fun a b => by
        simp only [eq_of_zmod_lem_7, aux_eq_lem_9174 χ (mem_of_zmod_lem_17 a) (mem_of_zmod_lem_17 b)] }
  have h_step_47566 : ∀ t, ψ t = aux_decl_974 χ (zmodComplexDef_9 t) := fun t => rfl
  have hψ : ψ ≠ 1 := by
    intro h1
    have aux_sym_3246 : ∀ t : ZMod p, aux_decl_974 χ (zmodComplexDef_9 t) = 1 := fun t => by
      rw [← h_step_47566, h1, AddChar.one_apply]
    have hsum := congrArg (aux_decl_974 χ) (zmod_sum_eq_zero_lem_2 h_step_17377)
    rw [sum_eq_of_finset_lem_10 χ _ _ fun t _ => mem_of_zmod_lem_17 t, aux_eq_zero_lem_597] at hsum
    simp only [aux_sym_3246, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact h_step_48447 hsum
  have h_step_7943 : ∀ t : ZMod p, aux_decl_974 χ (zmodComplexDef_9 t) ≠ 0 := fun t h0 => by
    have h : aux_decl_974 χ (zmodComplexDef_9 t * zmodComplexDef_9 (-t)) = aux_decl_974 χ 1 := by rw [eq_of_zmod_lem_173]
    rw [aux_eq_lem_9174 χ (mem_of_zmod_lem_17 t) (mem_of_zmod_lem_17 (-t)), h0, zero_mul, aux_eq_lem_9408] at h
    exact zero_ne_one h
  have hE : ∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ aux_sym_540 p := hρ.2.1
  have h_step_4763 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → aux_decl_974 χ ((p : ℂ) ^ 2 * ρ g 0 0) ≠ 0 :=
    fun g hg h0 => by
    have hc' := complex_eq_of_zmod_lem_5 hρ hg
    have hm : ((p : ℂ) ^ 2 * ρ g 0 0) * ((p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0)) =
        ((p ^ 3 : ℕ) : ℂ) := by
      push_cast
      linear_combination (p : ℂ) ^ 3 * hc'
    have h_step_8116 : (p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0) ∈ aux_sym_540 p := by
      have := aux_mem_lem_12 (hE g 0 0)
      simpa using this
    have h := congrArg (aux_decl_974 χ) hm
    rw [aux_eq_lem_9174 χ (hE g 0 0) h_step_8116, h0, zero_mul, complex_eq_lem_423] at h
    push_cast at h
    exact pow_ne_zero 3 h_step_48447 h.symm
  set s' := R'.filter fun g => g 1 0 ≠ 0 with h_step_2211
  set Z := ((R'.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2 with h_step_28647
  have aux_sym_5944 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := card_eq_zero_of_matrix_zmod_lem hγ h_step_43538
    nlinarith
  have h_step_47886 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := ne_zero_of_matrix_trace_lem (by omega) h_step_2570 hγ
    rcases h_step_8712 g hg with h_step_52882 | h_step_52882
    · exact ⟨g, Finset.mem_filter.2 ⟨h_step_52882, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨h_step_52882, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have h_step_48218 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => h_step_16968 g hg.1 (Finset.mem_filter.1 hng).1⟩
  have hA : ∀ g y, (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y ∈
      aux_sym_540 p := fun g y => by
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y := by ring
    rw [h]
    exact mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (mem_of_zmod_lem_17 _)) (h_step_28032 y)
  set cc : SL(2, ZMod p) → (Fin 3 → ZMod p) → K :=
    fun g y => aux_decl_974 χ ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y)
    with h_step_45189
  have hcc : ∀ g ∈ s', ∀ y ∈ V, cc g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y := by ring
    simp only [h_step_45189, h]
    rw [aux_eq_lem_9174 χ (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (mem_of_zmod_lem_17 _)) (h_step_28032 y), aux_eq_lem_9174 χ (mul_mem (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)) (mem_of_zmod_lem_17 _), aux_eq_lem_9174 χ (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)]
    have aux_sym_10106 : aux_decl_974 χ ((p : ℂ) ^ 6) = (p : K) ^ 6 := by
      have := complex_eq_lem_423 χ (p ^ 6)
      push_cast at this
      exact this
    have h3 : aux_decl_974 χ (((p : ℂ) ^ 2 * ρ g 0 0) ^ 3) =
        aux_decl_974 χ ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, aux_eq_lem_9174 χ (mul_mem (hE g 0 0) (hE g 0 0)) (hE g 0 0),
        aux_eq_lem_9174 χ (hE g 0 0) (hE g 0 0)]
      ring
    rw [aux_sym_10106, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 h_step_48447)
      (pow_ne_zero 3 (h_step_4763 g hg10))) (h_step_7943 _)) (h_step_37747 y hy)
  obtain ⟨x, h_step_48475, hx⟩ := h_step_35719 p K ψ J' s' V Z ν cc hψ hp hsplit hγ
    ((Finset.filter_subset _ _).trans h_step_43538) h_step_47886 h_step_48218 h_step_30291 h_step_33802 hν h_step_17130 aux_sym_5944 hcc
  have h_step_32201 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ aux_sym_540 p) →
      ∀ x, (p : ℂ) ^ 6 * aux_sym_9481 ρ g φ x ∈ aux_sym_540 p := fun g φ hφ x => by
    unfold aux_sym_9481
    rw [Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    have h : (p : ℂ) ^ 6 * ((∏ i, ρ g (x i) (y i)) * φ y) =
        (∏ i, (p : ℂ) ^ 2 * ρ g (x i) (y i)) * φ y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h]
    exact mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set M : (Fin 3 → ZMod p) → ℂ := fun y => ∑ g ∈ R', aux_sym_9481 ρ g e y with h_step_20107
  have h_step_388 : aux_decl_974 χ ((p : ℂ) ^ 12 * M x) ≠ 0 := by
    have h_step_14518 : M x = ∑ g ∈ s', aux_sym_9481 ρ g e x := by
      rw [h_step_20107, h_step_2211, Finset.sum_filter_of_ne]
      intro g hg aux_sym_8036 hg10
      apply aux_sym_8036
      refine eq_zero_of_zmod_complex_lem hρ hg10 e x (h_step_11756 _ fun hmem => h_step_48475 ?_)
      have h_step_43954 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h_step_44196 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at h_step_43954
        simp at h_step_43954
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h_step_44196]
    have h_step_12338 : ∀ g ∈ s', (p : ℂ) ^ 12 * aux_sym_9481 ρ g e x = ∑ y ∈ V,
        ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zmodComplexDef_9 (g 1 1 * ν / g 1 0) * e y) *
          zmodComplexDef_9 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := fun g hg => by
      rw [sum_eq_of_zmod_complex_lem_2 hρ (Finset.mem_filter.1 hg).2 V ν e h_step_11756 h_step_17130 x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [h_step_14518, Finset.mul_sum, Finset.sum_congr rfl h_step_12338,
      sum_eq_of_finset_lem_10 χ _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (mem_of_zmod_lem_17 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sum_eq_of_finset_lem_10 χ _ _ fun y _ => mul_mem (hA g y) (mem_of_zmod_lem_17 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [aux_eq_lem_9174 χ (hA g y) (mem_of_zmod_lem_17 _)]
    rfl
  have h_step_19339 : (p : ℂ) ^ 12 * M x =
      ∑ y, (∏ i, (p : ℂ) ^ 2 * ρ γ⁻¹ (x i) (y i)) * (u y : ℂ) := by
    have hinj : Set.InjOn (fun g : SL(2, ZMod p) => γ⁻¹ * g * γ) (matrixZmodFinsetDef_8 J) :=
      fun g _ h _ e => by simpa using e
    set G : (Fin 3 → ZMod p) → ℂ :=
      fun y => ∑ g ∈ matrixZmodFinsetDef_8 J, aux_sym_9481 ρ (g * γ) e y with hG
    have hM' : M x = aux_sym_9481 ρ γ⁻¹ G x := by
      rw [hG, sum_eq_of_matrix_zmod_lem_2, h_step_20107]
      simp only [hR']
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← eq_of_zmod_complex_lem_4, mul_assoc]
    have hW : aux_sym_9481 ρ γ⁻¹ G x = ∑ y, (∏ i, ρ γ⁻¹ (x i) (y i)) * G y := rfl
    rw [hM', hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hu y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_contra hno
  push Not at hno
  apply h_step_388
  rw [h_step_19339, sum_eq_of_finset_lem_10 χ _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (u y).2]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [aux_eq_lem_9174 χ (prod_mem fun i _ => hE _ _ _) (u y).2, aux_eq_lem_13559 χ (u y).2]
  simp [hno y]

theorem aux_lem_9617 : auxDef_472 := by
  intro hA h_step_35719 h_step_9608 p n s k _ κ ρ J a b c F _ _ W φ τ μ x y w hp hT hκ hρ _ hc ha hb haJ h_step_47458 aux_sym_3024
    hx hy hj hwp hwx hwy
  have h_step_40367 := aux_le_lem_9488 hp
  have h_step_6520 := hA p n s k κ ρ (matrixZmodFinsetDef_8 J) J a b c F φ (aux_sym_4971 W) x y τ w (by omega) hT hκ hρ
    hc ha hb haJ h_step_47458
    (fun γ hγ K _ χ u hχ hu => ne_zero_of_matrix_ring_hom_lem h_step_35719 hp hT hκ hρ hc ha hb haJ h_step_47458 γ hγ K χ u hχ hu)
    (eq_of_weierstrass_number_field_lem_2 W φ τ μ aux_sym_3024) hx hy hj hwp hwx hwy
  rw [sum_eq_of_matrix_zmod_lem_4 (by omega) ρ J _ (eq_of_matrix_zmod_lem_25 h_step_9608 (by omega) hT hκ hρ τ)]
  intro h
  apply h_step_6520
  funext z
  have := congrFun h z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  simpa using this

end AuxNs3019
