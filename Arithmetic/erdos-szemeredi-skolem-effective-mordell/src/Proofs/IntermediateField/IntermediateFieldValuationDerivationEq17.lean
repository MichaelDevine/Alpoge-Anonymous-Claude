module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq3

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {x y : L} {G : k[X][Y]}

theorem alg_hom_eq_lem_140 (P : aux_sym_360 k L) {a b : k} (hx : P.1 (x - algebraMap k L a) < 1)
    (hy : P.1 (y - algebraMap k L b) < 1) (h0 : aevalAeval x y G = 0)
    (hG : P.1 (aevalAeval x y (derivative G)) = 1) (htop : adjoin k {x, y} = ⊤) :
    P.aux_sym_61 (x - algebraMap k L a) = 1 := by
  set t := x - algebraMap k L a with ht
  set A := Algebra.adjoin k ({x, y} : Set L)
  have hconst (c : k) : P.1 (algebraMap k L c) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (P.2.2 c hc).le
  have h_step_55359 : P.1 x ≤ 1 := by
    rw [show x = t + algebraMap k L a by rw [ht]; ring]
    exact (P.1.map_add _ _).trans (max_le hx.le (hconst a))
  have h_step_33460 : P.1 y ≤ 1 := by
    rw [show y = (y - algebraMap k L b) + algebraMap k L b by ring]
    exact (P.1.map_add _ _).trans (max_le hy.le (hconst b))
  have hAv : ∀ f ∈ A, P.1 f ≤ 1 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      exacts [h_step_55359, h_step_33460]
    | algebraMap c => exact hconst c
    | add f g _ _ hf hg => exact (P.1.map_add _ _).trans (max_le hf hg)
    | mul f g _ _ hf hg => rw [map_mul]; exact mul_le_one' hf hg
  have h_step_47421 (p : k[X][Y]) : aevalAeval x y p ∈ A := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n q =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
      exact mul_mem (Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton k x))
        (pow_mem (Algebra.subset_adjoin (by simp)) n)
  let B : Subalgebra k L :=
    { carrier := {z | ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A}
      mul_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert mul_mem hz₁ hz₂ using 1; ring⟩
      add_mem' := by
        rintro z₁ z₂ ⟨h₁, hh₁, hv₁, hz₁⟩ ⟨h₂, hh₂, hv₂, hz₂⟩
        exact ⟨h₁ * h₂, mul_mem hh₁ hh₂, by rw [map_mul, hv₁, hv₂, one_mul],
          by convert add_mem (mul_mem hz₁ hh₂) (mul_mem hz₂ hh₁) using 1; ring⟩
      algebraMap_mem' c :=
        ⟨1, one_mem A, map_one _, by rw [mul_one]; exact Subalgebra.algebraMap_mem A c⟩ }
  have h_step_33645 (z : L) : z ∈ B ↔ ∃ h ∈ A, P.1 h = 1 ∧ z * h ∈ A := Iff.rfl
  have h_step_28211 : ∀ z ∈ B, P.1 z ≤ 1 := by
    intro z hz
    obtain ⟨h, _, aux_sym_6589, h_step_20032⟩ := (h_step_33645 z).1 hz
    simpa [aux_sym_6589] using hAv _ h_step_20032
  have hinv : ∀ h ∈ A, P.1 h = 1 → h⁻¹ ∈ B := by
    intro h hh aux_sym_6589
    have h0 : h ≠ 0 := by rintro rfl; simp at aux_sym_6589
    exact ⟨h, hh, aux_sym_6589, by rw [inv_mul_cancel₀ h0]; exact one_mem A⟩
  have hAB : ∀ f ∈ A, f ∈ B := fun f hf => ⟨1, one_mem A, map_one _, by rwa [mul_one]⟩
  have h_step_20935 : t ∈ B :=
    hAB _ (sub_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem A a))
  obtain ⟨w, hwB, hw⟩ : ∃ w ∈ B, y - algebraMap k L b = t * w := by
    obtain ⟨U, hU⟩ : ∃ U, G = C (G.eval (C b)) + (X - C (C b)) * U :=
      ⟨_, by rw [← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    obtain ⟨V, hV⟩ : ∃ V, G.eval (C b) = C (G.evalEval a b) + (X - C a) * V :=
      ⟨_, by rw [evalEval, ← modByMonic_X_sub_C_eq_C_eval]; exact (modByMonic_add_div _ _).symm⟩
    have hc : G.evalEval a b = 0 := by
      by_contra aux_sym_8036
      have := alg_hom_lt_of_poly_lem P hx hy G
      rw [h0, zero_sub, Valuation.map_neg, P.2.2 _ aux_sym_8036] at this
      exact lt_irrefl _ this
    have hd : derivative G = U + (X - C (C b)) * derivative U := by
      conv_lhs => rw [hU]
      rw [derivative_add, derivative_C, derivative_mul, derivative_sub, derivative_X,
        derivative_C]
      ring
    have h_step_14318 : P.1 (aevalAeval x y U) = 1 := by
      have aux_sym_1384 : aevalAeval x y (derivative G) =
          aevalAeval x y U + (y - algebraMap k L b) * aevalAeval x y (derivative U) := by
        rw [hd, map_add, map_mul, map_sub, aevalAeval_Y, aevalAeval_C, aeval_C]
      refine (P.1.map_eq_of_sub_lt (x := aevalAeval x y (derivative G)) ?_).trans hG
      rw [hG, aux_sym_1384, sub_add_cancel_left, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_right' (hAv _ (h_step_47421 _))).trans_lt hy
    have h_step_23455 : aevalAeval x y U ≠ 0 := by intro e; simp [e] at h_step_14318
    rw [hU, map_add, map_mul, map_sub, aevalAeval_C, aevalAeval_Y, aevalAeval_C, aeval_C, hV,
      map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C, hc, map_zero, zero_add] at h0
    refine ⟨-aeval x V * (aevalAeval x y U)⁻¹,
      mul_mem (neg_mem (hAB _ (by simpa using h_step_47421 (C V)))) (hinv _ (h_step_47421 U) h_step_14318), ?_⟩
    field_simp
    linear_combination h0
  have hS1 : ∀ f ∈ A, ∃ c : k, ∃ f' ∈ B, f = algebraMap k L c + t * f' := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with h | h <;> rw [h]
      · exact ⟨a, 1, one_mem B, by rw [ht]; ring⟩
      · exact ⟨b, w, hwB, by rw [← hw]; ring⟩
    | algebraMap c => exact ⟨c, 0, zero_mem B, by rw [mul_zero, add_zero]⟩
    | add f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      exact ⟨c + d, f' + g', add_mem hf' hg', by rw [map_add]; ring⟩
    | mul f g _ _ hf hg =>
      obtain ⟨c, f', hf', rfl⟩ := hf
      obtain ⟨d, g', hg', rfl⟩ := hg
      refine ⟨c * d, algebraMap k L c * g' + algebraMap k L d * f' + t * f' * g',
        add_mem (add_mem (mul_mem (B.algebraMap_mem c) hg') (mul_mem (B.algebraMap_mem d) hf'))
          (mul_mem (mul_mem h_step_20935 hf') hg'), by rw [map_mul]; ring⟩
  have hS2 : ∀ z ∈ B, ∃ c : k, ∃ z' ∈ B, z = algebraMap k L c + t * z' := by
    intro z hz
    obtain ⟨h, aux_sym_1977, h_step_23650, h_step_20032⟩ := (h_step_33645 z).1 hz
    obtain ⟨ch, h', hh', hh⟩ := hS1 h aux_sym_1977
    obtain ⟨cf, f', hf', hf⟩ := hS1 _ h_step_20032
    have hch : algebraMap k L ch ≠ 0 := by
      rw [_root_.map_ne_zero]
      rintro rfl
      rw [hh, map_zero, zero_add, map_mul] at h_step_23650
      exact ((mul_le_of_le_one_right' (h_step_28211 h' hh')).trans_lt hx).ne h_step_23650
    have h_step_51736 : h ≠ 0 := by rintro rfl; simp at h_step_23650
    refine ⟨cf / ch, (f' - algebraMap k L (cf / ch) * h') * h⁻¹,
      mul_mem (sub_mem hf' (mul_mem (B.algebraMap_mem _) hh')) (hinv h aux_sym_1977 h_step_23650), ?_⟩
    rw [map_div₀]
    field_simp
    linear_combination algebraMap k L ch * hf - algebraMap k L cf * hh
  have h_step_28078 : ∀ n : ℕ, ∀ z ∈ B, z ≠ 0 → P.aux_sym_61 z < n → P.aux_sym_61 t ∣ P.aux_sym_61 z := by
    intro n
    induction n with
    | zero =>
      intro z hz _ hn
      have := (P.aux_lem_29087 z).2 (h_step_28211 z hz)
      omega
    | succ n ih =>
      intro z hz h_step_18726 hn
      obtain ⟨c, z', hz', rfl⟩ := hS2 z hz
      rcases eq_or_ne c 0 with rfl | hc
      · rw [map_zero, zero_add] at h_step_18726 hn ⊢
        have aux_sym_9449 : t ≠ 0 := left_ne_zero_of_mul h_step_18726
        have h_step_36377 : z' ≠ 0 := right_ne_zero_of_mul h_step_18726
        rw [P.aux_lem_136 aux_sym_9449 h_step_36377] at hn ⊢
        have := (P.aux_lem_281 aux_sym_9449).2 hx
        exact dvd_add dvd_rfl (ih z' hz' h_step_36377 (by push_cast at hn; omega))
      · have aux_sym_6589 : P.1 (algebraMap k L c + t * z') = 1 := by
          rw [P.1.map_eq_of_sub_lt (x := algebraMap k L c), P.2.2 c hc]
          rw [add_sub_cancel_left, map_mul, P.2.2 c hc]
          exact (mul_le_of_le_one_right' (h_step_28211 z' hz')).trans_lt hx
        simp [aux_sym_360.aux_sym_61, aux_sym_6589]
  have aux_sym_3246 : ∀ z : L, z ≠ 0 → P.aux_sym_61 t ∣ P.aux_sym_61 z := by
    intro z hz
    have hmem : z ∈ adjoin k {x, y} := by rw [htop]; trivial
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hmem
    have hs0 : s ≠ 0 := by rintro rfl; simp at hz
    have hr0 : r ≠ 0 := by rintro rfl; simp at hz
    have key : ∀ f ∈ A, f ≠ 0 → P.aux_sym_61 t ∣ P.aux_sym_61 f := fun f hf aux_sym_706 =>
      h_step_28078 ((P.aux_sym_61 f).toNat + 1) f (hAB f hf) aux_sym_706 (by push_cast; omega)
    rw [div_eq_mul_inv, P.aux_lem_136 hr0 (inv_ne_zero hs0), ← zpow_neg_one, P.aux_eq_lem_11419]
    exact dvd_add (key r hr hr0) (dvd_mul_of_dvd_right (key s hs hs0) _)
  exact Int.eq_one_of_dvd_one ((P.aux_lem_29087 t).2 hx.le) (P.exp_ne_zero_lem_2.2.1 ▸ aux_sym_3246 _ P.exp_ne_zero_lem_2.2.2)

end

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [aux_sym_6047 k L]
variable {x y : L} {G : k[X][Y]}

theorem AuxNs6688.alg_hom_eq_of_poly_lem_5 {P : aux_sym_360 k L} (h : AuxNs6688 x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) :
    P.aux_sym_61 (x - algebraMap k L (P.ev x)) = 1 := by
  exact alg_hom_eq_lem_140 P (aux_sym_360.aux_lem_12156 P h.1)
    (aux_sym_360.aux_lem_12156 P (le_of_poly_lem_2 P hG h0 h.1)) h0 h.2 htop

theorem eq_zero_of_alg_hom_lem_37 {P : aux_sym_360 k L} {a : k} (h : P.aux_sym_61 (x - algebraMap k L a) = 1) :
    auxDef_12956 k x ∧ auxDef_1521 k x P = 0 := by
  have aux_sym_9449 : x - algebraMap k L a ≠ 0 := fun e => by simp [e, aux_sym_360.aux_sym_61] at h
  have hsep : auxDef_12956 k (x - algebraMap k L a) :=
    ⟨alg_hom_iff_lem_7.2 fun ⟨c, hc⟩ => by rw [← hc, P.alg_hom_eq_zero_lem_20] at h; exact zero_ne_one h, aux_lem_27349 P h⟩
  have hd (z : L) : aux_sym_1376 k z x = aux_sym_1376 k z (x - algebraMap k L a) := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  refine ⟨(aux_iff_lem_1412 hsep).2 ?_, ?_⟩
  · rw [hd, aux_eq_lem_14274 hsep]
    exact one_ne_zero
  · rw [auxDef_1521, hd, (aux_ne_zero_lem_743 P aux_sym_9449 (by rw [h]; simp)).2, h, sub_self]

theorem AuxNs6688.eq_zero_of_poly_lem_6 {P : aux_sym_360 k L} (h : AuxNs6688 x y G P) (hG : G.Monic)
    (h0 : aevalAeval x y G = 0) (htop : adjoin k {x, y} = ⊤) : auxDef_1521 k x P = 0 :=
  (eq_zero_of_alg_hom_lem_37 (h.alg_hom_eq_of_poly_lem_5 hG h0 htop)).2

end aux_sym_5167.aux_sym_3096
