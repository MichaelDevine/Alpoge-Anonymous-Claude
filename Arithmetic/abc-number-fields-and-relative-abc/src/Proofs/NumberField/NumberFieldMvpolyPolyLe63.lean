import Proofs.MvPolynomial.MvpolyFinsetCoeff29
import Proofs.NumberField.NumberFieldMvpolyFinsetEq10
import Proofs.NumberField.NumberFieldMvpolyCard10
import Proofs.NumberField.NumberFieldPlaceMvpolyLe84

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open aux_sym_4157 (ht)
open Fintype (card)

private theorem mvpoly_le_lem_77 (aux_sym_8186 : aux_sym_7037.AuxNs3435) {σ τ : Type} :
    (∀ {g g' : ℕ} {P : MvPolynomial σ ℤ}, g ≤ g' → aux_sym_388 g P → aux_sym_388 g' P) ∧
      (∀ g, aux_sym_388 g (0 : MvPolynomial σ ℤ)) ∧ (∀ g, aux_sym_388 g (1 : MvPolynomial σ ℤ)) ∧
      (∀ {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ), aux_sym_388 g P → aux_sym_388 g (rename f P)) ∧
      (∀ {g g' : ℕ} {P Q : MvPolynomial σ ℤ}, aux_sym_388 g P → aux_sym_388 g' Q → aux_sym_388 (g + g') (P * Q)) ∧
      ∀ {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, aux_sym_388 g (f i)) →
        aux_sym_388 (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨fun {g g' P} h hP => (aux_sym_8186 σ τ g g' P P).1 h hP, fun g => (aux_sym_8186 σ τ g g 0 0).2.1, fun g => ?_,
    fun {g P} f hP => (aux_sym_8186 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f,
    fun {g g' P Q} hP hQ => (aux_sym_8186 σ τ g g' P Q).2.2.2.2.2.2.1 hP hQ,
    fun {g} s f hf => ((aux_sym_8186 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).2⟩
  have h := (aux_sym_8186 σ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem poly_lem_107 (aux_sym_8186 : aux_sym_7037.AuxNs3435) {σ : Type} {g : ℕ} {q : MvPolynomial σ ℤ}
    (hq : aux_sym_388 g q) : aux_sym_7037.AuxNs4315 g (Polynomial.C q) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hq
  · exact (mvpoly_le_lem_77 (τ := σ) aux_sym_8186).2.1 g

private theorem mvpoly_poly_lem_37 (aux_sym_8186 : aux_sym_7037.AuxNs3435) {σ : Type} {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_7037.AuxNs4315 g (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simpa using hg, fun k => ?_⟩
  rw [Polynomial.coeff_X]
  split_ifs
  · exact (mvpoly_le_lem_77 (τ := σ) aux_sym_8186).2.2.1 g
  · exact (mvpoly_le_lem_77 (τ := σ) aux_sym_8186).2.1 g

private theorem aux_le_lem_3838 {n len i k m f z y : ℕ} (h : n + len + i + k + m * (f + 1) * (z + 1) ≤ y) :
    n + len + (i + 1 + m * (f * 4 + 2)) + m * (f * (2 * z) + 1) + k ≤ 5 * y + 1 := by
  nlinarith [Nat.zero_le (m * z), Nat.zero_le (m * f), Nat.zero_le (m * f * z)]

theorem aux_lem_25858 : auxDef_7091 := by
  intro aux_sym_7170 aux_sym_6031 denominator aux_sym_8186 merge sys quot input formula γ ι ζ φ μ κ _ _ _ _ _ _ _ 𝒜 n len y g aux_sym_425 hn hy
    hyg hγ hsize hchain F _ _ J c t a b aux_sym_5952 hct hD hβ hρ hza hzb
  classical
  have hμ1 : 0 < card μ := Fintype.card_pos
  have aux_sym_4200 : card μ * (card φ + 1) * (card ζ + 1) =
      card μ * card φ * card ζ + card μ * card φ + card μ * card ζ + card μ := by ring
  have h_step_11675 : card φ ≤ card μ * card φ := Nat.le_mul_of_pos_left _ hμ1
  have h_step_28302 : card ζ ≤ card μ * card ζ := Nat.le_mul_of_pos_left _ hμ1
  have hny : n ≤ y := by omega
  have hg1 : 1 ≤ g := by omega
  have hι : card ι ≤ g := by omega
  have hμg : card μ ≤ g := by omega
  have hφg : card φ ≤ g := by omega
  have h_step_9702 : card ζ ≤ g := by omega
  obtain ⟨mono, -, -, -, mul, prod⟩ := mvpoly_le_lem_77 (σ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2))
    (τ := μ) aux_sym_8186
  obtain ⟨h_step_27964, -, -, -, -, -⟩ := mvpoly_le_lem_77 (σ := γ ⊕ ι) (τ := μ) aux_sym_8186
  obtain ⟨mono₁, -, -, h_step_27838, -, -⟩ := mvpoly_le_lem_77 (σ := Option γ ⊕ aux_sym_311 ι φ)
    (τ := Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) aux_sym_8186
  have h_step_17762 : auxDef_2746 n g = (n + 3) * g := rfl
  have hng : n * g + card ζ + card φ ≤ auxDef_2746 n g := by rw [h_step_17762]; nlinarith
  have h_step_2469 : g ≤ auxDef_2746 n g := by rw [h_step_17762]; nlinarith
  have h_step_13974 : aux_sym_217 0 1 (auxDef_2746 n g) + 4 * g = auxDef_974 n g := rfl
  have hcover : ∀ j, aux_sym_7037.AuxNs207.AuxNs3237 (auxDef_2746 n g) (𝒜.AuxNs334 j) := fun j =>
    ⟨h_step_27964 h_step_2469 hsize.1, mvpoly_poly_lem_37 aux_sym_8186 (by omega), fun f i => poly_lem_107 aux_sym_8186 (h_step_27964 h_step_2469 (hsize.2.1 j f i)),
      fun f => poly_lem_107 aux_sym_8186 (h_step_27964 h_step_2469 (hsize.2.2.1 j f))⟩
  choose den cof num hden h_step_26664 hnum hpres using fun j =>
    sys γ ι ζ φ (𝒜.AuxNs334 j) (n * g) 0 (auxDef_2746 n g) Polynomial.natDegree_X (by omega) (hcover j)
  obtain ⟨ρ', h_step_36906, h_step_39170⟩ := mvpoly_option_eq_lem (ω := μ × (φ × Fin 4 ⊕ Fin 2)) 𝒜.ρ (auxDef_974 n g)
    fun i => h_step_27964 (by omega) (hsize.2.2.2 i)
  have hL := aux_le_lem_2144 aux_sym_6031 hn hny hyg
  have hsL : auxDef_11623 n y g = (auxDef_974 n g + 2) ^ 20 + 4 * aux_sym_217 0 1 (auxDef_14219 n g) + 4 + auxDef_1509 y +
      g * aux_sym_217 0 1 (auxDef_2746 n g) + 2 * auxDef_974 n g + g * g + 2 * g + 2 := rfl
  have h_step_38323 : auxDef_974 n g ≤ (auxDef_974 n g + 2) ^ 20 :=
    (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by norm_num) _)
  have h_step_39378 : card μ * aux_sym_217 0 1 (auxDef_2746 n g) ≤ g * aux_sym_217 0 1 (auxDef_2746 n g) := Nat.mul_le_mul_right _ hμg
  have h_step_21252 : card ι * g ≤ g * g := Nat.mul_le_mul_right _ hι
  refine number_field_place_ne_zero_of_mvpoly_lem_2 aux_sym_7170 denominator aux_sym_8186 (aux_sym_5294 := fun g => (g + 2) ^ 20) (aux_sym_7260 := fun y => (y + 2) ^ (2 * 10 ^ 19))
    input formula merge 𝒜 n g len (auxDef_974 n g) (auxDef_14219 n g) (auxDef_11623 n y g) (auxDef_1509 y)
    ((auxDef_1509 y + 2) ^ (2 * 10 ^ 19)) ((y + 2) ^ 10 ^ 20) (auxDef_12737 g) (((g : ℝ) + 2) ^ ((y + 2) ^ 10 ^ 20))
    aux_sym_425 den cof num ρ' hn hchain hpres h_step_39170 (by omega)
    ?_ (fun j => ⟨mono₁ (by omega) (hden j), mono₁ (by omega) (h_step_26664 j), fun l => mono₁ (by omega) (hnum j l)⟩)
    (by rw [hsL]; omega) ?_ (by rw [hsL, auxDef_1509]; omega) ?_ ?_ (fun i => mono (by rw [hsL]; omega) (h_step_36906 i)) rfl
    (Nat.one_le_pow _ _ (by omega)) ?_ (by rw [auxDef_14219]; omega) (by rw [hsL]; omega) (by rw [hsL]; omega)
    (by rw [hsL]; omega) (by rw [hsL]; omega) hL.1 hL.2
    (fun F _ _ J c t hJ1 hc hct hD => le_of_number_field_card_lem_4 𝒜 quot hsize hγ hι F J c t hJ1 hc hct hD)
    F J c t a b aux_sym_5952 hct hD hβ hρ hza hzb
  · have h : g ≤ auxDef_974 n g := by omega
    exact ⟨h_step_27964 h hsize.1, fun j f i => h_step_27964 h (hsize.2.1 j f i), fun j f => h_step_27964 h (hsize.2.2.1 j f),
      fun i => h_step_27964 h (hsize.2.2.2 i)⟩
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      auxDef_1509]
    exact aux_le_lem_3838 hy
  · refine mono ?_ (prod Finset.univ _ fun j _ => h_step_27838 (aux_sym_268 j) (hden j))
    rw [Finset.card_univ, hsL]
    omega
  · intro l
    have h_step_18821 : (Finset.univ.erase l.1).card * aux_sym_217 0 1 (auxDef_2746 n g) ≤ g * aux_sym_217 0 1 (auxDef_2746 n g) :=
      Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simpa using hμg))
    refine mono ?_ (mul (h_step_27838 _ (hnum l.1 l.2)) (prod _ _ fun j _ => h_step_27838 (aux_sym_268 j) (hden j)))
    rw [hsL]
    omega
  · rw [auxDef_14219]
    omega

end aux_sym_5167.AuxNs1036
