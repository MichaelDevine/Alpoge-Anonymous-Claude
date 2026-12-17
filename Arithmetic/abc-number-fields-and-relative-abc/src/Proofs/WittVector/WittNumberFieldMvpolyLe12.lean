import Proofs.NumberField.NumberFieldMvpolyCard12
import Proofs.WittVector.WittNumberFieldMvpoly69

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open Finset

private theorem sum_le_lem_445 (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have aux_sym_5406 : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [aux_sym_5406]
    nlinarith

private theorem aux_le_lem_10105 (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := sum_le_lem_445 d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem aux_le_lem_3852 (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * auxDef_2895 q m + 9 * d * q) ≤ auxDef_2581 s m κ d q t := by
  have hr : 1 ≤ auxDef_4097 q t ^ 4 := Nat.one_le_pow _ _ (by unfold auxDef_4097; positivity)
  have hE : 1 ≤ auxDef_9390 q s (auxDef_3824 s q t) m κ := by unfold auxDef_9390; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ auxDef_4798 d q s (auxDef_3824 s q t) m κ (d + 1) := by
    simp only [auxDef_4798]; nlinarith
  unfold auxDef_2581 aux_decl_644
  set X := auxDef_12073 s (auxDef_3824 s q t) m + auxDef_10147 q s (auxDef_3824 s q t) m
  set K' := auxDef_2895 q m
  set G := auxDef_4798 d q s (auxDef_3824 s q t) m κ (d + 1)
  set R := auxDef_4097 q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem aux_lem_16620 (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ)
    (w : AuxNs4792 (auxDef_4097 q t) → ℝ)
    (aux_sym_5952 : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ auxDef_3049 q (auxDef_4097 q t) (auxDef_10494 q (auxDef_4097 q t) h o A J w) ∧
      auxDef_3049 q (auxDef_4097 q t) (auxDef_10494 q (auxDef_4097 q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < auxDef_4097 q t := by unfold auxDef_4097; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [auxDef_3049, auxDef_10494]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (auxDef_4097 q t : ℝ) * ((q * h - A + o) / (auxDef_4097 q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) aux_sym_5952]
  nlinarith [mul_nonneg (mul_nonneg ho aux_sym_5952.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem aux_lem_8415 : auxDef_12579 := by
  intro d q t s m κ h o A w hd hq hh ho h_step_12727 _ _ j hj1 h_step_4516
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_5952 : 0 < aux_decl_797 d q m h := by unfold aux_decl_797; positivity
  obtain ⟨h_step_10530, h_step_38512⟩ := aux_lem_16620 q t hq h o A (aux_decl_797 d q m h) w aux_sym_5952 hh ho
  have hk : 10 * (d : ℝ) * (2 * (auxDef_2895 q m : ℝ) + 9 * d * q) ≤ (auxDef_2581 s m κ d q t : ℝ) := by
    exact_mod_cast aux_le_lem_3852 s m κ d q t hd hq
  simp only [auxDef_13068, auxDef_4798, auxDef_9390]
  push_cast
  set J := aux_decl_797 d q m h with h_step_5234
  set χ := auxDef_3049 q (auxDef_4097 q t) (auxDef_10494 q (auxDef_4097 q t) h o A J w)
  set K := (auxDef_10147 q s (auxDef_3824 s q t) m : ℝ)
  set k := (auxDef_2581 s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := aux_le_lem_10105 d K κ hd' hK hκ i
  have aux_sym_9176 : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg aux_sym_9176 h_step_10530, ?_⟩
  have hG : 8 ≤ G := by
    have h_step_21241 : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have h_step_28526 : J ≤ h * k := by
    rw [h_step_5234, aux_decl_797]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have aux_sym_6142 : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (auxDef_2895 q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have h_step_27728 : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ aux_sym_6142 aux_sym_5952]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1),
      (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC h_step_38512 h_step_10530 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_12727 (by linarith : (0 : ℝ) ≤ G),
        mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize h_step_27728
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key aux_sym_5952.le
    _ = G * (d * (h - o) / J) := by ring

end aux_sym_5167.AuxNs477

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 MvPolynomial
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex)

namespace AuxNs5583

variable {R : Type} [CommRing R]

theorem sum_le_lem_246 {r : ℕ} (hr : 2 ≤ r) : ∑ j, ex r j ≤ r ^ 4 := by
  rw [Fin.sum_univ_succ]
  have h0 : ex r 0 = r := by simp [ex]
  have hs : ∀ i : Fin (r ^ 2), ex r i.succ = (i : ℕ) + 1 := fun i => by
    simp [ex, Fin.succ_ne_zero]
  simp only [h0, hs]
  have hshift := Finset.sum_range_succ' (fun i => i) (r ^ 2)
  rw [add_zero] at hshift
  rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) (r ^ 2), ← hshift]
  have hg := Finset.sum_range_id_mul_two (r ^ 2 + 1)
  simp only [Nat.add_sub_cancel] at hg
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by
    have : 4 ≤ r ^ 2 := by nlinarith
    nlinarith
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  nlinarith

end AuxNs5583

end aux_sym_5167.AuxNs477

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open MvPolynomial NumberField aux_sym_5167.aux_sym_349

namespace AuxNs2822
variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_1580 (x y : 𝓞 F) : aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold aux_sym_2211
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _)
        (by positivity))

theorem aux_eq_lem_4033 (x : 𝓞 F) : aux_sym_2211 (-x) = aux_sym_2211 x := by
  unfold aux_sym_2211 house
  push_cast
  rw [map_neg, norm_neg]

theorem aux_sym_3995 (n : ℤ) : aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold aux_sym_2211 aux_sym_17
  rw [h, house_intCast, Int.cast_abs]

theorem aux_lem_30658 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 (F := F) 1
  push_cast at h
  rw [h]
  simp [aux_sym_17]

theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 (F := F) 0
  push_cast at h
  rw [h]
  simp [aux_sym_17]

theorem aux_le_lem_2234 (x : 𝓞 F) (n : ℕ) : aux_sym_2211 (x ^ n) ≤ n * aux_sym_2211 x := by
  induction n with
  | zero => simp [aux_lem_30658]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [aux_le_lem_1580 (x ^ n) x]

end AuxNs2822

end aux_sym_5167.AuxNs477

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs477

open aux_sym_4249 Polynomial

namespace AuxNs5376

section AuxNs5246

variable {R : Type} [CommRing R] {q : ℕ}

theorem eq_of_mvpoly_coeff_lem_2 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem aux_eq_lem_3615 {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) :
    d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem poly_coeff_eq_of_mvpoly_lem_10 (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyAevalDef_5 G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [mvpolyPolyAevalDef_5, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem coeff_eq_of_mvpoly_lem_53 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (mvpolyPolyAevalDef_5 G).coeff (d 1) = G.coeff d := by
  rw [poly_coeff_eq_of_mvpoly_lem_10, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb aux_sym_7917
    by_cases h1 : d 1 = b 1
    · exact absurd (aux_eq_lem_3615 (by rw [eq_of_mvpoly_coeff_lem_2 hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) aux_sym_7917
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem coeff_eq_zero_of_mvpoly_lem_5 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (mvpolyPolyAevalDef_5 G).coeff j = 0 := by
  rw [poly_coeff_eq_of_mvpoly_lem_10, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := eq_of_mvpoly_coeff_lem_2 hG (MvPolynomial.mem_support_iff.1 hb)
  have aux_sym_8036 : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, aux_sym_8036]

theorem coeff_eq_of_mvpoly_lem_81 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (mvpolyPolyAevalDef_5 G).coeff q = auxDef_426 G 0 1 := by
  have h := coeff_eq_of_mvpoly_lem_53 hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, auxDef_426, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb aux_sym_7917
    have hsum := eq_of_mvpoly_coeff_lem_2 hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => aux_sym_7917 (aux_eq_lem_3615 (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem eq_of_mvpoly_lem_9 {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : mvpolyPolyAevalDef_5 G = mvpolyPolyAevalDef_5 H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← coeff_eq_of_mvpoly_lem_53 hG d hd, ← coeff_eq_of_mvpoly_lem_53 hH d hd, h]
  · have h_step_41509 : G.coeff d = 0 := by
      by_contra h'; exact hd (eq_of_mvpoly_coeff_lem_2 hG h')
    have h_step_8519 : H.coeff d = 0 := by
      by_contra h'; exact hd (eq_of_mvpoly_coeff_lem_2 hH h')
    rw [h_step_41509, h_step_8519]

theorem poly_eq_of_mvpoly_lem_12 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : auxDef_426 G 0 1 ≠ 0) : (mvpolyPolyAevalDef_5 G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [coeff_eq_of_mvpoly_lem_81 hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => coeff_eq_zero_of_mvpoly_lem_5 hG hN

theorem mvpoly_prod_lem_3 (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem mvpoly_poly_eq_lem_52 (c : R) (θ : Fin q → R) :
    mvpolyPolyAevalDef_5 (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C
        (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [mvpolyPolyAevalDef_5, map_prod, Polynomial.algebraMap_eq]

end AuxNs5246

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem witt_ideal_iff_lem (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem witt_coeff_eq_zero_lem (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have h_step_16576 : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map
          WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, h_step_30364⟩ := HenselianRing.is_henselian _ h_step_16576 (WittVector.teichmuller p a) (by
      rw [witt_ideal_iff_lem, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha,
          mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (witt_ideal_iff_lem p _).1 h_step_30364
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end AuxNs5376

open AuxNs5376

theorem aux_lem_3259 : AuxNs5376 := by
  intro p _ q G _ hG hg h_step_54303 u w hΔ hrel
  classical
  set f := mvpolyPolyAevalDef_5 G with h_step_21895
  set φ : WittVector p (aux_sym_1256.aux_sym_7932 p) →+* aux_sym_1256.aux_sym_7932 p := WittVector.constantCoeff
  have hg0 : auxDef_426 G 0 1 ≠ 0 := hg.ne_zero
  have aux_sym_8921 : f.natDegree = q := poly_eq_of_mvpoly_lem_12 hG hg0
  have hlead : f.leadingCoeff = auxDef_426 G 0 1 := by
    rw [leadingCoeff, aux_sym_8921, h_step_21895, coeff_eq_of_mvpoly_lem_81 hG]
  have aux_sym_706 : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (auxDef_426 G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have h_step_33452 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), aux_sym_8921]
  have hc : φ h_step_54303 ≠ 0 := (hΔ.map φ).ne_zero
  have h_step_36098 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ h_step_54303) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ h_step_54303)⁻¹ * u.map φ, Polynomial.C (φ h_step_54303)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ h_step_54303)⁻¹ * u.map φ * fb + Polynomial.C (φ h_step_54303)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ h_step_54303)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [h_step_36098, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := aux_sym_1256.aux_sym_7932 p) (B := aux_sym_1256.aux_sym_7932 p)
        (p := fb)
    simpa [aroots, h_step_33452] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → aux_sym_1256.aux_sym_7932 p := fun v => (e.symm v : aux_sym_1256.aux_sym_7932 p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have h_step_16978 : fb ≠ 0 := fun h => by simp [h] at h_step_33452; omega
  have aux_sym_5102 : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots h_step_16978).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have aux_sym_2511 : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) h_step_36098
    simp only [eval_add, eval_mul, aux_sym_5102 v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (aux_sym_1256.aux_sym_7932 p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    witt_coeff_eq_zero_lem p f (by rw [hlead]; exact hg) (a v) (aux_sym_5102 v) (aux_sym_2511 v)
  choose θ h_step_14683 h_step_2607 using hL
  have h_step_54337 : (fun v => (θ v).coeff 0) = a := funext h_step_2607
  have h_step_25734 : Function.Injective θ := fun v v' h => ha (by rw [← h_step_2607, ← h_step_2607, h])
  refine ⟨θ, by rw [h_step_54337]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map h_step_25734 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots aux_sym_706).2 (h_step_14683 v)
  have h_step_48925 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [h_step_48925, ← aux_sym_8921]; exact card_roots' f)
  have hfac : f = Polynomial.C (auxDef_426 G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, h_step_48925, aux_sym_8921])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine eq_of_mvpoly_lem_9 hG (mvpoly_prod_lem_3 _ θ) ?_
  rw [mvpoly_poly_eq_lem_52, ← h_step_21895]
  exact hfac

end aux_sym_5167.AuxNs477

end

end
