module
public import Proofs.NumberField.NumberFieldPolyRingHom5
public import Proofs.Polynomial.PolyMatrixAlgHomLe
public import Proofs.Polynomial.PolyRingHomSubalgebra

@[expose] public section

noncomputable section

open NumberField Polynomial
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

theorem le_of_poly_lem_86 {p : F[X]} {r : ℕ} (hr : r ≤ G^[i] b) (hp : (auxDef_6454 F J).aux_decl_80.size p ≤ G^[i] b) :
    (auxDef_6454 F J).aux_decl_80.size (polyDef_12 r p) ≤ G^[i + 8] b := by
  unfold polyDef_12
  have hc : (auxDef_6454 F J).size p.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [aux_eq_lem_3499]
    exact (auxDef_6454 F J).aux_le_lem_10105 hG hp _
  have h1 : (auxDef_6454 F J).aux_decl_80.size (p * C p.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (auxDef_6454 F J).aux_decl_80.aux_sym_351 hG (hG.up hp (by omega)) ((auxDef_6454 F J).aux_sym_7420 hG hc)
  have h2 : (auxDef_6454 F J).aux_decl_80.size ((X : F[X]) ^ (r - p.natDegree)) ≤ G^[i + 2] b :=
    (auxDef_6454 F J).aux_decl_80.aux_sym_32 hG ((auxDef_6454 F J).aux_le_lem_6656 hG)
      (hG.up ((Nat.sub_le _ _).trans hr) (by omega))
  exact hG.up ((auxDef_6454 F J).aux_decl_80.aux_sym_351 hG h2 h1) (by omega)

theorem le_of_poly_lem_55 {p q D : F[X]} (hD : D ≠ 0) (h : q * D = p)
    (hp : (auxDef_6454 F J).aux_decl_80.size p ≤ G^[i] b) (hD' : (auxDef_6454 F J).aux_decl_80.size D ≤ G^[i] b) :
    (auxDef_6454 F J).aux_decl_80.size q ≤ G^[i + 16] b := by
  have h_step_16576 := monic_mul_leadingCoeff_inv hD
  have hq : q = (p * C D.leadingCoeff⁻¹) /ₘ (D * C D.leadingCoeff⁻¹) := by
    rw [← h, mul_assoc, mul_comm q, mul_divByMonic_cancel_left q h_step_16576]
  have hc : (auxDef_6454 F J).size D.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [aux_eq_lem_3499]
    exact (auxDef_6454 F J).aux_le_lem_10105 hG hD' _
  have h1 : (auxDef_6454 F J).aux_decl_80.size (p * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (auxDef_6454 F J).aux_decl_80.aux_sym_351 hG (hG.up hp (by omega)) ((auxDef_6454 F J).aux_sym_7420 hG hc)
  have h2 : (auxDef_6454 F J).aux_decl_80.size (D * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (auxDef_6454 F J).aux_decl_80.aux_sym_351 hG (hG.up hD' (by omega)) ((auxDef_6454 F J).aux_sym_7420 hG hc)
  rw [hq]
  exact hG.up ((auxDef_6454 F J).aux_le_lem_2230 hG h1 h2) (by omega)

theorem le_of_poly_lem_128 {m n a : F[X]} (hm : m.Monic) (aux_sym_8921 : a.degree < m.degree) (h : m ∣ 1 - a * n)
    (hm' : (auxDef_6454 F J).aux_decl_80.size m ≤ G^[i] b) (hn : (auxDef_6454 F J).aux_decl_80.size n ≤ G^[i] b) :
    (auxDef_6454 F J).aux_decl_80.size a ≤ G^[i + 16] b := by
  by_cases hd : m.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hd, degree_one] at aux_sym_8921
    have ha : a = 0 := by
      by_contra ha
      exact absurd (zero_le_degree_iff.mpr ha) (not_le.mpr aux_sym_8921)
    rw [ha]
    exact (auxDef_6454 F J).aux_decl_80.aux_le_lem_111 hG
  obtain ⟨k, hk⟩ := h
  have hcop : IsCoprime m n := ⟨k, a, by linear_combination -hk⟩
  obtain ⟨u, v, -, aux_sym_6589, huv, -, hvs⟩ := (auxDef_6454 F J).poly_le_lem_131 hG hm' hn
    ((auxDef_6454 F J).poly_le_lem_3 hG hm') ((auxDef_6454 F J).poly_le_lem_3 hG hn) le_rfl le_rfl (Or.inl hd)
  have hres : resultant m n m.natDegree n.natDegree ≠ 0 := resultant_ne_zero m n hcop
  set r := resultant m n m.natDegree n.natDegree with hr
  have h_step_12771 : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]
  have hw : m ∣ (a - C r⁻¹ * v) * n :=
    ⟨-k + C r⁻¹ * u, by linear_combination -hk - C r⁻¹ * huv - h_step_12771⟩
  have h_step_54001 : (a - C r⁻¹ * v).degree < m.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt aux_sym_8921 ?_)
    rw [degree_C_mul (inv_ne_zero hres), degree_eq_natDegree hm.ne_zero]
    exact aux_sym_6589
  have ha : a = C r⁻¹ * v :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hw) h_step_54001)
  have hrs : (auxDef_6454 F J).size r⁻¹ ≤ G^[i + 9] b := by
    rw [aux_eq_lem_3499]
    exact hG.up ((auxDef_6454 F J).poly_le_lem_9 hG hm' hn ((auxDef_6454 F J).poly_le_lem_3 hG hm')
      ((auxDef_6454 F J).poly_le_lem_3 hG hn)) (by omega)
  rw [ha]
  exact hG.up ((auxDef_6454 F J).aux_decl_80.aux_sym_351 hG ((auxDef_6454 F J).aux_sym_7420 hG hrs) hvs) (by omega)

end aux_sym_5167.aux_sym_3096
