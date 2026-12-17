import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation14
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6
import Proofs.Matrix.MatrixDetSubmodule4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.X.MvpolyPolyNs45

open MvPolynomial aux_sym_8266.G aux_sym_8266.E

noncomputable section

abbrev aux_sym_3623 : Type := MvPolynomial (Fin 10) ℚ

abbrev aux_sym_7848 : aux_sym_703 →+* aux_sym_3623 := map (Int.castRingHom ℚ)

theorem aux_injective_lem_9 : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem aux_lem_8156 : Function.Injective aux_sym_7848 := map_injective _ aux_injective_lem_9

theorem mvpoly_eq_lem_122 (p : aux_sym_703) : (aux_sym_7848 p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ aux_injective_lem_9]

theorem aux_eq_lem_1663 (p : aux_sym_703) : (aux_sym_7848 p).vars = p.vars := vars_map_of_injective _ aux_injective_lem_9

theorem aux_lem_28136 {w : Fin 10} {N : aux_sym_703} (h : AuxNs5705 w N) : AuxNs5705 w (aux_sym_7848 N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [aux_eq_lem_1663]; exact h.1.1
  · rw [mvpoly_eq_lem_122, coeff_map]; exact fun h' => h.1.2 (aux_injective_lem_9 (by simpa using h'))
  · rw [mvpoly_eq_lem_122]; exact h.2

theorem mvpoly_le_lem_160 (p q : aux_sym_3623) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem aux_lem_24080 (w : Fin 10) (N R d : aux_sym_3623) (hN : AuxNs5705 w N) (hR : R ≠ 0)
    (h_step_37551 : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have aux_sym_6804 : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact aux_sym_6804 he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact aux_sym_6804 he
  have aux_sym_706 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have h_step_51560 : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (h_step_37551 m hm).le)
  have h_step_54001 : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd aux_sym_706] at h_step_51560; omega
  have h_step_12667 : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have aux_sym_8921 := totalDegree_mul_of_isDomain hd he0
  rw [← he] at aux_sym_8921
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, h_step_54001, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have aux_sym_6653 : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at aux_sym_6653
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at aux_sym_6653; exact hd aux_sym_6653
  rw [aux_sym_6653]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem aux_lem_31428 (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (aux_sym_3759 aux_sym_3389 : aux_sym_703) (hN : AuxNs5705 w aux_sym_3759)
    (hc : auxDef_12868 z aux_sym_3759 aux_sym_3389) : IsRelPrime (aux_sym_7848 aux_sym_3759) (aux_sym_7848 aux_sym_3389) := by
  obtain ⟨A, B, -, -, aux_sym_8036, aux_sym_6589⟩ := hc
  intro d h1 h2
  refine aux_lem_24080 w (aux_sym_7848 aux_sym_3759) (aux_sym_7848 (A * aux_sym_3759 + B * aux_sym_3389)) d (aux_lem_28136 hN) ?_ ?_ h1 ?_
  · exact fun h => aux_sym_8036 (aux_lem_8156 (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ aux_injective_lem_9] at hm
    by_contra hmw
    have hw : w ∈ (A * aux_sym_3759 + B * aux_sym_3389).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := aux_sym_6589 hw
    simp [aux_sym_5967] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def aux_sym_18 (w : Fin 10) : aux_sym_3623 →ₐ[ℚ] aux_sym_3623 := bind₁ (fun i => if i ≤ w then (X i : aux_sym_3623) else 0)

theorem aux_eq_lem_8447 (w : Fin 10) (p : aux_sym_3623) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : aux_sym_18 w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (aux_sym_18 w).toRingHom) (f₂ := RingHom.id aux_sym_3623)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [aux_sym_18]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [aux_sym_18, this]

theorem aux_le_lem_6094 (w : Fin 10) (p : aux_sym_3623) : aux_sym_18 w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : aux_sym_3623) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with h_step_26083
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact h_step_26083
  · simp at hj

theorem aux_le_lem_2670 (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem mvpoly_ne_zero_lem_18 (h_step_33982 : mvpolyPolyCardDef_6) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (aux_sym_3759 aux_sym_3389 : aux_sym_703) (hN : AuxNs5705 w aux_sym_3759)
    (h_step_3918 : aux_sym_3759.totalDegree ≤ δ ^ 14) (hbs : aux_sym_7848 aux_sym_3389 ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (aux_sym_7917 : aux_sym_3389.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (aux_sym_7848 aux_sym_3759) (aux_sym_7848 aux_sym_3389)) :
    ∃ α β P : aux_sym_3623, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * aux_sym_7848 aux_sym_3759 + β * aux_sym_7848 aux_sym_3389 := by
  classical
  obtain ⟨h_step_10567, h_step_7190⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, aux_sym_3759.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ h_step_7190
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have aux_sym_4153 : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_step_2122 : w.val ≤ 9 := by have := w.isLt; omega
  have h_step_38299 : aux_sym_7848 aux_sym_3759 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, aux_eq_lem_1663]; intro i hi
    have := h_step_10567.1 (Finset.mem_coe.mp hi); simpa [aux_sym_277] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have h_step_43751 : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → aux_sym_3623 := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have h_step_33150 : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → aux_sym_3623 := fun ι => M ι.2 * aux_sym_7848 aux_sym_3389 ^ (ι.1 : ℕ)
  have h_step_3514 : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := h_step_33150 ι.2
    have h2 : (aux_sym_7848 aux_sym_3389 ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [mvpoly_eq_lem_122]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) aux_sym_7917).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial aux_sym_3623 := fun j => Polynomial.C (if j = w then aux_sym_7848 aux_sym_3759 else X j)
  have h_step_38770 : ∀ j : Fin 10, w.val ≤ j.val → AuxNs5705 j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with h_step_26083
    · subst h_step_26083; exact aux_lem_28136 ⟨h_step_10567, h_step_7190⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [aux_sym_277]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have h_step_47511 : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ aux_sym_6156 (n := 10) w.val := by simp [aux_sym_6156]
  have aux_sym_8200 : ∏ j ∈ aux_sym_6156 (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, mvpoly_eq_lem_122, hD]
    · intro j _ h_step_26083; simp [Rel, h_step_26083, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have h_step_40890 : 1 * (∏ j ∈ aux_sym_6156 (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [aux_sym_8200, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h_step_2122)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, aux_sym_10642, A, -, hA⟩ := h_step_33982 10 w.val 1 0 (11 * a) Rel I Ψ h_step_38770 h_step_47511 h_step_3514 h_step_40890
  have h_step_37854 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at h_step_37854
  have h_step_54115 : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (aux_le_lem_2670 w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = aux_sym_18 w ((A w).coeff 0) * aux_sym_7848 aux_sym_3759 := by
    have h1 := congrArg (aux_sym_18 w) (sub_eq_zero.mp h_step_37854)
    rw [aux_eq_lem_8447 w _ h_step_54115, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [aux_eq_lem_8447 w _ h_step_38299]
    · intro j hj h_step_26083
      have hj' : ¬ j ≤ w := by
        intro hle; apply h_step_26083; simp [aux_sym_6156] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [h_step_26083, aux_sym_18, hj']
    · intro h; exact absurd hwu h
  let aux_sym_7951 : Polynomial aux_sym_3623 := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have h_step_7233 : aux_sym_7951.eval (aux_sym_7848 aux_sym_3389) = ∑ ι, v ι • Ψ ι := by
    simp only [aux_sym_7951, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have h_step_33502 : ∀ j, aux_sym_7951.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [aux_sym_7951, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have h_step_51047 : ∀ j, aux_sym_7951.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [h_step_33502]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have h_step_3405 : ∀ j, (aux_sym_7951.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [h_step_33502]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (h_step_33150 _)
    · simp
  have h_step_24532 : aux_sym_7951 ≠ 0 := by
    obtain ⟨h_step_55939, h_step_49950⟩ := Function.ne_iff.mp aux_sym_10642
    intro hP
    have h1 : (aux_sym_7951.coeff (h_step_55939.1 : ℕ)).coeff (e h_step_55939.2) = v h_step_55939 := by
      rw [h_step_33502, coeff_sum, Finset.sum_eq_single h_step_55939]
      · simp [M, coeff_monomial]
      · intro ι _ aux_sym_8036
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro aux_sym_5187; exact aux_sym_8036 (Prod.ext (Fin.ext h) (h_step_43751 aux_sym_5187))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact h_step_49950 h1.symm
  obtain ⟨Q, hQ, h_step_12133⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd aux_sym_7951 h_step_24532 0
  simp only [map_zero, sub_zero] at hQ h_step_12133
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 aux_sym_7951 = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have aux_sym_9943 : ∀ j, Q.coeff j = aux_sym_7951.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => h_step_12133 (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [aux_sym_9943]; exact h_step_51047 _
  have h_step_28935 : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [aux_sym_9943]; exact h_step_3405 _
  have hYE : Q.eval (aux_sym_7848 aux_sym_3389) = Q.divX.eval (aux_sym_7848 aux_sym_3389) * aux_sym_7848 aux_sym_3389 + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (aux_sym_7848 aux_sym_3389)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have h_step_13787 : (∑ ι, v ι • Ψ ι) = aux_sym_7848 aux_sym_3389 ^ r * Q.eval (aux_sym_7848 aux_sym_3389) := by
    rw [← h_step_7233, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have h_step_22882 : aux_sym_7848 aux_sym_3759 ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [mvpoly_eq_lem_122, totalDegree_zero] at this; omega
  have h_step_49094 : aux_sym_7848 aux_sym_3389 ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain h_step_22882 hu0
    rw [hu', totalDegree_one, mvpoly_eq_lem_122] at this
    omega
  have hdvd : aux_sym_7848 aux_sym_3759 ∣ aux_sym_7848 aux_sym_3389 ^ r * Q.eval (aux_sym_7848 aux_sym_3389) := ⟨aux_sym_18 w ((A w).coeff 0), by rw [← h_step_13787, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [aux_sym_9943]; exact supported_mono (aux_le_lem_2670 w) (h_step_51047 _)
  have h_step_28320 : Q.eval (aux_sym_7848 aux_sym_3389) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have h_step_47734 : Q.divX.eval (aux_sym_7848 aux_sym_3389) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have h_step_18597 : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : aux_sym_7848 aux_sym_3759 * aux_sym_18 w α0 = aux_sym_7848 aux_sym_3759 * α0 := by
      have := congrArg (aux_sym_18 w) hα0
      rw [map_mul, aux_eq_lem_8447 w _ h_step_38299, aux_eq_lem_8447 w _ h_step_28320] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ h_step_22882 h1]; exact aux_le_lem_6094 w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (h_step_3514 ι))
  have h_step_53363 : (Q.eval (aux_sym_7848 aux_sym_3389)).totalDegree ≤ 11 * a := by
    have := mvpoly_le_lem_160 (aux_sym_7848 aux_sym_3389 ^ r) (Q.eval (aux_sym_7848 aux_sym_3389)) (pow_ne_zero _ h_step_49094); rw [← h_step_13787] at this; omega
  have h_step_49984 : α0.totalDegree ≤ 11 * a := by
    have := mvpoly_le_lem_160 (aux_sym_7848 aux_sym_3759) α0 h_step_22882; rw [← hα0] at this; omega
  have h_step_24047 : (Q.divX.eval (aux_sym_7848 aux_sym_3389)).totalDegree ≤ 11 * a := by
    have h1 := mvpoly_le_lem_160 (aux_sym_7848 aux_sym_3389) (Q.divX.eval (aux_sym_7848 aux_sym_3389)) h_step_49094
    have h2 : aux_sym_7848 aux_sym_3389 * Q.divX.eval (aux_sym_7848 aux_sym_3389) = Q.eval (aux_sym_7848 aux_sym_3389) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le h_step_53363 (by omega)))
  have h_step_19826 : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have h_step_16601 : D ≤ δ ^ 14 := hD ▸ h_step_3918
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ h_step_16601)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (aux_sym_7848 aux_sym_3389), Q.coeff 0, hP0, hPs, h_step_18597, neg_mem h_step_47734, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def aux_sym_317 (f : aux_sym_703) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem aux_lem_20703 (f : aux_sym_703) (m : Fin 10 →₀ ℕ) : aux_sym_317 f m = f.coeff m := rfl

theorem aux_eq_lem_12553 (f : aux_sym_703) : sumDef_88 (aux_sym_317 f) = aux_sym_1060 f := by
  classical
  unfold sumDef_88 aux_sym_1060
  have : (aux_sym_317 f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, aux_lem_20703, mem_support_iff]
  rw [this]; rfl

theorem card_sum_ne_zero_lem_2 {T : Type} [Fintype T] (Φ : T → aux_sym_703) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, aux_sym_1060 (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • aux_sym_7848 (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, aux_sym_10642, hvb, h_step_2000⟩ := aux_sym_8266.G.aux_lem_13193 (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => aux_sym_317 (Φ (e i))) (e.symm t₀) (fun i => by rw [aux_eq_lem_12553]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : aux_sym_3623 => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [aux_lem_20703] using this⟩
  refine ⟨fun t => v (e.symm t), aux_sym_10642, fun t => hvb _, ?_⟩
  ext x
  have := h_step_2000 x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [aux_lem_20703] using this

theorem sum_subset_of_finset_lem (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : aux_sym_703).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem card_sum_le_of_finset_lem_18 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    aux_sym_1060 (∑ m : s, monomial m.1 (g m) : aux_sym_703) ≤ s.card * B := by
  refine (AuxNs4928.sum_le_of_mvpoly_finset_lem_12 _ _).trans ?_
  simp only [AuxNs4928.aux_eq_lem_10134]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem coeff_sum_eq_of_finset_lem_6 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : aux_sym_703).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem aux_lem_12311 (p : aux_sym_703) (q : aux_sym_3623) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem aux_subset_lem_191 (p : aux_sym_703) (q : aux_sym_3623) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, aux_sym_8526⟩ := hi
  exact ⟨d, h hd, aux_sym_8526⟩

theorem aux_le_lem_8643 (p : aux_sym_3623) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
  classical
  have := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin 10 => Finset.range (Dg + 1))
    (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ)) ?_ ?_
  · simpa [Fintype.card_piFinset] using this
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (monomial_le_degreeOf i (Finset.mem_coe.mp hm)).trans (degreeOf_le_totalDegree p i)
    show m i < Dg + 1
    omega
  · intro m _ m' _ h; exact DFunLike.coe_injective h

theorem sum_eq_lem_330 (p : aux_sym_3623) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem card_ne_zero_lem_3 (α β P : aux_sym_3623) (aux_sym_3759 aux_sym_3389 : aux_sym_703) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * aux_sym_7848 aux_sym_3759 + β * aux_sym_7848 aux_sym_3389) (hN : aux_sym_1060 aux_sym_3759 ≤ 2 ^ h) (hb : aux_sym_1060 aux_sym_3389 ≤ 2 ^ h) :
    ∃ αi βi Pi : aux_sym_703, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * aux_sym_3759 + βi * aux_sym_3389 ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        aux_sym_1060 αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ aux_sym_1060 βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        aux_sym_1060 Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨aux_sym_3731, hμ0⟩ := ne_zero_iff.mp hP0
  have h_step_11250 : aux_sym_3731 ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → aux_sym_703 := Sum.elim (fun m => monomial m.1 1 * aux_sym_3759)
    (Sum.elim (fun m => monomial m.1 1 * aux_sym_3389) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, aux_sym_1060 (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (AuxNs4928.aux_le_lem_3409 _ _).trans (by rw [AuxNs4928.aux_eq_lem_10134]; simpa using hN)
    · exact (AuxNs4928.aux_le_lem_3409 _ _).trans (by rw [AuxNs4928.aux_eq_lem_10134]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, AuxNs4928.aux_eq_lem_10134]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : aux_sym_3623) (f : aux_sym_703), ∑ m : p.support, p.coeff m.1 • aux_sym_7848 (monomial m.1 1 * f) = p * aux_sym_7848 f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, sum_eq_lem_330]
  have aux_sym_7858 : ∑ m : P.support, P.coeff m.1 • aux_sym_7848 (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [sum_eq_lem_330]
  have h_step_49645 : ∑ t, c t • aux_sym_7848 (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, aux_sym_7858, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨aux_sym_3731, h_step_11250⟩)
  obtain ⟨d, aux_sym_6653, hdb, h_step_31379⟩ := card_sum_ne_zero_lem_2 Φ c t₀ h hΦ hμ0 h_step_49645
  let αi : aux_sym_703 := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : aux_sym_703 := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : aux_sym_703 := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : aux_sym_703),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have aux_sym_2616 : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : aux_sym_703) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have h_step_43273 : Pi = αi * aux_sym_3759 + βi * aux_sym_3389 := by
    have := h_step_31379
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, aux_sym_2616] at this
    linear_combination -this
  have h_step_35101 : Pi ≠ 0 := by
    intro h0
    have := coeff_sum_eq_of_finset_lem_6 P.support (fun m => d (Sum.inr (Sum.inr m))) aux_sym_3731 h_step_11250
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : aux_sym_703) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact aux_sym_6653 this.symm
  refine ⟨αi, βi, Pi, h_step_35101, sum_subset_of_finset_lem _ _, sum_subset_of_finset_lem _ _, sum_subset_of_finset_lem _ _, h_step_43273, ?_⟩
  intro n hn
  have h_step_14040 : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have h_step_8920 : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [h_step_14040]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (card_sum_le_of_finset_lem_18 _ _ _ fun m => h_step_8920 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (card_sum_le_of_finset_lem_18 _ _ _ fun m => h_step_8920 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (card_sum_le_of_finset_lem_18 _ _ _ fun m => h_step_8920 _).trans (Nat.mul_le_mul_right _ (by omega))

theorem aux_sym_1232 (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
    n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ (δ ^ 1530) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hN : n ≤ δ ^ 612 := by
    have h1 : δ ^ 61 + 1 ≤ 2 * δ ^ 61 := by have := Nat.one_le_pow 61 δ hδ1; omega
    have h2 : 3 * 2 ^ 10 ≤ δ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 2)
    calc n ≤ 3 * (2 * δ ^ 61) ^ 10 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 3 * 2 ^ 10 * δ ^ 610 := by ring
      _ ≤ δ ^ 2 * δ ^ 610 := Nat.mul_le_mul_right _ h2
      _ = δ ^ 612 := by ring
  have h3 : 2 * δ ^ 892 + n + 1 ≤ δ ^ 893 := by
    have a1 : δ ^ 612 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 := Nat.one_le_pow 892 δ hδ1
    have a3 : δ ^ 892 * 4 ≤ δ ^ 893 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 1530 :=
    calc n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 612 * δ ^ 893 := Nat.mul_le_mul hN h3
      _ = δ ^ 1505 := by ring
      _ ≤ δ ^ 1530 := Nat.pow_le_pow_right hδ1 (by norm_num)
  calc n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ n * 2 ^ (n * (2 * δ ^ 892 + n)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    _ = 2 ^ (n * (2 * δ ^ 892 + n + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (δ ^ 1530) := Nat.pow_le_pow_right (by norm_num) h4

theorem aux_le_lem_5220 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    x ≤ 2 ^ (δ ^ 892) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have h1 : δ ^ 14 + 2 ≤ 2 ^ (δ ^ 15) := by
    have a : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have := Nat.one_le_pow 14 δ hδ1
      have b : δ ^ 14 * 1024 ≤ δ ^ 15 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ
      omega
    exact a.trans (Nat.lt_two_pow_self (n := δ ^ 15)).le
  have h2 : (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ (δ ^ 29) := by
    calc (δ ^ 14 + 2) ^ (δ ^ 14) ≤ (2 ^ (δ ^ 15)) ^ (δ ^ 14) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (δ ^ 29) := by rw [← pow_mul, ← pow_add]
  have h3 : δ ^ 312 + δ ^ 29 ≤ δ ^ 892 := by
    have a1 : δ ^ 29 ≤ δ ^ 312 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 : δ ^ 313 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a3 : δ ^ 312 * 2 ≤ δ ^ 313 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc x ≤ 2 ^ (δ ^ 312) * 2 ^ (δ ^ 29) := hx.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (δ ^ 312 + δ ^ 29) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (δ ^ 892) := Nat.pow_le_pow_right (by norm_num) h3

end

end aux_sym_8266.X.MvpolyPolyNs45

namespace aux_sym_8266.X

open MvPolynomial aux_sym_8266.G aux_sym_8266.E aux_sym_8266.X.MvpolyPolyNs45

theorem aux_lem_16318 (h_step_33982 : mvpolyPolyCardDef_6) : aux_sym_5185 := by
  intro z δ w hz hδ aux_sym_3759 aux_sym_3389 hN h_step_3918 h_step_45970 hbv aux_sym_7917 aux_sym_9715 hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : aux_sym_7848 aux_sym_3389 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, aux_eq_lem_1663]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [aux_sym_5967] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, h_step_42465, h_step_42946, h_step_54590, h_step_38061, h_step_28935, hrel⟩ :=
    mvpoly_ne_zero_lem_18 h_step_33982 w δ hδ aux_sym_3759 aux_sym_3389 hN h_step_3918 hbs aux_sym_7917 (aux_lem_31428 w z hz aux_sym_3759 aux_sym_3389 hN hc)
  obtain ⟨αi, βi, Pi, h_step_35101, h_step_12798, h_step_56022, h_step_55832, h_step_43273, hnorm⟩ :=
    card_ne_zero_lem_3 α β P aux_sym_3759 aux_sym_3389 (δ ^ 892) hP0 hrel (aux_le_lem_5220 δ hδ _ h_step_45970) aux_sym_9715
  have c1 := aux_le_lem_8643 α _ h_step_54590
  have c2 := aux_le_lem_8643 β _ h_step_38061
  have aux_sym_10146 := aux_le_lem_8643 P _ h_step_28935
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := aux_sym_1232 δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have h_step_34886 : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have aux_sym_3543 : ∀ (p : aux_sym_703) (q : aux_sym_3623), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ aux_sym_5967 z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (aux_subset_lem_191 p q hpq hi))
    have := Fin.le_def.mp this
    simp [aux_sym_5967]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← h_step_43273]
  refine ⟨aux_sym_3543 αi α h_step_12798 h_step_42465, aux_sym_3543 βi β h_step_56022 h_step_42946, h_step_35101, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (aux_subset_lem_191 Pi P h_step_55832 hi))
    have := Fin.lt_def.mp this
    simp [aux_sym_5967]; omega
  · exact (aux_lem_12311 αi α h_step_12798).trans (h_step_54590.trans h_step_34886)
  · exact (aux_lem_12311 βi β h_step_56022).trans (h_step_38061.trans h_step_34886)
  · exact (aux_lem_12311 Pi P h_step_55832).trans (h_step_28935.trans h_step_34886)

end aux_sym_8266.X
