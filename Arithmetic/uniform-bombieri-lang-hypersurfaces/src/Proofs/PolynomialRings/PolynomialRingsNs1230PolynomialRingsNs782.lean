import Mathlib
import Proofs.AbelianHeights.XMvpolyPolyStruct20
import Proofs.PolynomialRings.GCoeffSumMem
import Proofs.MatrixLinear.MatrixLinearNs2176MatrixMatrix4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1230

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E

noncomputable section

abbrev PolynomialRingsNs782 : Type := MvPolynomial (Fin 10) ℚ

abbrev injDef_100 : MvpolyPolyStruct20 →+* PolynomialRingsNs782 := map (Int.castRingHom ℚ)

theorem inj_eq_lem_12 : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem inj_tot_deg_eq_lem : Function.Injective injDef_100 := map_injective _ inj_eq_lem_12

theorem supp_tot_deg_eq_lem (p : MvpolyPolyStruct20) : (injDef_100 p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ inj_eq_lem_12]

theorem polynomial_rings_eq_lem_696 (p : MvpolyPolyStruct20) : (injDef_100 p).vars = p.vars := vars_map_of_injective _ inj_eq_lem_12

theorem coeff_tot_deg_ne_zero_lem {w : Fin 10} {N : MvpolyPolyStruct20} (h : CombinatoricsGraphNs888 w N) : CombinatoricsGraphNs888 w (injDef_100 N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [polynomial_rings_eq_lem_696]; exact h.1.1
  · rw [supp_tot_deg_eq_lem, coeff_map]; exact fun h' => h.1.2 (inj_eq_lem_12 (by simpa using h'))
  · rw [supp_tot_deg_eq_lem]; exact h.2

theorem supp_tot_deg_ne_zero_lem (p q : PolynomialRingsNs782) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem polynomial_rings_prop_of_supp_lem_6 (w : Fin 10) (N R d : PolynomialRingsNs782) (hN : CombinatoricsGraphNs888 w N) (hR : R ≠ 0)
    (h_supp_mem_hyp_58 : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have val_fld_4070 : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact val_fld_4070 he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact val_fld_4070 he
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have h_deg_hyp_20 : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (h_supp_mem_hyp_58 m hm).le)
  have h_deg_hyp_22 : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd core_arithmetic_eq_zero_lem_46] at h_deg_hyp_20; omega
  have h_deg_tot_deg_le_hyp : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have IsPolyCoeffNatDegLePred6 := totalDegree_mul_of_isDomain hd he0
  rw [← he] at IsPolyCoeffNatDegLePred6
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, h_deg_hyp_22, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have core_arithmetic_exists_lem_828 : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at core_arithmetic_exists_lem_828
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at core_arithmetic_exists_lem_828; exact hd core_arithmetic_exists_lem_828
  rw [core_arithmetic_exists_lem_828]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem prime_prop_lem_48 (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (MatrixLinearNs996 matrix_linear_eq_lem_4104 : MvpolyPolyStruct20) (hN : CombinatoricsGraphNs888 w MatrixLinearNs996)
    (hc : IsPolyExistsPred32 z MatrixLinearNs996 matrix_linear_eq_lem_4104) : IsRelPrime (injDef_100 MatrixLinearNs996) (injDef_100 matrix_linear_eq_lem_4104) := by
  obtain ⟨A, B, -, -, coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_15176⟩ := hc
  intro d h1 h2
  refine polynomial_rings_prop_of_supp_lem_6 w (injDef_100 MatrixLinearNs996) (injDef_100 (A * MatrixLinearNs996 + B * matrix_linear_eq_lem_4104)) d (coeff_tot_deg_ne_zero_lem hN) ?_ ?_ h1 ?_
  · exact fun h => coeff_ne_zero_of_val_lem (inj_tot_deg_eq_lem (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ inj_eq_lem_12] at hm
    by_contra hmw
    have hw : w ∈ (A * MatrixLinearNs996 + B * matrix_linear_eq_lem_4104).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := core_arithmetic_eq_lem_15176 hw
    simp [IsPolynomialRingsLtPred94] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def IsSuppAbsLePred (w : Fin 10) : PolynomialRingsNs782 →ₐ[ℚ] PolynomialRingsNs782 := bind₁ (fun i => if i ≤ w then (X i : PolynomialRingsNs782) else 0)

theorem supp_eq_of_abs_lem_2 (w : Fin 10) (p : PolynomialRingsNs782) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : IsSuppAbsLePred w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (IsSuppAbsLePred w).toRingHom) (f₂ := RingHom.id PolynomialRingsNs782)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [IsSuppAbsLePred]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [IsSuppAbsLePred, this]

theorem supp_abs_le_lem_6 (w : Fin 10) (p : PolynomialRingsNs782) : IsSuppAbsLePred w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : PolynomialRingsNs782) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with h_step_hyp_29518
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact h_step_hyp_29518
  · simp at hj

theorem prime_supp_tot_deg_exists_lem (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem supp_tot_deg_ne_zero_of_prime_lem (h_step_hyp_38484 : IsMvpolyPolyCoeffLePred18) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (MatrixLinearNs996 matrix_linear_eq_lem_4104 : MvpolyPolyStruct20) (hN : CombinatoricsGraphNs888 w MatrixLinearNs996)
    (h_tot_deg_le_hyp_6 : MatrixLinearNs996.totalDegree ≤ δ ^ 14) (hbs : injDef_100 matrix_linear_eq_lem_4104 ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (supp_coeff_le_of_mvpoly_poly_lem_80 : matrix_linear_eq_lem_4104.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (injDef_100 MatrixLinearNs996) (injDef_100 matrix_linear_eq_lem_4104)) :
    ∃ α β P : PolynomialRingsNs782, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * injDef_100 MatrixLinearNs996 + β * injDef_100 matrix_linear_eq_lem_4104 := by
  classical
  obtain ⟨h_ne_zero_hyp_354, h_le_hyp_1950⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, MatrixLinearNs996.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ h_le_hyp_1950
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have polynomial_rings_lt_lem_106 : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_le_hyp_590 : w.val ≤ 9 := by have := w.isLt; omega
  have h_supp_mem_hyp_60 : injDef_100 MatrixLinearNs996 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, polynomial_rings_eq_lem_696]; intro i hi
    have := h_ne_zero_hyp_354.1 (Finset.mem_coe.mp hi); simpa [IsPolynomialRingsLePred] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have h_inj_hyp_274 : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → PolynomialRingsNs782 := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have h_log_hyp_324 : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → PolynomialRingsNs782 := fun ι => M ι.2 * injDef_100 matrix_linear_eq_lem_4104 ^ (ι.1 : ℕ)
  have h_step_hyp_4002 : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := h_log_hyp_324 ι.2
    have h2 : (injDef_100 matrix_linear_eq_lem_4104 ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [supp_tot_deg_eq_lem]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) supp_coeff_le_of_mvpoly_poly_lem_80).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial PolynomialRingsNs782 := fun j => Polynomial.C (if j = w then injDef_100 MatrixLinearNs996 else X j)
  have h_step_hyp_43882 : ∀ j : Fin 10, w.val ≤ j.val → CombinatoricsGraphNs888 j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with h_step_hyp_29518
    · subst h_step_hyp_29518; exact coeff_tot_deg_ne_zero_lem ⟨h_ne_zero_hyp_354, h_le_hyp_1950⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [IsPolynomialRingsLePred]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have h_step_hyp_53686 : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ IsPolynomialRingsLePred120 (n := 10) w.val := by simp [IsPolynomialRingsLePred120]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j ∈ IsPolynomialRingsLePred120 (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, supp_tot_deg_eq_lem, hD]
    · intro j _ h_step_hyp_29518; simp [Rel, h_step_hyp_29518, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have h_card_hyp_132 : 1 * (∏ j ∈ IsPolynomialRingsLePred120 (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [mvpoly_poly_tot_deg_le_lem_206, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h_le_hyp_590)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, abs_sum_le_lem_246, A, -, hA⟩ := h_step_hyp_38484 10 w.val 1 0 (11 * a) Rel I Ψ h_step_hyp_43882 h_step_hyp_53686 h_step_hyp_4002 h_card_hyp_132
  have h_ne_zero_hyp_1368 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at h_ne_zero_hyp_1368
  have h_mem_hyp_4196 : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (prime_supp_tot_deg_exists_lem w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = IsSuppAbsLePred w ((A w).coeff 0) * injDef_100 MatrixLinearNs996 := by
    have h1 := congrArg (IsSuppAbsLePred w) (sub_eq_zero.mp h_ne_zero_hyp_1368)
    rw [supp_eq_of_abs_lem_2 w _ h_mem_hyp_4196, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [supp_eq_of_abs_lem_2 w _ h_supp_mem_hyp_60]
    · intro j hj h_step_hyp_29518
      have hj' : ¬ j ≤ w := by
        intro hle; apply h_step_hyp_29518; simp [IsPolynomialRingsLePred120] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [h_step_hyp_29518, IsSuppAbsLePred, hj']
    · intro h; exact absurd hwu h
  let MatrixLinearNs2040 : Polynomial PolynomialRingsNs782 := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have h_step_hyp_8238 : MatrixLinearNs2040.eval (injDef_100 matrix_linear_eq_lem_4104) = ∑ ι, v ι • Ψ ι := by
    simp only [MatrixLinearNs2040, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have h_coeff_hyp_52 : ∀ j, MatrixLinearNs2040.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [MatrixLinearNs2040, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have h_supp_coeff_mem_hyp_4 : ∀ j, MatrixLinearNs2040.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [h_coeff_hyp_52]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have h_step_hyp_3870 : ∀ j, (MatrixLinearNs2040.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [h_coeff_hyp_52]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (h_log_hyp_324 _)
    · simp
  have h_ne_zero_hyp_874 : MatrixLinearNs2040 ≠ 0 := by
    obtain ⟨h_step_hyp_63156, h_lt_hyp_2068⟩ := Function.ne_iff.mp abs_sum_le_lem_246
    intro hP
    have h1 : (MatrixLinearNs2040.coeff (h_step_hyp_63156.1 : ℕ)).coeff (e h_step_hyp_63156.2) = v h_step_hyp_63156 := by
      rw [h_coeff_hyp_52, coeff_sum, Finset.sum_eq_single h_step_hyp_63156]
      · simp [M, coeff_monomial]
      · intro ι _ coeff_ne_zero_of_val_lem
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro matrix_linear_eq_lem_6442; exact coeff_ne_zero_of_val_lem (Prod.ext (Fin.ext h) (h_inj_hyp_274 matrix_linear_eq_lem_6442))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact h_lt_hyp_2068 h1.symm
  obtain ⟨Q, hQ, h_le_hyp_3318⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd MatrixLinearNs2040 h_ne_zero_hyp_874 0
  simp only [map_zero, sub_zero] at hQ h_le_hyp_3318
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 MatrixLinearNs2040 = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have matrix_linear_eq_lem_12664 : ∀ j, Q.coeff j = MatrixLinearNs2040.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => h_le_hyp_3318 (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [matrix_linear_eq_lem_12664]; exact h_supp_coeff_mem_hyp_4 _
  have h_eq_hyp_4996 : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [matrix_linear_eq_lem_12664]; exact h_step_hyp_3870 _
  have hYE : Q.eval (injDef_100 matrix_linear_eq_lem_4104) = Q.divX.eval (injDef_100 matrix_linear_eq_lem_4104) * injDef_100 matrix_linear_eq_lem_4104 + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (injDef_100 matrix_linear_eq_lem_4104)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have h_sum_eq_hyp_14 : (∑ ι, v ι • Ψ ι) = injDef_100 matrix_linear_eq_lem_4104 ^ r * Q.eval (injDef_100 matrix_linear_eq_lem_4104) := by
    rw [← h_step_hyp_8238, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have h_ne_zero_hyp_804 : injDef_100 MatrixLinearNs996 ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [supp_tot_deg_eq_lem, totalDegree_zero] at this; omega
  have h_ne_zero_hyp_1848 : injDef_100 matrix_linear_eq_lem_4104 ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain h_ne_zero_hyp_804 hu0
    rw [hu', totalDegree_one, supp_tot_deg_eq_lem] at this
    omega
  have hdvd : injDef_100 MatrixLinearNs996 ∣ injDef_100 matrix_linear_eq_lem_4104 ^ r * Q.eval (injDef_100 matrix_linear_eq_lem_4104) := ⟨IsSuppAbsLePred w ((A w).coeff 0), by rw [← h_sum_eq_hyp_14, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [matrix_linear_eq_lem_12664]; exact supported_mono (prime_supp_tot_deg_exists_lem w) (h_supp_coeff_mem_hyp_4 _)
  have h_step_hyp_32108 : Q.eval (injDef_100 matrix_linear_eq_lem_4104) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have h_step_hyp_53932 : Q.divX.eval (injDef_100 matrix_linear_eq_lem_4104) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have h_supp_mem_hyp_28 : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : injDef_100 MatrixLinearNs996 * IsSuppAbsLePred w α0 = injDef_100 MatrixLinearNs996 * α0 := by
      have := congrArg (IsSuppAbsLePred w) hα0
      rw [map_mul, supp_eq_of_abs_lem_2 w _ h_supp_mem_hyp_60, supp_eq_of_abs_lem_2 w _ h_step_hyp_32108] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ h_ne_zero_hyp_804 h1]; exact supp_abs_le_lem_6 w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (h_step_hyp_4002 ι))
  have h_tot_deg_le_hyp_96 : (Q.eval (injDef_100 matrix_linear_eq_lem_4104)).totalDegree ≤ 11 * a := by
    have := supp_tot_deg_ne_zero_lem (injDef_100 matrix_linear_eq_lem_4104 ^ r) (Q.eval (injDef_100 matrix_linear_eq_lem_4104)) (pow_ne_zero _ h_ne_zero_hyp_1848); rw [← h_sum_eq_hyp_14] at this; omega
  have h_tot_deg_le_hyp_90 : α0.totalDegree ≤ 11 * a := by
    have := supp_tot_deg_ne_zero_lem (injDef_100 MatrixLinearNs996) α0 h_ne_zero_hyp_804; rw [← hα0] at this; omega
  have h_tot_deg_le_hyp_34 : (Q.divX.eval (injDef_100 matrix_linear_eq_lem_4104)).totalDegree ≤ 11 * a := by
    have h1 := supp_tot_deg_ne_zero_lem (injDef_100 matrix_linear_eq_lem_4104) (Q.divX.eval (injDef_100 matrix_linear_eq_lem_4104)) h_ne_zero_hyp_1848
    have h2 : injDef_100 matrix_linear_eq_lem_4104 * Q.divX.eval (injDef_100 matrix_linear_eq_lem_4104) = Q.eval (injDef_100 matrix_linear_eq_lem_4104) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le h_tot_deg_le_hyp_96 (by omega)))
  have h_le_hyp_5506 : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have h_le_hyp_4568 : D ≤ δ ^ 14 := hD ▸ h_tot_deg_le_hyp_6
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ h_le_hyp_4568)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (injDef_100 matrix_linear_eq_lem_4104), Q.coeff 0, hP0, hPs, h_supp_mem_hyp_28, neg_mem h_step_hyp_53932, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def suppCoeffDef (f : MvpolyPolyStruct20) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem coeff_eq_lem_636 (f : MvpolyPolyStruct20) (m : Fin 10 →₀ ℕ) : suppCoeffDef f m = f.coeff m := rfl

theorem supp_eq_lem_54 (f : MvpolyPolyStruct20) : mvpolyPolySuppDef_34 (suppCoeffDef f) = mvpolyPolySuppDef_6 f := by
  classical
  unfold mvpolyPolySuppDef_34 mvpolyPolySuppDef_6
  have : (suppCoeffDef f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, coeff_eq_lem_636, mem_support_iff]
  rw [this]; rfl

theorem card_abs_sum_ne_zero_lem {T : Type} [Fintype T] (Φ : T → MvpolyPolyStruct20) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, mvpolyPolySuppDef_6 (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • injDef_100 (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, abs_sum_le_lem_246, hvb, h_step_hyp_2338⟩ := AbelianHeightsNs446.G.matrix_linear_eq_lem_5546 (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => suppCoeffDef (Φ (e i))) (e.symm t₀) (fun i => by rw [supp_eq_lem_54]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : PolynomialRingsNs782 => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [coeff_eq_lem_636] using this⟩
  refine ⟨fun t => v (e.symm t), abs_sum_le_lem_246, fun t => hvb _, ?_⟩
  ext x
  have := h_step_hyp_2338 x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [coeff_eq_lem_636] using this

theorem supp_sum_subset_lem_2 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : MvpolyPolyStruct20).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem card_sum_le_of_abs_lem (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    mvpolyPolySuppDef_6 (∑ m : s, monomial m.1 (g m) : MvpolyPolyStruct20) ≤ s.card * B := by
  refine (ArtinGaloisCoreNs6.sum_le_of_mvpoly_poly_lem_46 _ _).trans ?_
  simp only [ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem coeff_sum_eq_lem_38 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : MvpolyPolyStruct20).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem supp_tot_deg_le_lem_2 (p : MvpolyPolyStruct20) (q : PolynomialRingsNs782) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem supp_subset_lem_70 (p : MvpolyPolyStruct20) (q : PolynomialRingsNs782) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, coreArithmeticDef_2274⟩ := hi
  exact ⟨d, h hd, coreArithmeticDef_2274⟩

theorem card_supp_le_of_mvpoly_poly_lem_30 (p : PolynomialRingsNs782) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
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

theorem supp_coeff_sum_mem_lem_26 (p : PolynomialRingsNs782) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem card_supp_ne_zero_lem (α β P : PolynomialRingsNs782) (MatrixLinearNs996 matrix_linear_eq_lem_4104 : MvpolyPolyStruct20) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * injDef_100 MatrixLinearNs996 + β * injDef_100 matrix_linear_eq_lem_4104) (hN : mvpolyPolySuppDef_6 MatrixLinearNs996 ≤ 2 ^ h) (hb : mvpolyPolySuppDef_6 matrix_linear_eq_lem_4104 ≤ 2 ^ h) :
    ∃ αi βi Pi : MvpolyPolyStruct20, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * MatrixLinearNs996 + βi * matrix_linear_eq_lem_4104 ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        mvpolyPolySuppDef_6 αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ mvpolyPolySuppDef_6 βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        mvpolyPolySuppDef_6 Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨core_arithmetic_ne_zero_lem_264, hμ0⟩ := ne_zero_iff.mp hP0
  have h_supp_mem_hyp_14 : core_arithmetic_ne_zero_lem_264 ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → MvpolyPolyStruct20 := Sum.elim (fun m => monomial m.1 1 * MatrixLinearNs996)
    (Sum.elim (fun m => monomial m.1 1 * matrix_linear_eq_lem_4104) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, mvpolyPolySuppDef_6 (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (ArtinGaloisCoreNs6.poly_le_lem_24 _ _).trans (by rw [ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]; simpa using hN)
    · exact (ArtinGaloisCoreNs6.poly_le_lem_24 _ _).trans (by rw [ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : PolynomialRingsNs782) (f : MvpolyPolyStruct20), ∑ m : p.support, p.coeff m.1 • injDef_100 (monomial m.1 1 * f) = p * injDef_100 f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, supp_coeff_sum_mem_lem_26]
  have matrix_linear_eq_lem_9940 : ∑ m : P.support, P.coeff m.1 • injDef_100 (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [supp_coeff_sum_mem_lem_26]
  have h_sum_hyp_324 : ∑ t, c t • injDef_100 (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, matrix_linear_eq_lem_9940, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨core_arithmetic_ne_zero_lem_264, h_supp_mem_hyp_14⟩)
  obtain ⟨d, core_arithmetic_exists_lem_828, hdb, h_step_hyp_35586⟩ := card_abs_sum_ne_zero_lem Φ c t₀ h hΦ hμ0 h_sum_hyp_324
  let αi : MvpolyPolyStruct20 := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : MvpolyPolyStruct20 := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : MvpolyPolyStruct20 := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : MvpolyPolyStruct20),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have linear_recurrence_eq_lem_228 : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : MvpolyPolyStruct20) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have h_step_hyp_48904 : Pi = αi * MatrixLinearNs996 + βi * matrix_linear_eq_lem_4104 := by
    have := h_step_hyp_35586
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, linear_recurrence_eq_lem_228] at this
    linear_combination -this
  have h_ne_zero_hyp_1254 : Pi ≠ 0 := by
    intro h0
    have := coeff_sum_eq_lem_38 P.support (fun m => d (Sum.inr (Sum.inr m))) core_arithmetic_ne_zero_lem_264 h_supp_mem_hyp_14
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : MvpolyPolyStruct20) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact core_arithmetic_exists_lem_828 this.symm
  refine ⟨αi, βi, Pi, h_ne_zero_hyp_1254, supp_sum_subset_lem_2 _ _, supp_sum_subset_lem_2 _ _, supp_sum_subset_lem_2 _ _, h_step_hyp_48904, ?_⟩
  intro n hn
  have h_card_hyp_30 : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have h_abs_le_hyp_52 : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [h_card_hyp_30]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (card_sum_le_of_abs_lem _ _ _ fun m => h_abs_le_hyp_52 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (card_sum_le_of_abs_lem _ _ _ fun m => h_abs_le_hyp_52 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (card_sum_le_of_abs_lem _ _ _ fun m => h_abs_le_hyp_52 _).trans (Nat.mul_le_mul_right _ (by omega))

theorem polynomial_rings_le_lem_198 (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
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

theorem polynomial_rings_le_lem_952 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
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

end AbelianHeightsNs446.X.PolynomialRingsNs1230

namespace AbelianHeightsNs446.X

open MvPolynomial AbelianHeightsNs446.G AbelianHeightsNs446.E AbelianHeightsNs446.X.PolynomialRingsNs1230

theorem polynomial_rings_le_lem_948 (h_step_hyp_38484 : IsMvpolyPolyCoeffLePred18) : PolynomialRingsNs1130 := by
  intro z δ w hz hδ MatrixLinearNs996 matrix_linear_eq_lem_4104 hN h_tot_deg_le_hyp_6 h_le_hyp_12796 hbv supp_coeff_le_of_mvpoly_poly_lem_80 core_arithmetic_prop_lem_3428 hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : injDef_100 matrix_linear_eq_lem_4104 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, polynomial_rings_eq_lem_696]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [IsPolynomialRingsLtPred94] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, h_step_hyp_48000, h_step_hyp_48522, h_eq_hyp_9566, h_eq_hyp_6626, h_eq_hyp_4996, hrel⟩ :=
    supp_tot_deg_ne_zero_of_prime_lem h_step_hyp_38484 w δ hδ MatrixLinearNs996 matrix_linear_eq_lem_4104 hN h_tot_deg_le_hyp_6 hbs supp_coeff_le_of_mvpoly_poly_lem_80 (prime_prop_lem_48 w z hz MatrixLinearNs996 matrix_linear_eq_lem_4104 hN hc)
  obtain ⟨αi, βi, Pi, h_ne_zero_hyp_1254, h_step_hyp_14512, h_step_hyp_63256, h_step_hyp_63062, h_step_hyp_48904, hnorm⟩ :=
    card_supp_ne_zero_lem α β P MatrixLinearNs996 matrix_linear_eq_lem_4104 (δ ^ 892) hP0 hrel (polynomial_rings_le_lem_952 δ hδ _ h_le_hyp_12796) core_arithmetic_prop_lem_3428
  have c1 := card_supp_le_of_mvpoly_poly_lem_30 α _ h_eq_hyp_9566
  have c2 := card_supp_le_of_mvpoly_poly_lem_30 β _ h_eq_hyp_6626
  have matrix_linear_eq_lem_12938 := card_supp_le_of_mvpoly_poly_lem_30 P _ h_eq_hyp_4996
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := polynomial_rings_le_lem_198 δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have h_le_hyp_9790 : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have matrix_linear_eq_lem_4296 : ∀ (p : MvpolyPolyStruct20) (q : PolynomialRingsNs782), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ IsPolynomialRingsLtPred94 z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (supp_subset_lem_70 p q hpq hi))
    have := Fin.le_def.mp this
    simp [IsPolynomialRingsLtPred94]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← h_step_hyp_48904]
  refine ⟨matrix_linear_eq_lem_4296 αi α h_step_hyp_14512 h_step_hyp_48000, matrix_linear_eq_lem_4296 βi β h_step_hyp_63256 h_step_hyp_48522, h_ne_zero_hyp_1254, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (supp_subset_lem_70 Pi P h_step_hyp_63062 hi))
    have := Fin.lt_def.mp this
    simp [IsPolynomialRingsLtPred94]; omega
  · exact (supp_tot_deg_le_lem_2 αi α h_step_hyp_14512).trans (h_eq_hyp_9566.trans h_le_hyp_9790)
  · exact (supp_tot_deg_le_lem_2 βi β h_step_hyp_63256).trans (h_eq_hyp_6626.trans h_le_hyp_9790)
  · exact (supp_tot_deg_le_lem_2 Pi P h_step_hyp_63062).trans (h_eq_hyp_4996.trans h_le_hyp_9790)

end AbelianHeightsNs446.X
