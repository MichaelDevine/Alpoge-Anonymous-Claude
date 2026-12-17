module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace95
public import Proofs.MvPolynomial.MvpolyPolyRingHom9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3895
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs6472 aux_sym_5167.aux_sym_10678.AuxNs6472.AuxNs279

namespace AuxNs3896

theorem aeval_eval_eq_of_mvpoly_lem_61 {Ω : Type} [CommRing Ω] {m : ℕ} (c : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (u : Fin m → Ω) (t : Ω) :
    (aux_sym_4519 c P).eval₂ (aeval u).toRingHom t = aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) P := by
  have h : (Polynomial.eval₂RingHom (aeval u).toRingHom t).comp (auxDef_6973 c) =
      (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun k => ?_) fun j => ?_
    · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [aux_eq_lem_4101, aux_eq_lem_3212]
      · simp [aux_eq_lem_4101, poly_eq_lem_24, mul_comm]
  exact RingHom.congr_fun h P

theorem mvpoly_exp_iff_lem {σ : Type} (g : ℕ) (h : ℝ) (P : MvPolynomial σ ℤ) :
    AuxNs302 g h P ↔ P.totalDegree ≤ g ∧ (mvpolyCoeffSumDef_18 P : ℝ) ≤ Real.exp h := by
  unfold AuxNs302 mvpolyCoeffSumDef_18
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem aeval_le_of_mvpoly_lem_3 {σ τ : Type} (w : σ → MvPolynomial τ ℤ) {B d : ℕ} (hB : 1 ≤ B)
    (hw : ∀ k, mvpolyCoeffSumDef_18 (w k) ≤ B) (P : MvPolynomial σ ℤ) (hP : P.totalDegree ≤ d) :
    mvpolyCoeffSumDef_18 (aeval w P) ≤ mvpolyCoeffSumDef_18 P * B ^ d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
  rw [mvpolyCoeffSumDef_18, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul (by rw [C_apply, aux_lem_10125]) ?_)
  refine (prod_le_of_mvpoly_finset_lem_3 _ _).trans ?_
  calc ∏ k ∈ a.support, mvpolyCoeffSumDef_18 (w k ^ a k) ≤ ∏ k ∈ a.support, B ^ a k :=
        Finset.prod_le_prod fun k _ => (le_of_mvpoly_lem_84 _ _).trans (Nat.pow_le_pow_left (hw k) _)
    _ = B ^ (a.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ d := Nat.pow_le_pow_right hB ((le_totalDegree ha).trans hP)

theorem mvpoly_coeff_le_lem_32 {s : ℕ} (f : MvPolynomial (Fin (s + 1)) ℤ) (k : ℕ) :
    ((finSuccEquiv ℤ s f).coeff k).totalDegree ≤ f.totalDegree ∧
      mvpolyCoeffSumDef_18 ((finSuccEquiv ℤ s f).coeff k) ≤ mvpolyCoeffSumDef_18 f := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f k h)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold mvpolyCoeffSumDef_18
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem mvpoly_poly_le_lem_23 {m g : ℕ} (c : Fin m → ℕ) (hc : ∀ i, c i ≤ g) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (hP : P.totalDegree ≤ g) : (aux_sym_4519 c P).natDegree ≤ g ∧ ∀ j, ((aux_sym_4519 c P).coeff j).totalDegree ≤ g ∧
      mvpolyCoeffSumDef_18 ((aux_sym_4519 c P).coeff j) ≤ mvpolyCoeffSumDef_18 P * (g + 1) ^ g := by
  have aux_sym_8921 := (mvpoly_aeval_le_lem_2 _ (mvpoly_le_lem_181 c) P).trans hP
  have hw : ∀ j, mvpolyCoeffSumDef_18 (Fin.cases (X 0) (fun i => X i.succ + C (c i : ℤ) * X 0) j :
      MvPolynomial (Fin (m + 1)) ℤ) ≤ g + 1 := by
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cases_zero]
      rw [mvpoly_eq_lem_168]
      omega
    · simp only [Fin.cases_succ]
      refine (le_of_mvpoly_lem_32 _ _).trans ?_
      rw [mvpoly_eq_lem_168, C_mul_X_eq_monomial, aux_lem_10125, Int.natAbs_natCast]
      have := hc i
      omega
  refine ⟨?_, fun j => ⟨(mvpoly_coeff_le_lem_32 _ j).1.trans aux_sym_8921, (mvpoly_coeff_le_lem_32 _ j).2.trans
    (aeval_le_of_mvpoly_lem_3 _ (by omega) hw P hP)⟩⟩
  rw [aux_sym_4519, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ 0).trans aux_sym_8921

theorem mvpoly_det_le_of_matrix_lem {σ : Type} {n D : ℕ} {A : ℝ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ (mvpolyCoeffSumDef_18 (M i j) : ℝ) ≤ A) :
    M.det.totalDegree ≤ n * D ∧ (mvpolyCoeffSumDef_18 M.det : ℝ) ≤ n.factorial * A ^ n := by
  have hs : ∀ (v : ℤˣ) (x : MvPolynomial σ ℤ), (v • x).totalDegree = x.totalDegree ∧ mvpolyCoeffSumDef_18 (v • x) = mvpolyCoeffSumDef_18 x := by
    intro v x
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp [eq_of_mvpoly_lem_133, totalDegree_neg]
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_), ?_⟩
  · rw [(hs _ _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (p i) i).totalDegree ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => (hM _ _).1
      _ = n * D := by simp
  · have h1 : (mvpolyCoeffSumDef_18 (∑ p : Equiv.Perm (Fin n), Equiv.Perm.sign p • ∏ i, M (p i) i) : ℝ) ≤
        ∑ p : Equiv.Perm (Fin n), ((∏ i, mvpolyCoeffSumDef_18 (M (p i) i) : ℕ) : ℝ) := by
      exact_mod_cast (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [(hs _ _).2]; exact prod_le_of_mvpoly_finset_lem_3 _ _)
    refine h1.trans ?_
    calc ∑ p : Equiv.Perm (Fin n), ((∏ i, mvpolyCoeffSumDef_18 (M (p i) i) : ℕ) : ℝ) ≤ ∑ _p : Equiv.Perm (Fin n), A ^ n :=
          Finset.sum_le_sum fun p _ => by
            push_cast
            calc ∏ i, (mvpolyCoeffSumDef_18 (M (p i) i) : ℝ) ≤ ∏ _i : Fin n, A :=
                  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hM _ _).2
              _ = A ^ n := by simp
      _ = n.factorial * A ^ n := by simp [Fintype.card_perm]

theorem aux_lem_20759 {R : Type} [CommRing R] (f q : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    ∃ k, Polynomial.sylvester f q m n i j = f.coeff k ∨ Polynomial.sylvester f q m n i j = q.coeff k ∨
      Polynomial.sylvester f q m n i j = 0 := by
  unfold Polynomial.sylvester
  simp only [Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · simp only [Fin.addCases_left]
    split_ifs
    · exact ⟨_, Or.inr (Or.inl rfl)⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩
  · simp only [Fin.addCases_right]
    split_ifs
    · exact ⟨_, Or.inl rfl⟩
    · exact ⟨0, Or.inr (Or.inr rfl)⟩

theorem aux_lem_11 {G G' : ℕ → ℕ} (hL : aux_sym_5167.V.aux_sym_7037.Lift G G') (g : ℕ) : (g + 1) ^ g ≤ G' g ∧ 2 * g * g ≤ G' g ∧
    2 * g ≤ G' g ∧ (2 * g).factorial * ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[2] g := hG.aux_sym_582 2 g
  have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have a1 : g + 1 ≤ G^[3] g := hG.aux_sym_266 h0 h1
  have a2 : 2 * g ≤ G^[3] g := hG.aux_sym_351 h2 h0
  have a3 : g * g ≤ G^[3] g := hG.aux_sym_351 h0 h0
  have aux_sym_8407 : (g + 1) ^ g ≤ G^[4] g := hG.aux_sym_32 a1 (hG.up h0 (by norm_num))
  have aux_sym_6691 : g * g + 1 ≤ G^[4] g := hG.aux_sym_266 a3 (hG.up h1 (by norm_num))
  have aux_sym_5404 : 2 * g * g ≤ G^[4] g := hG.aux_sym_351 a2 (hG.up h0 (by norm_num))
  have aux_sym_9087 : (2 * g).factorial ≤ G^[4] g := hG.aux_le_lem_55 a2
  have c1 : (g * g + 1) ^ g ≤ G^[5] g := hG.aux_sym_32 aux_sym_6691 (hG.up h0 (by norm_num))
  have d1 : (g + 1) * (g * g + 1) ^ g ≤ G^[6] g := hG.aux_sym_351 (hG.up a1 (by norm_num)) c1
  have e1 : (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g ≤ G^[7] g := hG.aux_sym_351 d1 (hG.up aux_sym_8407 (by norm_num))
  have f1 : ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G^[8] g := hG.aux_sym_32 e1 (hG.up a2 (by norm_num))
  have g1 := hG.aux_sym_351 (hG.up aux_sym_9087 (by norm_num)) f1
  exact ⟨hL.le aux_sym_8407 (by norm_num), hL.le aux_sym_5404 (by norm_num), hL.le a2 (by norm_num), hL.le g1 (by norm_num)⟩

theorem mvpoly_exp_le_lem_2 {m g : ℕ} {h : ℝ} (φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ) (hφ : ∀ k, AuxNs302 g h (φ k))
    {l : ℕ} (hl : l ≤ g * g) : (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k).totalDegree ≤ g ∧
      (mvpolyCoeffSumDef_18 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤ g * (g * g + 1) ^ g * Real.exp h := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact ((mvpoly_exp_iff_lem _ _ _).1 (hφ k)).1
  · have hk : ∀ k : Fin g, mvpolyCoeffSumDef_18 (C ((l : ℤ) ^ (k : ℕ)) * φ k) ≤ (g * g + 1) ^ g * mvpolyCoeffSumDef_18 (φ k) := fun k => by
      refine (le_of_mvpoly_lem_131 _ _).trans (Nat.mul_le_mul_right _ ?_)
      rw [C_apply, aux_lem_10125, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
    have hsum : (mvpolyCoeffSumDef_18 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤
        ∑ k : Fin g, (((g * g + 1) ^ g * mvpolyCoeffSumDef_18 (φ k) : ℕ) : ℝ) := by
      exact_mod_cast (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    refine hsum.trans ?_
    calc ∑ k : Fin g, (((g * g + 1) ^ g * mvpolyCoeffSumDef_18 (φ k) : ℕ) : ℝ) ≤ ∑ _k : Fin g, ((g * g + 1) ^ g * Real.exp h : ℝ) :=
          Finset.sum_le_sum fun k _ => by
            push_cast
            exact mul_le_mul_of_nonneg_left ((mvpoly_exp_iff_lem _ _ _).1 (hφ k)).2 (by positivity)
      _ = g * (g * g + 1) ^ g * Real.exp h := by simp [mul_assoc]

end AuxNs3896

open AuxNs3896 in
theorem aux_sym_723 : ∀ (G G' : ℕ → ℕ), aux_sym_5167.V.aux_sym_7037.Lift G G' → AuxNs3896 G' := by
  intro G G' hG g m h I hm hh hI aux_sym_8036
  classical
  obtain ⟨f₀, h_step_33411, hf₀⟩ := aux_sym_8036
  have aux_sym_8921 : ∀ f ∈ I, f.totalDegree ≤ g := fun f hf => ((mvpoly_exp_iff_lem _ _ _).1 (hI f hf)).1
  obtain ⟨c, a, hc, ha, hlead⟩ := mvpoly_ne_zero_lem_26 f₀ hf₀
  have hcg : ∀ i, c i ≤ g := fun i => (hc i).trans (aux_sym_8921 f₀ h_step_33411)
  obtain ⟨L1, L2, aux_sym_6390, aux_sym_1764⟩ := aux_lem_11 hG g
  set K : ℕ := (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_4200 : 1 ≤ Real.exp h := Real.one_le_exp hh
  set F := aux_sym_4519 c f₀ with hF
  have hFs := mvpoly_poly_le_lem_23 c hcg f₀ (aux_sym_8921 f₀ h_step_33411)
  have hFc : ∀ j, (F.coeff j).totalDegree ≤ g ∧ (mvpolyCoeffSumDef_18 (F.coeff j) : ℝ) ≤ (g + 1) ^ g * Real.exp h := fun j => by
    refine ⟨(hFs.2 j).1, ?_⟩
    have h1 : (mvpolyCoeffSumDef_18 (F.coeff j) : ℝ) ≤ (mvpolyCoeffSumDef_18 f₀ : ℝ) * (g + 1) ^ g := by exact_mod_cast (hFs.2 j).2
    have h2 := ((mvpoly_exp_iff_lem _ _ _).1 (hI f₀ h_step_33411)).2
    nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
  let H : (Fin g → MvPolynomial (Fin (m + 1)) ℤ) → ℕ → Polynomial (MvPolynomial (Fin m) ℤ) :=
    fun φ l => aux_sym_4519 c (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k)
  have hHs : ∀ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) → ∀ l ≤ g * g, (H φ l).natDegree ≤ g ∧
      ∀ j, ((H φ l).coeff j).totalDegree ≤ g ∧ (mvpolyCoeffSumDef_18 ((H φ l).coeff j) : ℝ) ≤ K * Real.exp h := by
    intro φ hφ l hl
    obtain ⟨h_step_8187, h_step_21208⟩ := mvpoly_exp_le_lem_2 φ (fun k => hI _ (hφ k)) hl
    have hs := mvpoly_poly_le_lem_23 c hcg _ h_step_8187
    refine ⟨hs.1, fun j => ⟨(hs.2 j).1, ?_⟩⟩
    have h1 : (mvpolyCoeffSumDef_18 ((H φ l).coeff j) : ℝ) ≤ (mvpolyCoeffSumDef_18 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) * (g + 1) ^ g := by
      exact_mod_cast (hs.2 j).2
    have h2 : (g : ℝ) * (g * g + 1) ^ g * Real.exp h * (g + 1) ^ g ≤ K * Real.exp h := by
      rw [hK]
      push_cast
      have : (g : ℝ) ≤ g + 1 := by linarith
      have hp : (0 : ℝ) ≤ (g * g + 1) ^ g * (g + 1) ^ g * Real.exp h := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right h_step_21208 (by positivity)).trans h2)
  let I' : Set (MvPolynomial (Fin m) ℤ) := {R | ∃ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) ∧
    ∃ l ≤ g * g, R = Polynomial.resultant F (H φ l) F.natDegree g}
  refine ⟨c, F, a, I', hcg, ha, hlead, hFs.1, fun j => ?_, ?_, fun Ω _ _ u => ⟨?_, fun h_step_54887 hu => ?_⟩⟩
  ·
    rw [mvpoly_exp_iff_lem]
    refine ⟨(hFc j).1, (hFc j).2.trans ?_⟩
    rw [Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((g + 1) ^ g : ℝ) ≤ G' g := by exact_mod_cast L1
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  ·
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    rw [mvpoly_exp_iff_lem]
    have hA : (0 : ℝ) ≤ K * Real.exp h := by positivity
    have h_step_38030 := mvpoly_det_le_of_matrix_lem (Polynomial.sylvester F (H φ l) F.natDegree g) (D := g) (A := K * Real.exp h)
      fun i j => by
        obtain ⟨k, hk | hk | hk⟩ := aux_lem_20759 F (H φ l) F.natDegree g i j <;> rw [hk]
        · refine ⟨(hFc k).1, (hFc k).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
          rw [hK]
          push_cast
          have h1 : (1 : ℝ) ≤ (g + 1) * (g * g + 1) ^ g := one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by nlinarith))
          nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
        · exact (hHs φ hφ l hl).2 k
        · exact ⟨by simp, by simpa [mvpoly_eq_zero_lem_60] using hA⟩
    have hn : F.natDegree ≤ g := hFs.1
    refine ⟨h_step_38030.1.trans (le_trans (by nlinarith) L2), ?_⟩
    have aux_sym_5082 : (1 : ℝ) ≤ K * Real.exp h := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK1) aux_sym_4200
    calc (mvpolyCoeffSumDef_18 (Polynomial.resultant F (H φ l) F.natDegree g) : ℝ)
        ≤ (F.natDegree + g).factorial * (K * Real.exp h) ^ (F.natDegree + g) := h_step_38030.2
      _ ≤ (2 * g).factorial * (K * Real.exp h) ^ (2 * g) := by
          refine mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) (pow_le_pow_right₀ aux_sym_5082 (by omega))
            (by positivity) (by positivity)
      _ = ((2 * g).factorial * K ^ (2 * g) : ℕ) * Real.exp (2 * g * h) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (G' g) * Real.exp (G' g * h) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
          · have : (((2 * g).factorial * K ^ (2 * g) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast aux_sym_1764
            exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
          · have : ((2 * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast aux_sym_6390
            push_cast at this
            nlinarith
      _ = Real.exp (G' g * (1 + h)) := by rw [← Real.exp_add]; ring_nf
  ·
    intro t ht
    have hF0 : F.eval₂ (aeval u).toRingHom t = 0 := by
      rw [hF, aeval_eval_eq_of_mvpoly_lem_61]
      exact ht f₀ h_step_33411
    refine ⟨?_, hF0⟩
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    have hnd : F.natDegree ≠ 0 := by
      intro h0
      have hc0 : F.coeff 0 = C a := by rw [← hlead, Polynomial.leadingCoeff, h0]
      have : F.eval₂ (aeval u).toRingHom t = (a : Ω) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C, hc0]
        simp
      exact ha (by exact_mod_cast this.symm.trans hF0)
    have h_step_42719 : (H φ l).eval₂ (aeval u).toRingHom t = 0 := by
      simp only [H]
      rw [aeval_eval_eq_of_mvpoly_lem_61, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_mul, ht (φ k) (hφ k), mul_zero]
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := F.natDegree) (n := g)
      (F.map (aeval u).toRingHom) ((H φ l).map (aeval u).toRingHom) Polynomial.natDegree_map_le
      (Polynomial.natDegree_map_le.trans (hHs φ hφ l hl).1) (Or.inl hnd)
    have aux_sym_398 := congrArg (Polynomial.eval t) hpq
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, hF0,
      h_step_42719, Polynomial.eval_C, Polynomial.resultant_map_map] at aux_sym_398
    simpa using aux_sym_398.symm
  ·
    by_contra hno
    have hψ : ∀ t : Ω, ∃ f ∈ I, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) f ≠ 0 := by
      intro t
      by_contra h'
      exact hno ⟨t, fun f hf => not_not.1 fun aux_sym_8036 => h' ⟨f, hf, aux_sym_8036⟩⟩
    choose ψ h_step_54689 h_step_43690 using hψ
    set h_step_17852 := (aeval u : MvPolynomial (Fin m) ℤ →ₐ[ℤ] Ω).toRingHom with h_step_11021
    have hlc : h_step_17852 F.leadingCoeff ≠ 0 := by
      rw [hlead]
      simpa [h_step_17852] using ha
    have h_step_16165 : (F.map h_step_17852).natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
    have h_step_25439 : F.map h_step_17852 ≠ 0 := fun h0 => hlc (by
      have := Polynomial.coeff_map (p := F) h_step_17852 F.natDegree
      rw [h0, Polynomial.coeff_zero] at this
      exact this.symm)
    set S := (F.map h_step_17852).roots.toFinset with hS
    have h_step_52683 : S.card ≤ g := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_step_16165 ▸ hFs.1))
    let φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ := fun k =>
      if hk : (k : ℕ) < S.card then ψ (S.equivFin.symm ⟨k, hk⟩) else f₀
    have h_step_38556 : ∀ k, φ k ∈ I := fun k => by
      simp only [φ]
      split_ifs
      exacts [h_step_54689 _, h_step_33411]
    have h_step_2030 : ∀ t ∈ S, ∃ k : Fin g, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k) ≠ 0 := by
      intro t ht
      refine ⟨⟨S.equivFin ⟨t, ht⟩, (S.equivFin ⟨t, ht⟩).2.trans_le h_step_52683⟩, ?_⟩
      simp only [φ, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact h_step_43690 t
    let V : Ω → Polynomial Ω := fun t => ∑ k : Fin g,
      Polynomial.C (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k)) * Polynomial.X ^ (k : ℕ)
    have hV : ∀ (t : Ω) (l : ℕ), (H φ l).eval₂ h_step_17852 t = (V t).eval (l : Ω) := by
      intro t l
      simp only [H, V, h_step_17852]
      rw [aeval_eval_eq_of_mvpoly_lem_61, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      congr 1
      simp
    have h_step_30291 : ∀ t ∈ S, V t ≠ 0 := by
      intro t ht hV0
      obtain ⟨k, hk⟩ := h_step_2030 t ht
      apply hk
      have := congrArg (fun p => Polynomial.coeff p (k : ℕ)) hV0
      simp only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ k) h)] at this
      simpa using this
    have h_step_43286 : ∀ t ∈ S, (V t).natDegree ≤ g := fun t ht =>
      ((Polynomial.natDegree_lt_iff_degree_lt (h_step_30291 t ht)).2 (Polynomial.degree_sum_fin_lt _)).le
    let B : Finset Ω := S.biUnion fun t => (V t).roots.toFinset
    have hB : B.card ≤ g * g := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t ∈ S, (V t).roots.toFinset.card ≤ ∑ _t ∈ S, g := Finset.sum_le_sum fun t ht =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_step_43286 t ht))
        _ = S.card * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ h_step_52683
    let Λ : Finset Ω := (Finset.range (g * g + 1)).image fun l : ℕ => (l : Ω)
    have hΛ : Λ.card = g * g + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨x, h_step_53720, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Λ) (by omega)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h_step_53720
    have hl' : l ≤ g * g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hR := hu _ ⟨φ, h_step_38556, l, hl', rfl⟩
    have hR' : Polynomial.resultant (F.map h_step_17852) ((H φ l).map h_step_17852) (F.map h_step_17852).natDegree g = 0 := by
      rw [h_step_16165, Polynomial.resultant_map_map]
      exact hR
    rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans (hHs φ h_step_38556 l hl').1)
      (IsAlgClosed.splits _)] at hR'
    rcases mul_eq_zero.1 hR' with h1 | h1
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 h_step_25439) h1
    · obtain ⟨t, ht, aux_sym_6647⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
      rw [Polynomial.eval_map, hV] at aux_sym_6647
      have htS : t ∈ S := Multiset.mem_toFinset.2 ht
      exact hxB (Finset.mem_biUnion.2 ⟨t, htS, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h_step_30291 t htS)).2 aux_sym_6647)⟩)

end AuxNs3019.AuxNs3895
