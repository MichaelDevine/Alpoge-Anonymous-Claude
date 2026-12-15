module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat
public import Proofs.PolynomialRings.PolynomialRingsNs70WittSubspace454

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610
open MvPolynomial Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.PolynomialRingsNs70

namespace CombinatoricsGraphNs612

theorem combinatorics_graph_eq_of_mvpoly_poly_lem_64 {Ω : Type} [CommRing Ω] {m : ℕ} (c : Fin m → ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (u : Fin m → Ω) (t : Ω) :
    (wittSubspaceDef_454 c P).eval₂ (aeval u).toRingHom t = aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) P := by
  have h : (Polynomial.eval₂RingHom (aeval u).toRingHom t).comp (polyDef_76 c) =
      (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun k => ?_) fun j => ?_
    · simp
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [poly_eq_lem_80, polynomial_rings_eq_lem_1318]
      · simp [poly_eq_lem_80, poly_eq_lem_32, mul_comm]
  exact RingHom.congr_fun h P

theorem exp_tot_deg_iff_of_mvpoly_poly_lem {σ : Type} (g : ℕ) (h : ℝ) (P : MvPolynomial σ ℤ) :
    Sized2 g h P ↔ P.totalDegree ≤ g ∧ (mvpolyPolySuppDef_48 P : ℝ) ≤ Real.exp h := by
  unfold Sized2 mvpolyPolySuppDef_48
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem combinatorics_graph_le_of_mvpoly_poly_lem {σ τ : Type} (w : σ → MvPolynomial τ ℤ) {B d : ℕ} (hB : 1 ≤ B)
    (hw : ∀ k, mvpolyPolySuppDef_48 (w k) ≤ B) (P : MvPolynomial σ ℤ) (hP : P.totalDegree ≤ d) :
    mvpolyPolySuppDef_48 (aeval w P) ≤ mvpolyPolySuppDef_48 P * B ^ d := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_poly_lem_54 _ _).trans ?_
  rw [mvpolyPolySuppDef_48, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul (by rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6]) ?_)
  refine (prod_le_of_mvpoly_poly_lem_6 _ _).trans ?_
  calc ∏ k ∈ a.support, mvpolyPolySuppDef_48 (w k ^ a k) ≤ ∏ k ∈ a.support, B ^ a k :=
        Finset.prod_le_prod fun k _ => (mvpoly_poly_le_lem_182 _ _).trans (Nat.pow_le_pow_left (hw k) _)
    _ = B ^ (a.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ d := Nat.pow_le_pow_right hB ((le_totalDegree ha).trans hP)

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_28 {s : ℕ} (f : MvPolynomial (Fin (s + 1)) ℤ) (k : ℕ) :
    ((finSuccEquiv ℤ s f).coeff k).totalDegree ≤ f.totalDegree ∧
      mvpolyPolySuppDef_48 ((finSuccEquiv ℤ s f).coeff k) ≤ mvpolyPolySuppDef_48 f := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f k h)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold mvpolyPolySuppDef_48
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem coeff_nat_deg_le_of_mvpoly_poly_lem_12 {m g : ℕ} (c : Fin m → ℕ) (hc : ∀ i, c i ≤ g) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (hP : P.totalDegree ≤ g) : (wittSubspaceDef_454 c P).natDegree ≤ g ∧ ∀ j, ((wittSubspaceDef_454 c P).coeff j).totalDegree ≤ g ∧
      mvpolyPolySuppDef_48 ((wittSubspaceDef_454 c P).coeff j) ≤ mvpolyPolySuppDef_48 P * (g + 1) ^ g := by
  have IsPolyCoeffNatDegLePred6 := (tot_deg_le_of_mvpoly_poly_lem_10 _ (tot_deg_le_lem_82 c) P).trans hP
  have hw : ∀ j, mvpolyPolySuppDef_48 (Fin.cases (X 0) (fun i => X i.succ + C (c i : ℤ) * X 0) j :
      MvPolynomial (Fin (m + 1)) ℤ) ≤ g + 1 := by
    refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.cases_zero]
      rw [mvpoly_poly_matrix_le_lem_12]
      omega
    · simp only [Fin.cases_succ]
      refine (mvpoly_poly_supp_le_lem_46 _ _).trans ?_
      rw [mvpoly_poly_matrix_le_lem_12, C_mul_X_eq_monomial, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_natCast]
      have := hc i
      omega
  refine ⟨?_, fun j => ⟨(coeff_tot_deg_le_of_mvpoly_poly_lem_28 _ j).1.trans IsPolyCoeffNatDegLePred6, (coeff_tot_deg_le_of_mvpoly_poly_lem_28 _ j).2.trans
    (combinatorics_graph_le_of_mvpoly_poly_lem _ (by omega) hw P hP)⟩⟩
  rw [wittSubspaceDef_454, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ 0).trans IsPolyCoeffNatDegLePred6

theorem det_tot_deg_le_of_mvpoly_poly_lem {σ : Type} {n D : ℕ} {A : ℝ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hM : ∀ i j, (M i j).totalDegree ≤ D ∧ (mvpolyPolySuppDef_48 (M i j) : ℝ) ≤ A) :
    M.det.totalDegree ≤ n * D ∧ (mvpolyPolySuppDef_48 M.det : ℝ) ≤ n.factorial * A ^ n := by
  have hs : ∀ (v : ℤˣ) (x : MvPolynomial σ ℤ), (v • x).totalDegree = x.totalDegree ∧ mvpolyPolySuppDef_48 (v • x) = mvpolyPolySuppDef_48 x := by
    intro v x
    rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp [mvpoly_poly_supp_le_lem_90, totalDegree_neg]
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_), ?_⟩
  · rw [(hs _ _).1]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (p i) i).totalDegree ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => (hM _ _).1
      _ = n * D := by simp
  · have h1 : (mvpolyPolySuppDef_48 (∑ p : Equiv.Perm (Fin n), Equiv.Perm.sign p • ∏ i, M (p i) i) : ℝ) ≤
        ∑ p : Equiv.Perm (Fin n), ((∏ i, mvpolyPolySuppDef_48 (M (p i) i) : ℕ) : ℝ) := by
      exact_mod_cast (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun p _ => by
        rw [(hs _ _).2]; exact prod_le_of_mvpoly_poly_lem_6 _ _)
    refine h1.trans ?_
    calc ∑ p : Equiv.Perm (Fin n), ((∏ i, mvpolyPolySuppDef_48 (M (p i) i) : ℕ) : ℝ) ≤ ∑ _p : Equiv.Perm (Fin n), A ^ n :=
          Finset.sum_le_sum fun p _ => by
            push_cast
            calc ∏ i, (mvpolyPolySuppDef_48 (M (p i) i) : ℝ) ≤ ∏ _i : Fin n, A :=
                  Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hM _ _).2
              _ = A ^ n := by simp
      _ = n.factorial * A ^ n := by simp [Fintype.card_perm]

theorem combinatorics_graph_le_of_mvpoly_poly_lem_44 {R : Type} [CommRing R] (f q : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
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

theorem prime_exists_lem {G G' : ℕ → ℕ} (hL : Arithmetic2.V.EffectiveForm.Lift G G') (g : ℕ) : (g + 1) ^ g ≤ G' g ∧ 2 * g * g ≤ G' g ∧
    2 * g ≤ G' g ∧ (2 * g).factorial * ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[2] g := hG.core_arithmetic_le_lem_262 2 g
  have h1 : 1 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have a1 : g + 1 ≤ G^[3] g := hG.log_le_lem_14 h0 h1
  have a2 : 2 * g ≤ G^[3] g := hG.tensor_liouville_le_lem_8 h2 h0
  have a3 : g * g ≤ G^[3] g := hG.tensor_liouville_le_lem_8 h0 h0
  have mvpoly_poly_eq_lem_1986 : (g + 1) ^ g ≤ G^[4] g := hG.artin_galois_le_of_nat_deg_lem a1 (hG.up h0 (by norm_num))
  have polynomial_rings_eq_lem_4406 : g * g + 1 ≤ G^[4] g := hG.log_le_lem_14 a3 (hG.up h1 (by norm_num))
  have polynomial_rings_eq_lem_3516 : 2 * g * g ≤ G^[4] g := hG.tensor_liouville_le_lem_8 a2 (hG.up h0 (by norm_num))
  have polynomial_rings_exists_lem_690 : (2 * g).factorial ≤ G^[4] g := hG.core_arithmetic_le_lem_62 a2
  have c1 : (g * g + 1) ^ g ≤ G^[5] g := hG.artin_galois_le_of_nat_deg_lem polynomial_rings_eq_lem_4406 (hG.up h0 (by norm_num))
  have d1 : (g + 1) * (g * g + 1) ^ g ≤ G^[6] g := hG.tensor_liouville_le_lem_8 (hG.up a1 (by norm_num)) c1
  have e1 : (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g ≤ G^[7] g := hG.tensor_liouville_le_lem_8 d1 (hG.up mvpoly_poly_eq_lem_1986 (by norm_num))
  have f1 : ((g + 1) * (g * g + 1) ^ g * (g + 1) ^ g) ^ (2 * g) ≤ G^[8] g := hG.artin_galois_le_of_nat_deg_lem e1 (hG.up a2 (by norm_num))
  have g1 := hG.tensor_liouville_le_lem_8 (hG.up polynomial_rings_exists_lem_690 (by norm_num)) f1
  exact ⟨hL.le mvpoly_poly_eq_lem_1986 (by norm_num), hL.le polynomial_rings_eq_lem_3516 (by norm_num), hL.le a2 (by norm_num), hL.le g1 (by norm_num)⟩

theorem exp_tot_deg_le_of_mvpoly_poly_lem {m g : ℕ} {h : ℝ} (φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ) (hφ : ∀ k, Sized2 g h (φ k))
    {l : ℕ} (hl : l ≤ g * g) : (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k).totalDegree ≤ g ∧
      (mvpolyPolySuppDef_48 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤ g * (g * g + 1) ^ g * Real.exp h := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_), ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact ((exp_tot_deg_iff_of_mvpoly_poly_lem _ _ _).1 (hφ k)).1
  · have hk : ∀ k : Fin g, mvpolyPolySuppDef_48 (C ((l : ℤ) ^ (k : ℕ)) * φ k) ≤ (g * g + 1) ^ g * mvpolyPolySuppDef_48 (φ k) := fun k => by
      refine (mvpoly_poly_le_lem_272 _ _).trans (Nat.mul_le_mul_right _ ?_)
      rw [C_apply, mvpoly_poly_supp_eq_zero_lem_6, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k.2.le)
    have hsum : (mvpolyPolySuppDef_48 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) ≤
        ∑ k : Fin g, (((g * g + 1) ^ g * mvpolyPolySuppDef_48 (φ k) : ℕ) : ℝ) := by
      exact_mod_cast (sum_le_of_mvpoly_poly_lem_54 _ _).trans (Finset.sum_le_sum fun k _ => hk k)
    refine hsum.trans ?_
    calc ∑ k : Fin g, (((g * g + 1) ^ g * mvpolyPolySuppDef_48 (φ k) : ℕ) : ℝ) ≤ ∑ _k : Fin g, ((g * g + 1) ^ g * Real.exp h : ℝ) :=
          Finset.sum_le_sum fun k _ => by
            push_cast
            exact mul_le_mul_of_nonneg_left ((exp_tot_deg_iff_of_mvpoly_poly_lem _ _ _).1 (hφ k)).2 (by positivity)
      _ = g * (g * g + 1) ^ g * Real.exp h := by simp [mul_assoc]

end CombinatoricsGraphNs612

open CombinatoricsGraphNs612 in
theorem combinatorics_graph_eq_lem_238 : ∀ (G G' : ℕ → ℕ), Arithmetic2.V.EffectiveForm.Lift G G' → CombinatoricsGraphNs612 G' := by
  intro G G' hG g m h I hm hh hI coeff_ne_zero_of_val_lem
  classical
  obtain ⟨f₀, h_step_hyp_37830, hf₀⟩ := coeff_ne_zero_of_val_lem
  have IsPolyCoeffNatDegLePred6 : ∀ f ∈ I, f.totalDegree ≤ g := fun f hf => ((exp_tot_deg_iff_of_mvpoly_poly_lem _ _ _).1 (hI f hf)).1
  obtain ⟨c, a, hc, ha, hlead⟩ := tot_deg_exists_lem_10 f₀ hf₀
  have hcg : ∀ i, c i ≤ g := fun i => (hc i).trans (IsPolyCoeffNatDegLePred6 f₀ h_step_hyp_37830)
  obtain ⟨L1, L2, ArtinGaloisNs1838, ConvexMeasureNs386⟩ := prime_exists_lem hG g
  set K : ℕ := (g + 1) * (g * g + 1) ^ g * (g + 1) ^ g with hK
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp h := Real.one_le_exp hh
  set F := wittSubspaceDef_454 c f₀ with hF
  have hFs := coeff_nat_deg_le_of_mvpoly_poly_lem_12 c hcg f₀ (IsPolyCoeffNatDegLePred6 f₀ h_step_hyp_37830)
  have hFc : ∀ j, (F.coeff j).totalDegree ≤ g ∧ (mvpolyPolySuppDef_48 (F.coeff j) : ℝ) ≤ (g + 1) ^ g * Real.exp h := fun j => by
    refine ⟨(hFs.2 j).1, ?_⟩
    have h1 : (mvpolyPolySuppDef_48 (F.coeff j) : ℝ) ≤ (mvpolyPolySuppDef_48 f₀ : ℝ) * (g + 1) ^ g := by exact_mod_cast (hFs.2 j).2
    have h2 := ((exp_tot_deg_iff_of_mvpoly_poly_lem _ _ _).1 (hI f₀ h_step_hyp_37830)).2
    nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
  let H : (Fin g → MvPolynomial (Fin (m + 1)) ℤ) → ℕ → Polynomial (MvPolynomial (Fin m) ℤ) :=
    fun φ l => wittSubspaceDef_454 c (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k)
  have hHs : ∀ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) → ∀ l ≤ g * g, (H φ l).natDegree ≤ g ∧
      ∀ j, ((H φ l).coeff j).totalDegree ≤ g ∧ (mvpolyPolySuppDef_48 ((H φ l).coeff j) : ℝ) ≤ K * Real.exp h := by
    intro φ hφ l hl
    obtain ⟨h_step_hyp_9322, h_le_hyp_5894⟩ := exp_tot_deg_le_of_mvpoly_poly_lem φ (fun k => hI _ (hφ k)) hl
    have hs := coeff_nat_deg_le_of_mvpoly_poly_lem_12 c hcg _ h_step_hyp_9322
    refine ⟨hs.1, fun j => ⟨(hs.2 j).1, ?_⟩⟩
    have h1 : (mvpolyPolySuppDef_48 ((H φ l).coeff j) : ℝ) ≤ (mvpolyPolySuppDef_48 (∑ k : Fin g, C ((l : ℤ) ^ (k : ℕ)) * φ k) : ℝ) * (g + 1) ^ g := by
      exact_mod_cast (hs.2 j).2
    have h2 : (g : ℝ) * (g * g + 1) ^ g * Real.exp h * (g + 1) ^ g ≤ K * Real.exp h := by
      rw [hK]
      push_cast
      have : (g : ℝ) ≤ g + 1 := by linarith
      have hp : (0 : ℝ) ≤ (g * g + 1) ^ g * (g + 1) ^ g * Real.exp h := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right h_le_hyp_5894 (by positivity)).trans h2)
  let I' : Set (MvPolynomial (Fin m) ℤ) := {R | ∃ φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ, (∀ k, φ k ∈ I) ∧
    ∃ l ≤ g * g, R = Polynomial.resultant F (H φ l) F.natDegree g}
  refine ⟨c, F, a, I', hcg, ha, hlead, hFs.1, fun j => ?_, ?_, fun Ω _ _ u => ⟨?_, fun h_step_hyp_61992 hu => ?_⟩⟩
  ·
    rw [exp_tot_deg_iff_of_mvpoly_poly_lem]
    refine ⟨(hFc j).1, (hFc j).2.trans ?_⟩
    rw [Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((g + 1) ^ g : ℝ) ≤ G' g := by exact_mod_cast L1
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  ·
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    rw [exp_tot_deg_iff_of_mvpoly_poly_lem]
    have hA : (0 : ℝ) ≤ K * Real.exp h := by positivity
    have h_step_hyp_43070 := det_tot_deg_le_of_mvpoly_poly_lem (Polynomial.sylvester F (H φ l) F.natDegree g) (D := g) (A := K * Real.exp h)
      fun i j => by
        obtain ⟨k, hk | hk | hk⟩ := combinatorics_graph_le_of_mvpoly_poly_lem_44 F (H φ l) F.natDegree g i j <;> rw [hk]
        · refine ⟨(hFc k).1, (hFc k).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
          rw [hK]
          push_cast
          have h1 : (1 : ℝ) ≤ (g + 1) * (g * g + 1) ^ g := one_le_mul_of_one_le_of_one_le (by linarith)
            (one_le_pow₀ (by nlinarith))
          nlinarith [pow_pos (show (0 : ℝ) < g + 1 by positivity) g]
        · exact (hHs φ hφ l hl).2 k
        · exact ⟨by simp, by simpa [mvpoly_poly_eq_zero_lem_252] using hA⟩
    have hn : F.natDegree ≤ g := hFs.1
    refine ⟨h_step_hyp_43070.1.trans (le_trans (by nlinarith) L2), ?_⟩
    have witt_subspace_eq_lem_1574 : (1 : ℝ) ≤ K * Real.exp h := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK1) matrix_linear_eq_lem_5150
    calc (mvpolyPolySuppDef_48 (Polynomial.resultant F (H φ l) F.natDegree g) : ℝ)
        ≤ (F.natDegree + g).factorial * (K * Real.exp h) ^ (F.natDegree + g) := h_step_hyp_43070.2
      _ ≤ (2 * g).factorial * (K * Real.exp h) ^ (2 * g) := by
          refine mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) (pow_le_pow_right₀ witt_subspace_eq_lem_1574 (by omega))
            (by positivity) (by positivity)
      _ = ((2 * g).factorial * K ^ (2 * g) : ℕ) * Real.exp (2 * g * h) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          push_cast
          ring_nf
      _ ≤ Real.exp (G' g) * Real.exp (G' g * h) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
          · have : (((2 * g).factorial * K ^ (2 * g) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast ConvexMeasureNs386
            exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
          · have : ((2 * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast ArtinGaloisNs1838
            push_cast at this
            nlinarith
      _ = Real.exp (G' g * (1 + h)) := by rw [← Real.exp_add]; ring_nf
  ·
    intro t ht
    have hF0 : F.eval₂ (aeval u).toRingHom t = 0 := by
      rw [hF, combinatorics_graph_eq_of_mvpoly_poly_lem_64]
      exact ht f₀ h_step_hyp_37830
    refine ⟨?_, hF0⟩
    rintro R ⟨φ, hφ, l, hl, rfl⟩
    have hnd : F.natDegree ≠ 0 := by
      intro h0
      have hc0 : F.coeff 0 = C a := by rw [← hlead, Polynomial.leadingCoeff, h0]
      have : F.eval₂ (aeval u).toRingHom t = (a : Ω) := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C, hc0]
        simp
      exact ha (by exact_mod_cast this.symm.trans hF0)
    have h_eq_hyp_7448 : (H φ l).eval₂ (aeval u).toRingHom t = 0 := by
      simp only [H]
      rw [combinatorics_graph_eq_of_mvpoly_poly_lem_64, map_sum]
      exact Finset.sum_eq_zero fun k _ => by rw [map_mul, ht (φ k) (hφ k), mul_zero]
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (m := F.natDegree) (n := g)
      (F.map (aeval u).toRingHom) ((H φ l).map (aeval u).toRingHom) Polynomial.natDegree_map_le
      (Polynomial.natDegree_map_le.trans (hHs φ hφ l hl).1) (Or.inl hnd)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (Polynomial.eval t) hpq
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, hF0,
      h_eq_hyp_7448, Polynomial.eval_C, Polynomial.resultant_map_map] at matrix_linear_eq_of_mvpoly_poly_lem_12
    simpa using matrix_linear_eq_of_mvpoly_poly_lem_12.symm
  ·
    by_contra hno
    have hψ : ∀ t : Ω, ∃ f ∈ I, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) f ≠ 0 := by
      intro t
      by_contra h'
      exact hno ⟨t, fun f hf => not_not.1 fun coeff_ne_zero_of_val_lem => h' ⟨f, hf, coeff_ne_zero_of_val_lem⟩⟩
    choose ψ h_sum_hyp_360 h_ne_zero_hyp_1598 using hψ
    set h_step_hyp_20180 := (aeval u : MvPolynomial (Fin m) ℤ →ₐ[ℤ] Ω).toRingHom with h_mem_hyp_892
    have hlc : h_step_hyp_20180 F.leadingCoeff ≠ 0 := by
      rw [hlead]
      simpa [h_step_hyp_20180] using ha
    have h_poly_nat_deg_eq_hyp_2 : (F.map h_step_hyp_20180).natDegree = F.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc
    have h_ne_zero_hyp_912 : F.map h_step_hyp_20180 ≠ 0 := fun h0 => hlc (by
      have := Polynomial.coeff_map (p := F) h_step_hyp_20180 F.natDegree
      rw [h0, Polynomial.coeff_zero] at this
      exact this.symm)
    set S := (F.map h_step_hyp_20180).roots.toFinset with hS
    have h_mem_hyp_4102 : S.card ≤ g := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_poly_nat_deg_eq_hyp_2 ▸ hFs.1))
    let φ : Fin g → MvPolynomial (Fin (m + 1)) ℤ := fun k =>
      if hk : (k : ℕ) < S.card then ψ (S.equivFin.symm ⟨k, hk⟩) else f₀
    have h_eventually_hyp_160 : ∀ k, φ k ∈ I := fun k => by
      simp only [φ]
      split_ifs
      exacts [h_sum_hyp_360 _, h_step_hyp_37830]
    have h_eq_hyp_322 : ∀ t ∈ S, ∃ k : Fin g, aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k) ≠ 0 := by
      intro t ht
      refine ⟨⟨S.equivFin ⟨t, ht⟩, (S.equivFin ⟨t, ht⟩).2.trans_le h_mem_hyp_4102⟩, ?_⟩
      simp only [φ, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact h_ne_zero_hyp_1598 t
    let V : Ω → Polynomial Ω := fun t => ∑ k : Fin g,
      Polynomial.C (aeval (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) (φ k)) * Polynomial.X ^ (k : ℕ)
    have hV : ∀ (t : Ω) (l : ℕ), (H φ l).eval₂ h_step_hyp_20180 t = (V t).eval (l : Ω) := by
      intro t l
      simp only [H, V, h_step_hyp_20180]
      rw [combinatorics_graph_eq_of_mvpoly_poly_lem_64, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
      congr 1
      simp
    have h_nonempty_hyp_18 : ∀ t ∈ S, V t ≠ 0 := by
      intro t ht hV0
      obtain ⟨k, hk⟩ := h_eq_hyp_322 t ht
      apply hk
      have := congrArg (fun p => Polynomial.coeff p (k : ℕ)) hV0
      simp only [V, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Fin.val_ne_of_ne hj.symm])
        (fun h => absurd (Finset.mem_univ k) h)] at this
      simpa using this
    have h_tot_deg_le_hyp_70 : ∀ t ∈ S, (V t).natDegree ≤ g := fun t ht =>
      ((Polynomial.natDegree_lt_iff_degree_lt (h_nonempty_hyp_18 t ht)).2 (Polynomial.degree_sum_fin_lt _)).le
    let B : Finset Ω := S.biUnion fun t => (V t).roots.toFinset
    have hB : B.card ≤ g * g := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t ∈ S, (V t).roots.toFinset.card ≤ ∑ _t ∈ S, g := Finset.sum_le_sum fun t ht =>
            (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (h_tot_deg_le_hyp_70 t ht))
        _ = S.card * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ h_mem_hyp_4102
    let Λ : Finset Ω := (Finset.range (g * g + 1)).image fun l : ℕ => (l : Ω)
    have hΛ : Λ.card = g * g + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    obtain ⟨x, h_ne_zero_hyp_2000, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := Λ) (by omega)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h_ne_zero_hyp_2000
    have hl' : l ≤ g * g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hR := hu _ ⟨φ, h_eventually_hyp_160, l, hl', rfl⟩
    have hR' : Polynomial.resultant (F.map h_step_hyp_20180) ((H φ l).map h_step_hyp_20180) (F.map h_step_hyp_20180).natDegree g = 0 := by
      rw [h_poly_nat_deg_eq_hyp_2, Polynomial.resultant_map_map]
      exact hR
    rw [Polynomial.resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le.trans (hHs φ h_eventually_hyp_160 l hl').1)
      (IsAlgClosed.splits _)] at hR'
    rcases mul_eq_zero.1 hR' with h1 | h1
    · exact pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.2 h_ne_zero_hyp_912) h1
    · obtain ⟨t, ht, witt_subspace_eq_zero_lem_174⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h1)
      rw [Polynomial.eval_map, hV] at witt_subspace_eq_zero_lem_174
      have htS : t ∈ S := Multiset.mem_toFinset.2 ht
      exact hxB (Finset.mem_biUnion.2 ⟨t, htS, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (h_nonempty_hyp_18 t htS)).2 witt_subspace_eq_zero_lem_174)⟩)

end Corollaries.CombinatoricsGraphNs610
