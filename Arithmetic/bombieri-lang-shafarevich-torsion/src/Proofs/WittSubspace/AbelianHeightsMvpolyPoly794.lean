module

public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private def WittSubspaceNs72.mvpolyPolyDef_794 {ι : Type} [DecidableEq ι] (V : WittSubspaceNs72 ι)
    (D : MvPolynomial ι ℤ) : WittSubspaceNs72 ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  matrix_det_dvd_fld := V.matrix_det_dvd_fld.mul_right D

private theorem WittSubspaceNs72.witt_subspace_prop_of_mvpoly_poly_lem_348 {ι : Type} [DecidableEq ι]
    {V : WittSubspaceNs72 ι} (hV : V.ArtinGaloisNs92) (D : MvPolynomial ι ℤ) :
    (V.mvpolyPolyDef_794 D).ArtinGaloisNs92 := by
  obtain ⟨d⟩ := hV
  exact ⟨⟨d.tower, d.convex_measure_eventually_lem_12, d.degree, d.degree_pos, d.leading, d.remainder, d.deg_eq_fld,
    d.deg_lt_fld, d.prop_fld_638, d.prop_fld_84, d.denominator, d.prop_fld_316,
    d.mvpolyPolyMvpolyDef_170, d.prop_fld_1594, d.prop_fld_1286, d.discriminant, d.discr_mem_fld,
    d.wittSubspaceDef_508, d.IsCoprimeAbsNeZeroPred6, d.artin_galois_eq_lem_1140, d.val_fld_3820.mul_right D,
    d.val_fld_5818.mul_right D, d.discr_dvd_fld.mul_right D⟩⟩

private theorem log_supp_le_of_mvpoly_poly_lem_4 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, Arithmetic2.artinGaloisDef (z l) ≤ B) :
    Arithmetic2.artinGaloisDef (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with h_step_hyp_46612
  have val_fld_2826 : 1 ≤ E := Real.one_le_exp hB
  have h_abs_hyp_52 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold Arithmetic2.artinGaloisDef at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have h_step_hyp_18768 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h_abs_hyp_52 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ val_fld_2826 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_step_hyp_18768 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_hyp_2940 : 1 ≤ E ^ D := one_le_pow₀ val_fld_2826
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold Arithmetic2.artinGaloisDef
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h_step_hyp_46612, Real.log_exp]
        ring

private theorem exp_abs_le_lem_8 {x : ℤ} {B : ℝ} (h : Arithmetic2.artinGaloisDef x ≤ B) :
    |(x : ℝ)| ≤ Real.exp B := by
  have hpos : 0 < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (Real.log (max 1 |(x : ℝ)|)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem log_abs_le_lem_66 (x y : ℤ) : Arithmetic2.artinGaloisDef (x * y) ≤ Arithmetic2.artinGaloisDef x + Arithmetic2.artinGaloisDef y := by
  unfold Arithmetic2.artinGaloisDef
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem log_card_le_of_abs_lem {ι : Type} [Fintype ι] (c z : ι → ℤ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : ∀ l, |(c l : ℝ)| ≤ A) (hz : ∀ l, Arithmetic2.artinGaloisDef (z l) ≤ B) :
    Arithmetic2.artinGaloisDef (∑ l, c l * z l) ≤ B + Real.log (1 + Fintype.card ι * A) := by
  set E := Real.exp B with hE
  have val_fld_2826 : 1 ≤ E := Real.one_le_exp hB
  have habs : |((∑ l, c l * z l : ℤ) : ℝ)| ≤ Fintype.card ι * A * E := by
    push_cast
    calc |∑ l, (c l : ℝ) * z l| ≤ ∑ l, |(c l : ℝ) * z l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : ι, A * E := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hc l) (exp_abs_le_lem_8 (hz l)) (abs_nonneg _) hA
      _ = Fintype.card ι * A * E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_hyp_61688 : 0 ≤ (Fintype.card ι : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA
  have hmax : max 1 |((∑ l, c l * z l : ℤ) : ℝ)| ≤ (1 + Fintype.card ι * A) * E :=
    max_le (by nlinarith) (by nlinarith)
  unfold Arithmetic2.artinGaloisDef
  calc Real.log (max 1 |((∑ l, c l * z l : ℤ) : ℝ)|)
        ≤ Real.log ((1 + Fintype.card ι * A) * E) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = B + Real.log (1 + Fintype.card ι * A) := by
        rw [Real.log_mul (by positivity) (by positivity), hE, Real.log_exp]; ring

private theorem card_supp_le_of_mvpoly_poly_lem_30 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {d : ℕ}
    (hd : F.totalDegree ≤ d) : F.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ F.support, ∀ i, m i ≤ d := fun m hm i =>
    (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree F i).trans hd)
  calc F.support.card ≤ (Finset.univ : Finset (σ → Fin (d + 1))).card :=
        Finset.card_le_card_of_injOn (fun m i => ⟨min (m i) d, by omega⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    _ = (d + 1) ^ Fintype.card σ := by simp
  intro m hm m' hm' h
  ext i
  have hi := congrArg (fun f : σ → Fin (d + 1) => ((f i : Fin (d + 1)) : ℕ)) h
  simp only at hi
  have h1 := hle m (Finset.mem_coe.1 hm) i
  have h2 := hle m' (Finset.mem_coe.1 hm') i
  omega

private theorem supp_coeff_le_of_mvpoly_poly_lem_16 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {s : ℕ}
    (hσ : Fintype.card σ ≤ s) (hd : F.totalDegree ≤ s) (hc : ∀ a, |F.coeff a| ≤ s) :
    ∑ m ∈ F.support, |F.coeff m| ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
  calc ∑ m ∈ F.support, |F.coeff m| ≤ F.support.card • (s : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ => hc m
    _ ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]
      have h1 := card_supp_le_of_mvpoly_poly_lem_30 F hd
      have h2 : (s + 1) ^ Fintype.card σ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (by omega) hσ
      have h3 : F.support.card * s ≤ (s + 1) ^ s * s := Nat.mul_le_mul_right _ (h1.trans h2)
      exact_mod_cast h3

private theorem supp_coeff_le_of_mvpoly_poly_lem_88 {σ : Type} (F G : MvPolynomial σ ℤ) {B : ℤ}
    (hG : ∀ c, |G.coeff c| ≤ B) (a : σ →₀ ℕ) :
    |(F * G).coeff a| ≤ (∑ m ∈ F.support, |F.coeff m|) * B := by
  classical
  have hB : 0 ≤ B := (abs_nonneg _).trans (hG 0)
  conv_lhs => rw [F.as_sum, Finset.sum_mul, coeff_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [coeff_monomial_mul']
  split_ifs
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)
  · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) hB

private theorem coeff_abs_le_of_mvpoly_poly_lem_6 {ι : Type} (D : MvPolynomial ι ℤ) {B : ℤ}
    (hD : ∀ a, |D.coeff a| ≤ B) (hB : 0 ≤ B) (a : Option ι →₀ ℕ) :
    |(rename some D).coeff a| ≤ B := by
  classical
  by_cases h : ∃ u : ι →₀ ℕ, u.mapDomain some = a
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain some (Option.some_injective ι)]
    exact hD u
  · rw [coeff_rename_eq_zero some D a fun u hu => (h ⟨u, hu⟩).elim, abs_zero]
    exact hB

private theorem witt_subspace_eq_of_mvpoly_poly_lem_244 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem coeff_prop_of_mvpoly_poly_lem_76 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : ArtinGaloisNs1088 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem witt_subspace_mem_lem_394 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : CoreArithmeticNs16 K dep} (hF : F ∈ IsSubmoduleAbsLePred p dep K ω γ) :
    F ∈ IsSubmoduleAbsLePred p dep K ω γ' := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show deg_ne_lem p ω m ≤ γ from hF hm).trans h

private theorem coeff_eq_lem_592 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : ConvexMeasureNs106 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (threeSiteGhzOrWittVar p (fun _ : ι => 2) K l).coeff 0 = (X v : CoreArithmeticNs16 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]⟩

private theorem coeff_eq_lem_564 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, hu⟩ := coeff_eq_lem_592 (p := p) (K := K) l
  rw [IsPolynomialRingsExistsPred102, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, core_arithmetic_eq_lem_15176]

private def injDef_90 {ι : Type} (v : ConvexMeasureNs106 (fun _ : ι => 2)) : ConvexMeasureNs106 (fun _ : Option ι => 2) :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem inj_eq_lem_332 {ι : Type} : Function.Injective (injDef_90 (ι := ι)) := by
  intro v w h
  have h1 := congrArg (fun x : ConvexMeasureNs106 (fun _ : Option ι => 2) => x.1) h
  simp only [injDef_90, Prod.mk.injEq, Option.some.injEq] at h1
  exact Subtype.ext (Prod.ext h1.1 h1.2)

private theorem witt_subspace_eq_lem_3192 {p : ℕ} {ι K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (x : ArtinGaloisNs1088 p (Option ι) S) (P : CoreArithmeticNs16 K (fun _ : ι => 2)) :
    ev K (fun _ : Option ι => 2) x (rename injDef_90 P) =
      ev K (fun _ : ι => 2) (fun l => x (some l)) P := by
  rw [ev, ev, aeval_rename]
  rfl

private theorem witt_subspace_mem_lem_426 {p : ℕ} {ι K : Type} [CommRing K] {ω : ι → ℝ}
    {ω' : Option ι → ℝ} (hω : ∀ l, ω' (some l) = ω l) {γ : ℝ} {P : CoreArithmeticNs16 K (fun _ : ι => 2)}
    (hP : P ∈ IsSubmoduleAbsLePred p _ K ω γ) : rename injDef_90 P ∈ IsSubmoduleAbsLePred p (fun _ : Option ι => 2) K ω' γ := by
  classical
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hP ⊢
  intro m hm
  rw [Finset.mem_coe, support_rename_of_injective inj_eq_lem_332] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  have h : deg_ne_lem p ω m₀ ≤ γ := hP (Finset.mem_coe.mpr hm₀)
  change deg_ne_lem p ω' (Finsupp.mapDomain injDef_90 m₀) ≤ γ
  convert h using 1
  simp only [deg_ne_lem, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun v _ => ?_
    change _ • (ω' (some v.1.1) * _) = _
    rw [hω]
    rfl
  · intro v
    simp
  · intro v a b
    simp [add_smul]

private def wittSubspaceDef_956 (s' : ℕ → ℕ) (N : ℕ) : ℕ :=
  N + s' N + (s' N + 1) ^ s' N * s' N * (N + 1)

private theorem witt_subspace_eq_lem_64 {J₀ : ℕ → ℕ → ℕ} {m s' : ℕ → ℕ} (hL : PrimeStruct54 J₀)
    (hS : MvpolyPolyIdealStruct92 m s') :
    MvpolyPolyCoeffStruct48 (fun N n => J₀ (wittSubspaceDef_956 s' N) n + 8 * (N * s' N + 1)) := by
  intro ι κ _ _ _ ρ D N k n hρ h_tot_deg_le_hyp_78 h_step_hyp_63198 core_arithmetic_exists_lem_758 h_le_hyp_13218 J z τ u γ M matrix_eq_zero_lem_168 hz h_step_hyp_61674 hzu hγ hM h_step_hyp_44440 h_step_hyp_53524 H
  classical
  have hJ' : (((J₀ (wittSubspaceDef_956 s' N) n + 8 * (N * s' N + 1) : ℕ)) : ℝ) ≤ J := matrix_eq_zero_lem_168
  push_cast at hJ'
  obtain ⟨V, c, hV, h_step_hyp_35314, h_step_hyp_52216⟩ := hS ι κ ρ N hρ
  obtain ⟨t, finrank_lt_lem_86, h_step_hyp_26110⟩ := h_step_hyp_52216 ℚ (fun l => (z l : ℚ)) fun j => by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_244, h_step_hyp_61674 j, Int.cast_zero]
  set ζ : Option ι → ℤ := fun o => o.elim (∑ l, c t l * z l) z with hζ
  have matrix_linear_exists_lem_288 : ∀ F : MvPolynomial (Option ι) ℤ,
      aeval (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) F = ((eval ζ F : ℤ) : ℚ) := by
    intro F
    have h_eq_hyp_9734 : (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) = fun o => ((ζ o : ℤ) : ℚ) := by
      funext o
      cases o <;> simp [hζ]
    rw [h_eq_hyp_9734]
    exact witt_subspace_eq_of_mvpoly_poly_lem_244 ζ F
  have heq : ∀ i, eval ζ ((V t).eqn i) = 0 := by
    intro i
    have h := finrank_lt_lem_86 i
    simp only [matrix_linear_exists_lem_288] at h
    exact_mod_cast h
  have hΔ : eval ζ (V t).Δ ≠ 0 := by
    intro h0
    apply h_step_hyp_26110
    simp only [matrix_linear_exists_lem_288, h0, Int.cast_zero]
  obtain ⟨hprim, ⟨h_step_hyp_61690, heqs, h_tot_deg_le_hyp_74, h_step_hyp_3416⟩, hc⟩ := hV t
  set s := s' N with hs
  set A := (s + 1) ^ s * s with hA
  set V' := (V t).mvpolyPolyDef_794 (rename some D) with hV'
  set k' := k + s + A with hk'
  set M' := M * eval ζ (V t).Δ with hM'
  set τ' : Option ι → ℝ := fun o => o.elim (1 / 4) τ with hτ'
  have h_step_hyp_43226 : wittSubspaceDef_956 s' N = N + s + A * (N + 1) := rfl
  have hA1 : A ≤ A * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hA2 : A * N ≤ A * (N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
  have hsS : s ≤ wittSubspaceDef_956 s' N := by rw [h_step_hyp_43226]; omega
  have h_le_hyp_8608 : k' ≤ wittSubspaceDef_956 s' N := by rw [h_step_hyp_43226]; omega
  have h_le_hyp_12656 : s + N ≤ wittSubspaceDef_956 s' N := by rw [h_step_hyp_43226]; omega
  have h_le_hyp_9170 : A * N ≤ wittSubspaceDef_956 s' N := by rw [h_step_hyp_43226]; omega
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hJ₀ : (J₀ (wittSubspaceDef_956 s' N) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((N : ℝ) * s + 1) := by positivity
    linarith
  have h_step_hyp_806 : 8 * ((N : ℝ) * s + 1) ≤ J := by
    have : (0 : ℝ) ≤ J₀ (wittSubspaceDef_956 s' N) n := Nat.cast_nonneg _
    linarith
  have h_supp_mem_hyp_60 : (0 : ℝ) ≤ N * s := mul_nonneg val_fld_4070 hs0
  have hJ1 : 1 ≤ J := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have hzJ : ∀ l, Arithmetic2.artinGaloisDef (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 h_lt_hyp_1466
    linarith [(hz l).1]
  have matrixLinearDef_1242 : Arithmetic2.artinGaloisDef (∑ l, c t l * z l) ≤ 1 / 4 * J := by
    have h := log_card_le_of_abs_lem (c t) z (A := s) (B := J / 8) hs0 (by linarith)
      (fun l => by have := hc l; exact_mod_cast this) hzJ
    have hcard : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hρ.1
    have hcs : (Fintype.card ι : ℝ) * s ≤ N * s := mul_le_mul_of_nonneg_right hcard hs0
    have diff_on_diff_exists_lem_8 : Real.log (1 + Fintype.card ι * s) ≤ Fintype.card ι * s := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + Fintype.card ι * s by positivity)
      linarith
    linarith
  have h_step_hyp_1426 : ∀ o, Arithmetic2.artinGaloisDef (ζ o) ≤ τ' o * J ∧ 0 ≤ τ' o ∧ τ' o ≤ 1 / 4 := by
    intro o
    cases o with
    | none => exact ⟨matrixLinearDef_1242, show (0 : ℝ) ≤ 1 / 4 by norm_num, le_rfl⟩
    | some l => exact ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  have h_step_hyp_61318 : ∀ o, Arithmetic2.artinGaloisDef (ζ o) ≤ J / 4 := fun o => by
    obtain ⟨h1, -, h3⟩ := h_step_hyp_1426 o
    have := mul_le_mul_of_nonneg_right h3 h_lt_hyp_1466
    linarith
  have h_eq_hyp_638 := supp_coeff_le_of_mvpoly_poly_lem_16 (V t).Δ h_step_hyp_61690 h_tot_deg_le_hyp_74 h_step_hyp_3416
  have h_step_hyp_48388 : V'.AbelianHeightsNs38 (wittSubspaceDef_956 s' N) := by
    refine ⟨h_step_hyp_61690.trans hsS, fun i => ⟨(heqs i).1.trans hsS,
      fun a => ((heqs i).2 a).trans (by exact_mod_cast hsS)⟩, ?_, ?_⟩
    · calc ((V t).Δ * rename some D).totalDegree
          ≤ (V t).Δ.totalDegree + (rename some D).totalDegree := totalDegree_mul _ _
        _ ≤ s + N := add_le_add h_tot_deg_le_hyp_74 ((totalDegree_rename_le _ _).trans h_tot_deg_le_hyp_78)
        _ ≤ _ := h_le_hyp_12656
    · intro a
      calc |((V t).Δ * rename some D).coeff a|
          ≤ (∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m|) * N :=
            supp_coeff_le_of_mvpoly_poly_lem_88 _ _ (coeff_abs_le_of_mvpoly_poly_lem_6 D h_step_hyp_63198 (Nat.cast_nonneg _)) a
        _ ≤ (A : ℤ) * N := mul_le_mul_of_nonneg_right h_eq_hyp_638 (Nat.cast_nonneg _)
        _ ≤ wittSubspaceDef_956 s' N := by exact_mod_cast h_le_hyp_9170
  have h_step_hyp_45600 : Arithmetic2.artinGaloisDef (eval ζ (V t).Δ) ≤ (s + A) * J := by
    have h := log_supp_le_of_mvpoly_poly_lem_4 (V t).Δ ζ (J / 4) (by linarith) h_step_hyp_61318
    have h_sum_mem_hyp_98 : ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| ≤ A := by
      have : ((∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m| : ℤ) : ℝ) ≤ ((A : ℤ) : ℝ) := by
        exact_mod_cast h_eq_hyp_638
      push_cast at this
      exact this
    have h0 : 0 ≤ ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have diff_on_diff_exists_lem_8 : Real.log (1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)|) ≤ A := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| by linarith)
      linarith
    have IsPolyCoeffNatDegLePred6 : ((V t).Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast h_tot_deg_le_hyp_74
    have e1 : ((V t).Δ.totalDegree : ℝ) * (J / 4) ≤ s * (J / 4) :=
      mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 (by linarith)
    have e2 : (s : ℝ) * (J / 4) ≤ s * J := mul_le_mul_of_nonneg_left (by linarith) hs0
    have matrix_linear_eq_lem_9940 : (A : ℝ) ≤ A * J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
    nlinarith
  have h_eq_hyp_6420 : (k' : ℝ) = k + s + A := by rw [hk']; push_cast; ring
  have h_le_hyp_14772 : Arithmetic2.artinGaloisDef M' ≤ (k' : ℝ) * J := by
    have := log_abs_le_lem_66 M (eval ζ (V t).Δ)
    rw [h_eq_hyp_6420]
    nlinarith
  have h_ne_zero_hyp_1564 : M' ≠ 0 := mul_ne_zero hM hΔ
  have hdvd : eval ζ V'.Δ ∣ M' := by
    change eval ζ ((V t).Δ * rename some D) ∣ M * eval ζ (V t).Δ
    rw [eval_mul, eval_rename, mul_comm M]
    exact mul_dvd_mul_left _ h_step_hyp_44440
  have key := hL (Option ι) V' (wittSubspaceDef_956 s' N) k' n
    (WittSubspaceNs72.witt_subspace_prop_of_mvpoly_poly_lem_348 hprim _) h_step_hyp_48388 (by omega) h_le_hyp_8608 J ζ τ' (some u) γ M'
    hJ₀ h_step_hyp_1426 heq hzu hγ h_ne_zero_hyp_1564 hdvd h_le_hyp_14772 ?_
  · exact key
  intro p _ hp h_not_hyp_138
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have h_not_hyp_164 : ¬ (p : ℤ) ∣ M := fun h => h_not_hyp_138 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, h_mem_hyp_1184, hPz, hPR⟩ := H p hkp h_not_hyp_164
  have h_le_hyp_916 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨rename injDef_90 P, rename injDef_90 R,
    witt_subspace_mem_lem_426 (fun _ => rfl) (witt_subspace_mem_lem_394 h_le_hyp_916 hP1),
    witt_subspace_mem_lem_426 (fun _ => rfl) (witt_subspace_mem_lem_394 h_le_hyp_916 hR1),
    witt_subspace_mem_lem_426 (fun _ => rfl) h_mem_hyp_1184, ?_, ?_⟩
  · rw [witt_subspace_eq_lem_3192]
    exact hPz
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) S).injective p
  obtain ⟨h_step_hyp_61310, hxu⟩ := hx
  have h_step_hyp_23062 : IsUnit ((aeval x ((V t).Δ * rename some D)).coeff 0) := hxu
  have h_step_hyp_15696 : aeval x (V t).Δ ≠ 0 := by
    intro h0
    have := coeff_prop_of_mvpoly_poly_lem_76 (dvd_mul_right (V t).Δ _) x h_step_hyp_23062
    rw [h0, WittVector.zero_coeff] at this
    exact not_isUnit_zero this
  have h_coeff_ne_zero_hyp_14 : IsUnit ((aeval (fun l => x (some l)) D).coeff 0) := by
    have := coeff_prop_of_mvpoly_poly_lem_76 (dvd_mul_left (rename some D) (V t).Δ) x h_step_hyp_23062
    rw [aeval_rename] at this
    exact this
  have h_step_hyp_63056 : ∀ j, aeval (fun l => x (some l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range (V t).eqn) ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (h_step_hyp_61310 i))
    have h0 : aeval x ((V t).Δ * rename some (ρ j)) = 0 := RingHom.mem_ker.mp (hle (h_step_hyp_35314 t j))
    rw [map_mul, aeval_rename] at h0
    exact (mul_eq_zero.mp h0).resolve_left h_step_hyp_15696
  have coreArithmeticDef_2274 := hPR S (fun l => x (some l)) h_step_hyp_63056 h_coeff_ne_zero_hyp_14
  rw [witt_subspace_eq_lem_3192, map_mul, coeff_eq_lem_564, witt_subspace_eq_lem_3192, coreArithmeticDef_2274, map_mul, coeff_eq_lem_564]

theorem computable_eq_lem_840 : IsPolynomialRingsEqPred430 := by
  rintro ⟨J₀, h_step_hyp_2224, hL⟩ ⟨m, s', -, h_step_hyp_56040, hS⟩
  refine ⟨fun N n => J₀ (wittSubspaceDef_956 s' N) n + 8 * (N * s' N + 1), ?_, witt_subspace_eq_lem_64 hL hS⟩
  have matrix_linear_le_lem_250 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have deriv_coeff_nat_deg_le_lem_6 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hsucc : Computable fun N : ℕ => N + 1 := matrix_linear_le_lem_250.comp Computable.id (Computable.const 1)
  have h1 : Computable fun N => N + s' N := matrix_linear_le_lem_250.comp Computable.id h_step_hyp_56040
  have h2 : Computable fun N => (s' N + 1) ^ s' N := deriv_coeff_nat_deg_le_lem_6.comp (hsucc.comp h_step_hyp_56040) h_step_hyp_56040
  have h3 : Computable fun N => (s' N + 1) ^ s' N * s' N * (N + 1) :=
    hmul.comp (hmul.comp h2 h_step_hyp_56040) hsucc
  have hsize : Computable (wittSubspaceDef_956 s') := matrix_linear_le_lem_250.comp h1 h3
  have h4 : Computable fun N => 8 * (N * s' N + 1) :=
    hmul.comp (Computable.const 8) (hsucc.comp (hmul.comp Computable.id h_step_hyp_56040))
  exact matrix_linear_le_lem_250.comp (h_step_hyp_2224.comp (hsize.comp Computable.fst) Computable.snd) (h4.comp Computable.fst)

end Arithmetic2.AbelianHeights
