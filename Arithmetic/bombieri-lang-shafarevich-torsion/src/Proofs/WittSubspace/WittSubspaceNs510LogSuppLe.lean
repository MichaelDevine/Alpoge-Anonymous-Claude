module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs510

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem log_supp_le_of_mvpoly_poly_lem_4 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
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

theorem log_supp_le_of_mvpoly_poly_lem_2 {ι : Type} [Fintype ι] (D : MvPolynomial ι ℤ)
    (s : ℕ) (hι : Fintype.card ι ≤ s) (IsPolyCoeffNatDegLePred6 : D.totalDegree ≤ s) (hc : ∀ m, |D.coeff m| ≤ s) :
    Real.log (1 + ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)|) ≤ s * (s + 1) := by
  classical
  have hle : ∀ m ∈ D.support, ∀ i, m i ≤ s := fun m hm i =>
    ((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree D i)).trans IsPolyCoeffNatDegLePred6
  have hcard : D.support.card ≤ (s + 1) ^ s := by
    have h1 : D.support.card ≤ (Finset.univ : Finset (ι → Fin (s + 1))).card := by
      refine Finset.card_le_card_of_injOn (fun m i => (⟨min (m i) s, by omega⟩ : Fin (s + 1)))
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro m hm m' hm' h
      ext i
      have h2 := congrArg Fin.val (congrFun h i)
      simp only at h2
      rwa [min_eq_left (hle m hm i), min_eq_left (hle m' hm' i)] at h2
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    exact h1.trans (Nat.pow_le_pow_right (by omega) hι)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsum : ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)| ≤ (s + 1 : ℝ) ^ s * s := by
    calc _ ≤ ∑ _m ∈ D.support, (s : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [← Int.cast_abs]; exact_mod_cast hc m
      _ = D.support.card * s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s + 1 : ℝ) ^ s * s := by gcongr; exact_mod_cast hcard
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (s + 1) ^ s := one_le_pow₀ (by linarith)
  have deriv_coeff_nat_deg_le_lem_6 : 1 + (s + 1 : ℝ) ^ s * s ≤ (s + 1 : ℝ) ^ (s + 1) := by
    rw [pow_succ]; nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (s + 1 : ℝ) ≤ s := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s + 1 by positivity)
    linarith
  have h_step_hyp_1454 : 0 ≤ ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc Real.log (1 + ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)|)
      ≤ Real.log ((s + 1 : ℝ) ^ (s + 1)) := Real.log_le_log (by linarith) (by linarith)
    _ = (s + 1) * Real.log (s + 1) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (s + 1) * s := by gcongr
    _ = s * (s + 1) := by ring
theorem witt_subspace_mem_lem_190 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : CoreArithmeticNs16 K dep} (hF : F ∈ IsSubmoduleAbsLePred p dep K ω γ) (hG : G ∈ IsSubmoduleAbsLePred p dep K ω γ') :
    F * G ∈ IsSubmoduleAbsLePred p dep K ω (γ + γ') := by
  classical
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : deg_ne_lem p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : deg_ne_lem p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change deg_ne_lem p ω (m₁ + m₂) ≤ γ + γ'
  simp only [deg_ne_lem, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

theorem witt_subspace_mem_lem_394 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : CoreArithmeticNs16 K dep} (hF : F ∈ IsSubmoduleAbsLePred p dep K ω γ) : F ∈ IsSubmoduleAbsLePred p dep K ω γ' := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show deg_ne_lem p ω m ≤ γ from hF hm).trans h

theorem coeff_eq_lem_592 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : ConvexMeasureNs106 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (threeSiteGhzOrWittVar p (fun _ : ι => 2) K l).coeff 0 = (X v : CoreArithmeticNs16 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [threeSiteGhzOrWittVar, WittVector.coeff_mk]⟩

theorem witt_subspace_mem_lem_518 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, hu⟩ := coeff_eq_lem_592 (p := p) (K := K) l
  rw [IsPolynomialRingsExistsPred102, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, IsSubmoduleAbsLePred,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change deg_ne_lem p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [deg_ne_lem, val_iff_lem_160, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), core_arithmetic_eq_lem_15176, nsmul_eq_mul]
  field_simp
  simp

theorem witt_subspace_mem_lem_262 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : CoreArithmeticNs16 K dep} (hF : F ∈ IsSubmoduleAbsLePred p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ IsSubmoduleAbsLePred p dep K ω (c * γ) := by
  rw [IsSubmoduleAbsLePred, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : deg_ne_lem p 1 m ≤ γ := hF hm
  have h₂ : deg_ne_lem p ω m = c * deg_ne_lem p 1 m := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, core_arithmetic_eq_lem_15176⟩))]
    simp only [Pi.one_apply]
    ring
  change deg_ne_lem p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

theorem witt_eq_of_mvpoly_poly_lem {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (wittDef_82 p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, wittDef_82]

theorem witt_coeff_eq_of_prime_lem_6 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

theorem coeff_eq_lem_564 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : ArtinGaloisNs1088 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (IsPolynomialRingsExistsPred102 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, core_arithmetic_eq_lem_15176, hu⟩ := coeff_eq_lem_592 (p := p) (K := K) l
  rw [IsPolynomialRingsExistsPred102, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, core_arithmetic_eq_lem_15176]

theorem coeff_prop_of_mvpoly_poly_lem_76 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : ArtinGaloisNs1088 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

theorem log_le_lem_1324 (x : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

theorem log_le_lem_416 {x : ℤ} (hx : 0 < x) : Arithmetic2.artinGaloisDef x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold Arithmetic2.artinGaloisDef
  rw [abs_of_pos (by linarith), max_eq_right h1]


theorem witt_subspace_exists_of_prime_lem {𝒞 : Cone} {g e b : ℕ} {p₀ : ℕ → ℕ}
    (h_step_hyp_7254 : 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b p₀) {d d' : ℕ} (hd : d' ≤ d) (hd' : 0 < d') :
    ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
      ∀ x : Fin d' → ArtinGaloisNs1088 p (𝒞.θ ⊕ 𝒞.η) (MatrixLinearNs370.AlgClosureLoc6 p), (∀ j, 𝒞.IsWittSubspacePropPred52 (x j)) →
        ∃ P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth, 𝒞.IsPrimePropPred4 p g e b P ∧
          ∀ j, ∃ f, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (x j) (P f) ≠ 0 := by
  intro p _ hp x hx
  obtain ⟨P, h₁, h₂, h₃⟩ :=
    h_step_hyp_7254 d p hp (fun j => x ⟨min (j : ℕ) (d' - 1), by omega⟩) (fun j => hx _)
  refine ⟨P, ⟨h₁, h₃⟩, fun j => ?_⟩
  obtain ⟨f, hf⟩ := h₂ ⟨j, by omega⟩
  have hj : (⟨min (j : ℕ) (d' - 1), by omega⟩ : Fin d') = j := Fin.ext (by simp; omega)
  exact ⟨f, by simpa [hj] using hf⟩

theorem witt_subspace_prop_lem_428 {𝒞 : Cone} {s s' : ℕ} (h : 𝒞.AbelianHeightsNs38 s) (hs : s ≤ s') :
    𝒞.AbelianHeightsNs38 s' := by
  obtain ⟨complex_analytic_eq_lem_98, q, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, h_step_hyp_13094, h12, h13⟩ := h
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  refine ⟨complex_analytic_eq_lem_98, q, h1, h2.trans hs,
    fun G hG => ⟨(h3 G hG).1.trans hs, fun a => ((h3 G hG).2 a).trans hz⟩,
    fun y => ⟨(h4 y).1, (h4 y).2.1, (h4 y).2.2.1.trans hs,
      fun k => ⟨((h4 y).2.2.2 k).1.trans hs, fun a => (((h4 y).2.2.2 k).2 a).trans hz⟩⟩,
    h5.trans hs, core_arithmetic_eq_lem_23628.trans hs, h7.trans hs, h_dvd_hyp_98.trans hs, fun y => (h_eq_hyp_32 y).trans hs, h_step_hyp_48100.trans hs,
    fun f => ⟨(h_step_hyp_13094 f).1.trans hs, fun a => ((h_step_hyp_13094 f).2 a).trans hz⟩,
    fun α => ⟨(h12 α).1.trans hs, fun a => ((h12 α).2 a).trans hz⟩,
    fun α i => ⟨(h13 α i).1.trans hs, fun a => ((h13 α i).2 a).trans hz⟩⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_156 {ι κ : Type} [Fintype ι] [Fintype κ]
    {ρ : κ → MvPolynomial ι ℤ} {s s' : ℕ} (h : IsMvpolyPolyPropPred88 ρ s) (hs : s ≤ s') :
    IsMvpolyPolyPropPred88 ρ s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, h.2.1.trans hs,
    fun j => ⟨(h.2.2 j).1.trans hs, fun a => ((h.2.2 j).2 a).trans hz⟩⟩

end Arithmetic2.AbelianHeights.WittSubspaceNs510
