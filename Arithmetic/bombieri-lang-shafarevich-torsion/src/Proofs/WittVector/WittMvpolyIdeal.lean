module

public import Proofs.MvPolynomial.MvpolyIdealPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

private def AuxNs426.mvpolyDef_179 {ι : Type} [DecidableEq ι] (V : AuxNs426 ι)
    (D : MvPolynomial ι ℤ) : AuxNs426 ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  matrix_fld_6 := V.matrix_fld_6.mul_right D

private theorem AuxNs426.of_mvpoly_lem_443 {ι : Type} [DecidableEq ι]
    {V : AuxNs426 ι} (hV : V.AuxNs456) (D : MvPolynomial ι ℤ) :
    (V.mvpolyDef_179 D).AuxNs456 := by
  obtain ⟨d⟩ := hV
  exact ⟨⟨d.aux_sym_8097, d.aux_sym_714, d.degree, d.degree_pos, d.leading, d.remainder, d.fld_342,
    d.fld_2325, d.aux_sym_3335, d.fld_100, d.denominator, d.fld_414,
    d.aux_sym_4433, d.aux_sym_7639, d.fld_1640, d.discriminant, d.fld_214,
    d.aux_sym_5131, d.aux_sym_6079, d.aux_sym_1393, d.fld_1688.mul_right D,
    d.fld_2572.mul_right D, d.fld_1295.mul_right D⟩⟩

private theorem eval_le_of_mvpoly_lem_2 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ B) :
    aux_sym_5167.aux_sym_17 (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with h_step_41183
  have aux_sym_4735 : 1 ≤ E := Real.one_le_exp hB
  have h_step_18620 : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold aux_sym_5167.aux_sym_17 at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have h_step_16576 : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h_step_18620 i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ aux_sym_4735 (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_step_16576 m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_step_10826 : 1 ≤ E ^ D := one_le_pow₀ aux_sym_4735
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold aux_sym_5167.aux_sym_17
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, h_step_41183, Real.log_exp]
        ring

private theorem exp_le_lem_63 {x : ℤ} {B : ℝ} (h : aux_sym_5167.aux_sym_17 x ≤ B) :
    |(x : ℝ)| ≤ Real.exp B := by
  have hpos : 0 < max 1 |(x : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (Real.log (max 1 |(x : ℝ)|)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp B := Real.exp_le_exp.mpr h

private theorem aux_le_lem_3195 (x y : ℤ) : aux_sym_5167.aux_sym_17 (x * y) ≤ aux_sym_5167.aux_sym_17 x + aux_sym_5167.aux_sym_17 y := by
  unfold aux_sym_5167.aux_sym_17
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem log_card_le_lem_27 {ι : Type} [Fintype ι] (c z : ι → ℤ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hc : ∀ l, |(c l : ℝ)| ≤ A) (hz : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ B) :
    aux_sym_5167.aux_sym_17 (∑ l, c l * z l) ≤ B + Real.log (1 + Fintype.card ι * A) := by
  set E := Real.exp B with hE
  have aux_sym_4735 : 1 ≤ E := Real.one_le_exp hB
  have habs : |((∑ l, c l * z l : ℤ) : ℝ)| ≤ Fintype.card ι * A * E := by
    push_cast
    calc |∑ l, (c l : ℝ) * z l| ≤ ∑ l, |(c l : ℝ) * z l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : ι, A * E := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul (hc l) (exp_le_lem_63 (hz l)) (abs_nonneg _) hA
      _ = Fintype.card ι * A * E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_54585 : 0 ≤ (Fintype.card ι : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) hA
  have hmax : max 1 |((∑ l, c l * z l : ℤ) : ℝ)| ≤ (1 + Fintype.card ι * A) * E :=
    max_le (by nlinarith) (by nlinarith)
  unfold aux_sym_5167.aux_sym_17
  calc Real.log (max 1 |((∑ l, c l * z l : ℤ) : ℝ)|)
        ≤ Real.log ((1 + Fintype.card ι * A) * E) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = B + Real.log (1 + Fintype.card ι * A) := by
        rw [Real.log_mul (by positivity) (by positivity), hE, Real.log_exp]; ring

private theorem aux_le_lem_8643 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {d : ℕ}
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

private theorem coeff_sum_le_of_mvpoly_lem_2 {σ : Type} [Fintype σ] (F : MvPolynomial σ ℤ) {s : ℕ}
    (hσ : Fintype.card σ ≤ s) (hd : F.totalDegree ≤ s) (hc : ∀ a, |F.coeff a| ≤ s) :
    ∑ m ∈ F.support, |F.coeff m| ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
  calc ∑ m ∈ F.support, |F.coeff m| ≤ F.support.card • (s : ℤ) :=
        Finset.sum_le_card_nsmul _ _ _ fun m _ => hc m
    _ ≤ (((s + 1) ^ s * s : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]
      have h1 := aux_le_lem_8643 F hd
      have h2 : (s + 1) ^ Fintype.card σ ≤ (s + 1) ^ s := Nat.pow_le_pow_right (by omega) hσ
      have h3 : F.support.card * s ≤ (s + 1) ^ s * s := Nat.mul_le_mul_right _ (h1.trans h2)
      exact_mod_cast h3

private theorem coeff_le_lem_44 {σ : Type} (F G : MvPolynomial σ ℤ) {B : ℤ}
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

private theorem coeff_le_of_mvpoly_option_lem {ι : Type} (D : MvPolynomial ι ℤ) {B : ℤ}
    (hD : ∀ a, |D.coeff a| ≤ B) (hB : 0 ≤ B) (a : Option ι →₀ ℕ) :
    |(rename some D).coeff a| ≤ B := by
  classical
  by_cases h : ∃ u : ι →₀ ℕ, u.mapDomain some = a
  · obtain ⟨u, rfl⟩ := h
    rw [coeff_rename_mapDomain some (Option.some_injective ι)]
    exact hD u
  · rw [coeff_rename_eq_zero some D a fun u hu => (h ⟨u, hu⟩).elim, abs_zero]
    exact hB

private theorem aux_sym_6259 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem coeff_aeval_of_mvpoly_lem_13 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : aux_sym_3628 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem aux_sym_6652 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : AuxStruct4 K dep} (hF : F ∈ submoduleDef_45 p dep K ω γ) :
    F ∈ submoduleDef_45 p dep K ω γ' := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show aux_sym_377 p ω m ≤ γ from hF hm).trans h

private theorem coeff_eq_lem_116 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : aux_sym_384 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (aux_sym_3790 p (fun _ : ι => 2) K l).coeff 0 = (X v : AuxStruct4 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [aux_sym_3790, WittVector.coeff_mk]⟩

private theorem coeff_eq_lem_109 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : aux_sym_3628 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (aux_sym_2528 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, aux_sym_6589, hu⟩ := coeff_eq_lem_116 (p := p) (K := K) l
  rw [aux_sym_2528, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, aux_sym_6589]

private def optionDef_104 {ι : Type} (v : aux_sym_384 (fun _ : ι => 2)) : aux_sym_384 (fun _ : Option ι => 2) :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem aux_injective_lem_241 {ι : Type} : Function.Injective (optionDef_104 (ι := ι)) := by
  intro v w h
  have h1 := congrArg (fun x : aux_sym_384 (fun _ : Option ι => 2) => x.1) h
  simp only [optionDef_104, Prod.mk.injEq, Option.some.injEq] at h1
  exact Subtype.ext (Prod.ext h1.1 h1.2)

private theorem option_lem_20 {p : ℕ} {ι K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (x : aux_sym_3628 p (Option ι) S) (P : AuxStruct4 K (fun _ : ι => 2)) :
    ev K (fun _ : Option ι => 2) x (rename optionDef_104 P) =
      ev K (fun _ : ι => 2) (fun l => x (some l)) P := by
  rw [ev, ev, aeval_rename]
  rfl

private theorem option_mem_lem_4 {p : ℕ} {ι K : Type} [CommRing K] {ω : ι → ℝ}
    {ω' : Option ι → ℝ} (hω : ∀ l, ω' (some l) = ω l) {γ : ℝ} {P : AuxStruct4 K (fun _ : ι => 2)}
    (hP : P ∈ submoduleDef_45 p _ K ω γ) : rename optionDef_104 P ∈ submoduleDef_45 p (fun _ : Option ι => 2) K ω' γ := by
  classical
  rw [submoduleDef_45, mem_restrictSupport_iff] at hP ⊢
  intro m hm
  rw [Finset.mem_coe, support_rename_of_injective aux_injective_lem_241] at hm
  obtain ⟨m₀, hm₀, rfl⟩ := Finset.mem_image.mp hm
  have h : aux_sym_377 p ω m₀ ≤ γ := hP (Finset.mem_coe.mpr hm₀)
  change aux_sym_377 p ω' (Finsupp.mapDomain optionDef_104 m₀) ≤ γ
  convert h using 1
  simp only [aux_sym_377, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun v _ => ?_
    change _ • (ω' (some v.1.1) * _) = _
    rw [hω]
    rfl
  · intro v
    simp
  · intro v a b
    simp [add_smul]

private def auxDef_12906 (s' : ℕ → ℕ) (N : ℕ) : ℕ :=
  N + s' N + (s' N + 1) ^ s' N * s' N * (N + 1)

private theorem aux_lem_854 {J₀ : ℕ → ℕ → ℕ} {m s' : ℕ → ℕ} (hL : primeEvalDef_3 J₀)
    (hS : mvpolyIdealOptionDef_2 m s') :
    mvpolyPrimeCoeffDef_16 (fun N n => J₀ (auxDef_12906 s' N) n + 8 * (N * s' N + 1)) := by
  intro ι κ _ _ _ ρ D N k n hρ h_step_44953 h_step_55976 aux_sym_6142 h_step_47642 J z τ u γ M aux_sym_5952 hz h_step_54577 hzu hγ hM h_step_39252 h_step_47385 H
  classical
  have hJ' : (((J₀ (auxDef_12906 s' N) n + 8 * (N * s' N + 1) : ℕ)) : ℝ) ≤ J := aux_sym_5952
  push_cast at hJ'
  obtain ⟨V, c, hV, h_step_31131, h_step_46223⟩ := hS ι κ ρ N hρ
  obtain ⟨t, aux_sym_8026, h_step_23084⟩ := h_step_46223 ℚ (fun l => (z l : ℚ)) fun j => by
    rw [aux_sym_6259, h_step_54577 j, Int.cast_zero]
  set ζ : Option ι → ℤ := fun o => o.elim (∑ l, c t l * z l) z with hζ
  have aux_sym_2202 : ∀ F : MvPolynomial (Option ι) ℤ,
      aeval (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) F = ((eval ζ F : ℤ) : ℚ) := by
    intro F
    have h_step_55675 : (fun o : Option ι => o.elim (∑ l, ((c t l : ℤ) : ℚ) * ((z l : ℤ) : ℚ))
        (fun l => ((z l : ℤ) : ℚ))) = fun o => ((ζ o : ℤ) : ℚ) := by
      funext o
      cases o <;> simp [hζ]
    rw [h_step_55675]
    exact aux_sym_6259 ζ F
  have heq : ∀ i, eval ζ ((V t).eqn i) = 0 := by
    intro i
    have h := aux_sym_8026 i
    simp only [aux_sym_2202] at h
    exact_mod_cast h
  have hΔ : eval ζ (V t).Δ ≠ 0 := by
    intro h0
    apply h_step_23084
    simp only [aux_sym_2202, h0, Int.cast_zero]
  obtain ⟨hprim, ⟨h_step_54586, heqs, h_step_43949, h_step_2982⟩, hc⟩ := hV t
  set s := s' N with hs
  set A := (s + 1) ^ s * s with hA
  set V' := (V t).mvpolyDef_179 (rename some D) with hV'
  set k' := k + s + A with hk'
  set M' := M * eval ζ (V t).Δ with hM'
  set τ' : Option ι → ℝ := fun o => o.elim (1 / 4) τ with hτ'
  have h_step_38171 : auxDef_12906 s' N = N + s + A * (N + 1) := rfl
  have hA1 : A ≤ A * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hA2 : A * N ≤ A * (N + 1) := Nat.mul_le_mul_left _ (Nat.le_succ N)
  have hsS : s ≤ auxDef_12906 s' N := by rw [h_step_38171]; omega
  have h_step_30839 : k' ≤ auxDef_12906 s' N := by rw [h_step_38171]; omega
  have h_step_45445 : s + N ≤ auxDef_12906 s' N := by rw [h_step_38171]; omega
  have h_step_32690 : A * N ≤ auxDef_12906 s' N := by rw [h_step_38171]; omega
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hJ₀ : (J₀ (auxDef_12906 s' N) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((N : ℝ) * s + 1) := by positivity
    linarith
  have h_step_666 : 8 * ((N : ℝ) * s + 1) ≤ J := by
    have : (0 : ℝ) ≤ J₀ (auxDef_12906 s' N) n := Nat.cast_nonneg _
    linarith
  have h_step_38299 : (0 : ℝ) ≤ N * s := mul_nonneg aux_sym_6804 hs0
  have hJ1 : 1 ≤ J := by linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have hzJ : ∀ l, aux_sym_5167.aux_sym_17 (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 h_step_35628
    linarith [(hz l).1]
  have aux_sym_8385 : aux_sym_5167.aux_sym_17 (∑ l, c t l * z l) ≤ 1 / 4 * J := by
    have h := log_card_le_lem_27 (c t) z (A := s) (B := J / 8) hs0 (by linarith)
      (fun l => by have := hc l; exact_mod_cast this) hzJ
    have hcard : (Fintype.card ι : ℝ) ≤ N := by exact_mod_cast hρ.1
    have hcs : (Fintype.card ι : ℝ) * s ≤ N * s := mul_le_mul_of_nonneg_right hcard hs0
    have aux_sym_5417 : Real.log (1 + Fintype.card ι * s) ≤ Fintype.card ι * s := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + Fintype.card ι * s by positivity)
      linarith
    linarith
  have h_step_1211 : ∀ o, aux_sym_5167.aux_sym_17 (ζ o) ≤ τ' o * J ∧ 0 ≤ τ' o ∧ τ' o ≤ 1 / 4 := by
    intro o
    cases o with
    | none => exact ⟨aux_sym_8385, show (0 : ℝ) ≤ 1 / 4 by norm_num, le_rfl⟩
    | some l => exact ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  have h_step_54251 : ∀ o, aux_sym_5167.aux_sym_17 (ζ o) ≤ J / 4 := fun o => by
    obtain ⟨h1, -, h3⟩ := h_step_1211 o
    have := mul_le_mul_of_nonneg_right h3 h_step_35628
    linarith
  have h_step_3880 := coeff_sum_le_of_mvpoly_lem_2 (V t).Δ h_step_54586 h_step_43949 h_step_2982
  have h_step_42812 : V'.AuxNs597 (auxDef_12906 s' N) := by
    refine ⟨h_step_54586.trans hsS, fun i => ⟨(heqs i).1.trans hsS,
      fun a => ((heqs i).2 a).trans (by exact_mod_cast hsS)⟩, ?_, ?_⟩
    · calc ((V t).Δ * rename some D).totalDegree
          ≤ (V t).Δ.totalDegree + (rename some D).totalDegree := totalDegree_mul _ _
        _ ≤ s + N := add_le_add h_step_43949 ((totalDegree_rename_le _ _).trans h_step_44953)
        _ ≤ _ := h_step_45445
    · intro a
      calc |((V t).Δ * rename some D).coeff a|
          ≤ (∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m|) * N :=
            coeff_le_lem_44 _ _ (coeff_le_of_mvpoly_option_lem D h_step_55976 (Nat.cast_nonneg _)) a
        _ ≤ (A : ℤ) * N := mul_le_mul_of_nonneg_right h_step_3880 (Nat.cast_nonneg _)
        _ ≤ auxDef_12906 s' N := by exact_mod_cast h_step_32690
  have h_step_40255 : aux_sym_5167.aux_sym_17 (eval ζ (V t).Δ) ≤ (s + A) * J := by
    have h := eval_le_of_mvpoly_lem_2 (V t).Δ ζ (J / 4) (by linarith) h_step_54251
    have h_step_33349 : ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| ≤ A := by
      have : ((∑ m ∈ (V t).Δ.support, |(V t).Δ.coeff m| : ℤ) : ℝ) ≤ ((A : ℤ) : ℝ) := by
        exact_mod_cast h_step_3880
      push_cast at this
      exact this
    have h0 : 0 ≤ ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have aux_sym_5417 : Real.log (1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)|) ≤ A := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + ∑ m ∈ (V t).Δ.support, |(((V t).Δ.coeff m : ℤ) : ℝ)| by linarith)
      linarith
    have aux_sym_8921 : ((V t).Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast h_step_43949
    have e1 : ((V t).Δ.totalDegree : ℝ) * (J / 4) ≤ s * (J / 4) :=
      mul_le_mul_of_nonneg_right aux_sym_8921 (by linarith)
    have e2 : (s : ℝ) * (J / 4) ≤ s * J := mul_le_mul_of_nonneg_left (by linarith) hs0
    have aux_sym_7858 : (A : ℝ) ≤ A * J := le_mul_of_one_le_right (Nat.cast_nonneg _) hJ1
    nlinarith
  have h_step_36978 : (k' : ℝ) = k + s + A := by rw [hk']; push_cast; ring
  have h_step_53535 : aux_sym_5167.aux_sym_17 M' ≤ (k' : ℝ) * J := by
    have := aux_le_lem_3195 M (eval ζ (V t).Δ)
    rw [h_step_36978]
    nlinarith
  have h_step_42814 : M' ≠ 0 := mul_ne_zero hM hΔ
  have hdvd : eval ζ V'.Δ ∣ M' := by
    change eval ζ ((V t).Δ * rename some D) ∣ M * eval ζ (V t).Δ
    rw [eval_mul, eval_rename, mul_comm M]
    exact mul_dvd_mul_left _ h_step_39252
  have key := hL (Option ι) V' (auxDef_12906 s' N) k' n
    (AuxNs426.of_mvpoly_lem_443 hprim _) h_step_42812 (by omega) h_step_30839 J ζ τ' (some u) γ M'
    hJ₀ h_step_1211 heq hzu hγ h_step_42814 hdvd h_step_53535 ?_
  · exact key
  intro p _ hp h_step_35189
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have h_step_41104 : ¬ (p : ℤ) ∣ M := fun h => h_step_35189 (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, h_step_14665, hPz, hPR⟩ := H p hkp h_step_41104
  have h_step_3248 : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨rename optionDef_104 P, rename optionDef_104 R,
    option_mem_lem_4 (fun _ => rfl) (aux_sym_6652 h_step_3248 hP1),
    option_mem_lem_4 (fun _ => rfl) (aux_sym_6652 h_step_3248 hR1),
    option_mem_lem_4 (fun _ => rfl) h_step_14665, ?_, ?_⟩
  · rw [option_lem_20]
    exact hPz
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
  obtain ⟨h_step_54247, hxu⟩ := hx
  have h_step_20422 : IsUnit ((aeval x ((V t).Δ * rename some D)).coeff 0) := hxu
  have h_step_13860 : aeval x (V t).Δ ≠ 0 := by
    intro h0
    have := coeff_aeval_of_mvpoly_lem_13 (dvd_mul_right (V t).Δ _) x h_step_20422
    rw [h0, WittVector.zero_coeff] at this
    exact not_isUnit_zero this
  have h_step_14152 : IsUnit ((aeval (fun l => x (some l)) D).coeff 0) := by
    have := coeff_aeval_of_mvpoly_lem_13 (dvd_mul_left (rename some D) (V t).Δ) x h_step_20422
    rw [aeval_rename] at this
    exact this
  have h_step_55826 : ∀ j, aeval (fun l => x (some l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range (V t).eqn) ≤ RingHom.ker (aeval x).toRingHom :=
      Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (h_step_54247 i))
    have h0 : aeval x ((V t).Δ * rename some (ρ j)) = 0 := RingHom.mem_ker.mp (hle (h_step_31131 t j))
    rw [map_mul, aeval_rename] at h0
    exact (mul_eq_zero.mp h0).resolve_left h_step_13860
  have aux_sym_8526 := hPR S (fun l => x (some l)) h_step_55826 h_step_14152
  rw [option_lem_20, map_mul, coeff_eq_lem_109, option_lem_20, aux_sym_8526, map_mul, coeff_eq_lem_109]

theorem aux_lem_20902 : auxDef_4111 := by
  rintro ⟨J₀, h_step_1910, hL⟩ ⟨m, s', -, h_step_49623, hS⟩
  refine ⟨fun N n => J₀ (auxDef_12906 s' N) n + 8 * (N * s' N + 1), ?_, aux_lem_854 hL hS⟩
  have aux_sym_1264 : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have aux_sym_5406 : Computable₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp
  have hsucc : Computable fun N : ℕ => N + 1 := aux_sym_1264.comp Computable.id (Computable.const 1)
  have h1 : Computable fun N => N + s' N := aux_sym_1264.comp Computable.id h_step_49623
  have h2 : Computable fun N => (s' N + 1) ^ s' N := aux_sym_5406.comp (hsucc.comp h_step_49623) h_step_49623
  have h3 : Computable fun N => (s' N + 1) ^ s' N * s' N * (N + 1) :=
    hmul.comp (hmul.comp h2 h_step_49623) hsucc
  have hsize : Computable (auxDef_12906 s') := aux_sym_1264.comp h1 h3
  have h4 : Computable fun N => 8 * (N * s' N + 1) :=
    hmul.comp (Computable.const 8) (hsucc.comp (hmul.comp Computable.id h_step_49623))
  exact aux_sym_1264.comp (h_step_1910.comp (hsize.comp Computable.fst) Computable.snd) (h4.comp Computable.fst)

end aux_sym_5167.aux_sym_6953
