module
public import Proofs.WittVector.WittIntermediateFieldNumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.WittMvpolyNs12

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450

theorem eval_le_of_mvpoly_lem_2 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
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

theorem log_coeff_le_of_mvpoly_lem_2 {ι : Type} [Fintype ι] (D : MvPolynomial ι ℤ)
    (s : ℕ) (hι : Fintype.card ι ≤ s) (aux_sym_8921 : D.totalDegree ≤ s) (hc : ∀ m, |D.coeff m| ≤ s) :
    Real.log (1 + ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)|) ≤ s * (s + 1) := by
  classical
  have hle : ∀ m ∈ D.support, ∀ i, m i ≤ s := fun m hm i =>
    ((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree D i)).trans aux_sym_8921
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
  have aux_sym_3753 : (1 : ℝ) ≤ (s + 1) ^ s := one_le_pow₀ (by linarith)
  have aux_sym_5406 : 1 + (s + 1 : ℝ) ^ s * s ≤ (s + 1 : ℝ) ^ (s + 1) := by
    rw [pow_succ]; nlinarith
  have aux_sym_5417 : Real.log (s + 1 : ℝ) ≤ s := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s + 1 by positivity)
    linarith
  have h_step_1239 : 0 ≤ ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc Real.log (1 + ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)|)
      ≤ Real.log ((s + 1 : ℝ) ^ (s + 1)) := Real.log_le_log (by linarith) (by linarith)
    _ = (s + 1) * Real.log (s + 1) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (s + 1) * s := by gcongr
    _ = s * (s + 1) := by ring
theorem aux_sym_3570 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : AuxStruct4 K dep} (hF : F ∈ submoduleDef_45 p dep K ω γ) (hG : G ∈ submoduleDef_45 p dep K ω γ') :
    F * G ∈ submoduleDef_45 p dep K ω (γ + γ') := by
  classical
  rw [submoduleDef_45, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : aux_sym_377 p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : aux_sym_377 p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change aux_sym_377 p ω (m₁ + m₂) ≤ γ + γ'
  simp only [aux_sym_377, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

theorem aux_sym_6652 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : AuxStruct4 K dep} (hF : F ∈ submoduleDef_45 p dep K ω γ) : F ∈ submoduleDef_45 p dep K ω γ' := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show aux_sym_377 p ω m ≤ γ from hF hm).trans h

theorem coeff_eq_lem_116 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : aux_sym_384 (fun _ : ι => 2), v.1 = (l, 0) ∧
      (aux_sym_3790 p (fun _ : ι => 2) K l).coeff 0 = (X v : AuxStruct4 K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [aux_sym_3790, WittVector.coeff_mk]⟩

theorem aux_mem_lem_2213 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    aux_sym_2528 p (fun _ : ι => 2) K (X l) ∈ submoduleDef_45 p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, aux_sym_6589, hu⟩ := coeff_eq_lem_116 (p := p) (K := K) l
  rw [aux_sym_2528, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, submoduleDef_45,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change aux_sym_377 p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [aux_sym_377, aux_sym_3308, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), aux_sym_6589, nsmul_eq_mul]
  field_simp
  simp

theorem aux_mem_lem_1158 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : AuxStruct4 K dep} (hF : F ∈ submoduleDef_45 p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ submoduleDef_45 p dep K ω (c * γ) := by
  rw [submoduleDef_45, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : aux_sym_377 p 1 m ≤ γ := hF hm
  have h₂ : aux_sym_377 p ω m = c * aux_sym_377 p 1 m := by
    simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, aux_sym_6589⟩))]
    simp only [Pi.one_apply]
    ring
  change aux_sym_377 p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

theorem witt_aeval_eq_of_mvpoly_lem_2 {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (wittDef_21 p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, wittDef_21]

theorem witt_coeff_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

theorem coeff_eq_lem_109 {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : aux_sym_3628 p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (aux_sym_2528 p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, aux_sym_6589, hu⟩ := coeff_eq_lem_116 (p := p) (K := K) l
  rw [aux_sym_2528, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, aux_sym_6589]

theorem coeff_aeval_of_mvpoly_lem_13 {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : aux_sym_3628 p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

theorem aux_le_lem_8631 (x : ℤ) : 0 ≤ aux_sym_5167.aux_sym_17 x := Real.log_nonneg (le_max_left _ _)

theorem log_eq_lem_33 {x : ℤ} (hx : 0 < x) : aux_sym_5167.aux_sym_17 x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold aux_sym_5167.aux_sym_17
  rw [abs_of_pos (by linarith), max_eq_right h1]


theorem prime_ne_zero_lem_2 {𝒞 : Cone} {g e b : ℕ} {p₀ : ℕ → ℕ}
    (h_step_6366 : 𝒞.wittMvpolyPrimeDef_17 g e b p₀) {d d' : ℕ} (hd : d' ≤ d) (hd' : 0 < d') :
    ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
      ∀ x : Fin d' → aux_sym_3628 p (𝒞.θ ⊕ 𝒞.η) (aux_sym_1256.aux_sym_7932 p), (∀ j, 𝒞.aux_decl_954 (x j)) →
        ∃ P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth, 𝒞.wittMvpolyPrimeDef_6 p g e b P ∧
          ∀ j, ∃ f, ev (aux_sym_1256.aux_sym_7932 p) _ (x j) (P f) ≠ 0 := by
  intro p _ hp x hx
  obtain ⟨P, h₁, h₂, h₃⟩ :=
    h_step_6366 d p hp (fun j => x ⟨min (j : ℕ) (d' - 1), by omega⟩) (fun j => hx _)
  refine ⟨P, ⟨h₁, h₃⟩, fun j => ?_⟩
  obtain ⟨f, hf⟩ := h₂ ⟨j, by omega⟩
  have hj : (⟨min (j : ℕ) (d' - 1), by omega⟩ : Fin d') = j := Fin.ext (by simp; omega)
  exact ⟨f, by simpa [hj] using hf⟩

theorem aux_lem_14102 {𝒞 : Cone} {s s' : ℕ} (h : 𝒞.AuxNs597 s) (hs : s ≤ s') :
    𝒞.AuxNs597 s' := by
  obtain ⟨aux_sym_1281, q, h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13⟩ := h
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  refine ⟨aux_sym_1281, q, h1, h2.trans hs,
    fun G hG => ⟨(h3 G hG).1.trans hs, fun a => ((h3 G hG).2 a).trans hz⟩,
    fun y => ⟨(h4 y).1, (h4 y).2.1, (h4 y).2.2.1.trans hs,
      fun k => ⟨((h4 y).2.2.2 k).1.trans hs, fun a => (((h4 y).2.2.2 k).2 a).trans hz⟩⟩,
    h5.trans hs, aux_sym_10106.trans hs, h7.trans hs, h_step_21241.trans hs, fun y => (h_step_256 y).trans hs, h_step_42554.trans hs,
    fun f => ⟨(h_step_11541 f).1.trans hs, fun a => ((h_step_11541 f).2 a).trans hz⟩,
    fun α => ⟨(h12 α).1.trans hs, fun a => ((h12 α).2 a).trans hz⟩,
    fun α i => ⟨(h13 α i).1.trans hs, fun a => ((h13 α i).2 a).trans hz⟩⟩

theorem of_mvpoly_lem_204 {ι κ : Type} [Fintype ι] [Fintype κ]
    {ρ : κ → MvPolynomial ι ℤ} {s s' : ℕ} (h : mvpolyCardCoeffDef_2 ρ s) (hs : s ≤ s') :
    mvpolyCardCoeffDef_2 ρ s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, h.2.1.trans hs,
    fun j => ⟨(h.2.2 j).1.trans hs, fun a => ((h.2.2 j).2 a).trans hz⟩⟩

end aux_sym_5167.aux_sym_6953.WittMvpolyNs12
