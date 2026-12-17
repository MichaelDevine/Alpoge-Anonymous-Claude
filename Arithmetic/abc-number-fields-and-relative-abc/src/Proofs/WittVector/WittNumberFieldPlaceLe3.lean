import Proofs.WittVector.WittNumberFieldPlace20

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 NumberField aux_sym_349

namespace AuxNs1492

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_7098 : 2 ≤ numberFieldFinrankExpDef_4 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ numberFieldFinrankLogDef_102 F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hr
  unfold numberFieldFinrankExpDef_4
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem aux_le_lem_7951 (x : 𝓞 F) : 0 ≤ aux_sym_4393 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem norm_ne_zero_lem_7 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem norm_log_eq_lem_8 {x : 𝓞 F} (hx : x ≠ 0) :
    aux_sym_17 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold aux_sym_17
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (norm_ne_zero_lem_7 hx)

theorem aux_eq_lem_8673 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_4393 (a * b) = aux_sym_4393 a + aux_sym_4393 b := by
  unfold aux_sym_4393
  rw [norm_log_eq_lem_8 (mul_ne_zero ha hb), norm_log_eq_lem_8 ha, norm_log_eq_lem_8 hb, ← add_div, map_mul,
      Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_ne_zero_lem_7 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_ne_zero_lem_7 hb)

theorem finrank_norm_le_lem_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem aux_le_lem_10065 (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393 aux_sym_17 aux_sym_2211
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_norm_le_lem_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem aux_le_lem_1985 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem aux_le_lem_2355 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : aux_sym_2211 x ≤
    Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem exp_log_eq_lem_3 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end AuxNs1492

open AuxNs1492 in
theorem aux_lem_24272 (h₁ : numberFieldDef_130) (h₂ : numberFieldRingHomComplexDef_15) : numberFieldRingHomComplexDef_3 := by
  intro F _ _ u hu
  obtain ⟨v, aux_sym_6589, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v aux_sym_6589
  have hμ : 2 ≤ numberFieldFinrankExpDef_4 F := aux_le_lem_7098
  have hcu : 1 ≤ Real.exp (aux_sym_4393 u) := Real.one_le_exp (aux_le_lem_7951 u)
  have h_step_8070 : 1 ≤ Real.exp (aux_sym_4393 v) := Real.one_le_exp (aux_le_lem_7951 v)
  obtain ⟨h_step_35108, h_step_19085, h_step_8077, h_step_23064⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_step_29749, -, h_step_29218⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < numberFieldFinrankExpDef_4 F := by linarith
  have h_step_38136 : aux_sym_4393 v ≤ Real.log (3 * numberFieldFinrankExpDef_4 F) := by
    have := h_step_23064
    rw [aux_eq_lem_8673 hu aux_sym_6589, exp_log_eq_lem_3 (by positivity)] at this
    linarith
  have h_step_47431 : Real.exp (aux_sym_4393 v) ≤ 3 * numberFieldFinrankExpDef_4 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * numberFieldFinrankExpDef_4 F)]
    exact Real.exp_le_exp.mpr h_step_38136
  have h_step_43791 : 3 * numberFieldFinrankExpDef_4 F * Real.exp (aux_sym_4393 v) ≤ 9 * numberFieldFinrankExpDef_4 F ^ 2 := by nlinarith
  have aux_sym_5417 : Real.log (3 * numberFieldFinrankExpDef_4 F) ≤ Real.log (9 * numberFieldFinrankExpDef_4 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero aux_sym_6589 hV, h_step_35108, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [exp_log_eq_lem_3 hμ0] at h_step_8077
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ numberFieldFinrankExpDef_4 F)
    linarith
  ·
    have h := aux_le_lem_2355 (by nlinarith) h_step_19085
    rw [exp_log_eq_lem_3 (by positivity)] at h
    linarith [aux_le_lem_10065 u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have h_step_11801 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * numberFieldFinrankExpDef_4 F * m := by
      intro w
      have h_step_46199 := (hU w).1
      have h_step_49038 := (hM w).2
      have hwu : w (u : F) ≤ m := (le_of_place_lem_115 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_step_46199 h_step_49038
      rw [map_mul] at h_step_46199 h_step_49038
      have h1 : numberFieldFinrankExpDef_4 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : numberFieldFinrankExpDef_4 F * w (V : F) ≤ numberFieldFinrankExpDef_4 F * (9 * numberFieldFinrankExpDef_4 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := aux_le_lem_2355 (by nlinarith) (aux_le_lem_1985 h_step_11801)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact aux_le_lem_2355 (by nlinarith) (h_step_29749.trans h_step_43791)
  · exact h_step_29218.trans (Real.log_le_log (by positivity) h_step_43791)

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private lemma aux_eq_lem_12973 (p : ℕ) {ι ι' : Type} (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
    (ω' : ι' → ℝ) (c : ℝ)
    (hω : ∀ l, ω' (f l) = c * ω l) (e : aux_sym_384 (fun _ : ι => n) → aux_sym_384 (fun _ : ι' => n))
    (he : ∀ v, (e v).1 = (f v.1.1, v.1.2)) (a : aux_sym_87 fun _ : ι => n) :
    aux_sym_377 p ω' (a.mapDomain e) = c * aux_sym_377 p ω a := by
  unfold aux_sym_377
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_smul]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  simp only [aux_sym_3308, he, hω, nsmul_eq_mul]
  ring

private lemma aux_eq_lem_3679 {σ τ K : Type} [CommRing K] (e : σ → τ) (G : MvPolynomial σ K)
    {d : τ →₀ ℕ} (hd : d ∈ (rename e G).support) : ∃ a ∈ G.support, a.mapDomain e = d := by
  obtain ⟨a, ha, hG⟩ := coeff_rename_ne_zero e G d (mem_support_iff.1 hd)
  exact ⟨a, mem_support_iff.2 hG, ha⟩

theorem aux_lem_9055 : primeDef_31 := by
  intro p _ K _ ι ι' n f ω ω' c γ hc hω
  constructor
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 _ G hd
    have h : aux_sym_377 p ω a ≤ γ := (mem_restrictSupport_iff K).1 hG ha
    refine (aux_eq_lem_12973 p n f ω ω' c hω _ ?_ a).trans_le (mul_le_mul_of_nonneg_left h hc)
    exact fun _ => rfl
  · rintro _ ⟨G, hG, rfl⟩
    refine (mem_restrictSupport_iff K).2 fun d hd => ?_
    obtain ⟨a, ha, rfl⟩ := aux_eq_lem_3679 _ G hd
    have h : γ ≤ aux_sym_377 p ω a := (mem_restrictSupport_iff K).1 hG ha
    refine (mul_le_mul_of_nonneg_left h hc).trans_eq (aux_eq_lem_12973 p n f ω ω' c hω _ ?_ a).symm
    exact fun _ => rfl

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs5533

theorem coeff_of_prime_lem_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ)
    (f : ι → ι')
    (l : ι) :
    algHomDef_104 K n f ((aux_sym_3790 p (fun _ : ι => n) K l).coeff 0) =
        (aux_sym_3790 p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end AuxNs5533

theorem aux_lem_4861 : primeDef_48 := by
  intro p _ K _ ι ι' n f l
  rw [aux_sym_2528, aux_sym_2528, aeval_X, aeval_X, map_pow, AuxNs5533.coeff_of_prime_lem_2]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs5198

theorem witt_lem_55 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    WittVector.map (algHomDef_104 K n f).toRingHom (aux_sym_3790 p (fun _ : ι => n) K l) =
        aux_sym_3790 p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · simp only [algHomDef_104, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem aux_lem_347 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (algHomDef_104 K n f).toRingHom (WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* AuxStruct4 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, algHomDef_104]

end AuxNs5198

theorem aux_lem_10393 : wittMvpolyPrimeDef_28 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, AuxNs5198.aux_lem_347]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, AuxNs5198.witt_lem_55]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs5944

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem aux_eq_lem_16167 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (ψ : S →ₐ[K] S')
    (r : aux_sym_3628 p κ S) (G : AuxStruct4 K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n)
        (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem eq_of_witt_lem_14 (h₂ : primeDef_164) (f : ι → ι') (e : κ → κ') (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n))
    (r' : aux_sym_3628 p κ' (AuxStruct4 K fun _ : ι' => n))
    (hr : ∀ i, r' (e i) = WittVector.map (algHomDef_104 K n f).toRingHom (r i))
    (G : AuxStruct4 K fun _ : κ => n) :
    algHomDef_104 K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (algHomDef_104 K n e G) := by
  rw [h₂ p K (AuxStruct4 K fun _ : ι' => n) κ κ' n e r' G, aux_eq_lem_16167]
  have aux_sym_8919 : (fun i => r' (e i)) = fun i => WittVector.map (algHomDef_104 K n f).toRingHom (r i) := funext hr
  rw [aux_sym_8919]

end AuxNs5944

open AuxNs5944 in
theorem aux_lem_24976 (h₁ : primeDef_31) (h₂ : primeDef_164) : AuxNs5944 := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨h_step_23409, h_step_36575⟩ := hG
  refine ⟨algHomDef_104 K n e G, ⟨?_, ?_⟩, (eq_of_witt_lem_14 h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, h_step_23409, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, h_step_36575, rfl⟩
    rw [one_mul] at h
    have hmono : submoduleDef_45 p (fun _ : κ' => n) K 1 (k : ℝ) ≤ submoduleDef_45 p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold submoduleDef_45
      exact restrictSupport_mono K fun a (ha : aux_sym_377 p 1 a ≤ (k : ℝ)) =>
          ha.trans (by exact_mod_cast hk)
    exact hmono h

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3678

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem aux_eq_lem_6118 {v : aux_sym_384 dep} {k : ℕ} {a : aux_sym_87 dep} (ha : a ∈ ((X v ^ k : AuxStruct4 K dep)).support) :
    aux_sym_377 p 1 a = k * aux_sym_3308 p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [aux_sym_377, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem aux_sym_6652 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K 1 γ) :
    Q ∈ submoduleDef_45 p dep K 1 γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

def aux_sym_1010 {n : ℕ} (hn : 0 < n) (l : ι) : aux_sym_384 fun _ : ι => n := ⟨(l, 0), hn⟩

theorem aux_eq_lem_870 {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * aux_sym_3308 p (aux_sym_1010 hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [aux_sym_3308, aux_sym_1010, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem aux_eq_lem_2219 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : aux_sym_87 fun _ : ι => n}
    (ha : a ∈ ((X (aux_sym_1010 hn l) ^ (p ^ (n - 1) * t) : AuxStruct4 K fun _ : ι => n)).support) :
        aux_sym_377 p 1 a = t := by
  rw [aux_eq_lem_6118 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, aux_eq_lem_870, mul_one]

theorem aux_mem_lem_2626 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (aux_sym_1010 hn l) ^ p ^ (n - 1) : AuxStruct4 K fun _ : ι => n) ∈ submoduleDef_45 p (fun _ : ι => n) K 1 1 := by
  refine aux_sym_6919.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [aux_eq_lem_2219 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem aux_lem_25201 (hn : 0 < n) (l : ν) :
    aux_sym_2528 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) (X l) = X (aux_sym_1010 hn l) ^ p ^ (n - 1) := by
  simp [aux_sym_2528, aux_sym_3790, aux_sym_1010, hn]

theorem coeff_eval_lem_5 (hn : 0 < n) (m : AuxNs265 p) (a b c : ν) :
    (eval₂ (WittVector.map C) (aux_sym_3790 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p))
        (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (aux_sym_1010 hn a) - X (aux_sym_1010 hn b) * X (aux_sym_1010 hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, aux_sym_3790, aux_sym_1010, hn]

theorem aux_mem_lem_1420 {γ : ℝ} (N : ℕ) {Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ν => n}
    (hQ : Q ∈ submoduleDef_45 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) 1 γ) :
    (N : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ν => n) * Q ∈ submoduleDef_45 p (fun _ : ν => n) (aux_sym_1256.aux_sym_7932 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeff_mem_lem_29 (hn : 0 < n) (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ν => n)) (i : κ)
    {t k' : ℕ}
    (ht : 1 ≤ t) (aux_sym_3163 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ aux_sym_8787 p
        (aux_sym_1256.aux_sym_7932 p) n k' r := by
  rw [← pow_mul, aux_sym_8787]
  refine ⟨X (aux_sym_1010 hn i) ^ (p ^ (n - 1) * t),
      ⟨aux_iff_lem_1923.2 fun a ha => ?_, aux_sym_6919.2 fun a ha => ?_⟩, ?_⟩
  · rw [aux_eq_lem_2219 hn i t ha]; exact_mod_cast ht
  · rw [aux_eq_lem_2219 hn i t ha]; exact_mod_cast aux_sym_3163
  · change ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) r (X (aux_sym_1010 hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end AuxNs3678

open AuxNs3678 in
theorem aux_lem_18723 : AuxNs3678 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [aux_lem_25201 hn a, aux_lem_25201 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (aux_sym_1010 hn a) - X (aux_sym_1010 hn b) * X
      (aux_sym_1010 hn c) := by
    rw [hr, coeff_eval_lem_5 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_step_34589 : (r i).coeff 0 ^ p ^ (n - 1) =
      C (m.coeff 0 ^ p ^ (n - 1)) * X (aux_sym_1010 hn a) ^ p ^ (n - 1) -
      X (aux_sym_1010 hn b) ^ p ^ (n - 1) * X (aux_sym_1010 hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (aux_sym_1010 hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (aux_sym_1010 hn b) ^ p ^ (n - 1) * X
          (aux_sym_1010 hn c) ^ p ^ (n - 1)) := by
    rw [h_step_34589, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have aux_sym_1552 : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := aux_mem_lem_2626 (p := p) (K := aux_sym_1256.aux_sym_7932 p) hn b
  have hc := aux_mem_lem_2626 (p := p) (K := aux_sym_1256.aux_sym_7932 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | aux_sym_9449
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z :
        AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine aux_sym_6652 ?_ (aux_sym_3570 (aux_mem_lem_1420 _ (aux_mem_lem_1507 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right
        (coeff_mem_lem_29 hn r i aux_sym_9449 (k' := k') (by omega))) ?_
    refine aux_sym_6652 ?_ (aux_sym_3570 (aux_mem_lem_1420 _ (aux_mem_lem_1507 (aux_sym_3570 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub aux_sym_1552] at this ⊢
    linarith
end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42

end
