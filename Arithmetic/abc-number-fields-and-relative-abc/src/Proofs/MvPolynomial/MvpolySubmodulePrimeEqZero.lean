import Proofs.MvPolynomial.MvpolyPrimeNnreal5
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable [AuxNs32]

namespace AuxNs2501

theorem aux_eq_zero_lem_2130 : aux_sym_17 0 = 0 := by simp [aux_sym_17]

theorem log_le_lem_481 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    aux_sym_17 (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have h_step_13424 : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have aux_sym_5417 : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : aux_sym_17 (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem aux_sym_3465 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : AuxNs6177 ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ AuxNs32.sz k ∧ 2 / (AuxNs32.sz k : ℝ) ≤ aux_sym_2158 k / k ∧ aux_sym_2158 k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((aux_sym_9892 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
        aux_sym_2158 k / k * AuxNs32.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have aux_sym_9068 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : aux_sym_2158 k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold aux_sym_2158; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_step_43846 : 24 * (k:ℝ) ^ 3 ≤ AuxNs32.sz k := by
    exact_mod_cast (show 24 * k ^ 3 ≤ AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem aux_decl_362 {a τ t e R J : ℝ} (aux_sym_5952 : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) aux_sym_5952
  linarith

theorem aux_decl_67 {a t R J : ℝ} (ht : t = 1) (aux_sym_5952 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 aux_sym_5952
  nlinarith

theorem aux_le_lem_567 {a t R J : ℝ} (ht : t = 1) (aux_sym_5952 : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 aux_sym_5952
  nlinarith

theorem aux_decl_399 {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (aux_sym_5952 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem aux_decl_131 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q')
    (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (aux_sym_5952 : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_step_8789 : 0 < R := by linarith
  have h_step_35628 : 0 ≤ J := by nlinarith
  have h_step_23059 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_step_23059 h_step_8789]; nlinarith
  have h_step_48525 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 h_step_35628
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left h_step_35628 (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have aux_sym_10106 : Q * R ≤ J := by nlinarith
  nlinarith

end AuxNs2501

end aux_sym_5167.aux_sym_10514.AuxNs3032

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable [AuxNs32]

section arith

theorem aux_le_lem_539 (k : ℕ) : 2 ≤ AuxNs32.sz k := by have := AuxNs32.aux_sym_7269 k; omega

theorem aux_le_lem_2168 (k : ℕ) : 36 * k ^ 3 ≤ AuxNs32.sz k := by have := AuxNs32.aux_sym_7269 k; omega

private theorem aux_lt_lem_239 (k : ℕ) : (0 : ℝ) < AuxNs32.sz k := by
  have := aux_le_lem_539 k
  exact_mod_cast (show 0 < AuxNs32.sz k by omega)

theorem aux_le_lem_730 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / AuxNs32.sz k ≤ aux_sym_2158 k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ AuxNs32.sz k := by exact_mod_cast aux_le_lem_2168 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_8789 := aux_lt_lem_239 k
  have aux_sym_969 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [aux_sym_2158, div_le_div_iff₀ h_step_8789 aux_sym_969]
  nlinarith

theorem aux_lt_lem_907 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < auxDef_12410 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < aux_sym_5202 k := by unfold aux_sym_5202; positivity
  have he : 0 < aux_sym_2158 k := by unfold aux_sym_2158; positivity
  have hc : 0 < aux_sym_6769 k s 1 := by
    unfold aux_sym_6769
    rw [if_neg one_ne_zero]
    positivity
  unfold auxDef_12410
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem aux_le_lem_7004 (x : AuxStruct7 ι φ s k) (l : ι) : (nnrealDef_175 x l : ℝ) ≤ 1 := by
  have h2 := aux_le_lem_539 k
  have hx : (x.1 l : ℕ) < AuxNs32.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ AuxNs32.sz k := max_le h2 hx.le
  simp only [nnrealDef_175, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (aux_lt_lem_239 k)]
  exact_mod_cast hle

private theorem aux_le_lem_4155 (x : AuxStruct7 ι φ s k) (l : aux_sym_6157 ι κ φ s) : (auxDef_709 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact aux_le_lem_7004 x l
  · simp [auxDef_709]
  · simp [auxDef_709]
  · exact aux_le_lem_7004 x l
  · simp [auxDef_709]

theorem aux_eq_lem_8725 (x : AuxStruct7 ι φ s k) (i : Fin s) (l : ι) : (nnrealDef_227 κ x i (.inl l) : ℝ) = nnrealDef_175 x l := by
  have hT : (Sum.inl l : aux_sym_6157 ι κ φ s) ∈ aux_sym_6772 κ i := by simp [aux_sym_6772]
  simp only [nnrealDef_227, hT, ↓reduceIte]
  rfl

theorem aux_le_lem_2115 (x : AuxStruct7 ι φ s k) (i : Fin s) (l : aux_sym_6157 ι κ φ s) :
    (nnrealDef_227 κ x i l : ℝ) ≤ aux_sym_5845 (aux_sym_6772 κ i) l := by
  by_cases h : l ∈ aux_sym_6772 κ i
  · simp only [nnrealDef_227, aux_sym_5845, h, ↓reduceIte]
    exact aux_le_lem_4155 x l
  · simp [nnrealDef_227, aux_sym_5845, h]

theorem aux_eq_lem_16365 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : aux_sym_87 dep) :
    aux_sym_377 p (fun l => τ l + c) b = aux_sym_377 p τ b + c * aux_sym_377 p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb =>
    rw [aux_lem_25787, aux_lem_25787, aux_lem_25787, ha, hb]; ring
  | single v e =>
    simp only [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem aux_injective_lem_370 : Function.Injective (auxDef_7101 (ι := ι) (κ := κ) (φ := φ) (s := s) n) := by
  intro v w h
  have h' := congrArg (fun u : aux_sym_384 (aux_sym_2524 ι κ φ n s) => u.1) h
  simp only [auxDef_7101, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

theorem finsupp_lem_18 (ω : aux_sym_6157 ι κ φ s → ℝ) (b : aux_sym_87 (fun _ : ι => n)) :
    aux_sym_377 p ω (Finsupp.mapDomain (auxDef_7101 (κ := κ) (φ := φ) (s := s) n) b) =
            aux_sym_377 p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [Finsupp.mapDomain_add, aux_lem_25787, aux_lem_25787, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [aux_sym_377, Finsupp.weight_single]
    rfl

theorem aux_mem_lem_292 {ω : aux_sym_6157 ι κ φ s → ℝ} {γ : ℝ} {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n)}
    (h : P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (fun l => ω (.inl l)) γ) :
    aux_sym_240 (κ := κ) (φ := φ) (s := s) p n P ∈ submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) ω γ := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  change a ∈ (rename (auxDef_7101 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective aux_injective_lem_370] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsupp_lem_18]
  exact aux_sym_6919.1 h b hb

theorem prod_mem_lem_31 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ} {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → AuxStruct4 K dep), (∀ a, Q a ∈ submoduleDef_45 p dep K ω γ) → ∏ a, Q a ∈ submoduleDef_45 p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := aux_sym_3570 (h 0) (prod_mem_lem_31 m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

theorem aux_lem_32573 : primeCardProdDef_2 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_step_34073 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_step_26153⟩ := h_step_34073
  have h_step_23478 : 0 ≤ auxDef_7742 x i := by unfold auxDef_7742; positivity
  have h_step_9279 := aux_le_lem_730 hk
  have he : 0 ≤ aux_sym_2158 k := by unfold aux_sym_2158; positivity
  have hfac : ∀ a, aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      submoduleDef_45 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (fun l => (nnrealDef_227 κ x i l : ℝ)) (auxDef_7742 x i) := by
    intro a
    apply aux_mem_lem_292
    refine aux_sym_6919.2 fun b hb => ?_
    have h1 : aux_sym_377 p 1 b ≤ k := aux_sym_6919.1 (hP a).1 b hb
    have h2 : aux_sym_377 p τ b ≤ γ i := aux_sym_6919.1 (hP a).2 b hb
    have hc : 0 ≤ aux_sym_2158 k / k + 3 / AuxNs32.sz k := by unfold aux_sym_2158; positivity
    have h3 : (aux_sym_2158 k / k + 3 / AuxNs32.sz k) * aux_sym_377 p 1 b ≤ (aux_sym_2158 k / k + 3 / AuxNs32.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h_step_45048 : aux_sym_2158 k / k * k = aux_sym_2158 k := by field_simp
    have h_step_2250 : 3 / (AuxNs32.sz k : ℝ) * k = 3 * k / AuxNs32.sz k := by ring
    have h4 : (aux_sym_2158 k / k + 3 / AuxNs32.sz k) * k = aux_sym_2158 k + 3 * k / AuxNs32.sz k := by rw [add_mul, h_step_45048, h_step_2250]
    have h5 := h_step_26153 i
    have key : aux_sym_377 p (fun l => τ l + (aux_sym_2158 k / k + 3 / AuxNs32.sz k)) b ≤ auxDef_7742 x i := by
      rw [aux_eq_lem_16365]
      linarith
    refine (aux_lem_31732 (fun l => ?_) b).trans key
    show (nnrealDef_227 κ x i (.inl l) : ℝ) ≤ _
    rw [aux_eq_lem_8725]
    linarith [(hfτ l).2]
  have aux_sym_8200 := prod_mem_lem_31 m (fun a => aux_sym_240 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := AuxNs2845.aux_mem_lem_966 (aux_le_lem_2115 (κ := κ) x i) le_rfl hR
  have hmul := aux_sym_3570 aux_sym_8200 hR'
  have hθ := aux_lt_lem_907 s hk
  have h_step_7190 : 0 < N := lt_of_lt_of_le (aux_lt_lem_239 k) hN
  have aux_sym_6613 := mul_le_mul_of_nonneg_right hm h_step_23478
  have h_step_26345 := mul_pos hθ h_step_7190
  refine aux_iff_lem_1151.2 fun a ha => ?_
  have hd := aux_sym_6919.1 hmul a ha
  unfold auxDef_2407
  nlinarith

end aux_sym_5167.aux_sym_10514.AuxNs3032

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032

variable [AuxNs32]

theorem aux_le_lem_915 (k : ℕ) : 100 * k ^ 3 ≤ AuxNs32.sz k := by have := AuxNs32.aux_sym_7269 k; omega

theorem aux_le_lem_4599 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < aux_sym_6769 k s j ∧ 0 ≤ aux_sym_6769 k s (j - 1) ∧ aux_sym_6769 k s (j - 1) ≤ aux_sym_6769 k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ auxDef_12410 k s ∧ auxDef_12410 k s ≤ aux_sym_6769 k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * aux_sym_5202 k) := by
    unfold aux_sym_5202; apply one_div_pos.mpr; nlinarith
  have hr : aux_sym_2158 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold aux_sym_2158; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : aux_sym_6769 k s j = 1 / (4 * aux_sym_5202 k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold aux_sym_6769; rw [if_neg (by omega), hr]
  have hc1 : aux_sym_6769 k s 1 = 1 / (4 * aux_sym_5202 k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold aux_sym_6769; rw [if_neg (by omega), hr]
  have hcpos : 0 < aux_sym_6769 k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have h_step_16285 : 0 < aux_sym_6769 k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have h_step_22851 : 0 ≤ aux_sym_6769 k s (j - 1) ∧ aux_sym_6769 k s (j - 1) ≤ aux_sym_6769 k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : aux_sym_6769 k s (j - 1) = 1 / (4 * aux_sym_5202 k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold aux_sym_6769; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : aux_sym_6769 k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold aux_sym_6769; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have h_step_7003 : auxDef_12410 k s = aux_sym_6769 k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold auxDef_12410; rw [← hr]; ring
  have h_step_44656 : aux_sym_6769 k s 1 ≤ aux_sym_6769 k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, h_step_22851.1, h_step_22851.2, ?_, ?_⟩
  · rw [h_step_7003]; exact div_nonneg (mul_nonneg h_step_16285.le hr0.le) (by norm_num)
  · rw [h_step_7003]
    have := mul_le_mul_of_nonneg_right h_step_44656 hr0.le
    linarith

theorem aux_le_lem_6030 (K R w c e c1 aux_sym_5344 mu ga aux_sym_4305 S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (h_step_25428 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (h_step_38918 : 0 ≤ aux_sym_5344) (h_step_7003 : aux_sym_5344 ≤ w / 20) (h_step_53620 : mu ≤ (1 + 2 * K) * aux_sym_5344) (h_step_40718 : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (h_step_48195 : aux_sym_4305 ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * aux_sym_5344) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * aux_sym_5344 ≤ S) :
    c * aux_sym_4305 + mu + aux_sym_5344 + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have h_step_2971 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have h_step_12408 : 0 < R := by linarith
  have aux_sym_10642 : 0 ≤ 1 / R := one_div_nonneg.mpr h_step_12408.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR aux_sym_10642
    have h_step_37551 : R * (1 / R) = 1 := mul_one_div_cancel h_step_12408.ne'
    linarith
  have h_step_47033 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have h_step_9692 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have aux_sym_5369 := mul_le_mul_of_nonneg_left hF h_step_47033
  have aux_sym_4354 := mul_le_mul_of_nonneg_left hF h_step_9692
  have aux_sym_10280 : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have aux_sym_918 : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right h_step_25428 hu1
  have aux_sym_3199 : aux_sym_5344 * (1 / K) ≤ aux_sym_5344 := mul_le_of_le_one_right h_step_38918 hu1
  have aux_sym_7320 : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg h_step_25428 (mul_nonneg (by positivity) aux_sym_10642)
  have aux_sym_2948 : 0 ≤ aux_sym_5344 * (K ^ 2 * (1 / R)) := mul_nonneg h_step_38918 (mul_nonneg (by positivity) aux_sym_10642)
  have aux_sym_2651 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga h_step_40718 hw
  have aux_sym_9809 : aux_sym_5344 * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul h_step_7003 hga h_step_40718 (by linarith)
  have aux_sym_4887 : K * aux_sym_5344 ≤ K * (w / 20) := mul_le_mul_of_nonneg_left h_step_7003 hK0.le
  have aux_sym_10220 : aux_sym_5344 ≤ K * aux_sym_5344 := le_mul_of_one_le_left h_step_38918 hK
  have aux_sym_3064 : 12 * K ^ 4 * w * aux_sym_4305 ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left h_step_48195 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have aux_sym_1090 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right aux_sym_1090 hw
  have aux_sym_7414 : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans aux_sym_1090) hw
  have aux_sym_9823 : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw h_step_2971
  linarith

theorem sum_le_of_finset_card_lem {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have h_step_12338 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have h_step_41509 : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb h_step_41509
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have h_step_19 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => h_step_12338 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

theorem sum_le_of_finset_card_lem_6 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (h_step_12408 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have h_step_11496 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr h_step_12408.le)
  have h_step_8017 : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have h_step_12338 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact h_step_11496
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum h_step_12338
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h_step_11496)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard h_step_11496
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have aux_sym_7472 : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have aux_sym_8976 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A,
      d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have aux_sym_4200 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left aux_sym_7472 ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left h_step_8017 (by linarith)
  linarith

theorem aux_lem_10575 : cardSumDef_12 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ aux_sym_4405 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have h_step_2971 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (AuxNs32.sz k : ℝ) := by exact_mod_cast aux_le_lem_915 k
  have h_step_12408 : (0 : ℝ) < AuxNs32.sz k := by linarith
  have h_step_4402 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : aux_sym_2158 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ aux_sym_2158 k := by rw [heC]; positivity
  have h_step_9922 : aux_sym_2158 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have h_step_44514 : aux_sym_2158 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) h_step_9922
  have h_step_30035 : 0 ≤ aux_sym_2158 k / k := div_nonneg he0 hK0.le
  have h_step_55155 : ∀ j, j < s → ∑ f, (g j f : ℝ) * aux_sym_4405 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * aux_sym_4405 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right h_step_4402 (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have h_step_8316 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := h_step_55155 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have aux_sym_8012 : ∀ l, ⌈(τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ)⌉₊ < AuxNs32.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) h_step_12408.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (AuxNs32.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) h_step_12408.le
    have h3 : (⌈(τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ)⌉₊ : ℝ) < AuxNs32.sz k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * aux_sym_2158 k) * (AuxNs32.sz k : ℝ)⌉₊ ≤ k * k * AuxNs32.sz k := by
    intro i
    have h_step_10321 := h_step_8316 i i.isLt
    have h_step_29846 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * aux_sym_2158 k) * (AuxNs32.sz k : ℝ) := mul_nonneg (by linarith) h_step_12408.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * aux_sym_2158 k) * (AuxNs32.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (AuxNs32.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) h_step_12408.le
    have h4 : (AuxNs32.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (AuxNs32.sz k : ℝ) := le_mul_of_one_le_left h_step_12408.le hK2
    have h3 : (⌈(γ i + 2 * aux_sym_2158 k) * (AuxNs32.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * AuxNs32.sz k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ)⌉₊, aux_sym_8012 l⟩,
      fun i => ⟨⌈(γ i + 2 * aux_sym_2158 k) * (AuxNs32.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (AuxNs32.sz k : ℝ) ≤ aux_sym_4405 i f)), ?_, ?_, ?_⟩

  · unfold auxDef_4726
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ) :=
          mul_nonneg (by linarith [(hτ l).1]) h_step_12408.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ))
      have h3 : (τ l + aux_sym_2158 k / k + 3 / (AuxNs32.sz k : ℝ)) * (AuxNs32.sz k : ℝ) =
          (τ l + aux_sym_2158 k / k) * (AuxNs32.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) h_step_12408.ne']
      unfold nnrealDef_175
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ h_step_12408]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ h_step_12408, h3]
        apply max_le <;> linarith
    · intro i
      unfold auxDef_7742
      dsimp only
      rw [le_div_iff₀ h_step_12408]
      exact Nat.le_ceil _
  · unfold AuxNs4035
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold auxDef_2407 auxDef_2222 aux_sym_2037 auxDef_7742
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_step_51377, h_step_2007, h_step_54337, h_step_24869⟩ := aux_le_lem_4599 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ aux_sym_6769 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : aux_sym_6769 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ aux_sym_6769 k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have h_step_53620 : auxDef_10970 k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * auxDef_12410 k s := by
        unfold auxDef_10970
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) h_step_54337
      have h_step_48195 : (⌈(γ ↑i + 2 * aux_sym_2158 k) * (AuxNs32.sz k : ℝ)⌉₊ : ℝ) / (AuxNs32.sz k : ℝ) ≤
          γ ↑i + 2 * aux_sym_2158 k + 1 / (AuxNs32.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * aux_sym_2158 k + 1 / (AuxNs32.sz k : ℝ)) * (AuxNs32.sz k : ℝ) =
            (γ ↑i + 2 * aux_sym_2158 k) * (AuxNs32.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel h_step_12408.ne'
        rw [div_le_iff₀ h_step_12408, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) h_step_12408.le)).le
      refine aux_le_lem_6030 (k : ℝ) (AuxNs32.sz k : ℝ) (aux_sym_6769 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (aux_sym_6769 k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-aux_sym_6769 k s (↑i + 1)) * h12) heC h_step_51377 h_step_2007 h_step_54337 h_step_24869 h_step_53620 hi.2.1
        (h_step_8316 i i.isLt) h_step_48195 ?_
      refine sum_le_of_finset_card_lem_6 _ (k : ℝ) (AuxNs32.sz k : ℝ) _ (auxDef_12410 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => aux_sym_4405 ↑i f) hK0.le h_step_12408 (by linarith) h_step_54337 h_step_4402 (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold auxDef_2222 aux_sym_2037
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, h_step_51377, -, h_step_54337, -⟩ := aux_le_lem_4599 k s (↑i + 1) hk (by omega) (by omega)
      have hb : aux_sym_6769 k s (↑i + 1) - 2 * aux_sym_6769 k s (↑i + 1 - 1) - 4 * auxDef_12410 k s ≤ aux_sym_6769 k s (↑i + 1) := by
        linarith
      exact sum_le_of_finset_card_lem _ (k : ℝ) (aux_sym_6769 k s (↑i + 1)) _ (auxDef_12410 k s) (fun f => g ↑i f)
        (fun f => aux_sym_4405 ↑i f) hK0.le hcpos.le hb h_step_54337 h_step_4402
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end aux_sym_5167.aux_sym_10514.AuxNs3032

end

end
