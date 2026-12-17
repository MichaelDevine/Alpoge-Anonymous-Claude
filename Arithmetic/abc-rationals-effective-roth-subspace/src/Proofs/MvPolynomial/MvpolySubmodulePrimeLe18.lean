import Proofs.MvPolynomial.MvpolyPrimeLog10
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

variable [AuxNs32]

section arith

private theorem aux_le_lem_3984 (k : ℕ) : 2 ≤ AuxNs32.sz k := by have := AuxNs32.aux_sym_7269 k; omega

private theorem aux_le_lem_4380 (k : ℕ) : 36 * k ^ 3 ≤ AuxNs32.sz k := by have := AuxNs32.aux_sym_7269 k; omega

private theorem aux_lt_lem_477 (k : ℕ) : (0 : ℝ) < AuxNs32.sz k := by
  have := aux_le_lem_3984 k
  exact_mod_cast (show 0 < AuxNs32.sz k by omega)

private theorem aux_le_lem_730 {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / AuxNs32.sz k ≤ aux_sym_319.auxDef_13324
    k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ AuxNs32.sz k := by exact_mod_cast aux_le_lem_4380 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_8789 := aux_lt_lem_477 k
  have aux_sym_969 : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [aux_sym_319.auxDef_13324, div_le_div_iff₀ h_step_8789 aux_sym_969]
  nlinarith

private theorem aux_lt_lem_907 {k : ℕ} (s : ℕ) (hk : 0 < k) : 0 < aux_sym_319.auxDef_348 k s := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq : 0 < aux_sym_319.auxDef_12514 k := by unfold aux_sym_319.auxDef_12514; positivity
  have he : 0 < aux_sym_319.auxDef_13324 k := by unfold aux_sym_319.auxDef_13324; positivity
  have hc : 0 < aux_sym_319.auxDef_10795 k s 1 := by
    unfold aux_sym_319.auxDef_10795
    rw [if_neg one_ne_zero]
    positivity
  unfold aux_sym_319.auxDef_348
  positivity

end arith

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem aux_le_lem_6758 (x : auxDef_1677 ι φ s k) (l : ι) : (nnrealDef_118 x l : ℝ) ≤ 1 :=
    by
  have h2 := aux_le_lem_3984 k
  have hx : (x.1 l : ℕ) < AuxNs32.sz k := (x.1 l).isLt
  have hle : (max 2 (x.1 l : ℕ) : ℕ) ≤ AuxNs32.sz k := max_le h2 hx.le
  simp only [nnrealDef_118, NNReal.coe_div, NNReal.coe_natCast]
  rw [div_le_one (aux_lt_lem_477 k)]
  exact_mod_cast hle

private theorem aux_le_lem_1281 (x : auxDef_1677 ι φ s k) (l : aux_sym_319.AuxNs6835 ι κ φ s) :
    (aux_sym_7156 x l : ℝ) ≤ 1 := by
  rcases l with l | c | pf | ⟨j, l⟩ | u
  · exact aux_le_lem_6758 x l
  · simp [aux_sym_7156]
  · simp [aux_sym_7156]
  · exact aux_le_lem_6758 x l
  · simp [aux_sym_7156]

private theorem aux_eq_lem_8725 (x : auxDef_1677 ι φ s k) (i : Fin s) (l : ι) : (nnrealDef_105 κ x i
    (.inl l) : ℝ) = nnrealDef_118 x l := by
  have hT : (Sum.inl l : aux_sym_319.AuxNs6835 ι κ φ s) ∈ aux_sym_319.aux_sym_7844 κ i :=
      by simp [aux_sym_319.aux_sym_7844]
  simp only [nnrealDef_105, hT, ↓reduceIte]
  rfl

private theorem aux_le_lem_2115 (x : auxDef_1677 ι φ s k) (i : Fin s) (l : aux_sym_319.AuxNs6835 ι κ φ s) :
    (nnrealDef_105 κ x i l : ℝ) ≤ aux_sym_5845 (aux_sym_319.aux_sym_7844 κ i) l := by
  by_cases h : l ∈ aux_sym_319.aux_sym_7844 κ i
  · simp only [nnrealDef_105, aux_sym_5845, h, ↓reduceIte]
    exact aux_le_lem_1281 x l
  · simp [nnrealDef_105, aux_sym_5845, h]

private theorem aux_eq_lem_16365 {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : aux_sym_87 dep) :
    aux_sym_377 p (fun l => τ l + c) b = aux_sym_377 p τ b + c * aux_sym_377 p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb =>
    rw [aux_lem_25787, aux_lem_25787, aux_lem_25787, ha, hb]; ring
  | single v e =>
    simp only [aux_sym_377, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] in
private theorem aux_injective_lem_370 : Function.Injective (aux_sym_319.auxDef_11643 (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : aux_sym_384 (aux_sym_319.aux_sym_7386 ι κ φ n s) => u.1) h
  simp only [aux_sym_319.auxDef_11643, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

private theorem finsupp_lem_18 (ω : aux_sym_319.AuxNs6835 ι κ φ s → ℝ) (b : aux_sym_87 (fun _ : ι => n)) :
    aux_sym_377 p ω (Finsupp.mapDomain (aux_sym_319.auxDef_11643 (κ := κ) (φ := φ) (s := s) n) b) = aux_sym_377 p
            (fun l => ω
            (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb => rw [Finsupp.mapDomain_add, aux_lem_25787, aux_lem_25787, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [aux_sym_377, Finsupp.weight_single]
    rfl

private theorem aux_mem_lem_292 {ω : aux_sym_319.AuxNs6835 ι κ φ s → ℝ} {γ : ℝ} {P : AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
    (fun _ : ι => n)}
    (h : P ∈ submoduleDef_45 p _ (aux_sym_1256.aux_sym_7932 p) (fun l => ω (.inl l)) γ) :
    aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n P ∈ submoduleDef_45 p (aux_sym_319.aux_sym_7386 ι κ φ n s)
        (aux_sym_1256.aux_sym_7932 p) ω γ := by
  classical
  refine aux_sym_6919.2 fun a ha => ?_
  change a ∈ (rename (aux_sym_319.auxDef_11643 (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective aux_injective_lem_370] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [finsupp_lem_18]
  exact aux_sym_6919.1 h b hb

private theorem prod_mem_lem_31 {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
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

theorem aux_lem_12742 : primeCardProdDef := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N h_step_34073 hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, h_step_26153⟩ := h_step_34073
  have h_step_23478 : 0 ≤ auxDef_12385 x i := by unfold auxDef_12385; positivity
  have h_step_9279 := aux_le_lem_730 hk
  have he : 0 ≤ aux_sym_319.auxDef_13324 k := by unfold aux_sym_319.auxDef_13324; positivity
  have hfac : ∀ a, aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      submoduleDef_45 p (aux_sym_319.aux_sym_7386 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) (fun l => (nnrealDef_105 κ x i l : ℝ))
              (auxDef_12385 x i) := by
    intro a
    apply aux_mem_lem_292
    refine aux_sym_6919.2 fun b hb => ?_
    have h1 : aux_sym_377 p 1 b ≤ k := aux_sym_6919.1 (hP a).1 b hb
    have h2 : aux_sym_377 p τ b ≤ γ i := aux_sym_6919.1 (hP a).2 b hb
    have hc : 0 ≤ aux_sym_319.auxDef_13324 k / k + 3 / AuxNs32.sz k :=
        by unfold aux_sym_319.auxDef_13324; positivity
    have h3 : (aux_sym_319.auxDef_13324 k / k + 3 / AuxNs32.sz k) * aux_sym_377 p 1 b ≤ (aux_sym_319.auxDef_13324 k / k +
        3 / AuxNs32.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have h_step_45048 : aux_sym_319.auxDef_13324 k / k * k = aux_sym_319.auxDef_13324 k := by field_simp
    have h_step_2250 : 3 / (AuxNs32.sz k : ℝ) * k = 3 * k / AuxNs32.sz k := by ring
    have h4 : (aux_sym_319.auxDef_13324 k / k + 3 / AuxNs32.sz k) * k = aux_sym_319.auxDef_13324 k + 3 * k /
        AuxNs32.sz k := by rw [add_mul, h_step_45048, h_step_2250]
    have h5 := h_step_26153 i
    have key : aux_sym_377 p
        (fun l => τ l + (aux_sym_319.auxDef_13324 k / k + 3 / AuxNs32.sz k)) b ≤ auxDef_12385 x i := by
      rw [aux_eq_lem_16365]
      linarith
    refine (aux_lem_31732 (fun l => ?_) b).trans key
    show (nnrealDef_105 κ x i (.inl l) : ℝ) ≤ _
    rw [aux_eq_lem_8725]
    linarith [(hfτ l).2]
  have aux_sym_8200 := prod_mem_lem_31 m
      (fun a => aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := AuxNs2845.aux_mem_lem_966 (aux_le_lem_2115 (κ := κ) x i) le_rfl hR
  have hmul := aux_sym_3570 aux_sym_8200 hR'
  have hθ := aux_lt_lem_907 s hk
  have h_step_7190 : 0 < N := lt_of_lt_of_le (aux_lt_lem_477 k) hN
  have aux_sym_6613 := mul_le_mul_of_nonneg_right hm h_step_23478
  have h_step_26345 := mul_pos hθ h_step_7190
  refine aux_iff_lem_1151.2 fun a ha => ?_
  have hd := aux_sym_6919.1 hmul a ha
  unfold aux_sym_319.auxDef_1037
  nlinarith

end aux_sym_4781.AuxNs6241
