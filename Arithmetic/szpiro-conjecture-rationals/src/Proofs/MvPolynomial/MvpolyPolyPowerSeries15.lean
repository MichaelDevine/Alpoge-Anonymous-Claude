module
public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep
public import Proofs.Polynomial.PolyPowerSeriesMatrix6

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

open AuxNs3019.PolyPowerSeriesNs

private noncomputable def aux_decl_73 (G : ℍ → ℂ) (τ : ℍ) : Fin 3 → ℂ :=
  ![ModularForm.E₄ τ, ModularForm.E₆ τ, G τ]

private noncomputable def powerSeriesDef_3 (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else -(2 * k / bernoulli k) * (ArithmeticFunction.sigma (k - 1) m : ℚ)

private lemma power_series_alg_hom_lem_2 {k : ℕ} (hk : 3 ≤ k) (aux_sym_969 : Even k) :
    AuxNs3070 1 (ModularForm.E hk)
      (PowerSeries.map (algebraMap ℚ ℂ) (powerSeriesDef_3 k)) := by
  intro τ
  have := ModularForm.hasSum_qExpansion (ModularForm.E hk) one_pos (by simp) τ
  convert this using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff hk aux_sym_969 m]
  simp only [powerSeriesDef_3, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> push_cast <;> rfl

private lemma sum_ne_zero_lem_20 (aux_sym_8683 : mvpolyComplexEvalDef_19) {M : ℕ} (hM : 5 ≤ M)
    (g : CuspForm (Gamma1 M) 2) (aux_sym_8675 : ℕ → ℤ) (hbg : ∀ n, (qExpansion 1 g).coeff n = aux_sym_8675 n)
    (κ : ℂ) (hκ : κ ≠ 0) (bG : ℕ → ℤ)
    (hG : ∀ τ : ℍ, HasSum (fun n : ℕ => (bG n : ℂ) * Periodic.qParam 1 τ ^ n)
      (κ * complexSumDef_20 M τ)) :
    ∃ (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ),
      (∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) ∧
      (∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4) ∧
      (∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 (fun τ => κ * complexSumDef_20 M τ) τ) ≠ 0) ∧
      ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 (fun τ => κ * complexSumDef_20 M τ) τ)) *
        g τ ^ 2 = ∑ β ∈ t, (b β : ℂ) * mono β (aux_decl_73 (fun τ => κ * complexSumDef_20 M τ) τ) := by
  classical
  set aux_sym_2949 : ℍ → ℂ := fun τ => κ * complexSumDef_20 M τ with h_step_36882
  set g' : ModularForm (Gamma1 M) 2 := CuspForm.toModularFormₗ g
  have hg2 : ∀ τ, (g'.mul g') τ = g τ ^ 2 := fun τ => by
    rw [sq]
    rfl
  obtain ⟨A, B, k, hA, hB, ⟨h_step_23458, h_step_31128⟩, hrel⟩ := aux_sym_8683 M (g'.mul g') hM
  set Q : Fin 3 → PowerSeries ℚ := ![powerSeriesDef_3 4, powerSeriesDef_3 6,
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk bG)] with hQ
  set h_step_43710 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk aux_sym_8675) with h_step_47964
  set ι : PowerSeries ℚ →+* PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) with hι
  have h_step_43752 : ∀ i, AuxNs3070 1 (fun τ => aux_decl_73 aux_sym_2949 τ i) (ι (Q i)) := by
    intro i
    fin_cases i
    · exact power_series_alg_hom_lem_2 (k := 4) (by norm_num) (by decide)
    · exact power_series_alg_hom_lem_2 (k := 6) (by norm_num) (by decide)
    · intro τ
      simpa [aux_decl_73, Q, ι, PowerSeries.coeff_map, aux_sym_2949] using hG τ
  have hgexp : AuxNs3070 1 (g : ℍ → ℂ) (ι h_step_43710) := by
    intro τ
    have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
      ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
    have := ModularForm.hasSum_qExpansion g one_pos (by simp) τ
    simpa [h_step_43710, ι, PowerSeries.coeff_map, hbg] using this
  have hmono : ∀ α, AuxNs3070 1 (fun τ => mono α (aux_decl_73 aux_sym_2949 τ)) (ι (mono α Q)) := by
    intro α
    rw [aux_lem_91]
    exact AuxNs3070.mono one_pos h_step_43752 α
  have h_step_17336 : ∀ (u : Finset (Fin 3 →₀ ℕ)) (e : (Fin 3 →₀ ℕ) → ℂ),
      AuxNs3070 1 (fun τ => ∑ α ∈ u, e α * mono α (aux_decl_73 aux_sym_2949 τ))
        (∑ α ∈ u, PowerSeries.C (e α) * ι (mono α Q)) :=
    fun u e => sum_mem_of_power_series_complex_lem_2 u _ _ fun α _ => (hmono α).aux_lem_188 (e α)
  set c : (Fin 3 →₀ ℕ) → ℂ := fun α => A.coeff α / κ ^ α 2 with hc
  set d : (Fin 3 →₀ ℕ) → ℂ := fun β => B.coeff β / κ ^ β 2 with hd
  have heval : ∀ (P : MvPolynomial (Fin 3) ℂ) (τ : ℍ),
      MvPolynomial.eval ![ModularForm.E₄ τ, ModularForm.E₆ τ, complexSumDef_20 M τ] P =
        ∑ α ∈ P.support, P.coeff α / κ ^ α 2 * mono α (aux_decl_73 aux_sym_2949 τ) := by
    intro P τ
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mono, aux_decl_73, aux_sym_2949, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_pow]
    field_simp
  have h_step_46198 : (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)) * (ι h_step_43710 * ι h_step_43710) =
      ∑ β ∈ B.support, PowerSeries.C (d β) * ι (mono β Q) := by
    refine AuxNs3070.aux_lem_392 one_pos ((h_step_17336 _ c).mul one_pos (hgexp.mul one_pos hgexp)) ?_
    convert h_step_17336 B.support d using 1
    funext τ
    rw [← heval B τ, ← hrel τ, heval A τ, hg2 τ, sq]
  have h_step_36023 : ∀ n, ∑ α ∈ A.support, c α * (((mono α Q * (h_step_43710 * h_step_43710)).coeff n : ℚ) : ℂ) =
      ∑ β ∈ B.support, d β * (((mono β Q).coeff n : ℚ) : ℂ) := by
    intro n
    have := congrArg (PowerSeries.coeff n) h_step_46198
    simpa [Finset.sum_mul, mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      map_sum, ι] using this
  have h_step_37854 : ∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q) ≠ 0 := by
    intro h0
    apply h_step_31128
    rw [heval A h_step_23458]
    have h1 := h_step_17336 A.support c h_step_23458
    rw [h0] at h1
    have h2 : HasSum (fun _ : ℕ => (0 : ℂ)) (∑ α ∈ A.support, c α * mono α (aux_decl_73 aux_sym_2949 h_step_23458)) := by
      simpa using h1
    exact h2.unique hasSum_zero
  obtain ⟨n0, aux_sym_1930⟩ : ∃ n, (∑ α ∈ A.support, PowerSeries.C (c α) * ι (mono α Q)).coeff n ≠ 0 := by
    by_contra! H
    exact h_step_37854 (PowerSeries.ext fun n => by simpa using H n)
  set v : ℂ := ∑ α ∈ A.support, c α * (((mono α Q).coeff n0 : ℚ) : ℂ) with aux_sym_6589
  have aux_sym_10642 : v ≠ 0 := by
    simpa [v, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι] using aux_sym_1930
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ v ≠ 0 := by
    by_contra! H
    exact aux_sym_10642 ((Module.forall_dual_apply_eq_zero_iff ℚ v).mp H)
  have h_step_23771 : ∀ (z : ℂ) (r : ℚ), φ (z * (r : ℂ)) = φ z * r := by
    intro z r
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  set a : (Fin 3 →₀ ℕ) → ℚ := fun α => φ (c α) with ha
  set b : (Fin 3 →₀ ℕ) → ℚ := fun β => φ (d β) with hb
  have h_step_12673 : ∑ α ∈ A.support, PowerSeries.C (a α) * (mono α Q * (h_step_43710 * h_step_43710)) =
      ∑ β ∈ B.support, PowerSeries.C (b β) * mono β Q := by
    ext n
    have := congrArg φ (h_step_36023 n)
    simp only [map_sum, h_step_23771] at this
    simpa [PowerSeries.coeff_C_mul, map_sum, a, b] using this
  have hw : ∀ {P : MvPolynomial (Fin 3) ℂ} {m : ℕ}, P.IsWeightedHomogeneous ![4, 6, 4] m →
      ∀ α ∈ P.support, 4 * α 0 + 6 * α 1 + 4 * α 2 = m := by
    intro P m hP α hα
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, mul_comm] using this
  refine ⟨A.support, B.support, a, b, k, hw hA, hw hB, ?_, ?_⟩
  · by_contra! H
    have h1 : AuxNs3070 1 (fun _ => 0) (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) *
        ι (mono α Q)) := fun τ => by
      convert h_step_17336 A.support (fun α => (a α : ℂ)) τ using 1
      exact (H τ).symm
    have h0 := congrArg (PowerSeries.coeff n0) (AuxNs3070.aux_eq_zero_lem_13 one_pos h1)
    apply hφ
    have h3 : φ v = ∑ α ∈ A.support, a α * (mono α Q).coeff n0 := by
      simp only [v, map_sum, h_step_23771, a]
    rw [h3]
    exact_mod_cast (by simpa [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι]
      using h0 : ∑ α ∈ A.support, ((a α : ℚ) : ℂ) * (((mono α Q).coeff n0 : ℚ) : ℂ) = 0)
  · intro τ
    have hL := (h_step_17336 A.support (fun α => (a α : ℂ))).mul one_pos (hgexp.mul one_pos hgexp)
    have hR := h_step_17336 B.support (fun β => (b β : ℂ))
    have h_step_36402 : (∑ α ∈ A.support, PowerSeries.C ((a α : ℚ) : ℂ) * ι (mono α Q)) * (ι h_step_43710 * ι h_step_43710) =
        ∑ β ∈ B.support, PowerSeries.C ((b β : ℚ) : ℂ) * ι (mono β Q) := by
      have := congrArg ι h_step_12673
      simpa [map_sum, map_mul, Finset.sum_mul, mul_assoc, ι] using this
    have h1 := hL τ
    rw [h_step_36402] at h1
    rw [sq]
    exact h1.unique (hR τ)

private lemma complex_sum_mem_of_finset_lem (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k) (j : ℂ) (x : Fin 3 → ℂ) :
    ∑ α ∈ s, (a α : ℂ) * mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ k * ∑ α ∈ s, (a α : ℂ) * mono α x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [aux_lem_2416, hs α hα]
  ring

private lemma aux_eq_lem_343 {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (γ : SL(2, ℤ)) (τ : ℍ) : f (γ • τ) = denom γ τ ^ k * f τ :=
  SlashInvariantForm.slash_action_eqn'' f (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ

private lemma eq_of_complex_lem_92 (G : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    aux_decl_73 G (γ • τ) = ![denom γ τ ^ 4 * aux_decl_73 (G ∣[(4 : ℤ)] γ) τ 0,
      denom γ τ ^ 6 * aux_decl_73 (G ∣[(4 : ℤ)] γ) τ 1,
      denom γ τ ^ 4 * aux_decl_73 (G ∣[(4 : ℤ)] γ) τ 2] := by
  have hd := denom_ne_zero γ τ
  have h4 := aux_eq_lem_343 ModularForm.E₄ γ τ
  have aux_sym_10106 := aux_eq_lem_343 ModularForm.E₆ γ τ
  have hG : (G ∣[(4 : ℤ)] γ) τ = G (γ • τ) * denom γ τ ^ (-4 : ℤ) := SL_slash_apply _ _ _
  generalize denom γ τ = j at hd h4 aux_sym_10106 hG
  ext m
  fin_cases m
  · simpa [aux_decl_73] using h4
  · simpa [aux_decl_73] using aux_sym_10106
  · simp only [aux_decl_73, Fin.reduceFinMk, Matrix.cons_val]
    rw [hG, zpow_neg]
    field_simp

private lemma complex_sum_mem_of_finset_lem_4 (g G : ℍ → ℂ) (γ : SL(2, ℤ)) (c : ℂ)
    (hg : g ∣[(2 : ℤ)] γ = c • g)
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (aux_decl_73 G τ)) (τ : ℍ) :
    (∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 (G ∣[(4 : ℤ)] γ) τ)) * c ^ 2 * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (aux_decl_73 (G ∣[(4 : ℤ)] γ) τ) := by
  have hd := denom_ne_zero γ τ
  have h1 := hrel (γ • τ)
  have h_step_41797 : (g ∣[(2 : ℤ)] γ) τ = g (γ • τ) * denom γ τ ^ (-2 : ℤ) := SL_slash_apply _ _ _
  rw [hg] at h_step_41797
  rw [eq_of_complex_lem_92, complex_sum_mem_of_finset_lem s a k hs, complex_sum_mem_of_finset_lem t b (k + 4) ht] at h1
  generalize denom γ τ = j at hd h1 h_step_41797
  simp only [Pi.smul_apply, smul_eq_mul, zpow_neg] at h_step_41797
  have h_step_42369 : g (γ • τ) = j ^ 2 * (c * g τ) := by
    rw [h_step_41797]
    field_simp
  rw [h_step_42369] at h1
  have hj : j ^ (k + 4) ≠ 0 := pow_ne_zero _ hd
  apply mul_left_cancel₀ hj
  rw [← h1]
  ring

private lemma complex_sum_ne_zero_of_finset_lem {M N : ℕ} (g : CuspForm (Gamma1 M) 2) (G : ℍ → ℂ) (z : ℂ)
    (hg : (g : ℍ → ℂ) ∣[(2 : ℤ)] aux_sym_9510 N = z • (g : ℍ → ℂ))
    (s t : Finset (Fin 3 →₀ ℕ)) (a b : (Fin 3 →₀ ℕ) → ℚ) (k : ℕ)
    (hs : ∀ α ∈ s, 4 * α 0 + 6 * α 1 + 4 * α 2 = k)
    (ht : ∀ β ∈ t, 4 * β 0 + 6 * β 1 + 4 * β 2 = k + 4)
    (hrel : ∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 G τ)) * g τ ^ 2 =
      ∑ β ∈ t, (b β : ℂ) * mono β (aux_decl_73 G τ)) (i : ℕ) :
    (∀ τ : ℍ, (∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 (G ∣[(4 : ℤ)] (aux_sym_9510 N ^ i)) τ)) *
      (z ^ i) ^ 2 * g τ ^ 2 =
        ∑ β ∈ t, (b β : ℂ) * mono β (aux_decl_73 (G ∣[(4 : ℤ)] (aux_sym_9510 N ^ i)) τ)) ∧
    ((∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 G τ) ≠ 0) →
      ∃ τ : ℍ, ∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 (G ∣[(4 : ℤ)] (aux_sym_9510 N ^ i)) τ) ≠ 0) := by
  have hgi : ∀ n : ℕ, (g : ℍ → ℂ) ∣[(2 : ℤ)] (aux_sym_9510 N ^ n) = z ^ n • (g : ℍ → ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SlashAction.slash_mul, ih, SL_smul_slash, hg, smul_smul, pow_succ]
  refine ⟨complex_sum_mem_of_finset_lem_4 g G _ _ (hgi i) s t a b k hs ht hrel, ?_⟩
  rintro ⟨τ₀, h_step_13602⟩
  refine ⟨(aux_sym_9510 N ^ i)⁻¹ • τ₀, fun h0 => h_step_13602 ?_⟩
  have := eq_of_complex_lem_92 G (aux_sym_9510 N ^ i) ((aux_sym_9510 N ^ i)⁻¹ • τ₀)
  rw [smul_inv_smul] at this
  rw [this, complex_sum_mem_of_finset_lem s a k hs, h0, mul_zero]

private lemma power_series_complex_mem_of_finset_lem_2 {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (h0 : AuxNs3070 h ModularForm.E₄ (c 0)) (h1 : AuxNs3070 h ModularForm.E₆ (c 1))
    (h2 : AuxNs3070 h G (c 2)) (s : Finset (Fin 3 →₀ ℕ)) (a : (Fin 3 →₀ ℕ) → ℚ) :
    AuxNs3070 h (fun τ => ∑ α ∈ s, (a α : ℂ) * mono α (aux_decl_73 G τ))
      (∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α c) := by
  refine sum_mem_of_power_series_complex_lem_2 s _ _ fun α _ => ?_
  have hF : ∀ j, AuxNs3070 h (![⇑ModularForm.E₄, ⇑ModularForm.E₆, G] j) (c j) := by
    intro j; fin_cases j <;> assumption
  refine ((AuxNs3070.mono hh hF α).aux_lem_188 (a α : ℂ)).congr fun τ => ?_
  congr 2
  funext j; fin_cases j <;> rfl

theorem aux_lem_28522 : auxDef_1995 := by
  intro aux_sym_8683 aux_sym_4200 M h _ g b t h_step_13490 h_step_29749 hg0 hb h_step_15321 u
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by have := NeZero.pos h; omega
    subst this
    exact Subsingleton.elim _ _
  obtain ⟨κ, hκ, hE⟩ := aux_sym_4200
  obtain ⟨bG, r, hG, hS⟩ := hE M h h_step_13490 (by omega)
  have h_step_38661 : 5 ≤ M := by have := Nat.div_le_self M h; omega
  obtain ⟨s, tt, a, aux_sym_1749, k, hs, ht, aux_sym_8036, hrel⟩ := sum_ne_zero_lem_20 aux_sym_8683 h_step_38661 g b hb κ hκ bG hG
  set N := M / h with hN
  set aux_sym_7260 : ℍ → ℂ := fun τ => κ * complexSumDef_20 M τ with hGf
  have h_step_10149 : (0 : ℝ) < h := by exact_mod_cast NeZero.pos h
  have hpos : 0 < h := NeZero.pos h
  have h_step_19348 : ∀ (i : ℕ) (τ : ℍ), (aux_sym_7260 ∣[(4 : ℤ)] (aux_sym_9510 N ^ i)) τ =
      κ * (complexSumDef_20 M ∣[(4 : ℤ)] (aux_sym_9510 N ^ i)) τ := by
    intro i τ
    have : aux_sym_7260 = κ • complexSumDef_20 M := rfl
    rw [this, SL_smul_slash]
    rfl
  let S : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun n =>
    ∑ d : ZMod h, (r n (i * d) : ℂ) * ZMod.stdAddChar d
  have h_step_35560 : ∀ i : ℕ, i.Coprime h → AuxNs3070 h (aux_sym_7260 ∣[(4 : ℤ)] (aux_sym_9510 N ^ i)) (S i) := by
    intro i hi τ
    simpa [S, h_step_19348, PowerSeries.coeff_mk] using hS i hi τ
  let aux_sym_3210 : PowerSeries ℚ := aux_sym_8048 h (powerSeriesDef_3 4)
  let aux_sym_787 : PowerSeries ℚ := aux_sym_8048 h (powerSeriesDef_3 6)
  have aux_sym_4384 : AuxNs3070 h ModularForm.E₄ (PowerSeries.map (algebraMap ℚ ℂ) aux_sym_3210) := by
    simpa [aux_sym_3210, power_series_eq_of_ring_hom_lem] using (power_series_alg_hom_lem_2 (k := 4) (by norm_num) (by decide)).aux_sym_8048 hpos
  have h_step_53591 : AuxNs3070 h ModularForm.E₆ (PowerSeries.map (algebraMap ℚ ℂ) aux_sym_787) := by
    simpa [aux_sym_787, power_series_eq_of_ring_hom_lem] using (power_series_alg_hom_lem_2 (k := 6) (by norm_num) (by decide)).aux_sym_8048 hpos
  have : Fact (IsCusp OnePoint.infty (Gamma1 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (by simp)⟩
  have hg1 : AuxNs3070 1 g (qExpansion 1 g) := fun τ =>
    ModularForm.hasSum_qExpansion g one_pos (by simp) τ
  let aux_sym_4879 : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk b)
  have h_step_22959 : PowerSeries.map (algebraMap ℚ ℂ) aux_sym_4879 = qExpansion 1 g := by
    ext n
    simp [aux_sym_4879, hb]
  let h_step_16185 : PowerSeries ℚ := aux_sym_8048 h (aux_sym_4879 * aux_sym_4879)
  let h_step_31855 : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) h_step_16185
  have hg2 : AuxNs3070 h (fun τ => g τ ^ 2) h_step_31855 := by
    have := ((hg1.mul one_pos hg1).aux_sym_8048 hpos).congr fun τ => (sq (g τ)).symm
    simpa [h_step_31855, h_step_16185, power_series_eq_of_ring_hom_lem, h_step_22959] using this
  have aux_sym_7803 : h_step_31855 ≠ 0 := by
    have hq : qExpansion 1 g ≠ 0 := by
      intro h0
      apply hg0
      ext τ
      simpa [h0] using (hg1 τ).tsum_eq.symm
    simp only [h_step_31855, h_step_16185, power_series_eq_of_ring_hom_lem, map_mul, h_step_22959]
    exact ne_zero_of_power_series_lem_2 hpos (mul_ne_zero hq hq)
  let V : (ZMod h)ˣ → Fin 3 → PowerSeries ℂ := fun w =>
    ![PowerSeries.map (algebraMap ℚ ℂ) aux_sym_3210, PowerSeries.map (algebraMap ℚ ℂ) aux_sym_787,
      S ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val]
  let X : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ α ∈ s, PowerSeries.C (a α : ℂ) * mono α (V w)
  let Y : (ZMod h)ˣ → PowerSeries ℂ := fun w =>
    ∑ β ∈ tt, PowerSeries.C (aux_sym_1749 β : ℂ) * mono β (V w)
  have hz : ∀ (x : ZMod h) (n : ℕ), ZMod.stdAddChar x ^ n = ZMod.stdAddChar ((n : ZMod h) * x) :=
    fun x n => by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hB : ∀ w : (ZMod h)ˣ,
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * h_step_31855 -
        Y w = 0 := by
    intro w
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val := ⟨_, rfl⟩
    have hcop : i.Coprime h := hi ▸ ZMod.val_coe_unit_coprime _
    obtain ⟨h_step_49645, -⟩ := complex_sum_ne_zero_of_finset_lem g aux_sym_7260 (ZMod.stdAddChar t) h_step_15321 s tt a aux_sym_1749 k hs ht hrel i
    have h_step_28050 := h_step_35560 i hcop
    subst hi
    have hX := power_series_complex_mem_of_finset_lem_2 (c := V w) h_step_10149 aux_sym_4384 h_step_53591 h_step_28050 s a
    have hY := power_series_complex_mem_of_finset_lem_2 (c := V w) h_step_10149 aux_sym_4384 h_step_53591 h_step_28050 tt aux_sym_1749
    have h_step_45611 : (ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2 =
        ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h)) := by
      rw [← pow_mul, hz]
      congr 1
      push_cast [ZMod.natCast_val, ZMod.cast_id]
      ring
    have hc := power_series_of_complex_lem_4 (h : ℝ) ((ZMod.stdAddChar t ^ ((w⁻¹ : (ZMod h)ˣ) : ZMod h).val) ^ 2)
    rw [h_step_45611] at hc
    have aux_sym_3246 := ((hX.mul h_step_10149 hc).mul h_step_10149 hg2).aux_sym_60 hY
    have h0 : AuxNs3070 h (fun _ => 0)
        (X w * PowerSeries.C (ZMod.stdAddChar (2 * t * ((w⁻¹ : (ZMod h)ˣ) : ZMod h))) * h_step_31855 -
          Y w) :=
      aux_sym_3246.congr fun τ => by
        have := h_step_49645 τ
        rw [h_step_45611] at this
        rw [this, sub_self]
    exact AuxNs3070.aux_eq_zero_lem_13 h_step_10149 h0
  let CP : PowerSeries ℚ →+* PowerSeries (Polynomial ℚ) := PowerSeries.map Polynomial.C
  let T : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    ∑ d : ZMod h, Polynomial.C (r n d) * Polynomial.X ^ d.val
  let aux_sym_6559 : Fin 3 → PowerSeries (Polynomial ℚ) := ![CP aux_sym_3210, CP aux_sym_787, T]
  let Φ : PowerSeries (Polynomial ℚ) :=
    (∑ α ∈ s, PowerSeries.C (Polynomial.C (a α)) * mono α aux_sym_6559) *
      PowerSeries.C (Polynomial.X ^ (2 * t).val) * CP h_step_16185 -
    ∑ β ∈ tt, PowerSeries.C (Polynomial.C (aux_sym_1749 β)) * mono β aux_sym_6559
  let ev : (ZMod h)ˣ → PowerSeries (Polynomial ℚ) →+* PowerSeries ℂ := fun w =>
    PowerSeries.map (Polynomial.aeval (ZMod.stdAddChar (w : ZMod h))).toRingHom
  have h_step_50026 : ∀ w (Q : PowerSeries ℚ), ev w (CP Q) = PowerSeries.map (algebraMap ℚ ℂ) Q := by
    intro w Q
    ext n
    simp [ev, CP]
  have h_step_6386 : ∀ w, (fun j => ev w (aux_sym_6559 j)) = V w := by
    intro w
    funext j
    fin_cases j
    · exact h_step_50026 w aux_sym_3210
    · exact h_step_50026 w aux_sym_787
    · ext n
      simp only [ev, aux_sym_6559, T, V, S, PowerSeries.coeff_map]
      simp [map_sum, sum_lem_220]
  have aux_sym_398 : ∀ w, ev w Φ =
      X w * PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) * h_step_31855 - Y w := by
    intro w
    have h_step_21591 : ∀ q : ℚ, ev w (PowerSeries.C (Polynomial.C q)) = PowerSeries.C (q : ℂ) := by
      intro q
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp
    have h_step_36918 : ev w (PowerSeries.C (Polynomial.X ^ (2 * t).val)) =
        PowerSeries.C (ZMod.stdAddChar (2 * t * (w : ZMod h))) := by
      simp only [ev, PowerSeries.map_C]
      congr 1
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, Polynomial.aeval_X]
      rw [hz, ZMod.natCast_zmod_val, mul_comm]
    simp only [Φ, map_sub, map_mul, map_sum, aux_lem_91, h_step_6386, h_step_50026, h_step_21591, h_step_36918, X, Y, h_step_31855]
  have h_step_2205 : ev 1 Φ = 0 := by
    rw [aux_sym_398]
    simpa using hB 1
  have h_step_54012 : ∀ w, ev w Φ = 0 := by
    intro w
    ext n
    have h1 := congrArg (PowerSeries.coeff n) h_step_2205
    simp only [ev, PowerSeries.coeff_map, map_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Units.val_one] at h1 ⊢
    exact poly_zmod_eq_zero_lem h1 w
  have key := (aux_sym_398 u).symm.trans (h_step_54012 u)
  have aux_sym_4295 := hB u
  have h_step_45997 : X u ≠ 0 := by
    obtain ⟨-, hne'⟩ := complex_sum_ne_zero_of_finset_lem g aux_sym_7260 (ZMod.stdAddChar t) h_step_15321 s tt a aux_sym_1749 k hs ht hrel
      ((u⁻¹ : (ZMod h)ˣ) : ZMod h).val
    obtain ⟨h_step_31902, hτ1⟩ := hne' aux_sym_8036
    exact (power_series_complex_mem_of_finset_lem_2 (c := V u) h_step_10149 aux_sym_4384 h_step_53591 (h_step_35560 _ (ZMod.val_coe_unit_coprime _)) s a).aux_sym_356
      hτ1
  have hdiff : X u * h_step_31855 * (PowerSeries.C (ZMod.stdAddChar (2 * t * (u : ZMod h))) -
      PowerSeries.C (ZMod.stdAddChar (2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)))) = 0 := by
    linear_combination key - aux_sym_4295
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 (mul_ne_zero h_step_45997 aux_sym_7803)
  · have h1 := congrArg (PowerSeries.coeff 0) (sub_eq_zero.mp h0)
    simp only [PowerSeries.coeff_zero_C] at h1
    have h2 := ZMod.injective_stdAddChar h1
    have hu : ((u⁻¹ : (ZMod h)ˣ) : ZMod h) * u = 1 := Units.inv_mul u
    calc 2 * t * ((u : ZMod h) ^ 2 - 1)
        = (2 * t * (u : ZMod h) - 2 * t * ((u⁻¹ : (ZMod h)ˣ) : ZMod h)) * u := by
          linear_combination (2 * t) * hu
      _ = 0 := by rw [h2, sub_self, zero_mul]

end AuxNs3019
