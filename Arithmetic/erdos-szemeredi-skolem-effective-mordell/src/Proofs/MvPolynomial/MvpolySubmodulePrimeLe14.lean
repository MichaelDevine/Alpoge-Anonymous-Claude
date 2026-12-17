module
public import Proofs.MvPolynomial.MvpolyPrimeSqrt
public import Proofs.WittVector.WittMvpolySubmoduleLe15
public import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyIdeal3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem le_of_prime_lem_74 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)) (h : k ≤ k') : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := by
  unfold aux_sym_8787
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem aux_le_lem_1564 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K ω γ ≤ submoduleDef_45 p dep K ω γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem mem_of_submodule_lem_58 {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem eval_eq_zero_of_mvpoly_lem (hMin : mvpolyPrimeDef_30) (h_step_1523 : primeCoprimeDef) (h_step_49494 : auxDef_1131) (h_step_40647 : coprimeDef_3)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : aux_sym_2598 F x y ≠ 0) (ha₀ : aux_sym_2598 F 1 0 ≠ 0) (j : auxDef_9981 (r ^ 2 + 1)) :
    eval (mvpolyDef_198 r F x y) (mvpolyDef_196 F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (mvpolyDef_198 r F x y) (X (Sum.inl 2) - rename (auxDef_2752 (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : mvpolyDef_198 r F x y ∘ auxDef_2752 (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (aux_sym_2598 F x y)
    · show eval (mvpolyDef_198 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (h_step_1523 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (aux_sym_4107 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) * (aux_sym_3369 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (mvpolyDef_198 r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (h_step_40647 h_step_49494 r (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) hr hm).1 j
    have hd' : ((prodDef_25 r j (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) ^ (j : ℕ)) ∣ aux_sym_2598 F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show aux_sym_2598 F x y - (prodDef_25 r j (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) ^ (j : ℕ) *
      (aux_sym_2598 F x y / (prodDef_25 r j (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem le_of_mvpoly_lem_173 {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ aux_sym_9593 F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem aux_lem_2967 : sqrtDef_15 := by
  intro h_step_54407 h_step_46061 hS hY hE aux_sym_5944 h_step_13141 h_step_49494 h_step_1523 h_step_40647 hMin d k r ν e h hd hν h5 h_step_21241 hr h_step_52766 he F hF ha₀
  have hW : AuxNs191.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have h_step_10988 : AuxStruct29 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, h_step_44293, h_step_5815⟩ := h_step_54407 1 1 d F h_step_10988
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [aux_sym_2598])
    have aux_sym_9303 := le_of_mvpoly_lem_173 hF0
    have h_step_14704 : 0 ≤ Real.log (aux_sym_9593 F) := Real.log_nonneg aux_sym_9303
    rw [max_eq_right aux_sym_9303] at h_step_44293
    have h_step_10197 : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast h_step_21241
    push_cast at h_step_10197
    have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine h_step_44293.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right h_step_10197 (by linarith : (0 : ℝ) ≤ 1 + Real.log (aux_sym_9593 F)), mul_nonneg aux_sym_6653 h_step_14704,
      mul_nonneg (mul_nonneg aux_sym_6653 aux_sym_6653) h_step_14704]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ aux_sym_6910 hs hM h_step_33150 hτ h_step_31128 hτ1 hτ2
  have aux_sym_5082 : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h_step_52766
  have h_step_15953 : (d + ν + 2) ^ 3 ≤ k := by omega
  have h_step_1181 : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast aux_sym_5082
  have aux_sym_8215 : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have aux_sym_4142 : d < p := by nlinarith
  have h_step_5827 : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have aux_sym_6094 : ¬ (p : ℤ) ∣ x * y * aux_sym_2598 F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, h_step_4308, hB, h_step_25880, h_step_47505, h_step_25133⟩ :=
    h_step_46061 p d ν F x y hF (by omega) (by omega) aux_sym_8215 (h_step_5815 p hpf h_step_5827 aux_sym_4142) aux_sym_6094
  have h_step_8498 : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have h_step_19626 : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at h_step_8498 ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 h_step_25880
    h_step_19626 h_step_47505 aux_sym_6910 hs hM h_step_33150 hτ h_step_31128 hτ1 hτ2
  obtain ⟨hP', h_step_1237⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, h_step_33096⟩ := Submodule.mem_inf.1 hP'
  have h_step_13890 : P ∈ submoduleDef_45 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p) 1 (k : ℝ) := aux_le_lem_1564 h_step_1181 hP1
  have h_step_14665 : P ∈ submoduleDef_45 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    aux_le_lem_1564 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left h_step_8498 (by linarith)) _) aux_sym_6910) h_step_33096
  have h_step_55746 : algHomPrimeDef_12 p 2 (r ^ 2 + 1) (aux_sym_2528 p (auxDef_9200 2) (aux_sym_1256.aux_sym_7932 p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) 2 k (mvpolyPrimeAevalDef_18 p 2 (r ^ 2 + 1) F) *
        submoduleDef_45 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p) 1 k :=
    mem_of_submodule_lem_58 (le_of_prime_lem_74 _ aux_sym_5082) (aux_le_lem_1564 h_step_1181) hR
  have h_step_23733 : algHomPrimeDef_12 p 2 (r ^ 2 + 1) B ∈
      submoduleDef_45 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h_step_15953]
      push_cast at h_step_8498 h_step_1181 ⊢
      linarith
    exact AuxNs2270.aux_mem_lem_1915 (φ := auxDef_2752 (r ^ 2 + 1)) (fun _ => rfl) (aux_le_lem_1564 hle hB)
  have h_step_22970 : P ∈ (Submodule.span (aux_sym_1256.aux_sym_7932 p)
      {aux_sym_2528 p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (auxDef_7383 (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        aux_sym_8787 p (aux_sym_1256.aux_sym_7932 p) 2 k (mvpolyPrimeAevalDef_18 p 2 (r ^ 2 + 1) F)) *
          submoduleDef_45 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) h_step_15953 h_step_23733
    rw [← mvpoly_of_prime_lem_3 (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (mem_of_submodule_lem_58 le_sup_right le_rfl h_step_55746)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h_step_38128 : P ∈ submoduleDef_45 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      submoduleDef_52 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p) (auxDef_5544 (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, h_step_1237⟩
  have h_step_12282 : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) h_step_52766
    exact_mod_cast this
  have hrel := eval_eq_zero_of_mvpoly_lem hMin h_step_1523 h_step_49494 h_step_40647 hF.1 hr hy hxy hm ha₀
  have hz := aux_sym_5944 p 2 k (r ^ 2 + 1) F (mvpolyDef_198 r F x y) _ (by norm_num) hrel h_step_55746
  rw [map_sub, h_step_13141 p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ h_step_25133⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_13890, h_step_14665⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact mem_of_submodule_lem_58 le_sup_left le_rfl h_step_22970
  · have hU : aux_sym_2528 p (fun _ : auxDef_7383 (r ^ 2 + 1) => 2) (aux_sym_1256.aux_sym_7932 p)
        (MvPolynomial.map (Int.castRingHom _) (mvpolyDef_119 (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          auxDef_1303 (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : auxDef_7383 (r ^ 2 + 1) => 2)) h_step_13890
    rw [one_mul] at h1
    simp only [hU]
    exact mem_of_submodule_lem_58 (le_sup_left.trans le_sup_left) le_rfl h1
  · exact mem_of_submodule_lem_58 le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (h_step_12282 j) h_step_38128)

end aux_sym_5167.AuxNs191
