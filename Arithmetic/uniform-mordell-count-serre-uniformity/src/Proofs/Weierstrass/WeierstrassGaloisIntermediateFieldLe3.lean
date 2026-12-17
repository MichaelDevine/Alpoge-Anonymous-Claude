module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank16
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixLe2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq21
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateFieldEq8
public import Proofs.Weierstrass.WeierstrassMatrixLinearMapEq
public import Proofs.Weierstrass.WeierstrassIntermediateFieldAlgHom

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups
open AuxNs3019.AuxNs4930

private theorem log_le_lem_819 (p : ℕ) (hp : auxDef_5059 ≤ p) :
    1000 ≤ log p ∧ (2 : ℝ) ^ 200 ≤ p := by
  have h1 : 2 ^ 2000 ≤ auxDef_5059 :=
    aux_eq_lem_11398 ▸ aux_le_lem_1171 160 (by norm_num)
  have h2 : (2 : ℝ) ^ 2000 ≤ p := by exact_mod_cast le_trans h1 hp
  have h3 : (2 : ℝ) ^ 200 ≤ p := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h2
  refine ⟨?_, h3⟩
  have h := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

open Classical in
private theorem galois_intermediate_field_eq_zero_of_weierstrass_lem {F : Type} [Field F] [NumberField F] (h_step_39657 : weierstrassNumberFieldZmodDef)
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (he : weierstrassZmodDef_3 W p e)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p))
    (hr : ∀ σ v, aux_sym_5431 W σ (e v) = e ((r σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range ≤ 60) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ 60 ∧
      ∀ σ ∈ K.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 →
        aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T := by
  obtain ⟨L, h_step_53480, -, hL⟩ := aux_sym_5167.AuxNs105.aux_sym_66.aux_lem_4532 h_step_39657 F W p hΔ hp3
  set N := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf r.range with hN
  set q := (QuotientGroup.mk' N).comp r.rangeRestrict with hq
  have aux_sym_5181 : ∀ σ, σ ∈ q.ker ↔ r σ ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    intro σ
    rw [MonoidHom.mem_ker, hq, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf, MonoidHom.coe_rangeRestrict]
  have h_step_30974 : L.fixingSubgroup ≤ q.ker := by
    intro σ hσ
    rw [aux_sym_5181]
    have hfix := (hL σ).1 hσ
    have h1 : r σ = 1 := by
      refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
      apply he.1
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Units.val_one, Matrix.one_mulVec, ← hr]
      apply hfix
      rw [← map_nsmul, eq_zero_of_zmod_lem_34, map_zero]
    rw [h1]
    exact Subgroup.one_mem _
  have hopen : IsOpen (q.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono h_step_30974 L.fixingSubgroup_isOpen
  let H : ClosedSubgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have hfix : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = q.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional F (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).1 (hfix ▸ hopen)
  refine ⟨_, hfin, ?_, fun σ hσ T hT => ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
    have : Finite (↥r.range ⧸ N) := inferInstance
    calc Nat.card q.range ≤ Nat.card (↥r.range ⧸ N) := Subgroup.card_le_card_group _
      _ = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex r.range := rfl
      _ ≤ 60 := hidx
  · rw [hfix, aux_sym_5181] at hσ
    obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hσ
    obtain ⟨v, rfl⟩ := he.2 T hT
    refine mem_of_weierstrass_alg_hom_lem_3 W p e σ (r σ) (hr σ) v μ ?_
    rw [← hμ]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]

theorem aux_lem_20260 : auxDef_10850 := by
  classical
  intro h_step_39657 aux_sym_812 h_step_41247 h_step_35866 hIn h_step_51366 hTS hSc h_step_44574 h_step_54536 F _ _ W p hΔ hp h_step_14040 hpd h_step_34892
  obtain ⟨hL, h_step_9178⟩ := log_le_lem_819 p h_step_14040
  have hh : 0 ≤ ht (aux_sym_4971 W) := by unfold ht; positivity
  have aux_sym_9303 : 1 ≤ log p := by linarith
  have aux_sym_7299 : log p ^ 3 ≤ log p ^ 21 := pow_le_pow_right₀ aux_sym_9303 (by norm_num)
  have h_step_14446 : log p ≤ log p ^ 3 := le_self_pow₀ aux_sym_9303 (by norm_num)
  have h_step_4939 : 1 ≤ log p ^ 3 := one_le_pow₀ aux_sym_9303
  have aux_sym_2854 : 1000 * log p ^ 3 ≤ log p ^ 4 := by
    rw [pow_succ]
    exact mul_comm (log p ^ 3) 1000 ▸ mul_le_mul_of_nonneg_left hL (by positivity)
  have hp2 : (2 : ℝ) ^ 200 ≥ 2000 := by norm_num
  have hpr : (2 : ℝ) / (p + 1) ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_step_40243 : 2 / ((p : ℝ) + 1) * ht (aux_sym_4971 W) ≤ 1 / 1000 * ht (aux_sym_4971 W) :=
    mul_le_mul_of_nonneg_right hpr hh
  have h_step_32855 : (1 : ℝ) / p ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h_step_915 : 1 / (p : ℝ) * ht (aux_sym_4971 W) ≤ 1 / 1000 * ht (aux_sym_4971 W) :=
    mul_le_mul_of_nonneg_right h_step_32855 hh
  have aux_sym_8215 : 5 ≤ p := by
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  have h_step_52772 := h_step_54536 F W p hΔ hp h_step_14040 hpd h_step_34892
  have hL2 : log p ^ 2 ≤ log p ^ 3 := pow_le_pow_right₀ aux_sym_9303 (by norm_num)
  by_cases hc : W.c₄ = 0 ∨ W.c₆ = 0
  · exact Or.inl (log_le_of_weierstrass_lem_2 W p hΔ h_step_9178 hc)
  push Not at hc
  obtain ⟨h_step_8279, h_step_46974⟩ := hc
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, -⟩ := h_step_39657 F W p hΔ (by omega)
  obtain ⟨r, hr⟩ := aux_lem_28867 F W p e he
  set G := r.range with h_step_15761
  have hG : ∀ σ, ∃ g ∈ G, ∀ v, aux_sym_5431 W σ (e v) = e (g.1 *ᵥ v) :=
    fun σ => ⟨r σ, ⟨σ, rfl⟩, hr σ⟩
  have hG' : ∀ g ∈ G, ∃ σ, ∀ v, aux_sym_5431 W σ (e v) = e (g.1 *ᵥ v) := by
    rintro g ⟨σ, rfl⟩
    exact ⟨σ, hr σ⟩
  obtain ⟨h_step_19437, h_step_51787, h_step_24288⟩ := h_step_51366 F W p hΔ h_step_8279 h_step_46974 hp aux_sym_8215
  have theta : (ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ weierstrassNumberFieldRingHomDef_6 W p (if p % 3 = 2 then 2 else 10)) →
      (p % 3 = 1 → ht (aux_sym_4971 W) ≤ log p ^ 3 ∨
        weierstrassNumberFieldFinrankDef_26 W p 3 ≤ 59 * (ht (aux_sym_4971 W) / 5000 + log p ^ 3)) →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨
        finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤ 47 / 48 * ht (aux_sym_4971 W) + log p ^ 4 := by
    have hp3 : p % 3 ≠ 2 → p % 3 = 1 := by
      intro h2
      have h0 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h0)
        omega
      omega
    rintro (h1 | h1) h3
    · exact Or.inl h1
    · by_cases h_step_17415 : p % 3 = 2
      · simp only [h_step_17415, ↓reduceIte] at h1
        have := h_step_51787 h1
        right; linarith
      · simp only [h_step_17415, ↓reduceIte] at h1
        rcases h3 (hp3 h_step_17415) with h4 | h4
        · exact Or.inl (h4.trans aux_sym_7299)
        · have := h_step_24288 h1
          right; linarith
  by_cases aux_sym_2075 : p ∣ Nat.card G
  · rcases aux_sym_812 p G aux_sym_2075 with ⟨v, aux_sym_10642, aux_sym_6589⟩ | aux_sym_9614
    · obtain ⟨h_step_7433, hTs⟩ := eq_of_weierstrass_matrix_lem_3 W p e he G hG v aux_sym_10642 aux_sym_6589
      have hE : ∀ k, k = 2 ∨ k = 3 → ht (aux_sym_4971 W) ≤ log p ^ 3 ∨
          weierstrassNumberFieldFinrankDef_26 W p k ≤ ((({e v} : Finset (auxDef_4766 W)).card : ℕ) : ℝ) *
            (ht (aux_sym_4971 W) / 5000 + log p ^ 3) := fun k hk =>
        aux_sym_4910 h_step_39657 h_step_35866 hIn W p k {e v} hΔ h_step_8279 h_step_46974 hp h_step_14040 hk (by simp [h_step_7433])
          (fun τ _ _ => ⟨e v, by simp, hTs τ⟩)
      rcases hE 2 (Or.inl rfl) with h2 | h2
      · exact Or.inl (h2.trans aux_sym_7299)
      rcases hE 3 (Or.inr rfl) with h3 | h3
      · exact Or.inl (h3.trans aux_sym_7299)
      simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h2 h3
      right; linarith
    · exfalso
      apply h_step_34892
      refine ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hG' _ (aux_sym_9614 g)
      exact ⟨σ, fun v => by simpa using hσ v⟩
  · rcases h_step_41247 p G aux_sym_8215 aux_sym_2075 with ⟨J, hJt, h_step_27322, aux_sym_5952⟩ | ⟨hidx, -⟩
    · by_cases aux_sym_2720 : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := aux_sym_2720
        obtain ⟨T, h_step_7433, aux_sym_9572, h_step_18917, aux_sym_9278⟩ := alg_hom_eq_zero_of_weierstrass_matrix_lem W p aux_sym_8215 e he G hG J hJt h_step_27322 aux_sym_5952 a ha
        refine theta (hTS F W p T hΔ hp h_step_14040 (by omega) h_step_7433 aux_sym_9572 h_step_18917) fun _ => ?_
        rcases aux_sym_4910 h_step_39657 h_step_35866 hIn W p 3 {T 0} hΔ h_step_8279 h_step_46974 hp h_step_14040 (Or.inr rfl)
          (by simp [h_step_7433]) (fun τ h3 _ => ⟨T 0, by simp, aux_sym_9278 τ h3⟩) with h4 | h4
        · exact Or.inl h4
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h4
          right; linarith
      · push Not at aux_sym_2720
        rcases h_step_44574 F W p hΔ hp h_step_14040 (by omega) (aux_sym_7244 W p e he G hG J hJt aux_sym_5952 aux_sym_2720)
          with h1 | h1
        · exact Or.inl h1
        · have e1 : (23 / 24 + 1 / (p : ℝ)) * ht (aux_sym_4971 W) =
              23 / 24 * ht (aux_sym_4971 W) + 1 / p * ht (aux_sym_4971 W) := by ring
          right; linarith
    · exfalso
      have h_step_14821 : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ≤ 60 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
        omega
      obtain ⟨K, h_step_30404, h_step_12190, hKs⟩ := galois_intermediate_field_eq_zero_of_weierstrass_lem h_step_39657 W p hΔ (by omega) e he r hr h_step_14821
      have h_step_44895 : 20 ≤ p := by
        have : (20 : ℝ) ≤ p := by linarith
        exact_mod_cast this
      have h_step_48447 := hSc F W p K hΔ hp h_step_44895 h_step_30404 hKs
      have hK : 12 * finrank F K * finrank ℚ F ≤ 12 * 60 * finrank ℚ F :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h_step_12190)
      omega

end AuxNs3019
