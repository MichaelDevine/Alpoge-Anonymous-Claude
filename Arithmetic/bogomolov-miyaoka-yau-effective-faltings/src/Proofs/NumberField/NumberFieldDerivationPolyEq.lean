import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

namespace AuxNs6185

variable {K : Type} [Field K] [Algebra aux_sym_7787 K] [AuxNs699 aux_sym_7787 K]

omit [AuxNs699 aux_sym_7787 K] in
theorem aux_eq_lem_11932 (n : ℤ) (D : AuxNs84 aux_sym_7787 K) : (n • D).aux_sym_377 = n * D.aux_sym_377 := by
  unfold AuxNs84.aux_sym_377
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

omit [AuxNs699 aux_sym_7787 K] in
theorem aux_eq_zero_lem_787 (P : aux_sym_9762 aux_sym_7787 K) : P.aux_sym_61 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.localRingDef_6 0 = 0 := by
    unfold aux_sym_9762.localRingDef_6
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [aux_sym_9762.aux_sym_61, P.R.zero_mem, h0]

theorem aux_eq_zero_lem_691 (L : AuxNs2638) (P : aux_sym_9762 aux_sym_7787 K) : P.aux_sym_61 1 = 0 := by
  have := L.aux_sym_7194 aux_sym_7787 K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem aux_eq_lem_16617 (L : AuxNs2638) (P : aux_sym_9762 aux_sym_7787 K) (a : K) (ha : a ≠ 0) (i : ℕ) :
    P.aux_sym_61 (a ^ i) = i * P.aux_sym_61 a := by
  induction i with
  | zero => simp [aux_eq_zero_lem_691 L P]
  | succ i ih =>
    rw [pow_succ, L.aux_sym_7194 aux_sym_7787 K P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aux_ne_zero_lem_352 (L : AuxNs2638) (X : Frame aux_sym_7787 K) (P : aux_sym_9762 aux_sym_7787 K) (z : K)
    (hz : P.aux_sym_61 z = 1) : X.D z ≠ 0 := by
  intro h0
  have hc : ∀ c : aux_sym_7787, z ≠ algebraMap aux_sym_7787 K c := by
    intro c hc
    by_cases h : c = 0
    · rw [hc, h, map_zero, aux_eq_zero_lem_787] at hz
      exact absurd hz (by norm_num)
    · rw [hc, L.fld_124 aux_sym_7787 K P c h] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D, hD⟩ := L.aux_sym_4124 aux_sym_7787 K z hc
  have h1 := L.fld_949 aux_sym_7787 K D X.D z hD
  rw [h0, zero_smul] at h1
  have h2 : X.D X.x = 0 := by rw [h1]; exact Derivation.zero_apply _
  exact one_ne_zero (X.hD.symm.trans h2)

theorem aux_eq_lem_128 (L : AuxNs2638) (X Y : Frame aux_sym_7787 K) (u : K) :
    Y.D u = Y.D X.x * X.D u := by
  have h := L.fld_949 aux_sym_7787 K X.D Y.D X.x X.hD
  rw [DFunLike.congr_fun h u, Derivation.smul_apply, smul_eq_mul]

theorem aux_sym_4023 (L : AuxNs2638) (X Y : Frame aux_sym_7787 K) : Y.D X.x ≠ 0 := by
  intro h0
  have h := aux_eq_lem_128 L X Y Y.x
  rw [h0, zero_mul, Y.hD] at h
  exact one_ne_zero h

theorem aux_sym_8422 (L : AuxNs2638) (X Y : Frame aux_sym_7787 K) (P : aux_sym_9762 aux_sym_7787 K) :
    Y.K P = X.K P - P.aux_sym_61 (Y.D X.x) := by
  obtain ⟨z, hz⟩ := L.fld_1474 aux_sym_7787 K P
  rw [L.fld_1197 aux_sym_7787 K Y P z hz, L.fld_1197 aux_sym_7787 K X P z hz, aux_eq_lem_128 L X Y z,
    L.aux_sym_7194 aux_sym_7787 K P _ _ (aux_sym_4023 L X Y) (aux_ne_zero_lem_352 L X P z hz)]
  ring

theorem aux_iff_lem_444 (L : AuxNs2638) (X : Frame aux_sym_7787 K) (w : ℤ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : aux_sym_9762 aux_sym_7787 K, φ = 0 ∨ -(w * X.K P) ≤ P.aux_sym_61 φ := by
  show φ ∈ aux_sym_2217 aux_sym_7787 (w • X.K + 0) ↔ _
  rw [L.aux_sym_3971]
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, aux_sym_9762.aux_decl_218]

theorem aux_lem_26 (L : AuxNs2638) (X : Frame aux_sym_7787 K) (w i : ℕ) (φ : K) (h : φ ∈ X.R w 0) :
    φ ^ i ∈ X.R (w * i : ℕ) 0 := by
  rw [aux_iff_lem_444 L] at h ⊢
  intro P
  rcases i.eq_zero_or_pos with rfl | hi
  · right
    simp [aux_eq_zero_lem_691 L P]
  by_cases hφ : φ = 0
  · left
    rw [hφ]
    exact zero_pow hi.ne'
  rcases h P with h0 | h1
  · exact absurd h0 hφ
  right
  rw [aux_eq_lem_16617 L P φ hφ]
  push_cast
  have hi' : (0 : ℤ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi']

theorem aux_iff_lem_1671 (L : AuxNs2638) (X Y : Frame aux_sym_7787 K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0 := by
  rw [aux_iff_lem_444 L, aux_iff_lem_444 L]
  apply forall_congr'
  intro P
  have ht := aux_sym_4023 L X Y
  by_cases hφ : φ = 0
  · simp [hφ]
  have h1 : φ * Y.D X.x ^ w ≠ 0 := mul_ne_zero hφ (pow_ne_zero _ ht)
  rw [L.aux_sym_7194 aux_sym_7787 K P _ _ hφ (pow_ne_zero _ ht), aux_eq_lem_16617 L P _ ht, aux_sym_8422 L X Y P]
  simp only [hφ, h1, false_or]
  constructor <;> intro h <;> linarith

theorem aux_lem_22811 (L : AuxNs2638) (X Y : Frame aux_sym_7787 K) (w : ℕ) (A : Set K) (φ : K)
    (h : auxDef_7111 X A w φ) : auxDef_7111 Y A w (φ * Y.D X.x ^ w) := by
  obtain ⟨c, hc, u, rfl⟩ := h
  refine ⟨c, hc, u, ?_⟩
  rw [aux_eq_lem_128 L X Y u]
  ring

theorem submodule_lem_11 (L : AuxNs2638) (X Y : Frame aux_sym_7787 K) (w r : ℕ) (e : Fin r → K)
    (h : Submodule.span aux_sym_7787 (.range e) = X.R w 0) :
    Submodule.span aux_sym_7787 (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0 := by
  have hr : Set.range (fun j => e j * Y.D X.x ^ w) =
      (LinearMap.mulRight aux_sym_7787 (Y.D X.x ^ w)) '' Set.range e := by
    rw [← Set.range_comp]
    congr 1
  rw [hr, Submodule.span_image, h]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (aux_iff_lem_1671 L X Y w φ).1 hφ
  · intro hψ
    have ht := pow_ne_zero w (aux_sym_4023 L X Y)
    refine ⟨ψ / Y.D X.x ^ w, (aux_iff_lem_1671 L X Y w _).2 ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ ht]
    · rw [LinearMap.mulRight_apply, div_mul_cancel₀ _ ht]

theorem aux_sym_9768 (L : AuxNs2638) (X : Frame aux_sym_7787 K) (g w : ℕ) (hg : aux_sym_2928 aux_sym_7787 K = g)
    (g2 : 2 ≤ g) (aux_sym_2416 : 2 ≤ w) :
    finrank aux_sym_7787 (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
      Submodule.span aux_sym_7787 (.range e) = X.R w 0 → LinearIndependent aux_sym_7787 e := by
  have hw : (2 : ℤ) ≤ w := by exact_mod_cast aux_sym_2416
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast g2
  have aux_sym_8921 : ((w : ℤ) • X.K + 0).aux_sym_377 = w * (2 * (g : ℤ) - 2) := by
    rw [add_zero, aux_eq_lem_11932, L.fld_1093 aux_sym_7787 K X, hg]
  have hlt : 2 * (aux_sym_2928 aux_sym_7787 K : ℤ) - 2 < ((w : ℤ) • X.K + 0).aux_sym_377 := by
    rw [aux_sym_8921, hg]
    nlinarith
  have hfr := L.fld_1690 aux_sym_7787 K _ hlt
  rw [aux_sym_8921, hg] at hfr
  have hfin : finrank aux_sym_7787 (X.R w 0) = dim g w := by
    have : (finrank aux_sym_7787 (X.R w 0) : ℤ) = ((dim g w : ℕ) : ℤ) := by
      rw [show X.R (w : ℤ) 0 = aux_sym_2217 aux_sym_7787 ((w : ℤ) • X.K + 0) from rfl, hfr]
      simp only [dim]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * w by omega), Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    exact_mod_cast this
  refine ⟨hfin, fun e he => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, he, hfin]

end AuxNs6185

theorem AuxNs6185 : auxDef_11177 := by
  intro L K _ _ _ X
  refine ⟨fun g w hg g2 aux_sym_2416 => AuxNs6185.aux_sym_9768 L X g w hg g2 aux_sym_2416,
    fun w i φ hφ => AuxNs6185.aux_lem_26 L X w i φ hφ, fun Y => ?_⟩
  exact ⟨AuxNs6185.aux_sym_4023 L X Y, fun u => AuxNs6185.aux_eq_lem_128 L X Y u,
    fun w => ⟨fun φ => AuxNs6185.aux_iff_lem_1671 L X Y w φ,
      fun A φ h => AuxNs6185.aux_lem_22811 L X Y w A φ h,
      fun r e h => AuxNs6185.submodule_lem_11 L X Y w r e h⟩⟩

end aux_sym_5167.AuxNs6225.AuxNs9
