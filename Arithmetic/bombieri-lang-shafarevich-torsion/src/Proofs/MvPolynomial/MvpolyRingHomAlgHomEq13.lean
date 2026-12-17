module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Measure.MeasureDerivationMvpolyEq2
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

theorem AuxNs4691.alg_hom_aeval_eq_of_mvpoly_lem_8 (T : AuxNs4691 g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    aeval (fun l => aux_sym_2772 T (Sum.inl l)) F = algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 F) := by
  rw [AuxNs4691.alg_hom_eq_of_mvpoly_lem_21]
  have h : (aeval (fun l => aux_sym_2772 T (Sum.inl l)) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] auxDef_9557 g).toRingHom =
      (localizationRingHomDef_4 g).comp T.ρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := eq_intCast ((aeval (fun l => aux_sym_2772 T (Sum.inl l)) :
        MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] auxDef_9557 g).toRingHom.comp C) r
      have h2 := eq_intCast (((localizationRingHomDef_4 g).comp T.ρ).comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · simp [aux_sym_2772]
      rfl
  exact RingHom.congr_fun h F

theorem AuxNs4691.alg_hom_lem_73 (T : AuxNs4691 g M) (c : aux_sym_10374 g M) :
    algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (X (Sum.inl (T.aux_sym_7857.symm c)))) =
      algHomComplexDef_19 g (aux_sym_3115 M c) := by
  rw [AuxNs4691.alg_hom_eq_of_mvpoly_lem_21, T.alg_hom_fld_23, Equiv.apply_symm_apply, alg_hom_eq_lem_377]

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : aux_sym_9536 a y x) : aux_sym_9536 b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (aux_lem_31905 (Option τ) (Option τ) a b H H).1 hab hb, hz⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : aux_sym_9536 b y 0 :=
  ⟨X none, X_ne_zero _, (aux_lem_31905 (Option τ) (Option τ) 1 b (X none) (X none)).1 hb
    ((aux_lem_31905 (Option τ) (Option τ) 1 b (X none) (X none)).2.2.1 none), by simp⟩

open scoped Classical in
theorem mvpoly_alg_hom_le_lem_8 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : auxDef_3832 G) {s : ℕ} {T : AuxNs4691 g M}
    (hs : AuxNs2363 T s) (k : Fin T.r) (r : aux_sym_10374 g M) :
    ∃ (N' : ℕ) (U : aux_sym_10374 g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ), 0 < N' ∧ N' ≤ G^[2] s ∧
      (∀ c, aux_sym_388 (G^[2] s) (U c)) ∧
      (N' : auxDef_9557 g) * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) =
        ∑ c, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (U c)) *
          (if auxDef_4810 c r then algHomComplexDef_19 g (aux_sym_3115 M c) else 0) := by
  classical
  obtain ⟨τ, _, y, hy, aux_sym_9871⟩ := hs.sized
  have hs1 : s ≤ G s := (aux_sym_8606.aux_sym_117 hG s).le
  have aux_sym_4939 : 1 ≤ G s := by have := aux_sym_8606.aux_le_lem_2123 hG s; omega
  set w : (T.cone.θ ⊕ T.cone.η) → auxDef_9557 g := fun l => aux_sym_2772 T (Sum.inl l) with h_step_1823
  have h_step_32069 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
    have h := aux_sym_9871.2.1
    simp only [Fintype.card_sum] at h ⊢
    omega
  have h_step_7409 : card (aux_sym_10374 g M) ≤ s := by
    have h := aux_sym_9871.2.1
    have hc : card (aux_sym_10374 g M) = card T.cone.θ := (Fintype.card_congr T.aux_sym_7857).symm
    simp only [Fintype.card_sum] at h
    omega
  have hθ : ∀ c, algHomComplexDef_19 g (aux_sym_3115 M c) = w (Sum.inl (T.aux_sym_7857.symm c)) := fun c => by
    rw [← AuxNs4691.alg_hom_lem_73 T c, ← AuxNs4691.alg_hom_aeval_eq_of_mvpoly_lem_8, aeval_X]
  have hw : (AuxNs1828.mk (auxDef_9557 g) τ y hy).AuxStruct302 (G s) w :=
    ⟨aux_sym_9871.1.trans hs1, h_step_32069.trans hs1, fun l => aux_sym_10705 hs1 (aux_sym_9871.2.2 (Sum.inl l))⟩
  set v : aux_sym_10374 g M × Unit → auxDef_9557 g :=
    fun p => if auxDef_4810 p.1 r then algHomComplexDef_19 g (aux_sym_3115 M p.1) else 0 with h_step_50439
  have aux_sym_6589 : (AuxNs1828.mk (auxDef_9557 g) τ y hy).AuxStruct302 (G s) v := by
    refine ⟨aux_sym_9871.1.trans hs1, by rw [Fintype.card_prod, Fintype.card_unit, mul_one]; omega, fun p => ?_⟩
    rw [h_step_50439]
    dsimp only
    split_ifs
    · rw [hθ]
      exact aux_sym_10705 hs1 (aux_sym_9871.2.2 (Sum.inl _))
    · exact aux_lem_19447 _ aux_sym_4939
  set x : Unit → auxDef_9557 g := fun _ => algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k))
    with h_step_20676
  have hx : (AuxNs1828.mk (auxDef_9557 g) τ y hy).AuxStruct302 (G s) x := by
    refine ⟨aux_sym_9871.1.trans hs1, by simp only [Fintype.card_unit]; exact aux_sym_4939, fun _ => ?_⟩
    refine (hA.1.1.2.1 (AuxNs1828.mk (auxDef_9557 g) τ y hy) s (T.cone.θ ⊕ T.cone.η)).1 w _
      (fun l => aux_sym_9871.2.2 (Sum.inl l)) ⟨T.ch k, 1, hs.aux_sym_4531.2.2.1 k, ?_, by simp, ?_⟩
    · exact (aux_lem_31905 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) s s 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · rw [map_one, one_mul, h_step_1823, AuxNs4691.alg_hom_aeval_eq_of_mvpoly_lem_8]
  set t₀ : aux_sym_10374 g 2 := (fun j => ⟨(r.1 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun j => ⟨(r.2 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩) with ht₀
  have aux_sym_6778 : ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, auxDef_13019 σ → auxDef_4810 (σ t₀) r :=
    fun σ hσ j => ⟨(hσ t₀ j).1, (hσ t₀ j).2⟩
  obtain ⟨h_step_10489, h_step_3186, hρ⟩ := T.fld_132 k
  set R : (aux_sym_10374 g 2 → aux_sym_10374 g M) → auxDef_9557 g :=
    fun σ => ∏ t ∈ Finset.univ.erase t₀, algHomComplexDef_19 g (aux_sym_3115 M (σ t)) with h_step_42806
  set h_step_42480 : aux_sym_10374 g M → auxDef_9557 g :=
    fun c => ∑ σ, if σ t₀ = c then (h_step_10489 σ : auxDef_9557 g) * R σ else 0 with h_step_51676
  have h_step_33924 : ∀ c, algHomComplexDef_19 g (aux_sym_3115 M c) ∈ subalgebraDef_35 w := fun c => by
    rw [hθ]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hmem : ∀ c, h_step_42480 c ∈ subalgebraDef_35 w := fun c => by
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun t _ => h_step_33924 _)
    · exact Subalgebra.zero_mem _
  have h_step_38987 : x () = ∑ c, h_step_42480 c * v (c, ()) := by
    have h1 : x () = ∑ σ, (h_step_10489 σ : auxDef_9557 g) * ∏ t, algHomComplexDef_19 g (aux_sym_3115 M (σ t)) := by
      rw [h_step_20676]
      dsimp only
      rw [AuxNs4691.alg_hom_eq_of_mvpoly_lem_21]
      refine ((congrArg (localizationRingHomDef_4 g) hρ).trans
        (alg_hom_sum_lem_4 h_step_10489 fun σ => (prodDef_72 M σ).1)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, prodDef_72]
      simp [map_prod]
    rw [h1, h_step_51676]
    dsimp only
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h0 : h_step_10489 σ = 0
    · simp [h0]
    · rw [h_step_50439]
      dsimp only
      simp only [aux_sym_6778 σ (h_step_3186 σ h0), ↓reduceIte]
      rw [h_step_42806]
      dsimp only
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  obtain ⟨N', a, hpos, hle, aux_sym_7917, heq⟩ := hA.2.2.2.1 (AuxNs1828.mk (auxDef_9557 g) τ y hy) (G s)
    (T.cone.θ ⊕ T.cone.η) (aux_sym_10374 g M) Unit w v x hw aux_sym_6589 hx (by omega)
    ⟨fun c => ⟨h_step_42480 c, hmem c⟩, fun _ => h_step_38987⟩
  refine ⟨N', a, hpos, hle, aux_sym_7917, ?_⟩
  have h := heq ()
  rw [h_step_20676] at h
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h_step_1823, AuxNs4691.alg_hom_aeval_eq_of_mvpoly_lem_8]

end aux_sym_5167.aux_sym_6953.AuxNs5683
