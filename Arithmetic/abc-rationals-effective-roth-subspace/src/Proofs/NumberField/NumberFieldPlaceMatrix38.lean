import Proofs.NumberField.NumberFieldPlaceMatrixIff5
import Proofs.NumberField.NumberFieldPlaceMatrixLe51
import Proofs.NumberField.NumberFieldPlaceIdealLt3
import Proofs.General.AuxLemmas1315
section

noncomputable section

namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix AuxNs5888

theorem aux_lem_7752 {C₃ : ℕ → ℕ → ℕ → ℕ} (h₃ : numberFieldPlaceFinrankDef_75 C₃) : numberFieldPlaceFinrankDef_18 (aux_decl_465
    C₃) := by
  classical
  intro n R d K _ _ hd L h₁ hL hh₁ T h_step_14247 aux_sym_5389 hF a b x lam aux_sym_2099 k hk aux_sym_6640 aux_sym_3898
  by_contra aux_sym_8036
  set ω := aux_sym_245 (auxDef_3289 x k hk.le) with h_step_8456
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_step_47152
  set I₀ := auxDef_10043 n k hk.le with hI₀
  have aux_sym_6653 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨aux_sym_6910, hmono⟩ := aux_lem_5927.2.2.2.2.2.2.2 K n R L T h_step_14247 aux_sym_5389 hF a b x lam aux_sym_2099
  have h_step_47409 : 0 ≤ Real.log |(discr K : ℝ)| := (aux_lem_5927.2.2.2.2.2.2.1 K n R L T).1
  have h_step_17582 : ∀ j i, IsIntegral ℤ (x j i) := fun j i => (aux_sym_2099.2 j).1.1 i
  have h_step_18010 : ∀ r l, IsIntegral ℤ (L r l) := fun r l => (hL r l).1
  have he1 : 1 ≤ Real.exp h₁ := Real.one_le_exp hh₁
  set S : Subring K := (integralClosure ℤ K).toSubring with hS
  have h_step_38964 : ∀ z : K, z ∈ S ↔ IsIntegral ℤ z := fun z => by
    rw [hS, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  have h_step_46789 : X.det ≠ 0 := by
    have hu : IsUnit X := (Matrix.linearIndependent_cols_iff_isUnit (A := X)).mp aux_sym_2099.1
    exact ((Matrix.isUnit_iff_isUnit_det X).mp hu).ne_zero
  have h_step_32790 : matrixDetDef_40 k X *ᵥ Pi.single I₀ 1 = ω := by
    rw [hI₀, ← aux_lem_27557 hk.le, ← (aux_lem_7943 K n k X X).2.2, h_step_8456]
    congr 1
    funext b i
    rw [Matrix.mulVec_single_one]
    rfl
  have h_step_2164 : ω ≠ 0 := by
    intro h
    have h2 := congrFun (eq_zero_of_matrix_det_lem_11 h_step_46789 (h_step_32790.trans h)) I₀
    simp at h2
  have h_step_10109 : ω ∈ submoduleDef_34 L ω := aux_iff_lem_358.mpr fun J aux_sym_5952 => aux_sym_5952
  obtain ⟨ω₁, h_step_16624, hω₁⟩ : ∃ ω₁ ∈ submoduleDef_34 L ω, ω₁ ∉ Submodule.span K {ω} := by
    by_contra h
    push_neg at h
    exact aux_sym_8036 (le_antisymm h (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h_step_10109)))
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp h_step_2164
  let φ : ({g : Fin k → Fin R // auxDef_4515 L g ⬝ᵥ ω = 0} ⊕ Unit) → Fin (n.choose k) → K :=
    Sum.elim (fun g => auxDef_4515 L g.1) (fun _ => Pi.single c₀ 1)
  have h_step_26873 : Submodule.span K (Set.range φ) ≠ ⊤ := by
    intro htop
    set ω₂ := ω₁ - (ω₁ c₀ / ω c₀) • ω with hω₂
    have h_step_20752 : ω₂ ∈ submoduleDef_34 L ω := Submodule.sub_mem _ h_step_16624 (Submodule.smul_mem _ _ h_step_10109)
    have h_step_37913 : ω c₀ ≠ 0 := hc₀
    have h_step_31839 : ω₂ c₀ = 0 := by
      simp only [hω₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ h_step_37913, sub_self]
    have h_step_48592 : ω₂ ≠ 0 := by
      intro h0
      apply hω₁
      have : ω₁ = (ω₁ c₀ / ω c₀) • ω := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ω)
    have h_step_6597 : ∀ z ∈ Submodule.span K (Set.range φ), z ⬝ᵥ ω₂ = 0 := by
      intro z hz
      refine Submodule.span_induction (p := fun z _ => z ⬝ᵥ ω₂ = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        rcases j with ⟨g, hg⟩ | u
        · exact aux_iff_lem_358.mp h_step_20752 g hg
        · simp [φ, single_dotProduct, h_step_31839]
      · simp
      · intro p q _ _ hp hq
        rw [add_dotProduct, hp, hq, add_zero]
      · intro t p _ hp
        rw [smul_dotProduct, hp, smul_zero]
    apply h_step_48592
    funext l
    have := h_step_6597 (Pi.single l 1) (htop ▸ Submodule.mem_top)
    simpa [single_dotProduct] using this
  have h_step_53867 : ∀ (g : Fin k → Fin R) l, auxDef_4515 L g l ∈ S := fun g l =>
    det_mem_of_matrix_subring_lem S _ fun a b => (h_step_38964 _).mpr (h_step_18010 _ _)
  have h_step_28861 : ∀ j l, φ j l ∈ S := by
    intro j l
    rcases j with g | u
    · exact h_step_53867 g.1 l
    · by_cases h : l = c₀
      · subst h
        simp [φ, S.one_mem]
      · simp [φ, Pi.single_apply, h, S.zero_mem]
  have h_step_49777 : ∀ (w : InfinitePlace K) (g : Fin k → Fin R) l,
      w (auxDef_4515 L g l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w g l
    have := det_prod_le_of_matrix_lem (aux_lem_10947 w.1) (Matrix.of fun a b => L (g b) (aux_decl_1017 n k l a))
      (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (fun a b => by rw [mul_one]; exact (AuxNs5888.le_of_place_lem_76 w _).trans (hL _ _).2)
    exact this.trans (le_of_eq (by simp))
  have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k) (one_le_pow₀ he1)
  have hφw : ∀ (w : InfinitePlace K) j l, w.1 (φ j l) ≤ (k.factorial : ℝ) * Real.exp h₁ ^ k := by
    intro w j l
    rcases j with g | u
    · exact h_step_49777 w g.1 l
    · by_cases h : l = c₀
      · subst h
        simpa [φ] using hc1
      · simp only [φ, Sum.elim_inr, Pi.single_apply, h, if_false, map_zero]
        linarith
  obtain ⟨y, hy0, h_step_42075, hyS, hyv⟩ := subring_ne_zero_of_submodule_lem (Nat.choose_pos hk.le) φ h_step_26873
  have h_step_40408 : ∀ g : Fin k → Fin R, auxDef_4515 L g ⬝ᵥ ω = 0 → auxDef_4515 L g ⬝ᵥ y = 0 :=
    fun g hg => h_step_42075 (Sum.inl ⟨g, hg⟩)
  have hyc : y c₀ = 0 := by simpa [φ, single_dotProduct] using h_step_42075 (Sum.inr ())
  have h_step_6147 : ∀ l, IsIntegral ℤ (y l) := fun l => (h_step_38964 _).mp (hyS S h_step_28861 l)
  set aux_sym_5701 : ℝ := ((n.choose k - 1).factorial : ℝ) *
    ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1) with h_step_14542
  have h_step_3537 : 0 ≤ aux_sym_5701 := by positivity
  have hyw : ∀ (w : InfinitePlace K) l, w (y l) ≤ aux_sym_5701 := fun w l =>
    hyv w.1 _ (aux_lem_10947 w.1) _ hc1 (hφw w) l
  haveI : Nonempty (Fin (n.choose k)) := ⟨I₀⟩
  set δ := matrixDetDef_40 k (adjugate X) *ᵥ y with h_step_52427
  obtain ⟨I, h_step_29400, h_step_26819⟩ : ∃ I, I ≠ I₀ ∧ δ I ≠ 0 := by
    by_contra h
    push_neg at h
    have h_step_47924 : δ = δ I₀ • Pi.single I₀ 1 := by
      funext I
      by_cases hI : I = I₀
      · subst hI
        simp
      · simp [h I hI, Pi.single_eq_of_ne hI]
    have h_step_9984 : X.det ^ k • y = δ I₀ • ω := by
      have h1 : matrixDetDef_40 k X *ᵥ δ = X.det ^ k • y := by
        have h_step_27643 := matrix_det_eq_lem_85 k X
        calc matrixDetDef_40 k X *ᵥ δ = (matrixDetDef_40 k X * matrixDetDef_40 k (adjugate X)) *ᵥ y := by
              rw [h_step_52427, Matrix.mulVec_mulVec]
          _ = X.det ^ k • y := by rw [h_step_27643, Matrix.smul_mulVec, Matrix.one_mulVec]
      calc X.det ^ k • y = matrixDetDef_40 k X *ᵥ δ := h1.symm
        _ = matrixDetDef_40 k X *ᵥ (δ I₀ • Pi.single I₀ 1) := congrArg _ h_step_47924
        _ = δ I₀ • ω := by rw [Matrix.mulVec_smul, h_step_32790]
    have h2 := congrFun h_step_9984 c₀
    simp only [Pi.smul_apply, smul_eq_mul, hyc, mul_zero] at h2
    have hz : δ I₀ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hc₀
    rw [hz, zero_smul] at h_step_9984
    exact hy0 ((smul_eq_zero.mp h_step_9984).resolve_left (pow_ne_zero _ h_step_46789))
  have hadj : ∀ i j, adjugate X i j ∈ S := by
    intro i j
    rw [adjugate_apply]
    refine det_mem_of_matrix_subring_lem S _ fun r c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hr
    · by_cases hc : c = i
      · subst hc
        simp [S.one_mem]
      · simp [Pi.single_apply, hc, S.zero_mem]
    · exact (h_step_38964 _).mpr (h_step_17582 c r)
  have h_step_47445 : IsIntegral ℤ (δ I) := by
    rw [← h_step_38964, h_step_52427]
    simp only [Matrix.mulVec, dotProduct]
    exact S.sum_mem fun J _ => S.mul_mem (det_mem_of_matrix_subring_lem S _ fun a b => hadj _ _) (hyS S h_step_28861 J)
  have h_step_43440 : ∀ l, IsIntegral ℤ (ω l) := fun l =>
    (h_step_38964 _).mp (det_mem_of_matrix_subring_lem S _ fun a b => (h_step_38964 _).mpr (h_step_17582 _ _))
  have h_step_3785 : ∀ w : InfinitePlace K, (Matrix.of fun i j => L (h_step_14247 w i) j).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_step_14247 w i) j)).mp (hF.1 w))).ne_zero
  have h_step_46286 : ∀ v ∈ T, (Matrix.of fun i j => L (aux_sym_5389 v i) j).det ≠ 0 := fun v aux_sym_6589 =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (aux_sym_5389 v i) j)).mp (hF.2 v aux_sym_6589))).ne_zero
  have h_step_208 : ∀ v : FinitePlace K, 0 < placeIdealDef_2 v := fun v => by
    unfold placeIdealDef_2
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot)
  have h_step_4985 : ∀ (w : InfinitePlace K) i j,
      w (((Matrix.of fun i j => L (h_step_14247 w i) j) *ᵥ x j) i) ≤ Real.exp (b w i) * lam j := by
    intro w i j
    have h1 : Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_step_14247 w i) j) *ᵥ x j) i) ≤ lam j := by
      rw [(aux_sym_2099.2 j).2.1]
      exact le_ciSup_of_le (Finite.bddAbove_range (fun w' : InfinitePlace K => ⨆ i' : Fin n,
          Real.exp (-b w' i') * w' (((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w' *ᵥ x j) i'))) w
        (le_ciSup (f := fun i' : Fin n =>
          Real.exp (-b w i') * w (((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w *ᵥ x j) i'))
          (Finite.bddAbove_range _) i)
    calc _ = Real.exp (b w i) *
          (Real.exp (-b w i) * w (((Matrix.of fun i j => L (h_step_14247 w i) j) *ᵥ x j) i)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  have h_step_22868 : ∀ v ∈ T, ∀ i j,
      v (((Matrix.of fun i j => L (aux_sym_5389 v i) j) *ᵥ x j) i) ≤ placeIdealDef_2 v ^ (-(a v i : ℤ)) * 1 := by
    intro v aux_sym_6589 i j
    rw [mul_one]
    exact (aux_sym_2099.2 j).1.2 v aux_sym_6589 i
  have hinf := fun w : InfinitePlace K => matrix_det_ne_zero_lem_3 (aux_lem_10947 w.1)
    (fun m => Nat.cast_nonneg m) L (h_step_14247 w) (h_step_3785 w) x (fun i => Real.exp (b w i)) lam
    (fun i => Real.exp_pos _) aux_sym_6910 (h_step_4985 w) (Real.exp_pos h₁).le
    (fun r l => (AuxNs5888.le_of_place_lem_76 w _).trans (hL r l).2) hk.le h_step_2164 y h_step_40408 I
  choose h_step_222 h_step_46120 h_step_34225 using hinf
  have hfin := fun (v : FinitePlace K) (aux_sym_6589 : v ∈ T) => matrix_det_ne_zero_lem_3
    (aux_lem_9263 v.1 (FinitePlace.add_le v)) (fun _ => zero_le_one) L (aux_sym_5389 v) (h_step_46286 v aux_sym_6589) x
    (fun i => placeIdealDef_2 v ^ (-(a v i : ℤ))) (fun _ => 1) (fun i => zpow_pos (h_step_208 v) _)
    (fun _ => one_pos) (h_step_22868 v aux_sym_6589) zero_le_one (fun r l => aux_sym_810 v (h_step_18010 r l))
    hk.le h_step_2164 y h_step_40408 I
  choose! aux_sym_10930 h_step_7512 h_step_19878 using hfin
  have hΛ : 0 < ∏ j, lam j := Finset.prod_pos fun j _ => aux_sym_6910 j
  set ρ := (∏ b : Fin k, lam (Fin.castLE hk.le b)) * (∏ b, lam (aux_decl_1017 n k I b))⁻¹ with hρ
  have h_step_22640 : 0 ≤ ρ := mul_nonneg (Finset.prod_nonneg fun b _ => (aux_sym_6910 _).le)
    (inv_nonneg.mpr (Finset.prod_nonneg fun b _ => (aux_sym_6910 _).le))
  have h_step_7190 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  set aux_sym_4159 : ℝ := (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
    Real.exp h₁ ^ k with h_step_29593
  have h_step_45901 : 0 < aux_sym_4159 := by rw [h_step_29593]; positivity
  have h_step_7213 : 0 < aux_sym_5701 := by rw [h_step_14542]; positivity
  have h_step_37359 : ∀ w : InfinitePlace K,
      w (Matrix.of fun i j => L (h_step_14247 w i) j).det ^ k * w (δ I) *
        w (auxDef_4515 L (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) ⬝ᵥ ω) ≤
      aux_sym_4159 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * aux_sym_5701 * ρ := fun w =>
    (h_step_34225 w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.iSup_le (fun l => hyw w l) h_step_3537) (mul_nonneg h_step_45901.le (pow_nonneg (mul_nonneg
        (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hΛ.le) _))) h_step_22640)
  have h_step_40344 : ∀ v ∈ T,
      v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det ^ k * v (δ I) *
        v (auxDef_4515 L (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) ⬝ᵥ ω) ≤
      (∏ i, placeIdealDef_2 v ^ (-(a v i : ℤ))) ^ k := by
    intro v aux_sym_6589
    have h_step_40752 : (⨆ l, v.1 (y l)) ≤ 1 :=
      Real.iSup_le (fun l => aux_sym_810 v (h_step_6147 l)) zero_le_one
    have hP0 : 0 ≤ (∏ i, placeIdealDef_2 v ^ (-(a v i : ℤ))) ^ k :=
      pow_nonneg (Finset.prod_nonneg fun i _ => (zpow_pos (h_step_208 v) _).le) _
    refine (h_step_19878 v aux_sym_6589).trans ?_
    calc _ = (∏ i, placeIdealDef_2 v ^ (-(a v i : ℤ))) ^ k * (⨆ l, v.1 (y l)) := by simp
      _ ≤ (∏ i, placeIdealDef_2 v ^ (-(a v i : ℤ))) ^ k * 1 := mul_le_mul_of_nonneg_left h_step_40752 hP0
      _ = _ := mul_one _
  have h_step_7688 := prod_le_of_place_finset_lem_2 (k := k) T
    (fun w => w (Matrix.of fun i j => L (h_step_14247 w i) j).det) (fun w => w (δ I))
    (fun w => w (auxDef_4515 L (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) ⬝ᵥ ω))
    (fun w => aux_sym_4159 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * aux_sym_5701 * ρ)
    (fun v => v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det) (fun v => v (δ I))
    (fun v => v (auxDef_4515 L (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) ⬝ᵥ ω))
    (fun v => (∏ i, placeIdealDef_2 v ^ (-(a v i : ℤ))) ^ k)
    (fun w => apply_nonneg w _) (fun w => apply_nonneg w _) (fun w => apply_nonneg w _)
    (fun v => apply_nonneg v _) (fun v => apply_nonneg v _) (fun v => apply_nonneg v _)
    h_step_37359 h_step_40344
  have hU : (∏ w : InfinitePlace K,
        (aux_sym_4159 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * aux_sym_5701 * ρ) ^ w.mult) *
      ∏ v ∈ T, (∏ i, placeIdealDef_2 v ^ (-(a v i : ℤ))) ^ k =
      aux_sym_4159 ^ d * aux_sym_5701 ^ d * ρ ^ d *
        ((∏ j, lam j) ^ d * Real.exp (placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b)) ^ k := by
    have hR1 : ∏ w : InfinitePlace K,
          (aux_sym_4159 * ((∏ i, Real.exp (b w i)) * ∏ j, lam j) ^ k * aux_sym_5701 * ρ) ^ w.mult =
        (aux_sym_4159 * aux_sym_5701 * ρ * (∏ j, lam j) ^ k) ^ d *
          (∏ w : InfinitePlace K, (∏ i, Real.exp (b w i)) ^ w.mult) ^ k := by
      rw [← Finset.prod_pow Finset.univ k
          (fun w : InfinitePlace K => (∏ i, Real.exp (b w i)) ^ w.mult),
        ← hd, ← InfinitePlace.sum_mult_eq,
        ← Finset.prod_pow_eq_pow_sum Finset.univ (fun w : InfinitePlace K => w.mult)
          (aux_sym_4159 * aux_sym_5701 * ρ * (∏ j, lam j) ^ k), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      ring
    rw [hR1, Finset.prod_pow, exp_prod_mem_of_place_lem]
    ring
  have hM := h₃ n R d K hd L h₁ hL hh₁ T h_step_14247 aux_sym_5389 hF a b x lam aux_sym_2099
  have h_step_23535 : (∏ j, lam j) ^ d * Real.exp (placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b) ≤
      Real.exp ((C₃ n R d : ℝ) * numberFieldLogDef_7 K h₁) := by
    rw [← Real.exp_log (pow_pos hΛ d), ← Real.exp_add, Real.log_pow]
    exact Real.exp_le_exp.mpr (abs_le.mp hM).2
  have hΔ : 1 ≤ (∏ w : InfinitePlace K, w (δ I) ^ w.mult) * ∏ v ∈ T, v (δ I) := by
    have h := finset_prod_le_of_place_lem_2 h_step_26819 h_step_47445 (house_nonneg (δ I))
      (fun w => AuxNs5888.le_of_place_lem_76 w _) Finset.univ T
    rwa [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  set AuxStruct245 : ℝ := (n.factorial : ℝ) * Real.exp h₁ ^ n with h_step_41877
  have h_step_41201 : 1 ≤ AuxStruct245 := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ he1)
  have h_step_6080 : ∀ γ : Fin n → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => h_step_14247 w = γ), (fun _ => (1 : ℝ)) w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => aux_sym_5389 v = γ), (fun _ => (1 : ℝ)) v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_step_14247 w = γ),
          w (Matrix.of fun i j => L (h_step_14247 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => aux_sym_5389 v = γ), v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det) *
        AuxStruct245 ^ d := by
    intro γ
    simp only [one_pow, Finset.prod_const_one, one_mul]
    have h_step_1915 : 0 ≤ (∏ w ∈ Finset.univ.filter (fun w => h_step_14247 w = γ),
          w (Matrix.of fun i j => L (h_step_14247 w i) j).det ^ w.mult) *
        ∏ v ∈ T.filter (fun v => aux_sym_5389 v = γ), v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det :=
      mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    by_cases aux_sym_8036 : (Finset.univ.filter fun w => h_step_14247 w = γ).Nonempty ∨
        (T.filter fun v => aux_sym_5389 v = γ).Nonempty
    · have hz : (Matrix.of fun i j => L (γ i) j).det ≠ 0 := by
        rcases aux_sym_8036 with ⟨w, hw⟩ | ⟨v, aux_sym_6589⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h_step_3785 w
        · rw [Finset.mem_filter] at aux_sym_6589
          rw [← aux_sym_6589.2]
          exact h_step_46286 v aux_sym_6589.1
      have hzi : IsIntegral ℤ (Matrix.of fun i j => L (γ i) j).det :=
        (h_step_38964 _).mp (det_mem_of_matrix_subring_lem S _ fun i j => (h_step_38964 _).mpr (h_step_18010 _ _))
      have hzw : ∀ w : InfinitePlace K, w (Matrix.of fun i j => L (γ i) j).det ≤ AuxStruct245 := fun w =>
        (det_prod_le_of_matrix_lem (aux_lem_10947 w.1) (Matrix.of fun i j => L (γ i) j)
          (fun _ => Real.exp h₁) (fun _ => 1) (fun _ => (Real.exp_pos _).le)
          (fun _ => zero_le_one)
          (fun i j => by
            rw [mul_one]; exact (AuxNs5888.le_of_place_lem_76 w _).trans (hL _ _).2)).trans
          (le_of_eq (by simp [h_step_41877]))
      have h1 := finset_prod_le_of_place_lem_2 hz hzi (by linarith) hzw
        (Finset.univ.filter fun w => h_step_14247 w = γ) (T.filter fun v => aux_sym_5389 v = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => h_step_14247 w = γ),
            w (Matrix.of fun i j => L (γ i) j).det ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => h_step_14247 w = γ),
            w (Matrix.of fun i j => L (h_step_14247 w i) j).det ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => aux_sym_5389 v = γ), v (Matrix.of fun i j => L (γ i) j).det =
          ∏ v ∈ T.filter (fun v => aux_sym_5389 v = γ), v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det :=
        Finset.prod_congr rfl fun v aux_sym_6589 => by rw [(Finset.mem_filter.mp aux_sym_6589).2]
      rw [e1, e2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((finrank_prod_le_of_place_lem_2 h_step_41201 _).trans_eq (by rw [hd])) h_step_1915)
    · rw [not_or] at aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty.mp aux_sym_8036.1, Finset.not_nonempty_iff_eq_empty.mp aux_sym_8036.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_pow₀ h_step_41201
  have h_step_11953 := card_prod_le_of_place_lem h_step_14247 T aux_sym_5389 (fun _ => (1 : ℝ))
    (fun w => w (Matrix.of fun i j => L (h_step_14247 w i) j).det) (fun _ => (1 : ℝ))
    (fun v => v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det) h_step_6080 (fun _ => zero_le_one)
    (fun _ => zero_le_one)
  simp only [one_pow, Finset.prod_const_one, one_mul] at h_step_11953
  set c₂ : ℝ := (n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) with hc₂
  have h_step_31176 : 1 ≤ c₂ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.choose_pos hk.le) hc1
  obtain ⟨h_step_28110, aux_sym_1792⟩ := aux_lem_5927.2.2.1 K _ ω h_step_2164
  have h_step_55943 : (d : ℝ) ≠ 0 := aux_sym_6653.ne'
  have h_step_40453 : Real.log (auxDef_2074 ω) = (d : ℝ) * aux_decl_372 ω := by
    rw [aux_decl_372, hd]
    field_simp
  have h_step_3600 : 1 ≤ auxDef_2074 ω := by
    have h0 : 0 ≤ Real.log (auxDef_2074 ω) := by rw [h_step_40453]; exact mul_nonneg aux_sym_6653.le aux_sym_1792
    exact (Real.log_nonneg_iff h_step_28110).mp h0
  have h_step_26013 : ∀ γ : Fin k → Fin R,
      (∏ w ∈ Finset.univ.filter (fun w => (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) = γ),
          placeISupDef_2 w ω ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) = γ), placeISupDef v ω ≤
      ((∏ w ∈ Finset.univ.filter (fun w => (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) = γ),
          w (auxDef_4515 L (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) ⬝ᵥ ω) ^ w.mult) *
        ∏ v ∈ T.filter (fun v => (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) = γ),
          v (auxDef_4515 L (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) ⬝ᵥ ω)) * (c₂ ^ d * auxDef_2074 ω) := by
    intro γ
    by_cases aux_sym_8036 : (Finset.univ.filter fun w => (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) =
        γ).Nonempty ∨
        (T.filter fun v => (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) = γ).Nonempty
    · have h_step_10538 : auxDef_4515 L γ ⬝ᵥ ω ≠ 0 := by
        rcases aux_sym_8036 with ⟨w, hw⟩ | ⟨v, aux_sym_6589⟩
        · rw [Finset.mem_filter] at hw
          rw [← hw.2]
          exact h_step_46120 w
        · rw [Finset.mem_filter] at aux_sym_6589
          rw [← aux_sym_6589.2]
          exact h_step_7512 v aux_sym_6589.1
      have h_step_52227 : ∀ w : InfinitePlace K, w (auxDef_4515 L γ ⬝ᵥ ω) ≤ c₂ * placeISupDef_2 w ω := by
        intro w
        have h := aux_lem_10947 w.1 (Fin (n.choose k)) (fun l => auxDef_4515 L γ l * ω l)
          ((k.factorial : ℝ) * Real.exp h₁ ^ k * placeISupDef_2 w ω)
          (mul_nonneg (by positivity) (AuxNs5888.le_of_place_lem_23 w ω)) (fun l => by
            rw [map_mul]
            exact mul_le_mul (h_step_49777 w γ l) (le_of_place_lem_47 w ω l) (apply_nonneg _ _) (by positivity))
        calc w (auxDef_4515 L γ ⬝ᵥ ω) = w.1 (∑ l, auxDef_4515 L γ l * ω l) := rfl
          _ ≤ _ := h
          _ = c₂ * placeISupDef_2 w ω := by rw [Fintype.card_fin, hc₂]; ring
      have h_step_53523 : ∀ v : FinitePlace K, v (auxDef_4515 L γ ⬝ᵥ ω) ≤ placeISupDef v ω := by
        intro v
        have h := aux_lem_9263 v.1 (FinitePlace.add_le v) (Fin (n.choose k))
          (fun l => auxDef_4515 L γ l * ω l) (placeISupDef v ω) (AuxNs5888.le_of_place_lem_122 v ω) (fun l => by
            rw [map_mul]
            calc v.1 (auxDef_4515 L γ l) * v.1 (ω l) ≤ 1 * placeISupDef v ω :=
                  mul_le_mul (aux_sym_810 v ((h_step_38964 _).mp (h_step_53867 γ l))) (le_of_place_lem_87 v ω l)
                    (apply_nonneg _ _) zero_le_one
              _ = placeISupDef v ω := one_mul _)
        calc v (auxDef_4515 L γ ⬝ᵥ ω) = v.1 (∑ l, auxDef_4515 L γ l * ω l) := rfl
          _ ≤ 1 * placeISupDef v ω := h
          _ = placeISupDef v ω := one_mul _
      have h1 := finset_prod_le_of_place_lem h_step_2164 h_step_10538 (by linarith) h_step_52227 h_step_53523
        (Finset.univ.filter fun w => (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) = γ)
        (T.filter fun v => (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) = γ)
      have e1 : ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) = γ),
            w (auxDef_4515 L γ ⬝ᵥ ω) ^ w.mult =
          ∏ w ∈ Finset.univ.filter (fun w => (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) = γ),
            w (auxDef_4515 L (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) ⬝ᵥ ω) ^ w.mult :=
        Finset.prod_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      have e2 : ∏ v ∈ T.filter (fun v => (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) = γ),
            v (auxDef_4515 L γ ⬝ᵥ ω) =
          ∏ v ∈ T.filter (fun v => (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) = γ),
            v (auxDef_4515 L (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) ⬝ᵥ ω) :=
        Finset.prod_congr rfl fun v aux_sym_6589 => by rw [(Finset.mem_filter.mp aux_sym_6589).2]
      rw [e1, e2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((finrank_prod_le_of_place_lem_2 h_step_31176 _).trans_eq (by rw [hd])) h_step_28110.le) ?_)
      exact mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
        (Finset.prod_nonneg fun v _ => apply_nonneg v _)
    · rw [not_or] at aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty.mp aux_sym_8036.1, Finset.not_nonempty_iff_eq_empty.mp aux_sym_8036.2]
      simp only [Finset.prod_empty, one_mul]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_31176) h_step_3600
  have h_step_37434 := card_prod_le_of_place_lem (fun w => fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) T
    (fun v => fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) (fun w => placeISupDef_2 w ω)
    (fun w => w (auxDef_4515 L (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) ⬝ᵥ ω)) (fun v => placeISupDef v ω)
    (fun v => v (auxDef_4515 L (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) ⬝ᵥ ω)) h_step_26013
    (fun w => AuxNs5888.le_of_place_lem_23 w ω) (fun v => AuxNs5888.le_of_place_lem_122 v ω)
  have h_step_20342 := prod_le_of_place_finset_lem h_step_2164 h_step_43440 T
  have h_step_25155 : 0 < lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩ := div_pos (aux_sym_6910 _) (aux_sym_6910 _)
  have h_step_40544 : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) ≤ 1 := by
    have h_step_50880 : 0 < ∏ b, lam (aux_decl_1017 n k I b) := Finset.prod_pos fun b _ => aux_sym_6910 _
    have hl := aux_sym_6910 ⟨k - 1, by omega⟩
    have h := prod_le_lem_35 aux_sym_6910 hmono hk aux_sym_6640 h_step_29400
    have e : ρ * (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) =
        ((∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) /
          ((∏ b, lam (aux_decl_1017 n k I b)) * lam ⟨k - 1, by omega⟩) := by
      rw [hρ]
      field_simp
    rw [e]
    exact (div_le_one (mul_pos h_step_50880 hl)).mpr h
  have h_step_23845 : 0 ≤ (∏ w : InfinitePlace K,
        w (auxDef_4515 L (fun a => h_step_14247 w (aux_decl_1017 n k (h_step_222 w) a)) ⬝ᵥ ω) ^ w.mult) *
      ∏ v ∈ T, v (auxDef_4515 L (fun a => aux_sym_5389 v (aux_decl_1017 n k (aux_sym_10930 v) a)) ⬝ᵥ ω) :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have hD0 : 0 ≤ (∏ w : InfinitePlace K, w (Matrix.of fun i j => L (h_step_14247 w i) j).det ^ w.mult) *
      ∏ v ∈ T, v (Matrix.of fun i j => L (aux_sym_5389 v i) j).det :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (Finset.prod_nonneg fun v _ => apply_nonneg v _)
  have h_step_6872 : 0 ≤ (∏ j, lam j) ^ d * Real.exp (placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b) := by positivity
  have aux_sym_5417 := log_le_lem_102 h_step_28110 h_step_25155 h_step_45901 h_step_7213 h_step_22640 h_step_6872 (Real.exp_pos _)
    (by linarith : (0 : ℝ) < c₂) (by linarith : (0 : ℝ) < AuxStruct245) h_step_23845 hD0 h_step_20342 h_step_37434 hΔ h_step_11953
    (h_step_7688.trans_eq hU) h_step_23535 h_step_40544
  rw [Real.log_exp] at aux_sym_5417
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at aux_sym_5417
  have hR1 : 1 ≤ R := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      exact (h_step_14247 w ⟨0, by omega⟩).elim0
    · exact h0
  have hconst := exp_log_le_lem_25 hk.le hR1 hh₁
  rw [← h_step_29593, ← h_step_14542, ← hc₂, ← h_step_41877] at hconst
  have hs : 1 + h₁ ≤ numberFieldLogDef_7 K h₁ := by unfold numberFieldLogDef_7; linarith
  have h_step_17208 : (0 : ℝ) ≤ 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := by positivity
  have aux_sym_918 := mul_le_mul_of_nonneg_left hconst aux_sym_6653.le
  have aux_sym_3199 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs h_step_17208) aux_sym_6653.le
  have h_step_52766 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR1) hk.le
  have aux_sym_7320 := mul_le_mul_of_nonneg_right h_step_52766 (mul_nonneg aux_sym_6653.le aux_sym_1792)
  have h_step_12541 : 0 ≤ (C₃ n R d : ℝ) * numberFieldLogDef_7 K h₁ :=
    mul_nonneg (Nat.cast_nonneg _) (by unfold numberFieldLogDef_7; linarith)
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    have : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
    exact_mod_cast this
  have aux_sym_5302 : (k : ℝ) ≤ d * n := by
    have aux_sym_11025 : (k : ℝ) ≤ n := by exact_mod_cast hk.le
    calc (k : ℝ) ≤ n := aux_sym_11025
      _ = 1 * n := (one_mul _).symm
      _ ≤ d * n := mul_le_mul_of_nonneg_right aux_sym_1538 (Nat.cast_nonneg n)
  have aux_sym_2948 := mul_le_mul_of_nonneg_right aux_sym_5302 h_step_12541
  have h_step_24109 := aux_sym_3898
  push_cast [aux_decl_465] at h_step_24109
  have aux_sym_2651 := mul_lt_mul_of_pos_left h_step_24109 aux_sym_6653
  have aux_sym_9809 := mul_nonneg aux_sym_6653.le aux_sym_1792
  rw [h_step_40453] at aux_sym_5417
  linarith [aux_sym_5417, aux_sym_918, aux_sym_3199, aux_sym_7320, aux_sym_2948, aux_sym_2651, aux_sym_9809]

end aux_sym_4781.AuxNs4098
