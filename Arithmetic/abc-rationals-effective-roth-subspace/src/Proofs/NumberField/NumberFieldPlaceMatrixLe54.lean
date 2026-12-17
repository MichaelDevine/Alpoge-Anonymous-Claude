import Proofs.Matrix.MatrixDetFinrank12
section

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs5888
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem le_of_place_lem_23 (w : InfinitePlace K) (x : Fin n → K) : 0 ≤ placeISupDef_2 w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

theorem le_of_place_lem_122 (v : FinitePlace K) (x : Fin n → K) : 0 ≤ placeISupDef v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
theorem le_of_place_lem_47 (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) : w (x i) ≤ placeISupDef_2 w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

theorem le_of_place_lem_87 (v : FinitePlace K) (x : Fin n → K) (i : Fin n) : v (x i) ≤ placeISupDef v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

theorem place_lem_10 {x : Fin n → K} (hx : x ≠ 0) :
    (Function.mulSupport fun v : FinitePlace K => placeISupDef v x).Finite := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v aux_sym_6589
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Function.mem_mulSupport, not_exists,
    not_not] at h
  apply aux_sym_6589
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one) ((h i₀ hi₀).symm.le.trans
    (le_of_place_lem_87 v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

theorem aux_sym_810 (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : v (a : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal a
  exact ha

theorem le_of_place_lem_76 (w : InfinitePlace K) (x : K) : w x ≤ house x :=
  (InfinitePlace.norm_embedding_eq w x).symm.le.trans (norm_embedding_le_house x w.embedding)

theorem le_of_place_lem_38 (v : FinitePlace K) {x : Fin n → K} (hx : ∀ i, IsIntegral ℤ (x i)) :
    placeISupDef v x ≤ 1 :=
  Real.iSup_le (fun i => aux_sym_810 v (hx i)) zero_le_one

theorem finrank_prod_le_of_place_lem_2 {c : ℝ} (hc : 1 ≤ c) (s : Finset (InfinitePlace K)) :
    ∏ w ∈ s, c ^ w.mult ≤ c ^ Module.finrank ℚ K := by
  rw [Finset.prod_pow_eq_pow_sum, ← InfinitePlace.sum_mult_eq]
  exact pow_le_pow_right₀ hc (Finset.sum_le_sum_of_subset (Finset.subset_univ s))

theorem place_finset_eq_lem_2 {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    (B : Finset (FinitePlace K)) :
    ∃ F : Finset (FinitePlace K), B ⊆ F ∧ (∏ᶠ v : FinitePlace K, v y) = ∏ v ∈ F, v y ∧
      (∏ᶠ v : FinitePlace K, placeISupDef v x) = ∏ v ∈ F, placeISupDef v x := by
  classical
  have h1 : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have h2 := place_lem_10 hx
  refine ⟨B ∪ h1.toFinset ∪ h2.toFinset, fun v aux_sym_6589 => by simp [aux_sym_6589], ?_, ?_⟩
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v aux_sym_6589 => by simp [aux_sym_6589]
  · exact finprod_eq_prod_of_mulSupport_subset _ fun v aux_sym_6589 => by simp [aux_sym_6589]

open Classical in
theorem finset_prod_le_of_place_lem {m : ℕ} {x : Fin m → K} (hx : x ≠ 0) {y : K} (hy : y ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w y ≤ c * placeISupDef_2 w x)
    (hfin : ∀ v : FinitePlace K, v y ≤ placeISupDef v x) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    (∏ w ∈ A, placeISupDef_2 w x ^ w.mult) * ∏ v ∈ B, placeISupDef v x ≤
      ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
        ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * auxDef_2074 x) := by
  classical
  obtain ⟨F, aux_sym_9408, h_step_16711, h_step_36299⟩ := place_finset_eq_lem_2 hx hy B
  have hP := prod_abs_eq_one hy
  rw [h_step_16711, ← Finset.prod_sdiff aux_sym_9408, ← Finset.prod_sdiff (Finset.subset_univ A)] at hP
  have hR : auxDef_2074 x = ((∏ w ∈ Finset.univ \ A, placeISupDef_2 w x ^ w.mult) * ∏ w ∈ A, placeISupDef_2 w x ^ w.mult) *
      ((∏ v ∈ F \ B, placeISupDef v x) * ∏ v ∈ B, placeISupDef v x) := by
    rw [auxDef_2074, h_step_36299, Finset.prod_sdiff aux_sym_9408, Finset.prod_sdiff (Finset.subset_univ A)]
  have aux_sym_2090 : ∏ w ∈ Finset.univ \ A, w y ^ w.mult ≤
      (∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, placeISupDef_2 w x ^ w.mult := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w y) _)
      fun w _ => by rw [← mul_pow]; exact pow_le_pow_left₀ (apply_nonneg w y) (hinf w) _
  have hb2 : ∏ v ∈ F \ B, v y ≤ ∏ v ∈ F \ B, placeISupDef v x :=
    Finset.prod_le_prod₀ (fun v _ => apply_nonneg v y) fun v _ => hfin v
  have hX1 : 0 ≤ (∏ w ∈ A, placeISupDef_2 w x ^ w.mult) * ∏ v ∈ B, placeISupDef v x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (le_of_place_lem_23 w x) _)
      (Finset.prod_nonneg fun v _ => le_of_place_lem_122 v x)
  have aux_sym_4153 : 0 ≤ ∏ w ∈ A, w y ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg (apply_nonneg w
      y) _
  have hb1 : 0 ≤ ∏ v ∈ B, v y := Finset.prod_nonneg fun v _ => apply_nonneg v y
  have aux_sym_514 : 0 ≤ ∏ w ∈ Finset.univ \ A, c ^ w.mult := Finset.prod_nonneg fun w _ => pow_nonneg hc _
  have hX2 : 0 ≤ ∏ w ∈ Finset.univ \ A, placeISupDef_2 w x ^ w.mult :=
    Finset.prod_nonneg fun w _ => pow_nonneg (le_of_place_lem_23 w x) _
  have h1 : (1 : ℝ) ≤ ((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
      ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, placeISupDef_2 w x ^ w.mult) *
        ∏ v ∈ F \ B, placeISupDef v x)) := by
    calc (1 : ℝ) = ((∏ w ∈ Finset.univ \ A, w y ^ w.mult) * ∏ w ∈ A, w y ^ w.mult) *
          ((∏ v ∈ F \ B, v y) * ∏ v ∈ B, v y) := hP.symm
      _ ≤ (((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ∏ w ∈ Finset.univ \ A, placeISupDef_2 w x ^ w.mult) *
            ∏ w ∈ A, w y ^ w.mult) * ((∏ v ∈ F \ B, placeISupDef v x) * ∏ v ∈ B, v y) :=
          mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_2090 aux_sym_4153) (mul_le_mul_of_nonneg_right hb2 hb1)
            (mul_nonneg (Finset.prod_nonneg fun v _ => apply_nonneg v y) hb1)
            (mul_nonneg (mul_nonneg aux_sym_514 hX2) aux_sym_4153)
      _ = _ := by ring
  calc (∏ w ∈ A, placeISupDef_2 w x ^ w.mult) * ∏ v ∈ B, placeISupDef v x
      = ((∏ w ∈ A, placeISupDef_2 w x ^ w.mult) * ∏ v ∈ B, placeISupDef v x) * 1 := (mul_one _).symm
    _ ≤ ((∏ w ∈ A, placeISupDef_2 w x ^ w.mult) * ∏ v ∈ B, placeISupDef v x) *
        (((∏ w ∈ A, w y ^ w.mult) * ∏ v ∈ B, v y) *
          ((∏ w ∈ Finset.univ \ A, c ^ w.mult) * ((∏ w ∈ Finset.univ \ A, placeISupDef_2 w x ^ w.mult) *
            ∏ v ∈ F \ B, placeISupDef v x))) := mul_le_mul_of_nonneg_left h1 hX1
    _ = _ := by rw [hR]; ring

omit [NumberField K] in
theorem eq_of_place_lem_46 (w : InfinitePlace K) : placeISupDef_2 w (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [placeISupDef_2]

theorem eq_of_place_lem_78 (v : FinitePlace K) : placeISupDef v (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [placeISupDef]

theorem aux_eq_lem_4148 : auxDef_2074 (fun _ : Fin 1 => (1 : K)) = 1 := by
  simp [auxDef_2074, eq_of_place_lem_46, eq_of_place_lem_78]

open Classical in
theorem finset_prod_le_of_place_lem_2 {z : K} (hz : z ≠ 0) (hzi : IsIntegral ℤ z) {c : ℝ}
    (hc : 0 ≤ c) (hinf : ∀ w : InfinitePlace K, w z ≤ c) (A : Finset (InfinitePlace K))
    (B : Finset (FinitePlace K)) :
    1 ≤ ((∏ w ∈ A, w z ^ w.mult) * ∏ v ∈ B, v z) * ∏ w ∈ Finset.univ \ A, c ^ w.mult := by
  have h := finset_prod_le_of_place_lem (x := fun _ : Fin 1 => (1 : K)) (fun h => one_ne_zero
      (congrFun h 0)) hz hc
    (fun w => by rw [eq_of_place_lem_46, mul_one]; exact hinf w)
    (fun v => by rw [eq_of_place_lem_78]; exact aux_sym_810 v hzi) A B
  simpa [eq_of_place_lem_46, eq_of_place_lem_78, aux_eq_lem_4148] using h

theorem prod_le_of_place_finset_lem {m : ℕ} {x : Fin m → K} (hx : x ≠ 0)
    (hxi : ∀ i, IsIntegral ℤ (x i)) (B : Finset (FinitePlace K)) :
    auxDef_2074 x ≤ (∏ w, placeISupDef_2 w x ^ w.mult) * ∏ v ∈ B, placeISupDef v x := by
  classical
  obtain ⟨F, aux_sym_9408, -, h_step_36299⟩ := place_finset_eq_lem_2 hx one_ne_zero B
  rw [auxDef_2074, h_step_36299, ← Finset.prod_sdiff aux_sym_9408]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun w _ => pow_nonneg (le_of_place_lem_23 w x) _)
  calc (∏ v ∈ F \ B, placeISupDef v x) * ∏ v ∈ B, placeISupDef v x ≤ 1 * ∏ v ∈ B, placeISupDef v x :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun v _ => le_of_place_lem_122 v x)
          fun v _ => le_of_place_lem_38 v hxi) (Finset.prod_nonneg fun v _ => le_of_place_lem_122 v x)
    _ = _ := one_mul _


omit [NumberField K] in
theorem matrix_det_ne_zero_lem_3 {R : ℕ} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (aux_sym_6589 : cardDef_77 v κ)
    (hκ : ∀ m, 0 ≤ κ m) (L : Fin R → Fin n → K) (f : Fin n → Fin R)
    (hB : (Matrix.of fun i j => L (f i) j).det ≠ 0) (x : Fin n → Fin n → K) (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hG : ∀ i j, v (((Matrix.of fun i j => L (f i) j) *ᵥ x j) i) ≤ α i * β j)
    {c : ℝ} (hc : 0 ≤ c) (hL : ∀ r l, v (L r l) ≤ c) {k : ℕ} (hk : k ≤ n)
    (hω : aux_sym_245 (auxDef_3289 x k hk) ≠ 0) (y : Fin (n.choose k) → K)
    (hy : ∀ J : Fin k → Fin R, auxDef_4515 L J ⬝ᵥ aux_sym_245 (auxDef_3289 x k hk) = 0 →
      auxDef_4515 L J ⬝ᵥ y = 0) (I : Fin (n.choose k)) :
    ∃ J : Fin (n.choose k),
      auxDef_4515 L (fun a => f (aux_decl_1017 n k J a)) ⬝ᵥ aux_sym_245 (auxDef_3289 x k hk) ≠ 0 ∧
      v (Matrix.of fun i j => L (f i) j).det ^ k *
          v ((matrixDetDef_40 k (adjugate (Matrix.of fun i j => x j i)) *ᵥ y) I) *
          v (auxDef_4515 L (fun a => f (aux_decl_1017 n k J a)) ⬝ᵥ aux_sym_245 (auxDef_3289 x k hk)) ≤
        (κ (n.choose k) ^ 2 * κ k.factorial ^ 3 * κ n.factorial ^ k * c ^ k) *
          ((∏ i, α i) * ∏ j, β j) ^ k * (⨆ l, v (y l)) *
          ((∏ b : Fin k, β (Fin.castLE hk b)) * (∏ b, β (aux_decl_1017 n k I b))⁻¹) := by
  classical
  set B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (f i) j with h_step_18648
  set X : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x j i with h_step_47152
  set ω := aux_sym_245 (auxDef_3289 x k hk) with h_step_8456
  set Y := ⨆ l, v (y l) with h_step_47949
  have hY : 0 ≤ Y := Real.iSup_nonneg fun l => v.nonneg _
  have h_step_17675 : ∀ l, v (y l) ≤ Y := fun l => le_ciSup (Finite.bddAbove_range fun l => v (y l)) l
  have hBX : ∀ i j, v ((B * X) i j) ≤ α i * β j := by
    intro i j
    have : (B * X) i j = (B *ᵥ x j) i := by
      simp [h_step_18648, h_step_47152, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [this]
    exact hG i j
  have hθ : ∀ J, auxDef_4515 L (fun a => f (aux_decl_1017 n k J a)) ⬝ᵥ ω = (matrixDetDef_40 k B *ᵥ ω) J :=
    fun J => (matrix_lem_65 L f k ω J).symm
  have hPα : ∀ J : Fin (n.choose k), 0 < ∏ b, α (aux_decl_1017 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hα _
  have h_step_27423 : ∀ J : Fin (n.choose k), 0 < ∏ b, β (aux_decl_1017 n k J b) :=
    fun J => Finset.prod_pos fun b _ => hβ _
  have aux_sym_8036 : (Finset.univ.filter fun J : Fin (n.choose k) => (matrixDetDef_40 k B *ᵥ ω) J ≠
      0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hω (eq_zero_of_matrix_det_lem_11 hB
      (funext fun J => by simpa using h (Finset.mem_univ J)))
  obtain ⟨J₀, hJ₀, aux_sym_2099⟩ := Finset.exists_min_image _ (fun J => ∏ b, α (aux_decl_1017 n k J b)) aux_sym_8036
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₀ aux_sym_2099
  refine ⟨J₀, by rw [hθ]; exact hJ₀, ?_⟩
  have hz : ∀ J, v ((matrixDetDef_40 k B *ᵥ y) J) ≤ κ (n.choose k) * (κ k.factorial * c ^ k) * Y := by
    intro J
    rw [matrix_lem_65, dotProduct]
    have h := aux_sym_6589 (Fin (n.choose k))
      (fun I' => auxDef_4515 L (fun a => f (aux_decl_1017 n k J a)) I' * y I') ((κ k.factorial * c ^ k) * Y)
      (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg hc _)) hY) (fun I' => by
        rw [map_mul]
        refine mul_le_mul ?_ (h_step_17675 I') (v.nonneg _) (mul_nonneg (hκ _) (pow_nonneg hc _))
        have := det_prod_le_of_matrix_lem aux_sym_6589
          (Matrix.of fun a b => L (f (aux_decl_1017 n k J b)) (aux_decl_1017 n k I' a)) (fun _ => c) (fun _ => 1)
          (fun _ => hc) (fun _ => zero_le_one) (fun a b => by simpa using hL _ _)
        simpa [auxDef_4515, aux_sym_245] using this)
    simpa [Fintype.card_fin, mul_assoc] using h
  set E := κ n.factorial * ((∏ r, α r) * ∏ c, β c) with hE
  have h_step_4308 : 0 ≤ E := mul_nonneg (hκ _) (mul_nonneg (Finset.prod_nonneg fun r _ => (hα r).le)
    (Finset.prod_nonneg fun c _ => (hβ c).le))
  set aux_sym_8380 := (κ k.factorial * E ^ k * ((∏ a, β (aux_decl_1017 n k I a))⁻¹ * (∏ b, α (aux_decl_1017 n k J₀ b))⁻¹)) *
    (κ (n.choose k) * (κ k.factorial * c ^ k) * Y) with aux_sym_4786
  have h_step_19614 : 0 ≤ aux_sym_8380 :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_step_4308 _))
      (mul_nonneg (inv_nonneg.mpr (h_step_27423 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      (mul_nonneg (mul_nonneg (hκ _) (mul_nonneg (hκ _) (pow_nonneg hc _))) hY)
  have h_step_12338 : ∀ J, v (matrixDetDef_40 k (adjugate (B * X)) I J * (matrixDetDef_40 k B *ᵥ y) J) ≤ aux_sym_8380 := by
    intro J
    by_cases aux_sym_5952 : (matrixDetDef_40 k B *ᵥ ω) J = 0
    · have h0 : (matrixDetDef_40 k B *ᵥ y) J = 0 := by
        rw [matrix_lem_65]
        exact hy _ (by rw [hθ]; exact aux_sym_5952)
      rw [h0, mul_zero, map_zero]
      exact h_step_19614
    · rw [map_mul]
      refine mul_le_mul ?_ (hz J) (v.nonneg _)
        (mul_nonneg (mul_nonneg (hκ _) (pow_nonneg h_step_4308 _))
          (mul_nonneg (inv_nonneg.mpr (h_step_27423 I).le) (inv_nonneg.mpr (hPα J₀).le)))
      refine (matrix_prod_le_lem aux_sym_6589 hκ (B * X) α β hα hβ hBX k I J).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (h_step_27423 I).le)) (mul_nonneg (hκ _) (pow_nonneg h_step_4308 _))
      exact inv_anti₀ (hPα J₀) (aux_sym_2099 J aux_sym_5952)
  have hδ : B.det ^ k * (matrixDetDef_40 k (adjugate X) *ᵥ y) I =
      ∑ J, matrixDetDef_40 k (adjugate (B * X)) I J * (matrixDetDef_40 k B *ᵥ y) J := by
    have h := congrArg (fun M => (M *ᵥ y) I) (matrix_det_eq_lem_46 k B X)
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
    simp [Matrix.mulVec, dotProduct]
  have hsum : v (B.det ^ k * (matrixDetDef_40 k (adjugate X) *ᵥ y) I) ≤ κ (n.choose k) * aux_sym_8380 := by
    rw [hδ]
    simpa [Fintype.card_fin] using aux_sym_6589 (Fin (n.choose k)) _ aux_sym_8380 h_step_19614 h_step_12338
  have h_step_28844 : v ((matrixDetDef_40 k B *ᵥ ω) J₀) ≤
      κ k.factorial * ((∏ a, α (aux_decl_1017 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b)) := by
    rw [h_step_8456, ← (aux_lem_7943 K n k B B).2.2 (auxDef_3289 x k hk)]
    exact det_prod_le_of_matrix_lem aux_sym_6589 _ (fun a => α (aux_decl_1017 n k J₀ a)) (fun b => β (Fin.castLE hk b))
      (fun _ => (hα _).le) (fun _ => (hβ _).le) (fun a b => by simpa [auxDef_3289] using hG _ _)
  have h_step_32543 := (hPα J₀).ne'
  have h_step_45110 := (h_step_27423 I).ne'
  calc v B.det ^ k * v ((matrixDetDef_40 k (adjugate X) *ᵥ y) I) *
        v (auxDef_4515 L (fun a => f (aux_decl_1017 n k J₀ a)) ⬝ᵥ ω)
      = v (B.det ^ k * (matrixDetDef_40 k (adjugate X) *ᵥ y) I) * v ((matrixDetDef_40 k B *ᵥ ω) J₀) := by
        rw [hθ, map_mul, map_pow]
    _ ≤ (κ (n.choose k) * aux_sym_8380) *
        (κ k.factorial * ((∏ a, α (aux_decl_1017 n k J₀ a)) * ∏ b : Fin k, β (Fin.castLE hk b))) :=
        mul_le_mul hsum h_step_28844 (v.nonneg _) (mul_nonneg (hκ _) h_step_19614)
    _ = _ := by
        rw [aux_sym_4786, hE]
        field_simp
        ring

end aux_sym_4781.AuxNs4098.AuxNs5888
