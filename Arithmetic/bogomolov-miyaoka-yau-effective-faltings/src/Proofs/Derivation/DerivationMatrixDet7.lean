module
public import Proofs.Derivation.DerivationMatrixDetDefs
public import Proofs.Derivation.DerivationMvpolyFinsetEq2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs2026
open Matrix Height aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479
open Fintype (card)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem aux_lem_25807 {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : AuxNs6593 x V U G) (hG : G' ≤ G) : AuxNs6593 x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩

namespace DerivationMatrixNs2

theorem sum_eq_lem_578 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [AuxStruct13.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]

theorem sum_eq_of_derivation_lem_32 {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this

theorem matrix_lin_indep_of_derivation_lem_2 (h_step_18731 : derivationMvpolyLogDef) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (DerivationMvpolyNs44.aux_eq_zero_lem_433 h_step_18731 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [sum_eq_of_derivation_lem_32, Derivation.smul_apply, Finset.sum_apply] using this

omit [Fintype ι] in
theorem aux_lem_26242 (h_step_18731 : derivationMvpolyLogDef) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.AuxNs1374 a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.aux_sym_8954 X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.aux_sym_8954 X L (w c (𝒢.T i))) :
    𝒢.aux_sym_6674 w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.aux_sym_6674 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((h_step_18731 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (DerivationMvpolyNs44.aux_lem_28120 h_step_18731 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(h_step_18731 ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [sum_eq_of_derivation_lem_32]
    simp [Derivation.smul_apply]
  simp only [Germ.aux_sym_6674, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact sum_eq_lem_578 _ _ _ (fun i => (hw c i).1) hDf

theorem matrix_det_of_derivation_lem_8 (h_step_18731 : derivationMvpolyLogDef) (h_step_14446 : sumDef_148) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.AuxNs1374 a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.aux_sym_311 X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := matrix_lin_indep_of_derivation_lem_2 h_step_18731 hw.1
  have hrank := (h_step_14446 ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)

theorem aux_le_lem_9992 {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)

theorem aux_le_lem_3886 {a L : ℕ} (hL : 0 < L) : L + aux_sym_4185 a 2 ≤ aux_sym_4185 a 9 * L := by
  have h_step_19903 : aux_sym_4185 a 9 = aux_sym_4185 a 2 * aux_sym_4185 a 7 := DerivationMvpolyNs44.aux_eq_lem_10379 a 2 7
  have h7 : 7 ≤ aux_sym_4185 a 7 := DerivationMvpolyNs44.aux_le_lem_9734 a 7
  have h2 : 1 ≤ aux_sym_4185 a 2 := DerivationMvpolyNs44.aux_le_lem_9288 a 2
  rw [h_step_19903]
  generalize aux_sym_4185 a 2 = c2 at h2 ⊢
  generalize aux_sym_4185 a 7 = aux_sym_6317 at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]

omit [Fintype ι] in
theorem matrix_lem_70 (h_step_52494 : matrixDetDef_27) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : AuxNs6593 x W U G) :
    AuxNs6593 x (Matrix.fromRows (matrixDef_95 ι) W) U G := by
  classical
  exact h_step_52494.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (matrixDef_95 ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, matrixDef_95]) (by simp) (by simp) h

end DerivationMatrixNs2

open DerivationMatrixNs2 in
theorem of_derivation_lem_226 (h_step_47514 : AuxNs207) (h_step_5078 : AuxNs2024) (h_step_52494 : matrixDetDef_27) (h_step_18731 : derivationMvpolyLogDef) (h_step_14446 : sumDef_148)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.aux_decl_607 a X L (aux_sym_4185 a 9 * L) J) (hF : 𝒢.submoduleLinIndepDef_5 a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.auxDef_13995 f v u G) : ¬ AuxNs6593 (𝒢.z.val ∘ f) (matrixDef_95 ι) (𝒢.aux_sym_6674 v f) (2 * J) := by
  classical
  intro h_step_9445
  obtain ⟨aux_sym_4697, h_step_35131, h_step_6052, -⟩ := hF
  obtain ⟨hs, h_step_4123, h_step_14704, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using h_step_6052.2
  have h_step_19803 := (h_step_18731 ℚ 𝒢 a X L).2.2.2.2.2.2 (aux_sym_4185 a 9 * L) J hD
  have hL' : L ≤ aux_sym_4185 a 9 * L := Nat.le_mul_of_pos_left L (DerivationMvpolyNs44.aux_lt_lem_312 a 9)
  have h_step_256 : 9 ≤ aux_sym_4185 a 9 := DerivationMvpolyNs44.aux_le_lem_9734 a 9
  have hL2 : 2 ≤ aux_sym_4185 a 9 * L := by nlinarith
  have h_step_34892 : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (aux_sym_4185 a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (aux_le_lem_9992 hL2)
    have h_step_42370 : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (aux_sym_4185 a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have aux_sym_5417 : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (aux_sym_4185 a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (aux_sym_4185 a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (aux_sym_4185 a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left aux_sym_5417.le hpos
      _ ≤ J := h_step_19803.1
  have aux_sym_5952 : 0 ≤ J := le_trans (by positivity) h_step_34892
  have hk : L + aux_sym_4185 a 2 ≤ aux_sym_4185 a 9 * L := aux_le_lem_3886 h_step_14704
  have h_step_2433 : 𝒢.AuxNs1374 a X L 2 := (h_step_19803.2 a L 0 hs h_step_4123 h_step_14704).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.aux_sym_311 X L fun c => Sum.elim v u (e c) := DerivationMvpolyNs44.aux_lem_24913 h_step_6052.1 e e.injective
  have hrows := aux_lem_26242 h_step_18731 (by omega) h_step_2433 (fun l => (aux_sym_4697.1.2 l).1) hw.2
  have hunit := matrix_det_of_derivation_lem_8 h_step_18731 h_step_14446 h_step_2433 hw
  set aux_sym_4774 := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with h_step_34140
  have h_step_11964 : LinearIndependent ℚ (𝒢.aux_sym_6674 (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at h_step_35131
    have h_step_45128 : Function.Injective aux_sym_4774.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact h_step_45128 (h_step_35131 h)
  have hsub : (Matrix.fromRows (𝒢.aux_sym_6674 v f) (𝒢.aux_sym_6674 u f)).submatrix e id =
      𝒢.aux_sym_6674 (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.aux_sym_6674, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (aux_sym_4697.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have h_step_39532 : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (matrixDef_95 ι) (𝒢.aux_sym_6674 v f)) (𝒢.aux_sym_6674 u f)).row := by
    convert h_step_11964.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.aux_sym_6674]
    · simp [σ, Germ.aux_sym_6674]
  have aux_sym_1264 := h_step_5078 ι Empty (Fin r) β (𝒢.z.val ∘ f) (matrixDef_95 ι) (𝒢.aux_sym_6674 v f) (𝒢.aux_sym_6674 u f) G (2 * J) hx h_step_39532
    (matrix_lem_70 h_step_52494 hQ) h_step_9445
  have h_step_34884 : 𝒢.AuxNs74 X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact DerivationMvpolyNs44.aux_lem_24913 (DerivationMvpolyNs44.aux_lem_28120 h_step_18731 𝒢 (by omega)) _ (Equiv.injective _)
  refine h_step_47514 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD aux_sym_4697 h_step_34884 (fun i => i.elim) h_step_35131 ?_
  refine h_step_52494.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (matrixDef_95 ι)
    (Matrix.fromRows (𝒢.aux_sym_6674 v f) (𝒢.aux_sym_6674 u f)) (matrixDef_95 ι) (𝒢.aux_sym_6674 𝒢.D f) 0 0 aux_sym_4774⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det aux_sym_4774 hunit).ne_zero aux_sym_1264
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have aux_sym_2075 : J / a ≤ J := div_le_self aux_sym_5952 (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

theorem aux_lem_25445 (hPL : aux_sym_66.AuxNs1230) (h_step_27164 : AuxNs4600) (aux_sym_9408 : auxDef_5383) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : AuxNs6547 x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (matrixDef_211 x V I).det ≠ 0 ∧ ∀ i, aux_sym_5179 w (((matrixDef_211 x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := aux_sym_9408 ℚ ι κ (aux_sym_66.aux_sym_195 w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : AuxNs3116 w 1 x ((matrixDef_211 x V I)⁻¹ i ᵥ* V) := by
    refine ((h_step_27164 ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball

theorem le_of_matrix_det_lem_7 (hFH : matrixDetExpDef_5) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (h_step_21305 : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : AuxNs6547 x V (Real.exp (-Λ)) θ) (hng : ¬ AuxNs6593 x (matrixDef_95 ι) V (2 * J)) (I : Fin r → ι)
    (hI : (matrixDef_211 x V I).det ≠ 0) : logHeight ((matrixDef_211 x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have aux_sym_5952 : 0 ≤ J := le_trans (by positivity) hr
  have hS' : AuxNs6547 x V (Real.exp (max 0 (-Λ))) θ := by
    intro w c hc
    have := hS w c hc
    cases w with
    | none => exact this.trans (Real.exp_le_exp.2 (le_max_right _ _))
    | some q => exact this
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le aux_sym_5952 (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith

end aux_sym_5167.V.AuxNs1303.AuxNs2026
