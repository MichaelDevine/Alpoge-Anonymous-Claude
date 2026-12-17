module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs14
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs69
theorem aux_le_lem_464 {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e : ℕ} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

theorem aux_le_lem_107 {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (h_step_44099 : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have h_step_45916 : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have h_step_45884 : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ h_step_45916 h_step_45884 cF
  have h_step_44069 : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ h_step_44099 hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (h_step_44069 k) (pow_nonneg h_step_44099 _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := aux_le_lem_464 hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [h_step_44069 m]
theorem le_of_alg_hom_lem_75 {w : AuxNs1686 L} {c₂ cF : ℕ} {sc₂ : AuxStruct286} {g : aux_sym_6503} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c₂ cF sc₂ (logDef_70 g T) T σ p κ) (hβ : 1 ≤ g.β)
    (h_step_19692 : K.Γ = aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g T)) :
    2 ≤ aux_sym_1974 p ∧ 1 < auxDef_9944 g T ∧ 100 ≤ T ∧ (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g T) := by
  have hT : 100 ≤ T := K.fld_1559
  have hB : 100 ≤ g.β * T := by nlinarith
  have hle : (K.Γ : ℝ) ≤ (g.β * T) ^ 4 := K.fld_1053
  have aux_sym_1561 : (g.β * T) ^ 3 ≤ (K.Γ : ℝ) := K.fld_2857
  rw [h_step_19692] at hle aux_sym_1561
  have aux_sym_8842 : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < auxDef_9944 g T := by unfold auxDef_9944; linarith
  have aux_sym_7803 : (2 : ℝ) ≤ (aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g T) : ℝ) := by linarith
  have h_step_7246 : 2 ≤ aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g T) := by exact_mod_cast aux_sym_7803
  obtain ⟨k, hk⟩ := K.fld_1039
  rw [h_step_19692] at hk
  have hP2 : 2 ≤ aux_sym_1974 p := by
    by_contra h
    have h1 := Nat.pow_le_pow_left (show aux_sym_1974 p ≤ 1 by omega) k
    rw [one_pow, ← hk] at h1
    omega
  exact ⟨hP2, hx, hT, hle, by omega⟩
theorem eq_of_finset_lem_293 {κ : Type} {Ps : Finset (aux_sym_360 L)} (g : aux_sym_6503) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    finsetDef_61 (Ps := Ps) g T n q (finsetDef_309 p j α) = auxDef_6767 (aux_sym_1974 p.1) (auxDef_9944 g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [finsetDef_309, if_neg h0, finsetDef_61, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

theorem eq_of_finset_lem_27 {κ : Type} {Ps : Finset (aux_sym_360 L)} (g : aux_sym_6503) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) : finsetDef_61 (Ps := Ps) g T n q (finsetDef_309 p 0 α) = q α := by
  simp only [finsetDef_309, ↓reduceIte, finsetDef_61, Sum.elim_inl]

theorem of_alg_hom_finset_lem_4 {κ : Type} {Ps : Finset (aux_sym_360 L)} (g : aux_sym_6503) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n : ℕ)
    (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (p : Ps) (α : κ) {j : ℕ} (h2 : j ≤ 2 * n + 1) (τ' : L ≃ₐ[ℚ] L) :
    algHomNnrealFinsetDef_2 (Ps := Ps) g σ n iA aux_sym_6470 S (finsetDef_309 p j α, τ') =
      (aux_sym_1233 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p.1)) (S α) j τ').aux_sym_3831 := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [finsetDef_309, ↓reduceIte, algHomNnrealFinsetDef_2]
    rw [eq_of_alg_hom_lem_252]
  · simp only [finsetDef_309, if_neg (show j ≠ 0 by omega), algHomNnrealFinsetDef_2, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

def auxDef_12079 (g : aux_sym_6503) (T : ℝ) (A : AuxNs38 g) : AuxNs38 (logDef_70 g T) where
  φ := A.φ
  f := fun i => if i < g.K then A.f i else 0
  fld_1363 := A.fld_1363
  φ_one := fun i h => A.φ_one i (by split_ifs at h <;> omega)

theorem aux_eq_lem_4398 (g : aux_sym_6503) (T : ℝ) (A : AuxNs38 g) : (auxDef_12079 g T A).aux_sym_3831 = A.aux_sym_3831 := by
  funext m μ
  have hK : (logDef_70 g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (logDef_70 g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.aux_sym_2084 i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.aux_sym_2084 i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range ⌈Real.log T / g.η⌉₊,
      (if m < (if g.K + x < g.K then A.f (g.K + x) else 0) then A.φ (g.K + x) * (g.aux_sym_2084 (g.K + x)).indicator 1 μ
        else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem aux_lem_899 (g : aux_sym_6503) (T : ℝ) {A B : AuxNs38 g} {lo hi : ℝ} (h : auxDef_487 A B lo hi) :
    auxDef_487 (auxDef_12079 g T A) (auxDef_12079 g T B) lo hi := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  by_cases hi : i < g.K
  · simp only [auxDef_12079, if_pos hi]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [auxDef_12079, if_neg hi]
    exact ⟨h1, le_rfl, by omega, fun h => absurd rfl h⟩

theorem of_alg_hom_finset_lem_2 {κ : Type} {Ps : Finset (aux_sym_360 L)} (g : aux_sym_6503) (T : ℝ) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1)
    (n : ℕ) (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (p : Ps) (α : κ) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) (τ : L ≃ₐ[ℚ] L) (lo hi : ℝ)
    (hoff : ∀ τ', τ' ≠ τ → aux_sym_1233 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p.1)) (S α) j₂ τ' =
      aux_sym_1233 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p.1)) (S α) j₁ τ')
    (aux_sym_4717 : auxDef_487 (aux_sym_1233 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p.1)) (S α) j₁ τ)
      (aux_sym_1233 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p.1)) (S α) j₂ τ) lo hi) :
    auxDef_6478 (g := logDef_70 g T) (algHomNnrealFinsetDef_2 (Ps := Ps) g σ n iA aux_sym_6470 S) (finsetDef_309 p j₁ α) (finsetDef_309 p j₂ α) τ
      lo hi := by
  refine ⟨fun τ' => auxDef_12079 g T (aux_sym_1233 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p.1)) (S α) j₁ τ'),
    fun τ' => auxDef_12079 g T (aux_sym_1233 g σ n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p.1)) (S α) j₂ τ'),
    fun τ' => ?_, fun τ' => ?_, fun τ' h => ?_, fun i => rfl, aux_lem_899 g T aux_sym_4717⟩
  · rw [of_alg_hom_finset_lem_4 g hσ n iA aux_sym_6470 S p α h₁, aux_eq_lem_4398]
  · rw [of_alg_hom_finset_lem_4 g hσ n iA aux_sym_6470 S p α h₂, aux_eq_lem_4398]
  · simp only [hoff τ' h]

theorem aux_le_lem_476 {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (aux_sym_3226 P x : ℝ) ≤ (β * T) ^ 4) (aux_sym_4939 : 1 ≤ aux_sym_3226 P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (aux_sym_3226 P x : ℝ) ^ 4 ≤ (auxDef_6767 P x n qα j : ℝ) := by
  have h_step_41509 : (0 : ℝ) ≤ aux_sym_3226 P x := Nat.cast_nonneg _
  have h_step_51548 : (0 : ℝ) < aux_sym_3226 P x := by exact_mod_cast aux_sym_4939
  have aux_sym_7077 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := aux_le_lem_107 (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT h_step_41509 hG (by omega) (by omega) hq
  have hb := (aux_le_lem_581 P x n qα j).2
  have hs : (auxDef_3200 P x n : ℝ) = (aux_sym_3226 P x : ℝ) ^ (n + 3) := by rw [auxDef_3200, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (aux_sym_3226 P x : ℝ) ^ 4 * (aux_sym_3226 P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (aux_sym_3226 P x : ℝ) ^ (4 + j) := by ring
  have e2 : (aux_sym_3226 P x : ℝ) ^ (n + 3) * (aux_sym_3226 P x : ℝ) ^ j = (aux_sym_3226 P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos h_step_51548 j)
  rw [e1]
  linarith

theorem aux_le_lem_2352 {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (aux_sym_3226 P x : ℝ) ≤ (β * T) ^ 4) (aux_sym_4939 : 1 ≤ aux_sym_3226 P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (auxDef_3200 P x n * aux_sym_3226 P x ^ n) : ℕ) : ℝ) ∧
      auxDef_3200 P x n * aux_sym_3226 P x ^ (2 * n + 1) ≤ qα := by
  have h_step_41509 : (0 : ℝ) ≤ aux_sym_3226 P x := Nat.cast_nonneg _
  have h_step_51548 : (0 : ℝ) < aux_sym_3226 P x := by exact_mod_cast aux_sym_4939
  have aux_sym_7077 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((auxDef_3200 P x n * aux_sym_3226 P x ^ n : ℕ) : ℝ) = (aux_sym_3226 P x : ℝ) ^ (2 * n + 3) := by
    rw [auxDef_3200]; push_cast; ring
  have h_step_19598 : 0 < auxDef_3200 P x n * aux_sym_3226 P x ^ n := by
    unfold auxDef_3200; positivity
  have hlt := Nat.lt_mul_div_succ qα h_step_19598
  have hlt' : (qα : ℝ) < ((auxDef_3200 P x n * aux_sym_3226 P x ^ n : ℕ) : ℝ) *
      (((qα / (auxDef_3200 P x n * aux_sym_3226 P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [hD] at hlt'
  have hnum := aux_le_lem_107 (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT h_step_41509 hG (by omega) (by omega) hq
  have aux_sym_7333 : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have h_step_15045 : 0 < (aux_sym_3226 P x : ℝ) ^ (2 * n + 3) := pow_pos h_step_51548 _
  refine ⟨lt_of_mul_lt_mul_right (a := (aux_sym_3226 P x : ℝ) ^ (2 * n + 3)) ?_ h_step_15045.le, ?_⟩
  · nlinarith
  · have h_step_11531 := aux_le_lem_107 (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT h_step_41509 hG (by omega) (by omega) hq
    have hr : ((auxDef_3200 P x n * aux_sym_3226 P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [auxDef_3200]; push_cast
      have aux_sym_7858 : (aux_sym_3226 P x : ℝ) ^ (n + 3) * (aux_sym_3226 P x : ℝ) ^ (2 * n + 1) =
          (aux_sym_3226 P x : ℝ) ^ (3 * n + 4) := by ring
      rw [aux_sym_7858]; simp only [pow_zero, mul_one] at h_step_11531; linarith
    exact_mod_cast hr

end MeasureGaloisNs69

theorem alg_hom_finset_le_lem_18 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).AuxNs421 (finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hC U p hp α j
  have hj := j.isLt
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.aux_sym_5686] : (1 : ℝ) ≤ sc.T)).trans hC.aux_sym_7415.1.2.2.2.1
  obtain ⟨hP2, hx, hT, h_step_51441, aux_sym_4939⟩ := MeasureGaloisNs69.le_of_alg_hom_lem_75 (U.ctx p hp) h_step_10953 (U.fld_1713 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  have hN : finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨aux_sym_8036, -, aux_sym_5417⟩ := (U.fld_97 p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, aux_sym_1930, h_step_33655, aux_sym_4786, -⟩ := (U.ctx p hp).fld_2865
  obtain ⟨⟨-, hn2, -, h_step_33477, aux_sym_10464⟩, -⟩ := U.inner
  refine ⟨aux_sym_8036, ?_, ?_, aux_sym_5417⟩
  · rw [U.fld_1713 p hp, hN]
    unfold auxDef_6767 auxDef_3200
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [aux_sym_1930, h_step_33655, aux_sym_4786, hn2, h_step_33477, aux_sym_10464, U.fld_1713 p hp, hN, Real.rpow_natCast]
    exact MeasureGaloisNs69.aux_le_lem_476 hY h_step_10953 hT h_step_51441 aux_sym_4939 sc.aux_sym_1418 hc (by omega) (hC.side α)

theorem alg_hom_finset_le_lem_19 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ j α) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj
  have hA : finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ (j + 1) α) =
      auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (j + 1) :=
    MeasureGaloisNs69.eq_of_finset_lem_293 g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)
  rw [U.fld_1713 p hp, hA]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [MeasureGaloisNs69.eq_of_finset_lem_27]
    have h := (aux_le_lem_581 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (0 + 1)).1
    simpa using h
  · have hB : finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ j α) =
        auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) j :=
      MeasureGaloisNs69.eq_of_finset_lem_293 g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)
    rw [hB]
    exact aux_le_lem_1118 _ _ _ _ _

theorem alg_hom_finset_le_lem_22 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n
        let ω := auxDef_10094 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n
        let aux_sym_4689 := finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ sc.n α)
        let Nf := finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ (2 * sc.n + 1) α)
        aux_sym_1974 p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ aux_sym_4689 ∧ s₀ ∣ Nf ∧ (U.ctx p hp).logCardDef_6 aux_sym_4689 ∧ (U.ctx p hp).logCardDef_6 Nf ∧
          (U.ctx p hp).logCardDef_6 (aux_sym_4689 / s₀) ∧ aux_sym_4689 / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ aux_sym_4689 := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  have hn1 := sc.aux_sym_1418
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.aux_sym_5686] : (1 : ℝ) ≤ sc.T)).trans hC.aux_sym_7415.1.2.2.2.1
  obtain ⟨hP2, hx, hT, h_step_51441, aux_sym_4939⟩ := MeasureGaloisNs69.le_of_alg_hom_lem_75 (U.ctx p hp) h_step_10953 (U.fld_1713 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.aux_le_lem_6323]
  have h_step_16365 : finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ sc.n α) =
      auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n :=
    MeasureGaloisNs69.eq_of_finset_lem_293 g sc.T sc.n q ⟨p, hp⟩ α hn1 (by omega)
  have h_step_53245 : finsetDef_61 (Ps := Ps) g sc.T sc.n q (finsetDef_309 ⟨p, hp⟩ (2 * sc.n + 1) α) =
      auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (2 * sc.n + 1) :=
    MeasureGaloisNs69.eq_of_finset_lem_293 g sc.T sc.n q ⟨p, hp⟩ α (by omega) le_rfl
  have hSp := (U.fld_97 p hp).2 (finsetDef_309 ⟨p, hp⟩ sc.n α)
  have h_step_24276 := (U.fld_97 p hp).2 (finsetDef_309 ⟨p, hp⟩ (2 * sc.n + 1) α)
  rw [h_step_16365] at hSp
  rw [h_step_53245] at h_step_24276
  rw [h_step_16365, h_step_53245, U.fld_1713 p hp]
  obtain ⟨h_step_8017, -, h_step_21744⟩ := aux_lem_14821 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n
  have h_step_23571 := (aux_lem_14821 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (2 * sc.n + 1)).1
  have h_step_51548 : 0 < aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) := by omega
  have h_step_24025 : 0 < auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n := by unfold auxDef_3200; exact pow_pos h_step_51548 _
  have aux_sym_2075 : auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n / auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n =
      q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ sc.n) := by
    unfold auxDef_6767; exact Nat.mul_div_cancel_left _ h_step_24025
  obtain ⟨h_step_34892, aux_sym_8433⟩ := MeasureGaloisNs69.aux_le_lem_2352 hY h_step_10953 hT h_step_51441 aux_sym_4939 hn1 hc (hC.side α)
  have aux_sym_7333 : 0 ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  obtain ⟨-, aux_sym_1930, h_step_33655, aux_sym_4786, -⟩ := (U.ctx p hp).fld_2865
  obtain ⟨⟨-, hn2, -, h_step_33477, aux_sym_10464⟩, -⟩ := U.inner
  refine ⟨(aux_le_lem_10037 hP2 hx).2.2.trans h_step_21744, (aux_lem_14821 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n 0 0).2.1, h_step_8017, h_step_23571,
    hSp, h_step_24276, ?_, ?_, ?_⟩
  · rw [aux_sym_2075]
    have ha0 := lt_of_le_of_lt aux_sym_7333 h_step_34892
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [aux_sym_1930, h_step_33655, aux_sym_4786, hn2, h_step_33477, aux_sym_10464, Real.rpow_natCast]
      exact h_step_34892.le
    · have hle : ((q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ sc.n) : ℕ) : ℝ) ≤
          (auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n : ℝ) := by
        exact_mod_cast (by unfold auxDef_6767; exact Nat.le_mul_of_pos_left _ h_step_24025)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)) hSp.2.2
  · rw [aux_sym_2075]
    have hb1 : 0 < q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (2 * sc.n + 1)) :=
      Nat.div_pos aux_sym_8433 (Nat.mul_pos h_step_24025 (pow_pos h_step_51548 _))
    have hab : q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ sc.n) /
        aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (sc.n + 1) =
        q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (2 * sc.n + 1)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hlt := Nat.lt_mul_div_succ
      (q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ sc.n))
      (pow_pos h_step_51548 (sc.n + 1))
    rw [hab] at hlt
    calc q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ sc.n) *
          aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T)
        ≤ aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (sc.n + 1) *
          (q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (2 * sc.n + 1)) + 1) *
          aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) := Nat.mul_le_mul_right _ hlt.le
      _ = aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (sc.n + 2) *
          (q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (2 * sc.n + 1)) + 1) := by
        ring
      _ ≤ aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (sc.n + 3) *
          (2 * (q α / (auxDef_3200 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ^ (2 * sc.n + 1)))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right h_step_51548 (by omega)) (by omega)
      _ = 2 * auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (2 * sc.n + 1) := by
        simp only [auxDef_6767, auxDef_3200]; ring
  · calc auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (2 * sc.n + 1) * aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T)
        ≤ auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) (2 * sc.n) := aux_le_lem_1118 _ _ _ _ _
      _ ≤ auxDef_6767 (aux_sym_1974 p) (auxDef_9944 g sc.T) sc.n (q α) sc.n := by
        unfold auxDef_6767
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_51548 (by omega)))
          (Nat.mul_pos h_step_24025 (pow_pos h_step_51548 _)))

theorem alg_hom_finset_le_lem_17 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, auxDef_6478 (g := logDef_70 g sc.T) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S)
          (finsetDef_309 ⟨p, hp⟩ j α) (finsetDef_309 ⟨p, hp⟩ (j + 1) α) σ g.β (expDef_47 g (aux_sym_8334 g (iA α) (aux_sym_1974 p)))) ∧
        auxDef_6478 (g := logDef_70 g sc.T) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S)
          (finsetDef_309 ⟨p, hp⟩ sc.n α) (finsetDef_309 ⟨p, hp⟩ (sc.n + 1) α) 1 (expDef_47 g (iA α)) (expDef_47 g (aux_sym_6470 α)) ∧
        ∀ r < sc.n, auxDef_6478 (g := logDef_70 g sc.T) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S)
          (finsetDef_309 ⟨p, hp⟩ (sc.n + 1 + r) α) (finsetDef_309 ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (expDef_47 g (aux_sym_8334 g (iA α) (aux_sym_1974 p))) (expDef_47 g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  have hS := hC.depth α
  have hS0 := hC.below α
  refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := ne_of_alg_hom_lem_2 g hσ sc.n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p)) (S α) hj
    exact MeasureGaloisNs69.of_alg_hom_finset_lem_2 g sc.T hσ sc.n iA aux_sym_6470 S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2
  · obtain ⟨h1, h2⟩ := ne_of_alg_hom_lem_3 g hσ sc.n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p)) (S α) hS
    exact MeasureGaloisNs69.of_alg_hom_finset_lem_2 g sc.T hσ sc.n iA aux_sym_6470 S ⟨p, hp⟩ α (by omega) (by omega) 1 _ _ h1 h2
  · obtain ⟨h1, h2⟩ := ne_of_alg_hom_lem_4 g hσ sc.n (iA α) (aux_sym_6470 α) (aux_sym_8334 g (iA α) (aux_sym_1974 p)) (S α) hS0 hr
    exact MeasureGaloisNs69.of_alg_hom_finset_lem_2 g sc.T hσ sc.n iA aux_sym_6470 S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2

end aux_sym_9833.Field.AuxNs305.AuxNs6869

