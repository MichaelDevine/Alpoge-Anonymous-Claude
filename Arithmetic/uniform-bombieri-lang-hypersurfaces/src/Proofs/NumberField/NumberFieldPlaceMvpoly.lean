module
public import Proofs.MvPolynomial.MvpolyMatrixFinset
public import Proofs.MvPolynomial.MvpolyDetIdeal
public import Proofs.MvPolynomial.MvpolyFinsetCoeff7
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq7
public import Proofs.Finset.FinsetSumProd
public import Proofs.NumberField.NumberFieldDerivationMvpoly7
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe26
public import Proofs.NumberField.NumberFieldMvpolyMatrix47
public import Proofs.NumberField.NumberFieldPlaceMatrixNeZero2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs3104
open AuxNs2565 aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417

def rhs (S : System) {F : Type} [Field F] [NumberField F] (ε C : ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) + ε * ∑ b, numberFieldDef_113 S.β x b + (Real.log |(discr F : ℝ)| + C)

def AuxNs203 (S : System) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.AuxNs327 x v → S.aux_sym_6190 e x ∨ logHeight (S.aux_decl_650 v) ≤ rhs S ε C x

variable {d : ℕ} (h_step_41594 : numberFieldFinrankFinsetDef_17 {d} fun C L => L + C)
include h_step_41594

open AuxNs100 in
theorem number_field_place_ne_zero_lem_5 (S : System) (lead : S.B → S.σ) (M : S.AuxNs400 lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Finset M.P.K) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : AuxStruct13 M.P.K F), S.AuxNs327 x v →
        (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
        ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
          (∀ w, S.matrixDetDef_8 lead x v (a w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (a w) t ≠ 0) →
          (∀ w, S.matrixDetDef_8 lead x v (b w) ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x (b w) t ≠ 0) →
          aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b ≤
            ε * logHeight (fun i => z.val (M.P.x i)) + (Real.log |(discr F : ℝ)| + C) := by
  classical
  obtain ⟨G₀, hG₀⟩ := h_step_41594 M.P
    {k : S.Frame // (∀ i, aux_sym_313 M k i ≠ 0) ∧ M.P.aux_sym_10671 (aux_sym_313 M k) ≠ 0} (fun k => aux_sym_313 M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  obtain ⟨C, hC⟩ := hG₀ d rfl
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aux_sym_1508 p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (aux_sym_313 M p.1 p.2)⁻¹), C, ?_⟩
  intro F _ _ hd x v z hx hG hq hX a b ha hb
  have h_step_12402 : ∀ l, AuxNs2277 z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have h_step_39502 : ∀ j l, M.P.aux_sym_1508 j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aux_sym_1508 p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (aux_sym_313 M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (aux_sym_313 M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have aux_sym_2511 : ∀ j l, AuxNs2277 z (M.P.aux_sym_1508 j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, h_step_39502 j l⟩) = v (M.free j).1 := by
      refine eq_of_mvpoly_aeval_lem_2 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, h_step_39502 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, h_step_39502 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have aux_sym_6589 := AuxNs2277.aux_sym_39 Finset.univ fun l =>
          (AuxNs2277.aeval h_step_12402 (pderiv l (S.ρ i))).mul (AuxNs2277.aux_lem_528 (z := z) ⟨_, h_step_39502 j l⟩)
        rw [← aeval_eq_of_derivation_lem_3, M.zero i, map_zero] at aux_sym_6589
        rw [← aux_sym_6589.aux_eq_zero_lem_13]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨h_step_39502 j l, congrFun hw l⟩
  have hU : ∀ k i, AuxNs2277 z (aux_sym_313 M k i) (S.aux_sym_8902 lead x k (M.free i)) := by
    intro k i
    simp only [aux_sym_313, System.aux_sym_8902, div_eq_mul_inv]
    exact ((h_step_12402 _).mul ((h_step_12402 _).aux_decl_130 (hinv _))).add (AuxNs2277.natCast _)
  have aux_sym_5952 : ∀ k, AuxNs2277 z (M.P.aux_sym_10671 (aux_sym_313 M k)) (S.matrixDetDef_8 lead x v k) := by
    intro k
    have h := AuxNs2277.det (z := z) (M := Matrix.of fun i j => M.P.aux_sym_1508 j (aux_sym_313 M k i) / aux_sym_313 M k i)
      fun i j => of_derivation_lem_70 (M.P.aux_sym_1508 j) (k.2.2 (M.free i) : ℕ) (h_step_12402 _) (h_step_12402 _) (hinv _) (aux_sym_2511 j _)
        (aux_sym_2511 j _) (hUinv k i)
    refine h.aux_lem_308 ?_
    rw [System.matrixDetDef_8, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have h_step_47818 : ∀ k, (S.matrixDetDef_8 lead x v k ≠ 0 ∧ ∀ t, S.aux_sym_8902 lead x k t ≠ 0) →
      (∀ i, aux_sym_313 M k i ≠ 0) ∧ M.P.aux_sym_10671 (aux_sym_313 M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.aux_eq_zero_lem_13
    · have h := aux_sym_5952 k
      rw [h0] at h
      exact h.aux_eq_zero_lem_13
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, h_step_47818 _ (ha w)⟩) (fun w => ⟨b w, h_step_47818 _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold aux_sym_5267
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(aux_sym_5952 (a w)).aux_lem_611]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (aux_sym_313 M (b w) i)) ≠ 1 := by
      have aux_sym_6589 : ∀ i, z.val (aux_sym_313 M (b w) i) = S.aux_sym_8902 lead x (b w) (M.free i) := fun i => (hU (b w) i).aux_lem_611
      simp only [aux_sym_6589]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(aux_sym_5952 (b w)).aux_lem_611]
    by_cases h : ∃ t, w (S.aux_sym_8902 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

theorem number_field_finrank_le_lem_12 (S : System) (lead : S.B → S.σ) (hl : S.auxDef_12805 lead) {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ) (C : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.AuxNs327 x v → S.auxDef_3065 lead x →
        S.aux_sym_6190 e x ∨ logHeight (S.aux_decl_650 v) ≤ rhs S ε C x := by
  obtain ⟨k, M, hcov⟩ := aux_lem_2461 aux_decl_433 exit S lead hl
  choose G aux_sym_2554 hCf using fun j => number_field_place_ne_zero_lem_5 h_step_41594 S lead (M j) hε
  obtain ⟨e, H, hH, h_step_41736, aux_sym_2202⟩ := hcov G
  obtain ⟨c, hc⟩ := aux_lem_32365 S lead hl
  refine ⟨e, ∑ j, |aux_sym_2554 j| + c * d, ?_⟩
  intro F _ _ hd x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_step_41736, hx⟩
  right
  obtain ⟨j, z, h_step_21571, h_step_28206, hzx⟩ := aux_sym_2202 F x v hyp hn hx
  obtain ⟨a, b, ha, hb, aux_sym_7039⟩ := hc F x v hyp hn
  have hfr := hCf j F hd x v z hyp h_step_21571 h_step_28206 hzx a b ha hb
  have aux_sym_1515 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have aux_sym_3753 : z.val 1 = 1 := by
    rw [aux_sym_1515 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, numberFieldDef_113 S.β x b := by
    refine aux_lem_3206 (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, aux_sym_3753]
    · intro i
      rcases (M j).aux_sym_8284 i with h | ⟨l, h⟩
      · left
        simp only [h, aux_sym_3753]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, aux_sym_1515 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (aux_lem_15452 S F x v hyp l hs) hxl
  have h1 : aux_sym_2554 j ≤ ∑ i, |aux_sym_2554 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (aux_sym_2554 i)) (Finset.mem_univ j))
  have h2 := mul_le_mul_of_nonneg_left hy hε.le
  rw [hd] at aux_sym_7039
  simp only [rhs]
  linarith

open NumberFieldMvpolyNs31 in
theorem aux_sym_385 (S : System) {ε : ℝ} (hε : 0 < ε) : ∃ (e : ℕ) (C : ℝ), AuxNs203 S d ε e C := by
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, 0, fun F _ _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) (log_le_lem_384 F)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.auxDef_12805 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := number_field_finrank_le_lem_12 h_step_41594 S lead hL hε
  refine ⟨max e 1, C, fun F _ _ hd x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, aux_lem_12292 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_step_12036
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have aux_sym_2511 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (prodDef_30 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (mvpoly_aeval_eq_lem_39 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h_step_2684 : S.AuxNs327 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [aeval_eq_of_mvpoly_lem_13 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => prodDef_30 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, aux_sym_2511]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => aux_ne_zero_lem_1187 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have h_step_12338 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * prodDef_30 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [aux_sym_2511]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => h_step_12338 l, ← Finset.mul_sum, h4, mul_zero]
  have h_step_51424 : S.auxDef_3065 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_step_12036]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F hd _ _ h_step_2684 h_step_51424 with hE | hle
  ·
    obtain ⟨H, h_step_8519, hHs, h_step_21811⟩ := hE
    refine Or.inl ⟨H, h_step_8519, aux_lem_12409 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨aux_sym_1369, h_step_6777⟩ := hHs.1
    have hs := aeval_eq_of_mvpoly_lem_13 (β := S.β ∘ Sum.inl) h_step_6777 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = prodDef_30 c aux_sym_1369 * aeval (x ∘ Sum.inl) H := hs
    rw [h_step_21811] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (aux_ne_zero_lem_1187 hc _)
  · right
    have hP : S.aux_decl_650 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.aux_decl_650 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.aux_decl_650]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, numberFieldDef_113 S.β (fun l => c (S.β l) * x l) b = numberFieldDef_113 S.β x b := fun b => by
      simp only [numberFieldDef_113]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : rhs S ε C (fun l => c (S.β l) * x l) = rhs S ε C x := by
      simp only [rhs, hH]
    rw [← hP, ← hR]
    exact hle

end aux_sym_5167.V.AuxNs3104
