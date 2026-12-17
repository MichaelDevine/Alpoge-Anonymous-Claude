import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical

namespace AuxNs4035

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem le_of_nnreal_lem_177 {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : aux_sym_6360 y ≤ aux_sym_6360 x := by
  unfold aux_sym_6360
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem aux_eq_lem_5446 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : aux_sym_6360 (x ⊔ y) = min (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with hxy | hxy
  · rw [sup_eq_right.2 hxy, min_eq_right (le_of_nnreal_lem_177 hx hxy)]
  · rw [sup_eq_left.2 hxy, min_eq_left (le_of_nnreal_lem_177 hy hxy)]

theorem aux_lt_lem_1339 (b : Valuation Ω ℝ≥0) {a : Ω} (ha : a ≠ 0) : 0 < b a :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha)

theorem aux_lem_31021 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) (A : Finset Ω) (hA : ∀ a ∈ A, a ≠ 0) :
    AuxNs46 fun b : aux_sym_3292 L t => aux_sym_6360 (A.sup b.1) := by
  rcases A.eq_empty_or_nonempty with rfl | aux_sym_8036
  · have := (aux_sym_6281.product 1 one_ne_zero).1
    simpa [aux_sym_6360] using this
  induction aux_sym_8036 using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (aux_sym_6281.product a (hA a (by simp))).1
  | cons a s ha hs ih =>
    have ih' := ih (fun x hx => hA x (by simp [hx]))
    have ha0 : a ≠ 0 := hA a (by simp)
    have e : (fun b : aux_sym_3292 L t => aux_sym_6360 ((Finset.cons a s ha).sup b.1)) =
        fun b => min (aux_sym_6360 (b.1 a)) (aux_sym_6360 (s.sup b.1)) := by
      funext b
      rw [Finset.sup_cons]
      obtain ⟨x, hx⟩ := hs
      exact aux_eq_lem_5446 (aux_lt_lem_1339 b.1 ha0)
        (lt_of_lt_of_le (aux_lt_lem_1339 b.1 (hA x (by simp [hx]))) (Finset.le_sup (f := b.1) hx))
    rw [e]
    exact aux_sym_6281.map₂ min _ _ (by simp) (aux_sym_6281.product a ha0).1 ih'

theorem finset_ne_zero_of_valuation_nnreal_lem_2 {ι : Type} [Fintype ι] (s : ι → F) (P : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) :
    aux_decl_367 s P b = ((Finset.univ.image fun i => P.val (s i / P.aux_sym_350 ^ low s P)).filter (· ≠ 0)).sup b := by
  unfold aux_decl_367
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h0 : P.val (s i / P.aux_sym_350 ^ low s P) = 0
    · simp [h0]
    · exact Finset.le_sup (f := b) (by simp [h0])
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.le_sup (f := fun i => b (P.val (s i / P.aux_sym_350 ^ low s P))) (Finset.mem_univ i)

theorem aux_lem_18101 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {ι : Type} [Fintype ι] (s : ι → F) (P : aux_sym_9762 Ω F) :
    AuxNs46 fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s P b.1) := by
  have e : (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 s P b.1)) = fun b : aux_sym_3292 L t =>
      aux_sym_6360 (((Finset.univ.image fun i => P.val (s i / P.aux_sym_350 ^ low s P)).filter (· ≠ 0)).sup b.1) :=
    funext fun b => by rw [finset_ne_zero_of_valuation_nnreal_lem_2]
  rw [e]
  exact aux_lem_31021 aux_sym_6281 _ fun a ha => (Finset.mem_filter.1 ha).2


section Local

variable [AuxNs699 Ω F] (hC : AuxNs2638) {y : aux_sym_9762 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}

include hC

theorem aux_lem_33007 {a a' : F} (ha : y.aux_decl_218 0 a) (ha' : y.aux_decl_218 0 a') : y.aux_decl_218 0 (a * a') := by
  simpa using y.aux_sym_1014 hC.aux_sym_7194 ha ha'

theorem aux_lem_27611 {a : F} (ha : y.aux_decl_218 0 a) (m : ℕ) : y.aux_decl_218 0 (a ^ m) := by
  induction m with
  | zero => simpa using y.aux_sym_1816 hC.fld_124 1
  | succ m ih => rw [pow_succ]; exact aux_lem_33007 hC ih ha

theorem aux_lem_531 {a : F} (ha : y.aux_decl_218 0 a) (m : ℕ) : y.val (a ^ m) = y.val a ^ m := by
  induction m with
  | zero => simpa using y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 1
  | succ m ih =>
    rw [pow_succ, y.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (aux_lem_27611 hC ha m) ha, ih, pow_succ]

theorem aux_lem_2587 {u : F} (hu : u ≠ 0) (h : y.aux_sym_61 u = 0) : y.val u ≠ 0 := by
  intro h0
  have := y.aux_sym_1310 hC.aux_sym_7926 (show y.aux_decl_218 0 u from (y.aux_iff_lem_967 hu).2 h.ge)
  rw [h0, map_zero, sub_zero, y.aux_iff_lem_967 hu, h] at this
  omega

theorem aux_ne_zero_lem_645 {a : F} (ha : a ≠ 0) :
    a / y.aux_sym_350 ^ y.aux_sym_61 a ≠ 0 ∧ y.aux_sym_61 (a / y.aux_sym_350 ^ y.aux_sym_61 a) = 0 ∧ y.aux_decl_218 0 (a / y.aux_sym_350 ^ y.aux_sym_61 a) := by
  have hπ := y.aux_ne_zero_lem_266 hC.fld_1474
  have aux_sym_8036 : a / y.aux_sym_350 ^ y.aux_sym_61 a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hπ)
  have ho : y.aux_sym_61 (a / y.aux_sym_350 ^ y.aux_sym_61 a) = 0 := by
    rw [y.aux_eq_lem_10546 hC.aux_sym_7194 ha (zpow_ne_zero _ hπ), y.aux_eq_lem_11419 hC.aux_sym_7194 hπ, y.aux_eq_lem_12895 hC.fld_1474]
    ring
  exact ⟨aux_sym_8036, ho, (y.aux_iff_lem_967 aux_sym_8036).2 ho.ge⟩

variable (hV : ∀ f, f ∈ V ↔ y.aux_decl_218 0 f ∧ b (y.val f) ≤ 1)

include hV

theorem aux_eq_lem_6888 {ι : Type} [Fintype ι] (s : ι → F) (i₀ : ι) (h₀ : s i₀ ≠ 0) (hmax : ∀ i, s i / s i₀ ∈ V) :
    low s y = y.aux_sym_61 (s i₀) ∧ aux_decl_367 s y b = b (y.val (s i₀ / y.aux_sym_350 ^ y.aux_sym_61 (s i₀))) := by
  have aux_sym_8976 : low s y = y.aux_sym_61 (s i₀) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨i₀, h₀, rfl⟩, ?_⟩
    rintro m ⟨i, hi, rfl⟩
    have h1 := ((hV _).1 (hmax i)).1
    rw [y.aux_iff_lem_967 (div_ne_zero hi h₀), y.aux_eq_lem_10546 hC.aux_sym_7194 hi h₀] at h1
    linarith
  refine ⟨aux_sym_8976, ?_⟩
  have hu := (aux_ne_zero_lem_645 (y := y) hC h₀).2.2
  unfold aux_decl_367
  rw [aux_sym_8976]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have e : s i / y.aux_sym_350 ^ y.aux_sym_61 (s i₀) = s i / s i₀ * (s i₀ / y.aux_sym_350 ^ y.aux_sym_61 (s i₀)) := by
      rw [div_mul_div_cancel₀ h₀]
    rw [e, y.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ((hV _).1 (hmax i)).1 hu, map_mul]
    exact mul_le_of_le_one_left' ((hV _).1 (hmax i)).2
  · exact Finset.le_sup (f := fun i => b (y.val (s i / y.aux_sym_350 ^ y.aux_sym_61 (s i₀)))) (Finset.mem_univ i₀)

theorem le_of_alg_hom_lem_20 {a₁ a₂ a₃ : F} {c T : Ω} (m : ℕ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hT : T ≠ 0)
    (h_step_26621 : 3 * y.aux_sym_61 a₃ = 3 * y.aux_sym_61 a₁ + y.aux_sym_61 a₂)
    (hle : (V.valuation (algebraMap Ω F c) * V.valuation a₁) ^ 3 * V.valuation a₂ ≤
      V.valuation a₃ ^ 3 * V.valuation (algebraMap Ω F T) ^ m) :
    b c ^ 3 * b (y.val (a₁ / y.aux_sym_350 ^ y.aux_sym_61 a₁)) ^ 3 * b (y.val (a₂ / y.aux_sym_350 ^ y.aux_sym_61 a₂)) ≤
      b (y.val (a₃ / y.aux_sym_350 ^ y.aux_sym_61 a₃)) ^ 3 * b T ^ m := by
  have hπ := y.aux_ne_zero_lem_266 hC.fld_1474
  obtain ⟨hu₁, -, hg₁⟩ := aux_ne_zero_lem_645 (y := y) hC h₁
  obtain ⟨hu₂, -, hg₂⟩ := aux_ne_zero_lem_645 (y := y) hC h₂
  obtain ⟨hu₃, -, hg₃⟩ := aux_ne_zero_lem_645 (y := y) hC h₃
  set u₁ := a₁ / y.aux_sym_350 ^ y.aux_sym_61 a₁
  set aux_sym_2424 := a₂ / y.aux_sym_350 ^ y.aux_sym_61 a₂
  set u₃ := a₃ / y.aux_sym_350 ^ y.aux_sym_61 a₃
  have h_step_41530 : algebraMap Ω F T ≠ 0 := by simpa using hT
  have hden : a₃ ^ 3 * algebraMap Ω F T ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ h_step_41530)
  have hR : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) ∈ V := by
    rw [← aux_lem_474 V hden]
    simpa [map_mul, map_pow, mul_pow] using hle
  obtain ⟨h_step_12408, hRb⟩ := (hV _).1 hR
  have aux_sym_5406 : (y.aux_sym_350 ^ y.aux_sym_61 a₁) ^ 3 * y.aux_sym_350 ^ y.aux_sym_61 a₂ = (y.aux_sym_350 ^ y.aux_sym_61 a₃) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hπ]
    congr 1
    push_cast
    linarith
  have e₁ : a₁ = u₁ * y.aux_sym_350 ^ y.aux_sym_61 a₁ := by simp [u₁, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₂ : a₂ = aux_sym_2424 * y.aux_sym_350 ^ y.aux_sym_61 a₂ := by simp [aux_sym_2424, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₃ : a₃ = u₃ * y.aux_sym_350 ^ y.aux_sym_61 a₃ := by simp [u₃, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have aux_sym_8526 : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) *
      (u₃ ^ 3 * algebraMap Ω F T ^ m) = algebraMap Ω F c ^ 3 * u₁ ^ 3 * aux_sym_2424 := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    rw [e₁, e₂, e₃]
    linear_combination (algebraMap Ω F c ^ 3 * u₁ ^ 3 * aux_sym_2424 * u₃ ^ 3 * algebraMap Ω F T ^ m) * aux_sym_5406
  have hvm : ∀ {f f' : F}, y.aux_decl_218 0 f → y.aux_decl_218 0 f' → y.val (f * f') = y.val f * y.val f' :=
    fun hf hf' => y.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hf hf'
  have hvc : ∀ z : Ω, y.val (algebraMap Ω F z) = z := y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
  have aux_sym_8786 : ∀ z : Ω, y.aux_decl_218 0 (algebraMap Ω F z) := fun z => y.aux_sym_1816 hC.fld_124 z
  have aux_sym_6589 := congrArg (fun f => b (y.val f)) aux_sym_8526
  rw [hvm h_step_12408 (aux_lem_33007 hC (aux_lem_27611 hC hg₃ 3) (aux_lem_27611 hC (aux_sym_8786 T) m)),
    hvm (aux_lem_27611 hC hg₃ 3) (aux_lem_27611 hC (aux_sym_8786 T) m), aux_lem_531 hC hg₃, aux_lem_531 hC (aux_sym_8786 T), hvc,
    hvm (aux_lem_33007 hC (aux_lem_27611 hC (aux_sym_8786 c) 3) (aux_lem_27611 hC hg₁ 3)) hg₂,
    hvm (aux_lem_27611 hC (aux_sym_8786 c) 3) (aux_lem_27611 hC hg₁ 3), aux_lem_531 hC (aux_sym_8786 c), aux_lem_531 hC hg₁, hvc] at aux_sym_6589
  simp only [map_mul, map_pow] at aux_sym_6589
  rw [← aux_sym_6589]
  exact mul_le_of_le_one_left' hRb

end Local

theorem le_of_nnreal_lem_194 {c x₁ x₂ x₃ T : ℝ≥0} (m : ℕ) (hc : 0 < c) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (hT : 0 < T) (h : c ^ 3 * x₁ ^ 3 * x₂ ≤ x₃ ^ 3 * T ^ m) :
    aux_sym_6360 x₃ - aux_sym_6360 x₁ - aux_sym_6360 x₂ / 3 + m * aux_sym_6360 T / 3 ≤ aux_sym_6360 c := by
  have hc' : (0 : ℝ) < c := hc
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have h₃' : (0 : ℝ) < x₃ := h₃
  have hT' : (0 : ℝ) < T := hT
  have hl := Real.log_le_log (by positivity) (show ((c ^ 3 * x₁ ^ 3 * x₂ : ℝ≥0) : ℝ) ≤ (x₃ ^ 3 * T ^ m : ℝ≥0) by
    exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) h₂'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold aux_sym_6360
  push_cast at hl
  linarith

theorem aux_lem_187 {ι : Type} (V : ValuationSubring F) (A : Finset ι) (f : ι → F) (aux_sym_8036 : ∃ i ∈ A, f i ≠ 0) :
    ∃ i ∈ A, f i ≠ 0 ∧ A.sup (fun j => V.valuation (f j)) = V.valuation (f i) ∧ ∀ j ∈ A, f j / f i ∈ V := by
  obtain ⟨i₁, hi₁, hf₁⟩ := aux_sym_8036
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => V.valuation (f j)) ⟨i₁, hi₁⟩
  have h0 : f i ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hf₁ this
  exact ⟨i, hi, h0, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => V.valuation (f j)) hi),
    fun j hj => (aux_lem_474 V h0).1 (hmax j hj)⟩

theorem eq_of_valuation_nnreal_lem_26 [AuxNs699 Ω F] (hC : AuxNs2638) {y : aux_sym_9762 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.aux_decl_218 0 f ∧ b (y.val f) ≤ 1) {ι : Type} (A : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ A)
    (h0 : f i ≠ 0) (aux_sym_2075 : ∀ j ∈ A, f j / f i ∈ V) :
    A.sup (fun j => y.R.valuation (f j)) = y.R.valuation (f i) :=
  le_antisymm (Finset.sup_le fun j hj => (aux_lem_474 y.R h0).2 ((hC.aux_sym_1768 Ω F y _).2 ((hV _).1 (aux_sym_2075 j hj)).1))
    (Finset.le_sup (f := fun j => y.R.valuation (f j)) hi)

end AuxNs4035

open AuxNs4035 in
theorem aux_sym_5689 : auxDef_3959 := by
  intro k aux_sym_3262 aux_sym_6598 L Ω F _ _ _ _ _ _ t h hg ρ r E η ξ hE n d hd y
  have hC := k.aux_sym_5632
  have aux_sym_6281 := k.aux_sym_5298 h
  obtain ⟨⟨h_step_17229, -⟩, aux_sym_10554⟩ := aux_sym_6598 L Ω F t h hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := aux_sym_10554 n d hd
  obtain ⟨aux_sym_9572, aux_sym_10464, -⟩ := aux_sym_3262.fld_1828 L Ω t h
  let φs : aux_sym_3292 L t → ℝ := fun b => aux_sym_6360 (aux_decl_367 (fun i : d => i.1.s) y b.1)
  let h_step_24928 : aux_sym_3292 L t → ℝ := fun b => aux_sym_6360 (aux_decl_367 (fun i : d => i.1.g.2) y b.1)
  let h_step_39228 : aux_sym_3292 L t → ℝ := fun b => aux_sym_6360 (aux_decl_367 (fun q : E.l => q.1) y b.1)
  let h_step_3784 : aux_sym_3292 L t → ℝ := fun b => aux_sym_6360 (max 1 (b.1 t))
  have hs : AuxNs46 φs := aux_lem_18101 aux_sym_6281 _ y
  have hgs : AuxNs46 h_step_24928 := aux_lem_18101 aux_sym_6281 _ y
  have hls : AuxNs46 h_step_39228 := aux_lem_18101 aux_sym_6281 _ y
  have hTs : AuxNs46 h_step_3784 := aux_sym_9572
  have hTm : aux_sym_181 h_step_3784 = -1 := aux_sym_10464
  have h_step_23889 : ∀ {φ ψ : aux_sym_3292 L t → ℝ}, AuxNs46 φ → AuxNs46 ψ → AuxNs46 (φ + ψ) :=
    fun hφ hψ => aux_sym_6281.map₂ (· + ·) _ _ (by simp) hφ hψ
  have h_step_24002 : ∀ (a : ℝ) {φ : aux_sym_3292 L t → ℝ}, AuxNs46 φ → AuxNs46 (a • φ) :=
    fun a φ hφ => aux_sym_6281.map₂ (fun x _ => a * x) φ φ (by simp) hφ hφ
  have h1 := h_step_24002 (-1) hs
  have h2 := h_step_24002 (-(1 / 3)) hls
  have h3 := h_step_24002 ((E.k : ℝ) / 3) hTs
  have h12 := h_step_23889 hgs h1
  have h_step_32624 := h_step_23889 h12 h2
  refine ⟨h_step_24928 + (-1 : ℝ) • φs + (-(1 / 3) : ℝ) • h_step_39228 + ((E.k : ℝ) / 3) • h_step_3784, h_step_23889 h_step_32624 h3, ?_, ?_⟩
  · have I := aux_sym_6281.fld_1035
    have aux_sym_4847 : aux_decl_372 L (fun i : d => i.1.s) t y = -aux_sym_181 φs := rfl
    have eg : aux_decl_372 L (fun i : d => i.1.g.2) t y = -aux_sym_181 h_step_24928 := rfl
    have el : aux_decl_372 L (fun q : E.l => q.1) t y = -aux_sym_181 h_step_39228 := rfl
    rw [I.add _ _ h_step_32624 h3, I.add _ _ h12 h2, I.add _ _ hgs h1, I.smul _ _ hs, I.smul _ _ hls, I.smul _ _ hTs, hTm,
      aux_sym_4847, eg, el]
    ring
  · intro b μ hμ
    obtain ⟨𝒜, h𝒜⟩ := aux_sym_3262.atlas L Ω F t h E.X ∅
    obtain ⟨hVc, h_step_23220, -⟩ := (aux_sym_3262.rings L Ω F t h E.X b (𝒜.S b) (𝒜.M b) (h𝒜.model b)).1 y
    obtain ⟨c, hc, h_step_12072, hcle⟩ := hμ y (valuationNnrealDef_9 y b.1) hVc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
    obtain ⟨j₀, aux_sym_1391⟩ := Function.ne_iff.1 hg0
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 h_step_17229
    obtain ⟨i₁, hi₁, h₁, aux_sym_10045, hd₁⟩ := aux_lem_187 (valuationNnrealDef_9 y b.1) d (fun i => i.s) ⟨i₀.1, i₀.2, hi₀⟩
    obtain ⟨i₃, hi₃, h₃, hsg, hd₃⟩ := aux_lem_187 (valuationNnrealDef_9 y b.1) d (fun i => i.g.2) ⟨j₀.1, j₀.2, aux_sym_1391⟩
    obtain ⟨a₂, ha₂, h₂, aux_sym_8119, hd₂⟩ := aux_lem_187 (valuationNnrealDef_9 y b.1) E.l (fun q => q) ⟨q₀.1, q₀.2, hq₀⟩
    obtain ⟨-, locs⟩ := aux_eq_lem_6888 hC hVc (fun i : d => i.1.s) ⟨i₁, hi₁⟩ h₁ (fun i => hd₁ i.1 i.2)
    obtain ⟨-, h_step_35008⟩ := aux_eq_lem_6888 hC hVc (fun i : d => i.1.g.2) ⟨i₃, hi₃⟩ h₃ (fun i => hd₃ i.1 i.2)
    obtain ⟨-, aux_sym_10277⟩ := aux_eq_lem_6888 hC hVc (fun q : E.l => q.1) ⟨a₂, ha₂⟩ h₂ (fun q => hd₂ q.1 q.2)
    obtain ⟨e1, e2, -⟩ := hd.sec y.R y.alg_hom_fld_13
    have r1 : aux_sym_6786 d y.R = y.R.valuation i₁.s := eq_of_valuation_nnreal_lem_26 hC hVc d (fun i => i.s) hi₁ h₁ hd₁
    have aux_sym_1252 : aux_sym_178 d y.R = y.R.valuation i₃.g.2 := eq_of_valuation_nnreal_lem_26 hC hVc d (fun i => i.g.2) hi₃ h₃ hd₃
    have r2 : E.l.sup y.R.valuation = y.R.valuation a₂ := eq_of_valuation_nnreal_lem_26 hC hVc E.l (fun q => q) ha₂ h₂ hd₂
    rw [r1, r2] at e1
    rw [aux_sym_1252, r2] at e2
    have h_step_26621 : 3 * y.aux_sym_61 i₃.g.2 = 3 * y.aux_sym_61 i₁.s + y.aux_sym_61 a₂ := by
      have aux_sym_6589 : y.R.valuation (i₃.g.2 ^ 3) = y.R.valuation (i₁.s ^ 3 * a₂) := by
        rw [map_pow, map_mul, map_pow, e2, pow_succ, e1]
      have hA := (aux_iff_lem_1184 hC y (mul_ne_zero (pow_ne_zero 3 h₁) h₂)).1 aux_sym_6589.le
      have hB := (aux_iff_lem_1184 hC y (pow_ne_zero 3 h₃)).1 aux_sym_6589.ge
      rw [y.aux_iff_lem_967 (pow_ne_zero 3 h₃)] at hA
      rw [y.aux_iff_lem_967 (mul_ne_zero (pow_ne_zero 3 h₁) h₂)] at hB
      rw [hC.aux_sym_7194 Ω F y _ _ (pow_ne_zero 3 h₁) h₂, y.aux_lem_108 hC.aux_sym_7194 h₁, y.aux_lem_108 hC.aux_sym_7194 h₃] at hA hB
      push_cast at hA hB
      omega
    have h_step_50472 : ∃ T : Ω, T ≠ 0 ∧ aux_sym_8248 t E (valuationNnrealDef_9 y b.1) = (valuationNnrealDef_9 y b.1).valuation (algebraMap Ω F T) ^ E.k ∧
        b.1 T = max 1 (b.1 t) := by
      unfold aux_sym_8248
      by_cases hbt : b.1 t ≤ 1
      · refine ⟨1, one_ne_zero, ?_, by rw [map_one, max_eq_left hbt]⟩
        rw [map_one, map_one, max_eq_left (((valuationNnrealDef_9 y b.1).valuation_le_one_iff _).2 (h_step_23220 t hbt))]
      · have aux_sym_9449 : t ≠ 0 := by
          rintro rfl
          simp at hbt
        have hnot : algebraMap Ω F t ∉ valuationNnrealDef_9 y b.1 := fun hm => hbt (by
          simpa [y.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926] using ((hVc _).1 hm).2)
        refine ⟨t, aux_sym_9449, ?_, (max_eq_right (not_le.1 hbt).le).symm⟩
        rw [max_eq_right (le_of_lt (not_le.1 (mt ((valuationNnrealDef_9 y b.1).valuation_le_one_iff _).1 hnot)))]
    obtain ⟨T, aux_sym_4786, h_step_50472, h_step_6004⟩ := h_step_50472
    have h_step_34699 : aux_sym_6786 d (valuationNnrealDef_9 y b.1) = (valuationNnrealDef_9 y b.1).valuation i₁.s := aux_sym_10045
    have h_step_7063 : aux_sym_178 d (valuationNnrealDef_9 y b.1) = (valuationNnrealDef_9 y b.1).valuation i₃.g.2 := hsg
    have hsl' : E.l.sup (valuationNnrealDef_9 y b.1).valuation = (valuationNnrealDef_9 y b.1).valuation a₂ := aux_sym_8119
    rw [h_step_34699, h_step_7063, hsl', h_step_50472] at hcle
    have hk := le_of_alg_hom_lem_20 hC hVc E.k h₁ h₂ h₃ aux_sym_4786 h_step_26621 hcle
    have locs' : aux_decl_367 (fun i : d => i.1.s) y b.1 = b.1 (y.val (i₁.s / y.aux_sym_350 ^ y.aux_sym_61 i₁.s)) := locs
    have h_step_19926 : aux_decl_367 (fun i : d => i.1.g.2) y b.1 = b.1 (y.val (i₃.g.2 / y.aux_sym_350 ^ y.aux_sym_61 i₃.g.2)) := h_step_35008
    have h_step_43597 : aux_decl_367 (fun q : E.l => q.1) y b.1 = b.1 (y.val (a₂ / y.aux_sym_350 ^ y.aux_sym_61 a₂)) := aux_sym_10277
    have pos : ∀ {a : F}, a ≠ 0 → 0 < b.1 (y.val (a / y.aux_sym_350 ^ y.aux_sym_61 a)) := fun ha =>
      aux_lt_lem_1339 b.1 (aux_lem_2587 hC (aux_ne_zero_lem_645 (y := y) hC ha).1 (aux_ne_zero_lem_645 (y := y) hC ha).2.1)
    rw [h_step_6004, ← locs', ← h_step_19926, ← h_step_43597] at hk
    have hfin := le_of_nnreal_lem_194 E.k (aux_lt_lem_1339 b.1 hc) (locs' ▸ pos h₁) (h_step_43597 ▸ pos h₂) (h_step_19926 ▸ pos h₃)
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φs, h_step_24928, h_step_39228, h_step_3784]
    linarith

end aux_sym_5167.AuxNs6225.AuxNs18
