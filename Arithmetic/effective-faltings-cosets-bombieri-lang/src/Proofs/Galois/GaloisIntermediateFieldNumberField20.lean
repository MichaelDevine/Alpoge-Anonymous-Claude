import Proofs.NumberField.NumberFieldMatrixFinrank34
import Proofs.Scheme.SchemeNumberFieldMvpolyMem
import Proofs.NumberField.NumberFieldMatrixDetDefs4
import Proofs.NumberField.NumberFieldMvpolyMatrixEq24
import Proofs.Convex.ConvexMatrixDetEq2

namespace AuxNs4304

open MvPolynomial Height AuxNs401 AuxNs6749 Module NumberField

section
variable {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {A M ι σ : Type} [Fintype ι] [Fintype σ]
    [DecidableEq σ] {p : A → ι → ℂ} {t : M → A}
  {x : M → ι → K} {f : σ → ι} {D k : ℕ}

omit [Fintype ι] in
private theorem aux_lem_19958 (common : mvpolyComplexEvalDef_22 p) {κ : Type} (φ : κ → ι) :
    mvpolyComplexEvalDef_22 fun a => p a ∘ φ := fun τ _ H hH => by
  simpa only [eval_rename] using common τ (fun s => rename φ (H s)) fun s =>
    ⟨(hH s).1.imp fun _ h => h.rename_isHomogeneous, by simpa only [eval_rename] using (hH s).2⟩

omit [Fintype ι] in
private theorem mvpoly_finrank_ne_zero_of_complex_lem [Finite ι] [Nonempty σ] (common : mvpolyComplexEvalDef_22 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (dependent : ∀ φ : Option σ → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous D ∧ ∀ a,
      eval (p a ∘ φ) Q = 0)
    (aux_sym_8965 : ∀ m, AuxNs352 i (x m) (p (t m)))
    (dense : ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous D → (∀ m, eval (p (t m)) Q = 0) → ∀ a,
      eval (p a) Q = 0)
    {μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m, logHeight (x m) ≤ μ) (b : ι) :
    ∃ v : (Fin D → Option σ) → K, (∀ a, eval (p a) (map i (aux_sym_4716 f b v)) = 0) ∧
      (b ∉ Set.range f → ∃ a, eval (p a) (map i (pderiv b (aux_sym_4716 f b v))) ≠ 0) ∧ (∃ m, v m = 1) ∧
      logHeight v ≤ (Fintype.card σ + 1) ^ D *
        ((Fintype.card σ + 1) ^ D * finrank ℚ K + D * μ) := by
  have := Fintype.ofFinite ι
  let φ : Option σ → ι := fun o => o.elim b f
  obtain ⟨Q, aux_sym_9284, hQ, aux_sym_6589⟩ := dependent φ
  obtain ⟨R, hR, hw, hs⟩ :=
    mvpoly_complex_ne_zero_lem_17 (aux_lem_19958 common φ) (Classical.arbitrary σ) free _ Q aux_sym_9284
    hQ aux_sym_6589
  obtain ⟨v, v1, v2, v3, aux_sym_5719⟩ := mvpoly_finrank_ne_zero_of_number_field_lem_2 i (q := fun a => p a ∘ φ) (t := t)
    (x := fun m => x m ∘ φ) μ₀ (fun m => (aux_sym_8965 m).imp fun c hc =>
      ⟨hc.1, congrArg (· ∘ φ) hc.2⟩)
    (fun m => (logHeight_comp_le _ _).trans (low m))
    (fun ρ hρ a => by
      simpa [aux_sym_4716, φ] using dense (aux_sym_4716 f b ρ) (of_option_lem_32 b ρ)
        (fun m => by simpa [aux_sym_4716, φ] using hρ m) a) hR hw hs
  have e : map i (aux_sym_4716 f b v) = rename φ (∑ m, C (i (v m)) * ∏ j, X (m j)) := by
    simp only [aux_sym_4716, φ, map_sum, map_mul, map_prod, map_C, map_X, rename_C, rename_X]
  refine ⟨v, fun a => ?_, fun hb => ?_, v3, by simpa using aux_sym_5719⟩
  · rw [e, eval_rename]
    exact v1 a
  · simp only [← pderiv_map, e, φ, mvpoly_eval_eq_of_complex_lem_13 hb]
    exact v2

private theorem eval_ne_zero_of_mvpoly_complex_lem_5 (common : mvpolyComplexEvalDef_22 p)
    (free : ∀ (Q : MvPolynomial σ ℂ) n, Q.IsHomogeneous n → (∀ a, eval (p a ∘ f) Q = 0) → Q = 0)
    (aux_sym_8965 : ∀ m, AuxNs352 i (x m) (p (t m)))
    (dense : ∀ j ≤ k + Fintype.card ι * D, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0)
    {E : ι → MvPolynomial ι K} (hE : ∀ b, (E b).IsHomogeneous D)
    (h0 : ∀ b ∉ Set.range f, ∃ a, eval (p a) (map i (E b)) ≠ 0) (r : ℕ) :
    AuxNs6749.AuxNs235 r k f {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0} := by
  classical
  intro S hS h
  have key : ∀ (Q : MvPolynomial σ K) (j : ℕ), j ≤ k → Q.IsHomogeneous j →
      (∀ u ∈ (· ∘ f) '' {y | ∃ m, y = x m ∧ ∀ b ∉ Set.range f, eval y (E b) ≠ 0}, eval u Q = 0) →
        Q = 0 := by
    intro Q j hj hQ hz
    by_contra aux_sym_9284
    let s : Finset ι := Finset.univ.filter (· ∉ Set.range f)
    have hG : (rename f Q * ∏ b ∈ s, E b).IsHomogeneous (j + ∑ _b ∈ s, D) :=
      hQ.rename_isHomogeneous.mul (IsHomogeneous.prod _ _ _ fun b _ => hE b)
    have hle : j + ∑ _b ∈ s, D ≤ k + Fintype.card ι * D := by
      rw [Finset.sum_const, smul_eq_mul]
      exact add_le_add hj (Nat.mul_le_mul_right D (Finset.card_le_univ s))
    have h1 := dense _ hle _ (hG.map i) fun m => ((aux_sym_8965 m).aux_sym_8031 hG).2 (by
      rw [map_mul, map_prod, mul_eq_zero, eval_rename]
      refine or_iff_not_imp_right.2 fun hp => hz _ ⟨x m, ⟨m, rfl, fun b hb => ?_⟩, rfl⟩
      exact Finset.prod_ne_zero_iff.1 hp b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩))
    obtain ⟨a, ha⟩ := common (Option s)
      (fun o => map i (o.elim (rename f Q) fun b => E b)) fun o => by
        rcases o with _ | b
        · refine ⟨⟨j, hQ.rename_isHomogeneous.map _⟩, not_forall.1 fun hq => aux_sym_9284 ?_⟩
          refine map_injective _ i.injective ((free _ j (hQ.map _) fun a =>
            ?_).trans (map_zero _).symm)
          rw [← eval_rename, ← map_rename]
          exact hq a
        · exact ⟨⟨D, (hE b).map _⟩, h0 b (Finset.mem_filter.1 b.2).2⟩
    have h2 := h1 a
    rw [map_mul, map_mul, map_prod, map_prod] at h2
    exact mul_ne_zero (ha none) (Finset.prod_ne_zero_iff.2 fun b hb => ha (some ⟨b, hb⟩)) h2
  by_contra! aux_sym_8036
  choose! w hw using fun H hH => (h H hH).2
  refine Finset.prod_ne_zero_iff.2 (fun H hH => (h H hH).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine AuxNs558.eval_eq_zero_of_mvpoly_lem_2 (T := Set.univ) (fun Q j hj hQ hz u _ => by
    rw [key Q j hj hQ hz, map_zero])
    ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd _ _).trans hS) (fun u hu =>
      ?_)
    (fun j l => y (j, l)) fun _ => trivial
  choose y' hy' hu using hu
  obtain ⟨H, hH, hz⟩ := aux_sym_8036 y' hy'
  rw [map_prod]
  refine Finset.prod_eq_zero hH ?_
  simpa only [← hu, Function.comp_apply] using hz

end

theorem finrank_log_le_of_number_field_lem_11 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : AuxNs2565.AuxNs2475 e C) {K : Type}
    [Field K] [NumberField K]
    (i : K →+* ℂ) {A M ι : Type} [Fintype ι] {g n r D : ℕ}
    {p : A → ι → ℂ} (T : A → Matrix ι (Option (Fin g)) ℂ) (common : mvpolyComplexEvalDef_22 p)
    (kernel : ∀ j (Q : MvPolynomial ι ℂ), Q.IsHomogeneous j → (∀ a, eval (p a) Q = 0) →
      ∀ a j, ∑ b, eval (p a) (pderiv b Q) * T a b j = 0) (rank : ∀ a, aux_sym_4365 (T a) ≠ 0)
    (dependent : ∀ f : Option (Option (Fin g)) → ι, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous D ∧
      ∀ a, eval (p a ∘ f) Q = 0) (hι : Fintype.card ι ≤ n) (hD : D ≤ n) (hg : g ≤ n) {t : M →
        A} {x : M → ι → K}
    (aux_sym_8965 : ∀ m, AuxNs352 i (x m) (p (t m)))
    (dense : ∀ j ≤ auxDef_14108 e n r + n * n, ∀ Q : MvPolynomial ι ℂ, Q.IsHomogeneous j →
      (∀ m, eval (p (t m)) Q = 0) → ∀ a, eval (p a) Q = 0) {η μ : ℝ} (μ₀ : 0 ≤ μ) (low : ∀ m,
        logHeight (x m) ≤ μ)
    (aux_sym_10411 : ∀ m π, AuxNs352 i π (aux_sym_4365 (T (t m))) → η + (g + 1) * logHeight (x m) ≤ logHeight π) :
    r * η ≤ auxDef_10069 n * (μ + finrank ℚ K) +
      (∑ m ∈ Finset.range (auxDef_14108 e n r),
        C m (finrank ℚ K) : ℕ) * (1 + Real.log |(discr K : ℝ)|) := by
  classical
  obtain ⟨f, free⟩ := aux_lem_15347 T common kernel fun a => Function.ne_iff.1 (rank a)
  choose ρ h_step_16186 aux_sym_5470 h_step_5528 h_step_19877 using mvpoly_finrank_ne_zero_of_complex_lem common free dependent aux_sym_8965
    (dense D (hD.trans ((Nat.le_mul_self n).trans (Nat.le_add_left _ _)))) μ₀ low
  have inj : Function.Injective f := fun l j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ l).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have aux_sym_5406 : (g + 2) ^ D ≤ (n + 2) ^ n :=
    (Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) hD)
  have aux_sym_5944 : Fintype.card (ι × (Fin D → Option (Option (Fin g)))) ≤ n * (n + 2) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
      Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul hι aux_sym_5406
  have h_step_41883 := Nat.mul_le_mul_left r hι
  have key := finrank_log_le_lem_3 (n := n * (n + 2) ^ n + r * n + r + n + 1) (r := r) (R := aux_sym_10631 D f)
    (z := fun s : _ × _ => ρ s.1 s.2) (η := η) h inj (by omega) (by
      omega) (fun b _ => aux_lem_5524 (by omega) b) μ₀
    (fun y hy => ?_) (eval_ne_zero_of_mvpoly_complex_lem_5 (D := D - 1) common free aux_sym_8965
      (fun j hj => dense j (hj.trans (Nat.add_le_add_left (Nat.mul_le_mul hι (by omega)) _)))
      (fun b => (of_option_lem_32 b (ρ b)).pderiv) aux_sym_5470 r)
  · have hz : logHeight (fun s : _ × _ => ρ s.1 s.2) ≤
        (n * ((n + 2) ^ n * ((n + 2) ^ n + n)) : ℕ) * (μ + finrank ℚ K) := by
      refine ((AuxNs401.sum_le_lem_412 ρ h_step_5528).trans (Finset.sum_le_sum fun b _ =>
        h_step_19877 b)).trans ?_
      have h1 : ((Fintype.card (Option (Fin g)) : ℝ) + 1) ^ D ≤ (n + 2) ^ n := by
        rw [Fintype.card_option, Fintype.card_fin]
        exact_mod_cast aux_sym_5406
      have h2 : (D : ℝ) ≤ n := Nat.cast_le.2 hD
      have h3 : (Fintype.card ι : ℝ) ≤ n := Nat.cast_le.2 hι
      have h4 : (0 : ℝ) ≤ (n + 2) ^ n := by positivity
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      push_cast
      rw [mul_assoc, mul_assoc]
      gcongr
      nlinarith [mul_nonneg h4 μ₀, mul_le_mul_of_nonneg_right h2 μ₀, n.cast_nonneg (α := ℝ)]
    have h5 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 aux_sym_5944) 1) hz (logHeight_nonneg _)
      (by positivity)
    rw [auxDef_14108, auxDef_10069]
    push_cast at key h5 ⊢
    linarith
  · obtain ⟨m, rfl, hs⟩ := hy
    simp only [eq_of_option_lem_74]
    have h1 (b) (hb : b ∉ Set.range f) :
        eval (x m) (aux_sym_4716 f b (ρ b)) = 0 ∧ eval (x m) (pderiv b (aux_sym_4716 f b (ρ b))) ≠ 0 :=
      ⟨((aux_sym_8965 m).aux_sym_8031 (of_option_lem_32 b (ρ b))).1 (h_step_16186 b _), hs b hb⟩
    refine ⟨of_mvpoly_option_lem_3 h1, low m, fun v aux_sym_6589 => ?_⟩
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add_one]
    refine aux_sym_10411 m _ ?_
    obtain ⟨κ, hκ, hp⟩ := aux_sym_8965 m
    have h2 := det_eq_of_mvpoly_matrix_lem i hκ h1 aux_sym_6589 (T (t m)) fun b _ j => by
      rw [← hp, ← eq_of_ring_hom_option_lem]
      exact kernel D _ ((of_option_lem_32 b (ρ b)).map _) (h_step_16186 b) _ j
    exact ⟨_, fun o => rank (t m) (h2.trans (by rw [o, zero_smul])), h2⟩

end AuxNs4304

section

open aux_sym_4781 aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module

open Polynomial IntermediateField in
private theorem galois_number_field_le_lem_2 (F : intermediateFieldDef_80) [NumberField F] :
    ∃ (L : intermediateFieldDef_80) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧
      finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ auxDef_6726)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet auxDef_6726))
    (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ auxDef_6726)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet auxDef_6726), {}, .of_separable_splitting_field sep, ?_,
    ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2
      (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq,
      ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _
      (Polynomial.Gal.galActionHom_injective _ auxDef_6726)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : intermediateFieldDef_80} [NumberField K] {A : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {g k N : ℕ}
    {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : auxDef_5114 (Fin g) →+ AuxNs4048.ringHomAlgHomComplexDef_26 A e}

theorem galois_number_field_le_lem (t : AuxNs4048.AuxNs4145 A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l,
    j (k • aux_sym_1429 l) = 0) (N₀ : N ≠ 0) (h_step_21241 : 8 ∣ N) :
    ∃ (L : intermediateFieldDef_80) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a',
        auxDef_3480 a →
        AuxNs4048.ringHomComplexDef_41 A hσ (j a) = j a' → ∃ t : ℂ,
          σ ∘ aux_sym_296 N Ω ((N : ℝ) • a) = t • aux_sym_296 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := AuxNs3220.eq_of_ring_hom_complex_lem_62 e
  obtain ⟨_, _, X, π, aux_sym_8675, rfl, hπ⟩ := AuxNs4048.number_field_eq_of_matrix_complex_lem t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := aux_lem_23560 aux_lem_20477 A T₀
  obtain ⟨L₁, _, le₁, aux_sym_3360, h_step_46062⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    (DistribMulAction.toAddMonoidEnd (auxDef_8156 K) (auxDef_4766 A))
      fin (aux_lem_20477 _ A _ T₀).2.le (finset_eq_lem_53 fin)
  obtain ⟨L₂, _, le₂, root, aux_sym_5474, -⟩ :=
    AuxNs5712.number_field_finrank_le_lem_18 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← eq_of_complex_lem_295,
      eq_of_complex_lem_233 (t      := 0) 1 (by push_cast; ring), aux_eq_lem_15405]))
  obtain ⟨L, _, _, h_step_29018, h_step_55231⟩ := galois_number_field_le_lem_2 L₂
  rw [t.dim] at aux_sym_3360
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_step_29018), h_step_55231.trans (Nat.factorial_le
    (aux_sym_5474.trans (Nat.mul_le_mul_right _ aux_sym_3360))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_22 e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_step_29018 m)))
  have inj := injective_of_ring_hom_lem_10 A (i := algebraMap K auxDef_6726) e rfl
  have act (Q : auxDef_4766 A) :
    AuxNs4048.ringHomComplexDef_41 A hσ (AuxNs5425.ringHomDef_94 A e rfl Q) = AuxNs5425.ringHomDef_94 A e rfl (γ • Q) :=
    (AuxNs4048.eq_of_ring_hom_lem_211 rfl _ _ (ring_hom_alg_hom_eq_lem_42 hσ) Q).trans
      (AuxNs4048.eq_of_ring_hom_lem_211 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : auxDef_4766 A) (h : n • Q = 0) : γ • Q = Q :=
    (h_step_46062 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ auxDef_6338 _) : π (k • a) = 0 :=
    inj ((aux_iff_lem_1042.1 (aux_iff_lem_853.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, aux_sym_5355, law⟩ := (aux_sym_8675.aux_lem_18994 k₀ zero).aux_ne_zero_lem_549
  obtain ⟨a, rfl⟩ := aux_eq_lem_14696 r
  obtain ⟨n, n₀, q⟩ := aux_ne_zero_lem_182 a
  obtain ⟨U, ⟨-, u₁⟩, aux_sym_2424⟩ :=
    law γ (aux_sym_8675.aux_lem_16211 k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h_step_21241.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace aux_sym_2424 : ∀ a, (4 * N ^ 2 * n) • a ∈ auxDef_6338 _ → γ • π a = π (U a) :=
    fun a h => aux_sym_2424 a h ()
  have aux_sym_2332 := X.aux_sym_7835.aux_sym_2332 2 le_rfl
  have up {m n : ℕ} {a : auxDef_12653 (Fin g)} (d : m ∣ n) (h : m • a ∈ auxDef_6338 _) :
    n • a ∈ auxDef_6338 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ auxDef_6338 _) : U a - a ∈ auxDef_6338 _ :=
    aux_sym_8675.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← aux_sym_2424 a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (aux_ne_zero_lem_279 aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) :
    auxDef_6720 m X.Ω (aux_sym_10426 a) b = c * e (auxDef_12635 m ε θ a b) := by
    rw [← aux_eq_lem_6559, auxDef_12635, auxDef_12635, map_mul, aux_sym_5355.ex, aux_sym_5355.aux_sym_5344,
      mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) :
    σ (auxDef_6720 N X.Ω (aux_sym_10426 a) b) = σ c / c * auxDef_6720 N X.Ω
    (aux_sym_10426 (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ :=
      eq_of_linear_map_lem_13 aux_sym_2332 N₀ (fun x h => one x (up ⟨2, by
        ring⟩ h)) (aux_mem_lem_1873 N₀ b)
    have aux_sym_5581 := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (aux_mem_lem_1873 N₀ b)
    have aux_sym_4055 : (4 * N ^ 2 * n) • N • a ∈ auxDef_6338 _ := by rw [smul_comm]; exact nsmul_mem q N
    have aux_sym_9551 := (aux_lem_9821 s one_ne_zero).aux_sym_5201 (N • U a + auxDef_8180 b) y y₁
    beta_reduce at aux_sym_9551
    rw [aux_sym_5355.aux_sym_5344, aux_sym_5355.aux_sym_5344, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at aux_sym_9551
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀,
      auxDef_12635, auxDef_12635, map_mul γ.1,
      (u₁ _ aux_sym_5581).2 _ aux_sym_4055, (u₁ _ (by rw [smul_add]; exact add_mem aux_sym_4055 aux_sym_5581)).1, map_add, map_nsmul, y₂,
        ← add_assoc, aux_sym_9551,
      ← mul_assoc, ← aux_sym_2332.add, ← mul_one (ε (auxDef_2073 (auxDef_8180 b) _)), ← y₃,
        ← aux_sym_2332.add]
    congr 4
    simp only [auxDef_2073, Prod.fst_add, Prod.snd_add, add_dotProduct,
      dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := aux_iff_lem_1042.1 (t.ker.1 (show j (aux_sym_10426 (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, aux_sym_2424 a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.aux_eq_lem_14488 (even_iff_two_dvd.2 (.trans (by
    decide) h_step_21241))] at key
  refine ⟨σ c / c * complexExpDef_7 (N ^ 2 * auxDef_850 a' (aux_sym_1429 l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, aux_eq_lem_15779 s, aux_eq_lem_15779 s,
    smul_eq_mul, mul_assoc]
  exact key b

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Module NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : aux_sym_280 g k C Γ)

theorem aux_sym_280.aux_lem_22708 {n : ℕ} (n₀ : n ≠ 0) :
    ∃ Y : aux_sym_280 g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : auxDef_5114 (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : auxDef_5114 (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.aux_sym_5808,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl,
      fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by
      rw [aux_eq_lem_14980, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • aux_sym_1429 l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, aux_sym_5811, period, law⟩ := X.conjugate σ
    refine ⟨F, aux_sym_5811, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q =>
      (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans
      (congrArg X.map (U.map_smul _ _))

theorem aux_sym_280.eq_zero_of_complex_lem_92 {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (matrixComplexDef_131 X.Ω a)) :
    (∀ z, u z = 0 → z ∈ auxDef_170 X.Ω) ∧ ∀ z ∈ auxDef_170 X.Ω, k • u z = 0 := by
  have aux_sym_745 (m : AuxNs257 g → ℤ) :
      matrixComplexDef_131 X.Ω (aux_sym_1429 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, matrixComplexDef_131]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.aux_sym_5808.complex_eq_lem_496
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (aux_sym_745 (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (aux_sym_745 m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem aux_sym_280.eq_zero_of_complex_lem_131 (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.aux_decl_183 b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : complexExpDef_7 (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← eq_of_complex_lem_295, eq_of_complex_lem_233 (t := 0) 1 (by push_cast; field_simp; ring),
      aux_eq_lem_15405]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * aux_sym_1156 M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.aux_sym_1519 M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨complexExpDef_7 (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast,
    ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : intermediateFieldDef_80} [NumberField K] {A : SchemeStruct7 K} {e : auxDef_6726 →+* ℂ}
    {F : AuxNs4899 A e g}
  {X : aux_sym_280 g k (AuxNs3789 A (e.comp (algebraMap K auxDef_6726))) (ringHomSubgroupDef (e '' K))}

omit [NumberField K] in
private theorem AuxNs4899.AuxNs151.finset_eq_zero_lem_12 (c : F.AuxNs151 X) {N : ℕ} (N₀ : N ≠ 0) :
    ∃ S : Finset auxDef_6726,
    ∀ σ : ringHomSubgroupDef (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 →
      X.action σ y = y := by
  obtain ⟨S, hS⟩ :=
    finset_eq_lem_53 (s := {P | N • P = 0})
    (aux_lem_23560 aux_lem_20477 (AuxNs4048.auxDef_3296 A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.aux_lem_28189 N₀ hy
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_83 e σ.1
  let s : auxDef_1946 K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.aux_eq_lem_11567 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem AuxNs4899.AuxNs151.aux_lem_15580 (c : F.AuxNs151 X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.AuxNs55 M B ω ∧ ∀ b, X.AuxNs5471 M B (κ • X.aux_decl_183 b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
        σ (κ * X.aux_decl_183 b x) = κ * X.aux_decl_183 b x := by
  obtain ⟨S, hS⟩ := c.finset_eq_zero_lem_12 (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.eq_zero_of_complex_lem_92 (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ :=
    AuxNs4048.number_field_alg_hom_eq_zero_of_matrix_lem (A := AuxNs4048.auxDef_3296 A) (u := F.exp) F.dim_eq
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩ X.aux_sym_5808 hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have aux_sym_5355 := eq ▸ Y.aux_sym_5355
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (ne_zero_of_matrix_complex_lem_14 X.aux_sym_5808 even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.aux_lem_7124 M₀ d aux_sym_5355 n₀ b (x := x) m₀
  have fin := X.eq_zero_of_complex_lem_131 M₀ d (aux_sym_1156 M X.Ω b₀)⁻¹
  generalize hW :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = (aux_sym_1156 M X.Ω b₀)⁻¹ * X.aux_decl_183 b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (aux_sym_1156 M X.Ω b₀)⁻¹ * X.aux_decl_183 b x ∈ W :=
    hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ :=
    complex_le_of_number_field_finrank_lem (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ :=
    ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image
    logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (aux_sym_1156 M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by
    omega)),
    (Set.encard_le_encard (by
      rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b =>
      ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl,
    ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.2 finrank_pos)))⟩

end AuxNs4304

end
