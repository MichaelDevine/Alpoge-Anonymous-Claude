import Proofs.MvPolynomial.MvpolyPolyDetNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs8
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_1874
open Filter Topology Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_7288
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 auxDef_2809 aux_sym_7103)
open aux_sym_9078.aux_sym_6091 (finsetCardDef_52 aux_sym_5701)
open aux_sym_9078.aux_sym_6091.R (aux_eq_lem_13595)
variable {g r M m G : ℕ}

def linearMapDef_78 (G : ℕ) : complexDef_360 G →L[ℂ] Fin G → Fin G → ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun v i j => sym v i j
    map_add' := fun v w => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.add_apply]; split_ifs <;> rfl
    map_smul' := fun c v => funext₂ fun i j => by
      simp only [sym, of_apply, Pi.smul_apply]; split_ifs <;> rfl }

theorem complex_analytic_lem_128 (v : complexDef_360 G) (i j) : AnalyticAt ℂ (fun v => sym v i j) v :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((linearMapDef_78 G).analyticAt v) i) j

theorem continuous_lem_37 {G' : ℕ} (f : Fin G' → Fin G) : Continuous fun v : complexDef_360 G => aux_sym_1184 ((sym v).submatrix f f) :=
  continuous_pi fun _ => continuous_iff_continuousAt.2 fun v => (complex_analytic_lem_128 v _ _).continuousAt

theorem aux_lem_22877 (aux_sym_1247 : AuxNs459) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ) {T} (h : T ∈ aux_sym_10858 g r) :
    (den γ.1 T).det ≠ 0 ∧ aux_sym_47 γ.1 T ∈ aux_sym_10858 g r ∧ (∃ γ₀ : aux_sym_5458 g, aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_358 T)) ∧
      ∀ i j, (aux_sym_9323 (aux_sym_47 γ.1 T) i j).im = (aux_sym_9323 T i j).im := by
  obtain ⟨a1, -, a2, -⟩ := aux_sym_1112 g r
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := aux_sym_9946 g r
  obtain ⟨p, γ₀, -, -, e, -⟩ := a2 γ hγ
  obtain ⟨α, hα, b, c, hc, e'⟩ := ((a1 ℚ).1 _).1 p
  obtain rfl : aux_sym_345 γ₀.1 = α := by rw [← ((a1 ℚ).2.2 α hα b c).1, ← e', e]; rfl
  have k := (aux_sym_6691 _ h.2 (aux_sym_4028 T) _ (aux_sym_8407 T h).2.1).2.2.2.2 _ hα b c hc
  rw [show aux_sym_283 (submatrix T _ _) _ _ = T from (aux_sym_8407 T h).1, ← e', ← (aux_sym_1247 _).1, ← (aux_sym_1247 _).1] at k
  obtain ⟨c1, c2, -, aux_sym_10146, -⟩ := aux_sym_6691 _ (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 γ₀ h.2).1 (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T + aux_sym_4062 b) (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c +
    (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T))) ((aux_sym_8407 T h).2.1.add (((hc.map _).add (IsSymm.smul (by
      simp [IsSymm, aux_sym_6869, transpose_sub, transpose_mul, Matrix.mul_assoc, neg_add_eq_sub]) _)).map _))
  rw [← k] at c1 c2 aux_sym_10146
  exact ⟨by rw [aux_sym_5404 γ hγ, ← e]; exact (((aux_sym_1247 g).2.1 γ₀).2 _ h.2).1, c1, ⟨γ₀, c2⟩, fun i j => by simp [aux_sym_10146, aux_sym_267]⟩

theorem aux_sym_3790 (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_725 : aux_sym_5475.aux_sym_8014) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_8407 : aux_sym_10729) {𝒯} (b : DetComplexDerivStruct g r M 𝒯) :
    AuxNs882 (aux_sym_5353 g r M) {v | sym v ∈ aux_sym_10858 g r} fun v => aux_sym_2832.co M (sym v) := by
  have aux_sym_5420 : AnalyticOnNhd ℂ (fun v => aux_sym_2832.co M (sym v)) {v : complexDef_360 (g + r) | sym v ∈ aux_sym_10858 g r} := fun v aux_sym_6589 =>
    analyticAt_pi_iff.2 fun k => (((aux_sym_8407 g r).1 _ aux_sym_6589).2.2.1 _).comp_of_eq ((linearMapDef_78 _).analyticAt v) rfl
  have cs := fun v => ((aux_sym_4350 (g + r)).2.1 v).1
  have aux_sym_4960 := fun v => ((aux_sym_4350 (g + r)).2.1 v).2
  refine ⟨?_, aux_sym_5420, fun v aux_sym_6589 h => ((b.off _ aux_sym_6589).2 none).elim fun c hc => hc (congrFun h _), fun γ hγ v aux_sym_6589 => ?_,
    fun v aux_sym_6589 v' hv' p => (b.sep _ aux_sym_6589 _ hv' p).imp fun γ h => ⟨h.1, (cs v').symm.trans (congrArg aux_sym_1184 h.2)⟩,
    fun v aux_sym_6589 w s e => (cs w).symm.trans (congrArg aux_sym_1184 (b.aux_sym_8220 _ aux_sym_6589 _ s (aux_sym_4960 w) fun k => ?_)), ?_⟩
  · convert (aux_sym_725 g).1.preimage (continuous_lem_37 (Fin.castAdd r)) using 1
    ext v
    simp only [Set.mem_preimage, aux_sym_7103, aux_sym_10858, Set.mem_ofPred_eq, aux_sym_4960, true_and, aux_eq_lem_13595 ((aux_sym_4960 v).submatrix _)]
  · obtain ⟨p, q⟩ := (b.mem γ).1 hγ
    obtain ⟨a1, a2, -⟩ := aux_lem_22877 aux_sym_1247 aux_sym_1112 aux_sym_9946 p aux_sym_6589
    simp only [Set.mem_ofPred_eq, auxDef_2809, aux_eq_lem_13595 a2.1]
    exact ⟨a1, a2, q _ aux_sym_6589⟩
  · have := (hasDerivAt_pi.1 ((aux_sym_5420 v aux_sym_6589).differentiableAt.hasFDerivAt.hasLineDerivAt w) k).deriv
    simp only [show ∀ t : ℂ, sym (v + t • w) = sym v + t • sym w from fun t =>
      ((linearMapDef_78 _).map_add _ _).trans (congrArg _ ((linearMapDef_78 _).map_smul t w)), e] at this
    exact this
  · rintro v aux_sym_6589 _ ⟨s, s0, rfl⟩
    obtain ⟨⟨U, hU, h1⟩, h2⟩ := b.off _ aux_sym_6589
    choose c hc using h2
    obtain ⟨K, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := local_compact_nhds (eventually_all.2 fun k : {k // aux_sym_2832.co M (sym v) k ≠ 0} =>
      (continuousAt_apply k.1 (s • aux_sym_2832.co M (sym v))).eventually_ne (mul_ne_zero s0 k.2))
    obtain ⟨K', a1, a2, a3⟩ := b.proper K aux_sym_3657 fun x hx => ⟨⟨U, hU, Finset.prod_ne_zero_iff.2 fun c hc =>
      aux_sym_5555 hx ⟨_, Finset.prod_ne_zero_iff.1 h1 c hc⟩⟩, fun o => ⟨c o, aux_sym_5555 hx ⟨_, hc o⟩⟩⟩
    refine ⟨aux_sym_1184 '' K', Set.forall_mem_image.2 fun T hT => show sym (aux_sym_1184 T) ∈ _ from (aux_eq_lem_13595 (a1 hT).1).symm ▸ a1 hT,
      a2.image (continuous_pi fun p => by unfold aux_sym_1184; fun_prop), mem_of_superset aux_sym_5336 ?_⟩
    rintro _ hy v' hv' ⟨t, -, rfl⟩
    obtain ⟨γ, hγ, T, hT, e⟩ := a3 _ hv' t hy
    exact ⟨γ, hγ, _, ⟨T, hT, rfl⟩, by rw [auxDef_2809, aux_eq_lem_13595 (a1 hT).1, ← e, cs]⟩

def aux_sym_180 (v : Bool → complexDef_360 (g + r)) : complexDef_360 (aux_sym_4202 g r) := aux_sym_1184 (aux_sym_2836 (sym (v false)) (sym (v true)))

theorem aux_eq_lem_8271 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (v : Bool → complexDef_360 (g + r)) : sym (aux_sym_180 v) = aux_sym_2836 (sym (v false)) (sym (v true)) :=
  aux_eq_lem_13595 ((IsSymm.fromBlocks ((aux_sym_4350 _).2.1 _).2 transpose_zero ((aux_sym_4350 _).2.1 _).2).submatrix _)

theorem aux_eq_lem_10702 (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (v : Bool → complexDef_360 (g + r)) (j) : aux_sym_2646 j (aux_sym_180 v) = sym (v j) := by
  rw [aux_sym_2646, aux_eq_lem_8271 aux_sym_4350]
  ext a b
  cases j <;> simp [aux_sym_9982, aux_sym_2836]

theorem complex_analytic_lem_79 (v : Bool → complexDef_360 (g + r)) : AnalyticAt ℂ aux_sym_180 v := analyticAt_pi_iff.2 fun p => by
  have := fun j a b => (complex_analytic_lem_128 (v j) a b).comp_of_eq (analyticAt_pi_iff.1 (analyticAt_id (z := v)) j) rfl
  change AnalyticAt ℂ (fun v : Bool → complexDef_360 (g + r) => fromBlocks (sym (v false)) 0 0 (sym (v true))
    ((aux_sym_6586 g r g r).symm p.1.1) ((aux_sym_6586 g r g r).symm p.1.2)) v
  generalize (aux_sym_6586 g r g r).symm p.1.1 = a, (aux_sym_6586 g r g r).symm p.1.2 = b
  cases a <;> cases b
  exacts [this _ _ _, analyticAt_const, analyticAt_const, this _ _ _]

theorem aux_lem_17456 {N : ℕ} {A B : AuxNs196 (g + r) ℤ} (h : AuxNs1940 N (aux_sym_5776 A B) 1) :
    AuxNs1940 N (aux_sym_8626 A) 1 ∧ AuxNs1940 N (aux_sym_8626 B) 1 := by
  let e : aux_sym_6975 (g + r) ⊕ aux_sym_6975 (g + r) ≃ aux_sym_6975 (aux_sym_4202 g r) :=
    (Equiv.sumSumSumComm _ _ _ _).trans ((aux_sym_6586 g r g r).sumCongr (aux_sym_6586 g r g r))
  have k : ∀ i j, (N : ℤ) ∣ fromBlocks A 0 0 B i j - fromBlocks 1 0 0 1 i j := fun i j => by
    have : (N : ℤ) ∣ fromBlocks A 0 0 B (e.symm (e i)) (e.symm (e j)) - (1 : AuxNs196 _ ℤ).submatrix e e i j := h _ _
    rwa [e.symm_apply_apply, e.symm_apply_apply, submatrix_one_equiv, ← fromBlocks_one] at this
  rw [← submatrix_one (α := ℤ) _ (Sum.map_injective.2 ⟨Fin.castAdd_injective g r, Fin.castAdd_injective g r⟩)]
  exact ⟨fun i j => k (.inl _) (.inl _), fun i j => k (.inr _) (.inr _)⟩

theorem aux_sym_3228 (aux_sym_1247 : AuxNs459) (aux_sym_4350 : aux_sym_5475.aux_sym_2033) (aux_sym_1112 : auxDef_12460) (aux_sym_9946 : auxDef_13014) (aux_sym_629 : auxDef_5463) {Γ : Subgroup (aux_sym_5458 (g + r))}
    (h : ∀ γ ∈ Γ, AuxNs3229 γ) : ∃ φ : (Bool → Γ) →* aux_sym_5458 (aux_sym_4202 g r), Function.Injective φ ∧
      (∀ γ, (φ γ).1 = aux_sym_5776 (γ false).1.1 (γ true).1.1) ∧ ∀ γ (v : Bool → complexDef_360 (g + r)), (∀ j, sym (v j) ∈ aux_sym_10858 g r) →
        (den (φ γ).1 (sym (aux_sym_180 v))).det ≠ 0 ∧ auxDef_2809 (φ γ) (aux_sym_180 v) = aux_sym_180 fun j => auxDef_2809 (γ j) (v j) := by
  choose δ d1 d2 d3 using fun γ : Bool → Γ => (aux_sym_629 g r g r).2.1 _ _ (h _ (γ false).2) (h _ (γ true).2)
  refine ⟨MonoidHom.mk' δ fun a b => Subtype.ext ?_, fun a b e => ?_, d2, fun γ v aux_sym_6589 => ⟨?_, ?_⟩⟩
  · change _ = (δ a).1 * (δ b).1
    simp only [d2, aux_sym_5776, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rfl
  · have := fromBlocks_inj.1 ((reindex _ _).injective ((d2 a).symm.trans ((congrArg Subtype.val e).trans (d2 b))))
    exact funext fun j => Subtype.ext (Subtype.ext (j.rec this.1 this.2.2.2))
  · rw [aux_eq_lem_8271 aux_sym_4350]
    exact (aux_lem_22877 aux_sym_1247 aux_sym_1112 aux_sym_9946 (d1 γ) (((aux_sym_629 g r g r).1 _ _).1.2 ⟨aux_sym_6589 _, aux_sym_6589 _⟩)).1
  · have := fun j => aux_eq_lem_13595 (aux_lem_22877 aux_sym_1247 aux_sym_1112 aux_sym_9946 (h _ (γ j).2) (aux_sym_6589 j)).2.1.1
    simp only [auxDef_2809, aux_eq_lem_8271 aux_sym_4350, MonoidHom.mk'_apply, d3 γ _ (aux_sym_6589 _) _ (aux_sym_6589 _)]
    simp only [aux_sym_180, this]

theorem aux_sym_6938 {𝒯} (b : DetComplexDerivStruct g r M 𝒯) (hT : ∀ U ∈ 𝒯, U.card = 4 ^ g) : ∃ C : ℕ, ∀ T ∈ aux_sym_10858 g r,
    ∀ (P : aux_sym_3063 g r M → Prop) (β : ℝ), 1 ≤ β → (∃ U ∈ 𝒯, ∀ c ∈ U, P (none, c)) → (∀ o, ∃ c, P (o, c)) →
    (∀ c, P c → ∀ c', ‖aux_sym_2832.co M T c'‖ ≤ Real.exp β * ‖aux_sym_2832.co M T c‖) → ∀ i j, |(aux_sym_9323 T i j).im| ≤ C * β := by
  obtain ⟨C, H⟩ := b.aux_sym_6938
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨k * 4 ^ g, fun T h P β hβ ⟨U, hU, h1⟩ h2 h3 i j => ?_⟩
  replace h3 := fun c hc => (pi_norm_le_iff_of_nonneg (by positivity)).2 (h3 c hc)
  have e := le_self_pow₀ (Real.one_le_exp (zero_le_one.trans hβ)) (show 4 ^ g ≠ 0 by positivity)
  refine (H T h U hU (Real.exp β ^ 4 ^ g) (le_trans (by linarith [Real.add_one_le_exp β]) e) ?_
    (fun o => (h2 o).elim fun c hc => (h3 _ hc).trans (mul_le_mul e (norm_le_pi_norm (fun c => aux_sym_2832.co M T (o, c)) c)
      (norm_nonneg _) (by positivity))) i j).trans ?_
  · rw [← hT U hU, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c hc => h3 _ (h1 c hc)
  · rw [Real.log_pow, Real.log_exp, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem aux_sym_233 {A : Matrix (Fin r) (Fin r) ℝ} (h : A.IsSymm) {b t : ℝ} (hb : ∀ i j, |A i j| ≤ b) (ht : r * b < t) :
    (A + t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  refine .of_dotProduct_mulVec_pos (h.add (isSymm_one.smul t)) fun x hx => ?_
  have h1 : 0 < x ⬝ᵥ x := dotProduct_star_self_pos_iff.2 hx
  have h2 : -(r * b * (x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x := by
    have : -(r * b * (x ⬝ᵥ x)) = ∑ i, ∑ j, (-(b / 2) * (x i * x i) + -(b / 2) * (x j * x j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, dotProduct]
      ring
    rw [this]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    obtain ⟨a1, a2⟩ := abs_le.1 (hb i j)
    nlinarith [mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (x i + x j)), mul_nonneg (sub_nonneg.2 a2) (sq_nonneg (x i - x j))]
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  nlinarith [mul_pos (sub_pos.2 ht) h1]

theorem aux_sym_16 {I : aux_sym_6957 g r M m} {C X : ℕ} {t} {s : Fin m → ℂ} (h : Is I C X s t) (hC : 0 < C) (hz : s I.z ≠ 0) {β : ℝ}
    (hβ : 0 ≤ β) (hs : ∀ i, ‖s i‖ ≤ Real.exp β) (j : Bool) : ∃ (U : Finset (aux_sym_3063 g r M)) (μ : ℝ), finsetDef_90 U ∧ 0 ≤ μ ∧
      (∀ c ∈ U, s (cond j I.u' I.u c) ≠ 0 ∧ -((Fintype.card (aux_sym_3063 g r M) + 1) * β + μ / C) ≤
        Real.log ‖s (cond j I.u' I.u c)‖ + μ * (aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ) ∧ -((Fintype.card (aux_sym_3063 g r M) + 1) * β +
          X * |Real.log ‖s I.z‖|) ≤ Real.log ‖s (cond j I.u' I.u c)‖) ∧ ∀ c, s (cond j I.u' I.u c) ≠ 0 →
      Real.log ‖s (cond j I.u' I.u c)‖ + μ * (aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ) ≤ (Fintype.card (aux_sym_3063 g r M) + 1) * β + μ / C := by
  classical
  have l : ∀ i, s i ≠ 0 → Real.log ‖s i‖ ≤ β := fun i h => (Real.log_le_iff_le_exp (norm_pos_iff.2 h)).2 (hs i)
  have lm : ∀ {a b : ℂ}, a ≠ 0 → b ≠ 0 → Real.log ‖a * b‖ = Real.log ‖a‖ + Real.log ‖b‖ := fun a b => by
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 a) (norm_ne_zero_iff.2 b)]
  have K := mul_nonneg (Fintype.card (aux_sym_3063 g r M)).cast_nonneg hβ
  have K' := mul_nonneg X.cast_nonneg (abs_nonneg (Real.log ‖s I.z‖))
  obtain ⟨U, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · obtain ⟨i, e⟩ : ∃ i, s i * ∏ c ∈ U, s (cond j I.u' I.u c) = 1 := j.rec ⟨_, h.2.1⟩ ⟨_, h.2.2.1⟩
    have n := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    refine ⟨U, 0, h.1, le_rfl, fun c hc => ⟨n c hc, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
    have e1 := lm (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e)
    rw [e, norm_one, Real.log_one, norm_prod, Real.log_prod fun c hc => norm_ne_zero_iff.2 (n c hc),
      ← Finset.add_sum_erase _ _ hc] at e1
    have e2 := ((Finset.sum_le_card_nsmul (U.erase c) _ _ fun c hc => l _ (n c (Finset.mem_of_mem_erase hc))).trans
      (nsmul_le_nsmul_left hβ (Finset.card_le_univ _))).trans_eq (nsmul_eq_mul _ _)
    constructor <;> linarith [l _ (left_ne_zero_of_mul_eq_one e), zero_div (C : ℝ)]
  · obtain ⟨-, h1, hX, -, h2, h3, h4, ⟨U, h5, aux_sym_10106⟩, -, N, h7⟩ := h
    simp only [show ∀ c, s (cond j I.u' I.u c) = s (I.u c) from fun c => j.rec rfl (h2 c)]
    have a1 : (1 : ℝ) ≤ a (none, c₁) := Nat.one_le_cast.2 h1
    have k : ∀ c ∉ Z, s (I.u c) ≠ 0 ∧ |a (none, c₁) * Real.log ‖s (I.u c)‖ - a c * Real.log ‖s I.z‖| ≤ β :=
      fun c hc => by
        obtain ⟨e1, e2⟩ := h4 c hc
        have n1 := left_ne_zero_of_mul_eq_one e2
        have aux_sym_6544 := right_ne_zero_of_mul_eq_one e2
        have aux_sym_7858 := lm (pow_ne_zero (a c) hz) n1
        have aux_sym_755 := lm n1 aux_sym_6544
        rw [← e1, norm_pow, norm_pow, Real.log_pow, Real.log_pow] at aux_sym_7858
        rw [e2, norm_one, Real.log_one] at aux_sym_755
        exact ⟨ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ hz) n1),
          abs_le.2 ⟨by linarith [l _ aux_sym_6544], by linarith [l _ n1]⟩⟩
    have d := fun c (hc : c ∈ U) => Finset.disjoint_left.1 aux_sym_10106 hc
    obtain z | z := le_total 0 (Real.log ‖s I.z‖)
    · refine ⟨U, 0, h5, le_rfl, fun c hc => ⟨(k c (d c hc)).1, ?_⟩, fun c hc => by linarith [l _ hc, zero_div (C : ℝ)]⟩
      have := le_of_mul_le_mul_left (a := (a (none, c₁) : ℝ)) (b := -β) (c := Real.log ‖s (I.u c)‖) (by
        nlinarith [(abs_le.1 (k c (d c hc)).2).1, mul_nonneg (a c).cast_nonneg z]) (by linarith)
      constructor <;> linarith [zero_div (C : ℝ)]
    · have C0 : (0 : ℝ) < C := Nat.cast_pos.2 hC
      have k' : ∀ c ∉ Z, |Real.log ‖s (I.u c)‖ + N * -Real.log ‖s I.z‖ * (aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ)| ≤
          β + N * -Real.log ‖s I.z‖ / C := fun c hc => by
        have e : |(a c : ℝ) - N * a (none, c₁) * (aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ)| ≤ N / C :=
          (le_div_iff₀' C0).2 (by exact_mod_cast h7 c hc)
        refine (le_mul_of_one_le_left (abs_nonneg _) (a1.trans (le_abs_self _))).trans ?_
        refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add (k c hc).2 (((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right e (abs_nonneg _))).trans_eq (by rw [abs_of_nonpos z, div_mul_eq_mul_div]))))
        rw [← abs_mul]
        congr 1
        ring
      exact ⟨U, _, h5, mul_nonneg N.cast_nonneg (neg_nonneg.2 z), fun c hc => ⟨(k c (d c hc)).1, by
        linarith [(abs_le.1 (k' c (d c hc))).1], le_trans (by linarith) (le_of_mul_le_mul_left
          (a := (a (none, c₁) : ℝ)) (b := -(β + X * |Real.log ‖s I.z‖|)) (by
            have := mul_le_mul_of_nonpos_right (Nat.cast_le.2 (hX c)) z
            have := mul_nonneg (sub_nonneg.2 a1) (add_nonneg hβ K')
            rw [abs_of_nonpos z] at this ⊢
            linarith [(abs_le.1 (k c (d c hc)).2).1]) (by linarith))⟩, fun c hc => by linarith [(abs_le.1 (k' c fun h => hc (h3 c h))).2]⟩

theorem aux_sym_277 (aux_sym_9946 : auxDef_13014) (aux_sym_8407 : aux_sym_10729) {𝒯} (b : DetComplexDerivStruct g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ finsetCardDef_52 U) : ∃ C C' : ℕ, 0 < C ∧
    ∀ (I : aux_sym_6957 g r M m) X t (s : Fin m → ℂ) (β t' : ℝ) (j : Bool) c₀, ∀ T ∈ aux_sym_10858 g r, Is I C X s t → s I.z ≠ 0 → 1 ≤ β →
      (∀ i, ‖s i‖ ≤ Real.exp β) → aux_sym_2832.co M T c₀ ≠ 0 → F.aux_sym_138 (aux_sym_2832.co M) c₀ T = s ∘ cond j I.u' I.u → C' * β ≤ t' →
      ((aux_sym_9323 T).map im + t' • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨C, H⟩ := aux_sym_6938 b fun U hU => ((hT U).1 hU).1
  refine ⟨8 * (r * C) + 1, 2 * (r * C) * (Fintype.card (aux_sym_3063 g r M) + 1) + 1, Nat.succ_pos _,
    fun I X t s β t' j c₀ T h hI hz hβ hs h0 e ht => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, aux_sym_8753⟩, aux_sym_10939⟩, hμ, u4, h_step_45198⟩ := aux_sym_16 hI (Nat.succ_pos _) hz (zero_le_one.trans hβ) hs j
  have aux_sym_4960 := ((aux_sym_9946 g r).1 T h).2.1.add (isSymm_one.smul (-(Complex.I * (μ / Real.pi : ℝ))))
  obtain ⟨a1, a2, a3, aux_sym_6438, -⟩ := (aux_sym_9946 g r).2.1 (aux_sym_358 T) h.2 (aux_sym_4028 T) _ aux_sym_4960
  generalize aux_sym_283 _ _ _ = T' at a1 a2 a3 aux_sym_6438
  have n : ∀ c, ‖aux_sym_2832.co M T' c‖ = ‖aux_sym_2832.co M T c₀‖ * (‖s (cond j I.u' I.u c)‖ *
      Real.exp (μ * (aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ))) := fun c => by
    rw [← mul_assoc, ← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.aux_sym_138, mul_div_cancel₀ _ h0,
      (((aux_sym_8407 g r).1 T h).2.2.2 M c).1, (((aux_sym_8407 g r).1 T' a1).2.2.2 M c).1, a2, a3, aux_sym_6438, add_mulVec, dotProduct_add,
      add_div, AuxNs6879.aux_lem_32162, ← mul_assoc, norm_mul, AuxNs6879.aux_lem_1349, smul_mulVec, one_mulVec, dotProduct_smul,
      show (fun j => (aux_sym_317 c.1 j : ℂ)) ⬝ᵥ (fun j => (aux_sym_317 c.1 j : ℂ)) = (((aux_sym_317 c.1 ⬝ᵥ aux_sym_317 c.1 : ℚ) : ℝ) : ℂ) by
        simp [dotProduct]]
    congr 2
    simp only [smul_eq_mul, neg_mul, mul_assoc, ← ofReal_mul, div_ofNat_im, neg_im, I_mul_im, ofReal_re]
    field_simp
  obtain ⟨γ, hγ⟩ : ∃ γ, (Fintype.card (aux_sym_3063 g r M) + 1) * β + μ / (8 * (r * C) + 1 : ℕ) = γ := ⟨_, rfl⟩
  have q : 0 ≤ μ / (8 * (r * C) + 1 : ℕ) := by positivity
  have K := mul_nonneg (Fintype.card (aux_sym_3063 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have := aux_sym_233 (aux_sym_4960.map im) (t := μ / Real.pi + t') (aux_sym_6438 ▸ H T' a1 (· ∈ U) (γ + γ) (by linarith) ⟨U₀, (hT _).2 u1, aux_sym_8753⟩ aux_sym_10939
    fun c hc c' => by
      rw [n, n, mul_left_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases h' : s (cond j I.u' I.u c') = 0
      · rw [h', norm_zero, zero_mul]; positivity
      rw [← Real.exp_log (norm_pos_iff.2 h'), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1)]
      simp only [← Real.exp_add, Real.exp_le_exp]
      linarith [(u4 c hc).2.1, h_step_45198 c' h']) (by
      have aux_sym_1323 : μ / 4 ≤ μ / Real.pi := div_le_div_of_nonneg_left hμ Real.pi_pos Real.pi_le_four
      have aux_sym_1492 := mul_div_cancel₀ μ (show ((8 * (r * C) + 1 : ℕ) : ℝ) ≠ 0 by positivity)
      rw [← hγ]
      generalize μ / (8 * (r * C) + 1 : ℕ) = y at q aux_sym_1492
      push_cast at ht aux_sym_1492
      linarith)
  convert this using 1
  ext a b
  simp only [Matrix.add_apply, map_apply, Matrix.smul_apply, one_apply, add_im]
  split_ifs <;> simp [-ofReal_div]

theorem both {𝒯} (b : DetComplexDerivStruct g r M 𝒯) (hT : ∀ U, U ∈ 𝒯 ↔ finsetCardDef_52 U) : ∃ C' : ℝ,
    ∀ (I : aux_sym_6957 g r M m) C X t (s : Fin m → ℂ) (β β' : ℝ) (j : Bool) c₀, ∀ T ∈ aux_sym_10858 g r, Is I C X s t → 0 < C →
      s I.z ≠ 0 → 1 ≤ β → (∀ i, ‖s i‖ ≤ Real.exp β) → aux_sym_2832.co M T c₀ ≠ 0 →
      F.aux_sym_138 (aux_sym_2832.co M) c₀ T = s ∘ cond j I.u' I.u → |Real.log ‖s I.z‖| ≤ β' →
      ∀ i i', |(aux_sym_9323 T i i').im| ≤ C' * (β + X * β') := by
  obtain ⟨C', H⟩ := aux_sym_6938 b fun U hU => ((hT U).1 hU).1
  refine ⟨C' * (Fintype.card (aux_sym_3063 g r M) + 2), fun I C X t s β β' j c₀ T h hI hC hz hβ hs h0 e hl => ?_⟩
  obtain ⟨U, μ, ⟨⟨U₀, u1, aux_sym_8753⟩, aux_sym_10939⟩, -, u4, -⟩ := aux_sym_16 hI hC hz (zero_le_one.trans hβ) hs j
  have n : ∀ c, ‖aux_sym_2832.co M T c‖ = ‖aux_sym_2832.co M T c₀‖ * ‖s (cond j I.u' I.u c)‖ := fun c => by
    rw [← norm_mul, ← show _ = s (cond j I.u' I.u c) from congrFun e c, F.aux_sym_138, mul_div_cancel₀ _ h0]
  have K := mul_nonneg (Fintype.card (aux_sym_3063 g r M)).cast_nonneg (zero_le_one.trans hβ)
  have K1 := mul_le_mul_of_nonneg_left hl X.cast_nonneg
  have K2 := mul_nonneg X.cast_nonneg ((abs_nonneg _).trans hl)
  have aux_sym_5953 := mul_nonneg (Fintype.card (aux_sym_3063 g r M)).cast_nonneg K2
  rw [mul_assoc]
  refine H T h (· ∈ U) _ (by linarith) ⟨U₀, (hT _).2 u1, aux_sym_8753⟩ aux_sym_10939 fun c hc c' => ?_
  rw [n c, n c', mul_left_comm (Real.exp _), ← Real.exp_log (norm_pos_iff.2 (u4 c hc).1), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left ((hs _).trans (Real.exp_le_exp.2 (by linarith [(u4 c hc).2.2])))
    (norm_nonneg _)

end aux_sym_2832.aux_sym_1874
