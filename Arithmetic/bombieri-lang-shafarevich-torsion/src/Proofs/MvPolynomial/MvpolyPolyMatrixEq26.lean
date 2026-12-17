import Proofs.Matrix.MatrixZmodComplexEq3
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem3
import Proofs.Valuation.ValuationMatrixLocalRingLe
import Proofs.Measure.MeasureIntermediateFieldMvpolyEqZero
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 aux_sym_7103 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809 aux_sym_10930)
open aux_sym_9078.aux_sym_3096 (IC aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)
variable {g M m n : ℕ}

theorem aux_eq_lem_4983 (hM : 0 < M) (h4 : 4 ∣ M) (b : AuxStruct24 g) : ∃ (c : aux_sym_6119 g M) (b₀ k : AuxStruct24 g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem aux_eq_lem_15416 {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : AuxStruct24 g → F} (S : aux_sym_10109 (2 * l) ζ u) (b k : AuxStruct24 g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.aux_sym_5201 (l • b) k]; congr 1; module⟩
theorem aux_eq_lem_15874 (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : aux_sym_6119 g M} {b : AuxStruct24 g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : aux_sym_3628 g) : aux_sym_3191 (2 * l) τ ((l : ℤ) • b) = aux_sym_9136 M τ c := by
  rw [aux_sym_3191, aux_sym_9136]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem aux_eq_lem_9114 (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : aux_sym_6119 g M} {b : AuxStruct24 g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : aux_sym_6119 g M) (τ : aux_sym_3628 g) : aux_decl_215 l c₀ τ ((l : ℤ) • b) = aux_sym_177 M c₀ τ c := by rw [aux_decl_215, aux_eq_lem_15874 hM hl h, aux_sym_177]
theorem aux_lem_27237 (H : auxDef_11178) {l : ℕ} (hl : 0 < l) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_10109 (2 * (l : ℤ)) (aux_sym_10798 (2 * l)) (aux_sym_3191 (2 * l) τ) ∧ aux_sym_1148 (2 * (l : ℤ)) (aux_sym_3191 (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem aux_lem_4344 (H : auxDef_11178) {l : ℕ} (hl : 0 < l) (c₀ : aux_sym_6119 g M) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_10109 (2 * (l : ℤ)) (aux_sym_10798 (2 * l)) (aux_decl_215 l c₀ τ) := by
  have : aux_decl_215 l c₀ τ = fun a => (aux_sym_9136 M τ c₀)⁻¹ * aux_sym_3191 (2 * l) τ a := by ext a; rw [aux_decl_215, div_eq_inv_mul]
  rw [this]; exact aux_sym_6397.aux_lem_15725 (aux_lem_27237 H hl hτ).1 _
theorem aux_mem_lem_1469 {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : AuxStruct24 g → F}
    (S : aux_sym_10109 (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : AuxStruct24 g) (c : aux_sym_6119 g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => aux_sym_3096.aux_iff_lem_1163.2 fun O _ => (O.valuation_le_one_iff _).1 (aux_sym_6397.aux_eq_lem_8904 _ S h0 k).le,
    fun a => aux_sym_3096.aux_iff_lem_1163.2 fun O hO => (O.valuation_le_one_iff _).1 (aux_sym_6397.aux_le_lem_2003 _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := aux_eq_lem_4983 hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := aux_eq_lem_15416 S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, aux_sym_6397.aux_eq_lem_8904 _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (aux_sym_3096.aux_iff_lem_1163.1 (h b c hc) O hO)

theorem mvpoly_alg_hom_iff_lem_5 {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ aux_sym_4464 T := by
  rw [aux_sym_3096.aux_sym_10118, aux_sym_3096.aux_iff_lem_386]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem mem_of_ring_hom_complex_lem_14 {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : aux_sym_4464 T →+* ℂ) {a : L} (h : a ∈ aux_sym_4464 T) :
    val φ a ∈ aux_sym_4464 fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := mvpoly_alg_hom_iff_lem_5.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (aux_sym_4464 T) fun x =>
    mvpoly_alg_hom_iff_lem_5.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (aux_sym_4464 T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((aux_sym_3096.aux_lem_9595 φ (aux_sym_3096.aux_sym_1568 T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine mvpoly_alg_hom_iff_lem_5.1 ⟨P, hP, ?_⟩
  rw [h2, aux_sym_3096.aux_lem_9595 φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem of_ring_hom_complex_lem_68 {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : AuxStruct7 g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : aux_sym_6522 g M} (h : Is I X ξ t) : Is I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← aux_sym_3096.aux_lem_14696 φ T fun c _ => hξ _, ← aux_sym_3096.aux_lem_585 φ (hξ _) (prod_mem fun c _ => hξ _), h2, aux_sym_3096.aux_lem_319]
    · rw [← aux_sym_3096.aux_lem_14696 φ T fun c _ => hξ _, ← aux_sym_3096.aux_lem_585 φ (hξ _) (prod_mem fun c _ => hξ _), h3, aux_sym_3096.aux_lem_319]
    · exact (congrArg (val φ) h4).trans (aux_sym_3096.aux_lem_432 φ (hξ _) (hξ _))
    · exact (aux_sym_3096.aux_lem_432 φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (aux_sym_3096.aux_lem_585 φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (aux_sym_10106 c hc)).trans (aux_sym_3096.aux_sym_290 φ), fun c hc => ⟨?_, ?_⟩, h_step_21241⟩
    · rw [← aux_sym_3096.aux_lem_531 φ (hξ _), ← aux_sym_3096.aux_lem_531 φ (hξ _), ← aux_sym_3096.aux_lem_585 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← aux_sym_3096.aux_lem_585 φ (hξ _) (hξ _), (h7 c hc).2, aux_sym_3096.aux_lem_319]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem aux_iff_lem_1464 : aux_sym_9484 r y f ↔ AnalyticOnNhd ℂ f AuxNs14 ∧ ∀ u ∈ AuxNs14, f u ∈ aux_sym_4464 (aux_sym_7026 r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => mvpoly_alg_hom_iff_lem_5.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, AuxNs6879.mvpoly_poly_eq_zero_lem_3
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => mvpoly_alg_hom_iff_lem_5.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (AuxNs6879.complex_deriv_lem_62.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem aux_lem_21917 (h : aux_sym_9484 r y f) (h' : aux_sym_9484 r y f') : aux_sym_9484 r y fun u => f u * f' u :=
  aux_iff_lem_1464.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((aux_iff_lem_1464.1 h).2 u hu) ((aux_iff_lem_1464.1 h').2 u hu)⟩
theorem aux_lem_17835 (h : aux_sym_9484 r y f) (h' : aux_sym_9484 r y f') : aux_sym_9484 r y fun u => f u - f' u :=
  aux_iff_lem_1464.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((aux_iff_lem_1464.1 h).2 u hu) ((aux_iff_lem_1464.1 h').2 u hu)⟩
theorem aux_lem_11374 (h : aux_sym_9484 r y f) (k : ℕ) : aux_sym_9484 r y fun u => f u ^ k :=
  aux_iff_lem_1464.2 ⟨h.1.pow k, fun u hu => pow_mem ((aux_iff_lem_1464.1 h).2 u hu) k⟩
theorem complex_lem_6 (q : ℚ) : aux_sym_9484 r y fun _ => (q : ℂ) := aux_iff_lem_1464.2 ⟨analyticOnNhd_const, fun _ _ => aux_sym_3096.aux_mem_lem_207 _ q⟩
theorem aux_lem_26034 (h : aux_sym_9484 r y f) (e : ∀ u ∈ AuxNs14, f u = f' u) : aux_sym_9484 r y f' :=
  aux_iff_lem_1464.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (aux_iff_lem_1464.1 h).2 u hu⟩
theorem aux_lem_30787 {q : ℚ} (h : complexTendstoNhdsDef_5 f q) (k : ℕ) : complexTendstoNhdsDef_5 (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← AuxNs6879.eq_of_complex_lem_256]; congr 2; push_cast; ring
theorem aux_decl_1015 : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem tendsto_nhds_lem_211 {q : ℚ} (h : complexTendstoNhdsDef_5 f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [AuxNs6879.aux_lem_1349, mul_assoc]
  have := (h.comp aux_decl_1015).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (AuxNs6879.aux_ne_zero_lem_866 _)
theorem tendsto_nhds_ne_zero_lem (h : complexTendstoNhdsDef_5 f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp aux_decl_1015).congr fun t => by simp [AuxNs6879.aux_eq_lem_5043]⟩
theorem tendsto_nhds_exists_lem_4 (pu : complexDef_549) (h : aux_sym_9484 r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ AuxNs14, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := tendsto_nhds_ne_zero_lem a; ⟨c, b⟩
    · exact ⟨0, tendsto_nhds_lem_211 a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((aux_decl_1015.eventually eventually_filter_mem_lem_5).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem aux_eq_lem_13595 {τ : aux_sym_3628 g} (h : τ.IsSymm) : sym (aux_sym_1184 τ) = τ := by
  ext i j; simp only [sym, aux_sym_1184, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem aux_eq_lem_569 (v : complexDef_360 g) : aux_sym_1184 (sym v) = v := by ext p; simp [sym, aux_sym_1184, p.2]
theorem tendsto_nhds_of_complex_lem_23 (aux_sym_1543 : auxDef_3082) {β : ℂ → complexDef_360 g} {b : complexDef_360 g} (h : AuxNs6770 β b) (x : aux_sym_6975 g → ℚ) :
    Tendsto (fun t : ℝ => aux_sym_5344 (sym (β (t * I))) x) atTop (𝓝 (aux_sym_5344 (sym b) x)) :=
  (aux_sym_1543 g x b h.1).continuousAt.tendsto.comp h.2

end aux_sym_9078.aux_sym_6091.R
