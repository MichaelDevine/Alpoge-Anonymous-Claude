import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
variable {n l : ℕ} [Fact l.Prime] {D : AuxStruct54} {C : D.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} {R : AuxNs6127 C k y} {σ : aux_sym_2949 k}

theorem aux_sym_1023 {g : aux_sym_5046 n ℚ_[l]} (h : ‖g - 1‖ ≤ ‖(l : ℚ_[l])‖) (j : ℕ) : ‖g ^ l ^ j - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have p := ih.trans (pow_le_of_le_one aux_sym_6612.le aux_decl_167.le j.succ_ne_zero)
    obtain ⟨c, d, e⟩ := aux_le_lem_9885 (p.trans aux_decl_167.le) l
    rw [add_sub_cancel] at e
    rw [pow_succ l, pow_mul, e, add_assoc, add_sub_cancel_left, pow_succ', ← Nat.cast_smul_eq_nsmul ℚ_[l]]
    exact aux_sym_6326 ((norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left ih aux_sym_6612.le))
      ((norm_mul_le _ _).trans (mul_le_mul (d.trans p) ih (norm_nonneg _) aux_sym_6612.le))
theorem aux_lem_30180 {P N j : ℕ} (h : σ ∈ B.K R P) (o : 0 < N) (d : N ∣ P ^ j) : σ ^ N ∈ B.K R N := fun l _ => by
  obtain ⟨i, m, a, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.ne' l (Fact.out : l.Prime).ne_one
  rw [map_one, Nat.cast_mul, norm_mul, aux_sym_9727 a, mul_one, Nat.cast_pow, norm_pow, aux_sym_8874 (by positivity)]
  rcases i with _ | i
  · exact aux_sym_3742 (norm_le_lem_183 (B.aux_sym_5702 R l _)).1 aux_decl_242
  · have := (aux_sym_1023 (((aux_sym_8874 (norm_nonneg _)).1 (map_one (R.ϱ l) ▸ h l)).trans (norm_le_lem_298 ((Fact.out : l.Prime).dvd_of_dvd_pow
      (((dvd_pow_self l i.succ_ne_zero).mul_right _).trans d)))) (i + 1)).trans (pow_le_pow_of_le_one aux_sym_6612.le aux_decl_167.le (Nat.le_succ _))
    rw [map_pow, pow_mul]
    exact (norm_le_lem_315 (this.trans (pow_le_one₀ aux_sym_6612.le aux_decl_167.le)) m).trans this
theorem aux_eq_lem_283 {u} {g : aux_sym_5046 D.n ℚ_[l]} (m : C.AuxNs1714 σ.1 y y u) (h : AuxNs6770 u g) : g = R.ϱ l σ :=
  tendsto_nhds_unique h (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => by
    rw [norm_sub_rev, show (u (l ^ j)).map Int.cast = aux_sym_274 (aux_sym_3395 (u (l ^ j))) from (aux_eq_lem_12512 _).symm]
    exact ((aux_sym_8874 (norm_nonneg _)).1 ((R.lim σ u m l).2 _ (pow_pos (Fact.out : l.Prime).pos j))).trans (norm_le_lem_229 dvd_rfl)) aux_sym_638))
theorem aux_decl_456 {V : aux_sym_6650 n ℚ_[l]} {A : aux_sym_5046 n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := Submodule.map_le_iff_le_comap.2 s
  obtain ⟨E, hE⟩ : ∃ E : V.map A.mulVecLin ≃ₗ[ℚ_[l]] V.map A.mulVecLin, ∀ x, (E x).1 = A *ᵥ x.1 := ⟨.ofInjectiveEndo
    (A.mulVecLin.restrict fun x m => ⟨x, le m, rfl⟩) ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, x, m, rfl⟩ e; exact Subtype.ext (h x m (congrArg Subtype.val e)))), fun _ => rfl⟩
  let Z := (E.symm.toLinearMap ∘ₗ E.symm.toLinearMap ∘ₗ A.mulVecLin.restrict (p := V) fun x m => ⟨x, m, rfl⟩).toContinuousLinearMap
  refine ⟨max 1 ‖Z‖, le_max_left _ _, fun x m => ⟨Z ⟨x, m⟩, le (Subtype.mem _), (Z.le_opNorm ⟨x, m⟩).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩⟩
  rw [mulVec_sub, ← hE, ← hE, sub_eq_zero]
  exact (congrArg Subtype.val ((congrArg E (E.apply_symm_apply _)).trans (E.apply_symm_apply ⟨_, x, m, rfl⟩))).symm
variable (R) in
def aux_sym_5668 (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (e : aux_sym_5046 D.n ℂ) (K : AuxStruct297) (𝔰 : aux_sym_6650 D.n ℂ) (N : ℕ) (s : aux_sym_2949 k) (ω : aux_sym_5046 D.n ℂ) : Prop :=
  ∀ p (v : AuxNs5604 p) (σ : aux_sym_2949 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → auxDef_5209 C y U t v E x w 𝔱 δ₀ → AuxNs34 p M → N ∣ M →
    aux_sym_10419 D.L e (aux_sym_9701 (aux_sym_3395 (w M).1))⁻¹ ∧ ∃ τ ∈ aux_sym_2949 K, ∃ g ∈ AuxNs2478 D.L e, aux_sym_9790 D.L e 𝔰 (aux_sym_4369 e 𝔱) τ ω ((aux_sym_9701 (aux_sym_3395 (w M).1))⁻¹ * g * 1)
theorem aux_sym_62 (aux_sym_8248 : primeComplexDef_5) (ap : AuxNs3054) (h_step_16795 : normDef_25) (aux_sym_4826 : auxDef_146) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (ta : aux_sym_9778) (sl : auxDef_11408) {U t B₀ e 𝔰 ω} {K K' : AuxStruct297}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, aux_sym_9275 x ∈ aux_decl_27 l C k y) (G : aux_sym_11009 D y U t B₀) (aux_sym_1372 : aux_sym_2561 D (aux_sym_251 D U)) (F : aux_sym_1505 D U e) (aux_sym_741 : aux_sym_7490 D.L e 𝔰)
    (m : ω ∈ aux_sym_3053 D.L e 𝔰) (fd : FiniteDimensional ℚ K') (aux_sym_2730 : K ≤ K') (eK : ∀ i j, e i j ∈ K') (aux_sym_9204 : ∀ ν ∈ aux_sym_273 D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (aux_sym_2837 : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (aux_sym_2949 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, aux_sym_5668 R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨aux_sym_10448, -, -, sc, aux_sym_5923, -⟩ := (st D U y G.aux_sym_3986.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, h_step_20353, aux_sym_8942, aux_sym_2468, aux_sym_7769, m₀, z₀, g₀, i₀, t₀⟩ := (aux_sym_8248 D.n).choose_spec D.L e 𝔰 (det_ne_zero_lem_7 D.mem) aux_sym_10448 aux_sym_741 ω m K' r fd aux_sym_2837 eK aux_sym_9204
  obtain ⟨a, aux_sym_2268, m₁, z₁⟩ : ∃ a : aux_sym_3583 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ h_step_20353 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ h_step_20353 := by
    obtain ⟨j, hj⟩ := (aux_decl_442 (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, aux_eq_lem_2917 (κ := ν.κ) _ a₀ ▸ h_step_20353.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [aux_eq_lem_2917, aux_sym_8511, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ aux_sym_7933))
  choose e' he using fun i j => aux_sym_2468 _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, aux_sym_6617⟩ : ∃ V : aux_sym_6650 D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← aux_lem_126]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have aux_sym_1632 : ∀ b, π *ᵥ b ∈ V := fun b => by rw [aux_sym_6617, aux_lem_126, mulVec_mulVec, aux_sym_10448.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [aux_sym_6617, Lie.aux_sym_1028, complex_eq_lem_470, mulVec_mulVec, ← aux_sym_10448.2.2.1 _ ((aux_sym_6617 a).1 p), ← mulVec_mulVec, (aux_sym_6617 b).1 q]
  have A₀ := aux_lem_27747 i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have aux_sym_9279 : a ∈ V := by rw [aux_sym_6617, ← e₀]; exact aux_sym_8927 A₀ ((aux_sym_741.1 _).1 p₀).1
  have h_step_33612 : ∀ b ∈ V ⊓ aux_sym_6806 D.L a, ν.κ ∘ b ∈ h_step_20353 := fun b q => z₁ _ ((aux_sym_6617 b).1 q.1) ((complex_eq_lem_470 _ _).symm.trans (aux_sym_5270.2 q.2))
  obtain ⟨β, aux_sym_8407, hβ⟩ := aux_decl_456 (sV a aux_sym_9279) fun x p q => by
    have i := aux_lem_11732 A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (aux_sym_6996 A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, aux_sym_8927 i ((aux_sym_6617 x).1 p), complex_eq_lem_470, complex_eq_lem_285 i ((aux_sym_6617 a).1 aux_sym_9279) ((aux_sym_6617 x).1 p), j]
    have := aux_eq_zero_lem_340 (aux_sym_741.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a aux_sym_9279 x p), aux_sym_5270.2 q, mulVec_zero])
    exact aux_sym_5270.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, aux_sym_4537, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, aux_sym_5128 D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.mem_of_submodule_alg_hom_lem_5 (B := ℂ) (le_of_complex_lem_51 (U := U) (fun b q => ?_) (aux_sym_5923.ge ⟨_, (aux_sym_6617 a).1 aux_sym_9279⟩))
    rw [← aux_sym_5119 (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (mem_of_submodule_complex_lem_5 _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, h_step_6235, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, aux_lem_126, B.eq_of_ring_hom_prime_lem_2, mulVec_mulVec, hz, smul_mulVec, ← aux_lem_126]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, aux_iff_lem_440.2 f⟩,
      aux_eq_lem_283 (R := R) (σ := ⟨ρ, aux_iff_lem_440.2 f⟩) mk lm ▸ h_step_6235⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, aux_sym_8942, fun G₀ aux_sym_9982 => ?_⟩
  have := aux_sym_6612 (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.aux_sym_5702 R l) aux_sym_9982 x₀ aux_sym_4537 (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := ((aux_decl_442 (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M aux_sym_8367 cn h lv aux_sym_1133 => ?_⟩
  obtain ⟨W, -, aux_sym_2416, -, aux_sym_4648, h_step_39768⟩ := aux_decl_367 aux_sym_3262 st aux_sym_10007 R G aux_sym_1372 F aux_sym_8367 h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans aux_sym_1133) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.aux_sym_3986.1.1 F T le
  obtain ⟨a', c, h_step_6235, c0, h_step_11558⟩ := hs _ (B.aux_sym_5702 R l σ) fun i i' => ((B.aux_iff_lem_1851.2 cn l i i').trans (norm_le_lem_229 dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := h_step_16795 _ D.L l ⟨_, D.mem⟩ V β a aux_sym_9279 _ (aux_sym_1632 a') sV aux_sym_8407 aux_sym_2268 (fun b q b' q' => aux_sym_5270.1 (by
    obtain ⟨u, u1, aux_sym_8753⟩ := t₀.1.ge (h_step_33612 b q)
    obtain ⟨u', aux_sym_10939, u4⟩ := t₀.1.ge (h_step_33612 b' q')
    refine (complex_eq_lem_470 (κ := ν.κ) _ _).trans ?_
    rw [← aux_sym_8753, ← u4]
    exact (complex_eq_lem_285 A₀ ((aux_sym_741.1 _).1 u1).1 ((aux_sym_741.1 _).1 aux_sym_10939).1).symm.trans (by rw [((aux_sym_741.1 _).1 aux_sym_10939).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at h_step_11558
    nlinarith [mul_le_mul_of_nonneg_left (A.norm_le_lem_195 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have aux_sym_10943 := fun g (g1 : aux_sym_4774 D.L V g) => aux_lem_20997 (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    aux_eq_lem_10227 ν.κ b ▸ aux_sym_10448.2.2.1 _ ((aux_sym_6617 b).1 q)
  obtain ⟨x1, aux_sym_9368⟩ := h_step_39768 M lv
  have aux_sym_10936 := aux_sym_6996 aux_sym_2416.1.1.1
  rw [← B.eq_of_ring_hom_prime_lem_2 ν.κ]
  refine ⟨aux_lem_11732 x1.aux_sym_9766, τ, aux_iff_lem_440.2 fun b q => let ⟨c, u⟩ := aux_sym_2468 b (aux_sym_2730 q); u ▸ aux_sym_7769 c, _, mul_mem (mul_mem (x1.aux_sym_9570 aux_sym_4826 aux_sym_2416 (norm_sub_rev W _ ▸
    aux_sym_9368 ((pow_dvd_pow _ aux_sym_4350).trans aux_sym_1133))) ((aux_sym_10943 g g1).aux_sym_9570 aux_sym_4826 (aux_sym_10943 1 A.aux_lem_24415) (A.norm_le_lem_327 g1))) i₀, ?_⟩
  convert aux_lem_19013 aux_sym_7769 aux_sym_741 ca' A₀ t₀ (aux_sym_2416.aux_decl_130.mul (aux_sym_10943 g g1)) (le_of_complex_lem_51 fun b q => ?_) using 1
  · rw [← aux_lem_25977 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (aux_sym_6996 x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, aux_sym_10936.1, one_mulVec]⟩
  have u1 : a'' ∈ aux_sym_1211 l 𝔱 := (aux_sym_2826 T).le (aux_iff_lem_1028.2 (by
    have := aux_eq_zero_lem_641 h_step_6235 (aux_sym_4648 _ ((T.ker _).1.2 (aux_sym_6513 _)))
    rw [aux_sym_8511, smul_mulVec, smul_eq_zero_iff_right c0, ← aux_sym_10576.aux_sym_1028 aux_sym_2416.1.1.2] at this
    rw [aux_eq_lem_10312, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 aux_sym_2416.1.1.1).ne_zero this, neg_zero]))
  have aux_sym_8753 : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [aux_lem_126, aux_lem_126, mulVec_mulVec, mulVec_mulVec, aux_sym_2416.aux_sym_9766.2.1]
  have aux_sym_10939 := fun b (q : b ∈ aux_sym_1211 l 𝔱) => (ca'.1 _).1 ⟨_, aux_mem_lem_223 (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨aux_sym_1632 (W *ᵥ aux_sym_9275 b), aux_sym_5270.1 ((complex_eq_lem_470 (κ := ν.κ) _ _).trans (by
    rw [aux_sym_8753, aux_sym_8753]
    exact (complex_eq_lem_285 aux_sym_2416.aux_sym_9766 (aux_sym_10939 _ u1).1 (aux_sym_10939 _ (aux_mem_lem_783 q)).1).symm.trans ((congrArg _ ((aux_sym_10939 _ (aux_mem_lem_783 q)).2 _ ⟨_, aux_mem_lem_223 u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, h_step_33612 c' i, ?_⟩
  rw [mulVecLin_apply, ← aux_lem_126, ← mulVec_mulVec, show g *ᵥ c' = _ from j', aux_lem_126, aux_sym_8753, mulVec_mulVec, aux_lem_25977 aux_sym_2416.1.1.1, (aux_sym_6996 aux_sym_2416.aux_sym_9766.1).2,
    one_mulVec, aux_sym_5119]

theorem aux_sym_10406 (aux_sym_8248 : aux_sym_8136 → primeComplexDef_5) (ap : AuxNs3054) (h_step_16795 : normDef_25) (aux_sym_4826 : auxDef_146) (aux_sym_1282 : auxDef_13874) (wf : AuxNs406) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (ta : aux_sym_9778) (sl : auxDef_11408)
    (S : aux_sym_10109) : auxDef_13633 S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ aux_sym_10199 G e K G₀ F fd aux_sym_9982 => ?_⟩
  by_cases h : ∃ p, ∃ v : AuxNs5604 p, ∃ E x w 𝔱 δ₀, auxDef_5209 (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, aux_sym_741, -, -, aux_sym_8653, sF⟩ := sl D U y e 𝔱 _ z f d G.aux_sym_3986.1.1 F T le
  have aux_sym_10448 := ((st D U y G.aux_sym_3986.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, aux_sym_9003, aux_sym_5928⟩, -⟩ := (wf D.n).choose_spec D.L e _ (det_ne_zero_lem_7 D.mem) aux_sym_10448 aux_sym_741
  haveI := (aux_sym_4696 T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (aux_sym_2949 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, aux_sym_5668 R U t e K (aux_sym_4369 e 𝔱) N s ω := by
    clear aux_sym_5928
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r aux_sym_6612
      obtain ⟨l, lp, aux_sym_8942, a⟩ := aux_sym_62 (R := R) (aux_sym_8248 ch) ap h_step_16795 aux_sym_4826 aux_sym_3262 aux_sym_10007 st ta sl (rk D y k U aux_sym_10199 G.aux_sym_3986.1) G (ty D U y G.aux_sym_3986.1).1 F aux_sym_741 (aux_sym_9003 (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (aux_sym_8653 i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) aux_sym_6612
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => aux_sym_9003 (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos aux_sym_6612 lp.pos)
      have aux_sym_9284 := Nat.mul_pos lp.pos P0
      refine ⟨l * P, aux_sym_9284, (lp.coprime_iff_not_dvd.2 aux_sym_8942).mul_left cp.coprime_mul_right_right, fun G₀ aux_sym_9982 => ?_⟩
      obtain ⟨j, g, aux_sym_9945, hg⟩ := a _ (Subgroup.index_inf_ne_zero aux_sym_9982 (B.aux_ne_zero_lem_1136 R aux_sym_9284).1)
      obtain ⟨N, i, aux_sym_2809, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero aux_sym_9982 (B.aux_ne_zero_lem_1136 R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left aux_sym_2809)
      have p1 := zpow_mem (aux_lem_30180 aux_sym_9945.2 (Nat.pos_of_dvd_of_pos aux_sym_2809 (pow_pos P0 i)) (aux_sym_2809.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (aux_lem_30180 aux_sym_9945.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have aux_sym_838 : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (aux_sym_2809.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem aux_sym_9945.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv aux_sym_1133 => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans aux_sym_1133)
        rw [aux_sym_838]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.aux_sym_8480 (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.aux_sym_8480 (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans aux_sym_1133)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, aux_sym_2809, s, ms, hs⟩ := a G₀ aux_sym_9982
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos aux_sym_2809 (pow_pos P0 j), fun p v σ E x w h_step_6848 δ₀ q n c h => fin aux_sym_1282 aux_sym_10448 aux_sym_741 aux_sym_5928 fun ω m =>
    ⟨aux_lem_6769, hs ω m p v σ E x w h_step_6848 δ₀ _ q (B.aux_iff_lem_1851.1 c) h (aux_sym_862 v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end aux_sym_6671.aux_sym_3065.aux_sym_2249
