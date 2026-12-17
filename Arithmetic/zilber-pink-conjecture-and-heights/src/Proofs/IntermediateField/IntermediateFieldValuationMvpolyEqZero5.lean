import Proofs.MvPolynomial.MvpolyMatrixRingHomLt
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.aux_sym_2249
open Matrix Complex aux_sym_9078 Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809)
open aux_sym_9078.aux_sym_3096 (aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 AuxNs163 aux_sym_305 aux_sym_4240 aux_sym_4958)
open aux_sym_9078.aux_sym_6091 (AuxStruct24 aux_sym_251 aux_sym_10798 finsetCardDef_52 aux_sym_4569 aux_sym_5701 AuxNs32 mvpolyComplexDef_27 mvpolyOptionDef aux_sym_4323 subgroupFinsetCardDef AuxNs364 aux_sym_7026 aux_sym_907 aux_sym_81 aux_sym_9484 complexTendstoNhdsDef_5 aux_sym_83 eq_of_complex_lem_1012 aux_mem_lem_694)
variable {g r M m n : ℕ}
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_eq_zero_lem_1816 (η : AuxStruct24 g) (j : Fin r) : aux_decl_220 η (.inr (Fin.natAdd g j)) = 0 := by simp [aux_decl_220, aux_sym_7858]
theorem aux_lem_31880 {L : ℕ} {a : AuxStruct24 (g + r)} (h : aux_sym_5109 L a) (k : ℤ) (η : AuxStruct24 g) : aux_sym_8115 L ((4 : ℤ) • a + k • aux_decl_220 η) :=
  ⟨a, h, fun j => by simp [aux_eq_zero_lem_1816]⟩
theorem aux_eq_lem_9370 {L : ℕ} {a : AuxNs196 (g + r) ℤ} (h : AuxNs51 L a) (x : AuxStruct24 (g + r)) (j : Fin r) :
    (a *ᵥ x) (.inr (Fin.natAdd g j)) = x (.inr (Fin.natAdd g j)) := by
  change a _ ⬝ᵥ x = _
  rw [(h.2.2 j).1, single_dotProduct, one_mul]
theorem aux_iff_lem_1978 (hA : auxDef_5434) (lw : Lw g M) {γ : aux_sym_5458 (g + r)} (h : AuxStruct23 M γ) {L : ℕ} {x : AuxStruct24 (g + r)} :
    aux_sym_8115 L (γ.1 *ᵥ x) ↔ aux_sym_8115 L x := by
  have := (hA g r M lw (fun _ => ⟨0, aux_lt_lem_882 lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
  simp only [aux_sym_8115, aux_eq_lem_9370 this]
theorem aux_lem_22521 {l : ℕ} (q : ℕ) {a : AuxStruct24 (g + r)} (h : aux_sym_8115 l a) : aux_sym_8115 (l * q) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_mul, h2, mul_assoc]
  · simp only [Pi.smul_apply, smul_eq_mul, h3]; ring
theorem aux_eq_lem_6899 (l : ℕ) {q : ℕ} (hq : 0 < q) (c₀ : aux_sym_6119 g M) (T : aux_sym_3628 (g + r)) (a : AuxStruct24 (g + r)) :
    aux_sym_2578 (l * q) c₀ T ((q : ℤ) • a) = aux_sym_2578 l c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [aux_sym_2578, aux_sym_2578]; congr 2; ext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [← mul_assoc, mul_comm (q : ℚ), mul_div_mul_right _ _ this]

section
variable {E F F' : Type} [Field E] [Field F] [Field F'] (ι : E →+* F) (ι' : E →+* F') {O : ValuationSubring F}
  {O' : ValuationSubring F'} (h : ∀ a, ι a ∈ O ↔ ι' a ∈ O')
include h
theorem comap_lem_9 : (O.valuation.comap ι).IsEquiv (O'.valuation.comap ι') :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => by
    simp only [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, h]
theorem aux_lem_25877 (hA : auxDef_5434) (lw : Lw g M) {L : ℕ} {𝓗 : AuxNs196 (g + r) ℤ → Prop} (ω z : E) {U U' : AuxStruct24 (g + r) → F}
    {V V' : AuxStruct24 (g + r) → F'} (hU : ∀ x, aux_sym_8115 L x → (∃ e, ι e = U x ∧ ι' e = V x) ∧ ∃ e, ι e = U' x ∧ ι' e = V' x)
    {t : aux_sym_7292 g r M} (p : AuxStruct26 L 𝓗 (ι ω) (ι z) U U' O t) : AuxStruct26 L 𝓗 (ι' ω) (ι' z) V V' O' t := by
  have q := comap_lem_9 ι ι' h
  rcases t with t | t
  · obtain ⟨γ, h1, ⟨k, h2⟩, h3⟩ := p
    refine ⟨γ, h1, ⟨k, fun x hx => ?_⟩, h3⟩
    obtain ⟨a, a1, a2⟩ := (hU x hx).1
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := (hU _ ((aux_iff_lem_1978 hA lw h1).2 hx)).2
    have := h2 x hx
    rw [← a1, ← aux_sym_8407, ← map_pow, ← map_mul, ← map_sub] at this
    rw [← a2, ← aux_sym_6691, ← map_pow, ← map_mul, ← map_sub]
    exact q.lt_one_iff_lt_one.1 this
  · obtain ⟨N, s, h1, h2, h3, h4⟩ := p
    refine ⟨N, s, h1, h2, h3, fun a ha => ?_⟩
    obtain ⟨η, D, k, ⟨d0, d1⟩, d2⟩ := h4 a ha
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := (hU _ (aux_lem_31880 ha (2 * L) η)).2
    refine ⟨η, D, k, ⟨d0, ?_⟩, d2⟩
    rw [← aux_sym_8407, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀] at d1
    rw [← aux_sym_6691, ← map_pow, ← map_pow, ← map_zpow₀, ← map_zpow₀]
    exact q.eq_iff.1 d1
end

section
variable {G l : ℕ} {b : Bool} {x y z : AuxNs196 G ℤ}
theorem zmod_iff_lem_27 : AuxNs2139 l b x y ↔ ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ AuxNs6879.aux_sym_7793 l x = (s : ZMod l) • AuxNs6879.aux_sym_7793 l y :=
  exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => AuxNs6879.aux_iff_lem_1224.trans (by rw [AuxNs6879.aux_eq_lem_2107])
theorem aux_lem_8345 : AuxNs2139 l b x x := zmod_iff_lem_27.2 ⟨1, isCoprime_one_left, fun _ => rfl, by simp⟩
theorem aux_lem_7023 (h : AuxNs2139 l b x y) (h' : AuxNs2139 l b y z) : AuxNs2139 l b x z := by
  obtain ⟨s, a1, a2, a3⟩ := zmod_iff_lem_27.1 h
  obtain ⟨s', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := zmod_iff_lem_27.1 h'
  exact zmod_iff_lem_27.2 ⟨s * s', a1.mul_left aux_sym_8407, fun e => by rw [a2 e, aux_sym_6691 e, mul_one], by rw [a3, aux_sym_5404, smul_smul, Int.cast_mul]⟩
theorem aux_lem_30491 (h : AuxNs2139 l b x y) : AuxNs2139 l b y x := by
  obtain ⟨s, ⟨u, v, a1⟩, a2, a3⟩ := zmod_iff_lem_27.1 h
  cases b
  · refine zmod_iff_lem_27.2 ⟨u, ⟨s, v, by rw [mul_comm s, a1]⟩, by simp, ?_⟩
    have := congrArg (Int.cast : ℤ → ZMod l) a1
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_one] at this
    rw [a3, smul_smul, this, one_smul]
  · exact zmod_iff_lem_27.2 ⟨1, isCoprime_one_left, fun _ => rfl, by rw [a3, a2 rfl]; simp⟩
theorem aux_lem_14668 (h : AuxNs2139 l b x y) (A B : AuxNs196 G ℤ) : AuxNs2139 l b (A * x * B) (A * y * B) := by
  obtain ⟨s, a1, a2, a3⟩ := zmod_iff_lem_27.1 h
  exact zmod_iff_lem_27.2 ⟨s, a1, a2, by simp only [map_mul, a3, mul_smul_comm, smul_mul_assoc]⟩
end
theorem aux_lem_28978 {L : ℕ} {𝔲 : Sub r} {T T' : aux_sym_3628 (g + r)} {t : aux_sym_7292 g r M} (a b : AuxNs196 (g + r) ℤ) (h : AuxNs2139 L t.isLeft a b)
    (p : aux_decl_241 L 𝔲 T T' t b) : aux_decl_241 L 𝔲 T T' t a := by
  obtain ⟨s, -, a2, a3⟩ := zmod_iff_lem_27.1 h
  rcases t with t | t <;> intro A hA <;> obtain ⟨B, aux_sym_8407, aux_sym_6691⟩ := p A hA <;> replace aux_sym_6691 := AuxNs6879.aux_iff_lem_1224.1 aux_sym_6691
  · rw [a2 rfl, Int.cast_one, one_smul] at a3
    exact ⟨B, aux_sym_8407, AuxNs6879.aux_iff_lem_1224.2 (by rwa [map_mul, map_mul, a3, ← map_mul, ← map_mul])⟩
  · refine ⟨s • B, ?_, AuxNs6879.aux_iff_lem_1224.2 ?_⟩
    · rw [show aux_sym_345 (s • B) = (s : ℚ) • aux_sym_345 B by
        ext i j; simp only [aux_sym_345, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]]
      exact SMulMemClass.smul_mem _ aux_sym_8407
    · rw [AuxNs6879.aux_eq_lem_2107, ← aux_sym_6691]
      simp only [map_sub, map_mul, a3, smul_sub, mul_smul_comm, smul_mul_assoc]
theorem aux_eq_lem_10698 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* aux_sym_5458 (g + r)) (t : aux_sym_7292 g r M) (x : Γ) : ∃ A B, ∀ κ R γ,
    aux_sym_7835 ρ κ R (x * γ) t = A * aux_sym_7835 ρ κ R γ t * B := by
  rcases t with t | t
  · refine ⟨(ρ true x).1, (ρ false x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [aux_sym_7835, ← Submonoid.coe_mul, map_mul, _root_.mul_inv_rev, mul_assoc]
  · refine ⟨(ρ true x).1, (ρ true x)⁻¹.1, fun κ R γ => ?_⟩
    simp only [aux_sym_7835, mul_sub, sub_mul, mul_one, ← Submonoid.coe_mul, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel, Submonoid.coe_one]
theorem aux_lem_2448 {Γ : Type} [Group Γ] {K c : ℕ} {lam h_step_53604 : Γ → Prop} (h : aux_sym_907 K c lam) (d : Γ)
    (e : ∀ γ, h_step_53604 γ → lam (γ * d)) : aux_sym_907 K c h_step_53604 := by
  obtain ⟨w, hw⟩ := h
  exact ⟨fun j => w j * d⁻¹, fun γ => (Set.ncard_le_ncard fun j hj => by simpa [mul_assoc] using e _ hj).trans (hw γ)⟩
theorem mvpoly_le_lem_129 {aux_sym_3377 : MvPolynomial (Fin (n + 1)) ℤ} (h : ¬ MvPolynomial.X 0 ∣ aux_sym_3377) : aux_sym_3377.totalDegree ≤ (mvpolyOptionDef aux_sym_3377).totalDegree := by
  have : MvPolynomial.X 0 * aux_sym_3377 = MvPolynomial.rename (finSuccEquiv n).symm (mvpolyOptionDef aux_sym_3377) := by
    rw [mvpolyOptionDef, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id_apply]
  refine (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_mul_left aux_sym_3377 (MvPolynomial.X 0))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) fun e => h (e ▸ dvd_zero _))).trans ?_
  rw [this]; exact MvPolynomial.totalDegree_rename_le _ _
theorem aux_lem_13950 {𝔲 : Sub r} {Y Y' : ℝ} {B : ℕ} {T T' : aux_sym_3628 (g + r)} {t : aux_sym_7292 g r M} (h : AuxStruct21 𝔲 Y B T T' t) (hY : Y ≤ Y') :
    AuxStruct21 𝔲 Y' B T T' t := by
  rcases t with t | t
  · obtain ⟨⟨q, N, h1, h2⟩, h3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, h3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : aux_sym_6957 g r M m} {c₀ : aux_sym_6119 g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
theorem of_mvpoly_subgroup_lem_3 {c Y Y' : ℕ} {aux_sym_3377 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (aux_sym_5458 (aux_sym_4202 g r))}
    {ρ : Bool → Γ →* aux_sym_5458 (g + r)} (h : aux_sym_4159 I c₀ T ξ c Y aux_sym_3377 𝒮 Γ ρ) (hY : Y ≤ Y') : aux_sym_4159 I c₀ T ξ c Y' aux_sym_3377 𝒮 Γ ρ := by
  have hR : (Y : ℝ) ≤ Y' := by exact_mod_cast hY
  refine { h with aux_sym_3836 := { h.aux_sym_3836 with
    size := ⟨h.aux_sym_3836.size.1.trans hR, h.aux_sym_3836.size.2.trans (Real.exp_le_exp.2 hR)⟩
    fld_984 := fun w => let ⟨A, a, b⟩ := h.aux_sym_3836.fld_984 w; ⟨A, a.trans hR, b⟩
    low := fun p hp R h1 h2 j => ?_
    aux_sym_4329 := fun Z aux_sym_5944 p hp hr => ?_ } }
  · rw [show (Y' : ℝ) * R = Y * R + (Y' - Y) * R by ring, add_smul, ← add_assoc]
    exact (h.aux_sym_3836.low p hp R h1 h2 j).add_posSemidef (PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hR) (by linarith)))
  · have e : ((Y : ℝ) + Z) ^ c ≤ (Y' + Z) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    obtain ⟨⟨N, a1, a2⟩, a3⟩ := h.aux_sym_3836.aux_sym_4329 Z aux_sym_5944 p hp hr
    exact ⟨⟨N, a1, a2.trans e⟩, fun j => let ⟨α, aux_sym_8407, aux_sym_6691⟩ := a3 j
      ⟨α, aux_sym_8407, fun x y => (aux_sym_6691 x y).trans (Real.exp_le_exp.2 e)⟩⟩

variable (G : aux_sym_9917 g r 𝕃)
def aux_sym_5849 (c₀ : aux_sym_6119 g M) (ξ : Fin m → 𝕃) (l : ℕ) (σ : 𝕃 ≃ₐ[AuxNs187 T] 𝕃) (q : AuxNs473 (aux_sym_4202 g r) (Fin m)) : Prop :=
  (∀ i, G.j (σ (ξ i)) = q.2 i) ∧ (∀ k, G.j (σ (G.ζ l k)) = aux_sym_10798 (2 * l) k) ∧
    ∀ j a, aux_sym_8115 l a → G.j (σ (cond j (G.U' l a) (G.U l a))) = aux_sym_2578 l c₀ (aux_sym_2646 j q.1) a
variable {G} {σ σ' : 𝕃 ≃ₐ[AuxNs187 T] 𝕃} {l : ℕ} {q q' : AuxNs473 (aux_sym_4202 g r) (Fin m)}
theorem aux_lem_23267 {e : ℕ} {p : TM g r n m} (h0 : T 0 ≠ 0) (h : aux_sym_3254 G c₀ e l T ξ (fun a => G.j (σ a)) p) : aux_sym_5849 G c₀ ξ l σ p.2 := by
  refine ⟨fun i => (h.2.1 i).symm, h.2.2.1, fun j a ha => ?_⟩
  have := h.2.2.2 a ha
  simp only [map_mul, map_pow] at this
  have n0 : G.j (σ (T 0)) ^ e ≠ 0 := pow_ne_zero _ (by simpa using h0)
  cases j
  exacts [mul_left_cancel₀ n0 this.1, mul_left_cancel₀ n0 this.2]
theorem aux_lem_23936 {k : ℕ} (ok : G.AuxNs149 I c₀ ξ) (hl : Odd l) (hk : Odd k) (h : aux_sym_5849 G c₀ ξ (l * k) σ q) : aux_sym_5849 G c₀ ξ l σ q := by
  obtain ⟨a1, a2⟩ := ok.2 l hl
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := ok.2 _ (hl.mul hk)
  refine ⟨h.1, fun i => ?_, fun j a ha => ?_⟩
  · have aux_sym_5270 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.pos.ne'
    have e : aux_sym_10798 (2 * (l * k)) (k ^ 2 * i) = aux_sym_10798 (2 * l) i := by
      rw [aux_sym_10798, aux_sym_10798]; congr 1; push_cast
      rw [show (8 : ℂ) * (2 * (l * k)) ^ 2 = k ^ 2 * (8 * (2 * l) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero _ aux_sym_5270)]
    rw [G.j.injective ((a1 i).trans ((aux_sym_8407 _).trans e).symm), h.2.1, e]
  · rw [← aux_eq_lem_6899 l hk.pos, ← h.2.2 j _ (aux_lem_22521 k ha)]
    congr 2
    cases j
    exacts [G.j.injective ((a2 a).1.trans ((aux_sym_6691 _).1.trans (aux_eq_lem_6899 l hk.pos _ _ a)).symm),
      G.j.injective ((a2 a).2.trans ((aux_sym_6691 _).2.trans (aux_eq_lem_6899 l hk.pos _ _ a)).symm)]
theorem aux_mem_lem_2263 (i : Fin m) : ξ i ∈ G.K l T ξ := IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
theorem aux_sym_8079 (j : Bool) {a : AuxStruct24 (g + r)} (h : aux_sym_8115 l a) : cond j (G.U' l a) (G.U l a) ∈ G.K l T ξ := by
  cases j
  exacts [IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, h, rfl⟩)), IntermediateField.subset_adjoin _ _ (.inr ⟨a, h, rfl⟩)]
theorem aux_iff_lem_1633 (h : aux_sym_5849 G c₀ ξ l σ q) (h' : aux_sym_5849 G c₀ ξ l σ' q') : aux_sym_81 (G.K l T ξ) σ = aux_sym_81 (G.K l T ξ) σ' ↔
    q.2 = q'.2 ∧ ∀ j a, aux_sym_8115 l a → aux_sym_2578 l c₀ (aux_sym_2646 j q.1) a = aux_sym_2578 l c₀ (aux_sym_2646 j q'.1) a := by
  constructor
  · intro e
    have e' : ∀ x ∈ G.K l T ξ, G.j (σ x) = G.j (σ' x) := fun x hx => congrArg G.j (DFunLike.congr_fun e ⟨x, hx⟩)
    exact ⟨funext fun i => (h.1 i).symm.trans ((e' _ (aux_mem_lem_2263 i)).trans (h'.1 i)),
      fun j a ha => (h.2.2 j a ha).symm.trans ((e' _ (aux_sym_8079 j ha)).trans (h'.2.2 j a ha))⟩
  · intro e
    refine IntermediateField.adjoin_algHom_ext (AuxNs187 T) fun x hx => G.j.injective ?_
    change G.j (σ x) = G.j (σ' x)
    rcases hx with ((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · rw [h.1, h'.1, e.1]
    · rw [h.2.1, h'.2.1]
    · exact (h.2.2 false a ha).trans ((e.2 false a ha).trans (h'.2.2 false a ha).symm)
    · exact (h.2.2 true a ha).trans ((e.2 true a ha).trans (h'.2.2 true a ha).symm)
theorem comap_iff_of_complex_lem (hA : auxDef_5434) (lw : Lw g M) (I : aux_sym_6957 g r M m) {O : ValuationSubring ℂ} (h : aux_sym_5849 G c₀ ξ l σ q)
    (e : ∀ a : G.K l T ξ, σ' a ∈ O.comap G.j ↔ σ a ∈ O.comap G.j) :
    ((O.comap G.j).valuation (σ' (ξ I.z)) < 1 ↔ O.valuation (q.2 I.z) < 1) ∧ ∀ 𝓗 (t : aux_sym_7292 g r M),
      AuxStruct26 l 𝓗 (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (aux_sym_9078.aux_sym_6091.aux_sym_68 (O.comap G.j) σ') t ↔
        AuxStruct26 l 𝓗 (q.2 I.ζ) (q.2 I.z) (aux_sym_2578 l c₀ (aux_sym_2646 false q.1)) (aux_sym_2578 l c₀ (aux_sym_2646 true q.1)) O t := by
  let ι := G.j.comp (aux_sym_81 (G.K l T ξ) σ : G.K l T ξ →+* 𝕃)
  rw [← h.1, ← h.1]
  refine ⟨(comap_lem_9 (aux_sym_81 (G.K l T ξ) σ' : G.K l T ξ →+* 𝕃) ι e).lt_one_iff_lt_one (x := ⟨_, aux_mem_lem_2263 I.z⟩), fun 𝓗 t =>
    ⟨aux_lem_25877 (algebraMap (G.K l T ξ) 𝕃) ι e hA lw ⟨_, aux_mem_lem_2263 I.ζ⟩ ⟨_, aux_mem_lem_2263 I.z⟩ fun x hx =>
      ⟨⟨⟨_, aux_sym_8079 false hx⟩, rfl, h.2.2 false x hx⟩, ⟨_, aux_sym_8079 true hx⟩, rfl, h.2.2 true x hx⟩,
    aux_lem_25877 ι (algebraMap (G.K l T ξ) 𝕃) (fun a => (e a).symm) hA lw ⟨_, aux_mem_lem_2263 I.ζ⟩ ⟨_, aux_mem_lem_2263 I.z⟩ fun x hx =>
      ⟨⟨⟨_, aux_sym_8079 false hx⟩, h.2.2 false x hx, rfl⟩, ⟨_, aux_sym_8079 true hx⟩, h.2.2 true x hx, rfl⟩⟩⟩
end
end aux_sym_2832.aux_sym_7288.aux_sym_2249
