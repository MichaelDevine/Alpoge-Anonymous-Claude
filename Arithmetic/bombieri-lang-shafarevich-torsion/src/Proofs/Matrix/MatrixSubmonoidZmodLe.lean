import Proofs.MvPolynomial.MvpolyPolyMatrixEq26
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.aux_sym_6091.R
open Matrix Complex Filter Topology
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_1184 aux_sym_7103 aux_sym_953 AuxNs473 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_5466 auxDef_2809 aux_sym_10930)
open aux_sym_9078.aux_sym_3096 (IC aux_decl_700 aux_sym_4464 AuxNs187 val aux_sym_1037 AuxNs400 aux_sym_4240 aux_sym_4958)
variable {g M m n : ℕ}

section
variable {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem aux_lem_14609 (pu : complexDef_549) (o : aux_sym_83 r y u₀ O) (h : aux_sym_9484 r y f) : O.valuation (f u₀) ≤ 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  simpa using (o.2.2 _ _ _ _ h (of_complex_lem_350 r y).1 a (of_complex_lem_350 r y).2).2 hq
theorem lt_of_tendsto_nhds_lem (pu : complexDef_549) (o : aux_sym_83 r y u₀ O) (h : aux_sym_9484 r y f) (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0)) :
    O.valuation (f u₀) < 1 := by
  by_cases h0 : f u₀ = 0
  · simp [h0]
  obtain ⟨q, hq, a⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  rcases hq.eq_or_lt with rfl | hq
  · obtain ⟨c, hc, b⟩ := tendsto_nhds_ne_zero_lem a
    exact absurd (tendsto_nhds_unique b z) hc
  · simpa using (o.2.2 _ _ _ _ (of_complex_lem_350 r y).1 h (of_complex_lem_350 r y).2 a).not.2 hq.not_ge
theorem aux_sym_9398 {a b : ℂ} (h : O.valuation a ≤ 1) (h' : O.valuation b ≤ 1) (e : a * b = 1) : O.valuation a = 1 := by
  refine le_antisymm h ?_
  have := mul_le_mul' (le_refl (O.valuation a)) h'
  rwa [← map_mul, e, map_one, mul_one] at this
end
theorem aux_eq_lem_2796 (hM : 0 < M) : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← zpow_natCast, ← AuxNs6879.eq_of_complex_lem_256]
  refine Eq.trans (congrArg ex ?_) (AuxNs6879.aux_lem_5761 1)
  push_cast; field_simp
theorem aux_lem_12347 (N : ℕ) (γ : aux_sym_5458 g) : AuxNs6879.aux_sym_7793 N γ.1 * AuxNs6879.aux_sym_7793 N (γ⁻¹).1 = 1 ∧ AuxNs6879.aux_sym_7793 N (γ⁻¹).1 * AuxNs6879.aux_sym_7793 N γ.1 = 1 := by
  constructor <;> rw [← map_mul, ← Submonoid.coe_mul] <;> simp
theorem aux_lem_17349 {N : ℕ} {γ : aux_sym_5458 g} (h : AuxNs1940 N γ.1 1) : AuxNs1940 N (γ⁻¹).1 1 := AuxNs6879.aux_iff_lem_1224.2 (by
  have := (aux_lem_12347 N γ).1
  rwa [AuxNs6879.aux_iff_lem_1224.1 h, map_one, one_mul, ← map_one (AuxNs6879.aux_sym_7793 N)] at this)
theorem aux_iff_lem_249 {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {A B : Matrix ι ι ℤ} :
    aux_sym_4569 l (A - B) ↔ AuxNs6879.aux_sym_7793 l A = AuxNs6879.aux_sym_7793 l B := AuxNs6879.aux_iff_lem_1224
theorem aux_eq_lem_9848 {l : ℕ} {a b : aux_sym_5458 g} (h : AuxNs1940 l a.1 b.1 ∨ AuxNs1940 l a.1 (-b.1)) : AuxNs6879.aux_sym_7793 l (auxDef_6169 a) = AuxNs6879.aux_sym_7793 l (auxDef_6169 b) := by
  obtain ⟨ε, e1, e2⟩ : ∃ ε : ZMod l, ε * ε = 1 ∧ AuxNs6879.aux_sym_7793 l a.1 = ε • AuxNs6879.aux_sym_7793 l b.1 := by
    rcases h with h | h
    · exact ⟨1, by simp, by rw [one_smul]; exact AuxNs6879.aux_iff_lem_1224.1 h⟩
    · exact ⟨-1, by simp, by rw [AuxNs6879.aux_iff_lem_1224.1 h]; simp⟩
  have aux_sym_7858 : AuxNs6879.aux_sym_7793 l (b⁻¹).1 = ε • AuxNs6879.aux_sym_7793 l (a⁻¹).1 := by
    rw [← mul_one (AuxNs6879.aux_sym_7793 l (b⁻¹).1), ← (aux_lem_12347 l a).1, e2, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      (aux_lem_12347 l b).2, one_mul]
  ext p q
  have a1 := congrFun (congrFun e2 p.1) q.1
  have a2 := congrFun (congrFun aux_sym_7858 q.2) p.2
  simp only [Matrix.smul_apply, smul_eq_mul, AuxNs6879.aux_eq_lem_10146] at a1 a2
  simp only [AuxNs6879.aux_eq_lem_10146, auxDef_6169, kroneckerMap_apply, transpose_apply, Int.cast_mul, a1, a2]
  ring
theorem of_prime_lem_45 {l : ℕ} (hl : l.Prime) {A N : AuxNs196 g ℤ} {s b : ℤ} {v : aux_decl_822 g ℤ} (hs : ¬ (l : ℤ) ∣ s)
    (h : aux_sym_4569 l (s • A - b • N)) (h' : aux_sym_4569 l (aux_decl_677 N * v - v * aux_decl_677 N)) : aux_sym_4569 l (aux_decl_677 A * v - v * aux_decl_677 A) := by
  have := Fact.mk hl
  have h0 : (s : ZMod l) ≠ 0 := fun e => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  rw [aux_iff_lem_249, AuxNs6879.aux_eq_lem_2107, AuxNs6879.aux_eq_lem_2107] at h
  have e : (s : ZMod l) • AuxNs6879.aux_sym_7793 l (aux_decl_677 A) = (b : ZMod l) • AuxNs6879.aux_sym_7793 l (aux_decl_677 N) := by
    ext p q
    have a1 := congrFun (congrFun h p.1) q.1
    have a2 := congrFun (congrFun h q.2) p.2
    simp only [Matrix.smul_apply, smul_eq_mul, AuxNs6879.aux_eq_lem_10146, aux_decl_677, Matrix.sub_apply, kroneckerMap_apply,
      transpose_apply, Int.cast_mul, Int.cast_sub] at a1 a2 ⊢
    linear_combination (((1 : AuxNs196 g ℤ) p.2 q.2 : ℤ) : ZMod l) * a1 - (((1 : AuxNs196 g ℤ) p.1 q.1 : ℤ) : ZMod l) * a2
  rw [aux_iff_lem_249, map_mul, map_mul] at h' ⊢
  refine smul_right_injective _ h0 ?_
  change _ • _ = _ • _
  rw [← smul_mul_assoc, ← mul_smul_comm, e, smul_mul_assoc, mul_smul_comm, h']
theorem aux_eq_zero_lem_783 (γ R : aux_sym_5458 g) (h : (R.1 - 1) * (R.1 - 1) = 0) (h' : aux_sym_2941 (R.1 - 1)) :
    ((γ * R * γ⁻¹).1 - 1) * ((γ * R * γ⁻¹).1 - 1) = 0 ∧ aux_sym_2941 ((γ * R * γ⁻¹).1 - 1) := by
  have a1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  have a2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have e : (γ * R * γ⁻¹).1 - 1 = γ.1 * (R.1 - 1) * (γ⁻¹).1 := by rw [mul_sub, sub_mul, mul_one, a1]; rfl
  have a3 := SymplecticGroup.mem_iff'.1 γ.2
  rw [e]
  generalize R.1 - 1 = N at h h' ⊢
  generalize (γ⁻¹).1 = w at a1 a2 ⊢
  refine ⟨by rw [mul_assoc, mul_assoc γ.1 N w, ← mul_assoc w, a2, one_mul, ← mul_assoc, mul_assoc γ.1, h]; simp, ?_⟩
  have aux_sym_8407 : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * w := by rw [← mul_one (γ.1ᵀ * _), ← a1, ← mul_assoc, a3]
  have aux_sym_6691 : J (Fin g) ℤ * γ.1 = wᵀ * J (Fin g) ℤ := by
    have := congrArg transpose aux_sym_8407
    simpa [J_transpose] using this
  have : (γ.1 * N * w)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (γ.1 * N * w) = wᵀ * (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) * w := by
    rw [transpose_mul, transpose_mul, mul_assoc wᵀ, mul_assoc Nᵀ, aux_sym_8407, ← mul_assoc (J _ _), ← mul_assoc (J _ _), aux_sym_6691]
    simp only [mul_add, add_mul, mul_assoc]
  exact this.trans (by rw [show Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N = 0 from h']; simp)
theorem aux_sym_10662 (aux_sym_1247 : AuxNs459) (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  rw [(aux_sym_1247 g).1, (aux_sym_1247 g).1, (aux_sym_1247 g).1, Submonoid.coe_mul, AuxNs6879.aux_sym_2869,
    (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 γ).1).2 τ h).2.2 _ ((aux_sym_1247 g).2.1 δ).1]
theorem aux_lem_7243 (hA : auxDef_8036) (lv : AuxNs34 g M) (hM : 0 < M) (c₀ : aux_sym_6119 g M) {γ : aux_sym_5458 g} (h : γ ∈ aux_sym_472 g M ∧ AuxNs1940 4 γ.1 1) {l : ℕ}
    (hl : 0 < l) : ∃ k : ℕ, ∀ τ ∈ aux_sym_5808 g, aux_sym_9136 M τ c₀ ≠ 0 → ∀ a,
      aux_decl_215 l c₀ (aux_sym_47 γ.1 τ) a = ex (1 / (8 * M ^ 2)) ^ k * aux_decl_215 l c₀ τ ((γ⁻¹).1 *ᵥ a) := by
  obtain ⟨-, k, hk⟩ := hA g M lv c₀ γ h.1 h.2
  obtain ⟨e, he⟩ : ∃ e, 8 * M ^ 2 = e + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  refine ⟨e * k, fun τ h1 h2 a => ?_⟩
  rw [((hk τ h1 h2).2.2 l hl).1, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec,
    ← mul_assoc, ← pow_add, ← add_one_mul, ← he, pow_mul, aux_eq_lem_2796 hM, one_pow, one_mul]
theorem eq_of_prime_complex_lem_2 (aux_sym_2410 : complexDef_82) (hM : 0 < M) {l : ℕ} (hl : l.Prime) (ho : Odd l) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g)
    {c₀ : aux_sym_6119 g M} {O : ValuationSubring ℂ} (h2 : O.valuation (2 * l : ℂ) = 1) (le : ∀ a, O.valuation (aux_decl_215 l c₀ τ a) ≤ 1)
    {T : Finset (aux_sym_6119 g M)} (hT : finsetCardDef_52 T) (one : ∀ c ∈ T, O.valuation (aux_sym_177 M c₀ τ c) = 1) {U : AuxStruct24 g → ℂ} {ω : ℂ}
    (h_step_18915 : O.valuation ω = 1) {a b : aux_sym_5458 g} (pa : aux_sym_5904 32 a.1) (pb : aux_sym_5904 32 b.1) (aux_sym_5026 : AuxNs297 ω U (aux_decl_215 l c₀ τ) O a.1)
    (aux_sym_8370 : AuxNs297 ω U (aux_decl_215 l c₀ τ) O b.1) : AuxNs6879.aux_sym_7793 l (auxDef_6169 a) = AuxNs6879.aux_sym_7793 l (auxDef_6169 b) := by
  obtain ⟨k, aux_sym_5026⟩ := aux_sym_5026
  obtain ⟨k', aux_sym_8370⟩ := aux_sym_8370
  have aux_sym_538 : ∀ x, (aux_sym_9136 M τ c₀)⁻¹ * aux_sym_3191 (2 * l) τ x = aux_decl_215 l c₀ τ x := fun x => by rw [aux_decl_215, div_eq_inv_mul]
  have h0 : ω ^ k ≠ 0 := pow_ne_zero k fun h => by simp [h] at h_step_18915
  have F := aux_sym_2410 g l hl ho τ hτ (aux_sym_9136 M τ c₀)⁻¹ (ω ^ k' / ω ^ k) O a.1 b.1 h2
    (by rw [map_div₀, map_pow, map_pow, h_step_18915]; simp)
    (fun c => by
      simp only [aux_sym_538]
      obtain ⟨c', hc', cl⟩ := hT.2 c
      choose x hx using cl
      refine ⟨le _, x, ?_⟩
      rw [show (l : ℤ) • c + (2 * (l : ℤ)) • x = (l : ℤ) • (c + (2 : ℤ) • x) by module,
        aux_eq_lem_9114 hM hl.pos (c := c') fun i => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hx i]
      exact one c' hc')
    pa pb (AuxNs6879.aux_iff_lem_1224.2 (congrArg _ (SymplecticGroup.mem_iff'.1 a.2)))
    (AuxNs6879.aux_iff_lem_1224.2 (congrArg _ (SymplecticGroup.mem_iff'.1 b.2))) fun x => by
      have := O.valuation.map_sub_lt (aux_sym_8370 x) (aux_sym_5026 x)
      rw [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (ω ^ k') h0, mul_assoc, ← mul_sub, map_mul, map_pow, h_step_18915, one_pow,
        one_mul] at this
      rwa [aux_sym_538, aux_sym_538]
  exact aux_eq_lem_9848 (F.imp (fun h => AuxNs6879.aux_sym_2711.aux_sym_339 h (Dvd.intro_left _ rfl))
    fun h => AuxNs6879.aux_sym_2711.aux_sym_339 h (Dvd.intro_left _ rfl))
theorem tendsto_nhds_of_complex_lem_13 (aux_sym_1543 : auxDef_3082) {β : ℂ → complexDef_360 g} {b : complexDef_360 g} (h : AuxNs6770 β b) {c₀ : aux_sym_6119 g M} (h0 : aux_sym_9136 M (sym b) c₀ ≠ 0) (l : ℕ)
    (a : AuxStruct24 g) : Tendsto (fun t : ℝ => aux_decl_215 l c₀ (sym (β (t * I))) a) atTop (𝓝 (aux_decl_215 l c₀ (sym b) a)) :=
  (tendsto_nhds_of_complex_lem_23 aux_sym_1543 h _).div (tendsto_nhds_of_complex_lem_23 aux_sym_1543 h _) h0

theorem aux_sym_5532 (aux_sym_1247 : AuxNs459) (aux_sym_1543 : auxDef_3082) (pu : complexDef_549) (aux_sym_1028 : auxDef_9132) (hA : auxDef_8036) (aux_sym_2410 : complexDef_82) (aux_sym_5271 : primeComplexDef_16) : subgroupPrimeDef_4 := by
  intro g M m n lv L _ _ _ I c₀ t X T ξ Y J 𝒮 Γ ρ r y β e l R γ κ u₀ O v v' hT hξ ty _ C B o z0 hl h_step_7713 he aux_sym_5201 u1 aux_sym_8753 hκ
  obtain ⟨A1, A2⟩ := aux_sym_1028 g M m n lv L I c₀ T ξ Y J 𝒮 Γ ρ r y β hT hξ C B
  replace A2 := A2 l hl.pos
  have ⟨h_step_17156, ⟨_, ⟨hM, _⟩, _⟩, _⟩ := lv
  have pt : ∀ u ∈ AuxNs14, aux_sym_6738 I c₀ (aux_decl_162 (β u)) (aux_decl_177 (β u)) (β u).2 := fun u hu => (C.aux_sym_8060 _ (B.2 u hu)).1
  have h_step_17520 : Is I X (β u₀).2 t := by
    obtain ⟨-, φ, -, a2⟩ := C.aux_sym_8060 _ (B.2 _ o.1)
    exact (funext a2 : (β u₀).2 = _) ▸ of_ring_hom_complex_lem_68 φ hξ ty
  have h_step_13156 : ∀ k : ℕ, aux_sym_9484 r y fun _ => ex (1 / (8 * M ^ 2)) ^ k := fun k =>
    aux_lem_11374 (aux_lem_26034 (A1 I.ζ) fun u hu => (pt u hu).2.2.2.2.1) k
  obtain ⟨k₁, aux_sym_7635⟩ := aux_lem_7243 hA lv hM c₀ (C.st false γ) hl.pos
  obtain ⟨k₂, aux_sym_4725⟩ := aux_lem_7243 hA lv hM c₀ (C.st true γ) hl.pos
  have aux_sym_4540 : ∀ a, aux_sym_9484 r y fun u => aux_decl_215 l c₀ (aux_sym_47 (ρ false γ).1 (aux_decl_162 (β u))) a := fun a =>
    aux_lem_26034 (aux_lem_21917 (h_step_13156 k₁) (A2 _).1) fun u hu => (aux_sym_7635 _ (pt u hu).1 (pt u hu).2.2.1 a).symm
  have aux_sym_9513 : ∀ a, aux_sym_9484 r y fun u => aux_decl_215 l c₀ (aux_sym_47 (ρ true γ).1 (aux_decl_177 (β u))) a := fun a =>
    aux_lem_26034 (aux_lem_21917 (h_step_13156 k₂) (A2 _).2) fun u hu => (aux_sym_4725 _ (pt u hu).2.1 (pt u hu).2.2.2.1 a).symm
  obtain ⟨g1, k₀, aux_sym_7167⟩ := hA g M lv c₀ _ (C.st false γ).1 (C.st false γ).2
  obtain ⟨g2, k₃, aux_sym_4350⟩ := hA g M lv c₀ _ (C.st true γ).1 (C.st true γ).2
  obtain ⟨aux_sym_1323, aux_sym_1492⟩ := C.aux_sym_2144 γ _ (B.2 _ o.1)
  rw [show aux_decl_162 (aux_sym_5466 γ.1 (β u₀)) = _ from aux_sym_1323, show aux_decl_177 (aux_sym_5466 γ.1 (β u₀)) = _ from aux_sym_1492, (pt _ o.1).2.2.2.2.1]
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, -, aux_sym_7726⟩ := pt _ o.1
  rcases t with ⟨T₀, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨h_step_29649, h_step_34223, b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := hκ rfl
    obtain ⟨-, k, aux_sym_725⟩ := hA g M lv c₀ κ h_step_29649 (AuxNs6879.aux_sym_2711.aux_sym_339 h_step_34223 ⟨8, rfl⟩)
    obtain ⟨aux_sym_5151, -, h_step_51152⟩ := aux_sym_725 _ aux_sym_8407.1 aux_sym_3389
    have aux_sym_6682 : sym (auxDef_2809 κ b) = aux_sym_47 κ.1 (sym b) := aux_eq_lem_13595 (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 κ aux_sym_8407.1).1.1
    have h_step_41854 : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 h_step_17156
    have pm : aux_sym_5904 32 (ρ true γ * κ * (ρ false γ)⁻¹).1 := Or.inl (AuxNs6879.aux_iff_lem_1224.2 (by
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, AuxNs6879.aux_iff_lem_1224.1 (AuxNs6879.aux_sym_2711.aux_sym_339 g2 h_step_41854), AuxNs6879.aux_iff_lem_1224.1 h_step_34223,
        AuxNs6879.aux_iff_lem_1224.1 (aux_lem_17349 (AuxNs6879.aux_sym_2711.aux_sym_339 g1 h_step_41854))]; simp))
    have h_step_18915 : O.valuation (ex (1 / (8 * M ^ 2))) = 1 := aux_sym_6397.aux_eq_lem_12235 _ (by positivity) (aux_eq_lem_2796 hM)
    have rel : ∀ x, O.valuation (aux_decl_215 l c₀ (aux_sym_47 (ρ false γ).1 (aux_decl_162 (β u₀))) x - ex (1 / (8 * M ^ 2)) ^ (k₁ + k + k₃) *
        aux_decl_215 l c₀ (aux_sym_47 (ρ true γ).1 (aux_decl_177 (β u₀))) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x => by
      rw [aux_sym_7635 _ p1 aux_sym_838, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, pow_add, mul_assoc,
        ← ((aux_sym_4350 _ p2 aux_sym_2364).2.2 l hl.pos).1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, h_step_18915, one_pow, one_mul]
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a
      have t0 := (tendsto_nhds_of_complex_lem_13 aux_sym_1543 aux_sym_8407 aux_sym_3389 l a).sub
        ((tendsto_nhds_of_complex_lem_13 aux_sym_1543 aux_sym_6691 (by rw [aux_sym_6682]; exact aux_sym_5151) l (κ.1 *ᵥ a)).const_mul (ex (1 / (8 * M ^ 2)) ^ k))
      rw [aux_sym_6682, ← (h_step_51152 l hl.pos).1 a, sub_self] at t0
      have := lt_of_tendsto_nhds_lem pu o (aux_lem_17835 (A2 a).1 (aux_lem_21917 (h_step_13156 k) (A2 (κ.1 *ᵥ a)).2)) t0
      exact this
    refine ⟨fun _ => ⟨_, pm, _, rel⟩, ?_⟩
    rintro ⟨γ', pm', aux_sym_7245, aux_sym_3308⟩
    have le : ∀ i, O.valuation ((β u₀).2 i) ≤ 1 := fun i => by have := aux_lem_14609 pu o (A1 i); exact this
    have h_step_7046 : (2 * l : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl.ne_zero)
    have := eq_of_prime_complex_lem_2 aux_sym_2410 hM hl (hl.odd_of_ne_two (by have := Nat.le_of_dvd hM h_step_17156; omega))
      (AuxNs6879.aux_eq_lem_1907 aux_sym_1247 (ρ true γ) p2).1
      (aux_sym_9398 (by have := aux_lem_14609 pu o (complex_lem_6 (2 * l)); push_cast at this; exact this)
        (by have := aux_lem_14609 pu o (complex_lem_6 (2 * l)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ h_step_7046))
      (fun a => by have := aux_lem_14609 pu o (aux_sym_9513 a); exact this) h_step_17520.1 (fun c' hc' => by
        have := h_step_17520.2.2.1
        rw [← Finset.mul_prod_erase _ _ hc', mul_left_comm] at this
        rw [(aux_sym_4350 _ p2 aux_sym_2364).2.1, ← (aux_sym_7726 c').2]
        refine aux_sym_9398 (le _) ?_ this
        rw [map_mul, map_prod]
        exact mul_le_one' (le _) (Finset.prod_le_one' fun _ _ => le _)) h_step_18915 pm pm' ⟨_, rel⟩ aux_sym_7245
    refine aux_iff_lem_249.2 ?_
    rw [map_mul, map_mul, this, ← map_mul, ← map_mul]; exact aux_iff_lem_249.1 aux_sym_3308
  · refine ⟨by simp, ?_⟩
    rintro ⟨N, s, hs, aux_sym_1545, ha⟩
    obtain ⟨s₀, -, az⟩ := pu _ r y _ (A1 I.z) ⟨u₀, o.1, z0⟩
    have aux_sym_3783 : ρ false (γ * R * γ⁻¹) = ρ false γ * ρ false R * (ρ false γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨c1, c2⟩ := aux_eq_zero_lem_783 (ρ false γ) _ u1 aux_sym_8753
    rw [← aux_sym_3783] at c1 c2
    obtain ⟨b, hb⟩ := aux_sym_5271 g M lv c₀ (fun u => aux_sym_47 (ρ false γ).1 (aux_decl_162 (β u))) (fun u => (β u).2 I.z) _ e l s₀ N s hl h_step_7713 he (C.st false _).1
      (C.st false _).2 c1 c2 (fun u hu => ⟨(AuxNs6879.aux_eq_lem_1907 aux_sym_1247 _ (pt u hu).1).1, (aux_sym_7167 _ (pt u hu).1 (pt u hu).2.2.1).1, by
        rw [aux_sym_5201 u hu, show aux_decl_162 (aux_sym_5466 R.1 (β u)) = _ from (C.aux_sym_2144 R _ (B.2 u hu)).1, ← aux_sym_10662 aux_sym_1247 _ _ (pt u hu).1,
          ← aux_sym_10662 aux_sym_1247 _ _ (pt u hu).1, aux_sym_3783, inv_mul_cancel_right], by rw [aux_sym_5201 u hu]; rfl⟩) az aux_sym_1545.1 fun a => by
        obtain ⟨η, D, k, ⟨hD, sl⟩, qc⟩ := ha a
        rw [← map_pow, ← map_pow] at sl
        obtain ⟨q, -, aux_sym_6480⟩ := pu _ r y _ (aux_sym_4540 ((4 : ℤ) • a + (2 * l : ℤ) • η)) ⟨u₀, o.1, fun h => by
          rw [h, zero_pow hD.ne', map_zero] at sl
          exact pow_ne_zero k z0 ((map_eq_zero _).1 sl.symm)⟩
        exact ⟨η, D, k, q, hD, aux_sym_6480, le_antisymm
          ((o.2.2 _ _ _ _ (aux_lem_11374 (A1 _) k) (aux_lem_11374 (aux_sym_4540 _) D) (aux_lem_30787 az k) (aux_lem_30787 aux_sym_6480 D)).1 sl.ge)
          ((o.2.2 _ _ _ _ (aux_lem_11374 (aux_sym_4540 _) D) (aux_lem_11374 (A1 _) k) (aux_lem_30787 aux_sym_6480 D) (aux_lem_30787 az k)).1 sl.le), qc⟩
    exact of_prime_lem_45 hl hs hb aux_sym_1545.2

end aux_sym_9078.aux_sym_6091.R
