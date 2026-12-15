module
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisEndomorphismNs
open MvPolynomial

section Endomorphism
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W) {g : Module.End ℤ W}

theorem core_arithmetic_mem_lem_1192 (hg : ∀ h ∈ H, g h ∈ H) (n : ℕ) {h : W} (hh : h ∈ H) : (g ^ n) h ∈ H := by
  induction n with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hg _ ih

theorem poly_mem_lem_20 (hg : ∀ h ∈ H, g h ∈ H) (p : Polynomial ℤ) {h : W} (hh : h ∈ H) :
    Polynomial.aeval g p h ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact H.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact H.zsmul_mem (core_arithmetic_mem_lem_1192 H hg n hh) a

theorem matrix_linear_eq_lem_11232 {x : W} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem sum_mem_lem_788 (hg : ∀ h ∈ H, g h ∈ H) {x c : W} (hx : g x - x - c ∈ H) (N : ℕ) :
    (g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c ∈ H := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (g ^ (N + 1)) x - x - ∑ i ∈ Finset.range (N + 1), (g ^ i) c =
        (g ^ N) (g x - x - c) + ((g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c) := by
      rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, map_sub, map_sub]
      abel
    rw [e]
    exact H.add_mem (core_arithmetic_mem_lem_1192 H hg N hx) ih

theorem artin_galois_mem_lem_1014 (hg : ∀ h ∈ H, g h ∈ H) {x x₀ c : W} (hx : g x - x - c ∈ H) (hx₀ : g x₀ - x₀ - c ∈ H)
    {N : ℕ} (hN : (g ^ N) x₀ = x₀) : (g ^ N) x - x ∈ H := by
  convert H.sub_mem (sum_mem_lem_788 H hg hx N) (sum_mem_lem_788 H hg hx₀ N) using 1
  rw [hN]
  abel

theorem artin_galois_mem_lem_304 (hg : ∀ h ∈ H, g h ∈ H) {x : W} {M : ℕ} (hx : (g ^ M) x - x ∈ H) (k : ℕ) :
    (g ^ (M * k)) x - x ∈ H := by
  have h := sum_mem_lem_788 H (fun h hh => core_arithmetic_mem_lem_1192 H hg M hh) (x := x) (c := 0) (by simpa using hx) k
  simpa [← pow_mul] using h

theorem artin_galois_mem_of_poly_lem_2 (hg : ∀ h ∈ H, g h ∈ H) {Φ a b : Polynomial ℤ} {M : ℕ} {R : ℤ}
    (hab : a * Φ + b * (Polynomial.X ^ M - 1) = Polynomial.C R) {u : W} (h₁ : Polynomial.aeval g Φ u ∈ H)
    (h₂ : (g ^ M) u - u ∈ H) : R • u ∈ H := by
  have e := congrArg (fun p => Polynomial.aeval g p u) hab
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.algebraMap_end_apply] at e
  rw [← e]
  exact H.add_mem (poly_mem_lem_20 H hg a h₁) (by rw [← map_sub]; exact poly_mem_lem_20 H hg b h₂)

end Endomorphism

variable (S : MatrixLinearNs708)

theorem artin_galois_nonempty_lem_20 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {P : S.G.CoreArithmeticNs62 K} {A : Set (S.G.CoreArithmeticNs62 S.E)} (h : S.IsMvpolyPolyEqZeroPred34 P A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  obtain ⟨o, -, ho⟩ := (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 P).polynomial_rings_eq_lem_40
  apply ho
  have := h.2 (X o) 1 (isHomogeneous_X _ _) (by simp [hA])
  simpa using this

theorem artin_galois_iff_lem_654 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.CoreArithmeticNs62 S.E) : S.arithmeticAction τ⁻¹ (S.arithmeticAction τ p) = p := by
  rw [← Module.End.mul_apply, ← S.core_arithmetic_eq_lem_24950, inv_mul_cancel, S.core_arithmetic_eq_lem_248, Module.End.one_apply]

theorem artin_galois_iff_lem_200 (O : ValuationSubring S.E) (a : S.G.CoreArithmeticNs62 S.E) :
    S.Integral O a ↔ ∃ x, a.ConvexMeasureNs74 x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, h_eq_hyp_5250, o, ho, core_arithmetic_eq_lem_15176⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at core_arithmetic_eq_lem_15176
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, core_arithmetic_eq_lem_15176, div_one]
    exact (O.valuation_le_one_iff _).2 (h_eq_hyp_5250 l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem artin_galois_mem_lem_536 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.CoreArithmeticNs62 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.abelianHeightsDef_224 P ↔ S.arithmeticAction τ p ∈ S.abelianHeightsDef_224 P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.CoreArithmeticNs62 S.E} (hb : b ∈ S.artinGaloisDef_1462 P) :
    S.arithmeticAction τ b ∈ S.artinGaloisDef_1462 P := by
  rw [S.artin_galois_iff_lem_514] at hb ⊢
  intro p hp
  have h1 : S.arithmeticAction τ (S.arithmeticAction τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.core_arithmetic_eq_lem_24950, mul_inv_cancel, S.core_arithmetic_eq_lem_248, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end ArtinGaloisEndomorphismNs

open ArtinGaloisEndomorphismNs in
theorem artin_galois_eq_lem_4710 : ArtinGaloisEndomorphismNs := by
  intro hCE hSC prop_fld_2140 h_step_hyp_31924 hGE h_eq_hyp_8782 zmodDef_324 h_le_hyp_866 h_step_hyp_39844 S K _ _ _ _ P h_step_hyp_34274 hgen Γ₀ h_step_hyp_38530 h_cont_eq_hyp c hc c' hc'
  classical
  obtain ⟨hclosed, -⟩ := hSC S K P hgen
  obtain ⟨S₀, h_eq_hyp_2056⟩ := hCE S (S.artinGaloisDef_1462 P) hclosed
  obtain ⟨n₀, hn₀, h_step_hyp_5026⟩ := h_eq_hyp_2056.abs_ne_zero_of_finrank_lem
  obtain ⟨h_step_hyp_57074, -, h_step_hyp_19584, -⟩ := h_eq_hyp_2056
  obtain ⟨F₁, hF₁, h_step_hyp_61658, h_step_hyp_21626⟩ := prop_fld_2140 S K P
  obtain ⟨F₂, hF₂, h_step_hyp_53376⟩ := h_le_hyp_866 S K P hgen
  haveI := hF₁; haveI := hF₂
  obtain ⟨F, A, Φ, h_mem_hyp_2550, hF, hA, h_exists_hyp_142, hΦ, σ, hσ, hτ⟩ :=
    zmodDef_324 S K P h_step_hyp_34274 hgen Γ₀ h_step_hyp_38530 h_cont_eq_hyp (F₁ ⊔ F₂) inferInstance
  have h_step_hyp_52016 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_left.trans h_mem_hyp_2550)
  have h_step_hyp_42250 : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans h_mem_hyp_2550)
  have artin_galois_exists_lem_314 : ∀ h ∈ S.artinGaloisDef_1462 P, S.arithmeticAction σ h ∈ S.artinGaloisDef_1462 P := fun h hh =>
    artin_galois_mem_lem_536 S P F₁.fixingSubgroup h_step_hyp_61658 (h_step_hyp_52016 hσ) hh
  have h_step_hyp_7622 : Φ ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 : (0 : ℤ) = R := by simpa using h1
    exact hR h2.symm
  have hper : ∀ B ⊆ A, S.IsMvpolyPolyEqZeroPred34 P B → ∃ M : ℕ, M ≠ 0 ∧ ∃ B' ⊆ B, S.IsMvpolyPolyEqZeroPred34 P B' ∧
      ∀ t ∈ B', (S.arithmeticAction σ ^ M) t - t ∈ S.artinGaloisDef_1462 P := by
    intro B hBA hB
    have hrel : ∀ t ∈ B, Polynomial.aeval (S.arithmeticAction σ) (Φ * (Polynomial.X - Polynomial.C 1)) t ∈ S.artinGaloisDef_1462 P := by
      intro t ht
      have e : Polynomial.aeval (S.arithmeticAction σ) (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) t = S.arithmeticAction σ t - t := by simp
      rw [map_mul, Module.End.mul_apply, e]
      exact ((hτ σ hσ).2 t (hBA ht)).2
    obtain ⟨j, c₀, hj, hB'⟩ := h_step_hyp_53376 σ (h_step_hyp_42250 hσ) _ (mul_ne_zero h_step_hyp_7622 (Polynomial.X_sub_C_ne_zero 1)) B hB hrel
    obtain ⟨t₀, ht₀⟩ := artin_galois_nonempty_lem_20 S hB'
    obtain ⟨N, hN, h_step_hyp_62776⟩ := S.polynomial_rings_ne_zero_lem_404 σ t₀
    refine ⟨j * N, mul_ne_zero hj hN, _, fun t ht => ht.1, hB', fun t ht => ?_⟩
    have h_ne_zero_hyp_298 : ∀ h ∈ S.artinGaloisDef_1462 P, (S.arithmeticAction σ ^ j) h ∈ S.artinGaloisDef_1462 P := fun h hh => core_arithmetic_mem_lem_1192 _ artin_galois_exists_lem_314 j hh
    have hfix : ((S.arithmeticAction σ ^ j) ^ N) t₀ = t₀ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact matrix_linear_eq_lem_11232 h_step_hyp_62776 j
    rw [pow_mul]
    exact artin_galois_mem_lem_1014 _ h_ne_zero_hyp_298 ht.2 ht₀.2 hfix
  have h_exists_hyp_262 : ∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, n • (S.arithmeticAction τ t - t) = 0 := by
    intro t ht
    obtain ⟨n, hn, hnt⟩ := h_exists_hyp_142 t ht
    refine ⟨n, hn, fun τ hτ' => ?_⟩
    rw [smul_sub, ← map_nsmul, (hτ τ hτ').1 _ hnt, sub_self]
  let ord : (S.E ≃ₐ[S.k] S.E) → S.G.CoreArithmeticNs62 S.E → ℕ := fun τ t =>
    addOrderOf (QuotientAddGroup.mk (s := S.artinGaloisDef_1462 P) (S.arithmeticAction τ t - t))
  have h_exists_hyp_26 : ∀ t ∈ A, ∃ n : ℕ, ∀ τ ∈ F.fixingSubgroup, 0 < ord τ t ∧ ord τ t ≤ n := by
    intro t ht
    obtain ⟨n, hn, h⟩ := h_exists_hyp_262 t ht
    refine ⟨n, fun τ hτ' => ?_⟩
    have hz : n • (QuotientAddGroup.mk (s := S.artinGaloisDef_1462 P) (S.arithmeticAction τ t - t)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, h τ hτ', QuotientAddGroup.mk_zero]
    exact ⟨IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hz⟩),
      addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero hn) hz⟩
  have hmax : ∀ t ∈ A, ∃ τ ∈ F.fixingSubgroup, ∀ τ' ∈ F.fixingSubgroup, ord τ' t ≤ ord τ t := by
    intro t ht
    obtain ⟨n, hn⟩ := h_exists_hyp_26 t ht
    let V : Set ℕ := {m | ∃ τ ∈ F.fixingSubgroup, ord τ t = m}
    have coeff_ne_zero_of_val_lem : V.Nonempty := ⟨_, 1, one_mem _, rfl⟩
    have hbdd : BddAbove V := ⟨n, by rintro _ ⟨τ, hτ', rfl⟩; exact (hn τ hτ').2⟩
    obtain ⟨τ, hτ', heq⟩ := Nat.sSup_mem coeff_ne_zero_of_val_lem hbdd
    exact ⟨τ, hτ', fun τ' h_step_hyp_51768 => heq ▸ le_csSup hbdd ⟨τ', h_step_hyp_51768, rfl⟩⟩
  choose! h_matrix_hyp_52 h_step_hyp_18480 h_step_hyp_5828 using hmax
  obtain ⟨M₁, hM₁, A₁, h_abs_le_hyp_232, hA₁, h_step_hyp_11286⟩ := hper A subset_rfl hA
  let A' : Set (S.G.CoreArithmeticNs62 S.E) := (fun t => S.arithmeticAction (h_matrix_hyp_52 t) t) '' A₁
  have h_le_hyp_4516 : A' ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hτ _ (h_step_hyp_18480 t (h_abs_le_hyp_232 ht))).2 t (h_abs_le_hyp_232 ht)).1
  have hA' : S.IsMvpolyPolyEqZeroPred34 P A' :=
    ⟨h_le_hyp_4516.trans hA.1, h_step_hyp_21626 A₁ A' hA₁.2 fun p hp => ⟨h_matrix_hyp_52 p, h_step_hyp_52016 (h_step_hyp_18480 p (h_abs_le_hyp_232 hp)), p, hp, rfl⟩⟩
  obtain ⟨M₂, hM₂, A₂, h_step_hyp_17888, hA₂, h_step_hyp_61030⟩ := hper A' h_le_hyp_4516 hA'
  let A₃ : Set (S.G.CoreArithmeticNs62 S.E) := {t ∈ A₁ | S.arithmeticAction (h_matrix_hyp_52 t) t ∈ A₂}
  have h_exists_hyp_70 : S.IsMvpolyPolyEqZeroPred34 P A₃ := by
    refine ⟨fun t ht => hA.1 (h_abs_le_hyp_232 ht.1), h_step_hyp_21626 A₂ A₃ hA₂.2 fun p hp => ?_⟩
    obtain ⟨s, hs, rfl⟩ := h_step_hyp_17888 hp
    refine ⟨(h_matrix_hyp_52 s)⁻¹, h_step_hyp_52016 (inv_mem (h_step_hyp_18480 s (h_abs_le_hyp_232 hs))), ?_⟩
    rw [artin_galois_iff_lem_654]
    exact ⟨hs, hp⟩
  obtain ⟨a, b, R, hR, hab⟩ := hΦ (M₁ * M₂) (mul_ne_zero hM₁ hM₂)
  have h_step_hyp_18228 : ∀ t ∈ A₃, R • (S.arithmeticAction (h_matrix_hyp_52 t) t - t) ∈ S.artinGaloisDef_1462 P := by
    intro t ht
    have htA := h_abs_le_hyp_232 ht.1
    refine artin_galois_mem_of_poly_lem_2 _ artin_galois_exists_lem_314 hab ((hτ _ (h_step_hyp_18480 t htA)).2 t htA).2 ?_
    have h1 := artin_galois_mem_lem_304 _ artin_galois_exists_lem_314 (h_step_hyp_11286 t ht.1) M₂
    have h2 := artin_galois_mem_lem_304 _ artin_galois_exists_lem_314 (h_step_hyp_61030 _ ht.2) M₁
    rw [mul_comm M₂] at h2
    rw [map_sub]
    convert (S.artinGaloisDef_1462 P).sub_mem h2 h1 using 1
    abel
  have h_le_hyp_9768 : ∀ t ∈ A₃, ∀ τ ∈ F.fixingSubgroup, R.natAbs.factorial • (S.arithmeticAction τ t - t) ∈ S.artinGaloisDef_1462 P := by
    intro t ht τ hτ'
    have htA := h_abs_le_hyp_232 ht.1
    have hdvd : ord (h_matrix_hyp_52 t) t ∣ R.natAbs := by
      refine Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_)
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      exact h_step_hyp_18228 t ht
    have hle := (h_step_hyp_5828 t htA τ hτ').trans (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hdvd)
    obtain ⟨n, hn⟩ := h_exists_hyp_26 t htA
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_factorial (hn τ hτ').1 hle)
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨h_le_hyp_8124, h_exists_hyp_278⟩ := h_step_hyp_34274
  obtain ⟨g, hg⟩ := h_step_hyp_38530
  choose matrix_linear_mem_lem_2394 h_step_hyp_46588 using fun γ : S.G.CoreArithmeticNs62 S.E => (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 γ).polynomial_rings_eq_lem_40
  let T : Finset S.E := T₃ ∪ h_le_hyp_8124.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (matrix_linear_mem_lem_2394 γ)
  have hint : ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → ∀ x : S.G.CoreArithmeticNs62 S.E,
      (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Γ₀) → ∀ m : ℕ, S.Integral O (m • x) := by
    intro O h_step_hyp_24344 x hx m
    have h_mem_hyp_3152 : ∀ t ∈ T₃, t ∈ O := fun t ht => h_step_hyp_24344 t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have hT₄ : ∀ t ∈ h_le_hyp_8124, algebraMap S.k S.E t ∈ O := fun t ht =>
      h_step_hyp_24344 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
    have h_mem_hyp_544 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (matrix_linear_mem_lem_2394 γ) ∈ O := fun γ hγ l =>
      h_step_hyp_24344 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
    obtain ⟨H, -, hH, -, -⟩ := h_eq_hyp_8782 S O (hT₃ O h_mem_hyp_3152)
    have h_mem_hyp_1138 : ∀ γ ∈ (g : Set (S.G.CoreArithmeticNs62 S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((artin_galois_iff_lem_200 S O γ).2 ⟨_, PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 γ, matrix_linear_mem_lem_2394 γ, (h_step_hyp_46588 γ).1, (h_step_hyp_46588 γ).2, h_mem_hyp_544 γ hγ⟩)
    have h_step_hyp_41592 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 h_mem_hyp_1138
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (artin_galois_iff_lem_200 S O _).1 ((hH _).1 (h_step_hyp_41592 hnx))
    have h_step_hyp_19872 : S.Integral O x := (artin_galois_iff_lem_200 S O x).2 ⟨_, PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 x,
      h_exists_hyp_278 S.E O hT₄ n x _ y hn (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 x) hy ⟨o, ho, hyo, hyr⟩⟩
    exact (hH _).1 (H.nsmul_mem ((hH x).2 h_step_hyp_19872) m)
  have hR' : n₀ * R.natAbs.factorial ≠ 0 := mul_ne_zero hn₀ (Nat.factorial_ne_zero _)
  have h_step_hyp_15906 : S.CoreArithmeticNs3258 P P := by
    refine h_step_hyp_39844 _ hR' S K P hgen S₀ h_step_hyp_57074 h_step_hyp_19584 F hF T A₃ h_exists_hyp_70 fun x hx => ⟨fun τ hτ' => ?_, fun O hO =>
      hint O hO x (h_exists_hyp_142 x (h_abs_le_hyp_232 hx.1)) _⟩
    rw [map_nsmul, ← smul_sub, mul_smul]
    exact h_step_hyp_5026 _ (h_le_hyp_9768 x hx τ hτ')
  exact h_step_hyp_31924 S K K P P hgen h_step_hyp_15906 c hc c' hc'

end Corollaries.LogCotangent
