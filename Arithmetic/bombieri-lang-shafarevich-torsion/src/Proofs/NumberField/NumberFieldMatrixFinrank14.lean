import Proofs.NumberField.NumberFieldLinearMapComputable
import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.NumberField.NumberFieldMatrixFinrankEqZero

namespace AuxNs4304.AuxNs98

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module CategoryTheory AlgebraicGeometry AuxNs3983 Filter MonObj
open AuxNs4536 (aux_decl_563 AuxNs6036 AuxNs1812 numberFieldFinrankRingHomDef_10)

variable {K : aux_decl_563} [NumberField K] {A : AuxNs6036 K} {m : ℕ}

private def aux_sym_10633 (c : A.AuxNs6103 m) : AuxNs6103 A.auxDef_7647.auxDef_13534.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def auxDef_3596 (P : A.aux_sym_309) : aux_sym_3628 A.auxDef_7647.auxDef_13534 (RingHom.id K) := Additive.ofMul P

omit [NumberField K] in
private theorem aux_eq_lem_9414 (P : A.aux_sym_309) (j : ℤ) : auxDef_3596 (P ^ j) = j • auxDef_3596 P := rfl

private theorem aux_lem_12683 {g D D' : ℕ} {H H' : ℝ} {Ω : AuxNs4536.AuxNs1421 g} (h : numberFieldFinrankRingHomDef_10 Ω D H)
    (hD : D ≤ D') (hH : H ≤ H') : numberFieldFinrankRingHomDef_10 Ω D' H' := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hD, c.trans hH⟩

private theorem AuxNs4488.aux_sym_95 {g k Γ} {X : AuxNs3983 g k Γ} {D H} (h : X.AuxNs4488 D H) : 1 ≤ H := by
  obtain ⟨S, -, h⟩ := h.aux_sym_5528
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans h

private theorem AuxNs2341.mono {g k Γ} {X : AuxNs3983 g k Γ} {S T} (h : AuxNs2341 X S) (le : S ⊆ T) :
    AuxNs2341 X T := fun r r₀ hr F hF z => h r r₀ hr F hF fun x hx => z x (le hx)

private theorem aux_lem_7921 (aux_sym_4681 : AuxNs1812) (free : AuxNs1969) (rules : AuxNs2969) (aux_sym_555 : AuxNs4722)
    (principal : AuxNs3902) (aux_sym_7831 : auxDef_13673) (lift : AuxNs6016) (law : AuxNs6242) (aux_sym_9975 : AuxNs1616)
    (point : AuxNs792) {e C} (aux_sym_8652 : aux_sym_6479 e C) {c : A.AuxNs6103 m} {P : A.aux_sym_309} {q : ℝ}
    (hq : c.numberFieldTendstoNhdsDef P q) {ε : aux_sym_4014 →+* ℂ} {U} {t : Fin (dim A.auxDef_7647.auxDef_13534) → _}
    {u : _ →+ aux_sym_3628 _ (ε.comp (algebraMap K aux_sym_4014))} (hu : RingHomComplexDerivStruct (X := A.auxDef_7647.auxDef_13534) (U := U) t u) :
    ∃ (k : ℕ) (Z : AuxNs6204 (aux_sym_10633 c) u k) (X : _) (a : _) (W : AuxNs3983 (8 * A.aux_decl_432) 1 _) (ψ : Hom X W)
      (χ : Hom W X), Z.AuxNs3158 (e := ε) X ∧ (∀ j : ℤ, Z.auxDef_14182 (j • auxDef_3596 P) (j • a) ∧
        (j • a ∈ X.auxDef_170 ↔ j • auxDef_3596 P = 0)) ∧ ψ.AuxNs437 ∧
        (∀ x, χ.real (ψ.real x) = x) ∧ 0 ≤ q ∧ W.AuxNs329 (ψ.real a) (aux_sym_6090 e C (8 * A.aux_decl_432) (finrank ℚ K)) q := by
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (aux_sym_10633 c) U t u hu
  obtain ⟨X, hX⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨aux_sym_1762, ne, -⟩ := aux_sym_9975 K _ ε m _ U t u hu k Z X hX
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z X (auxDef_3596 P) hX
  obtain ⟨W, ψ, χ, hψ, hχ⟩ := principal _ _ _ X
  have index := finrank_ne_zero_lem_3 (K := K) (e := ε)
  have height : X.AuxNs6367 a q := by
    refine (rules _ _ _ X a q fixed).1 2 _ Z.aux_decl_263 index.1 aux_sym_1762 ne fun δ δ₀ => ?_
    filter_upwards [hq.eventually_lt_const (show q < q + δ / 4 by linarith), eventually_gt_atTop 0] with j hj j₀
    intro L _ _ i y hy
    obtain ⟨⟨x, hx⟩, e₁, -⟩ := ((aux_sym_4681.1 K A).2 (P ^ j)).2 m c
    obtain ⟨⟨x', hx'⟩, e₂, -⟩ := ((aux_sym_4681.1 K A).2 (P ^ j)⁻¹).2 m c
    obtain ⟨w, hw, e₃⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    have e₄ := free _ L K i _ _ y w hy hw
    have L₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    rw [e₁ x hx, e₂ x' hx', div_lt_iff₀ (by positivity), ← add_div] at hj
    rw [← div_le_iff₀' L₀, e₄, e₃, mul_div_assoc]
    push_cast
    linarith
  have pass := aux_sym_555 _ _ _ W _ _ X ψ a hψ
  exact ⟨k, Z, X, a, W, ψ, χ, hX, fun j => ⟨(ha j).1, (ha j).2.1⟩, hψ, hχ, height.1,
    aux_sym_7831 e C aux_sym_8652 _ _ W _ _ q index.1 index.2 (pass.1.2 fixed) ((pass.2 index.1 fixed q).2 height)⟩

omit [NumberField K] in
private theorem aux_lem_544 (σ : K →+* ℂ) : ∃ ε : aux_sym_4014 →+* ℂ, ε.comp (algebraMap K aux_sym_4014) = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K aux_sym_4014 := .tower_top (K := ℚ) K
  exact ⟨_, (IsAlgClosed.lift : aux_sym_4014 →ₐ[K] ℂ).comp_algebraMap⟩

private theorem aux_lem_26162 (A : AuxNs6036 K) : ∃ (ε : aux_sym_4014 →+* ℂ) (U : _) (t : Fin (dim A.auxDef_7647.auxDef_13534) → _)
    (u : _ →+ aux_sym_3628 _ (ε.comp (algebraMap K aux_sym_4014))), RingHomComplexDerivStruct (X := A.auxDef_7647.auxDef_13534) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (aux_sym_4014 →+* ℂ) := ⟨(IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AuxNs4536.aux_sym_4681.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K aux_sym_4014))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem aux_le_lem_2644 (e C : ℕ → ℕ → ℕ) (g d : ℕ) : 128 * aux_sym_6090 e C (8 * g) d ≤ auxDef_450 e C g d ∧
    d * aux_sym_6090 e C (8 * g) d ≤ auxDef_450 e C g d := by
  unfold auxDef_450
  constructor <;> gcongr <;> omega

private theorem aux_lem_498 {g k G Γ} {X : AuxNs3983 g k Γ} {W : AuxNs3983 G 1 Γ} {ψ : Hom X W} {χ : Hom W X}
    (h : ∀ x, χ.real (ψ.real x) = x) {ν : ℕ} {a} (o : ν • ψ.real a ∈ W.auxDef_170) : ν • a ∈ X.auxDef_170 := by
  have := χ.aux_mem_lem_2211 o
  rwa [map_nsmul, h] at this

private theorem of_ring_hom_alg_hom_lem_3 (dense : AuxNs6780) (h_step_6954 : AuxNs1231) {c : A.AuxNs6103 m}
    {P : A.aux_sym_309} {ε : aux_sym_4014 →+* ℂ} {U} {t : Fin (dim A.auxDef_7647.auxDef_13534) → _} {u : _ →+ aux_sym_3628 _ (ε.comp (algebraMap K aux_sym_4014))}
    (hu : RingHomComplexDerivStruct (X := A.auxDef_7647.auxDef_13534) (U := U) t u) {k} {Z : AuxNs6204 (aux_sym_10633 c) u k} {X} (hX : Z.AuxNs3158 (e := ε) X)
    {a} (ha : Z.auxDef_14182 ((1 : ℤ) • auxDef_3596 P) ((1 : ℤ) • a)) (h : AuxNs6036.IsDense (AuxNs6036.aux_sym_3863 P)) :
    AuxNs2341 X (.range fun ρ : Hom X X => ρ.real a) := by
  rw [one_smul, one_smul] at ha
  choose ρ hρ using fun f => h_step_6954 K _ ε m _ U t u hu k Z X f hX
  refine (dense K _ ε m _ U t u hu k Z X _ (fun f : A.toGrp ⟶ A.toGrp => auxDef_3596 (P ≫ f.hom.hom)) (fun f => (ρ f).real a)
    hX (fun f => ?_) fun O hO => ?_).mono (Set.range_comp_subset_range ρ fun ρ : Hom X X => ρ.real a)
  · refine (congrArg (·.left) (hρ f a)).trans ?_
    exact (congrArg (· ≫ f.hom.hom.left) ha).trans (Category.assoc _ _ _)
  · obtain ⟨_, ⟨f, rfl⟩, hf⟩ := h O hO
    exact ⟨f, hf⟩

private theorem aux_lem_4525 {B : ℕ → ℕ → ℕ} (aux_sym_8494 : AuxNs4536.idealLogFinsetDef_3 B) {c'}
    (linear : AuxNs4536.AuxNs403 c') : AuxNs4536.logDef_93 fun g d => B g d * (c' (g, d, 1) + 1) := by
  intro K _ A m c P q hq g₀ h σ Λ hΛ
  obtain ⟨S, hS, sum⟩ := aux_sym_8494 K A m c P q hq g₀ h
  obtain ⟨h₁, h₂⟩ := linear K A S σ Λ 1 hS hΛ one_ne_zero
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  beta_reduce
  generalize B A.aux_decl_432 (finrank ℚ K) = B at sum ⊢
  generalize c' (A.aux_decl_432, finrank ℚ K, 1) = D at h₁ h₂ ⊢
  have B₁ : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at sum
    linarith)
  have hD : D ≤ B * (D + 1) := by nlinarith
  have hH : D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) ≤
      (B * (D + 1) : ℕ) * (q + Real.log |(discr K : ℝ)|) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hD) D₀
    have := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) D)
    push_cast at *
    nlinarith
  exact ⟨h₁.imp fun _ o => ⟨o.1, aux_lem_12683 o.2 hD hH⟩, fun Ω o => aux_lem_12683 (h₂ Ω o) hD hH⟩

omit [NumberField K] in
private theorem of_matrix_ring_hom_lem_3 {B : AuxNs4256 K} {ε : aux_sym_4014 →+* ℂ} {g k g' k' : ℕ} {c : AuxNs6103 B.X (Fin m)}
    {u : (Fin g → ℂ) →+ aux_sym_3628 B (ε.comp (algebraMap K aux_sym_4014))} {Z : AuxNs6204 c u k} {X} (hX : Z.AuxNs3158 X)
    {Ω : AuxNs4536.AuxNs1421 g'} {N : Matrix (Fin g') (Fin g) ℂ} {Q : Matrix (Fin g) (Fin g') ℂ} (h_step_45585 : Q * N = k' • 1)
    (hN : ∀ x ∈ X.auxDef_170, ∃ l, N *ᵥ aux_sym_5201 X.Ω x = aux_sym_5201 Ω.1 (aux_sym_5846 l))
    (hQ : ∀ l, ∃ x ∈ X.auxDef_170, Q *ᵥ aux_sym_5201 Ω.1 (aux_sym_5846 l) = aux_sym_5201 X.Ω x) : AuxNs4536.matrixComplexDef_152 u.ker Ω k' := by
  have unit := Z.det_ne_zero.isUnit
  obtain ⟨R, hR⟩ := Z.aux_sym_5808.aux_lem_29120
  rw [hX.period] at hN hQ
  refine ⟨N * Z.linear⁻¹, Z.linear * Q, ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h_step_45585, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv _ unit]
  · obtain ⟨x, hx⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    rw [hR] at hx
    obtain ⟨l, hl⟩ := hN x ((hX.periods x).2 (by
      rw [Z.aux_sym_7629, hx, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      exact hz))
    exact ⟨Sum.elim l.1 l.2, (aux_sym_4240.aux_sym_7528.complex_eq_of_matrix_lem_102 Ω.1 _).symm.trans (hl.symm.trans (by rw [hx, mulVec_mulVec]))⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, e₁⟩ := hQ (n ∘ Sum.inl, n ∘ Sum.inr)
    rw [aux_sym_4240.aux_sym_7528.complex_eq_of_matrix_lem_102] at e₁
    have := (hX.periods x).1 hx
    rw [Z.aux_sym_7629, ← e₁, mulVec_mulVec] at this
    exact this

section

variable (aux_sym_4681 : AuxNs1812) (free : AuxNs1969) (rules : AuxNs2969) (aux_sym_555 : AuxNs4722)
  (principal : AuxNs3902) (aux_sym_7831 : auxDef_13673) (lift : AuxNs6016) (law : AuxNs6242) (aux_sym_9975 : AuxNs1616)
  (point : AuxNs792) {e C : ℕ → ℕ → ℕ} (aux_sym_8652 : aux_sym_6479 e C)
include aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652

private theorem aux_lem_19922 : AuxNs4536.auxDef_5716 (auxDef_450 e C) := fun K _ A m c P q hq => by
  obtain ⟨ε, U, t, u, hu⟩ := aux_lem_26162 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, h_step_20693, hν, h⟩ :=
    aux_lem_7921 aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652 hq hu
  have B := (aux_le_lem_2644 e C A.aux_decl_432 (finrank ℚ K)).1
  refine h.imp (fun o => ⟨ν, h_step_20693, by omega, ?_⟩) fun ⟨_, _, _, _, Y, _, _, _, _, low⟩ => (AuxNs4488.aux_sym_95 low).trans ?_
  · have := (ha ν).2.1 (natCast_zsmul a ν ▸ aux_lem_498 hχ o)
    rwa [natCast_zsmul] at this
  · gcongr
    omega

variable (aux_sym_10485 : AuxNs96) (dense : AuxNs6780) (h_step_6954 : AuxNs1231)
include aux_sym_10485 dense h_step_6954

private theorem aux_lem_10373 (aux_sym_3750 : AuxNs6683) (good : AuxNs5974) :
    AuxNs4536.idealLogFinsetDef_3 (auxDef_450 e C) := fun K _ A m c P q hq g₀ h => by
  obtain ⟨ε, U, t, u, hu⟩ := aux_lem_26162 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, h_step_20693, -, hν⟩ :=
    aux_lem_7921 aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652 hq hu
  obtain ⟨off, on⟩ := aux_sym_10485 _ _ _ X a ν g₀ h_step_20693.ne' (of_ring_hom_alg_hom_lem_3 dense h_step_6954 hu hX (ha 1).1 h)
  obtain ⟨g', -, k', -, Y, φ, b, -, hb, low⟩ := hν.resolve_left fun o => off (aux_lem_498 hχ o)
  obtain ⟨S, hS, sum⟩ := low.aux_sym_5528
  obtain ⟨T, hT, out⟩ := (aux_sym_3750 K).2.2 S
  replace hb := χ.aux_mem_lem_2211 hb
  rw [map_sub, map_nsmul, hχ] at hb
  refine ⟨T, fun w hw => AuxNs4536.aux_iff_lem_128.2 (AuxNs2426.aux_iff_lem_128.2 (good K _ ε m _ U t u hu k Z X S w hX
    (on _ _ Y (χ.comp φ) b hb S hS) (out w hw))), ?_⟩
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (aux_le_lem_2644 e C A.aux_decl_432 (finrank ℚ K)).2) q₀
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left sum (zero_le_one.trans d₁)]

private theorem aux_lem_6728 (inside : AuxNs2684) (classical : AuxNs6857) {c : A.AuxNs6103 m} {P : A.aux_sym_309} {q : ℝ}
    (hq : c.numberFieldTendstoNhdsDef P q) (g₀ : dim A.auxDef_7647.auxDef_13534 ≠ 0)
    (h : AuxNs6036.IsDense (AuxNs6036.auxDef_164 P)) {ε : aux_sym_4014 →+* ℂ} {U} {t : Fin (dim A.auxDef_7647.auxDef_13534) → _}
    {u : _ →+ aux_sym_3628 _ (ε.comp (algebraMap K aux_sym_4014))} (hu : RingHomComplexDerivStruct (X := A.auxDef_7647.auxDef_13534) (U := U) t u) :
    ∃ h ≤ 8 * A.aux_decl_432, ∃ (Ω : AuxNs4536.AuxNs1421 h) (k : ℕ), 0 < k ∧
      k ≤ auxDef_450 e C A.aux_decl_432 (finrank ℚ K) ∧ AuxNs4536.matrixComplexDef_152 u.ker Ω k ∧ numberFieldFinrankRingHomDef_10 Ω
        (auxDef_450 e C A.aux_decl_432 (finrank ℚ K)) (auxDef_450 e C A.aux_decl_432 (finrank ℚ K) * q) := by
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, hψ, hχ, q₀, ν, h_step_20693, -, hν⟩ :=
    aux_lem_7921 aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652 hq hu
  have off := (aux_sym_10485 _ _ _ X a ν g₀ h_step_20693.ne' (of_ring_hom_alg_hom_lem_3 dense h_step_6954 hu hX (ha 1).1 fun O hO =>
    (h O hO).imp fun _ o => ⟨((aux_sym_4681.1 K A).2 P).1 o.1, o.2⟩)).1
  obtain ⟨g', hg', k', hk', Y, φ, b, hφ, hb, low⟩ := hν.resolve_left fun o => off (aux_lem_498 hχ o)
  obtain ⟨N, Q, h_step_45585, hN, hQ⟩ := inside _ _ _ X _ W ψ χ g' k' Y φ a b ν hψ hχ hφ h_step_20693.ne'
    (dense K _ ε m _ U t u hu k Z X ℤ (fun j => j • auxDef_3596 P) (fun j => j • a) hX (fun j => (ha j).1) fun O hO => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h O hO
      exact ⟨j, by rw [← aux_eq_lem_9414]; exact hj⟩) hb
  obtain ⟨L, _, _, i, y, hy, deg, height⟩ := low.aux_sym_1156
  have B := (aux_le_lem_2644 e C A.aux_decl_432 (finrank ℚ K)).1
  refine ⟨g', hg', ⟨Y.Ω, Y.aux_sym_5808⟩, k', Y.ne_zero.bot_lt, by omega, of_matrix_ring_hom_lem_3 hX h_step_45585 hN hQ,
    aux_lem_12683 (classical g' ⟨Y.Ω, Y.aux_sym_5808⟩ L i y hy) (by omega) ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 B) q₀
  push_cast at this
  linarith

private theorem aux_lem_15062 (inside : AuxNs2684) (classical : AuxNs6857) :
    AuxNs4536.auxDef_8407 (auxDef_450 e C) := fun K _ A m c P q hq g₀ h σ Λ hΛ => by
  obtain ⟨ε, rfl⟩ := aux_lem_544 σ
  obtain ⟨u, U, t, rfl, h₁, h₂, h₃, h₄⟩ := hΛ
  exact aux_lem_6728 aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652 aux_sym_10485 dense h_step_6954
    inside classical hq g₀ h (t := t) (u := u) ⟨h₁, h₂, h₃, h₄⟩

end

theorem aux_decl_435 : AuxNs1812 → AuxNs1969 → AuxNs2969 → AuxNs4722 → AuxNs3902 → AuxNs6683 → auxDef_13673 →
    AuxNs96 → AuxNs2684 → AuxNs6016 → AuxNs6242 → AuxNs1616 → AuxNs792 → AuxNs6780 → AuxNs1231 → AuxNs5974 →
    AuxNs6857 → AuxNs3439 :=
  fun aux_sym_4681 free rules aux_sym_555 principal aux_sym_3750 aux_sym_7831 aux_sym_10485 inside lift law aux_sym_9975 point dense h_step_6954 good
    classical _ _ aux_sym_8652 =>
  have aux_sym_8494 := aux_lem_10373 aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652 aux_sym_10485 dense
    h_step_6954 aux_sym_3750 good
  ⟨aux_lem_19922 aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652, aux_sym_8494,
    aux_lem_15062 aux_sym_4681 free rules aux_sym_555 principal aux_sym_7831 lift law aux_sym_9975 point aux_sym_8652 aux_sym_10485 dense h_step_6954
      inside classical, fun _ => aux_lem_4525 aux_sym_8494⟩

end AuxNs4304.AuxNs98
