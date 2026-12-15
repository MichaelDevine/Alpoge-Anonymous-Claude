import Proofs.CoreArithmetic.XConvexMeasureNs1340

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.X
open Matrix PolynomialRingsNs280 K CoreArithmeticNs2402 IsLocalRing MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64 Over)
open PolynomialRingsNs1684 (matrixMatrixDef_106)
open MatrixLinearNs1452.CoreArithmeticNs1874 (combinatorics_graph_mem_lem_60)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {L M N N' d : ℕ} {r : PolynomialRingsNs1660 e.toLoc} {𝔞 : MatrixLinearNs2008 r N}
  {P P' Q Q' : ArtinGaloisNs1088 e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : CoreArithmeticNs1920 e.s.N A}
theorem core_arithmetic_mem_of_coprime_lem_6 (h3 : 3 < p) {j : ℕ} {κ} (h : ∀ M : ℕ, M.Coprime p → ∃ α, ArtinGaloisNs3002 D D (p ^ j) α ∧ IsNormLePred52 M (matrix_linear_prop_lem_860 p α) κ ∧ matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3) :
    κ ∈ matrix_linear_exists_lem_1216 D p 3 := by
  choose! α u v w using h
  choose! A hA using fun M c => (complex_analytic_iff_lem_66.1 (u M c)).2.2.2.2.1
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ combinatorics_graph_prop_lem_2.ne_zero
  haveI : NeZero (p ^ j * p ^ j) := ⟨mul_ne_zero p0 p0⟩
  let cl : ℕ → CoreArithmeticNs1920 D.n (ZMod (p ^ j * p ^ j)) := fun M => (A M).map Int.cast
  obtain ⟨c, hc⟩ : ∃ c, ∀ M : ℕ, M.Coprime p → ∃ M' : ℕ, M'.Coprime p ∧ M ∣ M' ∧ cl M' = c := by
    by_contra! z
    choose m s t using z
    exact t _ _ (Nat.Coprime.prod_left fun c _ => s c) (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) rfl
  have key : ∀ M M' : ℕ, M.Coprime p → M'.Coprime p → cl M = cl M' → ∃ Z, matrixMatrixDef_106 Z = ((1 : ℕ) : ℚ) • ((α M)⁻¹ * α M') := fun M M' s s' t => by
    obtain ⟨B, hB⟩ := (complex_analytic_iff_lem_66.1 (u M s)).2.2.2.2.2
    choose Z IsConvexMeasureExistsPred82 using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ t a b)
    have q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
    have : α M' = α M + ((p ^ j : ℕ) : ℚ) • matrixMatrixDef_106 (of Z) := Matrix.ext fun a b => mul_left_cancel₀ q (by
      have h1 : ((A M a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M s) a b
      have h2 : ((A M' a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M' s') a b
      have h3 := congrArg (Int.cast : ℤ → ℚ) (IsConvexMeasureExistsPred82 a b)
      rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h3
      show _ = _ * (α M a b + _ * (Z a b : ℚ))
      linear_combination h3)
    exact ⟨1 + B * of Z, ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans (show matrixMatrixDef_106 1 + matrixMatrixDef_106 _ = _ by
      rw [matrix_eq_lem_350, matrix_eq_lem_1324, hB, this, mul_add, core_arithmetic_eq_lem_21856 (u M s), Nat.cast_one, one_smul, smul_mul_assoc, mul_smul_comm])⟩
  obtain ⟨M₀, c₀, -, t₀⟩ := hc 1 (Nat.coprime_one_left p)
  have i := norm_lt_lem_98 (p := p) (u M₀ c₀) ▸ coprime_exists_lem_14 h3 (w M₀ c₀)
  rw [← one_mul κ, ← core_arithmetic_eq_lem_19198 (u M₀ c₀), mul_assoc]
  refine matrix_mem_lem_130 (w M₀ c₀) (core_arithmetic_mem_lem_744 h3 fun M _ s => ?_)
  obtain ⟨M', s', l, t⟩ := hc M s
  obtain ⟨-, g1, g2, coreArithmeticDef_2204, -⟩ := complex_analytic_iff_lem_66.1 (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 (u M₀ c₀)) (u M' s'))
  obtain ⟨γ, m, q⟩ := artin_galois_le_lem_2804 (complex_analytic_iff_lem_66.2 ⟨one_pos, g1, g2, coreArithmeticDef_2204, key _ _ c₀ s' (t₀.trans t.symm), by
    rw [Matrix.mul_inv_rev, inv_eq_left_inv (core_arithmetic_eq_lem_13728 (u M₀ c₀))]; exact key _ _ s' c₀ (t.trans t₀.symm)⟩) (Nat.coprime_one_left p)
    three_pos (matrix_linear_eq_lem_12938 h3) (matrix_eq_lem_1392 (p := p) _ _ ▸ matrix_mem_lem_130 i (w M' s'))
  exact ⟨γ, m, norm_le_lem_270.2 fun z => by
    rw [← q, matrix_eq_lem_1392]
    exact (core_arithmetic_le_lem_1774 (norm_nonneg _)).matrix_det_eq_zero_lem_2 ((norm_le_lem_270.1 (v M' s') z).mono (ideal_dvd_lem_2 z l)) (norm_nonneg _) (core_arithmetic_mem_lem_518 i)
      ((norm_le_lem_270.1 (v M' s') z).symm.core_arithmetic_eq_lem_12460 (norm_le_lem_1184 z _) (core_arithmetic_mem_lem_518 (w M' s')))⟩
theorem core_arithmetic_eq_lem_17118 (h : MatrixLinearNs974 e N Γ) (h' : MatrixLinearNs974 e N' Γ') : MatrixLinearNs974 e (N + N') (Γ * Γ') := fun F _ _ f =>
  let ⟨g, u, t⟩ := h F f; let ⟨g', u', t'⟩ := h' F f
  ⟨g * g', mul_mem u u', by rw [Matrix.map_mul, t, t', smul_mul_smul_comm, pow_add]⟩
theorem core_arithmetic_mem_lem_738 (h : MatrixLinearNs974 e N Γ) (τ : A →+* B) : MatrixLinearNs974 e N (Γ.map τ) := fun F _ _ f => h F (f.comp τ)
theorem core_arithmetic_eq_lem_2114 (t : IsUnit (2 : A)) (h : Γ ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) : MatrixLinearNs974 e 0 Γ := fun _ _ _ f =>
  ⟨_, combinatorics_graph_mem_lem_60 f t (fun _ _ => trivial) h, by rw [pow_zero, one_smul]⟩
theorem core_arithmetic_ne_zero_lem_808 : MatrixLinearNs974 e 1 (coeffDef_30 p e.H e.μ A) := fun F _ _ f =>
  have z : (p : F) ≠ 0 := Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero
  ⟨_, MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 (-e.μ) (u := Units.mk0 _ z) trivial trivial), by
    rw [linear_recurrence_eq_lem_474, coeffDef_30, PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 i)
    rw [Pi.smul_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z,
      dotProduct_neg, Int.toNat_of_nonneg (by omega)]
    rfl⟩
theorem matrix_abs_eq_lem_40 {φ : A →+* A} (h : MatrixLinearNs974 e 1 Γ) (N : ℕ) : MatrixLinearNs974 e N (IsAbsPropPred12 φ Γ N) := by
  induction N with
  | zero => exact fun _ _ _ f => ⟨1, one_mem _, by rw [pow_zero, one_smul]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩
  | succ N i => exact core_arithmetic_eq_lem_17118 (core_arithmetic_mem_lem_738 i φ) h
def ArtinGaloisNs1148 (e : ConvexMeasureNs1330 D 𝒞 p) : Prop := ∀ k : CoreArithmeticNs1920 e.s.N e.W, Lie.MatrixLinearNs34 e.H.L k → e.C (k.map e.W.subtype) ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ → k ∈ MatrixLinearNs1452.G e.H ⊤ ⊤
theorem artin_galois_exists_lem_598 (k : PolynomialRingsNs1928 WittSubspaceNs754) (aut : MatrixLinearNs1452.IsArtinGaloisExistsPred448) : PolynomialRingsNs1928 ArtinGaloisNs1148 := (k.core_arithmetic_eq_lem_264 ((matrix_linear_exists_lem_1078 aut).core_arithmetic_eq_lem_264 (matrix_linear_exists_lem_1078 MatrixLinearNs1452.ArtinGaloisNs688))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := linear_recurrence_exists_lem_90 (e := e) κ.coeff_nat_deg_sum_iff_lem l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.tac_step_4 κ.matrix_linear_eq_lem_7568).IsCoreArithmeticEqPred2
  have w := u _ o
  have w' := u ℂ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l j fun _ => trivial)
  rw [(v _ ⊤ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
  have q : ∀ {δ : CoreArithmeticNs1920 e.s.N ℤ} {k k₀ : CoreArithmeticNs1920 e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (polynomial_rings_prop_lem_392 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, combinatorics_graph_mem_lem_60 j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (combinatorics_graph_mem_lem_60 j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact matrix_eq_lem_2352 (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀
def IsCoreArithmeticExistsPred300 (e : ConvexMeasureNs1330 D 𝒞 p) : Prop := ∀ d (α : CoreArithmeticNs1920 D.n ℚ) y (E : ArtinGaloisNs1316 e), ArtinGaloisNs3002 D D d α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 → CoreArithmeticNs3762.Frame e.s y E →
  ∃ g : CoreArithmeticNs1920 e.s.N ℂ, g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ) ∧ E * coeff_deg_sum_mem_lem α = g * E
theorem core_arithmetic_eq_lem_13710 (r : PolynomialRingsNs1660 e.toLoc) (G : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W)) (N : ℕ) :
    (G.map (r.φ₁ ^ N : _ →+* _)).map constantCoeff = (G.map constantCoeff).map (e.artinGaloisDef_1360 ^ N : _ →+* _) := by
  induction N with
  | zero => rfl
  | succ N i => rw [← artin_galois_eq_lem_4024, ← artin_galois_eq_lem_4024, ← i]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun (core_arithmetic_eq_lem_21494 r) _).symm
namespace WittSubspaceNs754
variable (κ : WittSubspaceNs754 e)
include κ
theorem core_arithmetic_mem_lem_816 {F : Type} [CommRing F] (j : e.W →+* F) {g h : CoreArithmeticNs1920 e.s.N F} (u : g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) (v : g * h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) :
    h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [← mul_assoc, mul_eq_one_comm.1 i, one_mul] using mul_mem m v
theorem core_arithmetic_mem_lem_758 {F : Type} [CommRing F] (j : e.W →+* F) {g h : CoreArithmeticNs1920 e.s.N F} (u : g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) (v : h * g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) :
    h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [mul_assoc, i, mul_one] using mul_mem v m
theorem absDef_436 (j : e.W →+* A) : IsUnit (2 : A) := .of_mul_eq_one_right _ ((κ.tac_step_4 κ.matrix_linear_eq_lem_7568).map j).IsCoreArithmeticEqPred2
theorem core_arithmetic_prop_lem_98 {γ : CoreArithmeticNs1920 e.s.N e.W} {h h'} (u : h ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) (u' : h' ∈ MatrixLinearNs1452.G e.H ⊤ ⊤)
    (t : h' * γ.map e.W.subtype = (p : e.K) ^ N • h) : MatrixLinearNs974 e N γ := fun F _ _ f => by
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun w z => ideal_eq_zero_lem_28 κ.matrix_linear_eq_lem_7568 fun n =>
    (ValuationRing.dvd_total _ w).resolve_right fun s => by simpa [z, combinatorics_graph_prop_lem_2.ne_zero] using map_dvd f s
  have s := congrArg (fun M => (h'⁻¹ * M).map (IsFractionRing.lift i : e.K →+* F)) t
  simp only [← mul_assoc, (κ.convexMeasureDef_680 u').2.1, one_mul, mul_smul_comm] at s
  refine ⟨_, combinatorics_graph_mem_lem_60 (IsFractionRing.lift i) IsCoreArithmeticEqPred2 (fun _ _ => trivial) (mul_mem (κ.convexMeasureDef_680 u').2.2 u), Matrix.ext fun a b => ?_⟩
  exact (IsFractionRing.lift_algebraMap i _).symm.trans ((congrFun₂ s a b).trans
    (by rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; rfl))
variable (core_arithmetic_eq_lem_15832 : IdealStruct8 e)
include core_arithmetic_eq_lem_15832
theorem core_arithmetic_eq_lem_6600 (u : 𝔞.b ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) : MatrixLinearNs974 e N 𝔞.Γ ∧ MatrixLinearNs974 e 1 𝔞.G := by
  obtain ⟨_, _, γ, w, w', t, -, ⟨g₀, α, α', β, β', rfl, h, -, -, s, -, s'⟩, -⟩ := 𝔞.ok
  have n : ∀ k : CoreArithmeticNs1920 e.s.N (MatrixLinearNs1250 1 e.W), IsArtinGaloisNeZeroPred6 e.H ⊤ k ∧ k.map constantCoeff = 1 → MatrixLinearNs974 e 0 k := fun k h => core_arithmetic_eq_lem_2114 (κ.absDef_436 C) (core_arithmetic_eq_lem_15832 _ C k h.1
    fun i j z => not_isUnit_zero (congrFun₂ (show (k - 1).map constantCoeff = 0 from (constantCoeff.mapMatrix.map_sub k 1).trans
      (sub_eq_zero.2 (h.2.trans (map_one _).symm))) i j ▸ z.map constantCoeff : IsUnit ((0 : CoreArithmeticNs1920 e.s.N e.W) i j)))
  have b := h β (by simp)
  have g : MatrixLinearNs974 e 0 g₀ := fun F _ _ f => by
    obtain ⟨g, m, q⟩ := κ.core_arithmetic_prop_lem_98 (N := 1) w.1 (mul_mem u (abs_mem_lem_262 w.1)) (w.2.2.trans (by rw [pow_one])) F f
    obtain ⟨g', m', q'⟩ := core_arithmetic_ne_zero_lem_808 (e := e) F f
    rw [Matrix.map_mul, q', smul_mul_assoc] at q
    exact ⟨_, κ.core_arithmetic_mem_lem_816 f m' (smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 combinatorics_graph_prop_lem_2.ne_zero)) q ▸ m), by rw [pow_zero, one_smul]⟩
  rw [s, s', ← sum_iff_lem_76 (det_eq_of_matrix_lem_126 b.1)]
  exact ⟨zero_add N ▸ core_arithmetic_eq_lem_17118 (n β' (h β' (by simp))) (core_arithmetic_mem_lem_738 (κ.core_arithmetic_prop_lem_98 w.1 w'.1 t) C), core_arithmetic_eq_lem_17118 core_arithmetic_ne_zero_lem_808 (core_arithmetic_eq_lem_17118 (core_arithmetic_eq_lem_17118
    (core_arithmetic_mem_lem_738 (n _ ⟨linear_recurrence_eq_lem_872 b.1, by rw [sum_iff_lem_76 (det_eq_of_matrix_lem_126 b.1), b.2, inv_one]⟩) _) (core_arithmetic_mem_lem_738 g C)) (n α (h α (by simp))))⟩
theorem core_arithmetic_mem_of_ideal_lem_2 {u v : CoreArithmeticNs1920 e.s.N e.w.V} (a : IsArtinGaloisNeZeroPred6 e.H ⊤ u) (b : IsArtinGaloisNeZeroPred6 e.H ⊤ v) (c : MatrixLinearNs1452.IsIdealMemPred4 (maximalIdeal _) u v)
    (h : v.map e.w.V.subtype ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) : u.map e.w.V.subtype ∈ MatrixLinearNs1452.G e.H ⊤ ⊤ := by
  rw [← nonsing_inv_mul_cancel_right v u (det_eq_of_matrix_lem_126 b), Matrix.map_mul]
  refine mul_mem (combinatorics_graph_mem_lem_60 _ (κ.absDef_436 e.ι) (fun _ _ => trivial) (core_arithmetic_eq_lem_15832 _ e.ι _ (linear_recurrence_eq_lem_954 a (linear_recurrence_eq_lem_872 b)) fun i j => ?_)) h
  rw [← mul_nonsing_inv v (det_eq_of_matrix_lem_126 b), ← sub_mul, mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (c i l)
end WittSubspaceNs754
theorem core_arithmetic_eq_lem_15016 (κ : WittSubspaceNs754 e) {g b h : CoreArithmeticNs1920 e.s.N e.K} (u : g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) (N : ℕ) :
    e.mvpolyPolyMvpolyDef_246 (g * b * (g.map e.σ)⁻¹) N (g * h) = g * e.mvpolyPolyMvpolyDef_246 b N h := by
  induction N with
  | zero => rfl
  | succ N i => rw [Loc.mvpolyPolyMvpolyDef_246, i, Matrix.map_mul, ← mul_assoc, mul_assoc _ _ (g.map _), (κ.convexMeasureDef_680 (abs_mem_lem_262 u)).2.1, mul_one, mul_assoc, Loc.mvpolyPolyMvpolyDef_246]
theorem core_arithmetic_eq_lem_9418 {a : ComplexAnalyticNs64 e.w 𝒞 e.s L} {x h k} (w : IsSubmoduleLtPred2 a P x h k) (g) : IsSubmoduleLtPred2 a (P.matrix_linear_exists_lem g) x (g * h) k :=
  let ⟨E, o, t⟩ := w; ⟨E, o, show e.C g * P.E = _ by rw [t, mul_assoc, nat_deg_eq_lem _ g, Matrix.mul_assoc]⟩
theorem core_arithmetic_eq_lem_11274 (κ : WittSubspaceNs754 e) (core_arithmetic_eq_lem_1400 : IsCoreArithmeticMemPred60 (rfl : IsCoreArithmeticExistsPred52 = PolynomialRingsNs1928 _) e) (s : 𝔞.AbelianHeightsNs16 P Q) {g} (u : g ∈ MatrixLinearNs1452.G e.H ⊤ ⊤) :
    ∃ 𝔟 : MatrixLinearNs2008 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.AbelianHeightsNs16 (P.matrix_linear_exists_lem g) (Q.matrix_linear_exists_lem g) := by
  have w : ∀ h G, e.CoreArithmeticNs2910 ⊤ 𝔞.b h G → e.CoreArithmeticNs2910 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (core_arithmetic_eq_lem_15016 κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, MatrixLinearNs718 P h 𝔞.b → MatrixLinearNs718 (P.matrix_linear_exists_lem g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (core_arithmetic_eq_lem_1400.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (core_arithmetic_eq_lem_15016 κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, z, k, z', k', artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', schemes_curves_eq_lem_3746 t g, schemes_curves_eq_lem_3746 t' g, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, z, k, z', k', artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, ⟨T.1, core_arithmetic_eq_lem_9418 T.2 g⟩,
    ⟨T'.1, (core_arithmetic_eq_lem_15016 κ u N).symm ▸ core_arithmetic_eq_lem_9418 T'.2 g⟩, l⟩

end PureShimura.CoreArithmeticNs1734.X
