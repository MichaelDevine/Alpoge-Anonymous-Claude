import Proofs.ArtinGalois.E7PrimeCoprimeLe
import Proofs.MatrixLinear.MatrixLinearNs1720MatrixLinearMvpoly
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs2018
open Matrix PureShimura.E PureShimura.E.MatrixLinearNs1720 PureShimura.Z.ConvexMeasureSitesNs PureShimura.L IsUltrametricDist
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 Eqv)
open W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {M a b r j : ℕ} {ε : CoreArithmeticNs1920 D.n ℚ_[l]} {α β : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ}

omit [Fact l.Prime] in
theorem core_arithmetic_le_lem_4224 (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (h : IsPolynomialRingsNeZeroPred D) : ArtinGaloisNs452 D := fun x z => by
  obtain ⟨⟨U, c, e, t⟩, -⟩ := sp D
  obtain ⟨t1, t2, -⟩ := t _ (show D.y₀ ∈ D.X from mem_connectedComponentIn D.mem)
  rcases h.2 U fun x y m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [matrix_eq_lem_1910, mulVec_add, show ad D.L ℚ y *ᵥ v = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 q y) m, add_zero]
    exact neg_mem (t1.1.2.1 y m u p) with rfl | rfl
  · exact (h.1 ((submodule_iff_lem_198 (W := ⊥)).2 (fun v m => by rw [(Submodule.mem_bot ℚ).1 m]; ext; simp [matrix_linear_prop_of_prime_lem_26]) t2)).elim
  · exact (Submodule.disjoint_def.1 c.disjoint) x trivial ((e x).2 z)
theorem artinGaloisDef : 0 < l := (Fact.out : l.Prime).pos
theorem sum_le_lem_8 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem core_arithmetic_le_lem_1202 {n : ℕ} {A : CoreArithmeticNs1920 n ℚ} (h : A ∈ MatrixLinearNs2774 n) : ‖coeff_deg_sum_mem_lem ℚ_[l] A‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (norm_le_lem_1184 zero_le_one).2 fun i j => by simpa using Padic.norm_int_le_one (A i j)
theorem int {n : ℕ} {A : CoreArithmeticNs1920 n ℚ} (h : ArtinGaloisNs846 (PolynomialRingsNs1146 l) A) (c : ‖coeff_deg_sum_mem_lem ℚ_[l] A‖ ≤ 1) : A ∈ MatrixLinearNs2774 n := by
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = A i j := fun i j => by
    obtain ⟨k, z, e⟩ := h i j
    obtain ⟨w, rfl⟩ := val_iff_lem_160 (l := l) (z := z) (j := k) (by
      rw [← Rat.cast_intCast, ← e, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((norm_le_lem_1184 zero_le_one).1 c i j))
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (artinGaloisDef (l := l)).ne')) (by rw [e]; push_cast; rfl)⟩
  choose z hz using this
  exact ⟨of z, Matrix.ext hz⟩
theorem matrix_linear_iff_lem_630 {n : ℕ} (A : CoreArithmeticNs1920 n ℚ) (k : ℤ) : ‖coeff_deg_sum_mem_lem ℚ_[l] ((l : ℚ) ^ k • A)‖ = (l : ℝ) ^ (-k) * ‖coeff_deg_sum_mem_lem ℚ_[l] A‖ := by
  rw [matrix_eq_lem_1030, norm_smul, Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow]
theorem matrixLinearDef_1552 (k : ℤ) : (l : ℚ) ^ k ∈ PolynomialRingsNs1146 l := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨0, l ^ m, by simp⟩, ⟨m, 1, by simp [(artinGaloisDef (l := l)).ne']⟩]
theorem det_card_eq_lem_14 (h : α ∈ CoreArithmeticNs1252 D l M) : D.MatrixLinearNs62 D α := h.2.1.elim fun _ d => det_card_eq_lem_12 d.2.1.isUnit h.1.1 h.1.2
theorem matrix_linear_eq_lem_7206 (h : α ∈ CoreArithmeticNs1252 D l M) (h' : β ∈ CoreArithmeticNs1252 D l M) : α * β ∈ CoreArithmeticNs1252 D l M := by
  obtain ⟨γ, m, e⟩ := (subsetEqualIndicator l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective Rat.cast_injective ((map_mul (coeff_deg_sum_mem_lem ℚ_[l]) α β).trans e)]
theorem core_arithmetic_ne_zero_lem_188 (h : α ∈ CoreArithmeticNs1252 D l M) : α⁻¹ ∈ CoreArithmeticNs1252 D l M := by
  obtain ⟨-, α', B, i, p, q, s, e⟩ := (core_arithmetic_iff_lem_988 artinGaloisDef).1 h
  refine (core_arithmetic_iff_lem_988 artinGaloisDef).2 ⟨(det_eq_lem_346 (det_card_eq_lem_14 h)).2.2, α, -(B * α'), ?_⟩
  rw [inv_eq_right_inv i]
  refine ⟨mul_eq_one_comm.1 i, q, p, fun i j => neg_mem (s.mul q i j), ?_⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem matrix_eq_lem_202 (h : α ∈ CoreArithmeticNs1252 D l M) : CoreArithmeticNs3878 (l ^ j) α ↔ ‖coeff_deg_sum_mem_lem ℚ_[l] α‖ ≤ (l : ℝ) ^ j ∧ ‖coeff_deg_sum_mem_lem ℚ_[l] α⁻¹‖ ≤ (l : ℝ) ^ j := by
  have k : ∀ α ∈ CoreArithmeticNs1252 D l M, (∃ A, matrixMatrixDef_106 A = ((l ^ j : ℕ) : ℚ) • α) ↔ ‖coeff_deg_sum_mem_lem ℚ_[l] α‖ ≤ (l : ℝ) ^ j := fun α h => by
    obtain ⟨-, _, _, -, p, -⟩ := (core_arithmetic_iff_lem_988 artinGaloisDef).1 h
    rw [← inv_mul_le_one₀ (pow_pos (zero_lt_one.trans sum_le_lem_8) j), ← zpow_natCast, ← _root_.zpow_neg, ← matrix_linear_iff_lem_630, Nat.cast_pow, ← zpow_natCast]
    exact ⟨core_arithmetic_le_lem_1202, int (p.smul (matrixLinearDef_1552 _))⟩
  exact ⟨fun ⟨_, _, A, B, p, q⟩ => ⟨(k _ h).1 ⟨A, p⟩, (k _ (core_arithmetic_ne_zero_lem_188 h)).1 ⟨B, q⟩⟩, fun ⟨p, q⟩ => let ⟨A, p⟩ := (k _ h).2 p
    let ⟨B, q⟩ := (k _ (core_arithmetic_ne_zero_lem_188 h)).2 q; ⟨pow_pos artinGaloisDef _, (det_mem_lem_28 (det_card_eq_lem_14 h)).ne_zero, A, B, p, q⟩⟩
theorem norm_iff_of_coprime_lem (c : M.Coprime l) (h : α ∈ CoreArithmeticNs1252 D l M) :
    ‖coeff_deg_sum_mem_lem ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ a), submoduleDef_162 γ = α := by
  have k : ∀ S, α = 1 + (M * l ^ a) • S → (‖coeff_deg_sum_mem_lem ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ‖coeff_deg_sum_mem_lem ℚ_[l] S‖ ≤ 1) := fun S e => by
    rw [e, map_add, map_one, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ, matrix_eq_lem_1030, norm_smul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul, Padic.norm_p, inv_pow]
    exact mul_le_iff_le_one_right (inv_pos.2 (pow_pos (zero_lt_one.trans sum_le_lem_8) a))
  refine ⟨fun p => ?_, fun ⟨γ, p, e⟩ => let ⟨S, s, t⟩ := core_arithmetic_exists_lem_1254 (core_arithmetic_mem_lem_1012 p); (k S (e ▸ t)).2 (core_arithmetic_le_lem_1202 s)⟩
  obtain ⟨-, _, B, -, -, -, s, e⟩ := (core_arithmetic_iff_lem_988 artinGaloisDef).1 h
  replace e : α = 1 + (M * l ^ a) • (l : ℚ) ^ (-a : ℤ) • B := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [(artinGaloisDef (l := l)).ne']
  exact artin_galois_le_lem_2804 (det_card_eq_lem_14 h) (int (s.smul (matrixLinearDef_1552 _)) ((k _ e).1 p)) e
theorem norm_iff_lem_2 {n : ℕ} {c : ℝ} {g : CoreArithmeticNs1920 n ℚ_[l]} (h : 0 ≤ c) : ArtinGaloisNs2372 c g ↔ ‖g‖ ≤ c := (norm_le_lem_1184 h).symm
theorem polynomialRingsDef_124 (p : ∀ a, ε * ad D.L ℚ_[l] a = ad D.L ℚ_[l] a * ε) (h : ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, α * ω = ω * α) : ε * coeff_deg_sum_mem_lem ℚ_[l] α = coeff_deg_sum_mem_lem ℚ_[l] α * ε := by
  have u : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) A, (ε * coeff_deg_sum_mem_lem ℚ_[l] A).map φ = ε.map φ * A ∧ (coeff_deg_sum_mem_lem ℚ_[l] A * ε).map φ = A * ε.map φ := fun φ A =>
    ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (ε _ _), ← Rat.smul_def, mul_comm (φ _)],
      Matrix.ext fun i j => by simp [mul_apply, ← Rat.smul_def]⟩
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun (((u φ α).1.trans (h _ fun z => by rw [← (u φ _).1, ← (u φ _).2, matrix_sum_eq_lem_132, p]).symm).trans (u φ α).2.symm) i) j
theorem norm_iff_lem_26 (p : CoreArithmeticNs226 D ε) : α ∈ absDef_370 D M ε ↔ α ∈ CoreArithmeticNs1252 D l M ∧ ‖(1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] α‖ ≤ 1 ∧ ‖(1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] α⁻¹‖ ≤ 1 := by
  have e := (norm_iff_lem_2 zero_le_one).1 p.2
  have k : ∀ g, ArtinGaloisNs2372 1 (ε + g) ↔ ‖g‖ ≤ 1 := fun g => (norm_iff_lem_2 zero_le_one).trans ⟨fun h => neg_add_cancel_left ε g ▸
    (norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h), fun h => (norm_add_le_max _ _).trans (max_le e h)⟩
  exact and_congr_right fun _ => and_congr (k _) (k _)
theorem artin_galois_ne_zero_lem_546 (p : CoreArithmeticNs226 D ε) : ‖1 - ε‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le polynomial_rings_le_lem_8 (by rw [norm_neg]; exact (norm_iff_lem_2 zero_le_one).1 p.2))
theorem matrix_linear_mem_lem_2000 (p : CoreArithmeticNs226 D ε) {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : submoduleDef_162 γ ∈ absDef_370 D M ε := (norm_iff_lem_26 p).2 ⟨matrix_linear_mem_lem_1630 artinGaloisDef h,
  (norm_mul_le _ _).trans (mul_le_one₀ (artin_galois_ne_zero_lem_546 p) (norm_nonneg _) (core_arithmetic_le_lem_1202 ⟨_, rfl⟩)), (norm_mul_le _ _).trans (mul_le_one₀ (artin_galois_ne_zero_lem_546 p)
    (norm_nonneg _) (core_arithmetic_le_lem_1202 ⟨γ⁻¹.1, (inv_eq_right_inv (matrix_linear_eq_lem_8980 γ).1).symm⟩))⟩
variable (D M ε) in
structure ConvexMeasureSitesNs2 : Prop where
  core_arithmetic_eq_of_prime_lem_4 : M.Coprime l
  pl : CoreArithmeticNs226 D ε
  lin : ∀ α ∈ CoreArithmeticNs1252 D l M, ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, α * ω = ω * α
variable (o : ConvexMeasureSitesNs2 D M ε)
include o in
theorem ConvexMeasureSitesNs2.polynomialRingsDef_124 (h : α ∈ CoreArithmeticNs1252 D l M) : (1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] α = coeff_deg_sum_mem_lem ℚ_[l] α * (1 - ε) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, MatrixLinearNs2018.polynomialRingsDef_124 o.pl.1.2.1 (o.lin α h)]
def matrixLinearDef_280 : Subgroup (CoreArithmeticNs1920 D.n ℚ)ˣ where
  carrier := {g | g.1 ∈ absDef_370 D M ε}
  one_mem' := Set.mem_of_eq_of_mem (s := absDef_370 D M ε) matrix_eq_lem_1670.symm (matrix_linear_mem_lem_2000 o.pl (one_mem _))
  inv_mem' := fun {g} h => by
    obtain ⟨p, q, s⟩ := (norm_iff_lem_26 o.pl).1 h
    refine (norm_iff_lem_26 o.pl).2 ?_
    rw [← coe_units_inv g⁻¹, inv_inv, coe_units_inv]
    exact ⟨core_arithmetic_ne_zero_lem_188 p, s, q⟩
  mul_mem' := fun {g h} u v => by
    obtain ⟨p, q, s⟩ := (norm_iff_lem_26 o.pl).1 u
    obtain ⟨p', q', s'⟩ := (norm_iff_lem_26 o.pl).1 v
    have k : ∀ α ∈ CoreArithmeticNs1252 D l M, ∀ β, ‖(1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] α‖ ≤ 1 → ‖(1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] β‖ ≤ 1 → ‖(1 - ε) * coeff_deg_sum_mem_lem ℚ_[l] (α * β)‖ ≤ 1 :=
      fun α m β x y => by
        rw [map_mul, ← (IsIdempotentElem.one_sub o.pl.1.1).eq, mul_assoc, ← mul_assoc _ (coeff_deg_sum_mem_lem _ α), o.polynomialRingsDef_124 m, mul_assoc, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_one₀ x (norm_nonneg _) y)
    exact (norm_iff_lem_26 o.pl).2 ⟨matrix_linear_eq_lem_7206 p p', k _ p _ q q', Matrix.mul_inv_rev g.1 h.1 ▸ k _ (core_arithmetic_ne_zero_lem_188 p') _ s' s⟩
theorem mk (h : α ∈ absDef_370 D M ε) : ∃ g : matrixLinearDef_280 o, g.1.1 = α := ⟨⟨nonsingInvUnit α (det_mem_lem_28 (det_card_eq_lem_14 h.1)), h⟩, rfl⟩
def Q : matrixLinearDef_280 o →* CoreArithmeticNs1920 D.n ℚ_[l] := ((coeff_deg_sum_mem_lem ℚ_[l]).toMonoidHom.comp (Units.coeHom _)).comp (matrixLinearDef_280 o).subtype
def CoreArithmeticNs1946 (r : ℕ) : Set (matrixLinearDef_280 o) := {g | ‖Q o g‖ ≤ (l : ℝ) ^ r ∧ ‖Q o g⁻¹‖ ≤ (l : ℝ) ^ r}
def CoreArithmeticNs3436 (a : ℕ) : Subgroup (matrixLinearDef_280 o) := ((D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ a)).map (Units.map (matrixMatrixDef_208 D.n).toMonoidHom)).comap (matrixLinearDef_280 o).subtype
instance : MulAction (matrixLinearDef_280 o) (IsPolynomialRingsEqPred490 D.n ℝ) where
  smul g y := coreArithmeticDef_224 g.1.1 y
  one_smul := submodule_eq_lem_66
  mul_smul _ _ := submodule_eq_lem_418 _ _
variable {o} {g h : matrixLinearDef_280 o}
theorem matrix_linear_eq_lem_9794 : Q o g⁻¹ = coeff_deg_sum_mem_lem ℚ_[l] g.1.1⁻¹ := congrArg (coeff_deg_sum_mem_lem ℚ_[l]) (coe_units_inv g.1)
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (g : matrixLinearDef_280 o) : D.MatrixLinearNs62 D g.1.1 := det_card_eq_lem_14 g.2.1
theorem polynomial_rings_iff_lem_98 : g ∈ CoreArithmeticNs1946 o r ↔ CoreArithmeticNs3878 (l ^ r) g.1.1 := by rw [matrix_eq_lem_202 g.2.1, ← matrix_linear_eq_lem_9794]; rfl
theorem norm_iff_lem_76 : g ∈ CoreArithmeticNs3436 o a ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ a), submoduleDef_162 γ = g.1.1 :=
  exists_congr fun _ => and_congr_right fun _ => Units.ext_iff
theorem norm_iff_lem_98 : g ∈ CoreArithmeticNs3436 o a ↔ ‖Q o g - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ := norm_iff_lem_76.trans (norm_iff_of_coprime_lem o.core_arithmetic_eq_of_prime_lem_4 g.2.1).symm
theorem matrix_linear_exists_lem_798 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ a)) : ∃ g ∈ CoreArithmeticNs3436 o a, g.1.1 = submoduleDef_162 γ :=
  let ⟨g, e⟩ := mk o (matrix_linear_mem_lem_2000 o.pl (core_arithmetic_le_lem_6248 (dvd_mul_right _ _) h)); ⟨g, norm_iff_lem_76.2 ⟨γ, h, e.symm⟩, e⟩
theorem norm_le_lem_146 (h : g ∈ CoreArithmeticNs3436 o a) : g ∈ CoreArithmeticNs1946 o 0 :=
  have k : ∀ g ∈ CoreArithmeticNs3436 o a, ‖Q o g‖ ≤ (l : ℝ) ^ 0 := fun _ h => let ⟨γ, _, e⟩ := norm_iff_lem_76.1 h; (core_arithmetic_le_lem_1202 ⟨γ.1, e⟩).trans_eq (pow_zero _).symm
  ⟨k _ h, k _ (inv_mem h)⟩
theorem matrix_linear_mem_lem_1048 (p : g ∈ CoreArithmeticNs1946 o r) : g⁻¹ ∈ CoreArithmeticNs1946 o r := ⟨p.2, by rw [inv_inv]; exact p.1⟩
theorem matrix_linear_exists_lem_1010 (p : g ∈ CoreArithmeticNs1946 o r) (q : h ∈ CoreArithmeticNs1946 o j) : g * h ∈ CoreArithmeticNs1946 o (r + j) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul p.1 q.1 (norm_nonneg _) (by positivity))
  · rw [_root_.mul_inv_rev, map_mul, add_comm, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul q.2 p.2 (norm_nonneg _) (by positivity))
theorem matrix_linear_le_lem_980 (g : matrixLinearDef_280 o) : ∃ r, g ∈ CoreArithmeticNs1946 o r := g.2.1.2.1.imp fun _ => polynomial_rings_iff_lem_98.2
theorem matrix_linear_mem_lem_2452 (e : a + 2 * r ≤ b) (p : g ∈ CoreArithmeticNs1946 o r) (q : h ∈ CoreArithmeticNs3436 o b) : g * h * g⁻¹ ∈ CoreArithmeticNs3436 o a := by
  have := zero_lt_one.trans (sum_le_lem_8 (l := l))
  rw [norm_iff_lem_98, show Q o (g * h * g⁻¹) - 1 = Q o g * (Q o h - 1) * Q o g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul p.1 ((norm_iff_lem_98.1 q).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ sum_le_lem_8.le e)))
    (norm_nonneg _) (by positivity)) p.2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add, two_mul, pow_add]; field_simp
theorem matrix_linear_exists_lem_534 (r a : ℕ) : ∃ s : Finset (matrixLinearDef_280 o), ∀ g ∈ CoreArithmeticNs1946 o r, ∃ t ∈ s, g * t⁻¹ ∈ CoreArithmeticNs3436 o a := by
  have := zero_lt_one.trans (sum_le_lem_8 (l := l))
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 ((l : ℝ) ^ r)).totallyBounded.subset
    (show Q o '' CoreArithmeticNs1946 o r ⊆ _ by rintro _ ⟨g, p, rfl⟩; exact mem_closedBall_zero_iff.2 p.1)) ((l : ℝ) ^ (a + r))⁻¹ (by positivity)
  obtain ⟨s, s1, s2, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, t1, t2, rfl⟩
  refine ⟨s2.toFinset, fun g p => ?_⟩
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := Set.mem_iUnion₂.1 (matrix_linear_le_lem_2088 ⟨g, p, rfl⟩)
  refine ⟨u, s2.mem_toFinset.2 v, ?_⟩
  rw [norm_iff_lem_98, show Q o (g * u⁻¹) - 1 = (Q o g - Q o u) * Q o u⁻¹ by rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine ((norm_mul_le _ _).trans (mul_le_mul (mem_ball_iff_norm.1 w).le (s1 v).2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]; field_simp
theorem matrix_linear_mem_of_abs_lem_4 {P : CoreArithmeticNs1920 D.n ℚ → Prop} : ConvexMeasureCalculusNs (l := l) {α ∈ absDef_370 D M ε | P α} ↔ ∃ r, ∀ g : matrixLinearDef_280 o, P g.1.1 → g ∈ CoreArithmeticNs1946 o r :=
  exists_congr fun _ => ⟨fun h g p => polynomial_rings_iff_lem_98.2 (h _ ⟨g.2, p⟩), fun h _ m => by
    obtain ⟨g, rfl⟩ := mk o m.1; exact polynomial_rings_iff_lem_98.1 (h g m.2)⟩
theorem matrix_linear_eq_lem_1966 (g : matrixLinearDef_280 o) (h : GeneralPosition D M ε y) : GeneralPosition D M ε (g • y) := by
  obtain ⟨s, e⟩ := matrix_linear_le_lem_980 g
  have k : ∀ {P P' : CoreArithmeticNs1920 D.n ℚ → Prop}, ConvexMeasureCalculusNs (l := l) {α ∈ absDef_370 D M ε | P α} → (∀ u : matrixLinearDef_280 o, P' u.1.1 → P (g⁻¹ * u * g).1.1) →
      ConvexMeasureCalculusNs (l := l) {α ∈ absDef_370 D M ε | P' α} := fun b c => let ⟨r, b⟩ := (matrix_linear_mem_of_abs_lem_4 (o := o)).1 b
    (matrix_linear_mem_of_abs_lem_4 (o := o)).2 ⟨_, fun u p => by simpa [mul_assoc] using matrix_linear_exists_lem_1010 (matrix_linear_exists_lem_1010 e (b _ (c u p))) (matrix_linear_mem_lem_1048 e)⟩
  have mm : ∀ (u v : matrixLinearDef_280 o) (U : MatrixLinearNs1520 D.n), U.map (u * v).1.1.mulVecLin = (U.map v.1.1.mulVecLin).map u.1.1.mulVecLin := fun u v U => by
    rw [← Submodule.map_comp, ← mulVecLin_mul]; rfl
  have m1 : ∀ U : MatrixLinearNs1520 D.n, U.map (1 : matrixLinearDef_280 o).1.1.mulVecLin = U := fun U => by
    rw [show (1 : matrixLinearDef_280 o).1.1 = 1 from rfl, mulVecLin_one, Submodule.map_id]
  refine ⟨core_arithmetic_mem_lem_602 (prime_spectrum_ideal_norm_ideal_le_lem_2 g) h.1, k h.2.1 fun u (p : u • g • y = g • y) => show (g⁻¹ * u * g) • y = y by simp [mul_smul, p],
    fun U t u v => k (h.2.2 (U.map g⁻¹.1.1.mulVecLin) ?_ (fun z => u ?_) fun z => v ?_) fun w p => ?_⟩
  · exact inv_smul_smul g y ▸ (matrix_linear_eq_lem_10740 D D _ U _ (prime_spectrum_ideal_norm_ideal_le_lem_2 g⁻¹) t.1).2.2.2.2 t
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, Submodule.map_bot]
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, eq_top_iff]
    exact ((m1 ⊤).symm.trans (mul_inv_cancel g ▸ mm g g⁻¹ ⊤)).trans_le (Submodule.map_mono le_top)
  · rw [← mm, mul_inv_cancel_right, mm, p]
theorem abs_exists_lem (h : FinrankStruct108 D M ε) : ∃ c, ∀ H : Subgroup (matrixLinearDef_280 o), (∃ r, ∀ g ∈ H, g ∈ CoreArithmeticNs1946 o r) → ∃ β, ∀ g ∈ H, β * g * β⁻¹ ∈ CoreArithmeticNs1946 o c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt c (sum_le_lem_8 (l := l))
  refine ⟨k, fun H ⟨r, p⟩ => ?_⟩
  obtain ⟨β, m, q⟩ := h (H.map (Q o).toHomUnits) ⟨_, by rintro _ ⟨g, m, rfl⟩; exact (norm_iff_lem_2 (by positivity)).2 (p g m).1⟩ (by
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨Units.isUnit _, matrix_eq_lem_1494 (Rat.castHom ℚ_[l]) (prime_spectrum_ideal_norm_ideal_le_lem_2 g).2.2.1⟩, fun ω w => ?_, (norm_iff_lem_2 zero_le_one).2 ((norm_iff_lem_26 o.pl).1 g.2).2.1⟩
    exact (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) _ _).symm.trans ((congrArg _ (o.lin _ g.2.1 ω w)).trans (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) _ _)))
  obtain ⟨β, rfl⟩ := mk o m
  have k : ∀ g ∈ H, ‖Q o (β * g * β⁻¹)‖ ≤ (l : ℝ) ^ k := fun g m => (norm_le_lem_1184 (by positivity)).2 fun i j => by
    rw [map_mul, map_mul, matrix_linear_eq_lem_9794]; exact (q _ ⟨g, m, rfl⟩ i j).trans e.le
  exact ⟨β, fun g m => ⟨k g m, by simpa [mul_assoc] using k _ (inv_mem m)⟩⟩
end PureShimura.PolynomialRingsNs606.MatrixLinearNs2018
