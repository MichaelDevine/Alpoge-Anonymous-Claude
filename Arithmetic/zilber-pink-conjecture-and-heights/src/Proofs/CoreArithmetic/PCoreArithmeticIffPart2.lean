import Proofs.ArtinGalois.MatrixLinearNs832LinearRecurrenceNs94
import Proofs.CoreArithmetic.TMatrixLinearLe
import Proofs.ArtinGalois.TSumMemCard
import Proofs.ArtinGalois.CoreArithmeticInjNsArtinGaloisEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs832.P
open MvPowerSeries PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.TensorLiouvilleNs16.T
variable {V : ValuationSubring ℂ} {p : ℕ}

def IsCoreArithmeticIffPred80 (V : ValuationSubring ℂ) (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
theorem coeff_iff_lem_94 {σ : Type} {F : MvPowerSeries σ ℂ} : F ∈ IsCoreArithmeticIffPred80 V σ ↔ PolynomialRingsNs1006 V F :=
  ⟨fun ⟨G, e⟩ a => e ▸ (coeff a G).2, fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩⟩
theorem coeff_eq_lem_268 (V : ValuationSubring ℂ) (σ : Type) : ∃ r : IsCoreArithmeticIffPred80 V σ →+* MvPowerSeries σ (IsLocalRing.ResidueField V),
    ∀ F a, coeff a (r F) = IsLocalRing.residue V ⟨_, coeff_iff_lem_94.1 F.2 a⟩ := by
  let e := RingEquiv.ofBijective (map (σ := σ) V.subtype).rangeRestrict ⟨fun F G h => MvPowerSeries.ext fun a =>
    Subtype.ext (congrArg (coeff a) (congrArg Subtype.val h)), RingHom.rangeRestrict_surjective _⟩
  refine ⟨(map (IsLocalRing.residue V)).comp e.symm.toRingHom, fun F a => ?_⟩
  obtain ⟨G, rfl⟩ := e.surjective F
  exact congrArg (fun H => IsLocalRing.residue V (coeff a H)) (e.symm_apply_apply G)
def zmodZmodDef (V : ValuationSubring ℂ) (σ : Type) := (coeff_eq_lem_268 V σ).choose
theorem val_lt_of_mvpoly_poly_lem_10 (a : V) : IsLocalRing.residue V a = 0 ↔ V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
theorem coeff_iff_lem_52 {σ : Type} (F : IsCoreArithmeticIffPred80 V σ) (a) : coeff a (zmodZmodDef V σ F) = IsLocalRing.residue V ⟨_, coeff_iff_lem_94.1 F.2 a⟩ :=
  (coeff_eq_lem_268 V σ).choose_spec F a
theorem schemes_curves_finite_of_scheme_lem {σ : Type} (F : IsCoreArithmeticIffPred80 V σ) : zmodZmodDef V σ F = 0 ↔ CoreArithmeticNs3798 V F.1 :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun a => by rw [coeff_iff_lem_52, map_zero, val_lt_of_mvpoly_poly_lem_10])
section
variable {σ σ' K : Type} [CommRing K] {j : K →+* ℂ} {F G : MvPowerSeries σ ℂ}
theorem mvpoly_poly_eq_lem_1820 : F ∈ (map j).range ↔ ∀ a, coeff a F ∈ j.range :=
  ⟨fun ⟨G, e⟩ a => ⟨coeff a G, congrArg (coeff a) e⟩, fun h => ⟨fun a => (h a).choose, MvPowerSeries.ext fun a => (h a).choose_spec⟩⟩
theorem core_arithmetic_eq_lem_6274 [Finite σ] {L : Type} [CommRing L] (j : K →+* L) {a : σ → MvPowerSeries σ' K} (z : ∀ s, constantCoeff (a s) = 0)
    (F : MvPowerSeries σ K) : map j (subst a F) = subst (fun s => map j (a s)) (map j F) :=
  map_subst (hasSubst_of_constantCoeff_zero z) F
theorem core_arithmetic_mem_of_inj_lem [Finite σ] (i : Function.Injective j) {a : σ → MvPowerSeries σ' ℂ} (z : ∀ s, constantCoeff (a s) = 0)
    (h : ∀ s, a s ∈ (map j).range) (k : F ∈ (map j).range) : subst a F ∈ (map j).range := by
  choose b e using h
  obtain ⟨F, rfl⟩ := k
  obtain rfl := funext e
  exact ⟨_, core_arithmetic_eq_lem_6274 j (fun s => i ((z s).trans (map_zero j).symm)) F⟩
theorem polynomial_rings_eq_lem_7288 (h : CoreArithmeticNs3798 V F) : PolynomialRingsNs1006 V F := fun a => (V.valuation_le_one_iff _).1 (h a).le
theorem submodule_eq_lem_158 (F : MvPowerSeries σ V) : CoreArithmeticNs3798 V (map V.subtype F) ↔ map (IsLocalRing.residue V) F = 0 :=
  (MvPowerSeries.ext_iff.trans (forall_congr' fun a => val_lt_of_mvpoly_poly_lem_10 (coeff a F))).symm
theorem val_iff_lem_398 [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ s, constantCoeff (a s) = 0) (h : ∀ s, PolynomialRingsNs1006 V (a s)) (k : CoreArithmeticNs3798 V F) :
    CoreArithmeticNs3798 V (subst a F) := by
  choose b e using fun s => coeff_iff_lem_94.2 (h s)
  obtain ⟨F, rfl⟩ := coeff_iff_lem_94.2 (polynomial_rings_eq_lem_7288 k)
  obtain rfl := funext e
  have z' : ∀ s, constantCoeff (b s) = 0 := fun s => Subtype.ext (z s)
  rw [← core_arithmetic_eq_lem_6274 _ z', submodule_eq_lem_158, core_arithmetic_eq_lem_6274 _ z', (submodule_eq_lem_158 F).1 k, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun s => by
    rw [constantCoeff_map, z', map_zero]), map_zero]
theorem coeff_exists_lem_14 (h : CoreArithmeticNs3798 V F) (k : PolynomialRingsNs1006 V G) : CoreArithmeticNs3798 V (F * G) :=
  (schemes_curves_finite_of_scheme_lem ((⟨F, coeff_iff_lem_94.2 (polynomial_rings_eq_lem_7288 h)⟩ : IsCoreArithmeticIffPred80 V σ) * ⟨G, coeff_iff_lem_94.2 k⟩)).1 (by rw [map_mul, (schemes_curves_finite_of_scheme_lem _).2 h, zero_mul])
theorem prime_coeff_lt_of_val_lem (hp : p.Prime) (lt : V.valuation p < 1) : CharP (IsLocalRing.ResidueField V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue V), val_lt_of_mvpoly_poly_lem_10]; simpa using lt)
theorem coeff_val_lt_of_prime_deg_lem (hp : p.Prime) (lt : V.valuation p < 1) (h : PolynomialRingsNs1006 V F) {J : σ →₀ ℕ} (d : J.degree = 1) :
    V.valuation (coeff J (F ^ p)) < 1 := by
  classical
  haveI := prime_coeff_lt_of_val_lem hp lt
  haveI := Fact.mk hp
  haveI := charP_of_injective_ringHom (C_injective (σ := σ) (R := IsLocalRing.ResidueField V)) p
  refine (val_lt_of_mvpoly_poly_lem_10 _).1 ((coeff_iff_lem_52 ((⟨F, coeff_iff_lem_94.2 h⟩ : IsCoreArithmeticIffPred80 V σ) ^ p) J).symm.trans ?_)
  rw [map_pow]
  generalize zmodZmodDef V σ ⟨F, coeff_iff_lem_94.2 h⟩ = G
  rw [← add_sub_cancel (C (constantCoeff G)) G, add_pow_char, ← map_pow, map_add, coeff_C, if_neg (by rintro rfl; simp at d), zero_add]
  exact coeff_of_lt_order (lt_of_lt_of_le (by rw [d]; exact_mod_cast hp.one_lt) (le_order_pow_of_constantCoeff_eq_zero p (by simp)))
def injDef_42 (V : ValuationSubring ℂ) := (algebraMap AlgebraicNumbers ℂ).comp (V.comap (algebraMap AlgebraicNumbers ℂ)).subtype
theorem inj_coeff_iff_lem : Function.Injective (injDef_42 V) := Subtype.val_injective.comp Subtype.val_injective
theorem core_arithmetic_iff_lem_306 : F ∈ (map (injDef_42 V)).range ↔ PolynomialRingsNs1006 V F ∧ ∀ a, coeff a F ∈ AlgebraicNumbers := mvpoly_poly_eq_lem_1820.trans
  ⟨fun h => ⟨fun a => let ⟨y, e⟩ := h a; e ▸ y.2, fun a => let ⟨y, e⟩ := h a; e ▸ y.1.2⟩, fun h a => ⟨⟨⟨_, h.2 a⟩, h.1 a⟩, rfl⟩⟩
theorem core_arithmetic_exists_of_val_lem (h : F ∈ (map (injDef_42 V)).range) (u : V.valuation (constantCoeff F) = 1) : ∃ G ∈ (map (injDef_42 V)).range, F * G = 1 := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((ValuationSubring.valuation_eq_one_iff _ (constantCoeff F)).2
    ((mvpoly_poly_tot_deg_iff_lem_10 _ (constantCoeff F).2).2 fun l => u.not_lt ((val_iff_lem_178 V _ _).1 l)))).exists_right_inv
  exact ⟨_, ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩
end
theorem mvpoly_poly_ideal_eq_zero_lem_18 {n : ℕ} : n ≠ 0 → V.valuation n < 1 → ∃ p : ℕ, p.Prime ∧ V.valuation p < 1 := by
  induction n using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => simp
  | prime p h => exact fun _ l => ⟨p, h, l⟩
  | mul a b i j =>
    intro n l
    by_cases c : V.valuation a < 1
    · exact i (left_ne_zero_of_mul n) c
    · exact j (right_ne_zero_of_mul n) (by rwa [Nat.cast_mul, map_mul, (mvpoly_poly_tot_deg_iff_lem_10 V (natCast_mem V a)).2 c, one_mul] at l)
theorem coeff_exists_lem_26 : IsCoeffNeZeroPred10 := by
  classical
  intro V r F d d0 q h
  obtain ⟨G, g⟩ : ∃ G : MvPowerSeries (Fin r) ℂ, ∀ a, coeff a G = if coeff a F ∈ V then coeff a F else 0 := ⟨fun a => _, fun _ => rfl⟩
  have g1 : G ∈ IsCoreArithmeticIffPred80 V _ := coeff_iff_lem_94.2 fun a => by rw [g]; split_ifs with c; exacts [c, zero_mem _]
  by_contra n
  obtain ⟨a, e⟩ := exists_finsupp_eq_lexOrder_of_ne_zero (φ := F - G) fun z => n (sub_eq_zero.1 z ▸ coeff_iff_lem_94.1 g1)
  obtain ⟨b, e'⟩ := exists_finsupp_eq_lexOrder_of_ne_zero d0
  have c0 := coeff_ne_zero_of_lexOrder e.symm
  have c1 : coeff a F ∉ V := fun c => c0 (by rw [map_sub, g, if_pos c, sub_self])
  have c2 : coeff a (F - G) = coeff a F := by rw [map_sub, g, if_neg c1, sub_zero]
  have k : ∀ n : ℕ, ∃ t : Fin r →₀ ℕ, lexOrder (d * (F - G) ^ n) = toLex t ∧ coeff t (d * (F - G) ^ n) = coeff b d * coeff a F ^ n := fun n => by
    induction n with
    | zero => exact ⟨b, by simpa using e', by simp⟩
    | succ n i =>
      obtain ⟨t, i, i'⟩ := i
      exact ⟨t + a, by rw [pow_succ, ← mul_assoc, lexOrder_mul, i, e]; rfl,
        by rw [pow_succ, ← mul_assoc, coeff_mul_of_add_lexOrder i e, i', c2, pow_succ, mul_assoc]⟩
  have al := (mem_algebraicClosure_iff.1 (q a).1).inv
  have l : V.valuation (coeff a F)⁻¹ < 1 := (combinatorics_graph_iff_lem_6 V).2 (.inr (by rwa [inv_inv]))
  obtain ⟨N, MatrixLinearNs996, finrank_log_ne_zero_of_inf_place_lem⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.val_ne_zero_lem_76 V al (inv_ne_zero (c2 ▸ c0)) l
  obtain ⟨p, hp, lt⟩ := mvpoly_poly_ideal_eq_zero_lem_18 MatrixLinearNs996 finrank_log_ne_zero_of_inf_place_lem
  obtain ⟨n, s⟩ := artin_galois_le_lem_16 hp V lt (mem_algebraicClosure_iff.1 (q b).2) al (coeff_ne_zero_of_lexOrder e'.symm) l
  obtain ⟨t, -, i⟩ := k n
  have : d * (F - G) ^ n ∈ IsCoreArithmeticIffPred80 V _ := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    exact sum_mem fun i _ => by
      rw [← mul_assoc, ← mul_assoc]; exact mul_mem (mul_mem (coeff_iff_lem_94.2 (h i)) (pow_mem (neg_mem g1) _)) (natCast_mem _ _)
  have := (V.valuation_le_one_iff _).2 (coeff_iff_lem_94.1 this t)
  rw [i, map_mul, map_pow, ← le_div_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (c2 ▸ c0))) n), one_div, ← inv_pow, ← map_inv₀] at this
  exact s.not_ge this
theorem val_iff_of_prime_lem_2 (hp : p.Prime) (lt : V.valuation p < 1) : ∃ v : AbsoluteValue AlgebraicNumbers ℝ, IsNonarchimedean v ∧
    ∀ a : AlgebraicNumbers, (v a ≤ 1 ↔ a.1 ∈ V) ∧ (v a < 1 ↔ V.valuation a.1 < 1) := by
  let w := V.valuation.comap (algebraMap AlgebraicNumbers ℂ)
  haveI : w.IsNontrivial := ⟨p, by simp [hp.ne_zero], by simpa [w] using lt.ne⟩
  obtain ⟨h⟩ := (Valuation.nonempty_rankOne_iff_mulArchimedean (v := w)).2 ⟨fun x y l => by
    obtain ⟨a, rfl⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ x
    obtain ⟨b, rfl⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ y
    change ∃ n : ℕ, w.restrict a ≤ w.restrict b ^ n
    replace l : 1 < w b := not_le.1 fun c => l.not_ge (w.restrict_le_one_iff.2 c)
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨0, by simp⟩
    obtain ⟨n, s⟩ := artin_galois_le_lem_16 hp V lt (mem_algebraicClosure_iff.1 a.2).inv (mem_algebraicClosure_iff.1 b.2).inv
      (inv_ne_zero fun z => a0 (Subtype.ext z)) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)
    refine ⟨n, ?_⟩
    rw [← map_pow, w.restrict_le_iff, map_pow]
    rw [map_inv₀, map_inv₀, inv_pow] at s
    exact ((inv_lt_inv₀ (pow_pos (zero_lt_one.trans l) n) (zero_lt_iff.2 ((map_ne_zero w).2 a0))).1 s).le⟩
  let u := w.restrict.map h.hom' h.strictMono'.monotone
  have sum_le_lem_288 : ∀ a b, (u (a + b) : ℝ) ≤ max (u a : ℝ) (u b) := fun a b => by exact_mod_cast u.map_add a b
  refine ⟨⟨⟨fun a => u a, fun a b => by simp⟩, fun a => (u a).2, fun a => by simp, fun a b => (sum_le_lem_288 a b).trans
    (max_le_add_of_nonneg (u a).2 (u b).2)⟩, sum_le_lem_288, fun a => ⟨?_, ?_⟩⟩
  · change ((h.hom' (w.restrict a) : NNReal) : ℝ) ≤ 1 ↔ _
    rw [NNReal.coe_le_one, ← map_one h.hom', h.strictMono'.le_iff_le, w.restrict_le_one_iff]; exact V.valuation_le_one_iff _
  · change ((h.hom' (w.restrict a) : NNReal) : ℝ) < 1 ↔ _
    rw [NNReal.coe_lt_one, ← map_one h.hom', h.strictMono'.lt_iff_lt, w.restrict_lt_one_iff]; rfl
theorem core_arithmetic_prop_of_prime_coeff_lem (hp : p.Prime) (lt : V.valuation p < 1) {n N : ℕ} {a : Fin n → MvPowerSeries (Fin n) ℂ} (a0 : ∀ s, constantCoeff (a s) = 0)
    (a1 : ∀ s, a s ∈ (map (injDef_42 V)).range ∧ ∀ J, J.degree = 1 → V.valuation (coeff J (a s)) < 1) {ι : Type} [Fintype ι]
    {f : ι → MvPowerSeries (Fin n) ℂ} {A : ι → ι → MvPowerSeries (Fin n) ℂ} (f1 : ∀ i J, coeff J (f i) ∈ AlgebraicNumbers)
    (A1 : ∀ i j J, coeff J (A i j) ∈ AlgebraicNumbers ∧ p ^ N * coeff J (A i j) ∈ V) (e : ∀ i, f i = ∑ j, A i j * subst a (f j)) (i : ι)
    {S : Type} [CommRing S] (s : S →+* MvPowerSeries (Fin n) ℂ) (s1 : ∀ y, s y ∈ (map (injDef_42 V)).range) (t : s.IsIntegralElem (f i)) :
    PolynomialRingsNs1006 V (f i) := by
  obtain ⟨v, sum_le_lem_288, core_arithmetic_eq_lem_15176⟩ := val_iff_of_prime_lem_2 hp lt
  let q := map (σ := Fin n) (algebraMap AlgebraicNumbers ℂ)
  have sumDef_142 : Function.Injective q := fun F G h => MvPowerSeries.ext fun J => Subtype.ext (congrArg (coeff J) h)
  have l : ∀ F : MvPowerSeries (Fin n) ℂ, (∀ J, coeff J F ∈ AlgebraicNumbers) → F ∈ q.range := fun F h => mvpoly_poly_eq_lem_1820.2 fun J => ⟨⟨_, h J⟩, rfl⟩
  choose a' matrix_linear_eq_lem_13958 using fun s => l _ (core_arithmetic_iff_lem_306.1 (a1 s).1).2
  choose f' coreArithmeticDef_570 using fun i => l _ (f1 i)
  choose A' eA using fun i j => l _ fun J => (A1 i j J).1
  obtain rfl := funext matrix_linear_eq_lem_13958
  obtain rfl := funext coreArithmeticDef_570
  obtain rfl := funext₂ eA
  have z : ∀ s, constantCoeff (a' s) = 0 := fun s => Subtype.ext (a0 s)
  haveI : Finite {J : Fin n →₀ ℕ | J.degree = 1} := ((Finsupp.finite_of_degree_le (σ := Fin n) 1).subset fun J (h : J.degree = 1) => h.le).to_subtype
  obtain ⟨ε, h_eq_hyp_8616, h_eq_hyp_6226⟩ : ∃ ε < 1, ∀ k : Fin n × {J : Fin n →₀ ℕ | J.degree = 1}, v (coeff k.2.1 (a' k.1)) ≤ ε := by
    obtain _ | _ := isEmpty_or_nonempty (Fin n × {J : Fin n →₀ ℕ | J.degree = 1})
    · exact ⟨0, one_pos, isEmptyElim⟩
    · obtain ⟨k, h⟩ := Finite.exists_max fun k : Fin n × {J : Fin n →₀ ℕ | J.degree = 1} => v (coeff k.2.1 (a' k.1))
      exact ⟨_, (core_arithmetic_eq_lem_15176 _).2.2 ((a1 _).2 _ k.2.2), h⟩
  have p0 : 0 < v (p ^ N) := v.pos (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))
  obtain ⟨P, PolynomialRingsNs244, BinaryPolynomial⟩ := t
  obtain ⟨Q, CoreArithmeticNs3418, -, CoreArithmeticNs1878⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := q) (P.map s)).2
    fun k => by rw [Polynomial.coeff_map]; exact l _ (core_arithmetic_iff_lem_306.1 (s1 _)).2) (PolynomialRingsNs244.map s)
  refine fun J => (core_arithmetic_eq_lem_15176 _).1.1 (coeff_le_of_poly_lem_10 sum_le_lem_288 (fun ρ h0 h1 => (core_arithmetic_exists_of_coeff_deg_lem sum_le_lem_288 h0 h1 z h_eq_hyp_8616 (fun s J => ⟨(core_arithmetic_eq_lem_15176 _).1.2 ((core_arithmetic_iff_lem_306.1 (a1 s).1).1 J),
    fun d => h_eq_hyp_6226 (s, ⟨J, d⟩)⟩) (C := 1 / v (p ^ N)) (A := A') (fun i j J => (le_div_iff₀' p0).2 (by
      rw [← map_mul]; exact (core_arithmetic_eq_lem_15176 _).1.2 (by push_cast; exact (A1 i j J).2))) fun i => sumDef_142 ((e i).trans (by
        simp only [map_sum, map_mul, q, core_arithmetic_eq_lem_6274 _ z]))).imp fun _ h => h i) CoreArithmeticNs1878 (fun k J => (core_arithmetic_eq_lem_15176 _).1.2 ?_) (sumDef_142 ?_) J)
  · have := (core_arithmetic_iff_lem_306.1 (s1 (P.coeff k))).1 J
    rwa [← Polynomial.coeff_map, ← CoreArithmeticNs3418, Polynomial.coeff_map] at this
  · rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, CoreArithmeticNs3418, Polynomial.eval_map, BinaryPolynomial, map_zero]

end PureShimura.MatrixLinearNs832.P
