import Proofs.ArtinGalois.MatrixLinearNs1644ArtinGaloisMem
import Proofs.PolynomialRings.TPolynomialRingsIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.TensorLiouvilleNs16.T Matrix
variable {T : CombinatoricsGraphNs618} {f : T.R} {g : T.G} {A : Subgroup T.G} {m m' : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {K K' : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {π' : Matrix (Fin (T.n + 1)) m'.κ ℤ} {s' : m'.κ → ℤ}
  {p : ℕ} {x : T.X} {z : T.R} {ε : T.R →+* T.F}

def ArtinGaloisNs2132 (z : T.R) (ε : T.R →+* T.F) : Prop := z ≠ 0 ∧ ∀ j f, T.PolynomialRingsNs64 j f → T.φ (ε f) = T.ι f / T.ι z ^ j
theorem expDef_4 (matrix_linear_mem_lem_1776 : T.PolynomialRingsNs64 1 z) (z0 : z ≠ 0) : ∃ ε, ArtinGaloisNs2132 z ε := by
  let e := (Polynomial.eval₂RingHom T.ι (T.ι z)⁻¹).comp (T.artinGaloisDef_1432 : T.R →+* _)
  have k : ∀ j f, T.PolynomialRingsNs64 j f → e f = T.ι f / T.ι z ^ j := fun j f h => by simp [e, artin_galois_eq_lem_9866 h, div_eq_mul_inv]
  have r : ∀ f, e f ∈ T.φ.range := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
    rw [map_sum]
    exact sum_mem fun j _ => (T.matrix_linear_iff_lem_150 _).2 ⟨j, g j, z ^ j, a j, by have := tot_deg_le_of_mvpoly_poly_lem_204 matrix_linear_mem_lem_1776 j; rwa [one_mul] at this, by rw [k j _ (a j), map_pow]⟩
  let q := RingEquiv.ofBijective T.φ.rangeRestrict ⟨fun _ _ h => T.φ.injective (congrArg Subtype.val h), T.φ.rangeRestrict_surjective⟩
  exact ⟨q.symm.toRingHom.comp (e.codRestrict _ r), z0, fun j f h => (congrArg Subtype.val (q.apply_symm_apply ⟨_, r f⟩)).trans (k j f h)⟩
theorem ArtinGaloisNs2132.mul (e : ArtinGaloisNs2132 z ε) {a b : T.R} {t : T.F} (h : T.ι a = T.φ t * T.ι b) : ε a = t * ε b := by
  obtain ⟨j, f, g, u, v, q⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨t, rfl⟩
  by_cases c : g = 0
  · obtain rfl : t = 0 := by simpa [c] using q
    rw [inj_eq_lem_352 (h.trans (by simp) : _ = T.ι 0), map_zero, zero_mul]
  have matrixLinearDef_936 := (map_ne_zero_iff _ inj_eq_lem_352).2 c
  have z0 := (map_ne_zero_iff _ inj_eq_lem_352).2 e.1
  have := congrArg (fun y => T.φ (ε y)) (inj_eq_lem_352 (show T.ι (a * g) = T.ι (f * b) by rw [map_mul, map_mul, h, q]; field_simp))
  simp only [map_mul, e.2 j f u, e.2 j g v] at this
  refine T.φ.injective (mul_right_cancel₀ (div_ne_zero matrixLinearDef_936 (pow_ne_zero j z0)) ?_)
  rw [this, map_mul, q]; field_simp
theorem artin_galois_eq_lem_56 {a b : T.R} {j : ℕ} (u : T.PolynomialRingsNs64 j a) (v : T.PolynomialRingsNs64 j b) : ∃ t, T.φ t = T.ι a / T.ι b := (T.matrix_linear_iff_lem_150 _).2 ⟨j, a, b, u, v, rfl⟩
theorem artin_galois_eq_zero_lem_202 {F : Type} [Field F] (c : AlgebraicNumbers →+* F) (d : Derivation ℤ F F) (a : AlgebraicNumbers) : d (c a) = 0 := by
  haveI := c.charZero_iff c.injective |>.1 inferInstance
  have i := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map c.toRatAlgHom
  have := (Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz).map_aeval (minpoly ℚ (c.toRatAlgHom a)) (c.toRatAlgHom a)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _))
theorem artin_galois_mem_of_val_lem_20 {F Ω S S' : Type} [Field F] [Field Ω] [CommRing S] [CommRing S'] (φ : F →+* Ω) (w : ValuationSubring Ω)
    (d : Derivation ℤ F F) (f : S →+* S') (e : S' →+* F) (r : S') (q : ∀ b, φ (e b) ∈ w)
    (measurableDef_2 : ((algebraMap S' (Localization.Away r)).comp f).Etale) (v : w.valuation (φ (e r)) = 1) (k : ∀ a, φ (d (e (f a))) ∈ w)
    (b : S') : φ (d (e b)) ∈ w := by
  have i : IsUnit (e.codRestrict (w.toSubring.comap φ) q r) := .of_mul_eq_one ⟨(e r)⁻¹, show φ _ ∈ w by
    rw [map_inv₀]; exact inv_mem' w v.not_lt⟩ (Subtype.ext (mul_inv_cancel₀ fun z : e r = 0 => by simp [z] at v))
  have := schemes_curves_mem_lem_370 measurableDef_2 _ (IsLocalization.Away.lift r i) d (fun a => by rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]; exact k a)
    (algebraMap _ _ b)
  rwa [IsLocalization.Away.lift_eq] at this

namespace MatrixLinearNs1644
theorem supp_val_iff_lem_2 {L : Type} [Field L] (ψ : T.R →+* L) (W : ValuationSubring L) (h : ∀ i, ψ (m.z i) ∈ W) (c : m.κ →₀ ℕ) :
    W.valuation (ψ (m.prod_eq_lem_2 c)) = 1 ↔ ∀ i ∈ c.support, W.valuation (ψ (m.z i)) = 1 := by
  simp only [prod_eq_lem_2, Finsupp.prod, map_prod, map_pow]
  rw [Finset.prod_eq_one_iff_of_le_one fun i _ => pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (h i))]
  exact forall₂_congr fun i a => pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 a)
theorem supp_val_iff_lem : m.ArtinGaloisNs1088 V x ↔ (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, ∀ i ∈ c.support, V.valuation (T.ev x (m.z i)) = 1 :=
  and_congr_right fun h => exists_congr fun c => and_congr_right fun _ => supp_val_iff_lem_2 (T.ev x : T.R →+* ℂ) V h c
theorem coreArithmeticDef_100 {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun z => m.deg_lt_fld_2.1.ne' (by rw [← m.deg_lt_fld_2.2 c k, z, map_zero])
theorem schemes_curves_eq_lem_1672 (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.matrix_linear_mem_lem_1776 i t x).trans (by rw [pow_one])
theorem prod_ne_zero_lem_6 (m : T.MatrixLinearNs1644) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, a, b⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1; (coreArithmeticDef_100 a).imp b
theorem supp_val_iff_lem_4 : (∃ t : ℂˣ, m.ArtinGaloisNs1088 V (t • x)) ↔ ∃ c ∈ m.χ, ∀ i ∈ c.support, ∀ j,
    V.valuation (T.ev x (m.z j)) ≤ V.valuation (T.ev x (m.z i)) := by
  simp only [supp_val_iff_lem, schemes_curves_eq_lem_1672, ← V.valuation_le_one_iff, map_mul]
  refine ⟨fun ⟨t, a, c, k, b⟩ => ⟨c, k, fun i r j => le_of_mul_le_mul_left ((a j).trans_eq (b i r).symm) (by simp [zero_lt_iff])⟩,
    fun ⟨c, k, b⟩ => ?_⟩
  obtain ⟨i, r⟩ := coreArithmeticDef_100 k
  obtain ⟨j, n⟩ := m.prod_ne_zero_lem_6 x
  have n' : T.ev x (m.z i) ≠ 0 := fun z => n (by simpa [z] using b i r j)
  exact ⟨(Units.mk0 _ n')⁻¹, fun j => by simpa using inv_mul_le_one_of_le₀ (b i r j) zero_le, c, k, fun j q => by
    simp [le_antisymm (b i r j) (b j q i), n']⟩
theorem ArtinGaloisNs1088.tensor_liouville_prop_lem_2 (a : m.ArtinGaloisNs1088 V x) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.ArtinGaloisNs1088 V (t • x) := by
  simpa only [supp_val_iff_lem, schemes_curves_eq_lem_1672, ← V.valuation_le_one_iff, map_mul, u, one_mul] using a
theorem artin_galois_prop_lem_1180 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) (c : m.ArtinGaloisNs1088 V x)
    {t : ℂˣ} (d : m'.ArtinGaloisNs1088 V (t • g • x)) : m'.ArtinGaloisNs1088 V (g • x) := by
  obtain ⟨_, k, u⟩ := (supp_val_iff_lem.1 c).2
  obtain ⟨i, r⟩ := coreArithmeticDef_100 k
  obtain ⟨_, k', u'⟩ := (supp_val_iff_lem.1 d).2
  obtain ⟨j, r'⟩ := coreArithmeticDef_100 k'
  have e := (V.valuation_le_one_iff _).2 (m'.matrix_linear_mem_lem_264 (T.ev (t • g • x) : T.R →+* ℂ) V (m'.artin_galois_mem_lem_456 d.1) (b i))
  have e' := (V.valuation_le_one_iff _).2 (m.matrix_linear_mem_lem_264 (T.ev x : T.R →+* ℂ) V (m.artin_galois_mem_lem_456 c.1) (a j))
  have v := u' j r'
  rw [RingHom.coe_coe, ← T.polynomialRingsDef_124, T.matrix_linear_eq_lem_3452, schemes_curves_eq_lem_1672, map_mul, u i r, mul_one] at e
  rw [RingHom.coe_coe, artin_galois_eq_lem_146, inv_inv] at e'
  rw [schemes_curves_eq_lem_1672] at v
  simpa using d.tensor_liouville_prop_lem_2 (t := t⁻¹) (by simp [(MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_le_lem_2382 _ e e' v).1])
theorem det_card_eq_lem_12 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i)))
    (c : ∀ x, m.ArtinGaloisNs1088 V x → m'.ArtinGaloisNs1088 V (g • x)) (d : ∀ x, m'.ArtinGaloisNs1088 V x → m.ArtinGaloisNs1088 V (g⁻¹ • x)) : m.MatrixLinearNs62 V m' g := by
  have k : ∀ (m m' : T.MatrixLinearNs1644) (g : T.G), (∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) → ∀ f ∈ m.B V ⊥, T.ρ g f ∈ m'.B V ⊥ :=
    fun m m' g b f h => m'.val_exists_lem_148.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], m.polynomial_rings_prop_lem_774 (T.ρ g : T.R →+* T.R) (m.core_arithmetic_le_lem_2526
      (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (T.ρ g : T.R →+* T.R)) (fun c v => show IsIntegral _ (T.ρ g _) by
        rw [AlgEquiv.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.matrix_linear_mem_lem_932 v⟩ : m'.A V ⊤))) b) (m.val_exists_lem_148.1 h).2⟩
  exact ⟨fun f => ⟨fun h => by simpa using k m' m g⁻¹ a _ h, k m m' g b f⟩, fun x => ⟨fun h => by simpa using d _ h, c x⟩⟩
theorem artin_galois_mem_of_val_lem_14 {i : m.κ} (e : ArtinGaloisNs2132 (m.z i) ε) (hc : ∀ c : AlgebraicNumbers, (c : ℂ) ∈ V → T.ι (algebraMap AlgebraicNumbers T.R c) ∈ w)
    (IsMatrixLinearLePred76 : ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∀ a ∈ m.A V K, T.φ (ε a) ∈ w :=
  m.core_arithmetic_le_lem_2526 (S := w.toSubring.comap (T.φ.comp ε)) (fun c v => show T.φ (ε _) ∈ w by simpa [e.2 0 _ (matrix_linear_mem_lem_526 c)] using hc c v) fun j =>
    show T.φ (ε _) ∈ w by rw [e.2 1 _ (m.matrix_linear_mem_lem_1776 j), pow_one, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (IsMatrixLinearLePred76 j) zero_le
theorem artin_galois_eq_lem_4690 (e : ArtinGaloisNs2132 z ε) (I : Fin (T.n + 1) → m.κ) : T.φ (ε (m.J I)) = T.ι (m.J I) / T.ι z ^ (T.k * (T.n + 1) + 1) := by
  choose t ht using fun b : Fin T.n => artin_galois_eq_lem_56 (m.matrix_linear_mem_lem_1776 (I b.succ)) (m.matrix_linear_mem_lem_1776 (I 0))
  have q := (m.jac I t ht).trans (by rw [convex_measure_eq_lem_7024, ← mul_assoc, mul_comm, ← map_pow, ← map_mul])
  have d := zmod_eq_lem_358 (tot_deg_le_of_mvpoly_poly_lem_204 (m.matrix_linear_mem_lem_1776 (I 0)) (T.k * (T.n + 1))) T.val_fld_3136.2
  rw [one_mul] at d
  rw [e.mul q, map_mul, e.2 _ _ d, q, mul_div_assoc]

namespace CoreArithmeticNs3170
variable (h : m.CoreArithmeticNs3170 V K π s p)
include h
theorem val_exists_lem_72 (u : m.PolynomialRingsNs106 V w) : ∃ c ∈ m.χ, w.valuation (T.ι (m.prod_eq_lem_2 c)) = 1 :=
  let ⟨_, a, c, k, b⟩ := h.polynomial_rings_prop_of_mvpoly_poly_lem_412; ⟨c, k, u.tensor_liouville_prop_lem_2 (a := ⟨_, m.matrix_linear_mem_lem_1684 V c⟩) fun z => (mvpoly_poly_nat_deg_le_lem_56 a z).ne b⟩
theorem artin_galois_eq_lem_7100 (hc : ∀ c : AlgebraicNumbers, (c : ℂ) ∈ V → T.ι (algebraMap AlgebraicNumbers T.R c) ∈ w) {c : m.κ →₀ ℕ} (k : c ∈ m.χ)
    (IsMatrixLinearLePred76 : ∀ i ∈ c.support, ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∃ (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F),
      (∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) ∧ m.z (I 0) ≠ 0 ∧
      (∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z (I 0)))) ∧ w.valuation (T.convex_measure_eq_lem_7024 t) = w.valuation (T.ι (m.z (I 0))) := by
  obtain ⟨i, r⟩ := coreArithmeticDef_100 k
  obtain ⟨j, n⟩ := m.prod_ne_zero_lem_6 h.polynomial_rings_prop_of_mvpoly_poly_lem_412.choose
  have v0 : w.valuation (T.ι (m.z i)) ≠ 0 := fun z => n (by
    rw [show m.z j = 0 by simpa [z] using IsMatrixLinearLePred76 i r j, map_zero])
  obtain ⟨ε, e⟩ := expDef_4 (m.matrix_linear_mem_lem_1776 i) fun z => v0 (by simp [z])
  have a := artin_galois_mem_of_val_lem_14 (K := K) e hc (IsMatrixLinearLePred76 i r)
  have le := fun b q => (w.valuation_le_one_iff _).2 (a b q)
  have complexAnalyticDef_58 : ∀ j, w.valuation (T.φ (ε (m.z j))) = 1 ↔ w.valuation (T.ι (m.z j)) = w.valuation (T.ι (m.z i)) := fun j => by
    rw [e.2 1 _ (m.matrix_linear_mem_lem_1776 j), pow_one, map_div₀, div_eq_one_iff_eq v0]
  obtain ⟨N, b, artin_galois_le_lem_2990⟩ := h.gen.2 c k
  obtain ⟨I, hI⟩ : ∃ I, w.valuation (T.φ (ε (m.z (I 0))) * T.φ (ε (m.J I))) = 1 := by
    by_contra! q
    have := congrArg (fun y => w.valuation ((T.φ.comp ε) y)) artin_galois_le_lem_2990
    simp only [map_pow, (supp_val_iff_lem_2 (T.φ.comp ε) w (fun j => a _ (m.core_arithmetic_mem_lem_880 V j)) c).2 fun j t => (complexAnalyticDef_58 j).2 (le_antisymm (IsMatrixLinearLePred76 i r j) (IsMatrixLinearLePred76 j t i)),
      one_pow, map_sum, map_mul (T.φ.comp ε)] at this
    exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (le _ (b I).2) zero_le
      (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (mul_mem (a _ (m.core_arithmetic_mem_lem_880 V _)) (a _ (h.gen.1 I)))) (q I)))).ne' this
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.artin_galois_le_lem_2382 _ (le _ (m.core_arithmetic_mem_lem_880 V _)) (le _ (h.gen.1 I)) hI
  choose t ht using fun b : Fin T.n => artin_galois_eq_lem_56 (m.matrix_linear_mem_lem_1776 (I b.succ)) (m.matrix_linear_mem_lem_1776 (I 0))
  rw [complexAnalyticDef_58] at u1
  rw [artin_galois_eq_lem_4690 e, m.jac I t ht, map_div₀, map_mul, map_pow, map_pow, u1, pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ v0),
    div_eq_one_iff_eq v0] at core_arithmetic_eq_lem_20322
  exact ⟨I, t, ht, fun z => v0 (by simp [← u1, z]), fun j => u1 ▸ IsMatrixLinearLePred76 i r j, core_arithmetic_eq_lem_20322.trans u1.symm⟩
theorem deriv_sum_eq_of_coeff_lem (le : A ≤ m.Γ) (measurableDef_2 : m.SchemesCurvesNs856 V A) (u : m.PolynomialRingsNs106 V w) {I : Fin (T.n + 1) → m.κ} {t : Fin T.n → T.F}
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (matrix_linear_mem_lem_1776 : w.valuation (T.ι (m.z (I 0))) = 1)
    (v1 : w.valuation (T.convex_measure_eq_lem_7024 t) = 1) (d : Derivation ℤ T.F T.F) (dt : ∀ b, T.φ (d (t b)) ∈ w) {y : T.F} {a b : T.R}
    (ha : a ∈ T.polynomial_rings_exists_lem A) (hb : b ∈ T.polynomial_rings_exists_lem A) (matrix_linear_eq_lem_4104 : b ≠ 0) {j : ℕ} (a1 : T.PolynomialRingsNs64 j a) (mvpoly_poly_eq_lem_1986 : T.PolynomialRingsNs64 j b) (e : T.φ y = T.ι a / T.ι b)
    (coreArithmeticDef_2608 : T.φ y ∈ w) : T.φ (d y) ∈ w := by
  obtain ⟨c, k, c1⟩ := h.val_exists_lem_72 u
  obtain ⟨l, measurableDef_2⟩ := measurableDef_2
  have z0 : T.ι (m.z (I 0)) ≠ 0 := fun z => by simp [z] at matrix_linear_mem_lem_1776
  obtain ⟨ε, tensor_liouville_eq_lem⟩ := expDef_4 (m.matrix_linear_mem_lem_1776 (I 0)) fun z => z0 (by simp [z])
  have eA := artin_galois_mem_of_val_lem_14 (K := ⊤) tensor_liouville_eq_lem (fun c => (u.IsAbelianHeightsLePred24 c).2) fun j => matrix_linear_mem_lem_1776 ▸ (w.valuation_le_one_iff _).2 (u ⟨_, m.core_arithmetic_mem_lem_880 V j⟩).1
  have ev : ∀ j f, T.PolynomialRingsNs64 j f → w.valuation (T.φ (ε f)) = w.valuation (T.ι f) := fun j f q => by
    rw [tensor_liouville_eq_lem.2 j f q, map_div₀, map_pow, matrix_linear_mem_lem_1776, one_pow, div_one]
  have key : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (j : S' →+* T.R) (r : S'), (∀ b, T.φ (ε (j b)) ∈ w) →
      ((algebraMap S' (Localization.Away r)).comp f).Etale → w.valuation (T.φ (ε (j r))) = 1 → (∀ a, T.φ (d (ε (j (f a)))) ∈ w) →
      ∀ b, T.φ (d (ε (j b))) ∈ w := fun f j => artin_galois_mem_of_val_lem_20 T.φ w d f (ε.comp j)
  have polynomial_rings_eq_lem_3802 := key _ (m.A V ⊤).subtype _ (fun b => eA _ b.2) (h.measurableDef_2 ⊤ le_top c k I ⟨_, mul_mem (m.matrix_linear_mem_lem_1684 V c) (mul_mem (m.core_arithmetic_mem_lem_880 V _)
    (m.artin_galois_le_lem_876 (h.gen.1 I)))⟩ (m.core_arithmetic_le_lem_1066 V) (fun b => ⟨_, m.core_arithmetic_mem_lem_880 V (I b)⟩) rfl fun _ => rfl) (by
      simp only [Subring.subtype_apply, map_mul, ev _ _ (m.deg_eq_lem c), ev _ _ (m.matrix_linear_mem_lem_1776 _), artin_galois_eq_lem_4690 tensor_liouville_eq_lem, m.jac I t ht, map_div₀, map_pow, c1, matrix_linear_mem_lem_1776, v1]
      simp) fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨_, a, -, rfl⟩ := a
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg T.φ (artin_galois_eq_zero_lem_202 (ε.comp (algebraMap AlgebraicNumbers T.R)) d a)).symm.subst (motive := (· ∈ w)) (by simp)
    | add a b i j => simpa only [map_add] using add_mem i j
    | mul_X a i j =>
      simp only [map_mul, d.leibniz, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X']
      refine add_mem (mul_mem (eA _ (Subtype.property _)) ?_) (mul_mem (eA _ (m.core_arithmetic_mem_lem_880 V _)) j)
      refine i.cases ?_ fun b => ?_
      · rw [Subring.subtype_apply, T.φ.injective ((tensor_liouville_eq_lem.2 1 _ (m.matrix_linear_mem_lem_1776 _)).trans (by simp [z0] : _ = T.φ 1))]; simp
      · rw [Subring.subtype_apply, T.φ.injective ((tensor_liouville_eq_lem.2 1 _ (m.matrix_linear_mem_lem_1776 _)).trans (by rw [pow_one, ht]))]; exact dt b
  have polynomial_rings_eq_lem_418 := key _ (m.B V A).subtype _ (fun b => m.matrix_linear_mem_lem_264 (T.φ.comp ε) w eA (m.val_exists_lem_148.1 b.2).2)
    (artin_galois_prop_lem_650 (measurableDef_2 c k ⟨_, m.matrix_linear_mem_lem_1684 V c⟩ rfl).1) ((ev _ _ (m.deg_eq_lem c)).trans c1) fun a => by
      rw [convex_measure_eq_lem_2054]; exact (show T.φ (d (ε a.1)) ∈ w from polynomial_rings_eq_lem_3802 a)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.core_arithmetic_eq_lem_236 le u ha hb matrix_linear_eq_lem_4104 (e ▸ coreArithmeticDef_2608)
  obtain ⟨i, hi⟩ : ∃ i, w.valuation (T.ι ((T.artinGaloisDef_1432 s).coeff i)) = 1 := by
    by_contra! n
    rw [← artin_galois_eq_lem_9130 s, Polynomial.eval_eq_sum_range, map_sum] at v
    exact (Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      simpa using lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (u.int (m.val_exists_lem_148.1 (coeff_mem_lem_16 s1 i)).2)) (n i)).ne v
  have q' := congrArg (fun y => T.ι ((T.artinGaloisDef_1432 y).coeff (i + j))) q
  simp only [map_mul, artin_galois_eq_lem_9866 a1, artin_galois_eq_lem_9866 mvpoly_poly_eq_lem_1986, Polynomial.coeff_mul_monomial] at q'
  have linear_recurrence_eq_lem_500 : T.φ (d (ε ((T.artinGaloisDef_1432 s).coeff i))) ∈ w := polynomial_rings_eq_lem_418 ⟨_, coeff_mem_lem_16 s1 i⟩
  have linear_recurrence_eq_lem_486 := polynomial_rings_eq_lem_418 ⟨_, coeff_mem_lem_16 r1 i⟩
  rw [Subring.subtype_apply, tensor_liouville_eq_lem.mul (t := y) (b := (T.artinGaloisDef_1432 s).coeff i) (by
    rw [e, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff _ inj_eq_lem_352).2 matrix_linear_eq_lem_4104), ← q', mul_comm]), d.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_mem_cancel_left (mul_mem coreArithmeticDef_2608 linear_recurrence_eq_lem_500), ← w.valuation_le_one_iff, map_mul,
    ev _ _ (coeff_eq_lem_306 s i), hi, one_mul] at linear_recurrence_eq_lem_486
  exact (w.valuation_le_one_iff _).1 linear_recurrence_eq_lem_486
theorem schemes_curves_mem_lem_272 (can : T.IsCompactAbsExistsPred2) (h' : m'.CoreArithmeticNs3170 V K' π' s' p) (le : A ≤ m.Γ) (measurableDef_2 : m.SchemesCurvesNs856 V A) (val_lt_lem_128 : ∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ)
    (ce : ∀ w, m.PolynomialRingsNs106 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))) (j : m'.κ) :
    IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j)) := h.matrixDef_726 fun w u => by
  classical
  have coreArithmeticDef_610 := fun i => (u ⟨_, m.core_arithmetic_mem_lem_880 V i⟩).1
  obtain ⟨c, k, c1⟩ := h.val_exists_lem_72 u
  rw [supp_val_iff_lem_2 T.ι w coreArithmeticDef_610] at c1
  obtain ⟨I, t, ht, -, IsMatrixLinearLePred76, v⟩ := h.artin_galois_eq_lem_7100 (fun c => (u.IsAbelianHeightsLePred24 c).2) k fun i r j => c1 i r ▸ (w.valuation_le_one_iff _).2 (coreArithmeticDef_610 j)
  have matrix_linear_mem_lem_1776 := le_antisymm ((w.valuation_le_one_iff _).2 (coreArithmeticDef_610 (I 0))) (let ⟨i, r⟩ := coreArithmeticDef_100 k; c1 i r ▸ IsMatrixLinearLePred76 i)
  let E := (T.ext (T.ρ g⁻¹).toRingEquiv).toRingHom
  have coreArithmeticDef_222 : ∀ f, E (T.ι f) = T.ι (T.ρ g⁻¹ f) := matrix_linear_eq_lem_8470 _
  obtain ⟨c', k', h_step_hyp_25772⟩ := ce w u
  obtain ⟨I', t', ht', n', h_step_hyp_25772, v'⟩ := h'.artin_galois_eq_lem_7100 (w := w.comap E) (fun c r => show E _ ∈ w by
    rw [coreArithmeticDef_222, AlgEquiv.commutes]; exact (u.IsAbelianHeightsLePred24 c).2 r) k' fun i r j => by rw [MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_42, coreArithmeticDef_222, coreArithmeticDef_222]; exact h_step_hyp_25772 i r j
  simp only [MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_42, MatrixLinearNs2372.CoreArithmeticInjNs.val_iff_lem_20, coreArithmeticDef_222] at h_step_hyp_25772 v'
  choose y hy using fun b : Fin T.n => artin_galois_eq_lem_56 (artin_galois_eq_lem_2514 (g := g⁻¹) (m'.matrix_linear_mem_lem_1776 (I' b.succ))) (artin_galois_eq_lem_2514 (g := g⁻¹) (m'.matrix_linear_mem_lem_1776 (I' 0)))
  have e1 : T.convex_measure_eq_lem_7024 y = E (T.convex_measure_eq_lem_7024 t') := (can g⁻¹).2.2 t' y fun b => (hy b).trans (by rw [← coreArithmeticDef_222, ← coreArithmeticDef_222, ← map_div₀, ← ht']; rfl)
  have fx : ∀ i, T.ρ g⁻¹ (m'.z i) ∈ T.polynomial_rings_exists_lem A := fun i a r => by
    rw [← artin_galois_exists_lem_764, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, artin_galois_exists_lem_764, m'.core_arithmetic_mem_lem_118 i _ (val_lt_lem_128 a r)]
  have d0 : IsUnit (of fun a b => T.d a (t b)).det := Ne.isUnit fun z => by simp [convex_measure_eq_lem_7024, z, T.kpos.ne', matrix_linear_mem_lem_1776] at v
  have ap : ∀ a b (y : Fin T.n → T.F), (∑ c, (of fun a b => T.d a (t b))⁻¹ a c • T.d c) (y b) =
      ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)) a b := fun a b y =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := T.F) (M := T.F)) _ _) _).trans (Finset.sum_apply _ _ _)
  have abs_lt_lem_58 : T.φ ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)).det ∈ w := by
    rw [det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
    refine mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [← ap]
    refine h.deriv_sum_eq_of_coeff_lem le measurableDef_2 u ht matrix_linear_mem_lem_1776 (v.trans matrix_linear_mem_lem_1776) _ (fun b => ?_) (fx _) (fx _) ((map_ne_zero_iff _ (T.ρ g⁻¹).injective).2 n')
      (artin_galois_eq_lem_2514 (m'.matrix_linear_mem_lem_1776 _)) (artin_galois_eq_lem_2514 (m'.matrix_linear_mem_lem_1776 _)) (hy b) ?_
    · rw [ap, nonsing_inv_mul _ d0, one_apply]; split_ifs <;> simp
    · rw [hy, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (h_step_hyp_25772 _) zero_le
  refine (w.valuation_le_one_iff _).1 ((h_step_hyp_25772 j).trans ?_)
  rw [← v', ← e1, convex_measure_eq_lem_7024, ← mul_nonsing_inv_cancel_left _ (of fun a b => T.d a (y b)) d0, det_mul, mul_pow, ← mul_assoc, map_mul T.φ,
    ← mul_assoc, ← convex_measure_eq_lem_7024, map_mul, v, matrix_linear_mem_lem_1776, one_mul, map_pow, w.valuation_le_one_iff]
  exact pow_mem abs_lt_lem_58 _
theorem cen (hp : p.Prime) (k : ∀ x, m.WittSubspaceNs42 AlgebraicNumbers x → m.ArtinGaloisNs1088 V x → ∃ t : ℂˣ, m'.ArtinGaloisNs1088 V (t • g • x)) {L : Type} [Field L] (ψ : T.R →+* L)
    (W : ValuationSubring L) (hc : ∀ c : AlgebraicNumbers, ψ (algebraMap AlgebraicNumbers T.R c) ∈ W ↔ (c : ℂ) ∈ V) (hz : ∀ i, ψ (m.z i) ∈ W)
    (u : ∃ c ∈ m.χ, W.valuation (ψ (m.prod_eq_lem_2 c)) = 1) : ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      W.valuation (ψ (T.ρ g⁻¹ (m'.z j))) ≤ W.valuation (ψ (T.ρ g⁻¹ (m'.z i))) := by
  letI := (ψ.comp (algebraMap AlgebraicNumbers T.R)).toAlgebra
  replace hc : ∀ c : AlgebraicNumbers, algebraMap AlgebraicNumbers L c ∈ W ↔ (c : ℂ) ∈ V := hc
  have hl : ∀ c : AlgebraicNumbers, W.valuation (algebraMap AlgebraicNumbers L c) < 1 ↔ V.valuation (c : ℂ) < 1 := fun c => by
    rw [combinatorics_graph_iff_lem_6, combinatorics_graph_iff_lem_6, ← map_inv₀, hc, map_eq_zero]; simp
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : m'.κ → T.R, ∀ j, T.ρ g⁻¹ (m'.z j) = v j := ⟨_, fun _ => rfl⟩
  simp only [core_arithmetic_eq_lem_15176]
  obtain ⟨i₀, -, IsMatrixLinearLePred76⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (ψ (v j)))
    ⟨(m'.prod_ne_zero_lem_6 h.polynomial_rings_prop_of_mvpoly_poly_lem_412.choose).choose, Finset.mem_univ _⟩
  choose N hN using fun j => h.den hp (v j)
  let r : m.κ ⊕ m'.κ → T.R := Sum.elim m.z fun j => p ^ N j * v j
  have coreArithmeticDef_2608 : ∀ j, ψ (v j) / ψ (v i₀) ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (IsMatrixLinearLePred76 j (Finset.mem_univ j)) zero_le
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := mvpoly_poly_eq_zero_lem_220 (K := AlgebraicNumbers) W hp.ne_zero (by simpa using (hl p).2 (by simpa using h.polynomial_rings_eq_zero_of_inj_lem_4.1))
    (Sum.elim (fun a => ψ (r a)) fun j => ψ (v j) / ψ (v i₀)) (Sum.forall.2 ⟨Sum.forall.2 ⟨hz, fun j =>
      m.matrix_linear_mem_lem_264 ψ W (m.core_arithmetic_le_lem_2526 (S := W.toSubring.comap ψ) (fun c => (hc c).2) hz) (hN j)⟩, coreArithmeticDef_2608⟩)
  simp only [hc, hl] at y2
  obtain ⟨c, IsNormNormLePred, u⟩ := u
  have u' : ∀ i ∈ c.support, V.valuation (y (.inl (.inl i)) : ℂ) = 1 := fun i q =>
    (mvpoly_poly_tot_deg_iff_lem_10 V (y2 _).1).2 (mt (y2 _).2.1 ((supp_val_iff_lem_2 ψ W hz c).1 u i q).not_lt)
  obtain ⟨A, l, fx⟩ := m.polynomial_rings_lt_lem_186 r
  obtain ⟨x, e⟩ := m.artin_galois_eq_of_prime_lem_122 (MvPolynomial.aeval r) ((Algebra.ofId AlgebraicNumbers ℂ).comp (MvPolynomial.aeval (y ∘ .inl))) l.op (fun P =>
    (Algebra.adjoin_le (S := SchemesCurvesNs450 A) (Set.range_subset_iff.2 fx)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := r) (⟨ψ, fun _ => rfl⟩ : T.R →ₐ[AlgebraicNumbers] L) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, ← MvPolynomial.aeval_rename, core_arithmetic_le_lem_1694 _ (by rw [MvPolynomial.aeval_rename]; exact this.symm), map_zero]) (fun i => .X (.inl i))
    (fun i => MvPolynomial.aeval_X _ _) ⟨c, IsNormNormLePred, fun i q z => by have := u' i q; simp_all⟩
  replace e : ∀ a, T.ev x (r a) = y (.inl a) := fun a => by simpa using (e (.X a)).symm
  have complexAnalyticDef_58 : ∀ i, T.ev x (m.z i) = y (.inl (.inl i)) := fun i => e (.inl i)
  obtain ⟨c', k', b⟩ := supp_val_iff_lem_4.1 (k x (fun i => complexAnalyticDef_58 i ▸ Subtype.property _) (supp_val_iff_lem.2 ⟨fun i => complexAnalyticDef_58 i ▸ (y2 _).1, c, IsNormNormLePred, fun i q => complexAnalyticDef_58 i ▸ u' i q⟩))
  refine ⟨c', k', fun i q j => (IsMatrixLinearLePred76 j (Finset.mem_univ j)).trans ?_⟩
  by_cases z0 : ψ (v i₀) = 0
  · simp [z0]
  have rel := congrArg Subtype.val (core_arithmetic_le_lem_1694 (p ^ N i₀ * .X (.inl (.inr i)) - p ^ N i * .X (.inr i) * .X (.inl (.inr i₀))) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, r, sub_eq_zero]
    field_simp))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have sumDef_440 : T.ev (g • x) (m'.z i) = y (.inr i) * T.ev (g • x) (m'.z i₀) := by
    have e1 := e (.inr i)
    have e2 := e (.inr i₀)
    simp only [r, Sum.elim_inr, map_mul, map_pow, map_natCast, ← core_arithmetic_eq_lem_15176, artin_galois_eq_lem_146, inv_inv] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N i) p0) (pow_ne_zero (N i₀) p0)) ?_
    simp at rel
    linear_combination rel + p ^ N i₀ * e1 - p ^ N i * y (.inr i) * e2
  obtain ⟨j₀, n⟩ := m'.prod_ne_zero_lem_6 (g • x)
  have n' : T.ev (g • x) (m'.z i₀) ≠ 0 := fun z => n (by simpa [sumDef_440, z] using b i q j₀)
  have := b i q i₀
  rw [sumDef_440, map_mul, le_mul_iff_one_le_left (by simpa [zero_lt_iff] using n'), ← not_lt, (y2 _).2, not_lt, Sum.elim_inr, map_div₀,
    one_le_div₀ (by simpa [zero_lt_iff] using z0)] at this
  exact this
end CoreArithmeticNs3170

end MatrixLinearNs1644
end PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
