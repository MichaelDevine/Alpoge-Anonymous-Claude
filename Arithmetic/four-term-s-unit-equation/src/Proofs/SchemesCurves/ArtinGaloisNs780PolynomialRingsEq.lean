import Proofs.CoreArithmetic.ArtinGaloisNs780CoeffAbsEq

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [CoreArithmeticTypeclass2 K t]
local notation "ι" => algebraMap K F
local notation "A" => coreArithmeticDef_1030 K t
local notation "T" => coeff_abs_eq_zero_lem K t

def polynomial_rings_eq_lem_2 (g : A) : ℝ := nu_2 K t g
def SchemesCurvesNs400 (k : ℕ) (g : A) : Prop := (g : F) ∈ CoreArithmeticNs912 K t k
def IsNormNormLePred (c : K) (h : ‖c‖ ≤ 1) : A := ⟨ι c, (norm_eq_lem_218 c).le.trans h⟩
variable {f g c : coreArithmeticDef_1030 K t} {r s : ℝ} {j k : ℕ}
theorem norm_le_lem_280 (c : K) (h : ‖c‖ ≤ 1) : ArtinGaloisNs2926 (IsNormNormLePred c h : A) := ⟨c, rfl⟩
theorem norm_le_lem_290 (c : K) (h : ‖c‖ ≤ 1) : polynomial_rings_eq_lem_2 (IsNormNormLePred c h : A) = ‖c‖ := norm_eq_lem_218 c
theorem sum_exists_lem_68 (g : A) : 0 ≤ polynomial_rings_eq_lem_2 g := matrix_linear_le_of_matrix_lem_44 _
theorem schemes_curves_le_lem_120 (g : A) : polynomial_rings_eq_lem_2 g ≤ 1 := g.2
theorem schemes_curves_eq_zero_lem_50 : polynomial_rings_eq_lem_2 (1 : A) = 1 := abs_exists_lem_386
theorem schemes_curves_eq_zero_lem_124 : polynomial_rings_eq_lem_2 (0 : A) = 0 := convex_measure_mem_lem_26
theorem schemes_curves_eq_lem_2264 (g : A) : polynomial_rings_eq_lem_2 (-g) = polynomial_rings_eq_lem_2 g := core_arithmetic_eq_lem_12408 _
theorem abs_le_lem_1528 (g : A) (n : ℕ) : polynomial_rings_eq_lem_2 (g ^ n) = polynomial_rings_eq_lem_2 g ^ n := core_arithmetic_eq_lem_1714 _ n
theorem schemes_curves_ne_zero_lem_188 (h : g ≠ 0) : 0 < polynomial_rings_eq_lem_2 g := lt_of_not_ge fun a => h (Subtype.ext (core_arithmetic_eq_zero_lem_358 a))
theorem artin_galois_ne_zero_lem_640 (h : 0 < polynomial_rings_eq_lem_2 g) : g ≠ 0 := by rintro rfl; exact h.ne' schemes_curves_eq_zero_lem_124
theorem abs_le_lem_2278 (f g : A) : polynomial_rings_eq_lem_2 (f * g) ≤ polynomial_rings_eq_lem_2 f * polynomial_rings_eq_lem_2 g := val_mem_lem_20 _ _
theorem schemes_curves_le_lem_272 (f g : A) : polynomial_rings_eq_lem_2 (f * g) ≤ polynomial_rings_eq_lem_2 f := (abs_le_lem_2278 f g).trans (mul_le_of_le_one_right (sum_exists_lem_68 f) (schemes_curves_le_lem_120 g))
theorem schemes_curves_le_lem_254 (f g : A) : polynomial_rings_eq_lem_2 (f * g) ≤ polynomial_rings_eq_lem_2 g := mul_comm g f ▸ schemes_curves_le_lem_272 g f
theorem polynomial_rings_eq_lem_2428 (a : polynomial_rings_eq_lem_2 f ≤ r) (b : polynomial_rings_eq_lem_2 g ≤ r) : polynomial_rings_eq_lem_2 (f + g) ≤ r := ad a b
theorem schemes_curves_le_lem_88 (a : polynomial_rings_eq_lem_2 f < r) (b : polynomial_rings_eq_lem_2 g < r) : polynomial_rings_eq_lem_2 (f + g) < r := core_arithmetic_le_lem_4580 a b
theorem schemes_curves_le_lem_358 (a : polynomial_rings_eq_lem_2 f ≤ r) (b : polynomial_rings_eq_lem_2 g ≤ r) : polynomial_rings_eq_lem_2 (f - g) ≤ r := artin_galois_le_lem_2234 a b
theorem schemes_curves_lt_lem_68 (a : polynomial_rings_eq_lem_2 f < r) (b : polynomial_rings_eq_lem_2 g < r) : polynomial_rings_eq_lem_2 (f - g) < r := core_arithmetic_le_lem_3120 a b
theorem schemes_curves_eq_lem_1568 (a : polynomial_rings_eq_lem_2 (f - g) < polynomial_rings_eq_lem_2 g) : polynomial_rings_eq_lem_2 f = polynomial_rings_eq_lem_2 g := by
  refine le_antisymm (by simpa using polynomial_rings_eq_lem_2428 a.le (le_refl (polynomial_rings_eq_lem_2 g))) (le_of_not_gt fun b => ?_)
  simpa using schemes_curves_lt_lem_68 b a
theorem ArtinGaloisNs2926.abs_le_lem_2278 (h : ArtinGaloisNs2926 c) (g : A) : polynomial_rings_eq_lem_2 (c * g) = polynomial_rings_eq_lem_2 c * polynomial_rings_eq_lem_2 g := by
  obtain ⟨k, e⟩ := h
  show nu_2 K t (c * g) = nu_2 K t c * nu_2 K t g
  rw [e, convex_measure_eq_lem_3856, norm_eq_lem_218]
theorem ArtinGaloisNs2926.core_arithmetic_le_lem_36 (h : ArtinGaloisNs2926 c) (h0 : c ≠ 0) (a : polynomial_rings_eq_lem_2 g < 1) : polynomial_rings_eq_lem_2 (c * g) < polynomial_rings_eq_lem_2 c := by
  rw [h.abs_le_lem_2278]; exact mul_lt_of_lt_one_right (schemes_curves_ne_zero_lem_188 h0) a
theorem ArtinGaloisNs2926.schemes_curves_lt_lem_130 (h : ArtinGaloisNs2926 c) (a : polynomial_rings_eq_lem_2 (c * g) < polynomial_rings_eq_lem_2 c) : polynomial_rings_eq_lem_2 g < 1 := by
  rw [h.abs_le_lem_2278] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (sum_exists_lem_68 c) b)
theorem ArtinGaloisNs2926.mvpoly_poly_eq_lem_14 (a : ArtinGaloisNs2926 f) : ArtinGaloisNs2926 (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 : ArtinGaloisNs2926 (0 : A) := ⟨0, by simp⟩
theorem ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 (n : ℕ) [n.AtLeastTwo] : ArtinGaloisNs2926 (OfNat.ofNat n : A) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (coreArithmeticDef_1030 K t).subtype n⟩
theorem norm_eq_lem_256 : polynomial_rings_eq_lem_2 (2 : A) = ‖(2 : K)‖ := by
  rw [← norm_eq_zero_lem_48 (t := t)]; exact congrArg _ (map_ofNat (coreArithmeticDef_1030 K t).subtype 2)
theorem schemes_curves_eq_lem_1730 (g : A) : ∃ c : A, ArtinGaloisNs2926 c ∧ polynomial_rings_eq_lem_2 c = polynomial_rings_eq_lem_2 g := by
  obtain ⟨c, e⟩ := norm_le_lem_82 (K := K) (t := t) g
  exact ⟨IsNormNormLePred c (e ▸ g.2), norm_le_lem_280 _ _, (norm_le_lem_290 _ _).trans e.symm⟩
theorem abs_le_lem_806 (f g : A) : ∃ c : A, ArtinGaloisNs2926 c ∧ polynomial_rings_eq_lem_2 c = max (polynomial_rings_eq_lem_2 f) (polynomial_rings_eq_lem_2 g) := by
  rcases max_choice (polynomial_rings_eq_lem_2 f) (polynomial_rings_eq_lem_2 g) with a | a <;> rw [a] <;> exact schemes_curves_eq_lem_1730 _
theorem ArtinGaloisNs2926.discr_finrank_dvd_lem (h : ArtinGaloisNs2926 c) (a : polynomial_rings_eq_lem_2 g ≤ polynomial_rings_eq_lem_2 c) : ∃ r, g = c * r ∧ (ArtinGaloisNs2926 g → ArtinGaloisNs2926 r) ∧ ∀ k, SchemesCurvesNs400 k g → SchemesCurvesNs400 k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (core_arithmetic_eq_zero_lem_358 (a.trans schemes_curves_eq_zero_lem_124.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := schemes_curves_ne_zero_lem_188 h0
  obtain ⟨k, e⟩ := h
  have e' : polynomial_rings_eq_lem_2 c = ‖k‖ := by rw [polynomial_rings_eq_lem_2, e, norm_eq_lem_218]
  have linear_recurrence_eq_lem_476 : ι k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / ι k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => CoreArithmeticNs912.core_arithmetic_eq_lem_300 h k⟩
  · show nu_2 K t _ ≤ 1
    rw [prod_eq_lem_218, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / ι k)
    rw [e, mul_div_cancel₀ _ linear_recurrence_eq_lem_476]
  · show (g : F) / ι k = _
    rw [hb, map_div₀]
theorem ArtinGaloisNs2926.matrix_linear_exists_of_poly_lem [IsAlgClosed K] (h : ArtinGaloisNs2926 c) {n : ℕ} (hn : 0 < n) : ∃ r : A, ArtinGaloisNs2926 r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← norm_eq_lem_218 (t := t), ← e]; exact c.2
  refine ⟨IsNormNormLePred b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), norm_le_lem_280 _ _, Subtype.ext ?_⟩
  show (ι b) ^ n = c
  rw [← map_pow, hb, e]
theorem SchemesCurvesNs400.combinatoricsGraphDef_36 (h : ArtinGaloisNs2926 c) : SchemesCurvesNs400 0 c := by obtain ⟨k, e⟩ := h; rw [SchemesCurvesNs400, e]; exact CoreArithmeticNs912.c k
theorem SchemesCurvesNs400.coeff_abs_eq_zero_lem : SchemesCurvesNs400 1 T := CoreArithmeticNs912.coeff_abs_eq_zero_lem
theorem SchemesCurvesNs400.mono (a : SchemesCurvesNs400 j g) (e : j ≤ k) : SchemesCurvesNs400 k g := CoreArithmeticNs912.mono a e
theorem SchemesCurvesNs400.add (a : SchemesCurvesNs400 j f) (b : SchemesCurvesNs400 k g) : SchemesCurvesNs400 (max j k) (f + g) := CoreArithmeticNs912.add a b
theorem SchemesCurvesNs400.core_arithmetic_prop_lem_12 (a : SchemesCurvesNs400 j f) (b : SchemesCurvesNs400 k g) : SchemesCurvesNs400 (max j k) (f - g) := CoreArithmeticNs912.core_arithmetic_prop_lem_12 a b
theorem SchemesCurvesNs400.mvpoly_poly_eq_lem_14 (a : SchemesCurvesNs400 j f) : SchemesCurvesNs400 j (-f) := CoreArithmeticNs912.mvpoly_poly_eq_lem_14 a
theorem SchemesCurvesNs400.mul (a : SchemesCurvesNs400 j f) (b : SchemesCurvesNs400 k g) : SchemesCurvesNs400 (j + k) (f * g) := CoreArithmeticNs912.mul a b
theorem SchemesCurvesNs400.pow (a : SchemesCurvesNs400 j f) (n : ℕ) : SchemesCurvesNs400 (j * n) (f ^ n) := CoreArithmeticNs912.pow a n
macro "cn" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact ArtinGaloisNs2926.mvpoly_poly_eq_lem | exact ArtinGaloisNs2926.mvpoly_poly_eq_lem_20 | apply ArtinGaloisNs2926.add | apply ArtinGaloisNs2926.core_arithmetic_prop_lem_12 | apply ArtinGaloisNs2926.mvpoly_poly_eq_lem_14 | apply ArtinGaloisNs2926.mul | apply ArtinGaloisNs2926.pow | exact ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 _))
macro "gg" : tactic => `(tactic| ((with_reducible apply SchemesCurvesNs400.mono); (focus (repeat' with_reducible first | exact SchemesCurvesNs400.combinatoricsGraphDef_36 (by assumption) | assumption | exact SchemesCurvesNs400.coeff_abs_eq_zero_lem | exact SchemesCurvesNs400.combinatoricsGraphDef_36 ArtinGaloisNs2926.mvpoly_poly_eq_lem | apply SchemesCurvesNs400.add | apply SchemesCurvesNs400.core_arithmetic_prop_lem_12 | apply SchemesCurvesNs400.mvpoly_poly_eq_lem_14 | apply SchemesCurvesNs400.mul | apply SchemesCurvesNs400.pow | exact SchemesCurvesNs400.combinatoricsGraphDef_36 (ArtinGaloisNs2926.polynomial_rings_eq_of_mvpoly_poly_lem_4 _))); decide))

theorem PolynomialRingsNs6.z (R : PolynomialRingsNs6 K t) (a : polynomial_rings_eq_lem_2 g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem PolynomialRingsNs6.nz (R : PolynomialRingsNs6 K t) (h : ArtinGaloisNs2926 c) (a : polynomial_rings_eq_lem_2 c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.prop_fld_450 c h x z).ne a
theorem core_arithmetic_mem_lem_4 (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), ∀ g, φ g = 0 ↔ polynomial_rings_eq_lem_2 g < r :=
  ⟨A ⧸ CombinatoricsGraphNs80 K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem mvpoly_poly_tot_deg_exists_lem (R : PolynomialRingsNs6 K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ nu_2 K t (∑ i, ι (c i) * f i) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (matrix_linear_le_of_matrix_lem_44 _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : polynomial_rings_eq_lem_2 (∑ i, IsNormNormLePred _ (q i) * f i) < 1 := by
    have : ((∑ i, IsNormNormLePred _ (q i) * f i : A) : F) = (∑ i, ι (c i) * f i) / ι (c m) := by
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show ι (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [polynomial_rings_eq_lem_2, this, prod_eq_lem_218, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (norm_le_lem_280 _ (q m)) ?_ x (h _ (fun i => PolynomialRingsNs6.mvpoly_poly_eq_lem_10 (norm_le_lem_280 _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [norm_le_lem_290, div_self (norm_pos_iff.1 p), norm_one]
theorem sum_le_lem_1432 (R : PolynomialRingsNs6 K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → A) (hc : ∀ i, ArtinGaloisNs2926 (c i)) (i : Fin n) : polynomial_rings_eq_lem_2 (c i) ≤ polynomial_rings_eq_lem_2 (∑ i, c i * f i) := by
  choose k hk using hc
  have := mvpoly_poly_tot_deg_exists_lem R f x h k i
  rw [polynomial_rings_eq_lem_2, polynomial_rings_eq_lem_2, hk, norm_eq_lem_218, AddSubmonoidClass.coe_finset_sum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : PolynomialRingsNs6 K t) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, SchemesCurvesNs400 k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : SchemesCurvesNs400 k g) :
    ∃ c : Fin n → A, (∀ i, ArtinGaloisNs2926 (c i) ∧ polynomial_rings_eq_lem_2 (c i) ≤ polynomial_rings_eq_lem_2 g) ∧ ∀ (π s : A) (c' : Fin n → A), ArtinGaloisNs2926 π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, ArtinGaloisNs2926 (c' i)) → polynomial_rings_eq_lem_2 (s - ∑ i, c' i * f i) < 1 → polynomial_rings_eq_lem_2 s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, core_arithmetic_lt_lem_306 (f i).2⟩)
    fun c a i => (mvpoly_poly_tot_deg_exists_lem R f x h c i).trans_lt (a.nu_2 h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ polynomial_rings_eq_lem_2 g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (sum_exists_lem_68 g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (norm_le_lem_488 (by
      have : ((g : F) - ∑ j, ι (c j) * f j) / ι (c i) - ∑ j, ι (-c j / c i) * f j = g / ι (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, prod_eq_lem_218, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => IsNormNormLePred (c i) ((b i).trans (schemes_curves_le_lem_120 g)), fun i => ⟨norm_le_lem_280 _ _, (norm_le_lem_290 _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : ι p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, ι (c j) * f j = ι p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (norm_le_lem_488 (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [polynomial_rings_eq_lem_2, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : polynomial_rings_eq_lem_2 (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [polynomial_rings_eq_lem_2, hk, norm_eq_lem_218]; exact this i), zero_mul]
  simpa using schemes_curves_le_lem_88 a z

end Arithmetic2.ArtinGaloisNs780
