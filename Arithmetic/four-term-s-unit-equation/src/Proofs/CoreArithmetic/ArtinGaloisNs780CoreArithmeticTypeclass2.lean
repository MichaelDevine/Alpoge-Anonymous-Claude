import Proofs.SchemesCurves.ArtinGaloisNs780FinPlaceDet

noncomputable section
namespace Arithmetic2.ArtinGaloisNs780
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

class CoreArithmeticTypeclass2 (t : F) : Prop where
  ex : ∀ g, ∃ c : K, (∀ w ∈ PolynomialRingsNs106 K t, w g ≤ w (ι c)) ∧ ∃ w ∈ PolynomialRingsNs106 K t, w g = w (ι c)

variable {K} in
theorem Frame.val_iff_lem_392 {D : Derivation K F F} {t : F} (Φ : Frame D t) : CoreArithmeticTypeclass2 K t := ⟨fun g => by
  haveI := Φ.finite
  haveI : Nonempty Φ.V := ⟨Φ.root⟩
  choose c hc using fun x => (Φ.S x).scale g
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖c x‖
  refine ⟨c x, fun w hw => ?_, _, Φ.matrix_linear_dvd_of_ideal_prime_lem x, hc x⟩
  obtain ⟨y, hy⟩ := Φ.combinatorics_graph_eq_lem_462 w hw
  exact (hy _ _).1 ((hc y).le.trans (((Φ.matrix_linear_dvd_of_ideal_prime_lem y).1 _ _).2 (hx y)))⟩

variable (t : F) [h : CoreArithmeticTypeclass2 K t]
def nu_2 (g : F) : ℝ := ‖(h.ex g).choose‖
variable {K t}
theorem norm_le_lem_82 (g : F) : ∃ c : K, nu_2 K t g = ‖c‖ := ⟨_, rfl⟩
theorem matrix_linear_le_of_matrix_lem_44 (g : F) : 0 ≤ nu_2 K t g := norm_nonneg _
theorem mono_le_lem_54 {g : F} {c : K} : nu_2 K t g ≤ ‖c‖ ↔ ∀ w ∈ PolynomialRingsNs106 K t, w g ≤ w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  exact ⟨fun a v core_arithmetic_eq_lem_15176 => (h1 v core_arithmetic_eq_lem_15176).trans ((core_arithmetic_eq_lem_15176.1 _ _).2 a), fun a => (hw.1 _ _).1 (e ▸ a w hw)⟩
theorem norm_iff_lem_86 {g : F} {c : K} : nu_2 K t g < ‖c‖ ↔ ∀ w ∈ PolynomialRingsNs106 K t, w g < w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  refine ⟨fun a v core_arithmetic_eq_lem_15176 => (h1 v core_arithmetic_eq_lem_15176).trans_lt (lt_of_not_ge fun b => a.not_ge ((core_arithmetic_eq_lem_15176.1 _ _).1 b)), fun a => ?_⟩
  exact lt_of_not_ge fun b => (a w hw).not_ge (e ▸ (hw.1 _ _).2 b)
theorem core_arithmetic_iff_lem_986 {g : F} : nu_2 K t g ≤ 1 ↔ ∀ w ∈ PolynomialRingsNs106 K t, w g ≤ 1 := by simpa using mono_le_lem_54 (g := g) (c := (1 : K))
theorem norm_iff_lem_58 {g : F} : nu_2 K t g < 1 ↔ ∀ w ∈ PolynomialRingsNs106 K t, w g < 1 := by simpa using norm_iff_lem_86 (g := g) (c := (1 : K))
theorem norm_eq_lem_218 (c : K) : nu_2 K t (ι c) = ‖c‖ := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  exact le_antisymm (mono_le_lem_54.2 fun _ _ => le_rfl) (le_of_not_gt fun a => (norm_iff_lem_86.1 a w hw).false)
theorem convex_measure_mem_lem_26 : nu_2 K t 0 = 0 := by simpa using norm_eq_lem_218 (t := t) (0 : K)
theorem abs_exists_lem_386 : nu_2 K t 1 = 1 := by simpa using norm_eq_lem_218 (t := t) (1 : K)
theorem norm_eq_zero_lem_48 : nu_2 K t 2 = ‖(2 : K)‖ := by simpa [map_ofNat] using norm_eq_lem_218 (t := t) (2 : K)
theorem core_arithmetic_eq_zero_lem_358 {g : F} (e : nu_2 K t g ≤ 0) : g = 0 := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  simpa using mono_le_lem_54 (c := (0 : K)).1 (by simpa using e) w hw
theorem core_arithmetic_eq_lem_12408 (g : F) : nu_2 K t (-g) = nu_2 K t g := by
  obtain ⟨c, e⟩ := norm_le_lem_82 (K := K) (t := t) g
  obtain ⟨c', e'⟩ := norm_le_lem_82 (K := K) (t := t) (-g)
  exact le_antisymm (e ▸ mono_le_lem_54.2 fun w hw => by simpa using mono_le_lem_54.1 e.le w hw)
    (e' ▸ mono_le_lem_54.2 fun w hw => by simpa using mono_le_lem_54.1 e'.le w hw)
theorem combinatorics_graph_le_lem_2460 (f g : F) : nu_2 K t (f + g) ≤ max (nu_2 K t f) (nu_2 K t g) := by
  obtain ⟨c, e⟩ : ∃ c : K, max (nu_2 K t f) (nu_2 K t g) = ‖c‖ := by
    rcases max_choice (nu_2 K t f) (nu_2 K t g) with a | a <;> rw [a] <;> exact norm_le_lem_82 _
  rw [e]
  exact mono_le_lem_54.2 fun w hw => w.map_add_le (mono_le_lem_54.1 (e ▸ le_max_left _ _) w hw) (mono_le_lem_54.1 (e ▸ le_max_right _ _) w hw)
theorem val_mem_lem_20 (f g : F) : nu_2 K t (f * g) ≤ nu_2 K t f * nu_2 K t g := by
  obtain ⟨c, e⟩ := norm_le_lem_82 (K := K) (t := t) f
  obtain ⟨c', e'⟩ := norm_le_lem_82 (K := K) (t := t) g
  rw [e, e', ← norm_mul]
  exact mono_le_lem_54.2 fun w hw => by
    rw [map_mul, map_mul, map_mul]; exact mul_le_mul' (mono_le_lem_54.1 e.le w hw) (mono_le_lem_54.1 e'.le w hw)
theorem core_arithmetic_eq_lem_1714 (f : F) (n : ℕ) : nu_2 K t (f ^ n) = nu_2 K t f ^ n := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex f).choose_spec
  show _ = ‖_‖ ^ n
  rw [← norm_pow]
  refine le_antisymm (mono_le_lem_54.2 fun v core_arithmetic_eq_lem_15176 => ?_) (le_of_not_gt fun a => ?_)
  · rw [map_pow, map_pow, map_pow]; exact pow_le_pow_left' (h1 v core_arithmetic_eq_lem_15176) n
  · have := norm_iff_lem_86.1 a w hw
    rw [map_pow, map_pow, map_pow, ← e] at this; exact this.false
theorem convex_measure_eq_lem_3856 (c : K) (g : F) : nu_2 K t (ι c * g) = ‖c‖ * nu_2 K t g := by
  refine le_antisymm (by simpa [norm_eq_lem_218] using val_mem_lem_20 (K := K) (t := t) (ι c) g) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using matrix_linear_le_of_matrix_lem_44 _
  · have := val_mem_lem_20 (K := K) (t := t) (ι c⁻¹) (ι c * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, norm_eq_lem_218, norm_inv] at this
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
theorem prod_eq_lem_218 (c : K) (g : F) : nu_2 K t (g / ι c) = nu_2 K t g / ‖c‖ := by
  rw [div_eq_inv_mul, ← map_inv₀, convex_measure_eq_lem_3856, norm_inv, div_eq_inv_mul]
theorem core_arithmetic_le_lem_5212 : nu_2 K t t ≤ 1 := core_arithmetic_iff_lem_986.2 fun w hw => by
  have := hw.2 Polynomial.X
  simp at this; exact this.le
theorem core_arithmetic_lt_lem_306 {g : F} {r : ℝ} (a : nu_2 K t g ≤ r) : Le K t g r := fun w hw _ hc => mono_le_lem_54.1 (a.trans hc) w hw
theorem norm_le_lem_488 {g : F} {r : ℝ} (a : nu_2 K t g < r) : ArtinGaloisFramesNs K t g r := ⟨_, a, core_arithmetic_lt_lem_306 le_rfl⟩
theorem Le.nu_2 {g : F} {c : K} (a : Le K t g ‖c‖) : nu_2 K t g ≤ ‖c‖ := mono_le_lem_54.2 fun w hw => a w hw c le_rfl
theorem Le.derivDef_100 {g : F} (a : Le K t g 1) : ArtinGaloisNs780.nu_2 K t g ≤ 1 := by simpa using Le.nu_2 (c := (1 : K)) (by simpa using a)

omit h in
theorem combinatorics_graph_eq_lem_6382 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {x : ℝ} (hx : x < 1) : ∃ u : K, x ≤ ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero n0)
  have e : ‖u‖ ^ n = 1 / 2 := by rw [← norm_pow, hu, h2]
  exact ⟨u, (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ hn)).le,
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [e]; norm_num)⟩
theorem Le.core_arithmetic_le_of_norm_lem_4 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (a : Le K t g r) :
    ArtinGaloisNs780.nu_2 K t g ≤ max r 0 := by
  by_contra b
  obtain ⟨c, e⟩ := norm_le_lem_82 (K := K) (t := t) g
  rw [e, not_le, max_lt_iff] at b
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := combinatorics_graph_eq_lem_6382 h2 ((div_lt_one b.2).2 b.1)
  have := mono_le_lem_54.2 fun w hw => a w hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ b.2).1 u1)
  rw [e, norm_mul] at this; nlinarith [b.2]
theorem ArtinGaloisFramesNs.nu_2 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (hr : 0 < r) (a : ArtinGaloisFramesNs K t g r) :
    ArtinGaloisNs780.nu_2 K t g < r := by
  obtain ⟨r', h1, h3⟩ := a
  exact (h3.core_arithmetic_le_of_norm_lem_4 h2).trans_lt (max_lt h1 hr)
omit h in
theorem norm_eq_lem_342 (h2 : ‖(2 : K)‖ = 1 / 2) {c : K} (hc : c ^ 16 = 2) (m : ℕ) (q : ℝ) (hq : q = m / 16) :
    convex_measure_le_lem_54 q = ‖c ^ m‖ := by
  have e : ‖c‖ = (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 16 ≠ 0)).1 ?_
    rw [← norm_pow, hc, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [norm_pow, e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), convex_measure_le_lem_54, hq]; congr 1; ring

theorem ad {f g : F} {r : ℝ} (a : nu_2 K t f ≤ r) (b : nu_2 K t g ≤ r) : nu_2 K t (f + g) ≤ r := (combinatorics_graph_le_lem_2460 f g).trans (max_le a b)
theorem core_arithmetic_le_lem_4580 {f g : F} {r : ℝ} (a : nu_2 K t f < r) (b : nu_2 K t g < r) : nu_2 K t (f + g) < r :=
  (combinatorics_graph_le_lem_2460 f g).trans_lt (max_lt a b)
theorem artin_galois_le_lem_2234 {f g : F} {r : ℝ} (a : nu_2 K t f ≤ r) (b : nu_2 K t g ≤ r) : nu_2 K t (f - g) ≤ r := by
  rw [sub_eq_add_neg]; exact ad a (by rwa [core_arithmetic_eq_lem_12408])
theorem core_arithmetic_le_lem_3120 {f g : F} {r : ℝ} (a : nu_2 K t f < r) (b : nu_2 K t g < r) : nu_2 K t (f - g) < r := by
  rw [sub_eq_add_neg]; exact core_arithmetic_le_lem_4580 a (by rwa [core_arithmetic_eq_lem_12408])
theorem artin_galois_le_lem_818 {f g : F} {r s : ℝ} (a : nu_2 K t f ≤ r) (b : nu_2 K t g ≤ s) : nu_2 K t (f * g) ≤ r * s :=
  (val_mem_lem_20 f g).trans (mul_le_mul a b (matrix_linear_le_of_matrix_lem_44 _) ((matrix_linear_le_of_matrix_lem_44 _).trans a))
theorem tensorPower {f : F} {r : ℝ} (a : nu_2 K t f ≤ r) (n : ℕ) : nu_2 K t (f ^ n) ≤ r ^ n := by
  rw [core_arithmetic_eq_lem_1714]; exact pow_le_pow_left₀ (matrix_linear_le_of_matrix_lem_44 _) a n

variable (K t)
def coreArithmeticDef_1030 : Subring F where
  carrier := {g | nu_2 K t g ≤ 1}
  mul_mem' a b := by simpa using artin_galois_le_lem_818 a b
  one_mem' := abs_exists_lem_386.le
  add_mem' a b := ad a b
  zero_mem' := convex_measure_mem_lem_26.le.trans zero_le_one
  neg_mem' a := (core_arithmetic_eq_lem_12408 _).le.trans a
def CombinatoricsGraphNs80 (r : ℝ) (hr : 0 < r) : Ideal (coreArithmeticDef_1030 K t) where
  carrier := {g | nu_2 K t g < r}
  add_mem' a b := core_arithmetic_le_lem_4580 a b
  zero_mem' := convex_measure_mem_lem_26.le.trans_lt hr
  smul_mem' c x a := lt_of_le_of_lt (by simpa using artin_galois_le_lem_818 c.2 (le_refl (nu_2 K t (x : F)))) a
variable {K t}
theorem core_arithmetic_iff_lem_608 {r : ℝ} {hr : 0 < r} {g : coreArithmeticDef_1030 K t} : g ∈ CombinatoricsGraphNs80 K t r hr ↔ nu_2 K t g < r := Iff.rfl

omit h
theorem CoreArithmeticNs912.c (c : K) : ι c ∈ CoreArithmeticNs912 K t 0 := fun u hu => by
  rcases eq_or_ne (u (ι c)) 0 with e | e
  · simp [e]
  · have a := hu.1 (ι c); have b := hu.2 c
    obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
    rw [← hx] at a b ⊢
    simp [matrixLinearDef_900, IsPolynomialRingsIffPred48] at a b
    have : x = 1 := by
      apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
    simp [this]
theorem CoreArithmeticNs912.mono {g : F} {j k : ℕ} (a : g ∈ CoreArithmeticNs912 K t j) (e : j ≤ k) : g ∈ CoreArithmeticNs912 K t k :=
  fun u hu => (a u hu).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem CoreArithmeticNs912.coeff_abs_eq_zero_lem : t ∈ CoreArithmeticNs912 K t 1 := fun u _ => by simp
theorem CoreArithmeticNs912.mvpoly_poly_eq_lem : (1 : F) ∈ CoreArithmeticNs912 K t 0 := fun u _ => by simp
theorem CoreArithmeticNs912.mul {f g : F} {j k : ℕ} (a : f ∈ CoreArithmeticNs912 K t j) (b : g ∈ CoreArithmeticNs912 K t k) : f * g ∈ CoreArithmeticNs912 K t (j + k) :=
  fun u hu => by rw [map_mul, pow_add]; exact mul_le_mul' (a u hu) (b u hu)
theorem CoreArithmeticNs912.pow {f : F} {j : ℕ} (a : f ∈ CoreArithmeticNs912 K t j) (n : ℕ) : f ^ n ∈ CoreArithmeticNs912 K t (j * n) :=
  fun u hu => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a u hu) n
theorem CoreArithmeticNs912.add {f g : F} {j k : ℕ} (a : f ∈ CoreArithmeticNs912 K t j) (b : g ∈ CoreArithmeticNs912 K t k) : f + g ∈ CoreArithmeticNs912 K t (max j k) :=
  fun u hu => u.map_add_le (CoreArithmeticNs912.mono a (le_max_left _ _) u hu) (CoreArithmeticNs912.mono b (le_max_right _ _) u hu)
theorem CoreArithmeticNs912.core_arithmetic_prop_lem_12 {f g : F} {j k : ℕ} (a : f ∈ CoreArithmeticNs912 K t j) (b : g ∈ CoreArithmeticNs912 K t k) : f - g ∈ CoreArithmeticNs912 K t (max j k) :=
  fun u hu => u.map_sub_le (CoreArithmeticNs912.mono a (le_max_left _ _) u hu) (CoreArithmeticNs912.mono b (le_max_right _ _) u hu)
theorem CoreArithmeticNs912.mvpoly_poly_eq_lem_14 {f : F} {j : ℕ} (a : f ∈ CoreArithmeticNs912 K t j) : -f ∈ CoreArithmeticNs912 K t j := fun u hu => by simpa using a u hu
theorem CoreArithmeticNs912.core_arithmetic_eq_lem_300 {f : F} {j : ℕ} (a : f ∈ CoreArithmeticNs912 K t j) (c : K) : f / ι c ∈ CoreArithmeticNs912 K t j := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact CoreArithmeticNs912.mul a (CoreArithmeticNs912.c _)
theorem CoreArithmeticNs912.polynomial_rings_eq_of_mvpoly_poly_lem_4 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ CoreArithmeticNs912 K t 0 := by
  simpa [map_ofNat] using CoreArithmeticNs912.c (t := t) (OfNat.ofNat n : K)

macro "tac_step_26" : tactic => `(tactic| ((with_reducible apply CoreArithmeticNs912.mono); (focus (repeat' with_reducible first | assumption | exact CoreArithmeticNs912.coeff_abs_eq_zero_lem | exact CoreArithmeticNs912.c _ | exact CoreArithmeticNs912.mvpoly_poly_eq_lem | apply CoreArithmeticNs912.add | apply CoreArithmeticNs912.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs912.mvpoly_poly_eq_lem_14 | apply CoreArithmeticNs912.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs912.mul | apply CoreArithmeticNs912.pow | exact CoreArithmeticNs912.polynomial_rings_eq_of_mvpoly_poly_lem_4 _)); decide))

example (s : F) (c : K) (hs : s ∈ CoreArithmeticNs912 K t 1) : ι c ^ 2 * s * t ^ 2 + 3 * (s - 1) / ι c ∈ CoreArithmeticNs912 K t 3 := by tac_step_26

end Arithmetic2.ArtinGaloisNs780
