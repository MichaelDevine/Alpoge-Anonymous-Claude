import Proofs.Scheme.SchemeValuationDerivation

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

class aux_sym_10736 (t : F) : Prop where
  ex : ∀ g, ∃ c : K, (∀ w ∈ AuxNs417 K t, w g ≤ w (ι c)) ∧ ∃ w ∈ AuxNs417 K t, w g = w (ι c)

variable {K} in
theorem Frame.aux_sym_8914 {D : Derivation K F F} {t : F} (Φ : Frame D t) : aux_sym_10736 K t := ⟨fun g => by
  haveI := Φ.finite
  haveI : Nonempty Φ.V := ⟨Φ.root⟩
  choose c hc using fun x => (Φ.S x).scale g
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖c x‖
  refine ⟨c x, fun w hw => ?_, _, Φ.aux_sym_3533 x, hc x⟩
  obtain ⟨y, hy⟩ := Φ.aux_sym_1139 w hw
  exact (hy _ _).1 ((hc y).le.trans (((Φ.aux_sym_3533 y).1 _ _).2 (hx y)))⟩

variable (t : F) [h : aux_sym_10736 K t]
def aux_sym_344 (g : F) : ℝ := ‖(h.ex g).choose‖
variable {K t}
theorem aux_sym_1051 (g : F) : ∃ c : K, aux_sym_344 K t g = ‖c‖ := ⟨_, rfl⟩
theorem aux_le_lem_6822 (g : F) : 0 ≤ aux_sym_344 K t g := norm_nonneg _
theorem aux_lem_14459 {g : F} {c : K} : aux_sym_344 K t g ≤ ‖c‖ ↔ ∀ w ∈ AuxNs417 K t, w g ≤ w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  exact ⟨fun a v aux_sym_6589 => (h1 v aux_sym_6589).trans ((aux_sym_6589.1 _ _).2 a), fun a => (hw.1 _ _).1 (e ▸ a w hw)⟩
theorem norm_iff_lem_32 {g : F} {c : K} : aux_sym_344 K t g < ‖c‖ ↔ ∀ w ∈ AuxNs417 K t, w g < w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  refine ⟨fun a v aux_sym_6589 => (h1 v aux_sym_6589).trans_lt (lt_of_not_ge fun b => a.not_ge ((aux_sym_6589.1 _ _).1 b)), fun a => ?_⟩
  exact lt_of_not_ge fun b => (a w hw).not_ge (e ▸ (hw.1 _ _).2 b)
theorem aux_iff_lem_1973 {g : F} : aux_sym_344 K t g ≤ 1 ↔ ∀ w ∈ AuxNs417 K t, w g ≤ 1 := by simpa using aux_lem_14459 (g := g) (c := (1 : K))
theorem aux_iff_lem_1286 {g : F} : aux_sym_344 K t g < 1 ↔ ∀ w ∈ AuxNs417 K t, w g < 1 := by simpa using norm_iff_lem_32 (g := g) (c := (1 : K))
theorem aux_eq_lem_7830 (c : K) : aux_sym_344 K t (ι c) = ‖c‖ := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  exact le_antisymm (aux_lem_14459.2 fun _ _ => le_rfl) (le_of_not_gt fun a => (norm_iff_lem_32.1 a w hw).false)
theorem aux_lem_1131 : aux_sym_344 K t 0 = 0 := by simpa using aux_eq_lem_7830 (t := t) (0 : K)
theorem aux_eq_lem_11652 : aux_sym_344 K t 1 = 1 := by simpa using aux_eq_lem_7830 (t := t) (1 : K)
theorem norm_eq_lem_145 : aux_sym_344 K t 2 = ‖(2 : K)‖ := by simpa [map_ofNat] using aux_eq_lem_7830 (t := t) (2 : K)
theorem aux_eq_zero_lem_688 {g : F} (e : aux_sym_344 K t g ≤ 0) : g = 0 := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  simpa using aux_lem_14459 (c := (0 : K)).1 (by simpa using e) w hw
theorem aux_eq_lem_8006 (g : F) : aux_sym_344 K t (-g) = aux_sym_344 K t g := by
  obtain ⟨c, e⟩ := aux_sym_1051 (K := K) (t := t) g
  obtain ⟨c', e'⟩ := aux_sym_1051 (K := K) (t := t) (-g)
  exact le_antisymm (e ▸ aux_lem_14459.2 fun w hw => by simpa using aux_lem_14459.1 e.le w hw)
    (e' ▸ aux_lem_14459.2 fun w hw => by simpa using aux_lem_14459.1 e'.le w hw)
theorem aux_lem_26485 (f g : F) : aux_sym_344 K t (f + g) ≤ max (aux_sym_344 K t f) (aux_sym_344 K t g) := by
  obtain ⟨c, e⟩ : ∃ c : K, max (aux_sym_344 K t f) (aux_sym_344 K t g) = ‖c‖ := by
    rcases max_choice (aux_sym_344 K t f) (aux_sym_344 K t g) with a | a <;> rw [a] <;> exact aux_sym_1051 _
  rw [e]
  exact aux_lem_14459.2 fun w hw => w.map_add_le (aux_lem_14459.1 (e ▸ le_max_left _ _) w hw) (aux_lem_14459.1 (e ▸ le_max_right _ _) w hw)
theorem aux_lem_7907 (f g : F) : aux_sym_344 K t (f * g) ≤ aux_sym_344 K t f * aux_sym_344 K t g := by
  obtain ⟨c, e⟩ := aux_sym_1051 (K := K) (t := t) f
  obtain ⟨c', e'⟩ := aux_sym_1051 (K := K) (t := t) g
  rw [e, e', ← norm_mul]
  exact aux_lem_14459.2 fun w hw => by
    rw [map_mul, map_mul, map_mul]; exact mul_le_mul' (aux_lem_14459.1 e.le w hw) (aux_lem_14459.1 e'.le w hw)
theorem aux_eq_lem_1220 (f : F) (n : ℕ) : aux_sym_344 K t (f ^ n) = aux_sym_344 K t f ^ n := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex f).choose_spec
  show _ = ‖_‖ ^ n
  rw [← norm_pow]
  refine le_antisymm (aux_lem_14459.2 fun v aux_sym_6589 => ?_) (le_of_not_gt fun a => ?_)
  · rw [map_pow, map_pow, map_pow]; exact pow_le_pow_left' (h1 v aux_sym_6589) n
  · have := norm_iff_lem_32.1 a w hw
    rw [map_pow, map_pow, map_pow, ← e] at this; exact this.false
theorem aux_eq_lem_8588 (c : K) (g : F) : aux_sym_344 K t (ι c * g) = ‖c‖ * aux_sym_344 K t g := by
  refine le_antisymm (by simpa [aux_eq_lem_7830] using aux_lem_7907 (K := K) (t := t) (ι c) g) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using aux_le_lem_6822 _
  · have := aux_lem_7907 (K := K) (t := t) (ι c⁻¹) (ι c * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, aux_eq_lem_7830, norm_inv] at this
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
theorem aux_eq_lem_6719 (c : K) (g : F) : aux_sym_344 K t (g / ι c) = aux_sym_344 K t g / ‖c‖ := by
  rw [div_eq_inv_mul, ← map_inv₀, aux_eq_lem_8588, norm_inv, div_eq_inv_mul]
theorem aux_le_lem_8088 : aux_sym_344 K t t ≤ 1 := aux_iff_lem_1973.2 fun w hw => by
  have := hw.2 Polynomial.X
  simp at this; exact this.le
theorem aux_lem_12193 {g : F} {r : ℝ} (a : aux_sym_344 K t g ≤ r) : Le K t g r := fun w hw _ hc => aux_lem_14459.1 (a.trans hc) w hw
theorem aux_lem_13007 {g : F} {r : ℝ} (a : aux_sym_344 K t g < r) : AuxStruct24 K t g r := ⟨_, a, aux_lem_12193 le_rfl⟩
theorem Le.aux_sym_344 {g : F} {c : K} (a : Le K t g ‖c‖) : aux_sym_344 K t g ≤ ‖c‖ := aux_lem_14459.2 fun w hw => a w hw c le_rfl
theorem Le.aux_sym_8363 {g : F} (a : Le K t g 1) : AuxNs1900.aux_sym_344 K t g ≤ 1 := by simpa using Le.aux_sym_344 (c := (1 : K)) (by simpa using a)

omit h in
theorem aux_lem_33421 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {x : ℝ} (hx : x < 1) : ∃ u : K, x ≤ ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero n0)
  have e : ‖u‖ ^ n = 1 / 2 := by rw [← norm_pow, hu, h2]
  exact ⟨u, (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ hn)).le,
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [e]; norm_num)⟩
theorem Le.aux_sym_3087 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (a : Le K t g r) :
    AuxNs1900.aux_sym_344 K t g ≤ max r 0 := by
  by_contra b
  obtain ⟨c, e⟩ := aux_sym_1051 (K := K) (t := t) g
  rw [e, not_le, max_lt_iff] at b
  obtain ⟨u, u1, aux_sym_8753⟩ := aux_lem_33421 h2 ((div_lt_one b.2).2 b.1)
  have := aux_lem_14459.2 fun w hw => a w hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ b.2).1 u1)
  rw [e, norm_mul] at this; nlinarith [b.2]
theorem AuxStruct24.aux_sym_344 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (hr : 0 < r) (a : AuxStruct24 K t g r) :
    AuxNs1900.aux_sym_344 K t g < r := by
  obtain ⟨r', h1, h3⟩ := a
  exact (h3.aux_sym_3087 h2).trans_lt (max_lt h1 hr)
omit h in
theorem norm_eq_lem_104 (h2 : ‖(2 : K)‖ = 1 / 2) {c : K} (hc : c ^ 16 = 2) (m : ℕ) (q : ℝ) (hq : q = m / 16) :
    aux_sym_326 q = ‖c ^ m‖ := by
  have e : ‖c‖ = (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 16 ≠ 0)).1 ?_
    rw [← norm_pow, hc, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [norm_pow, e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), aux_sym_326, hq]; congr 1; ring

theorem ad {f g : F} {r : ℝ} (a : aux_sym_344 K t f ≤ r) (b : aux_sym_344 K t g ≤ r) : aux_sym_344 K t (f + g) ≤ r := (aux_lem_26485 f g).trans (max_le a b)
theorem aux_sym_7403 {f g : F} {r : ℝ} (a : aux_sym_344 K t f < r) (b : aux_sym_344 K t g < r) : aux_sym_344 K t (f + g) < r :=
  (aux_lem_26485 f g).trans_lt (max_lt a b)
theorem aux_sym_6682 {f g : F} {r : ℝ} (a : aux_sym_344 K t f ≤ r) (b : aux_sym_344 K t g ≤ r) : aux_sym_344 K t (f - g) ≤ r := by
  rw [sub_eq_add_neg]; exact ad a (by rwa [aux_eq_lem_8006])
theorem aux_sym_5164 {f g : F} {r : ℝ} (a : aux_sym_344 K t f < r) (b : aux_sym_344 K t g < r) : aux_sym_344 K t (f - g) < r := by
  rw [sub_eq_add_neg]; exact aux_sym_7403 a (by rwa [aux_eq_lem_8006])
theorem aux_sym_2765 {f g : F} {r s : ℝ} (a : aux_sym_344 K t f ≤ r) (b : aux_sym_344 K t g ≤ s) : aux_sym_344 K t (f * g) ≤ r * s :=
  (aux_lem_7907 f g).trans (mul_le_mul a b (aux_le_lem_6822 _) ((aux_le_lem_6822 _).trans a))
theorem aux_sym_9569 {f : F} {r : ℝ} (a : aux_sym_344 K t f ≤ r) (n : ℕ) : aux_sym_344 K t (f ^ n) ≤ r ^ n := by
  rw [aux_eq_lem_1220]; exact pow_le_pow_left₀ (aux_le_lem_6822 _) a n

variable (K t)
def aux_sym_3833 : Subring F where
  carrier := {g | aux_sym_344 K t g ≤ 1}
  mul_mem' a b := by simpa using aux_sym_2765 a b
  one_mem' := aux_eq_lem_11652.le
  add_mem' a b := ad a b
  zero_mem' := aux_lem_1131.le.trans zero_le_one
  neg_mem' a := (aux_eq_lem_8006 _).le.trans a
def aux_sym_733 (r : ℝ) (hr : 0 < r) : Ideal (aux_sym_3833 K t) where
  carrier := {g | aux_sym_344 K t g < r}
  add_mem' a b := aux_sym_7403 a b
  zero_mem' := aux_lem_1131.le.trans_lt hr
  smul_mem' c x a := lt_of_le_of_lt (by simpa using aux_sym_2765 c.2 (le_refl (aux_sym_344 K t (x : F)))) a
variable {K t}
theorem aux_iff_lem_1193 {r : ℝ} {hr : 0 < r} {g : aux_sym_3833 K t} : g ∈ aux_sym_733 K t r hr ↔ aux_sym_344 K t g < r := Iff.rfl

omit h
theorem AuxNs1678.c (c : K) : ι c ∈ AuxNs1678 K t 0 := fun u hu => by
  rcases eq_or_ne (u (ι c)) 0 with e | e
  · simp [e]
  · have a := hu.1 (ι c); have b := hu.2 c
    obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
    rw [← hx] at a b ⊢
    simp [aux_sym_6360, aux_sym_9748] at a b
    have : x = 1 := by
      apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
    simp [this]
theorem AuxNs1678.mono {g : F} {j k : ℕ} (a : g ∈ AuxNs1678 K t j) (e : j ≤ k) : g ∈ AuxNs1678 K t k :=
  fun u hu => (a u hu).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem AuxNs1678.aux_decl_268 : t ∈ AuxNs1678 K t 1 := fun u _ => by simp
theorem AuxNs1678.aux_sym_62 : (1 : F) ∈ AuxNs1678 K t 0 := fun u _ => by simp
theorem AuxNs1678.mul {f g : F} {j k : ℕ} (a : f ∈ AuxNs1678 K t j) (b : g ∈ AuxNs1678 K t k) : f * g ∈ AuxNs1678 K t (j + k) :=
  fun u hu => by rw [map_mul, pow_add]; exact mul_le_mul' (a u hu) (b u hu)
theorem AuxNs1678.pow {f : F} {j : ℕ} (a : f ∈ AuxNs1678 K t j) (n : ℕ) : f ^ n ∈ AuxNs1678 K t (j * n) :=
  fun u hu => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a u hu) n
theorem AuxNs1678.add {f g : F} {j k : ℕ} (a : f ∈ AuxNs1678 K t j) (b : g ∈ AuxNs1678 K t k) : f + g ∈ AuxNs1678 K t (max j k) :=
  fun u hu => u.map_add_le (AuxNs1678.mono a (le_max_left _ _) u hu) (AuxNs1678.mono b (le_max_right _ _) u hu)
theorem AuxNs1678.aux_sym_60 {f g : F} {j k : ℕ} (a : f ∈ AuxNs1678 K t j) (b : g ∈ AuxNs1678 K t k) : f - g ∈ AuxNs1678 K t (max j k) :=
  fun u hu => u.map_sub_le (AuxNs1678.mono a (le_max_left _ _) u hu) (AuxNs1678.mono b (le_max_right _ _) u hu)
theorem AuxNs1678.aux_sym_191 {f : F} {j : ℕ} (a : f ∈ AuxNs1678 K t j) : -f ∈ AuxNs1678 K t j := fun u hu => by simpa using a u hu
theorem AuxNs1678.aux_decl_448 {f : F} {j : ℕ} (a : f ∈ AuxNs1678 K t j) (c : K) : f / ι c ∈ AuxNs1678 K t j := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact AuxNs1678.mul a (AuxNs1678.c _)
theorem AuxNs1678.aux_sym_121 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ AuxNs1678 K t 0 := by
  simpa [map_ofNat] using AuxNs1678.c (t := t) (OfNat.ofNat n : K)

macro "w672876" : tactic => `(tactic| ((with_reducible apply AuxNs1678.mono); (focus (repeat' with_reducible first | assumption | exact AuxNs1678.aux_decl_268 | exact AuxNs1678.c _ | exact AuxNs1678.aux_sym_62 | apply AuxNs1678.add | apply AuxNs1678.aux_sym_60 | apply AuxNs1678.aux_sym_191 | apply AuxNs1678.aux_decl_448 | apply AuxNs1678.mul | apply AuxNs1678.pow | exact AuxNs1678.aux_sym_121 _)); decide))

example (s : F) (c : K) (hs : s ∈ AuxNs1678 K t 1) : ι c ^ 2 * s * t ^ 2 + 3 * (s - 1) / ι c ∈ AuxNs1678 K t 3 := by aux_sym_7617

end aux_sym_5167.AuxNs1900
