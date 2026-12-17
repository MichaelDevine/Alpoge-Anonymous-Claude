import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace aux_sym_1494

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem eq_of_valuation_lem_60 {u : Valuation F Γ} (hu : aux_sym_9762 K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem aux_sym_9898 [CharZero K] {u : Valuation F Γ} (hu : aux_sym_9762 K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact eq_of_valuation_lem_60 hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem alg_hom_eq_lem_414 (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem aux_eq_lem_16583 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem aux_eq_lem_2823 (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem aux_lem_3213 (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem aux_eq_lem_13602 (hF : aux_decl_37 D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [aux_lem_3213] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have aux_sym_7858 : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * aux_sym_7858
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem aux_lem_10353 [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem aux_le_lem_3251 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def aux_decl_26 (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem alg_hom_eq_zero_lem_23 [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := aux_lem_10353 (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, alg_hom_eq_lem_414, alg_hom_eq_lem_414, alg_hom_eq_lem_414, aux_eq_lem_16583, aux_eq_lem_16583, aux_eq_lem_16583] at h1
  have h_step_21241 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_step_21241
  linear_combination h1

theorem eq_of_alg_hom_lem_97 [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    aux_decl_26 D γ x y z = aux_decl_26 D α y z x := by
  have e1 := alg_hom_eq_zero_lem_23 D h
  unfold aux_decl_26
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem alg_hom_eq_zero_lem_24 {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem aux_eq_lem_14023 (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    aux_decl_26 D g (h * x) (h * y) (h * z) = aux_decl_26 D g x y z / h ^ 5 := by
  unfold aux_decl_26
  rw [aux_lem_3213, aux_lem_3213]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem aux_lem_32949 {u : Valuation F Γ} (hu : aux_sym_9762 K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (aux_decl_26 D g x y 1) ≤ 1 := by
  unfold aux_decl_26
  rw [one_pow, mul_one, map_div₀, eq_of_valuation_lem_60 hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem le_of_valuation_lem_122 {u : Valuation F Γ} (hu : aux_sym_9762 K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (aux_decl_26 D γ x y z * x ^ 5) ≤ 1 ∧ u (aux_decl_26 D γ x y z * y ^ 5) ≤ 1 ∧
      u (aux_decl_26 D γ x y z * z ^ 5) ≤ 1 := by
  have h_step_43379 : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := aux_le_lem_3251 h_step_43379 (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := aux_le_lem_3251 h_step_43379 (by rw [← map_mul]; exact hyz)
  have aux_sym_2 : aux_decl_26 D γ (z * x') (z * y') z = aux_decl_26 D γ x' y' 1 / z ^ 5 := by
    rw [← aux_eq_lem_14023 D γ hz, mul_one]
  have hp := aux_lem_32949 D hu hreg hγ hx1 hy1
  have aux_sym_6595 : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_2, aux_sym_6595, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [aux_sym_2, aux_sym_6595, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [aux_sym_2, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem le_of_valuation_alg_hom_lem_7 [CharZero K] {u : Valuation F Γ} (hu : aux_sym_9762 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (aux_decl_26 D γ x y z * x ^ 5) ≤ 1 ∧ u (aux_decl_26 D γ x y z * y ^ 5) ≤ 1 ∧
      u (aux_decl_26 D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := eq_of_alg_hom_lem_97 D hα hγ hx hz h
  have c2 := eq_of_alg_hom_lem_97 D hβ hα hy hx (alg_hom_eq_zero_lem_24 h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact le_of_valuation_lem_122 D hu hreg hγ hz hxz hyz
    · have := le_of_valuation_lem_122 D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := le_of_valuation_lem_122 D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := le_of_valuation_lem_122 D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem aux_sym_162 [CharZero K] (hF : aux_decl_37 D) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := aux_lem_10353 (K := K) (F := F)
  have key : aux_decl_26 D γ x y z = 0 := by
    by_contra aux_sym_8036
    obtain ⟨aux_sym_5336, aux_sym_6640⟩ := hF.const (aux_decl_26 D γ x y z * x ^ 5)
      (fun u hu => (le_of_valuation_alg_hom_lem_7 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨aux_sym_5555, aux_sym_969⟩ := hF.const (aux_decl_26 D γ x y z * y ^ 5)
      (fun u hu => (le_of_valuation_alg_hom_lem_7 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F aux_sym_5336 * y ^ 5 = algebraMap K F aux_sym_5555 * x ^ 5 := by
      rw [← aux_sym_6640, ← aux_sym_969]; ring
    have e' := congrArg D e
    rw [alg_hom_eq_lem_414, alg_hom_eq_lem_414, aux_eq_lem_2823, aux_eq_lem_2823] at e'
    have hk : algebraMap K F aux_sym_5336 ≠ 0 := by
      rw [← aux_sym_6640]; exact mul_ne_zero aux_sym_8036 (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F aux_sym_5336 * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact aux_sym_8036 (by unfold aux_decl_26; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → aux_decl_26 D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold aux_decl_26 at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← eq_of_alg_hom_lem_97 D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem aux_sym_216 [CharZero K] (hF : aux_decl_37 D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (aux_sym_7039 : aux_sym_68 D a i j = 0) :
    ∀ p q, aux_sym_68 D a p q = 0 := by
  unfold aux_sym_68 at aux_sym_7039
  obtain ⟨r, hr⟩ := aux_eq_lem_13602 D hF (hc i).2 (sub_eq_zero.1 aux_sym_7039)
  have aux_sym_8036 : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := aux_sym_162 D hF aux_sym_8036 (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := aux_sym_162 D hF (hc l).1 aux_sym_8036 (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have aux_sym_3246 : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, alg_hom_eq_lem_414]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold aux_sym_68
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * aux_sym_3246 q - a q * aux_sym_3246 p
  simpa [(hc i).2] using h5

theorem eq_zero_of_sum_lem_10 [CharZero K] (hF : aux_decl_37 D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (aux_sym_7039 : aux_sym_68 D a i j = 0) :
    ∀ p q, aux_sym_68 D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at aux_sym_7039 hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact aux_sym_216 D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) aux_sym_7039
    | exact aux_sym_216 D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) aux_sym_7039
    | exact aux_sym_216 D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) aux_sym_7039
    | exact aux_sym_216 D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) aux_sym_7039
    | exact aux_sym_216 D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) aux_sym_7039
    | exact aux_sym_216 D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) aux_sym_7039

def aux_decl_357 (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def aux_decl_182 (t : F) : F := t * D t

def aux_decl_330 (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def aux_sym_8639 (x y z : F) : F :=
  x ^ 2 * (aux_decl_182 D y * aux_decl_330 D z - aux_decl_182 D z * aux_decl_330 D y) - y ^ 2 * (aux_decl_182 D x * aux_decl_330 D z - aux_decl_182 D z * aux_decl_330 D x) +
    z ^ 2 * (aux_decl_182 D x * aux_decl_330 D y - aux_decl_182 D y * aux_decl_330 D x)

theorem aux_eq_lem_11930 (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem alg_hom_eq_lem_73 (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [alg_hom_eq_lem_414, aux_eq_lem_16583, map_mul, map_ofNat]; ring

theorem alg_hom_lem_63 (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [alg_hom_eq_lem_414, aux_lem_3213, aux_eq_lem_11930]

theorem alg_hom_lem_175 (aux_sym_822 aux_sym_1371 aux_sym_7755 : K) (x y z : F) :
    aux_decl_357 D (algebraMap K F aux_sym_822 * x ^ 8) (algebraMap K F aux_sym_1371 * y ^ 8) (algebraMap K F aux_sym_7755 * z ^ 8) =
      64 * algebraMap K F (aux_sym_822 * aux_sym_1371 * aux_sym_7755) * (x * y * z) ^ 6 * aux_sym_8639 D x y z := by
  unfold aux_decl_357 aux_sym_8639 aux_decl_182 aux_decl_330
  rw [alg_hom_eq_lem_73, alg_hom_eq_lem_73, alg_hom_eq_lem_73, alg_hom_lem_63, alg_hom_lem_63, alg_hom_lem_63]
  simp only [map_mul, map_ofNat]
  ring

theorem aux_eq_lem_13507 (x0 x1 aux_sym_9368 aux_sym_9616 : F) (h : x0 + x1 + aux_sym_9368 + aux_sym_9616 = 0) :
    aux_decl_357 D x0 x1 aux_sym_9616 = -aux_decl_357 D x0 x1 aux_sym_9368 ∧ aux_decl_357 D x0 aux_sym_9368 aux_sym_9616 = aux_decl_357 D x0 x1 aux_sym_9368 ∧
      aux_decl_357 D x1 aux_sym_9368 aux_sym_9616 = -aux_decl_357 D x0 x1 aux_sym_9368 := by
  rw [show aux_sym_9616 = -(x0 + x1 + aux_sym_9368) by linear_combination h]
  unfold aux_decl_357
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem aux_eq_lem_4790 (h x y z : F) : aux_sym_8639 D (h * x) (h * y) (h * z) = h ^ 6 * aux_sym_8639 D x y z := by
  unfold aux_sym_8639 aux_decl_182 aux_decl_330
  simp only [aux_lem_3213, map_add]
  ring

theorem aux_lem_9119 (x y z : F) : aux_sym_8639 D x y z =
    x ^ 2 * (aux_decl_182 D y * aux_decl_330 D z) + -(x ^ 2 * (aux_decl_182 D z * aux_decl_330 D y)) + -(y ^ 2 * (aux_decl_182 D x * aux_decl_330 D z)) +
      y ^ 2 * (aux_decl_182 D z * aux_decl_330 D x) + z ^ 2 * (aux_decl_182 D x * aux_decl_330 D y) + -(z ^ 2 * (aux_decl_182 D y * aux_decl_330 D x)) := by
  unfold aux_sym_8639; ring

theorem aux_le_lem_5461 (u : Valuation F Γ) {M : Γ} (t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625 : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u aux_sym_9222 ≤ M) (h4 : u aux_sym_8421 ≤ M) (h5 : u aux_sym_9739 ≤ M) (aux_sym_10106 : u aux_sym_7625 ≤ M) :
    u (t1 + -t2 + -aux_sym_9222 + aux_sym_8421 + aux_sym_9739 + -aux_sym_7625) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u aux_sym_9222, ← Valuation.map_neg u aux_sym_7625] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) aux_sym_10106

theorem lt_of_valuation_lem_137 (u : Valuation F Γ) {M : Γ} (t1 t2 aux_sym_9222 aux_sym_8421 aux_sym_9739 aux_sym_7625 : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u aux_sym_9222 < M) (h4 : u aux_sym_8421 < M) (h5 : u aux_sym_9739 < M) (aux_sym_10106 : u aux_sym_7625 < M) :
    u (t1 + -t2 + -aux_sym_9222 + aux_sym_8421 + aux_sym_9739 + -aux_sym_7625) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u aux_sym_9222, ← Valuation.map_neg u aux_sym_7625] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) aux_sym_10106

theorem aux_sym_5917 [CharZero K] {u : Valuation F Γ} (hu : aux_sym_9762 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (aux_decl_182 D q * aux_decl_330 D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (aux_decl_330 D r) ≤ 1 := by
    unfold aux_decl_330
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := aux_sym_9898 hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold aux_decl_182
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (aux_decl_330 D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem le_of_valuation_lem_473 [CharZero K] {u : Valuation F Γ} (hu : aux_sym_9762 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (aux_sym_10106 : u z * (u y * u (D y)) ≤ M) : u (aux_sym_8639 D x y z) ≤ M := by
  rw [aux_lem_9119]
  exact aux_le_lem_5461 u _ _ _ _ _ _ ((aux_sym_5917 D hu hreg hx hz).trans h1)
    ((aux_sym_5917 D hu hreg hx hy).trans h2) ((aux_sym_5917 D hu hreg hy hz).trans h3)
    ((aux_sym_5917 D hu hreg hy hx).trans h4) ((aux_sym_5917 D hu hreg hz hy).trans h5)
    ((aux_sym_5917 D hu hreg hz hx).trans aux_sym_10106)

theorem lt_of_valuation_lem_113 [CharZero K] {u : Valuation F Γ} (hu : aux_sym_9762 K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (aux_sym_10106 : u z * (u y * u (D y)) < M) : u (aux_sym_8639 D x y z) < M := by
  rw [aux_lem_9119]
  exact lt_of_valuation_lem_137 u _ _ _ _ _ _ ((aux_sym_5917 D hu hreg hx hz).trans_lt h1)
    ((aux_sym_5917 D hu hreg hx hy).trans_lt h2) ((aux_sym_5917 D hu hreg hy hz).trans_lt h3)
    ((aux_sym_5917 D hu hreg hy hx).trans_lt h4) ((aux_sym_5917 D hu hreg hz hy).trans_lt h5)
    ((aux_sym_5917 D hu hreg hz hx).trans_lt aux_sym_10106)

theorem aux_lt_lem_1302 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem aux_lt_lem_321 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact aux_lt_lem_1302 hb ha

theorem aux_eq_lem_9710 (h x y z : F) : aux_decl_357 D (h * x) (h * y) (h * z) = h ^ 3 * aux_decl_357 D x y z := by
  unfold aux_decl_357
  simp only [aux_lem_3213, map_add]
  ring

theorem aux_sym_242 (hF : aux_decl_37 D) {x y z : F} (hx : x ≠ 0) (hw : aux_decl_357 D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have aux_sym_5223 : y = x * v1 := by simp only [v1]; field_simp
  have aux_sym_3994 : z = x * v2 := by simp only [v2]; field_simp
  have aux_sym_5848 : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := aux_eq_lem_9710 D x 1 v1 v2
    rw [mul_one, ← aux_sym_5223, ← aux_sym_3994, hw] at this
    unfold aux_decl_357 at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [aux_sym_5223, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [aux_lem_3213] at e2
      have aux_sym_7858 : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + aux_sym_5848 - D (D v1) * aux_sym_7858
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, alg_hom_eq_lem_414, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [aux_sym_3994, aux_sym_5223, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  aux_decl_357 D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem alg_hom_lem_157 (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    aux_decl_357 D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * aux_sym_8639 D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [alg_hom_lem_175]
  have := aux_eq_lem_4790 D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem ne_of_valuation_sum_lem_2 [CharZero K] {u : Valuation F Γ} (hu : aux_sym_9762 K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (aux_sym_8639 D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_eq_lem_13507 D _ _ _ _ hsum
  have aux_sym_1515 : ∀ x y z : Fin 4, (aux_decl_357 D (U c a x) (U c a y) (U c a z) =
      aux_decl_357 D (U c a 0) (U c a 1) (U c a 2) ∨ aux_decl_357 D (U c a x) (U c a y) (U c a z) =
      -aux_decl_357 D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (aux_sym_8639 D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have h_step_504 : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := aux_sym_9898 hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact eq_of_valuation_lem_60 hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := alg_hom_lem_157 D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, h_step_504, one_mul]
    · rw [show aux_decl_357 D (U c a 0) (U c a 1) (U c a 2) = -aux_decl_357 D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, h_step_504, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, aux_sym_1515 1 2 3 (Or.inr aux_sym_9490) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, aux_sym_1515 0 2 3 (Or.inl aux_sym_2416) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, aux_sym_1515 0 1 3 (Or.inr aux_sym_3055) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, aux_sym_1515 0 1 2 (Or.inl rfl) (by ring)⟩

theorem aux_sym_113 : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem eq_zero_of_alg_hom_lem_8 [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : aux_sym_68 D a i j = 0 := by
  have := aux_lem_10353 (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [alg_hom_eq_lem_73, alg_hom_eq_lem_414, alg_hom_eq_lem_73] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * aux_sym_68 D a i j = 0 := by
    unfold aux_sym_68; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem le_of_valuation_lem_476 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  aux_le_lem_3251 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem lt_of_valuation_lem_140 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end aux_sym_1494

theorem aux_sym_1494 : AuxNs1902 := by
  intro K F _ _ _ _ D c a hF hca hsum hoff h_step_13865
  have h_step_3739 : ∑ i, aux_sym_1494.U c a i = 0 := hsum
  have h_step_31600 : ∀ i j, i ≠ j → aux_sym_1494.U c a i + aux_sym_1494.U c a j ≠ 0 := hoff
  have aux_sym_7039 : ∀ i j, i ≠ j → aux_sym_68 D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := h_step_13865
    exact hpq (aux_sym_1494.eq_zero_of_sum_lem_10 D hF c a hca h_step_31600 h_step_3739 hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have h_step_45608 : ∀ u, aux_sym_9762 K u → u (aux_sym_1494.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, aux_sym_6589⟩ := aux_sym_1494.ne_of_valuation_sum_lem_2 D hu c a hca h_step_3739 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => aux_sym_1494.le_of_valuation_lem_476 (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [aux_sym_6589]
    exact aux_sym_1494.le_of_valuation_lem_473 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ h_step_45608
  have h_step_41509 : aux_sym_1494.G D c a ≠ 0 := by
    intro h0
    have hw : aux_sym_1494.aux_decl_357 D (aux_sym_1494.U c a 0) (aux_sym_1494.U c a 1)
        (aux_sym_1494.U c a 2) = 0 := by
      unfold aux_sym_1494.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have h_step_23455 : aux_sym_1494.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases aux_sym_1494.aux_sym_242 D hF h_step_23455 hw with ⟨l, hl⟩ | ⟨k, m, aux_sym_9143⟩
    · exact aux_sym_7039 0 1 (by decide) (aux_sym_1494.eq_zero_of_alg_hom_lem_8 D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at aux_sym_9143
        exact aux_sym_7039 1 2 (by decide) (aux_sym_1494.eq_zero_of_alg_hom_lem_8 D c a (hca 2).1 (hca 2).2 aux_sym_9143)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at aux_sym_9143
        exact aux_sym_7039 0 2 (by decide) (aux_sym_1494.eq_zero_of_alg_hom_lem_8 D c a (hca 2).1 (hca 2).2 aux_sym_9143)
      obtain ⟨t, -⟩ := aux_sym_1494.aux_sym_162 D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold aux_sym_1494.U at aux_sym_9143; simp only [map_mul, map_neg]; linear_combination -aux_sym_9143)
      exact aux_sym_7039 0 1 (by decide) (by unfold aux_sym_68; rw [t, sub_self])
  have h_step_18868 : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact h_step_41509 hκ
  have hu1 : ∀ u, aux_sym_9762 K u → u (aux_sym_1494.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact aux_sym_1494.eq_of_valuation_lem_60 hu h_step_18868
  refine ⟨aux_sym_7039, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : aux_sym_4 u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have aux_sym_6739 : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩, aux_sym_6589⟩ := aux_sym_1494.ne_of_valuation_sum_lem_2 D hu c a hca h_step_3739 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => aux_sym_1494.le_of_valuation_lem_476 (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact aux_sym_1494.lt_of_valuation_lem_140 (hca m).2 hi.1
      · exact aux_sym_1494.lt_of_valuation_lem_140 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact aux_sym_1494.aux_lt_lem_1302 (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact aux_sym_1494.aux_lt_lem_321 (hb p)
          (aux_sym_1494.aux_lt_lem_1302 (hs q hq) (hr _ (hb q)))
    have h_step_13577 : u (aux_sym_1494.aux_sym_8639 D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases aux_sym_1494.aux_sym_113 x y z m i j h1 h2 h3 h4 h5 aux_sym_10106 hij aux_sym_6739 hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact aux_sym_1494.lt_of_valuation_lem_113 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact aux_sym_1494.lt_of_valuation_lem_113 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact aux_sym_1494.lt_of_valuation_lem_113 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← aux_sym_6589, hu1 u hu] at h_step_13577
    exact lt_irrefl _ h_step_13577
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, aux_sym_6589⟩ := aux_sym_1494.ne_of_valuation_sum_lem_2 D hu c a hca h_step_3739 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => aux_sym_1494.le_of_valuation_lem_476 (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      aux_sym_1494.aux_lt_lem_321 (hb p) (aux_sym_1494.aux_lt_lem_321 (hb q) (hD _ (hb q)))
    have h_step_13577 := aux_sym_1494.lt_of_valuation_lem_113 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← aux_sym_6589, hu1 u hu] at h_step_13577
    exact lt_irrefl _ h_step_13577

end aux_sym_5167.aux_sym_4461
