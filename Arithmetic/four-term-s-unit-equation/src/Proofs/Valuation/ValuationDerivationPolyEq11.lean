import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs6144

section

theorem aux_eq_lem_1154 (γ : Γ) (h : γ ≠ 0) (h0 : aux_sym_6360 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0:ℝ), -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [aux_sym_6360, aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h0 ⊢
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext <;> simp [h0]

theorem aux_eq_lem_11043 (γ : Γ) (n : ℕ) : aux_sym_9748 (γ ^ n) = n * aux_sym_9748 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · rcases n with _ | n
    · simp only [pow_zero, aux_sym_9748]
      split_ifs with h
      · simp
      · exact rfl
    · simp [aux_sym_9748]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_pow]
  simp only [aux_sym_9748, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_pow]
  simp

theorem aux_eq_lem_12166 (γ : Γ) (h : γ ≠ 0) (h0 : aux_sym_6360 γ = 0) (h1 : aux_sym_9748 γ = 1) (n : ℤ) :
    γ ^ n = ((Multiplicative.ofAdd (toLex ((0:ℝ), -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [aux_eq_lem_1154 γ h h0, h1, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 1
  change toLex (n • ((0:ℝ), (-1:ℤ))) = _
  simp
  rfl

variable {F : Type} [Field F] {v : Valuation F Γ} {t : F}

theorem aux_ne_zero_lem_134 (ht : aux_sym_9748 (v t) = 1) : v t ≠ 0 := by
  intro h; rw [h] at ht; simp [aux_sym_9748] at ht

theorem aux_eq_lem_4084 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1) (n : ℤ) : aux_sym_9748 (v t ^ n) = n := by
  rw [aux_eq_lem_12166 _ (aux_ne_zero_lem_134 ht) (aux_sym_6589 t) ht n]
  simp [aux_sym_9748]

theorem aux_lt_lem_1099 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1) : v t < 1 := by
  have := aux_eq_lem_12166 _ (aux_ne_zero_lem_134 ht) (aux_sym_6589 t) ht 1
  rw [zpow_one] at this
  rw [this, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  change toLex ((0:ℝ), (-1:ℤ)) < toLex (0, 0)
  rw [Prod.Lex.toLex_lt_toLex]
  right; exact ⟨rfl, by norm_num⟩

theorem aux_lem_611 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1) {g : F} (hg : g ≠ 0) :
    v g = v t ^ aux_sym_9748 (v g) := by
  rw [aux_eq_lem_12166 _ (aux_ne_zero_lem_134 ht) (aux_sym_6589 t) ht, ← aux_eq_lem_1154 _ ((map_ne_zero v).mpr hg) (aux_sym_6589 g)]

theorem aux_sym_85 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1) {g : F} (hg : g ≠ 0) (n : ℤ) :
    v g ≤ v t ^ n ↔ n ≤ aux_sym_9748 (v g) := by
  rw [aux_lem_611 aux_sym_6589 ht hg, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.mpr (aux_ne_zero_lem_134 ht))
      (aux_lt_lem_1099 aux_sym_6589 ht),
    ← aux_lem_611 aux_sym_6589 ht hg]

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ} {t : F}

structure aux_sym_6649 (D : Derivation K F F) (δ q : F → F) (v : Valuation F Γ) (t : F) : Prop where
  aux_sym_5533 : ∀ g, aux_sym_6360 (v g) = 0
  ht : aux_sym_9748 (v t) = 1
  hD : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → 0 ≤ aux_sym_9748 (v (D g))) ∧ -1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  hq : ∀ g, v (q g) ≤ v g ^ 2
  two : v 2 = 1

section
variable (ht : aux_sym_9748 (v t) = 1) (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0)
include ht aux_sym_6589

theorem aux_sym_2756 {x y : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) :
    v (x * y) ≤ v t ^ (a + b) := by
  rw [map_mul, zpow_add₀ (aux_ne_zero_lem_134 ht)]; exact mul_le_mul' hx hy

theorem aux_sym_2567 {x : F} {a b : ℤ} (hx : v x ≤ v t ^ a) (hb : b ≤ a) : v x ≤ v t ^ b :=
  hx.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (aux_ne_zero_lem_134 ht)) (aux_lt_lem_1099 aux_sym_6589 ht).le hb)

theorem aux_sym_10261 {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x + y) ≤ v t ^ c :=
  v.map_add_le (aux_sym_2567 ht aux_sym_6589 hx ha) (aux_sym_2567 ht aux_sym_6589 hy hb)

theorem aux_sym_151 {x y : F} {a b c : ℤ} (hx : v x ≤ v t ^ a) (hy : v y ≤ v t ^ b) (ha : c ≤ a)
    (hb : c ≤ b) :
    v (x - y) ≤ v t ^ c :=
  v.map_sub_le (aux_sym_2567 ht aux_sym_6589 hx ha) (aux_sym_2567 ht aux_sym_6589 hy hb)

theorem aux_decl_29 {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) (n : ℕ) : v (x ^ n) ≤ v t ^ (n * a) := by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast]
  exact pow_le_pow_left₀ zero_le hx n

theorem aux_le_lem_9048 {g : F} (hg : g ≠ 0) : v g ≤ v t ^ aux_sym_9748 (v g) := le_of_eq (aux_lem_611 aux_sym_6589 ht hg)

theorem aux_le_lem_553 {g : F} (hg : g ≠ 0) : v g⁻¹ ≤ v t ^ (-aux_sym_9748 (v g)) := by
  rw [map_inv₀, aux_lem_611 aux_sym_6589 ht hg, zpow_neg, aux_eq_lem_4084 aux_sym_6589 ht]

end

variable {D : Derivation K F F} {δ q : F → F}

theorem aux_sym_10597 (e : aux_sym_6649 D δ q v t) {x : F} {a : ℤ} (hx : v x ≤ v t ^ a) : v (x / 2) ≤ v t ^ a := by
  rw [map_div₀, e.two, div_one]; exact hx

theorem aux_sym_4334 (e : aux_sym_6649 D δ q v t) (g : F) : v (δ g / g) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr hg))).mpr (e.hδ g)

theorem aux_sym_9084 (e : aux_sym_6649 D δ q v t) (g : F) : v (q g / g ^ 2) ≤ v t ^ (0 : ℤ) := by
  rw [zpow_zero, map_div₀]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr (pow_ne_zero 2 hg)))).mpr
    (by rw [map_pow]; exact e.hq g)

theorem aux_sym_9787 (e : aux_sym_6649 D δ q v t) {g : F} (hg : g ≠ 0) (n : ℤ) (hn : 1 ≤ n ∨ (0 ≤ n ∧ aux_sym_9748 (v g) = 0)) :
    v (aux_sym_165 D g) ≤ v t ^ (-n) := by
  unfold aux_sym_165
  by_cases h_step_5815 : D g = 0
  · simp [h_step_5815]
  have h12 := e.hD g h_step_5815
  rw [map_div₀, aux_lem_611 e.aux_sym_5533 e.ht h_step_5815, aux_lem_611 e.aux_sym_5533 e.ht hg, ← zpow_sub₀ (aux_ne_zero_lem_134 e.ht)]
  apply zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.mpr (aux_ne_zero_lem_134 e.ht)) (aux_lt_lem_1099 e.aux_sym_5533 e.ht).le
  rcases hn with hn | ⟨hn, h0⟩
  · omega
  · have := h12.1 (by omega); omega

theorem aux_le_lem_1829 (e : aux_sym_6649 D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (aux_sym_165 D g) ≤ v t ^ (-n)) (h2 : v (aux_sym_165 D h) ≤ v t ^ (-n)) : v (aux_sym_4775 D δ g h) ≤ v t ^
        (-n) := by
  have : aux_sym_4775 D δ g h = (δ g / g * aux_sym_165 D h - δ h / h * aux_sym_165 D g) / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165; field_simp
  rw [this]
  refine aux_sym_10597 e (aux_sym_151 e.ht e.aux_sym_5533 (aux_sym_2756 e.ht e.aux_sym_5533 (aux_sym_4334 e g) h2) (aux_sym_2756 e.ht e.aux_sym_5533
      (aux_sym_4334 e h) h1) ?_ ?_) <;> omega

theorem aux_sym_5157 (e : aux_sym_6649 D δ q v t) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {n : ℤ}
    (h1 : v (aux_sym_165 D g) ≤ v t ^ (-n)) (h2 : v (aux_sym_165 D h) ≤ v t ^ (-n)) :
    v (aux_sym_198 D δ q g h) ≤ v t ^ (-n + -n) := by
  have hj := aux_le_lem_1829 e hg hh h1 h2
  unfold aux_sym_198
  have ht := e.ht; have aux_sym_6589 := e.aux_sym_5533
  refine aux_sym_10261 (c := -n + -n) ht aux_sym_6589 (aux_sym_10261 (c := -n + -n) ht aux_sym_6589 (aux_sym_10261 (c := -n + -n) ht aux_sym_6589 (aux_decl_29 ht aux_sym_6589 hj 2)
    (aux_sym_2756 ht aux_sym_6589 (aux_sym_9084 e g) (aux_decl_29 ht aux_sym_6589 h2 2)) ?_ ?_) (aux_sym_2756 ht aux_sym_6589 (aux_sym_9084 e h) (aux_decl_29 ht aux_sym_6589 h1 2)) ?_ ?_)
    (aux_sym_2756 ht aux_sym_6589 h1 h2) ?_ ?_ <;> push_cast <;> omega

end

section

variable {F : Type} [Field F]

theorem aux_lem_31755 {L : List F} {x : F} (hx : x ∈ L) {N : ℕ} (n : ℤ) (hn : |n| ≤ N) :
    x ^ n ∈ auxDef_1897 N L := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then n else 0, fun j => ?_, ?_⟩
  · show |(if j = i then n else 0)| ≤ _
    split_ifs <;> simp [hn]
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem aux_lem_19466 {L : List F} (e : Fin L.length → ℤ) (h : ∏ i, L.get i ^ e i ≠ 0)
    (i : Fin L.length)
    (hi : L.get i = 0) : e i = 0 := by
  by_contra he
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_zpow _ he))

theorem aux_lem_6056 {L : List F} {a b : ℕ} {g h : F} (hg : g ∈ auxDef_1897 a L) (hh : h ∈ auxDef_1897 b L)
    (aux_sym_6713 : g ≠ 0)
    (h0 : h ≠ 0) : g * h ∈ auxDef_1897 (a + b) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', aux_sym_7719, rfl⟩ := hh
  refine ⟨e + e', fun i => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (aux_sym_7719 i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases eq_or_ne (L.get i) 0 with hi | hi
    · simp [aux_lem_19466 e aux_sym_6713 i hi, aux_lem_19466 e' h0 i hi]
    · simp only [Pi.add_apply]; rw [zpow_add₀ hi]

theorem aux_lem_196 {L : List F} {a b : ℕ} (hab : a ≤ b) {g : F}
    (hg : g ∈ auxDef_1897 a L) : g ∈ auxDef_1897 b L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), rfl⟩

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}

theorem aux_mem_lem_1332 {x : F} (hx : x ∈ L) : x ∈ auxDef_1897 400 L := by
  have := aux_lem_31755 hx (N := 400) 1 (by norm_num)
  rwa [zpow_one] at this

theorem aux_eq_lem_12649 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_9748 (v (x / y)) = aux_sym_9748 (v x) - aux_sym_9748 (v y) := by
  rw [map_div₀, aux_lem_611 aux_sym_6589 ht hx, aux_lem_611 aux_sym_6589 ht hy, ← zpow_sub₀ (aux_ne_zero_lem_134 ht)]
  simp only [aux_eq_lem_4084 aux_sym_6589 ht]

theorem aux_lem_12023 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1)
    (hT : ∀ g ∈ auxDef_1897 400 L, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (x0 : x ≠ 0) (aux_sym_3129 : y ≠ 0) (hxy : w x ≤ w y) :
    aux_sym_9748 (v y) ≤ aux_sym_9748 (v x) := by
  have hm : x * y ^ (-1 : ℤ) ∈ auxDef_1897 400 L := by
    have := aux_lem_6056 (aux_lem_31755 hx (N := 1) 1 (by norm_num)) (aux_lem_31755 hy (N := 1) (-1)
        (by norm_num))
      (zpow_ne_zero _ x0) (zpow_ne_zero _ aux_sym_3129)
    rw [zpow_one] at this
    exact aux_lem_196 (by norm_num) this
  have hw : w (x * y ^ (-1 : ℤ)) ≤ 1 := by
    rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr aux_sym_3129))).mpr hxy
  have hv1 := (hT _ hm).2 hw
  rw [map_mul, map_zpow₀, zpow_neg_one, ← div_eq_mul_inv,
    div_le_one₀ (zero_lt_iff.mpr ((map_ne_zero v).mpr aux_sym_3129))] at hv1
  rwa [aux_lem_611 aux_sym_6589 ht aux_sym_3129, aux_sym_85 aux_sym_6589 ht x0] at hv1

theorem aux_lem_30529 (hT : ∀ g ∈ auxDef_1897 400 L, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hxy : w x = w y) : aux_sym_9748 (v x) = aux_sym_9748 (v y) := by
  rw [← (hT x (aux_mem_lem_1332 hx)).1, ← (hT y (aux_mem_lem_1332 hy)).1, hxy]

theorem aux_lem_23909 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1)
    (hT : ∀ g ∈ auxDef_1897 400 L, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1))
    {X : F} (hX : X ∈ auxDef_1897 400 L) (aux_sym_2679 : X ≠ 0) {N : ℤ} (hN : v X ≤ v t ^ N) : N ≤ aux_sym_9748 (w X) := by
  rw [(hT X hX).1]; exact (aux_sym_85 aux_sym_6589 ht aux_sym_2679 N).mp hN

theorem aux_mem_lem_1804 (u : Fin 4 → F) (hu : ∀ i, u i ∈ L) (u0 : ∀ i, u i ≠ 0) {M : F} (hM : M ∈ L)
    (M0 : M ≠ 0)
    (k : ℕ) (hk : k ≤ 8) :
    u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) * u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-(k : ℤ))
      ∈ auxDef_1897 400 L := by
  have s := fun i (n : ℤ) => aux_lem_31755 (hu i) (N := n.natAbs) n (by simp)
  have z := fun i (n : ℤ) => zpow_ne_zero n (u0 i)
  have h := aux_lem_6056 (aux_lem_6056 (aux_lem_6056 (aux_lem_6056 (aux_lem_6056 (s 0 2) (s 1 2) (z 0 2) (z 1 2))
      (s 2 2)
    (by simp [u0]) (z 2 2)) (s 3 2) (by simp [u0]) (z 3 2))
    (aux_lem_31755 hM (N := 7) 7 (by norm_num)) (by simp [u0]) (zpow_ne_zero _ M0)) (s 0 (-(k : ℤ)))
    (by simp [u0, M0]) (z 0 _)
  exact aux_lem_196 (by simp; omega) h

theorem aux_lem_6379 (m : Fin 4 → ℤ) (h1 : 7 ∣ m 1 - m 0) (h2 : 7 ∣ m 2 - m 0) (h3 : 7 ∣ m 3 - m 0) :
    ∀ i j, 7 ∣ m i - m j := by
  have h : ∀ i, 7 ∣ m i - m 0 := by
    intro i; fin_cases i
    · simp
    · exact h1
    · exact h2
    · exact h3
  intro i j
  have := dvd_sub (h i) (h j)
  rwa [sub_sub_sub_cancel_right] at this

theorem aux_le_lem_5753 (m : Fin 4 → ℤ) (h : ∃ j, ∀ i, m i = m j ∨ m j + 7 ≤ m i) :
    ∃ aux_sym_6281, (m 0 = aux_sym_6281 ∨ aux_sym_6281 + 7 ≤ m 0) ∧ (m 1 = aux_sym_6281 ∨ aux_sym_6281 + 7 ≤ m 1) ∧ (m 2 = aux_sym_6281 ∨ aux_sym_6281 + 7 ≤ m 2) ∧
      (m 3 = aux_sym_6281 ∨ aux_sym_6281 + 7 ≤ m 3) ∧ (m 0 = aux_sym_6281 ∨ m 1 = aux_sym_6281 ∨ m 2 = aux_sym_6281 ∨ m 3 = aux_sym_6281) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨m j, hj 0, hj 1, hj 2, hj 3, ?_⟩
  fin_cases j <;> simp

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem aux_eq_lem_16035 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (ht : aux_sym_9748 (v t) = 1) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_9748 (v (-x / y)) = aux_sym_9748 (v x) - aux_sym_9748 (v y) := by
  rw [neg_div, Valuation.map_neg, aux_eq_lem_12649 aux_sym_6589 ht hx hy]

theorem aux_le_lem_2248 (e : aux_sym_6649 D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (aux_sym_165 D (x / y)) ≤ v t ^ (-(if aux_sym_9748 (v x) = aux_sym_9748 (v y) then 0 else 1 : ℤ)) := by
  apply aux_sym_9787 e (div_ne_zero hx hy)
  split_ifs with h
  · right; rw [aux_eq_lem_12649 e.aux_sym_5533 e.ht hx hy]; omega
  · left; rfl

theorem aux_le_lem_7382 (e : aux_sym_6649 D δ q v t) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (aux_sym_165 D (-x / y)) ≤ v t ^ (-(if aux_sym_9748 (v x) = aux_sym_9748 (v y) then 0 else 1 : ℤ)) := by
  have : aux_sym_165 D (-x / y) = aux_sym_165 D (x / y) := by
    unfold aux_sym_165; rw [neg_div, map_neg, neg_div_neg_eq]
  rw [this]; exact aux_le_lem_2248 e hx hy

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem prod_eq_zero_lem_3 (e : aux_sym_6649 D δ q v t) (hT : ∀ g ∈ auxDef_1897 400 L, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L) (hM : aux_sym_260 D δ q u ∈ L)
    (hmax : w (u 0) = aux_sym_4 w u)
    (h_step_31185 : ∃ j, ∀ i, aux_sym_9748 (v (u i)) = aux_sym_9748 (v (u j)) ∨ aux_sym_9748 (v (u j)) + 7 ≤ aux_sym_9748 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ aux_sym_9748 (w ((∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0)) ∧
    (aux_sym_9748 (w ((∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ aux_sym_9748 (v (u i)) - aux_sym_9748 (v (u j))) := by
  have aux_sym_6589 := e.aux_sym_5533; have ht := e.ht
  have aux_sym_7333 : aux_sym_260 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * aux_sym_260 D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * aux_sym_260 D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (aux_sym_260 D δ q u / u 0) ^ 7 / u 0 ∈ auxDef_1897 400 L := by
    rw [h1]; exact aux_mem_lem_1804 u hL aux_sym_8036 hM aux_sym_7333 8 (by norm_num)
  have aux_sym_2099 : ∀ j, aux_sym_9748 (v (u 0)) ≤ aux_sym_9748 (v (u j)) := fun j =>
    aux_lem_12023 aux_sym_6589 ht hT (hL j) (hL 0) (aux_sym_8036 j) (aux_sym_8036 0)
      (hmax ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨aux_sym_6281, a0, a1, a2, a3, aux_sym_1895⟩ := aux_le_lem_5753 (fun i => aux_sym_9748 (v (u i))) h_step_31185
  have m1 := aux_sym_2099 1; have aux_sym_1112 := aux_sym_2099 2; have aux_sym_9946 := aux_sym_2099 3
  set n : ℤ := if aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) ∧ aux_sym_9748 (v (u 2)) = aux_sym_9748 (v (u 3)) then 0 else 1 with hn
  have hn' : (n = 0 ∧ aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) ∧ aux_sym_9748 (v (u 2)) = aux_sym_9748 (v (u 3))) ∨ n = 1 := by
    rw [hn]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (aux_sym_260 D δ q u) ≤ v t ^ (-n + -n) := by
    unfold aux_sym_260
    refine aux_sym_5157 e (div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 1)) (aux_sym_8036 3))
      (div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 2)) (aux_sym_8036 3))
      (aux_sym_2567 ht aux_sym_6589 (aux_le_lem_7382 e (aux_sym_8036 1) (aux_sym_8036 3)) ?_) (aux_sym_2567 ht aux_sym_6589 (aux_le_lem_7382 e (aux_sym_8036 2) (aux_sym_8036 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have hb := aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 0)) 2)
    (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 1)) 2)) (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 2)) 2))
    (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 3)) 2)) (aux_decl_29 ht aux_sym_6589 hf 7)) (aux_decl_29 ht aux_sym_6589 (aux_le_lem_553 ht aux_sym_6589 (aux_sym_8036 0)) 8)
  rw [← h2] at hb
  have hfin := aux_lem_23909 aux_sym_6589 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => aux_lem_6379 (fun i => aux_sym_9748 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem prod_eq_zero_lem_2 (e : aux_sym_6649 D δ q v t) (hT : ∀ g ∈ auxDef_1897 400 L, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (hL : ∀ i, u i ∈ L)
    (hM : u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2 ∈ L)
    (h_step_10577 : w (u 2) = aux_sym_4 w u) (h_step_4718 : w (u 3) = aux_sym_4 w u)
    (h_step_31185 : ∃ j, ∀ i, aux_sym_9748 (v (u i)) = aux_sym_9748 (v (u j)) ∨ aux_sym_9748 (v (u j)) + 7 ≤ aux_sym_9748 (v (u i)))
    (hX : (∏ i, u i) ^ 2 *
      (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D
          (u 1 / u 3) * aux_sym_9676 D u / u 2) ^ 7 / u 0 ≠ 0) :
    0 ≤ aux_sym_9748 (w ((∏ i, u i) ^ 2 *
      (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D
          (u 1 / u 3) * aux_sym_9676 D u / u 2) ^ 7 / u 0)) ∧
    (aux_sym_9748 (w ((∏ i, u i) ^ 2 *
      (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D
          (u 1 / u 3) * aux_sym_9676 D u / u 2) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ aux_sym_9748 (v (u i)) - aux_sym_9748 (v (u j))) := by
  have aux_sym_6589 := e.aux_sym_5533; have ht := e.ht
  set M := u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + aux_sym_165 D
      (u 1 / u 3) * aux_sym_9676 D u / u 2 with h_step_20107
  have aux_sym_7333 : M ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * M ^ (7 : ℤ) * u 0 ^ (-((1 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * M ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * M ^ 7 * (u 0)⁻¹ ^ 1 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * M ^ 7 / u 0 ∈ auxDef_1897 400 L := by
    rw [h1]; exact aux_mem_lem_1804 u hL aux_sym_8036 hM aux_sym_7333 1 (by norm_num)
  have aux_sym_2099 : ∀ j, aux_sym_9748 (v (u 2)) ≤ aux_sym_9748 (v (u j)) := fun j =>
    aux_lem_12023 aux_sym_6589 ht hT (hL j) (hL 2) (aux_sym_8036 j) (aux_sym_8036 2)
      (h_step_10577 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  have h_step_48220 : ∀ j, aux_sym_9748 (v (u 3)) ≤ aux_sym_9748 (v (u j)) := fun j =>
    aux_lem_12023 aux_sym_6589 ht hT (hL j) (hL 3) (aux_sym_8036 j) (aux_sym_8036 3)
      (h_step_4718 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j))
  obtain ⟨aux_sym_6281, a0, a1, a2, a3, aux_sym_1895⟩ := aux_le_lem_5753 (fun i => aux_sym_9748 (v (u i))) h_step_31185
  have m0 := aux_sym_2099 0; have m1 := aux_sym_2099 1; have aux_sym_9946 := aux_sym_2099 3; have aux_sym_1112 := h_step_48220 2
  have h_step_12413 : aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) = aux_sym_198 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp [aux_sym_260, Equiv.swap_apply_of_ne_of_ne]
  set n1 : ℤ := if aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) ∧ aux_sym_9748 (v (u 0)) = aux_sym_9748 (v (u 3)) then 0 else 1 with hn1
  have h_step_14462 : (n1 = 0 ∧ aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) ∧ aux_sym_9748 (v (u 0)) = aux_sym_9748 (v (u 3))) ∨ n1 = 1 := by
    rw [hn1]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set aux_sym_6544 : ℤ := if aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) then 0 else 1 with hn2
  have h_step_23607 : (aux_sym_6544 = 0 ∧ aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3))) ∨ aux_sym_6544 = 1 := by
    rw [hn2]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set aux_sym_1186 : ℤ := if aux_sym_9748 (v (u 0)) = aux_sym_9748 (v (u 1)) then 0 else 1 with hn3
  have h_step_38487 : (aux_sym_1186 = 0 ∧ aux_sym_9748 (v (u 0)) = aux_sym_9748 (v (u 1))) ∨ aux_sym_1186 = 1 := by
    rw [hn3]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have hf : v (aux_sym_260 D δ q (u ∘ Equiv.swap 0 2)) ≤ v t ^ (-n1 + -n1) := by
    rw [h_step_12413]
    refine aux_sym_5157 e (div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 1)) (aux_sym_8036 3))
      (div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 0)) (aux_sym_8036 3))
      (aux_sym_2567 ht aux_sym_6589 (aux_le_lem_7382 e (aux_sym_8036 1) (aux_sym_8036 3)) ?_) (aux_sym_2567 ht aux_sym_6589 (aux_le_lem_7382 e (aux_sym_8036 0) (aux_sym_8036 3)) ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
  have aux_sym_9572 : v (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ≤
      v t ^ (aux_sym_9748 (v (u 0)) + (-n1 + -n1) + 2 * -aux_sym_9748 (v (u 2))) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 0)) hf) (aux_decl_29 ht aux_sym_6589 (aux_le_lem_553 ht aux_sym_6589 (aux_sym_8036 2)) 2)
  have aux_sym_2022 : v (aux_sym_9676 D u) ≤ v t ^ (-aux_sym_1186) := by
    unfold aux_sym_9676
    refine aux_sym_10261 ht aux_sym_6589 (aux_le_lem_2248 e (aux_sym_8036 0) (aux_sym_8036 1)) (aux_le_lem_2248 e (aux_sym_8036 2) (aux_sym_8036 3)) le_rfl ?_
    split_ifs <;> omega
  have aux_sym_10464 : v (aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) ≤ v t ^ (-aux_sym_6544 + -aux_sym_1186 + -aux_sym_9748 (v (u 2))) := by
    rw [div_eq_mul_inv]
    exact aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_le_lem_2248 e (aux_sym_8036 1) (aux_sym_8036 3)) aux_sym_2022) (aux_le_lem_553 ht aux_sym_6589 (aux_sym_8036 2))
  have hE := aux_sym_10261 ht aux_sym_6589 aux_sym_9572 aux_sym_10464 (min_le_left _ _) (min_le_right _ _)
  rw [← h_step_20107] at hE
  have hb := aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 0)) 2)
    (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 1)) 2)) (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 2)) 2))
    (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 3)) 2)) (aux_decl_29 ht aux_sym_6589 hE 7)) (aux_decl_29 ht aux_sym_6589 (aux_le_lem_553 ht aux_sym_6589 (aux_sym_8036 0)) 1)
  rw [← h2] at hb
  have hfin := aux_lem_23909 aux_sym_6589 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => aux_lem_6379 (fun i => aux_sym_9748 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

section

variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ} {t : F} {L : List F}
  {D : Derivation K F F} {δ q : F → F}

theorem prod_eq_zero_of_sum_lem (e : aux_sym_6649 D δ q v t) (hT : ∀ g ∈ auxDef_1897 400 L, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧
    (w g ≤ 1 → v g ≤ 1))
    (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (hsum : ∑ i, u i = 0) (aux_sym_3145 : u 0 + u 1 ≠ 0)
        (hL : ∀ i, u i ∈ L)
    (h_step_27259 : u 0 + u 1 ∈ L) (hM : aux_sym_1012 D δ q u ∈ L) (hN : aux_sym_7087 D w u)
    (h_step_31185 : ∃ j, ∀ i, aux_sym_9748 (v (u i)) = aux_sym_9748 (v (u j)) ∨ aux_sym_9748 (v (u j)) + 7 ≤ aux_sym_9748 (v (u i)))
    (hX : (∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0 ≠ 0) :
    0 ≤ aux_sym_9748 (w ((∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0)) ∧
    (aux_sym_9748 (w ((∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0)) = 0 →
      ∀ i j, 7 ∣ aux_sym_9748 (v (u i)) - aux_sym_9748 (v (u j))) := by
  have aux_sym_6589 := e.aux_sym_5533; have ht := e.ht
  obtain ⟨-, hn1, hn3⟩ := hN
  have aux_sym_7333 : aux_sym_1012 D δ q u ≠ 0 := by
    intro h; apply hX; simp [h]
  have h1 : (∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0 = u 0 ^ (2 : ℤ) * u 1 ^ (2 : ℤ) *
      u 2 ^ (2 : ℤ) * u 3 ^ (2 : ℤ) * aux_sym_1012 D δ q u ^ (7 : ℤ) * u 0 ^ (-((8 : ℕ) : ℤ)) := by
    rw [Fin.prod_univ_four, zpow_neg, zpow_natCast]; simp only [zpow_ofNat]; field_simp
  have h2 : (∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0 =
      u 0 ^ 2 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * aux_sym_1012 D δ q u ^ 7 * (u 0)⁻¹ ^ 8 := by
    rw [Fin.prod_univ_four]; field_simp
  have hXm : (∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0 ∈ auxDef_1897 400 L := by
    rw [h1]; exact aux_mem_lem_1804 u hL aux_sym_8036 hM aux_sym_7333 8 (by norm_num)
  obtain ⟨aux_sym_6281, a0, a1, a2, a3, aux_sym_1895⟩ := aux_le_lem_5753 (fun i => aux_sym_9748 (v (u i))) h_step_31185
  rw [Fin.sum_univ_four] at hsum
  have hw01 : w (u 0) = w (u 1) := by
    have := w.map_sub_eq_of_lt_right hn1
    rwa [add_sub_cancel_right] at this
  have h_step_45294 : w (u 2) = w (u 3) := by
    have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have : w (u 2 + u 3) < w (u 3) := by rw [h23, Valuation.map_neg]; exact hn3
    have := w.map_sub_eq_of_lt_right this
    rwa [add_sub_cancel_right] at this
  have h_step_39727 := aux_lem_30529 hT (hL 0) (hL 1) hw01
  have h_step_23490 := aux_lem_30529 hT (hL 2) (hL 3) h_step_45294
  have s1 := aux_lem_12023 aux_sym_6589 ht hT h_step_27259 (hL 1) aux_sym_3145 (aux_sym_8036 1) hn1.le
  have aux_sym_7098 := aux_lem_12023 aux_sym_6589 ht hT h_step_27259 (hL 3) aux_sym_3145 (aux_sym_8036 3) hn3.le
  set s := aux_sym_9748 (v (u 0 + u 1))
  set aux_sym_6170 : ℤ := if aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) then 0 else 1 with h_step_25206
  have h_step_21269 : (aux_sym_6170 = 0 ∧ aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3))) ∨ aux_sym_6170 = 1 := by
    rw [h_step_25206]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  set nb : ℤ := if s = aux_sym_9748 (v (u 3)) then 0 else 1 with hnb
  set h_step_46425 : ℤ := if aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) ∧ s = aux_sym_9748 (v (u 3)) then 0 else 1 with h_step_27243
  have h_step_1937 : (h_step_46425 = 0 ∧ aux_sym_9748 (v (u 1)) = aux_sym_9748 (v (u 3)) ∧ s = aux_sym_9748 (v (u 3))) ∨ h_step_46425 = 1 := by
    rw [h_step_27243]; split_ifs with h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr rfl
  have aux_sym_989 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero aux_sym_3145 (aux_sym_8036 3)
  have h_step_23455 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 1)) (aux_sym_8036 3)
  have hvb : v ((u 0 + u 1) / u 3) ≤ v t ^ (s - aux_sym_9748 (v (u 3))) := by
    have := aux_le_lem_9048 ht aux_sym_6589 aux_sym_989; rwa [aux_eq_lem_12649 aux_sym_6589 ht aux_sym_3145 (aux_sym_8036 3)] at this
  have h_step_10684 : v (aux_sym_165 D (-u 1 / u 3)) ≤ v t ^ (-aux_sym_6170) := aux_le_lem_7382 e (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_31561 : v (aux_sym_165 D ((u 0 + u 1) / u 3)) ≤ v t ^ (-nb) := aux_le_lem_2248 e aux_sym_3145 (aux_sym_8036 3)
  have hf : v (aux_sym_198 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ v t ^ (-h_step_46425 + -h_step_46425) := by
    refine aux_sym_5157 e h_step_23455 aux_sym_989 (aux_sym_2567 ht aux_sym_6589 h_step_10684 ?_) (aux_sym_2567 ht aux_sym_6589 h_step_31561 ?_)
    · simp only [h_step_27243, h_step_25206]; split_ifs <;> omega
    · simp only [h_step_27243, hnb]; split_ifs <;> omega
  have hnum := aux_sym_10261 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_decl_29 ht aux_sym_6589 hvb 2) hf)
    (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 hvb h_step_10684) (aux_sym_151 ht aux_sym_6589 h_step_31561 h_step_10684 (c := -h_step_46425)
             (by simp only [h_step_27243, hnb]; split_ifs <;> omega)
      (by simp only [h_step_27243, h_step_25206]; split_ifs <;> omega))) (min_le_left _ _) (min_le_right _ _)
  have h1b : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [eq_div_iff (aux_sym_8036 3), add_mul, div_mul_cancel₀ _ (aux_sym_8036 3)]; linear_combination hsum
  have h_step_26628 : v (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [h1b, aux_lem_611 aux_sym_6589 ht (div_ne_zero (neg_ne_zero.mpr (aux_sym_8036 2)) (aux_sym_8036 3)),
      aux_eq_lem_16035 aux_sym_6589 ht (aux_sym_8036 2) (aux_sym_8036 3), h_step_23490, sub_self, zpow_zero]
  have hA : v (aux_sym_1012 D δ q u) ≤ v t ^ (min (2 * (s - aux_sym_9748 (v (u 3))) + (-h_step_46425 + -h_step_46425))
      (s - aux_sym_9748 (v (u 3)) + -aux_sym_6170 + -h_step_46425)) := by
    unfold aux_sym_1012
    simp only
    rw [map_div₀, map_pow, h_step_26628, one_pow, div_one]
    push_cast at hnum
    exact hnum
  have hb := aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_sym_2756 ht aux_sym_6589 (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 0)) 2)
    (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 1)) 2)) (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 2)) 2))
    (aux_decl_29 ht aux_sym_6589 (aux_le_lem_9048 ht aux_sym_6589 (aux_sym_8036 3)) 2)) (aux_decl_29 ht aux_sym_6589 hA 7)) (aux_decl_29 ht aux_sym_6589 (aux_le_lem_553 ht aux_sym_6589 (aux_sym_8036 0)) 8)
  rw [← h2] at hb
  have hfin := aux_lem_23909 aux_sym_6589 ht hT hXm hX hb
  push_cast at hfin
  refine ⟨by omega, fun h0 => aux_lem_6379 (fun i => aux_sym_9748 (v (u i))) ?_ ?_ ?_⟩ <;> omega

end

end AuxNs6144

theorem AuxNs6144 : auxDef_13096 := by
  intro K F _ _ _ _ _ D u h_step_49137 S q0 q hB hF0 hF h_step_31185 d k h_step_19102 h_step_48919
  obtain ⟨v, hPl, ⟨t, ht⟩, hD, h_step_28904, h_step_19766⟩ := h_step_19102
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero
  have e : AuxNs6144.aux_sym_6649 D (S.δ d) (q d) v t :=
    { aux_sym_5533 := hPl.1, ht := ht, hD := hD, hδ := fun g => (h_step_28904 g).1, hq := fun g => (h_step_28904 g).2,
      two := by
        rw [AuxNs6144.aux_lem_611 hPl.1 ht h2]
        have := hPl.2 2
        rw [map_ofNat] at this
        rw [this, zpow_zero] }
  set L := aux_sym_1281 D (S.δ d) u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => listDef D (S.δ d) (q d) (u ∘ σ) with h_step_47527
  have hT : ∀ g ∈ auxDef_1897 400 L, aux_sym_9748 (S.w d g) = aux_sym_9748 (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1) := h_step_19766
  have h_step_8996 : ∀ i, u i ∈ L := by
    intro i
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  have hL2 : ∀ i j, u i + u j ∈ L := by
    intro i j
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩)))
  have aux_sym_7299 : ∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ listDef D (S.δ d) (q d) (u ∘ σ), x ∈ L := by
    intro σ x hx
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨σ, by simp, hx⟩)
  have h_step_28829 := h_step_31185 v hPl ⟨t, ht⟩
  obtain ⟨aux_sym_7167, -, hj1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v
      (u i))
  have h_step_18863 : ∀ i, aux_sym_9748 (v (u i)) = aux_sym_9748 (v (u aux_sym_7167)) ∨ aux_sym_9748 (v (u aux_sym_7167)) + 7 ≤ aux_sym_9748 (v (u i)) := by
    intro i; have := h_step_28829 i; simp only [aux_sym_61, aux_sym_4, hj1] at this; omega
  obtain ⟨aux_sym_3336, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w d
      (u i))
  unfold aux_sym_8261 at h_step_48919 ⊢
  split_ifs at h_step_48919 ⊢ with hc
  · obtain ⟨-, hIs⟩ := hc.choose_spec
    set σ := hc.choose.1
    set E := hc.choose.2
    have hne' : ∀ i, (u ∘ σ) i ≠ 0 := fun i => h_step_49137.ne _
    have hL' : ∀ i, (u ∘ σ) i ∈ L := fun i => h_step_8996 _
    have hsum' : ∑ i, (u ∘ σ) i = 0 := (Equiv.sum_comp σ u).trans h_step_49137.eq
    have h_step_44633 : (u ∘ σ) 0 + (u ∘ σ) 1 ≠ 0 := h_step_49137.off _ _ (σ.injective.ne (by decide))
    have h_step_27817 : ∃ j, ∀ i, aux_sym_9748 (v ((u ∘ σ) i)) = aux_sym_9748 (v ((u ∘ σ) j)) ∨
        aux_sym_9748 (v ((u ∘ σ) j)) + 7 ≤ aux_sym_9748 (v ((u ∘ σ) i)) :=
      ⟨σ.symm aux_sym_7167, fun i => by simp only [Function.comp, Equiv.apply_symm_apply]; exact h_step_18863 (σ i)⟩
    have hX : (∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0 ≠ 0 := by
      intro h; apply h_step_48919; simp only [aux_sym_344]; rw [h]; simp
    have key : 0 ≤ aux_sym_9748 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) ∧
        (aux_sym_9748 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) = 0 →
          ∀ i j, 7 ∣ aux_sym_9748 (v ((u ∘ σ) i)) - aux_sym_9748 (v ((u ∘ σ) j))) := by
      rcases hIs with ⟨hN, hE⟩ | ⟨-, ⟨hmax, hE⟩ | ⟨-, aux_sym_3668, aux_sym_1236, hE⟩⟩
      · rw [hE] at hX ⊢
        exact AuxNs6144.prod_eq_zero_of_sum_lem e hT _ hne' hsum' h_step_44633 hL' (hL2 _ _) (aux_sym_7299 σ _
            (by simp [listDef])) hN h_step_27817 hX
      · rw [hE] at hX ⊢
        exact AuxNs6144.prod_eq_zero_lem_3 e hT _ hne' hL' (aux_sym_7299 σ _ (by simp [listDef])) hmax h_step_27817 hX
      · rw [hE] at hX ⊢
        exact AuxNs6144.prod_eq_zero_lem_2 e hT _ hne' hL' (aux_sym_7299 σ _ (by simp [listDef])) aux_sym_3668 aux_sym_1236 h_step_27817 hX
    have h_step_13830 : aux_sym_9748 (aux_sym_344 (S.w d) (u ∘ σ) E) =
        7 * aux_sym_9748 (S.w d ((∏ i, (u ∘ σ) i) ^ 2 * E ^ 7 / (u ∘ σ) 0)) := by
      unfold aux_sym_344; rw [AuxNs6144.aux_eq_lem_11043]; push_cast; ring
    rw [h_step_13830]
    refine ⟨by omega, fun h0 i => ?_⟩
    have := key.2 (by omega) (σ.symm i) (σ.symm aux_sym_3336)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    unfold aux_sym_61 aux_sym_4
    rw [hj0, (hT _ (AuxNs6144.aux_mem_lem_1332 (h_step_8996 i))).1, (hT _ (AuxNs6144.aux_mem_lem_1332 (h_step_8996 aux_sym_3336))).1]
    exact this
  · exact absurd rfl h_step_48919

end aux_sym_5167.aux_sym_6426
