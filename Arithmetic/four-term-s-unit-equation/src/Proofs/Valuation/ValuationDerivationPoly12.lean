import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs5711

def aux_sym_1288 (b : ℤ) (γ : Γ) : Prop := γ = 0 ∨ b ≤ aux_sym_9748 γ

theorem aux_eq_lem_2500 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    aux_sym_9748 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [aux_sym_9748]

theorem aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, aux_eq_lem_2500, aux_eq_lem_2500, aux_eq_lem_2500, toAdd_mul, ofLex_add, Prod.snd_add]; ring

theorem aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, aux_eq_lem_2500]; simp

theorem aux_eq_lem_4225 {x : Γ} (hx : x ≠ 0) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  have h := aux_lem_10337 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, aux_lem_10182] at h; linarith

theorem aux_eq_lem_12649 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x / y) = aux_sym_9748 x - aux_sym_9748 y := by
  rw [div_eq_mul_inv, aux_lem_10337 hx (inv_ne_zero hy), aux_eq_lem_4225 hy]; ring

theorem aux_eq_lem_11043 {x : Γ} (hx : x ≠ 0) (k : ℕ) : aux_sym_9748 (x ^ k) = k * aux_sym_9748 x := by
  induction k with
  | zero => simp [aux_lem_10182]
  | succ k ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem aux_le_lem_10182 {x y : Γ} (hx : x ≠ 0) (hl : aux_sym_6360 x = aux_sym_6360 y) (h : x ≤ y) : aux_sym_9748 y ≤ aux_sym_9748 x := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [aux_eq_lem_2500, aux_eq_lem_2500]
  have hl' : (ofLex (Multiplicative.toAdd a)).1 = (ofLex (Multiplicative.toAdd b)).1 := by
    simpa [aux_sym_6360] using hl
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases (Prod.Lex.le_iff).mp h with h | h
  · exact absurd hl' (ne_of_lt h)
  · linarith [h.2]

theorem aux_sym_1288.mul {b c : ℤ} {x y : Γ} (hx : aux_sym_1288 b x) (hy : aux_sym_1288 c y) : aux_sym_1288 (b + c) (x * y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  by_cases h1 : y = 0; · left; simp [h1]
  rcases hx with hx | hx; · exact absurd hx h0
  rcases hy with hy | hy; · exact absurd hy h1
  right; rw [aux_lem_10337 h0 h1]; omega

theorem aux_sym_1288.pow {b : ℤ} {x : Γ} (hx : aux_sym_1288 b x) (k : ℕ) : aux_sym_1288 (k * b) (x ^ k) := by
  by_cases h0 : x = 0
  · rcases k with _ | k
    · right; simp [aux_lem_10182]
    · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [aux_eq_lem_11043 h0]; exact mul_le_mul_of_nonneg_left hx (by positivity)

theorem aux_sym_1288.aux_decl_448 {b c : ℤ} {x y : Γ} (hx : aux_sym_1288 b x) (hy : y ≠ 0) (hc : aux_sym_9748 y ≤ c) :
    aux_sym_1288 (b - c) (x / y) := by
  by_cases h0 : x = 0; · left; simp [h0]
  rcases hx with hx | hx; · exact absurd hx h0
  right; rw [aux_eq_lem_12649 h0 hy]; omega

theorem aux_sym_1288.max {b : ℤ} {x y : Γ} (hx : aux_sym_1288 b x) (hy : aux_sym_1288 b y) : aux_sym_1288 b (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem aux_sym_1288.mono {b c : ℤ} {x : Γ} (hx : aux_sym_1288 b x) (h : c ≤ b) : aux_sym_1288 c x := by
  rcases hx with hx | hx; · left; exact hx
  right; omega

theorem aux_sym_1288.aux_decl_213 {ι : Type} [Fintype ι] [Nonempty ι] {b : ℤ} {f : ι → Γ} (h : ∀ i, aux_sym_1288 b (f i)) :
    aux_sym_1288 b (Finset.univ.sup f) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]; exact h i

theorem aux_sym_1288.aux_sym_224 {b : ℤ} {x y : Γ} (hl : aux_sym_6360 x = aux_sym_6360 y) (h : x ≤ y) (hy : aux_sym_1288 b y) : aux_sym_1288 b x := by
  by_cases hx : x = 0; · left; exact hx
  have hy0 : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  rcases hy with hy | hy; · exact absurd hy hy0
  right; have := aux_le_lem_10182 hx hl h; omega

theorem aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := by
  unfold aux_sym_6360; split_ifs with h
  · exact absurd h one_ne_zero
  · rfl

section V
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)

theorem aux_sym_1288.add (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {b : ℤ} {x y : F} (hx : aux_sym_1288 b (v x)) (hy : aux_sym_1288 b (v y)) :
    aux_sym_1288 b (v (x + y)) := by
  have hm : aux_sym_6360 (Max.max (v x) (v y)) = 0 := by
    rcases max_choice (v x) (v y) with h | h <;> rw [h, aux_sym_6589]
  exact aux_sym_1288.aux_sym_224 (by rw [aux_sym_6589, hm]) (v.map_add x y) (aux_sym_1288.max hx hy)

theorem aux_sym_1288.aux_sym_191 {b : ℤ} {x : F} (hx : aux_sym_1288 b (v x)) : aux_sym_1288 b (v (-x)) := by
  rwa [Valuation.map_neg]

theorem aux_sym_1288.aux_sym_60 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {b : ℤ} {x y : F} (hx : aux_sym_1288 b (v x)) (hy : aux_sym_1288 b (v y)) :
    aux_sym_1288 b (v (x - y)) := by
  rw [sub_eq_add_neg]; exact aux_sym_1288.add v aux_sym_6589 hx (aux_sym_1288.aux_sym_191 v hy)

theorem aux_sym_1288.self (x : Γ) : aux_sym_1288 (aux_sym_9748 x) x := Or.inr le_rfl

theorem aux_le_lem_6487 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) {x : F} (hx : x ≠ 0) (h : v x ≤ 1) : 0 ≤ aux_sym_9748 (v x) := by
  have := aux_le_lem_10182 ((v.ne_zero_iff).mpr hx) (by rw [aux_sym_6589, aux_sym_1385]) h
  rw [aux_lem_10182] at this; exact this

theorem aux_eq_lem_4082 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (v (x * y)) = aux_sym_9748 (v x) + aux_sym_9748 (v y) := by
  rw [v.map_mul, aux_lem_10337 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

theorem aux_eq_lem_7688 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (v (x / y)) = aux_sym_9748 (v x) - aux_sym_9748 (v y) := by
  rw [v.map_div, aux_eq_lem_12649 ((v.ne_zero_iff).mpr hx) ((v.ne_zero_iff).mpr hy)]

variable (D : Derivation K F F) (n e : ℤ)

theorem aux_lem_22828 (hD : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → n ≤ aux_sym_9748 (v (D g))) ∧
    n - e ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g)) {x : F} (hx : x ≠ 0) :
    aux_sym_1288 (n - min e (max (aux_sym_9748 (v x)) (-aux_sym_9748 (v x)))) (v (aux_sym_165 D x)) := by
  by_cases h0 : D x = 0; · left; simp [aux_sym_165, h0]
  right
  have hom : aux_sym_9748 (v (aux_sym_165 D x)) = aux_sym_9748 (v (D x)) - aux_sym_9748 (v x) := aux_eq_lem_7688 v h0 hx
  rw [hom]
  have h2 := (hD x h0).2
  rcases le_or_gt 0 (aux_sym_9748 (v x)) with h | h
  · have := (hD x h0).1 h; omega
  · have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
    have h_step_44711 : D x⁻¹ = -(D x / x ^ 2) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
    have h_step_22350 : D x⁻¹ ≠ 0 := by rw [h_step_44711]; exact neg_ne_zero.mpr (div_ne_zero h0 (pow_ne_zero _ hx))
    have h_step_41242 : aux_sym_9748 (v x⁻¹) = -aux_sym_9748 (v x) := by
      rw [v.map_inv, aux_eq_lem_4225 ((v.ne_zero_iff).mpr hx)]
    have h3 := (hD x⁻¹ h_step_22350).1 (by omega)
    rw [h_step_44711, Valuation.map_neg, v.map_div, v.map_pow,
      aux_eq_lem_12649 ((v.ne_zero_iff).mpr h0) (pow_ne_zero _ ((v.ne_zero_iff).mpr hx)),
      aux_eq_lem_11043 ((v.ne_zero_iff).mpr hx)] at h3
    push_cast at h3; omega

end V

section J
variable {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
  (D : Derivation K F F) (δ : F → F) (n e : ℤ)

def aux_sym_6407 (o : ℤ) : ℤ := n - min e (Max.max o (-o))

theorem aux_lem_14587 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g) {g : F} (hg : g ≠ 0) :
    aux_sym_1288 0 (v (δ g / g)) := by
  by_cases h0 : δ g = 0; · left; simp [h0]
  right; rw [aux_eq_lem_7688 v h0 hg]
  have := aux_le_lem_10182 ((v.ne_zero_iff).mpr h0) (by rw [aux_sym_6589, aux_sym_6589]) (hδ g); omega

theorem aux_lem_5069 (aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0) (hδ : ∀ g, v (δ g) ≤ v g)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → n ≤ aux_sym_9748 (v (D g))) ∧ n - e ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g))
    (h2 : (2 : F) ≠ 0) (aux_sym_3142 : aux_sym_9748 (v 2) = 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    aux_sym_1288 (min (aux_sym_6407 n e (aux_sym_9748 (v g))) (aux_sym_6407 n e (aux_sym_9748 (v h)))) (v (aux_sym_4775 D δ g h)) := by
  have hs : symbol D δ g h = δ g / g * aux_sym_165 D h - δ h / h * aux_sym_165 D g := by
    simp only [symbol, aux_sym_165]; field_simp
  have a1 : aux_sym_1288 (aux_sym_6407 n e (aux_sym_9748 (v h))) (v (δ g / g * aux_sym_165 D h)) := by
    rw [v.map_mul]; simpa [aux_sym_6407] using aux_sym_1288.mul (aux_lem_14587 v δ aux_sym_6589 hδ hg) (aux_lem_22828 v D n e hD hh)
  have a2 : aux_sym_1288 (aux_sym_6407 n e (aux_sym_9748 (v g))) (v (δ h / h * aux_sym_165 D g)) := by
    rw [v.map_mul]; simpa [aux_sym_6407] using aux_sym_1288.mul (aux_lem_14587 v δ aux_sym_6589 hδ hh) (aux_lem_22828 v D n e hD hg)
  have a3 := aux_sym_1288.aux_sym_60 v aux_sym_6589 (a1.mono (min_le_right _ _)) (a2.mono (min_le_left _ _))
  rw [← hs] at a3
  have := aux_sym_1288.aux_decl_448 a3 ((v.ne_zero_iff).mpr h2) (le_of_eq aux_sym_3142)
  rw [← v.map_div] at this; simpa [aux_sym_4775] using this

end J

section M
variable {F : Type} [Field F]

theorem mem_of_list_lem_22 (L : List F) (p : Fin L.length) : L.get p ∈ auxDef_1897 400 L := by
  refine ⟨fun k => if k = p then 1 else 0, fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_single p (fun k _ hk => by simp [hk]) (by simp)]; simp

theorem mem_of_list_lem_63 (L : List F) : (1 : F) ∈ auxDef_1897 400 L :=
  ⟨fun _ => 0, fun k => by simp, by simp⟩

theorem mem_of_list_lem_32 (L : List F) (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ auxDef_1897 400 L := by
  refine ⟨fun k => if k = p then 1 else if k = q then -1 else 0,
    fun k => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.prod_eq_mul p q hpq (fun k _ hk => by simp [hk.1, hk.2]) (by simp) (by simp)]
  simp [hpq.symm, div_eq_mul_inv]

theorem mem_of_list_lem_34 {L : List F} {x : F} (hx : x ∈ L) : x ∈ auxDef_1897 400 L := by
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx; exact mem_of_list_lem_22 L p

theorem mem_of_list_lem_55 {L : List F} {x y : F} (hx : x ∈ L) (hy : y ∈ L) (hy0 : y ≠ 0) :
    x / y ∈ auxDef_1897 400 L := by
  by_cases hxy : x = y
  · rw [hxy, div_self hy0]; exact mem_of_list_lem_63 L
  obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨q, rfl⟩ := List.mem_iff_get.mp hy
  exact mem_of_list_lem_32 L p q (fun h => hxy (by rw [h]))

end M

section G
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
  (u : Fin 4 → F)

theorem aux_lem_7351 (i : Fin 4) : u i ∈ aux_sym_1281 D δ u :=
  List.mem_append_left _
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))
theorem aux_mem_lem_28 (i j : Fin 4) : u i + u j ∈ aux_sym_1281 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem aux_mem_lem_2372 (i j : Fin 4) : aux_sym_165 D (u i / u j) ∈ aux_sym_1281 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩))
theorem aux_lem_21984 (i j k : Fin 4) : aux_sym_4775 D δ (u i / u k) (u j / u k) ∈ aux_sym_1281 D δ u :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange _,
      List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩))
theorem aux_mem_lem_2334 (i : Fin 3) : aux_sym_8883 D δ (aux_sym_7863 i u) ∈ aux_sym_1281 D δ u :=
  List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end G

section S
variable {K F : Type} [Field K] [Field F] [Algebra K F]

structure aux_sym_8606 (v w : Valuation F Γ) (D : Derivation K F F) (δ : F → F) (n e a m0 : ℤ)
    (u : Fin 4 → F) : Prop where
  aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0
  aux_sym_3958 : aux_sym_9970 D u
  he : 0 ≤ e
  ha : 0 ≤ a
  hD : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → n ≤ aux_sym_9748 (v (D g))) ∧ n - e ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g)
  hδ : ∀ g, v (δ g) ≤ v g
  h2 : (2 : F) ≠ 0
  aux_sym_3142 : aux_sym_9748 (v 2) = 0
  t1 : ∀ i, aux_sym_9748 (w (u i)) = aux_sym_9748 (v (u i))
  t2 : ∀ i j, aux_sym_9748 (w (u i + u j)) = aux_sym_9748 (v (u i + u j))
  aux_sym_9222 : ∀ i j, aux_sym_9748 (w (aux_sym_165 D (u i / u j))) = aux_sym_9748 (v (aux_sym_165 D (u i / u j)))
  aux_sym_8421 : ∀ i j k, aux_sym_9748 (w (aux_sym_4775 D δ (u i / u k) (u j / u k))) = aux_sym_9748 (v (aux_sym_4775 D δ (u i / u k) (u j / u k)))
  x1 : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1
  aux_sym_9368 : ∀ i j k, w ((u i + u j) / u k) ≤ 1 → v ((u i + u j) / u k) ≤ 1
  hnA : aux_sym_9748 (aux_sym_4 w u) = m0
  ord : ∀ i, aux_sym_9748 (v (u i)) - m0 = 0 ∨ a ≤ aux_sym_9748 (v (u i)) - m0

theorem aux_sym_9759 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem aux_lem_17142 {D : Derivation K F F} {u : Fin 4 → F} (h : aux_sym_9970 D u) (σ : Perm (Fin 4)) :
    aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun h' => hij (σ.injective h'))
  aux_sym_8187 := by
    obtain ⟨i, j, hij⟩ := h.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem aux_sym_8606.aux_decl_290 {v w : Valuation F Γ} {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ}
    {u : Fin 4 → F} (h : aux_sym_8606 v w D δ n e a m0 u) (σ : Perm (Fin 4)) :
    aux_sym_8606 v w D δ n e a m0 (u ∘ σ) where
  aux_sym_6589 := h.aux_sym_6589
  aux_sym_3958 := aux_lem_17142 h.aux_sym_3958 σ
  he := h.he
  ha := h.ha
  hD := h.hD
  hδ := h.hδ
  h2 := h.h2
  aux_sym_3142 := h.aux_sym_3142
  t1 i := h.t1 (σ i)
  t2 i j := h.t2 (σ i) (σ j)
  aux_sym_9222 i j := h.aux_sym_9222 (σ i) (σ j)
  aux_sym_8421 i j k := h.aux_sym_8421 (σ i) (σ j) (σ k)
  x1 i j := h.x1 (σ i) (σ j)
  aux_sym_9368 i j k := h.aux_sym_9368 (σ i) (σ j) (σ k)
  hnA := by rw [aux_sym_9759]; exact h.hnA
  ord i := h.ord (σ i)

theorem aux_sym_1288.aux_sym_79 {v w : Valuation F Γ} {b : ℤ} {x : F} (ht : aux_sym_9748 (w x) = aux_sym_9748 (v x)) (h : aux_sym_1288 b (v x)) :
    aux_sym_1288 b (w x) := by
  by_cases hx : x = 0; · left; simp [hx]
  rcases h with h | h; · exact absurd h ((v.ne_zero_iff).mpr hx)
  right; omega

end S

section D
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem aux_sym_8606.aux_ne_zero_lem_657 (h : aux_sym_8606 v w D δ n e a m0 u) : aux_sym_4 w u ≠ 0 := by
  have : w (u 0) ≤ aux_sym_4 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.aux_sym_3958.ne 0))) this)

theorem aux_sym_8606.aux_sym_256 (h : aux_sym_8606 v w D δ n e a m0 u) : ∃ j, aux_sym_9748 (v (u j)) = m0 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  refine ⟨j, ?_⟩; rw [← h.t1, ← h.hnA]; unfold AuxNs3564.aux_sym_4; rw [hj]

theorem aux_sym_8606.aux_sym_233 (h : aux_sym_8606 v w D δ n e a m0 u) (i : Fin 4) : 0 ≤ aux_sym_9748 (v (u i)) - m0 := by
  rcases h.ord i with h' | h' <;> linarith [h.ha]

theorem aux_sym_8606.aux_le_lem_781 (h : aux_sym_8606 v w D δ n e a m0 u) {x y : F} (_hx : x ≠ 0) (_hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (aux_sym_9748 (v x)) (aux_sym_9748 (v y)) ≤ aux_sym_9748 (v (x + y)) := by
  have := aux_sym_1288.add v h.aux_sym_6589 ((aux_sym_1288.self (v x)).mono (min_le_left _ _))
    ((aux_sym_1288.self (v y)).mono (min_le_right _ _))
  rcases this with h' | h'
  · exact absurd h' ((v.ne_zero_iff).mpr hxy)
  · exact h'

theorem aux_sym_8606.aux_le_lem_5170 (h : aux_sym_8606 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (aux_sym_9748 (v (u i))) (aux_sym_9748 (v (u j))) ≤ aux_sym_9748 (v (u i + u j)) :=
  h.aux_le_lem_781 (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne j) (h.aux_sym_3958.off i j hij)

theorem aux_sym_8606.aux_sym_9805 (h : aux_sym_8606 v w D δ n e a m0 u) {i j : Fin 4} (hij : i ≠ j) :
    min (aux_sym_9748 (v (u i + u j))) (aux_sym_9748 (v (u j))) ≤ aux_sym_9748 (v (u i)) := by
  have := h.aux_le_lem_781 (h.aux_sym_3958.off i j hij) (neg_ne_zero.mpr (h.aux_sym_3958.ne j)) (by simpa using h.aux_sym_3958.ne i)
  rwa [Valuation.map_neg, add_neg_cancel_right] at this

theorem aux_sym_8606.aux_sym_2786 (h : aux_sym_8606 v w D δ n e a m0 u) : u 0 + u 1 = -(u 2 + u 3) := by
  have := h.aux_sym_3958.eq; rw [Fin.sum_univ_four] at this; linear_combination this

theorem aux_sym_8606.aux_sym_162 (h : aux_sym_8606 v w D δ n e a m0 u) :
    ¬ (0 < aux_sym_9748 (v (u 0)) - m0 ∧ 0 < aux_sym_9748 (v (u 1)) - m0 ∧ 0 < aux_sym_9748 (v (u 3)) - m0) := by
  rintro ⟨h0, h1, h3⟩
  have e2 : u 2 = -(u 0 + u 1 + u 3) := by
    have := h.aux_sym_3958.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have l : ∀ i, 0 < aux_sym_9748 (v (u i)) - m0 → aux_sym_1288 (m0 + 1) (v (u i)) := fun i hi => by
    right; omega
  have := aux_sym_1288.aux_sym_191 v (aux_sym_1288.add v h.aux_sym_6589 (aux_sym_1288.add v h.aux_sym_6589 (l 0 h0) (l 1 h1)) (l 3 h3))
  rw [← e2] at this
  rcases this with h' | h'; · exact (h.aux_sym_3958.ne 2) ((v.zero_iff).mp h')
  obtain ⟨j, hj⟩ := h.aux_sym_256
  have := h.aux_sym_233 0; have := h.aux_sym_233 1; have := h.aux_sym_233 2; have := h.aux_sym_233 3
  fin_cases j <;> simp at hj <;> omega

end D

section C
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem aux_sym_8606.aux_le_lem_7479 (h : aux_sym_8606 v w D δ n e a m0 u) (k : ℕ) : aux_sym_9748 (aux_sym_4 w u ^ k) ≤ k * m0 := by
  rw [aux_eq_lem_11043 h.aux_ne_zero_lem_657, h.hnA]

theorem aux_sym_8606.aux_lem_14676 (h : aux_sym_8606 v w D δ n e a m0 u) (i : Fin 4) : aux_sym_1288 (aux_sym_9748 (v (u i))) (w (u i)) := by
  have := aux_sym_1288.self (w (u i)); rwa [h.t1] at this

theorem aux_sym_8606.aux_lem_8350 (h : aux_sym_8606 v w D δ n e a m0 u) (i j : Fin 4) :
    aux_sym_1288 (aux_sym_6407 n e (aux_sym_9748 (v (u i)) - aux_sym_9748 (v (u j)))) (w (aux_sym_165 D (u i / u j))) := by
  refine aux_sym_1288.aux_sym_79 (h.aux_sym_9222 i j) ?_
  have := aux_lem_22828 v D n e h.hD (div_ne_zero (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne j))
  rwa [aux_eq_lem_7688 v (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne j)] at this

theorem aux_sym_8606.pp (h : aux_sym_8606 v w D δ n e a m0 u) (i j : Fin 4) :
    aux_sym_1288 (7 * n + min (a - 7 * e) 0) (aux_sym_6426.pp D w u i j) := by
  unfold aux_sym_6426.pp
  rw [w.map_mul, w.map_mul, w.map_pow]
  refine (aux_sym_1288.aux_decl_448 (((h.aux_lem_14676 i).mul (h.aux_lem_14676 j)).mul ((h.aux_lem_8350 i j).pow 7)) (pow_ne_zero 2 h.aux_ne_zero_lem_657)
    (h.aux_le_lem_7479 2)).mono ?_
  have := h.ord i; have := h.ord j; have := h.he; have := h.ha
  simp only [aux_sym_6407]; push_cast; omega

theorem aux_sym_8606.aux_sym_2 (h : aux_sym_8606 v w D δ n e a m0 u) : aux_sym_1288 (7 * n + min (a - 7 * e) 0) (aux_sym_6426.aux_sym_2 D w u) :=
  aux_sym_1288.aux_decl_213 fun c => h.pp c.1 c.2

theorem aux_sym_8606.aux_sym_6 (h : aux_sym_8606 v w D δ n e a m0 u) : aux_sym_1288 (7 * n + min (a - 7 * e) 0) (aux_sym_6426.aux_sym_6 D w u) :=
  aux_sym_1288.max (h.pp 0 1) (h.pp 2 3)

theorem aux_sym_8606.aux_ne_zero_lem_699 (h : aux_sym_8606 v w D δ n e a m0 u) : aux_sym_6426.aux_sym_2 D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := h.aux_sym_3958.aux_sym_8187
  have hp : aux_sym_6426.pp D w u i j ≠ 0 := by
    unfold aux_sym_6426.pp
    refine div_ne_zero ((w.ne_zero_iff).mpr ?_) (pow_ne_zero 2 h.aux_ne_zero_lem_657)
    exact mul_ne_zero (mul_ne_zero (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne j))
      (pow_ne_zero _ (div_ne_zero hij (div_ne_zero (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne j))))
  have : aux_sym_6426.pp D w u i j ≤ aux_sym_6426.aux_sym_2 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => aux_sym_6426.pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) this)

theorem aux_sym_8606.prod_lem_42 (h : aux_sym_8606 v w D δ n e a m0 u) :
    aux_sym_1288 (aux_sym_9748 (v (u 0)) + aux_sym_9748 (v (u 1)) + aux_sym_9748 (v (u 2)) + aux_sym_9748 (v (u 3))) (w (∏ i, u i)) := by
  rw [Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]
  exact (((h.aux_lem_14676 0).mul (h.aux_lem_14676 1)).mul (h.aux_lem_14676 2)).mul (h.aux_lem_14676 3)

theorem aux_sym_8606.aux_lem_26301 (h : aux_sym_8606 v w D δ n e a m0 u) (i j k : Fin 4) :
    aux_sym_1288 (min (aux_sym_6407 n e (aux_sym_9748 (v (u i)) - aux_sym_9748 (v (u k)))) (aux_sym_6407 n e (aux_sym_9748 (v (u j)) - aux_sym_9748 (v (u k)))))
      (w (aux_sym_4775 D δ (u i / u k) (u j / u k))) := by
  refine aux_sym_1288.aux_sym_79 (h.aux_sym_8421 i j k) ?_
  have := aux_lem_5069 v D δ n e h.aux_sym_6589 h.hδ h.hD h.h2 h.aux_sym_3142 (div_ne_zero (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne k))
    (div_ne_zero (h.aux_sym_3958.ne j) (h.aux_sym_3958.ne k))
  rwa [aux_eq_lem_7688 v (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne k), aux_eq_lem_7688 v (h.aux_sym_3958.ne j) (h.aux_sym_3958.ne k)] at this

theorem aux_sym_8606.aux_sym_7353 (h : aux_sym_8606 v w D δ n e a m0 u) :
    aux_sym_1288 (7 * n + min (a - 7 * e) 0) (aux_sym_6426.aux_sym_7353 D w δ u) := by
  unfold aux_sym_6426.aux_sym_7353
  rw [w.map_mul, w.map_pow]
  refine (aux_sym_1288.aux_decl_448 (h.prod_lem_42.mul ((h.aux_lem_26301 1 2 3).pow 7)) (pow_ne_zero 4 h.aux_ne_zero_lem_657) (h.aux_le_lem_7479 4)).mono ?_
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.aux_sym_233 0; have := h.aux_sym_233 1; have := h.aux_sym_233 2; have := h.aux_sym_233 3
  simp only [aux_sym_6407]; push_cast; omega

end C

section Z
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

theorem aux_sym_8606.aux_eq_lem_664 (h : aux_sym_8606 v w D δ n e a m0 u) (i j : Fin 4) :
    aux_sym_9748 (Max.max (w (u i)) (w (u j))) = min (aux_sym_9748 (v (u i))) (aux_sym_9748 (v (u j))) := by
  have key : ∀ i j, w (u i) ≤ w (u j) → aux_sym_9748 (v (u j)) ≤ aux_sym_9748 (v (u i)) := fun i j hle => by
    have h1 : w (u i / u j) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.aux_sym_3958.ne j)))]; exact hle
    have := aux_le_lem_6487 v h.aux_sym_6589 (div_ne_zero (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne j)) (h.x1 i j h1)
    rw [aux_eq_lem_7688 v (h.aux_sym_3958.ne i) (h.aux_sym_3958.ne j)] at this; omega
  rcases le_total (w (u i)) (w (u j)) with hle | hle
  · rw [max_eq_right hle, h.t1]; have := key i j hle; omega
  · rw [max_eq_left hle, h.t1]; have := key j i hle; omega

theorem aux_sym_8606.aux_sym_43 (h : aux_sym_8606 v w D δ n e a m0 u) : aux_sym_43 w u ≠ 0 ∧ 0 ≤ aux_sym_9748 (aux_sym_43 w u) ∧
    aux_sym_9748 (aux_sym_43 w u) ≤ aux_sym_9748 (v (u 0 + u 1)) - m0 := by
  have hm : ∀ i j, Max.max (w (u i)) (w (u j)) ≠ 0 := fun i j => by
    rcases max_choice (w (u i)) (w (u j)) with hc | hc <;> rw [hc] <;>
      exact (w.ne_zero_iff).mpr (h.aux_sym_3958.ne _)
  have s1 := h.aux_le_lem_5170 (i := 0) (j := 1) (by decide)
  have s2 := h.aux_le_lem_5170 (i := 2) (j := 3) (by decide)
  have h_step_23490 : aux_sym_9748 (v (u 0 + u 1)) = aux_sym_9748 (v (u 2 + u 3)) := by rw [h.aux_sym_2786, Valuation.map_neg]
  have := h.aux_sym_233 0; have := h.aux_sym_233 1; have := h.aux_sym_233 2; have := h.aux_sym_233 3
  unfold AuxNs3564.aux_sym_43
  rcases min_choice (Max.max (w (u 0)) (w (u 1))) (Max.max (w (u 2)) (w (u 3))) with hc | hc <;>
    rw [hc]
  · refine ⟨div_ne_zero (hm 0 1) h.aux_ne_zero_lem_657, ?_⟩
    rw [aux_eq_lem_12649 (hm 0 1) h.aux_ne_zero_lem_657, h.aux_eq_lem_664, h.hnA]; omega
  · refine ⟨div_ne_zero (hm 2 3) h.aux_ne_zero_lem_657, ?_⟩
    rw [aux_eq_lem_12649 (hm 2 3) h.aux_ne_zero_lem_657, h.aux_eq_lem_664, h.hnA]; omega

theorem aux_sym_8606.aux_sym_3679 (h : aux_sym_8606 v w D δ n e a m0 u) (hN : aux_sym_7087 D w u)
    (hj : aux_sym_9748 (w (aux_sym_8883 D δ u)) = aux_sym_9748 (v (aux_sym_8883 D δ u))) :
    aux_sym_1288 (7 * n + min (a - 7 * e) 0) (w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7) * aux_sym_4 w u ^ 3) := by
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := h.aux_sym_3958.off 0 1 (by decide)
  have cr : ∀ k, w (u 0 + u 1) < w (u k) → aux_sym_9748 (v (u k)) ≤ aux_sym_9748 (v (u 0 + u 1)) := fun k hk => by
    have h1 : w ((u 0 + u 1) / u k) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h.aux_sym_3958.ne k)))]
      exact le_of_lt hk
    have := aux_le_lem_6487 v h.aux_sym_6589 (div_ne_zero aux_sym_3145 (h.aux_sym_3958.ne k)) (h.aux_sym_9368 0 1 k h1)
    rw [aux_eq_lem_7688 v aux_sym_3145 (h.aux_sym_3958.ne k)] at this; omega
  have c1 := cr 1 hN.2.1
  have aux_sym_10146 := cr 3 hN.2.2
  have h_step_9721 : aux_sym_1288 (aux_sym_9748 (v (u 0 + u 1)) + min (aux_sym_6407 n e (aux_sym_9748 (v (u 1)) - aux_sym_9748 (v (u 3))))
      (aux_sym_6407 n e (aux_sym_9748 (v (u 0 + u 1)) - aux_sym_9748 (v (u 3)))) - (aux_sym_9748 (v (u 1)) + aux_sym_9748 (v (u 3))))
      (v (aux_sym_8883 D δ u)) := by
    have := aux_lem_5069 v D δ n e h.aux_sym_6589 h.hδ h.hD h.h2 h.aux_sym_3142 (div_ne_zero (h.aux_sym_3958.ne 1) (h.aux_sym_3958.ne 3))
      (div_ne_zero aux_sym_3145 (h.aux_sym_3958.ne 3))
    rw [aux_eq_lem_7688 v (h.aux_sym_3958.ne 1) (h.aux_sym_3958.ne 3), aux_eq_lem_7688 v aux_sym_3145 (h.aux_sym_3958.ne 3)] at this
    have hd := aux_sym_1288.aux_decl_448 ((aux_sym_1288.self (v (u 0 + u 1))).mul this)
      ((v.ne_zero_iff).mpr (mul_ne_zero (h.aux_sym_3958.ne 1) (h.aux_sym_3958.ne 3)))
      (le_of_eq (aux_eq_lem_4082 v (h.aux_sym_3958.ne 1) (h.aux_sym_3958.ne 3)))
    rw [← v.map_mul, ← v.map_div] at hd
    simpa [aux_sym_8883] using hd
  have hw := aux_sym_1288.aux_sym_79 hj h_step_9721
  rw [w.map_mul, w.map_pow]
  refine ((h.prod_lem_42.mul (hw.pow 7)).mul (aux_sym_1288.self (aux_sym_4 w u ^ 3))).mono ?_
  rw [aux_eq_lem_11043 h.aux_ne_zero_lem_657, h.hnA]
  have t := h.aux_sym_9805 (i := 0) (j := 1) (by decide)
  have s := h.aux_le_lem_5170 (i := 0) (j := 1) (by decide)
  have aux_sym_5344 := h.aux_sym_162
  have := h.ord 0; have := h.ord 1; have := h.ord 2; have := h.ord 3; have := h.he; have := h.ha
  have := h.aux_sym_233 0; have := h.aux_sym_233 1; have := h.aux_sym_233 2; have := h.aux_sym_233 3
  simp only [aux_sym_6407]; push_cast; omega

end Z

section R
variable {K F : Type} [Field K] [Field F] [Algebra K F] {v w : Valuation F Γ}
  {D : Derivation K F F} {δ : F → F} {n e a m0 : ℤ} {u : Fin 4 → F}

omit [Field F] in
theorem aux_eq_lem_10592 (x : Fin 4 → F) :
    aux_sym_648 x = x ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
  funext i; fin_cases i <;> rfl

theorem aux_sym_8606.aux_lem_15971 (h : aux_sym_8606 v w D δ n e a m0 u)
    (hj : aux_sym_7087 D w u → aux_sym_9748 (w (aux_sym_8883 D δ u)) = aux_sym_9748 (v (aux_sym_8883 D δ u)))
    (h_step_30052 : aux_sym_8606 v w D δ n e a m0 (aux_sym_648 u)) :
    aux_sym_1288 (7 * n + min (a - 7 * e) 0) (aux_sym_6426.aux_sym_6248 D w δ u) := by
  unfold aux_sym_6426.aux_sym_6248
  split_ifs with hN
  · exact h.aux_sym_3679 hN (hj hN)
  · exact h.aux_sym_7353
  · exact h_step_30052.aux_sym_7353

theorem aux_sym_8606.aux_ne_zero_lem_1053 (h : aux_sym_8606 v w D δ n e a m0 u)
    (hj : aux_sym_7087 D w u → aux_sym_9748 (w (aux_sym_8883 D δ u)) = aux_sym_9748 (v (aux_sym_8883 D δ u)))
    (h_step_30052 : aux_sym_8606 v w D δ n e a m0 (aux_sym_648 u)) :
    aux_sym_1288 (14 * (7 * n + min (a - 7 * e) 0)) (aux_sym_6426.aux_sym_5278 D w δ u) ∧ aux_sym_6426.aux_sym_5278 D w δ u ≠ 0 := by
  obtain ⟨aux_sym_1719, aux_sym_4688, aux_sym_9929⟩ := h.aux_sym_43
  have hjs := h.aux_lem_15971 hj h_step_30052
  have aux_sym_3145 : u 0 + u 1 ≠ 0 := h.aux_sym_3958.off 0 1 (by decide)
  have hX : w (u 0 + u 1) / aux_sym_4 w u ≠ 0 := div_ne_zero ((w.ne_zero_iff).mpr aux_sym_3145) h.aux_ne_zero_lem_657
  have h_step_12690 : aux_sym_9748 (w (u 0 + u 1) / aux_sym_4 w u) = aux_sym_9748 (v (u 0 + u 1)) - m0 := by
    rw [aux_eq_lem_12649 ((w.ne_zero_iff).mpr aux_sym_3145) h.aux_ne_zero_lem_657, h.t2, h.hnA]
  have h_step_19455 : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_6426.aux_sym_2 D w u ^ 2 / AuxNs3564.aux_sym_43 w u ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hX) (pow_ne_zero _ h.aux_ne_zero_lem_699))
      (pow_ne_zero _ aux_sym_1719))
  have he := h.he; have ha := h.ha
  unfold aux_sym_6426.aux_sym_5278
  refine ⟨aux_sym_1288.max (aux_sym_1288.max ?_ ?_) (aux_sym_1288.max ?_ ?_), ?_⟩
  · exact ((h.aux_sym_2.mul h.aux_sym_6).pow 7).mono (by push_cast; omega)
  · refine ((aux_sym_1288.aux_decl_448 (((aux_sym_1288.self _).pow 7).mul (h.aux_sym_2.pow 2)) (pow_ne_zero 5 aux_sym_1719)
      (le_of_eq (aux_eq_lem_11043 aux_sym_1719 5))).pow 7).mono ?_
    rw [h_step_12690]; push_cast; omega
  · exact (((((aux_sym_1288.self (AuxNs3564.aux_sym_43 w u)).mono aux_sym_4688).mul h.aux_sym_2).pow 6).mul (hjs.pow 8)).mono
      (by push_cast; omega)
  · exact (hjs.pow 14).mono (by push_cast; omega)
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_step_19455) (le_max_of_le_left (le_max_right _ _)))

theorem aux_sym_8606.aux_sym_5734 (h : aux_sym_8606 v w D δ n e a m0 u)
    (hj : ∀ t : Fin 3, aux_sym_7087 D w (aux_sym_7863 t u) →
      aux_sym_9748 (w (aux_sym_8883 D δ (aux_sym_7863 t u))) = aux_sym_9748 (v (aux_sym_8883 D δ (aux_sym_7863 t u)))) :
    aux_sym_1288 (14 * (7 * n + min (a - 7 * e) 0)) (aux_sym_6426.aux_sym_5734 D w δ u) ∧ aux_sym_6426.aux_sym_5734 D w δ u ≠ 0 := by
  have he := h.he; have ha := h.ha
  unfold aux_sym_6426.aux_sym_5734
  split_ifs with hz
  · have g : aux_sym_8606 v w D δ n e a m0 (aux_sym_7863 hz.choose u) := h.aux_decl_290 _
    have ga : aux_sym_8606 v w D δ n e a m0 (aux_sym_648 (aux_sym_7863 hz.choose u)) := by
      rw [aux_eq_lem_10592]; exact g.aux_decl_290 _
    exact g.aux_ne_zero_lem_1053 (hj _) ga
  · refine ⟨((aux_sym_1288.max h.aux_sym_2 (aux_sym_1288.aux_decl_213 fun k => (h.aux_decl_290 (Equiv.swap 0 k)).aux_sym_7353)).pow 14).mono
      (by push_cast; omega), pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h.aux_ne_zero_lem_699)
      (le_max_left _ _)))⟩

end R

end AuxNs5711

theorem AuxNs5711 : auxDef_12683 := by
  intro K F _ _ _ _ _ D u h_step_2799 w δ v n e a hP he ha hD hδ h_step_26621 h_step_8076
  have aux_sym_6589 : ∀ g, aux_sym_6360 (v g) = 0 := hP.1
  have hmem : ∀ g ∈ aux_sym_1281 D δ u, aux_sym_9748 (w g) = aux_sym_9748 (v g) := fun g hg =>
    (h_step_8076 g (AuxNs5711.mem_of_list_lem_34 hg)).1
  have hx : ∀ x y, x ∈ aux_sym_1281 D δ u → y ∈ aux_sym_1281 D δ u → y ≠ 0 → w (x / y) ≤ 1 → v (x / y) ≤ 1 :=
    fun x y hx hy hy0 => (h_step_8076 _ (AuxNs5711.mem_of_list_lem_55 hx hy hy0)).2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    rwa [map_ofNat] at this
  have aux_sym_3142 : aux_sym_9748 (v 2) = 0 := by have := hP.2 2; rwa [map_ofNat] at this
  obtain ⟨aux_sym_5827, -, h_step_26083⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  obtain ⟨aux_sym_10603, -, h_step_9721⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (u i))
  have lw : ∀ i, aux_sym_9748 (v (u aux_sym_5827)) ≤ aux_sym_9748 (v (u i)) := fun i => by
    have hle : w (u i) ≤ w (u aux_sym_5827) := by
      rw [← h_step_26083]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have h1 : w (u i / u aux_sym_5827) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr (h_step_2799.ne aux_sym_5827)))]; exact hle
    have := AuxNs5711.aux_le_lem_6487 v aux_sym_6589 (div_ne_zero (h_step_2799.ne i) (h_step_2799.ne aux_sym_5827))
      (hx _ _ (AuxNs5711.aux_lem_7351 D δ u i) (AuxNs5711.aux_lem_7351 D δ u aux_sym_5827) (h_step_2799.ne aux_sym_5827) h1)
    rw [AuxNs5711.aux_eq_lem_7688 v (h_step_2799.ne i) (h_step_2799.ne aux_sym_5827)] at this; omega
  have lv : ∀ i, aux_sym_9748 (v (u aux_sym_10603)) ≤ aux_sym_9748 (v (u i)) := fun i => by
    have hle : v (u i) ≤ v (u aux_sym_10603) := by
      rw [← h_step_9721]; exact Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
    exact AuxNs5711.aux_le_lem_10182 ((v.ne_zero_iff).mpr (h_step_2799.ne i)) (by rw [aux_sym_6589, aux_sym_6589]) hle
  have h_step_48919 : aux_sym_9748 (aux_sym_4 v u) = aux_sym_9748 (aux_sym_4 w u) := by
    unfold AuxNs3564.aux_sym_4; rw [h_step_26083, h_step_9721, hmem _ (AuxNs5711.aux_lem_7351 D δ u aux_sym_5827)]
    have := lw aux_sym_10603; have := lv aux_sym_5827; omega
  have G : AuxNs5711.aux_sym_8606 v w D δ n e a (aux_sym_9748 (aux_sym_4 w u)) u :=
    { aux_sym_6589 := aux_sym_6589, aux_sym_3958 := h_step_2799, he := he, ha := ha, hD := hD, hδ := hδ, h2 := h2, aux_sym_3142 := aux_sym_3142
      t1 := fun i => hmem _ (AuxNs5711.aux_lem_7351 D δ u i)
      t2 := fun i j => hmem _ (AuxNs5711.aux_mem_lem_28 D δ u i j)
      aux_sym_9222 := fun i j => hmem _ (AuxNs5711.aux_mem_lem_2372 D δ u i j)
      aux_sym_8421 := fun i j k => hmem _ (AuxNs5711.aux_lem_21984 D δ u i j k)
      x1 := fun i j => hx _ _ (AuxNs5711.aux_lem_7351 D δ u i) (AuxNs5711.aux_lem_7351 D δ u j) (h_step_2799.ne j)
      aux_sym_9368 := fun i j k =>
        hx _ _ (AuxNs5711.aux_mem_lem_28 D δ u i j) (AuxNs5711.aux_lem_7351 D δ u k) (h_step_2799.ne k)
      hnA := rfl
      ord := fun i => by have := h_step_26621 i; unfold aux_sym_6426.aux_sym_61 at this; rwa [h_step_48919] at this }
  obtain ⟨h1, h0⟩ := G.aux_sym_5734 (fun t _ => hmem _ (AuxNs5711.aux_mem_lem_2334 D δ u t))
  rcases h1 with h1 | h1
  · exact absurd h1 h0
  · omega

end aux_sym_5167.aux_sym_6426
