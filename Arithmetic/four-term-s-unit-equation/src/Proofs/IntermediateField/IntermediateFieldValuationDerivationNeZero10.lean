import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation34

noncomputable section

namespace aux_sym_5167.AuxNs899

open Classical aux_sym_5167.AuxNs3564 Polynomial IntermediateField Module

namespace aux_sym_1598

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := aux_sym_6360 x + aux_sym_9748 x * s

lemma aux_ne_zero_lem_10 (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma aux_eq_lem_14351 (a : ℝ) (n : ℤ) : aux_sym_6360 (mk a n) = a := by
  simp [aux_sym_6360, mk]

lemma aux_lem_11150 (a : ℝ) (n : ℤ) : aux_sym_9748 (mk a n) = n := by
  simp [aux_sym_9748, mk]

lemma aux_sym_10709 {x : Γ} (hx : x ≠ 0) : x = mk (aux_sym_6360 x) (aux_sym_9748 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [aux_sym_6360, aux_sym_9748, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma aux_lem_581 (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma aux_iff_lem_43 {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma aux_iff_lem_9 {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma aux_sym_291 : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma aux_lem_10854 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  rw [aux_sym_10709 hx, aux_sym_10709 hy, aux_lem_581, aux_eq_lem_14351, aux_eq_lem_14351, aux_eq_lem_14351]

lemma aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  rw [aux_sym_10709 hx, aux_sym_10709 hy, aux_lem_581, aux_lem_11150, aux_lem_11150, aux_lem_11150]

lemma aux_eq_lem_11772 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, aux_lem_10854 hx hy, aux_lem_10337 hx hy]; push_cast; ring

lemma aux_lem_4047 (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [aux_lem_581, aux_sym_291]; simp

lemma aux_eq_lem_9107 {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [aux_sym_10709 hx, aux_lem_4047]; simp only [E, aux_eq_lem_14351, aux_lem_11150]; push_cast; ring

lemma aux_iff_lem_1921 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_9748 x = aux_sym_9748 y) : x ≤ y ↔ aux_sym_6360 x ≤ aux_sym_6360 y := by
  rw [aux_sym_10709 hx, aux_sym_10709 hy, aux_iff_lem_43, aux_eq_lem_14351, aux_eq_lem_14351, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma aux_iff_lem_839 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_9748 x = aux_sym_9748 y) : x < y ↔ aux_sym_6360 x < aux_sym_6360 y := by
  rw [← not_le, ← not_le, aux_iff_lem_1921 hy hx h.symm]

lemma aux_iff_lem_825 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_9748 x = aux_sym_9748 y) : x = y ↔ aux_sym_6360 x = aux_sym_6360 y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [aux_sym_10709 hx, aux_sym_10709 hy, h, h']

lemma eventually_lt_lem_4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [aux_sym_10709 hx, aux_sym_10709 hy, aux_iff_lem_9] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (aux_sym_6360 y - aux_sym_6360 x) + ((aux_sym_9748 y : ℝ) - aux_sym_9748 x) * s)
        (nhds 0) (nhds ((aux_sym_6360 y - aux_sym_6360 x) + ((aux_sym_9748 y : ℝ) - aux_sym_9748 x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < aux_sym_6360 y - aux_sym_6360 x + ((aux_sym_9748 y : ℝ) - aux_sym_9748 x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((aux_sym_9748 x : ℝ) - aux_sym_9748 y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma aux_eq_lem_503 {x : Γ} (hx : x ≠ 0) : aux_sym_6360 x⁻¹ = - aux_sym_6360 x := by
  rw [aux_sym_10709 hx, aux_lem_4047, aux_eq_lem_14351, aux_eq_lem_14351]

lemma aux_eq_lem_4225 {x : Γ} (hx : x ≠ 0) : aux_sym_9748 x⁻¹ = - aux_sym_9748 x := by
  rw [aux_sym_10709 hx, aux_lem_4047, aux_lem_11150, aux_lem_11150]

lemma aux_eq_lem_11043 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => rw [pow_zero, aux_sym_291, aux_lem_11150]; simp
  | succ n ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ aux_sym_6360 γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma norm_log_lem {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, aux_eq_lem_14351 _ _⟩

lemma aux_lem_319 : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [aux_sym_291, aux_eq_lem_14351]; simp⟩

lemma aux_lem_585 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [aux_lem_10854 hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma aux_sym_63 {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [aux_eq_lem_503 hx, e, norm_inv, Real.log_inv]⟩

lemma aux_lem_531 {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact aux_lem_319
  | succ n ih => rw [pow_succ]; exact aux_lem_585 (pow_ne_zero _ hx) hx ih h1

lemma aux_sym_4268 (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma norm_lt_lem_12 : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma aux_sym_80 : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma norm_lt_lem_8 (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 norm_lt_lem_12, aux_sym_80⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_lt_lem_12 (p := p)) hr
  have aux_sym_6804 : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [aux_sym_80 (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero aux_sym_6804)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [aux_sym_80 (p := p)]

variable (p) in
def aux_sym_6440 : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (aux_sym_6440 p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := norm_lt_lem_8 (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma eventually_norm_lt_lem {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in aux_sym_6440 p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma tendsto_filter_lem_8 : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (aux_sym_6440 p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [eventually_norm_lt_lem (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma aux_lem_29810 (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in aux_sym_6440 p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, h_step_6494⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (h_step_6494 ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

local notation "ι" => algebraMap (PadicAlgCl p) F

def aux_sym_6549 (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def aux_sym_425 (H : AuxStruct28 D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (aux_sym_6549 b c σ)

def aux_sym_7740 (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma of_norm_lem_33 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : aux_sym_7570 c 0 (aux_sym_6549 b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [aux_sym_6549, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [aux_sym_6549, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [aux_sym_6549, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma norm_log_eq_lem_9 {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖aux_sym_6549 b c σ‖ = E (aux_sym_7740 b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [aux_sym_6549, aux_sym_7740, Bool.false_eq_true, ite_false, norm_div, E, aux_eq_lem_14351, aux_lem_11150]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [aux_sym_6549, aux_sym_7740, E, aux_eq_lem_14351, aux_lem_11150]

lemma aux_eq_lem_12479 (H : AuxStruct28 D z c) {ρ : PadicAlgCl p} (hA : aux_sym_7570 c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (ι ρ) := by
  have h := H.aux_sym_3533 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ (ι ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma coeff_aeval_eq_lem_6 (H : AuxStruct28 D z c) {ρ : PadicAlgCl p} (hA : aux_sym_7570 c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ (ι (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_step_39170 : (ι ρ) ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h := H.aux_sym_3533 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - ι 0) / ι ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, aux_eq_lem_12479 H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def aux_decl_578 (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in aux_sym_6440 p, aux_sym_6360 (aux_sym_425 H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma eventually_lem_7 : ∀ᶠ σ in aux_sym_6440 p, aux_sym_7570 c 0 (aux_sym_6549 b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [eventually_norm_lt_lem H.thin] with σ hσ
  exact ⟨of_norm_lem_33 hb hσ.1 hσ.2, hσ.1⟩

lemma aux_ne_zero_lem_91 {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : aux_sym_425 H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma aux_eq_zero_lem_436 (σ : PadicAlgCl p) (g : F) : aux_sym_9748 (aux_sym_425 H b σ g) = 0 := H.real _ _ g

lemma eventually_lt_lem_2 {g h : F} {γ γ' : Γ} (hg : aux_decl_578 H b g γ) (hh : aux_decl_578 H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ g < aux_sym_425 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, tendsto_filter_lem_8.eventually (eventually_lt_lem_4 hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [aux_iff_lem_839 (aux_ne_zero_lem_91 H hg.1) (aux_ne_zero_lem_91 H hh.1) (by rw [aux_eq_zero_lem_436, aux_eq_zero_lem_436]), h1, h2]
  exact h3

lemma eventually_eq_lem_17 {g h : F} {γ : Γ} (hg : aux_decl_578 H b g γ) (hh : aux_decl_578 H b h γ) :
    ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ g = aux_sym_425 H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [aux_iff_lem_825 (aux_ne_zero_lem_91 H hg.1) (aux_ne_zero_lem_91 H hh.1) (by rw [aux_eq_zero_lem_436, aux_eq_zero_lem_436]), h1, h2]

lemma eventually_le_lem_41 {g h : F} {γ γ' : Γ} (hg : aux_decl_578 H b g γ) (hh : aux_decl_578 H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ g ≤ aux_sym_425 H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (eventually_lt_lem_2 H hg hh hlt).mono fun _ h => h.le
  · exact (eventually_eq_lem_17 H hg hh).mono fun _ h => h.le

lemma aux_eq_lem_12401 {g : F} {γ γ' : Γ} (h1 : aux_decl_578 H b g γ) (h2 : aux_decl_578 H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (eventually_lt_lem_2 H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (eventually_lt_lem_2 H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma norm_log_lem_5 {t : PadicAlgCl p} (ht : t ≠ 0) :
    aux_decl_578 H b (ι t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(_root_.map_ne_zero _).mpr ht, aux_ne_zero_lem_10 _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [aux_sym_425, H.norm, E, aux_eq_lem_14351, aux_lem_11150]; simp

include hb in
lemma aux_lem_11240 : aux_decl_578 H b z (aux_sym_7740 b c) := by
  have key : ∀ᶠ σ in aux_sym_6440 p, aux_sym_6360 (aux_sym_425 H b σ z) = E (aux_sym_7740 b c) (Real.log ‖σ‖) := by
    filter_upwards [eventually_lem_7 H hb] with σ hσ
    simp only [aux_sym_425]; rw [aux_eq_lem_12479 H hσ.1, H.norm, norm_log_eq_lem_9 hb hσ.2]
  refine ⟨?_, by unfold aux_sym_7740; split <;> exact aux_ne_zero_lem_10 _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (eventually_lem_7 H hb).exists
  have := aux_eq_lem_12479 H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hσ.1.2.1) this.symm

lemma aux_lem_10478 {g h : F} {γ γ' : Γ} (hg : aux_decl_578 H b g γ) (hh : aux_decl_578 H b h γ') :
    aux_decl_578 H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, aux_lem_10854 (aux_ne_zero_lem_91 H hg.1) (aux_ne_zero_lem_91 H hh.1), h1, h2, aux_eq_lem_11772 hg.2.1 hh.2.1]

lemma aux_lem_21010 {g : F} {γ : Γ} (hg : aux_decl_578 H b g γ) : aux_decl_578 H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, aux_eq_lem_503 (aux_ne_zero_lem_91 H hg.1), h1, aux_eq_lem_9107 hg.2.1]

lemma aux_lem_9734 : aux_decl_578 H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, aux_sym_291]; simp [E, aux_eq_lem_14351, aux_lem_11150]

lemma aux_lem_27314 {g : F} {γ : Γ} (hg : aux_decl_578 H b g γ) (n : ℕ) : aux_decl_578 H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact aux_lem_9734 H
  | succ n ih => simp only [pow_succ]; exact aux_lem_10478 H ih hg

lemma of_eventually_finset_lem {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, aux_decl_578 H b (y n) (γ n))
    (hx : ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ x = s.sup fun n => aux_sym_425 H b σ (y n)) :
    aux_decl_578 H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have aux_sym_398 : ∀ᶠ σ in aux_sym_6440 p, ∀ n ∈ s, aux_sym_425 H b σ (y n) ≤ aux_sym_425 H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      eventually_le_lem_41 H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ x = aux_sym_425 H b σ (y m) := by
    filter_upwards [hx, aux_sym_398] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => aux_sym_425 H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact aux_ne_zero_lem_91 H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma aux_lem_33170 (hb : b = false → c ≠ 0) : Val (p := p) (aux_sym_7740 b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [aux_sym_7740, aux_eq_lem_14351]⟩
  · exact ⟨1, one_ne_zero, by simp [aux_sym_7740, aux_eq_lem_14351]⟩

lemma aux_ne_zero_lem_263 : aux_sym_7740 b c ≠ 0 := by unfold aux_sym_7740; split <;> exact aux_ne_zero_lem_10 _ _

def aux_sym_6909 (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * aux_sym_7740 b c ^ n

include hb in
lemma aeval_lem_51 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : aux_decl_578 H b (aeval z P) (aux_sym_6909 b c P) := by
  refine of_eventually_finset_lem H P.support (nonempty_support_iff.mpr hP) (fun n => ι (P.coeff n) * z ^ n) _
    (fun n hn => aux_lem_10478 H (norm_log_lem_5 H (Polynomial.mem_support_iff.mp hn))
      (aux_lem_27314 H (aux_lem_11240 H hb) n)) ?_
  filter_upwards [eventually_lem_7 H hb] with σ hσ
  exact coeff_aeval_eq_lem_6 H hσ.1 P

include hb in
lemma aux_lem_11086 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (aux_sym_6909 b c P) :=
  aux_sym_4268 _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    aux_lem_585 (aux_ne_zero_lem_10 _ _) (pow_ne_zero _ aux_ne_zero_lem_263)
      (norm_log_lem (Polynomial.mem_support_iff.mp hn)) (aux_lem_531 aux_ne_zero_lem_263 (aux_lem_33170 hb) n)

include hb in
lemma aux_exists_lem_497 {g : F} (hg : g ≠ 0) : ∃ γ, aux_decl_578 H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_step_6593, h_step_41279⟩ := (eventually_lem_7 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_step_41279.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_step_41279.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_step_24134
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : aux_decl_578 H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [eventually_lem_7 H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : aux_sym_425 H b σ u = 1 := by
      simp only [aux_sym_425]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', aux_sym_291]; simp [E, aux_eq_lem_14351, aux_lem_11150]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [h_step_24134]; field_simp
  refine ⟨1 * aux_sym_6909 b c P * (aux_sym_6909 b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact aux_lem_10478 H (aux_lem_10478 H hu (aeval_lem_51 H hb hP)) (aux_lem_21010 H (aeval_lem_51 H hb hQ))
  · have hP0 := (aeval_lem_51 H hb hP).2.1
    have h_step_17208 := (aeval_lem_51 H hb hQ).2.1
    exact aux_lem_585 (mul_ne_zero one_ne_zero hP0) (inv_ne_zero h_step_17208)
      (aux_lem_585 one_ne_zero hP0 aux_lem_319 (aux_lem_11086 hb hP)) (aux_sym_63 h_step_17208 (aux_lem_11086 hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def aux_sym_8 (g : F) : Γ := if h : ∃ γ, aux_decl_578 H b g γ then h.choose else 0

include hb in
lemma aux_lem_18556 {g : F} (hg : g ≠ 0) : aux_decl_578 H b g (aux_sym_8 H b g) := by
  have h : ∃ γ, aux_decl_578 H b g γ := let ⟨γ, h, _⟩ := aux_exists_lem_497 H hb hg; ⟨γ, h⟩
  simp only [aux_sym_8, h, dite_true]; exact h.choose_spec

lemma aux_lem_22470 : aux_sym_8 H b 0 = 0 := by
  have : ¬ ∃ γ, aux_decl_578 H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [aux_sym_8, this, dite_false]

include hb in
lemma aux_eq_lem_5105 {g : F} {γ : Γ} (h : aux_decl_578 H b g γ) : aux_sym_8 H b g = γ :=
  aux_eq_lem_12401 H (aux_lem_18556 H hb h.1) h

include hb in
lemma le_of_eventually_lem_4 {x y : F} (h : ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ x ≤ aux_sym_425 H b σ y) :
    aux_sym_8 H b x ≤ aux_sym_8 H b y := by
  by_cases hx : x = 0
  · rw [hx, aux_lem_22470]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (aux_ne_zero_lem_91 H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (eventually_lt_lem_2 H (aux_lem_18556 H hb hy) (aux_lem_18556 H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma lt_of_eventually_lem_2 {x y : F} (h : ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ x < aux_sym_425 H b σ y) :
    aux_sym_8 H b x < aux_sym_8 H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, aux_lem_22470]; exact zero_lt_iff.mpr (aux_lem_18556 H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (eventually_le_lem_41 H (aux_lem_18556 H hb hy) (aux_lem_18556 H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma eventually_le_lem {x y : F} (h : aux_sym_8 H b x ≤ aux_sym_8 H b y) :
    ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ x ≤ aux_sym_425 H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [aux_lem_22470, le_zero_iff] at h; exact absurd h (aux_lem_18556 H hb hx).2.1
  exact eventually_le_lem_41 H (aux_lem_18556 H hb hx) (aux_lem_18556 H hb hy) h

variable (b) in
include hb in
def aux_sym_5312 : Valuation F Γ where
  toFun := aux_sym_8 H b
  map_zero' := aux_lem_22470 H
  map_one' := aux_eq_lem_5105 H hb (aux_lem_9734 H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, aux_lem_22470]
    by_cases hh : h = 0
    · simp [hh, aux_lem_22470]
    exact aux_eq_lem_5105 H hb (aux_lem_10478 H (aux_lem_18556 H hb hg) (aux_lem_18556 H hb hh))
  map_add_le_max' g h := by
    rcases le_total (aux_sym_8 H b g) (aux_sym_8 H b h) with hgh | hgh
    · refine le_trans (le_of_eventually_lem_4 H hb ?_) (le_max_right _ _)
      filter_upwards [eventually_le_lem H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (le_of_eventually_lem_4 H hb ?_) (le_max_left _ _)
      filter_upwards [eventually_le_lem H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma aux_eq_lem_5016 (g : F) : aux_sym_5312 H b hb g = aux_sym_8 H b g := rfl

lemma aux_lem_27958 {t : PadicAlgCl p} (ht : t ≠ 0) : aux_sym_5312 H b hb (ι t) = mk (Real.log ‖t‖) 0 :=
  aux_eq_lem_5105 H hb (norm_log_lem_5 H ht)

lemma aux_eq_lem_2060 : aux_sym_5312 H b hb z = aux_sym_7740 b c := aux_eq_lem_5105 H hb (aux_lem_11240 H hb)

lemma coeff_aeval_eq_lem_4 {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    aux_sym_5312 H b hb (aeval z P) = P.support.sup fun n => aux_sym_5312 H b hb (ι (P.coeff n)) * aux_sym_5312 H b hb z ^ n := by
  rw [aux_eq_lem_5016, aux_eq_lem_5105 H hb (aeval_lem_51 H hb hP), aux_sym_6909]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [aux_lem_27958 H hb (Polynomial.mem_support_iff.mp hn), aux_eq_lem_2060]

lemma aux_ne_zero_lem_824 : aux_sym_9748 (aux_sym_7740 b c) ≠ 0 := by
  unfold aux_sym_7740; split <;> simp [aux_lem_11150]

lemma aeval_lt_lem_4 {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : aux_sym_5312 H b hb (aeval z P) ≤ aux_sym_5312 H b hb (aeval z Q)) :
    ∃ t, aux_sym_5312 H b hb (aeval z P - ι t * aeval z Q) < aux_sym_5312 H b hb (aeval z Q) := by
  set W := aux_sym_5312 H b hb with hW
  have h_step_6538 : W (aeval z Q) ≠ 0 := by
    rw [hW, aux_eq_lem_5016, aux_eq_lem_5105 H hb (aeval_lem_51 H hb hQ)]; exact (aeval_lem_51 H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, aux_eq_lem_2060]; exact aux_ne_zero_lem_263
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W (ι (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have h_step_49126 : W (aeval z Q) = W (ι (Q.coeff j)) * W z ^ j := by
    rw [hW, coeff_aeval_eq_lem_4 H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W (ι (Q.coeff n)) * W z ^ n) hj)
  have aux_sym_5917 : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, coeff_aeval_eq_lem_4 H hb hR]
    exact Finset.le_sup (f := fun n => W (ι (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have h_step_48992 : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have aux_sym_9943 : 0 < W (ι (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr h_step_48992))
  set t := P.coeff j / Q.coeff j with h_step_26333
  have ht : W (ι t) ≤ 1 := by
    have h1 := aux_sym_5917 P j
    rw [heq, h_step_49126, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : ι (P.coeff j) = ι t * ι (Q.coeff j) := by
      rw [← map_mul, h_step_26333, div_mul_cancel₀ _ h_step_48992]
    rw [e, map_mul] at h1
    have h2 : W (ι t) * W (ι (Q.coeff j)) ≤ 1 * W (ι (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ aux_sym_9943).mp h2
  set R := P - C t * Q with h_step_42806
  have h_step_10338 : aeval z R = aeval z P - ι t * aeval z Q := by
    simp [h_step_42806, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← h_step_10338]
  by_cases h_step_12408 : R = 0
  · rw [h_step_12408, map_zero, map_zero]; exact zero_lt_iff.mpr h_step_6538
  have h_step_12338 : ∀ n ∈ R.support, W (ι (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have h_step_36023 : ι (R.coeff n) = ι (P.coeff n) - ι t * ι (Q.coeff n) := by
      rw [h_step_42806, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [h_step_42806, coeff_sub, coeff_C_mul, h_step_26333, div_mul_cancel₀ _ h_step_48992, sub_self]
    have hA : W (ι (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ aux_sym_5917 P n
    have hB : W (ι t * ι (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (aux_sym_5917 Q n)
    have hle' : W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [h_step_36023]
      rcases le_total (W (ι (P.coeff n))) (W (ι t * ι (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W (ι (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hn')
    have aux_sym_1338 := congrArg aux_sym_9748 h
    rw [h_step_49126, aux_lem_10337 hc0 (pow_ne_zero _ hz), aux_lem_10337 aux_sym_9943.ne' (pow_ne_zero _ hz),
      aux_eq_lem_11043 hz, aux_eq_lem_11043 hz, hW, aux_lem_27958 H hb hn', aux_lem_27958 H hb h_step_48992, aux_lem_11150, aux_lem_11150,
      aux_eq_lem_2060] at aux_sym_1338
    have := aux_ne_zero_lem_824 (b := b) (c := c)
    simp only [zero_add] at aux_sym_1338
    exact_mod_cast mul_right_cancel₀ this aux_sym_1338
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr h_step_12408)
    (fun n => W (ι (R.coeff n)) * W z ^ n)
  rw [hW, coeff_aeval_eq_lem_4 H hb h_step_12408, ← hW, e]
  exact h_step_12338 m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AuxStruct28 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

lemma le_of_eventually_lem_6 {x y : F} (h : ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ x ≤ aux_sym_425 H b σ y) :
    aux_sym_5312 H b hb x ≤ aux_sym_5312 H b hb y := le_of_eventually_lem_4 H hb h

lemma eventually_le_lem_10 {x y : F} (h : aux_sym_5312 H b hb x ≤ aux_sym_5312 H b hb y) :
    ∀ᶠ σ in aux_sym_6440 p, aux_sym_425 H b σ x ≤ aux_sym_425 H b σ y := eventually_le_lem H hb h

lemma aux_decl_831 (g : F) (hg1 : aux_sym_5312 H b hb g ≤ 1) : ∃ t, aux_sym_5312 H b hb (g - ι t) < 1 := by
  set W := aux_sym_5312 H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_step_6593, h_step_41279⟩ := (eventually_lem_7 H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_step_41279.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_step_41279.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_step_24134
  have hu1 : W (u - 1) < 1 := by
    have := lt_of_eventually_lem_2 H hb (x := u - 1) (y := 1)
      (by filter_upwards [eventually_lem_7 H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (aux_eq_lem_5105 H hb (aux_lem_9734 H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [h_step_24134]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have h_step_6538 : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ h_step_6538).mpr hPQ
    rwa [div_mul_cancel₀ _ h_step_6538.ne', one_mul] at this
  obtain ⟨t, ht⟩ := aeval_lt_lem_4 H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - ι t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - ι t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ h_step_6538, one_mul]; exact ht

end

end aux_sym_1598


theorem aux_sym_1598 : aux_decl_610 := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨aux_sym_1598.aux_sym_5312 H.toAuxStruct28 b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := aux_sym_1598.aux_lem_29810 _
      ((aux_sym_1598.aux_lem_18556 H.toAuxStruct28 hb hg).2.2.and (aux_sym_1598.eventually_lem_7 H.toAuxStruct28 hb))
    refine ⟨r, hr, fun ρ hA h_step_37628 => ?_⟩
    have h_step_30987 : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have h_step_22640 : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr h_step_22640)).mpr h_step_30987
      · exact hA.2.2.1
    have e : aux_sym_1598.aux_sym_6549 b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [aux_sym_1598.aux_sym_6549, div_div_cancel₀ (hb rfl)]
      · simp [aux_sym_1598.aux_sym_6549]
    have h := (hP _ h_step_37628 hσ1).1
    simp only [aux_sym_1598.aux_sym_425, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in aux_sym_1598.aux_sym_6440 p,
        aux_sym_49 p (aux_sym_1598.aux_sym_425 H.toAuxStruct28 b σ) (H.δ 0) := by
      filter_upwards [aux_sym_1598.eventually_lem_7 H.toAuxStruct28 hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (aux_sym_1598.aux_sym_5312 H.toAuxStruct28 b hb g) (aux_sym_1598.aux_sym_5312 H.toAuxStruct28 b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine aux_sym_1598.le_of_eventually_lem_6 H.toAuxStruct28 hb ?_
        filter_upwards [hap, aux_sym_1598.eventually_le_lem_10 H.toAuxStruct28 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine aux_sym_1598.le_of_eventually_lem_6 H.toAuxStruct28 hb ?_
        filter_upwards [hap, aux_sym_1598.eventually_le_lem_10 H.toAuxStruct28 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine aux_sym_1598.le_of_eventually_lem_6 H.toAuxStruct28 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine aux_sym_1598.le_of_eventually_lem_6 H.toAuxStruct28 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [aux_sym_6360]
    · obtain ⟨γ, hγ, t, ht, e⟩ := aux_sym_1598.aux_exists_lem_497 H.toAuxStruct28 hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [aux_sym_1598.aux_eq_lem_5016, aux_sym_1598.aux_eq_lem_5105 H.toAuxStruct28 hb hγ, e]
  · exact fun g hg => aux_sym_1598.aux_decl_831 H.toAuxStruct28 hb g hg

end aux_sym_5167.AuxNs899
