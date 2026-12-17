import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs6071

variable {F : Type} [Field F]

def aux_sym_5412 (L : List F) (B : ℕ) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i}

lemma ne_zero_of_list_lem_4 {L : List F} {B : ℕ} {g : F} (hg : g ∈ aux_sym_5412 L B) : g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h

lemma subset_of_list_lem_2 {L : List F} {B B' : ℕ} (h : B ≤ B') : aux_sym_5412 L B ⊆ aux_sym_5412 L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩

lemma subset_of_list_lem_3 {L : List F} {B : ℕ} (h : B ≤ 400) : aux_sym_5412 L B ⊆ auxDef_1897 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩

lemma mem_of_list_lem_27 (L : List F) : (1 : F) ∈ aux_sym_5412 L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩

lemma mem_of_list_lem_14 {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) : x ∈ aux_sym_5412 L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have : j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma mem_of_list_lem_6 {L : List F} {aux_sym_10729 aux_sym_7296 : ℕ} {g h : F} (hg : g ∈ aux_sym_5412 L aux_sym_10729) (hh : h ∈ aux_sym_5412 L aux_sym_7296) :
    g * h ∈ aux_sym_5412 L (aux_sym_10729 + aux_sym_7296) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

lemma mem_of_list_lem_72 {L : List F} {B : ℕ} {g : F} (hg : g ∈ aux_sym_5412 L B) : g⁻¹ ∈ aux_sym_5412 L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

variable (L : List F) (w w' : Valuation F Γ)

def R (B : ℕ) (x x' : Γ) : Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ aux_sym_5412 L B, x = w g ∧ x' = w' g

def auxDef_8454 : Prop := ∀ g ∈ auxDef_1897 400 L, (w g ≤ 1 ↔ w' g ≤ 1)

variable {L w w'}

lemma aux_lem_22936 {B B' : ℕ} (h : B ≤ B') {x x' : Γ} (hx : R L w w' B x x') : R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, subset_of_list_lem_2 h hg, rfl, rfl⟩

lemma aux_lem_7785 : R L w w' 0 1 1 := Or.inr ⟨1, mem_of_list_lem_27 L, by simp, by simp⟩

lemma aux_lem_30716 {x : F} (hx : x ∈ L) : R L w w' 1 (w x) (w' x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, mem_of_list_lem_14 hx h0, rfl, rfl⟩

lemma aux_lem_500 {aux_sym_10729 aux_sym_7296 : ℕ} {x x' y y' : Γ} (hx : R L w w' aux_sym_10729 x x') (hy : R L w w' aux_sym_7296 y y') :
    R L w w' (aux_sym_10729 + aux_sym_7296) (x * y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g * h, mem_of_list_lem_6 hg hh, by simp, by simp⟩

lemma aux_lem_22022 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, mem_of_list_lem_72 hg, by simp, by simp⟩

lemma aux_lem_12277 {aux_sym_10729 aux_sym_7296 : ℕ} {x x' y y' : Γ} (hx : R L w w' aux_sym_10729 x x') (hy : R L w w' aux_sym_7296 y y') :
    R L w w' (aux_sym_10729 + aux_sym_7296) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact aux_lem_500 hx (aux_lem_22022 hy)

lemma aux_lem_26723 {B : ℕ} {x x' : Γ} (n : ℕ) (hx : R L w w' B x x') :
    R L w w' (n * B) (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using (aux_lem_7785 : R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact aux_lem_500 ih hx

lemma aux_sym_8734 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [ne_zero_of_list_lem_4 hg]

lemma aux_sym_11018 (hA : auxDef_8454 L w w') {aux_sym_10729 aux_sym_7296 : ℕ} (hB : aux_sym_10729 + aux_sym_7296 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' aux_sym_10729 x x') (hy : R L w w' aux_sym_7296 y y') : x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [ne_zero_of_list_lem_4 hg]
  have h0 := ne_zero_of_list_lem_4 hh
  have key := hA (g * h⁻¹) (subset_of_list_lem_3 hB (mem_of_list_lem_6 hg (mem_of_list_lem_72 hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key

lemma aux_iff_lem_1890 (hA : auxDef_8454 L w w') {aux_sym_10729 aux_sym_7296 : ℕ} (hB : aux_sym_10729 + aux_sym_7296 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' aux_sym_10729 x x') (hy : R L w w' aux_sym_7296 y y') : x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, aux_sym_11018 hA (by omega) hy hx]

lemma aux_sym_3438 (hA : auxDef_8454 L w w') {aux_sym_10729 aux_sym_7296 : ℕ} (hB : aux_sym_10729 + aux_sym_7296 ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' aux_sym_10729 x x') (hy : R L w w' aux_sym_7296 y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, aux_sym_11018 hA hB hx hy, aux_sym_11018 hA (by omega) hy hx]

lemma aux_lem_16296 {B : ℕ} {x x' y y' : Γ} (hxy : x ≤ y ↔ x' ≤ y')
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx

lemma aux_lem_18035 (hA : auxDef_8454 L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') :=
  aux_lem_16296 (aux_sym_11018 hA hB hx hy) hx hy

lemma aux_lem_12597 (hA : auxDef_8454 L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (min x y) (min x' y') := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((aux_sym_11018 hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((aux_sym_11018 hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy

lemma aux_lem_29565 (hA : auxDef_8454 L w w') {B : ℕ} (hB : B + B ≤ 400) {ι : Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf : ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle : ∀ d, f' d ≤ f' c := fun d =>
    (aux_sym_11018 hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c

lemma aux_lem_16872 {B : ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') {a a' b b' : Γ}
    (ha : R L w w' B a a') (hb : R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h : p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb

lemma prod_lem_102 {B : ℕ} (f f' : Fin 4 → Γ) (hf : ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B + B + B + B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact aux_lem_500 (aux_lem_500 (aux_lem_500 (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma aux_eq_lem_184 {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a ↔ Q a) (h : ∃ a, P a)
    (h' : ∃ a, Q a) : h.choose = h'.choose := by
  have : P = Q := funext fun a => propext (hPQ a)
  subst this; rfl

section h_step_27459

variable {K : Type} [Field K] [Algebra K F]

def AuxStruct77 (D : Derivation K F F) (δ : F → F) (L : List F) (v : Fin 4 → F) : Prop :=
  ∀ i j k, v i ∈ L ∧ v i + v j ∈ L ∧ aux_sym_165 D (v i / v j) ∈ L ∧ aux_sym_4775 D δ (v i / v k) (v j / v k) ∈ L

variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}

lemma AuxStruct77.comp {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v) (f : Fin 4 → Fin 4) : AuxStruct77 D δ L (v ∘ f) :=
  fun i j k => aux_sym_6589 (f i) (f j) (f k)

lemma AuxStruct77.aux_sym_7863 {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v) (i : Fin 3) : AuxStruct77 D δ L (aux_sym_7863 i v) :=
  aux_sym_6589.comp (Equiv.swap 1 i.succ)

omit [Field F] in
lemma aux_eq_lem_10592 (v : Fin 4 → F) : aux_sym_648 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

lemma AuxStruct77.aux_sym_648 {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v) : AuxStruct77 D δ L (aux_sym_648 v) := by
  rw [aux_eq_lem_10592]; exact aux_sym_6589.comp _

variable (hA : auxDef_8454 L w w') {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v)
include hA aux_sym_6589

lemma aux_lem_9775 : R L w w' 1 (aux_sym_4 w v) (aux_sym_4 w' v) := by
  unfold aux_sym_4; exact aux_lem_29565 hA (by norm_num) _ _ fun i => aux_lem_30716 (aux_sym_6589 i i i).1

lemma aux_lem_30906 (i j : Fin 4) : R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact aux_lem_22936 (by norm_num) (aux_lem_12277 (aux_lem_500 (aux_lem_500 (aux_lem_30716 (aux_sym_6589 i j i).1) (aux_lem_30716 (aux_sym_6589 j i i).1))
    (aux_lem_26723 7 (aux_lem_30716 (aux_sym_6589 i j i).2.2.1))) (aux_lem_26723 2 (aux_lem_9775 hA aux_sym_6589)))

lemma aux_lem_18537 : R L w w' 11 (aux_sym_2 D w v) (aux_sym_2 D w' v) := by
  unfold aux_sym_2; exact aux_lem_29565 hA (by norm_num) _ _ fun c => aux_lem_30906 hA aux_sym_6589 c.1 c.2

lemma aux_lem_7419 : R L w w' 11 (aux_sym_6 D w v) (aux_sym_6 D w' v) := by
  unfold aux_sym_6; exact aux_lem_18035 hA (by norm_num) (aux_lem_30906 hA aux_sym_6589 0 1) (aux_lem_30906 hA aux_sym_6589 2 3)

lemma aux_lem_9996 : R L w w' 15 (aux_sym_7353 D w δ v) (aux_sym_7353 D w' δ v) := by
  unfold aux_sym_7353; simp only [map_mul, map_pow, map_prod]
  exact aux_lem_22936 (by norm_num) (aux_lem_12277 (aux_lem_500 (prod_lem_102 _ _ fun i => aux_lem_30716 (aux_sym_6589 i i i).1)
    (aux_lem_26723 7 (aux_lem_30716 (aux_sym_6589 1 2 3).2.2.2))) (aux_lem_26723 4 (aux_lem_9775 hA aux_sym_6589)))

lemma aux_lem_32962 : R L w w' 2 (aux_sym_43 w v) (aux_sym_43 w' v) := by
  unfold aux_sym_43
  exact aux_lem_22936 (by norm_num) (aux_lem_12277 (aux_lem_12597 hA (by norm_num)
    (aux_lem_18035 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 0 0 0).1) (aux_lem_30716 (aux_sym_6589 1 1 1).1))
    (aux_lem_18035 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 2 2 2).1) (aux_lem_30716 (aux_sym_6589 3 3 3).1))) (aux_lem_9775 hA aux_sym_6589))

lemma aux_iff_lem_1611 : aux_sym_7087 D w v ↔ aux_sym_7087 D w' v := by
  unfold aux_sym_7087
  rw [aux_iff_lem_1890 hA (by norm_num) (aux_lem_7419 hA aux_sym_6589) (aux_lem_18537 hA aux_sym_6589),
    aux_iff_lem_1890 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 0 1 0).2.1) (aux_lem_30716 (aux_sym_6589 1 1 1).1),
    aux_iff_lem_1890 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 0 1 0).2.1) (aux_lem_30716 (aux_sym_6589 3 3 3).1)]

lemma aux_lem_25146 (hj : aux_sym_8883 D δ v ∈ L) : R L w w' 15 (aux_sym_6248 D w δ v) (aux_sym_6248 D w' δ v) := by
  unfold aux_sym_6248
  refine aux_lem_16872 (aux_iff_lem_1611 hA aux_sym_6589) ?_ (aux_lem_16872 (aux_sym_3438 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 0 0 0).1)
    (aux_lem_9775 hA aux_sym_6589)) (aux_lem_9996 hA aux_sym_6589) (aux_lem_9996 hA aux_sym_6589.aux_sym_648))
  simp only [map_mul, map_pow, map_prod]
  exact aux_lem_22936 (by norm_num) (aux_lem_500 (aux_lem_500 (prod_lem_102 _ _ fun i => aux_lem_30716 (aux_sym_6589 i i i).1)
    (aux_lem_26723 7 (aux_lem_30716 hj))) (aux_lem_26723 3 (aux_lem_9775 hA aux_sym_6589)))

end h_step_27459

lemma of_valuation_list_lem {L : List F} {w w' : Valuation F Γ} {B : ℕ} {a1 a2 a3 aux_sym_6438 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 : Γ}
    (r1 : R L w w' B a1 aux_sym_8407) (r2 : R L w w' B a2 aux_sym_6691) (aux_sym_1252 : R L w w' B a3 aux_sym_5404)
    (aux_sym_8663 : R L w w' B aux_sym_6438 aux_sym_9087) (h12 : a1 ≤ a2 ↔ aux_sym_8407 ≤ aux_sym_6691) (aux_sym_4030 : a3 ≤ aux_sym_6438 ↔ aux_sym_5404 ≤ aux_sym_9087)
    (h13 : a1 ≤ a3 ↔ aux_sym_8407 ≤ aux_sym_5404) (h_step_24143 : a1 ≤ aux_sym_6438 ↔ aux_sym_8407 ≤ aux_sym_9087) (h23 : a2 ≤ a3 ↔ aux_sym_6691 ≤ aux_sym_5404)
    (h_step_43846 : a2 ≤ aux_sym_6438 ↔ aux_sym_6691 ≤ aux_sym_9087) :
    R L w w' B (max (max a1 a2) (max a3 aux_sym_6438)) (max (max aux_sym_8407 aux_sym_6691) (max aux_sym_5404 aux_sym_9087)) := by
  refine aux_lem_16296 ?_ (aux_lem_16296 h12 r1 r2) (aux_lem_16296 aux_sym_4030 aux_sym_1252 aux_sym_8663)
  have h_step_46467 : (max a1 a2 = a2 ∧ max aux_sym_8407 aux_sym_6691 = aux_sym_6691) ∨ (max a1 a2 = a1 ∧ max aux_sym_8407 aux_sym_6691 = aux_sym_8407) := by
    by_cases c : a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have h_step_9980 : (max a3 aux_sym_6438 = aux_sym_6438 ∧ max aux_sym_5404 aux_sym_9087 = aux_sym_9087) ∨ (max a3 aux_sym_6438 = a3 ∧ max aux_sym_5404 aux_sym_9087 = aux_sym_5404) := by
    by_cases c : a3 ≤ aux_sym_6438
    · exact Or.inl ⟨max_eq_right c, max_eq_right (aux_sym_4030.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (aux_sym_4030.mpr h))⟩
  rcases h_step_46467 with ⟨h1, h_step_48525⟩ | ⟨h1, h_step_48525⟩ <;> rcases h_step_9980 with ⟨h3, h_step_54981⟩ | ⟨h3, h_step_54981⟩ <;>
    rw [h1, h_step_48525, h3, h_step_54981] <;> assumption

lemma aux_iff_lem_1240 (T E S J : Γ) :
    (T ^ 7 * E ^ 2 / S ^ 5) ^ 7 ≤ (S * E) ^ 6 * J ^ 8 ↔ T ^ 49 * E ^ 8 / S ^ 41 ≤ J ^ 8 := by
  by_cases hE : E = 0
  · subst hE; simp
  by_cases hS : S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1 : (T ^ 7 * E ^ 2) ^ 7 = T ^ 49 * E ^ 8 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2 : (S * E) ^ 6 * J ^ 8 * (S ^ 5) ^ 7 = J ^ 8 * S ^ 41 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, show S ^ 41 = S ^ 6 * S ^ (5 * 7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]

lemma aux_iff_lem_1558 (P J : Γ) : P ^ 6 * J ^ 8 ≤ J ^ 14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases aux_sym_5952 : J = 0
  · subst aux_sym_5952; simp
  rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 aux_sym_5952)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [aux_sym_5952]

lemma aux_iff_lem_391 (B J : Γ) : B ^ 7 ≤ J ^ 14 ↔ B ≤ J ^ 2 := by
  rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]

lemma aux_iff_lem_203 (A B : Γ) : A ^ 7 ≤ B ^ 7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

section auxDef_9800

variable {K : Type} [Field K] [Algebra K F]
variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}
variable (hA : auxDef_8454 L w w')
include hA

lemma aux_lem_5673 {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v) (hj : aux_sym_8883 D δ v ∈ L) :
    R L w w' 322 (aux_sym_5278 D w δ v) (aux_sym_5278 D w' δ v) := by
  have hE := aux_lem_18537 hA aux_sym_6589
  have hN := aux_lem_7419 hA aux_sym_6589
  have hS := aux_lem_32962 hA aux_sym_6589
  have aux_sym_5952 := aux_lem_25146 hA aux_sym_6589 hj
  have hT := aux_lem_12277 (aux_lem_30716 (w := w) (w' := w') (aux_sym_6589 0 1 0).2.1) (aux_lem_9775 hA aux_sym_6589)
  have hB := aux_lem_12277 (aux_lem_500 (aux_lem_26723 7 hT) (aux_lem_26723 2 hE)) (aux_lem_26723 5 hS)
  have hSE := aux_lem_500 hS hE
  have hQ := aux_lem_12277 (aux_lem_500 (aux_lem_26723 49 hT) (aux_lem_26723 8 hE)) (aux_lem_26723 41 hS)
  unfold aux_sym_5278
  refine of_valuation_list_lem (aux_lem_22936 (by norm_num) (aux_lem_26723 7 (aux_lem_500 hE hN))) (aux_lem_22936 (by norm_num) (aux_lem_26723 7 hB))
    (aux_lem_22936 (by norm_num) (aux_lem_500 (aux_lem_26723 6 hSE) (aux_lem_26723 8 aux_sym_5952))) (aux_lem_22936 (by norm_num) (aux_lem_26723 14 aux_sym_5952))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [aux_iff_lem_203, aux_iff_lem_203]; exact aux_sym_11018 hA (by norm_num) (aux_lem_500 hE hN) hB
  · rw [aux_iff_lem_1558, aux_iff_lem_1558]; exact or_congr (aux_sym_8734 aux_sym_5952) (aux_sym_11018 hA (by norm_num) hSE aux_sym_5952)
  · exact aux_sym_11018 hA (by norm_num) (aux_lem_26723 7 (aux_lem_500 hE hN)) (aux_lem_500 (aux_lem_26723 6 hSE) (aux_lem_26723 8 aux_sym_5952))
  · exact aux_sym_11018 hA (by norm_num) (aux_lem_26723 7 (aux_lem_500 hE hN)) (aux_lem_26723 14 aux_sym_5952)
  · rw [aux_iff_lem_1240, aux_iff_lem_1240]; exact aux_sym_11018 hA (by norm_num) hQ (aux_lem_26723 8 aux_sym_5952)
  · rw [aux_iff_lem_391, aux_iff_lem_391]; exact aux_sym_11018 hA (by norm_num) hB (aux_lem_26723 2 aux_sym_5952)

lemma aux_iff_lem_2046 {u : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L u) : auxDef_5698 D w u ↔ auxDef_5698 D w' u := by
  unfold auxDef_5698
  exact exists_congr fun i => aux_iff_lem_1890 hA (by norm_num) (aux_lem_7419 hA (aux_sym_6589.aux_sym_7863 i)) (aux_lem_18537 hA aux_sym_6589)

lemma aux_lem_14506 {u : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L u) (hj : ∀ i, aux_sym_8883 D δ (aux_sym_7863 i u) ∈ L) :
    R L w w' 322 (aux_sym_5734 D w δ u) (aux_sym_5734 D w' δ u) := by
  unfold aux_sym_5734
  by_cases h : auxDef_5698 D w u
  · have h' := (aux_iff_lem_2046 hA aux_sym_6589).mp h
    rw [dif_pos h, dif_pos h',
      aux_eq_lem_184 (fun i => aux_iff_lem_1890 hA (by norm_num) (aux_lem_7419 hA (aux_sym_6589.aux_sym_7863 i)) (aux_lem_18537 hA aux_sym_6589)) h h']
    exact aux_lem_5673 hA (aux_sym_6589.aux_sym_7863 _) (hj _)
  · have h' : ¬ auxDef_5698 D w' u := fun h' => h ((aux_iff_lem_2046 hA aux_sym_6589).mpr h')
    rw [dif_neg h, dif_neg h']
    exact aux_lem_22936 (by norm_num) (aux_lem_26723 14 (aux_lem_18035 hA (by norm_num)
      (aux_lem_22936 (by norm_num : 11 ≤ 15) (aux_lem_18537 hA aux_sym_6589))
      (aux_lem_29565 hA (by norm_num) _ _ fun k => aux_lem_9996 hA (aux_sym_6589.comp (Equiv.swap 0 k)))))

lemma aux_iff_lem_1187 {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v) (E : F) :
    auxDef_4460 D w δ q v E ↔ auxDef_4460 D w' δ q v E := by
  have h2 : ∀ i, (aux_sym_7087 D w (aux_sym_7863 i v) ↔ aux_sym_7087 D w' (aux_sym_7863 i v)) :=
    fun i => aux_iff_lem_1611 hA (aux_sym_6589.aux_sym_7863 i)
  unfold auxDef_4460
  rw [aux_iff_lem_1611 hA aux_sym_6589, aux_sym_3438 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 0 0 0).1) (aux_lem_9775 hA aux_sym_6589),
    aux_iff_lem_1890 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 0 0 0).1) (aux_lem_9775 hA aux_sym_6589),
    aux_sym_3438 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 2 2 2).1) (aux_lem_9775 hA aux_sym_6589),
    aux_sym_3438 hA (by norm_num) (aux_lem_30716 (aux_sym_6589 3 3 3).1) (aux_lem_9775 hA aux_sym_6589)]
  simp only [h2]

omit hA in
lemma aux_lem_23669 {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v) {E : F} (hE : auxDef_4460 D w δ q v E)
    (hm : ∀ x ∈ listDef D δ q v, x ∈ L) : R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact aux_lem_22936 (by norm_num) (aux_lem_12277 (aux_lem_30716 (hm _ (by simp [listDef]))) (aux_lem_30716 (aux_sym_6589 0 0 0).1))
  · simp only [map_div₀]
    exact aux_lem_22936 (by norm_num) (aux_lem_12277 (aux_lem_30716 (hm _ (by simp [listDef]))) (aux_lem_30716 (aux_sym_6589 0 0 0).1))
  · exact aux_lem_22936 (by norm_num) (aux_lem_30716 (hm _ (by simp [listDef])))

omit hA in
lemma aux_lem_2837 {v : Fin 4 → F} (aux_sym_6589 : AuxStruct77 D δ L v) {E : F} (hE : R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (aux_sym_344 w v E) (aux_sym_344 w' v E) := by
  unfold aux_sym_344; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact aux_lem_22936 (by norm_num) (aux_lem_26723 7 (aux_lem_12277 (aux_lem_500 (aux_lem_26723 2 (prod_lem_102 _ _ fun i =>
    aux_lem_30716 (aux_sym_6589 i i i).1)) (aux_lem_26723 7 hE)) (aux_lem_30716 (aux_sym_6589 0 0 0).1)))

end auxDef_9800

section Final

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

lemma ne_zero_of_valuation_lem_12 (w : Valuation F Γ) {v : Fin 4 → F} (aux_sym_10642 : ∀ i, v i ≠ 0) : aux_sym_4 w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ aux_sym_4 w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (aux_sym_10642 0) (le_zero_iff.mp this)

lemma ne_zero_of_valuation_lem_24 (w : Valuation F Γ) {v : Fin 4 → F} (aux_sym_10642 : ∀ i, v i ≠ 0)
    (hm : ∃ i j, D (v i / v j) ≠ 0) : aux_sym_2 D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp : pp D w v i j ≠ 0 := by
    unfold pp
    have hom : aux_sym_165 D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (aux_sym_10642 i) (aux_sym_10642 j))
    refine div_ne_zero ?_ (pow_ne_zero _ (ne_zero_of_valuation_lem_12 w aux_sym_10642))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (aux_sym_10642 i) (aux_sym_10642 j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))

lemma ne_zero_of_valuation_lem_14 (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_9970 D u) : aux_sym_5734 D w δ u ≠ 0 := by
  unfold aux_sym_5734
  split_ifs with h
  · set s := Equiv.swap (1 : Fin 4) h.choose.succ
    have aux_sym_10642 : ∀ i, aux_sym_7863 h.choose u i ≠ 0 := fun i => hu.ne _
    have hm : ∃ i j, D (aux_sym_7863 h.choose u i / aux_sym_7863 h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.aux_sym_8187
      exact ⟨s i, s j, by simpa [aux_sym_7863, s] using hij⟩
    have aux_sym_3145 : aux_sym_7863 h.choose u 0 + aux_sym_7863 h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p : ∀ i, 0 < w (aux_sym_7863 h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (aux_sym_10642 i))
    have hS : aux_sym_43 w (aux_sym_7863 h.choose u) ≠ 0 := by
      unfold aux_sym_43
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (ne_zero_of_valuation_lem_12 w aux_sym_10642)
    have hX : ((w (aux_sym_7863 h.choose u 0 + aux_sym_7863 h.choose u 1) / aux_sym_4 w (aux_sym_7863 h.choose u)) ^ 7 *
        aux_sym_2 D w (aux_sym_7863 h.choose u) ^ 2 / aux_sym_43 w (aux_sym_7863 h.choose u) ^ 5) ^ 7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr aux_sym_3145) (ne_zero_of_valuation_lem_12 w aux_sym_10642))) (pow_ne_zero _ (ne_zero_of_valuation_lem_24 w aux_sym_10642 hm)))
        (pow_ne_zero _ hS))
    unfold aux_sym_5278
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (ne_zero_of_valuation_lem_24 w hu.ne hu.aux_sym_8187))
      (le_max_left _ _)).ne'

omit [Field F] in
lemma mem_ofFn' {n : ℕ} (f : Fin n → F) (i : Fin n) : f i ∈ List.ofFn f := by
  simp

lemma aux_lem_14746 (u : Fin 4 → F) : AuxStruct77 D δ (aux_sym_1281 D δ u) u := by
  intro i j k
  unfold aux_sym_1281
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)

lemma aux_mem_lem_2334 (u : Fin 4 → F) (i : Fin 3) : aux_sym_8883 D δ (aux_sym_7863 i u) ∈ aux_sym_1281 D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => aux_sym_8883 D δ (aux_sym_7863 i u)) i)

lemma subset_of_list_lem (L M : List F) : auxDef_1897 400 L ⊆ auxDef_1897 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h : j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f : ℕ → F := fun j => if h : j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1 : ∏ i, L.get i ^ e i = ∏ i : Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2 : ∏ j : Fin (L ++ M).length, (L ++ M).get j ^
        (if h : j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j : Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]

end Final

section AuxNs5246

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

abbrev aux_sym_9037 (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) : List F :=
  aux_sym_1281 D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => listDef D δ q (u ∘ σ)

lemma eq_zero_of_valuation_lem_36 {u : Fin 4 → F} {w w' : Valuation F Γ} (hA : auxDef_8454 (aux_sym_9037 D δ q u) w w') (k : Fin 4) :
    (aux_sym_8261 D w δ q u k = 0 ∧ aux_sym_8261 D w' δ q u k = 0) ∨
      ∃ g ∈ finsetDef_285 D δ q u, aux_sym_8261 D w δ q u k = w g ∧ aux_sym_8261 D w' δ q u k = w' g := by
  have aux_sym_6589 : AuxStruct77 D δ (aux_sym_9037 D δ q u) u := fun i j k =>
    let h := aux_lem_14746 (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm : ∀ (σ : Equiv.Perm (Fin 4)), ∀ x ∈ listDef D δ q (u ∘ σ), x ∈ aux_sym_9037 D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP : ∀ c : Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ auxDef_4460 D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ auxDef_4460 D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (aux_iff_lem_1187 hA (aux_sym_6589.comp c.1) c.2)
  have hR : R (aux_sym_9037 D δ q u) w w' 161 (aux_sym_8261 D w δ q u k) (aux_sym_8261 D w' δ q u k) := by
    unfold aux_sym_8261
    by_cases h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ auxDef_4460 D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← aux_eq_lem_184 hP h h']
      exact aux_lem_2837 (aux_sym_6589.comp _) (aux_lem_23669 (aux_sym_6589.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, subset_of_list_lem_3 (by norm_num) hg, h1, h2⟩

end AuxNs5246

end AuxNs6071

open AuxNs6071 in
theorem AuxNs6071 : auxDef_2509 := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, subset_of_list_lem _ _, fun hA k => eq_zero_of_valuation_lem_36 hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (aux_lem_14506 (L := aux_sym_1281 D δ u) hA (aux_lem_14746 u) (aux_mem_lem_2334 u)).resolve_left
    fun h => ne_zero_of_valuation_lem_14 w hu h.1
  exact ⟨g, subset_of_list_lem_3 (by norm_num) hg, h1, h2⟩

end aux_sym_5167.aux_sym_6426
