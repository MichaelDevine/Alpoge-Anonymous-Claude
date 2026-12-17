import Proofs.NumberField.NumberFieldMvpolyMatrix94

noncomputable section

namespace aux_sym_5167.AuxNs228

open MvPolynomial V.aux_sym_7037 aux_sym_7962 aux_sym_7962.Cone aux_sym_7962.AuxNs2938

namespace AuxNs1929

variable {M : ℕ} (X : AuxNs2966 M)

abbrev aux_sym_262 : aux_sym_6047 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := X.top ▸ IntermediateField.fg_adjoin_of_finite (Set.finite_range _)

abbrev aux_sym_7565 {r : ℕ} (t : Fin r → X.K) (a : X.K) : AuxStruct121 (aux_sym_262 X) := ⟨aux_sym_262 X, RingHom.id _, rfl, r, t, a⟩

theorem aux_sym_3572 (u : Fin X.n → X.K) : auxDef_13294 X.D u = X.aux_sym_219 u := (Matrix.det_transpose _).symm

theorem aux_iff_lem_47 {K : Type} [Field K] (O : ValuationSubring K) {c v f : K} (m : ℕ) (aux_sym_6589 : v ^ m ≠ 0) :
    f / (c * v ^ m) ∈ O ↔ O.valuation (f / c) ≤ O.valuation v ^ m := by
  rw [← O.valuation_le_one_iff, ← div_div, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 aux_sym_6589)), map_pow]

theorem aux_sym_8037 {K σ : Type} [Field K] (O : ValuationSubring K) {t : σ → K} (ht : ∀ i, t i ∈ O)
    (P : MvPolynomial σ ℤ) : aeval t P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (ht i)

theorem aux_iff_lem_1376 {K : Type} [Field K] (O : ValuationSubring K) {a : K} (h₀ : a ≠ 0) (h : a ∈ O) :
    a⁻¹ ∈ O ↔ O.valuation a = 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h₀))]
  exact ⟨le_antisymm ((O.valuation_le_one_iff a).2 h), Eq.ge⟩

end AuxNs1929

open AuxNs1929 in
theorem aux_lem_9039 : AuxNs1929 := by
  intro G G' hL aux_sym_8186 small g M r N m k B e p X q hd hX hm ne hq sec
  have hG := hL.1
  have two : g + 2 ≤ G^[1] g := hG.aux_le_lem_2123 g
  have hM := hd.1
  have hn := X.aux_le_lem_110
  have zero : ∀ i m' k' L (q' : X.K), 0 < L → aeval X.x (p i) = 0 → X.AuxNs6166 B m' k' (aeval X.x (p i) ^ L * q') :=
    fun i m' k' L q' L₀ h O b a c d => (sec i O b a c d).imp fun u hu =>
      ⟨hu.1, by rw [h, zero_pow L₀.ne', zero_mul, zero_div]; exact zero_mem _, hu.2.2⟩
  by_cases all : ∀ i, aeval X.x (p i) = 0
  · exact ⟨1, 1, one_pos, hL.le (le_trans (by omega) two) (by norm_num), one_ne_zero,
      X.one ▸ aux_sym_10705 (hL.le (i := 0) le_rfl (by norm_num)) (hX 0), fun i => zero i _ _ 1 1 one_pos (all i)⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 all
  have one : X.x 0 ≠ 0 := X.one ▸ one_ne_zero
  let t : Fin (M + 1) → Fin (M + 1) → X.K := fun b i => X.x i / X.x b
  let a : Fin (M + 1) → Fin N → X.K := fun b i => aeval X.x (p i) / X.x b ^ (k + 1)
  let t' : Fin (M + 1) → Fin r → Fin (M + 2) → X.K := fun b l => Fin.cons (aeval (t b) (B l))⁻¹ (t b)
  let reg : Set (AuxStruct121 (aux_sym_262 X)) :=
    {C | ∃ b i l, X.x b ≠ 0 ∧ aeval X.x (p i) ≠ 0 ∧ aeval (t b) (B l) ≠ 0 ∧ C = aux_sym_7565 X (t' b l) (a b i)}
  let aux_sym_3151 : Set (AuxStruct121 (aux_sym_262 X)) := {C | ∃ b i, X.x b ≠ 0 ∧ aeval X.x (p i) ≠ 0 ∧ C = aux_sym_7565 X (t b) (a b i)}
  let P : AuxNs425 X.n :=
    { B := aux_sym_262 X, N := M + 1, y := X.x, m := m, log := reg ∪ aux_sym_3151, reg := reg, one := ⟨0, X.one⟩
      basis := fun l => ⟨X.T l, rfl⟩, sub := Set.subset_union_left
      nonempty := by
        obtain ⟨l, hl⟩ := ne
        exact ⟨_, 0, i₀, l, one, hi₀, by simpa [t, X.one] using hl, rfl⟩
      ne := by
        rintro _ (⟨b, i, l, hb, hi, -, rfl⟩ | ⟨b, i, hb, hi, rfl⟩) <;> exact div_ne_zero hi (pow_ne_zero _ hb)
      cover := fun O hO => by
        obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (X.x b)
        have pos : 0 < O.valuation (X.x b) := (zero_lt_iff.2 ((map_ne_zero _).2 one)).trans_le (hb 0)
        refine ⟨_, .inr ⟨b, i₀, (map_ne_zero _).1 pos.ne', hi₀, rfl⟩, O, ⟨hO, fun i => ?_⟩, rfl⟩
        rw [← O.valuation_le_one_iff]
        exact (map_div₀ _ _ _).trans_le ((div_le_one₀ pos).2 (hb i)) }
  have x₁ : ∀ b, aux_sym_9536 (G^[1] g) X.auxDef_4941.y (X.x b) := hX.mono (by omega)
  have step : ∀ i, G (G^[i] g) ≤ G^[i + 1] g := fun i => hG.aux_le_lem_6 le_rfl
  have aux_sym_7269 : g + 2 ≤ G^[4] g := hG.up two (by norm_num)
  have st : ∀ b, X.x b ≠ 0 → ∀ i, aux_sym_9536 (G^[2] g) X.auxDef_4941.y (t b i) := fun b hb i => aux_sym_10705 (step 1)
    ((aux_sym_8186.2.1 X.auxDef_4941 _ _).1 X.x _ x₁ ⟨MvPolynomial.X i, MvPolynomial.X b, aux_sym_6714 (by omega) (mvpoly_lem_226 _),
      aux_sym_6714 (by omega) (mvpoly_lem_226 _), by simpa using hb, by simp [t, mul_div_cancel₀, hb]⟩)
  have aux_sym_6198 : ∀ b, X.x b ≠ 0 → ∀ i, aux_sym_9536 (G^[4] g) X.auxDef_4941.y (a b i) := fun b hb i =>
    aux_sym_10705 (hG.up (step 1) (by norm_num)) ((aux_sym_8186.2.1 X.auxDef_4941 _ _).1 X.x _ x₁ ⟨p i, MvPolynomial.X b ^ (k + 1),
      aux_sym_6714 (by omega) (hd.2.2 i), aux_sym_6714 (by omega) (aux_lem_9332 (mvpoly_lem_226 _) _), by simpa using hb,
      by simp [a, mul_div_cancel₀, hb]⟩)
  have st' : ∀ b, X.x b ≠ 0 → ∀ l i, aux_sym_9536 (G^[4] g) X.auxDef_4941.y (t' b l i) := fun b hb l => by
    have h := aux_sym_10705 (step 2) ((aux_sym_8186.2.1 X.auxDef_4941 _ _).1 (t b) (aeval (t b) (B l)) (st b hb)
      ⟨B l, 1, aux_sym_6714 (hG.aux_sym_582 2 g) (hd.2.1 l).2, aux_sym_413, by simp, by simp⟩)
    exact Fin.cases (aux_sym_10705 (step 3) (aux_sym_8186.1 X.auxDef_4941 _ _ _ h h).2.2.2.1)
      fun i => aux_sym_10705 (hG.up le_rfl (by norm_num)) (st b hb i)
  have aux_sym_2770 : AuxNs4866 (G^[4] g) (X.x ∘ X.T) := ⟨X.basis.1, by omega, M + 1, by omega, X.x, hX.mono (by omega), X.top⟩
  have size : P.AuxNs32 (G^[4] g) := by
    refine ⟨aux_sym_2770, ⟨show M + 1 ≤ _ by omega, hX.mono (by omega)⟩, show m ≤ _ by omega, ?_⟩
    rintro _ (⟨b, i, l, hb, -, -, rfl⟩ | ⟨b, i, hb, -, rfl⟩)
    · exact ⟨aux_sym_2770, ⟨show M + 2 ≤ _ by omega, st' b hb l⟩, aux_sym_6198 b hb i⟩
    · exact ⟨aux_sym_2770, ⟨show M + 1 ≤ _ by omega, fun c => aux_sym_10705 (hG.up le_rfl (by norm_num)) (st b hb c)⟩,
        aux_sym_6198 b hb i⟩
  have le : ∀ c b i (O : ValuationSubring X.K) u, X.x b ≠ 0 → t b c ∈ O → X.aux_sym_219 u ≠ 0 →
      aeval X.x (p i) * q / (X.x b ^ k * X.aux_sym_219 u ^ m) ∈ O → (aux_sym_262 X).Le O (m * 1) (a b i ^ 1 * (X.x c * q)) u := by
    intro c b i O u hb hc hu h
    have e : a b i ^ 1 * (X.x c * q) = t b c * (aeval X.x (p i) * q / X.x b ^ k) := by
      simp only [a, t]
      field_simp
      ring
    rw [aux_sym_6047.Le, e, map_mul, mul_one, aux_sym_3572]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)).trans ((aux_iff_lem_47 O m (pow_ne_zero _ hu)).1 h)
  obtain ⟨L, q', L₀, L₁, hq', hs, log, regular⟩ := small _ _ P q size hq fun c => by
    constructor
    · rintro _ (⟨b, i, l, hb, -, -, rfl⟩ | ⟨b, i, hb, -, rfl⟩) O hO ht
      · exact (sec i O b hO hb fun j => ht.2 j.succ).imp fun u hu => le c b i O u hb (ht.2 c.succ) hu.1 hu.2.1
      · exact (sec i O b hO hb ht.2).imp fun u hu => le c b i O u hb (ht.2 c) hu.1 hu.2.1
    · rintro _ ⟨b, i, l, hb, -, hl, rfl⟩ O hO ht
      have mem : ∀ j, t b j ∈ O := fun j => ht.2 j.succ
      have inv : (aeval (t b) (B l))⁻¹ ∈ O := ht.2 0
      exact (sec i O b hO hb mem).imp fun u hu =>
        ⟨hu.2.2 ⟨l, (aux_iff_lem_1376 O hl (aux_sym_8037 O mem (B l))).1 inv⟩, le c b i O u hb (mem c) hu.1 hu.2.1⟩
  have aux_sym_9019 : G (G^[4] g) ≤ G' g := hL.le (step 4) (by norm_num)
  refine ⟨L, q', L₀, L₁.trans aux_sym_9019, hq', aux_sym_10705 aux_sym_9019 hs, fun i => ?_⟩
  by_cases hi : aeval X.x (p i) = 0
  · exact zero i _ _ L q' L₀ hi
  intro O b hO hb ht
  obtain ⟨u, units, hu⟩ : ∃ u : Fin X.n → X.K, ((∃ j, O.valuation (aeval (t b) (B j)) = 1) → ∀ l, O.valuation (u l) = 1) ∧
      O.valuation (a b i ^ L * q') ≤ O.valuation (auxDef_13294 X.D u) ^ (m * L) := by
    by_cases h : ∃ j, O.valuation (aeval (t b) (B j)) = 1
    · obtain ⟨l, hl⟩ := h
      have l₀ : aeval (t b) (B l) ≠ 0 := fun h => by simp [h] at hl
      exact (regular _ ⟨b, i, l, hb, hi, l₀, rfl⟩ O hO
        ⟨hO.1, Fin.cases ((aux_iff_lem_1376 O l₀ (aux_sym_8037 O (t := t b) ht (B l))).2 hl) ht⟩).imp fun u hu => ⟨fun _ => hu.1, hu.2⟩
    · exact (log _ (.inr ⟨b, i, hb, hi, rfl⟩) O hO ⟨hO.1, ht⟩).imp fun u hu => ⟨fun h' => absurd h' h, hu⟩
  have e : a b i ^ L * q' = aeval X.x (p i) ^ L * q' / X.x b ^ ((k + 1) * L) := by
    simp only [a]
    rw [div_pow, pow_mul, div_mul_eq_mul_div]
  rw [e, aux_sym_3572] at hu
  rcases Nat.eq_zero_or_pos (m * L) with h₀ | h₀
  · refine (sec i O b hO hb ht).imp fun w hw => ⟨hw.1, (aux_iff_lem_47 O _ (pow_ne_zero _ hw.1)).2 ?_, hw.2.2⟩
    simpa only [h₀, pow_zero] using hu
  · have v₀ : X.aux_sym_219 u ≠ 0 := fun h => by
      rw [h, map_zero, zero_pow h₀.ne', le_zero_iff, map_eq_zero] at hu
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hi) hq') (pow_ne_zero _ hb) hu
    exact ⟨u, v₀, (aux_iff_lem_47 O _ (pow_ne_zero _ v₀)).2 hu, units⟩

end aux_sym_5167.AuxNs228
