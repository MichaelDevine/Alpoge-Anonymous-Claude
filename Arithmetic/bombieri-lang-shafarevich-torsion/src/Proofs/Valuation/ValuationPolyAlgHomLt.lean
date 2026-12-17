import Proofs.Valuation.ValuationPolyAlgHomDefs

namespace aux_sym_9224.AuxNs1769

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'
local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

theorem aux_sym_9164 (hr : AuxNs2334 O) {I : Type} [Countable I] [Nonempty I] (g h : I → K[X]) (n : I → ℕ)
    (c : I → K) (H : ∀ S : Finset I, ∃ x, ∀ i ∈ S, v ((g i).eval x) < v ((h i).eval x) ∧
      ∃ y, y ^ n i = c i * x) :
    ∃ x, ∀ i, v ((g i).eval x) < v ((h i).eval x) ∧ ∃ y, y ^ n i = c i * x := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨x, hx⟩ := hr (g ∘ e) (h ∘ e) (n ∘ e) (c ∘ e) fun m => (H ((Finset.range m).image e)).imp
    fun x hx i hi => hx _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))
  exact ⟨x, he.forall.2 hx⟩

variable (h : PolyCoeffEvalStruct p O) (h' : PolyCoeffEvalStruct p O')
  (hs : ∀ c : k, aux_sym_7859 (algebraMap k K c) (algebraMap k K' c))
  (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
    (∀ g : k[X], aux_sym_7859 (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
  (hr : AuxNs2334 O') [Countable k]
include h h' hs hmax hr

theorem aux_lem_17920 {y : K} (hy : ∀ c, v y ≠ v (ι c)) (h1 : v (ι 1) < v y) : ∃ y', aux_sym_7859 y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  classical
  have aux_sym_3129 := aux_ne_zero_lem_12 h1
  choose d t d0 e using fun N : ℕ => aux_lem_28258 h (Nat.add_one_ne_zero N) y
  obtain ⟨y', H⟩ := aux_sym_9164 hr (I := k × ℕ) (fun i => if v (ι i.1) < v y then C (ι' i.1) else X)
    (fun i => if v (ι i.1) < v y then X else C (ι' i.1)) (fun i => i.2 + 1)
    (fun i => (d i.2 : K')⁻¹) fun S => by
      have M0 : ∏ i ∈ S, (i.2 + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Nat.succ_ne_zero _
      obtain ⟨c, s, c0, aux_sym_4847⟩ := aux_lem_28258 h M0 y
      obtain ⟨α, h_step_17806, h_step_17987⟩ := Finset.exists_max_image
        ((insert 1 (S.image Prod.fst)).filter fun c => v (ι c) < v y) (fun c => v (ι c))
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
      have α0 : ι α ≠ 0 := fun e => by
        simpa [e] using h_step_17987 1 (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, h1⟩)
      obtain ⟨j, -, w, hw⟩ := aux_lt_lem_77 h h' hs hmax M0 (α / (c * p))
      obtain ⟨b, hb⟩ : ∃ b, b = c * w ^ ∏ i ∈ S, (i.2 + 1) := ⟨_, rfl⟩
      have aux_sym_8407 : v (ι α) = v (p ^ (j + 1) * ι b) := by
        rw [map_div₀, map_div₀, div_eq_iff ((v).ne_zero_iff.2 (by
          simpa using ⟨aux_lem_4997 h c0, aux_sym_6535 h⟩)), ← map_mul] at hw
        rw [hw, hb]
        congr 1
        simp only [map_mul, map_pow, map_natCast]
        ring
      have aux_sym_6691 : v (ι α) < v (ι b) := by
        have := right_ne_zero_of_mul ((v).ne_zero_iff.1 (aux_sym_8407 ▸ (v).ne_zero_iff.2 α0))
        rw [aux_sym_8407, pow_succ, mul_assoc]
        exact (aux_le_lem_7401 (le_of_valuation_lem_489 _ _ _) _).trans_lt (aux_lt_lem_310 h this)
      have aux_sym_5404 : v (ι b) < v y := by
        by_contra h2
        obtain ⟨i, hi⟩ := aux_lem_547 h (aux_sym_8407 ▸ (Finset.mem_filter.1 h_step_17806).2.le) (not_lt.1 h2)
        exact hy (p ^ i * b) (by rw [hi, map_mul ι, map_pow, map_natCast])
      refine ⟨ι' b, fun i hi => ⟨?_, ?_⟩⟩
      · split_ifs with h2
        · rw [eval_C, eval_X, ← aux_sym_236 h h' hs]
          exact (h_step_17987 _ (Finset.mem_filter.2
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), h2⟩)).trans_lt aux_sym_6691
        · rw [eval_C, eval_X, ← aux_sym_236 h h' hs]
          exact aux_sym_5404.trans_le (not_lt.1 h2)
      · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i : k × ℕ => i.2 + 1) hi
        have := (hs ((d i.2 : k)⁻¹ * b)).aux_sym_196 h h' i.2.succ_ne_zero ⟨t i.2 * (ι w / s) ^ q, by
          have s0 := right_ne_zero_of_mul (aux_sym_4847 ▸ aux_sym_3129)
          have := aux_lem_4997 h (d0 i.2)
          rw [mul_pow, ← pow_mul, mul_comm q, Nat.succ_eq_add_one, ← hq, hb, div_pow]
          simp only [map_mul, map_pow, map_natCast, map_inv₀]
          field_simp
          linear_combination ι w ^ (∏ i ∈ S, (i.2 + 1)) * ((e i.2).symm.trans aux_sym_4847)⟩
        simpa using this
  have cut : ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) :=
    fun c => ⟨fun h2 => by simpa [h2] using (H (c, 0)).1,
      fun h2 => by simpa [h2.not_gt] using (H (c, 0)).1⟩
  refine ⟨y', ⟨iff_of_false aux_sym_3129 (aux_ne_zero_lem_12 ((cut 1).1 h1)), fun n hn => ?_⟩, cut⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨z, hz⟩ := (H (0, n)).2
  exact ⟨d n, t n, z, d0 n, e n, by rw [hz, mul_inv_cancel_left₀ (aux_lem_4997 h' (d0 n))]⟩

omit hp h h' hs hmax hr in
theorem aux_lem_23400 {L Γ : Type} [Field L] [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : w a⁻¹ < w b⁻¹ ↔ w b < w a := by
  rw [map_inv₀, map_inv₀,
    inv_lt_inv₀ (zero_lt_iff.2 (w.ne_zero_iff.2 ha)) (zero_lt_iff.2 (w.ne_zero_iff.2 hb))]

theorem aux_lt_lem_791 {y : K} (hy : ∀ c, v y ≠ v (ι c)) : ∃ y', aux_sym_7859 y y' ∧
    ∀ c, (v (ι c) < v y → v' (ι' c) < v' y') ∧ (v y < v (ι c) → v' y' < v' (ι' c)) := by
  have aux_sym_3129 : y ≠ 0 := by rintro rfl; simpa using hy 0
  rcases (hy 1).lt_or_gt with h1 | h1
  swap
  · exact aux_lem_17920 h h' hs hmax hr hy h1
  obtain ⟨z, s, cut⟩ := aux_lem_17920 h h' hs hmax hr (y := y⁻¹)
    (fun c e => hy c⁻¹ (by rw [map_inv₀, map_inv₀, ← e, map_inv₀, inv_inv]))
    (by rwa [← inv_one, map_inv₀ ι, aux_lem_23400 _ (by simp) aux_sym_3129])
  obtain ⟨z, rfl⟩ : ∃ w, z = w⁻¹ := ⟨z⁻¹, (inv_inv z).symm⟩
  have s' : aux_sym_7859 y z := by simpa using s.aux_decl_130 h h'
  have z0 := mt s'.1.2 aux_sym_3129
  refine ⟨z, s', fun c => ?_⟩
  rcases eq_or_ne c 0 with rfl | c0
  · simp [zero_lt_iff, z0]
  have c1 := (_root_.map_ne_zero ι).2 c0
  have c2 := (_root_.map_ne_zero ι').2 c0
  have := cut c⁻¹
  rw [map_inv₀ ι, map_inv₀ ι', aux_lem_23400 _ c1 aux_sym_3129, aux_lem_23400 _ aux_sym_3129 c1, aux_lem_23400 _ c2 z0, aux_lem_23400 _ z0 c2] at this
  exact this.symm

theorem poly_aeval_exists_lem_2 {y : K} (hy : ∀ c, v y ≠ v (ι c)) :
    ∃ y' : K', ∀ g : k[X], aux_sym_7859 (aeval y g) (aeval y' g) := by
  have aux_sym_3129 : y ≠ 0 := by rintro rfl; simpa using hy 0
  obtain ⟨y', s, cut⟩ := aux_lt_lem_791 h h' hs hmax hr hy
  refine ⟨y', fun g => aux_sym_94 h h' hs s aux_sym_3129 (fun m m0 _ c e =>
    (aux_lem_276 h h' hs hmax ⟨m, m0, c, e⟩).elim hy) (fun m m0 c => ?_) g.natDegree.lt_succ_self⟩
  obtain ⟨i, hi, w, e⟩ := aux_lt_lem_77 h h' hs hmax m0 c
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have l1 : v (ι c) ≤ v (ι (w ^ (i + j))) := by
    rw [e, map_mul ι, map_pow, map_natCast]; exact aux_le_lem_7401 (le_of_valuation_lem_489 _ _ _) _
  have aux_sym_1247 : v (ι ((p * w) ^ (i + j))) ≤ v (ι c) := by
    rw [e, show (p * w) ^ (i + j) = p ^ j * (p ^ i * w ^ (i + j)) by ring, map_mul ι, map_pow,
      map_natCast]
    exact aux_le_lem_7401 (le_of_valuation_lem_489 _ _ _) _
  have h_step_47956 := (aux_sym_85 h h' hs _ _).1 l1
  have h_step_32988 := (aux_sym_85 h h' hs _ _).1 aux_sym_1247
  rw [map_pow (algebraMap k _)] at l1 aux_sym_1247 h_step_47956 h_step_32988
  have aux_sym_2187 : v y < v (ι w) → v y < v (ι (p * w)) := fun h2 =>
    ((aux_sym_8326 h h2).trans_eq (by rw [map_mul ι, map_natCast])).lt_of_ne (hy _)
  refine ⟨fun h2 => h_step_47956.trans_lt ((aux_lem_5955 m0).2 ((cut w).1 ?_)),
    fun h2 => ((aux_lem_5955 m0).2 ((cut _).2 (aux_sym_2187 ((aux_lem_5955 m0).1 (h2.trans_le l1))))).trans_le h_step_32988⟩
  exact (hy w).lt_or_gt.resolve_left fun h3 => (aux_sym_2187 h3).not_gt ((aux_lem_5955 m0).1 (aux_sym_1247.trans_lt h2))

end aux_sym_9224.AuxNs1769
