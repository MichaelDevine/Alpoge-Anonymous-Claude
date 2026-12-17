import Proofs.Galois.GaloisPolyLocalization

namespace aux_sym_9224

open Complex aux_sym_9224.aux_sym_7783 aux_sym_9224.AuxNs3469 Filter Topology

noncomputable def complexDef_208 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

theorem aux_lem_11153 : AuxStruct232 complexDef_208 := ⟨Prod.fst, Computable.fst, fun a n => by simp [complexDef_208]⟩

theorem norm_le_of_complex_lem_175 (w : ℂ) (m : ℕ) : ∃ t, ‖complexDef_208 t - w‖ ≤ 2 / (m + 1) := by
  refine ⟨((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m), ?_⟩
  have h0 : (0 : ℝ) < m + 1 := by positivity
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast h0.ne'
  have h2 : complexDef_208 ((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m) - w =
      (((⌊w.re * (m + 1)⌋ - w.re * (m + 1) : ℝ) : ℂ) +
        ((⌊w.im * (m + 1)⌋ - w.im * (m + 1) : ℝ) : ℂ) * I) / ((m + 1 : ℝ) : ℂ) := by
    conv_lhs => rw [← re_add_im w]
    simp only [complexDef_208, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    push_cast
    field_simp
    ring
  have h3 : ∀ x : ℝ, ‖((⌊x⌋ - x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  rw [h2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) h0.le
  rw [norm_mul, norm_I]
  linarith [h3 (w.re * (m + 1)), h3 (w.im * (m + 1))]

variable [Primcodable aux_sym_4014]

noncomputable def computableDef_122 (j : ℕ) : aux_sym_4014 := (Encodable.decode j).getD 0

@[fun_prop] theorem computable_lem_723 {A : Type} [Primcodable A] {j : A → ℕ} (h : Computable j) :
    Computable fun a => computableDef_122 (j a) :=
  (Computable.option_getD Computable.decode (Computable.const _)).comp h

def AuxNs4900 (d : ℕ → ℕ) (k : ℕ) (r : List ((ℤ × ℤ) × ℕ)) : Prop :=
  ∀ l ∈ aux_sym_6779 (List.range (d k + 1)) k,
    AuxNs5312 ((List.range k).map fun j => (l.getD j 0 : aux_sym_4014) * computableDef_122 j).sum
      (∑ j ∈ Finset.range k, (l.getD j 0 : ℂ) * complexDef_208 (r.getD j ((0, 0), 0))) (k + 1)

theorem AuxNs4900.aux_sym_152 [ComputableClass] {d : ℕ → ℕ} (hd : Computable d) :
    REPred fun x : ℕ × List ((ℤ × ℤ) × ℕ) => AuxNs4900 d x.1 x.2 :=
  AuxNs3469.mem_of_computable_list_lem_7 (p := fun y : (ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ =>
    AuxNs5312 ((List.range y.1.1).map fun j => (y.2.getD j 0 : aux_sym_4014) * computableDef_122 j).sum
      (∑ j ∈ Finset.range y.1.1, (y.2.getD j 0 : ℂ) * complexDef_208 (y.1.2.getD j ((0, 0), 0))) (y.1.1 + 1))
    (AuxNs5312.aux_sym_152 (by fun_prop) (AuxStruct232.finset_sum_mem_of_computable_lem
      (s := fun y : ((ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ) × ℕ =>
        (y.1.2.getD y.2 0 : ℂ) * complexDef_208 (y.1.1.2.getD y.2 ((0, 0), 0)))
      ((AuxStruct232.aux_sym_121 (by fun_prop)).mul (aux_lem_11153.comp (by fun_prop))) (by fun_prop)) (by fun_prop))
    (by fun_prop)

theorem AuxNs4900.aux_sym_3679 (d : ℕ → ℕ) (e : aux_sym_4014 →+* ℂ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r, AuxNs4900 d k r ∧ ∀ j < k, ‖complexDef_208 (r.getD j ((0, 0), 0)) - e (computableDef_122 j)‖ < η := by
  choose a ha using norm_le_of_complex_lem_175
  let r : ℕ → List ((ℤ × ℤ) × ℕ) := fun m => (List.range k).map fun j => a (e (computableDef_122 j)) m
  have h1 : ∀ j < k, Tendsto (fun m => complexDef_208 ((r m).getD j ((0, 0), 0))) atTop (𝓝 (e (computableDef_122 j))) := by
    intro j hj
    have : ∀ m, (r m).getD j ((0, 0), 0) = a (e (computableDef_122 j)) m := fun m => by simp [r, hj]
    simp only [this]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ha _ m) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h2 : ∀ᶠ m in atTop, AuxNs4900 d k (r m) := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun l _ => ?_
    refine Tendsto.eventually (p := fun ρ => AuxNs5312 _ ρ (k + 1)) ?_ (AuxNs5312.aux_sym_3679 e _ (k + 1))
    rw [finset_list_eq_lem_6, map_sum]
    refine tendsto_finsetSum _ fun j hj => ?_
    simpa using (h1 j (Finset.mem_range.1 hj)).const_mul (l.getD j 0 : ℂ)
  have h3 : ∀ᶠ m in atTop, ∀ j ∈ Finset.range k,
      ‖complexDef_208 ((r m).getD j ((0, 0), 0)) - e (computableDef_122 j)‖ < η :=
    (eventually_all_finset _).2 fun j hj =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (h1 j (Finset.mem_range.1 hj))).eventually
        (gt_mem_nhds hη)
  obtain ⟨m, h4, h5⟩ := (h2.and h3).exists
  exact ⟨r m, h4, fun j hj => h5 j (Finset.mem_range.2 hj)⟩

theorem AuxNs4900.sound {L : ℕ → List (List aux_sym_4014)}
    (hL : ∀ k aux_sym_7479, aux_sym_7479 ∈ L k ↔ ∃ g : RingAut aux_sym_4014, ((List.range k).map computableDef_122).map g = aux_sym_7479) {k : ℕ}
    {r : List ((ℤ × ℤ) × ℕ)} (h : AuxNs4900 (fun k => (L k).length) k r) :
    ∃ e : aux_sym_4014 →+* ℂ, ∀ j < k, ‖e (computableDef_122 j) - complexDef_208 (r.getD j ((0, 0), 0))‖ < 1 / 2 ^ k := by
  obtain ⟨e⟩ := ring_hom_complex_nonempty_lem_5
  obtain ⟨t, ht, h1⟩ := norm_lt_of_complex_list_lem (k := k) (L k) (ε := 1 / 2 ^ k)
    (fun t j => e (t.getD j 0) - complexDef_208 (r.getD j ((0, 0), 0))) fun l => by
      obtain ⟨e', aux_sym_7719⟩ := (h (List.ofFn fun j => (l j : ℕ)) (iff_of_list_lem_9.2 ⟨by simp, fun a ha => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
        exact List.mem_range.2 (l j).2⟩)).sound
      obtain ⟨σ, hσ⟩ := eq_of_ring_hom_complex_lem_45 e e'
      refine ⟨_, (hL k _).2 ⟨σ, rfl⟩, ?_⟩
      rw [finset_list_eq_lem_6, map_sum, ← Finset.sum_sub_distrib, Finset.sum_range] at aux_sym_7719
      refine lt_of_eq_of_lt (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
        (aux_sym_7719.trans_eq (by ring))
      simp [hσ, mul_sub]
  obtain ⟨σ, rfl⟩ := (hL k t).1 ht
  refine ⟨e.comp (σ : aux_sym_4014 →+* aux_sym_4014), fun j hj => ?_⟩
  simpa [hj] using h1 ⟨j, hj⟩

local notation "w113919" => List ((ℤ × ℤ) × ℕ) × ℕ

set_option maxHeartbeats 1600000 in
theorem ring_hom_complex_lt_lem [ComputableClass] : ∃ r : ℕ → List ((ℤ × ℤ) × ℕ), Computable r ∧ ∀ k,
    (∃ e : aux_sym_4014 →+* ℂ, ∀ j < k + 1,
      ‖e (computableDef_122 j) - complexDef_208 ((r (k + 1)).getD j ((0, 0), 0))‖ < 1 / 2 ^ (k + 1)) ∧
    ∀ j < k + 1, ‖complexDef_208 ((r (k + 2)).getD j ((0, 0), 0)) - complexDef_208 ((r (k + 1)).getD j ((0, 0), 0))‖ <
      1 / 2 ^ k := by
  obtain ⟨J, aux_sym_7167, aux_sym_4350⟩ := AuxNs810.computable_list_iff_lem_2 aux_lem_26308
  let L : ℕ → List (List aux_sym_4014) := fun k => J ([], (List.range k).map computableDef_122)
  have hL : ∀ k aux_sym_7479, aux_sym_7479 ∈ L k ↔ ∃ g : RingAut aux_sym_4014, ((List.range k).map computableDef_122).map g = aux_sym_7479 :=
    fun k aux_sym_7479 => by simp only [L, aux_sym_4350]; simp
  have hd : Computable fun k => (L k).length := by simp only [L]; fun_prop
  obtain ⟨P, p1, -, p2⟩ := aux_lem_17221 (AuxNs4900.aux_sym_152 hd)
  have c1 : REPred fun y : ((ℕ × (h_step_6309)) × (h_step_6309)) × ℕ =>
      ‖complexDef_208 (y.1.2.1.getD y.2 ((0, 0), 0)) - complexDef_208 (y.1.1.2.1.getD y.2 ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1.1‖ :=
    ((aux_lem_11153.comp (by fun_prop)).aux_sym_60 (aux_lem_11153.comp (by fun_prop))).aux_sym_117
      ((AuxStruct232.aux_sym_121 (Computable.const 2)).mul (complex_of_computable_lem (by fun_prop)))
  have c2 : ∀ k : ℕ, ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ k‖ = 1 / 2 ^ k + 1 / 2 ^ k := fun k => by
    rw [← two_mul]; simp
  have aux_sym_10146 : ComputablePred fun y : (ℕ × (h_step_6309)) × (h_step_6309) => P ((y.1.1 + 1, y.2.1), y.2.2) :=
    aux_lem_18339 p1 (g := fun y : (ℕ × (h_step_6309)) × (h_step_6309) => ((y.1.1 + 1, y.2.1), y.2.2)) (by fun_prop)
  have aux_sym_10046 : ComputablePred fun y : (ℕ × (h_step_6309)) × (h_step_6309) => P ((y.1.1, y.1.2.1), y.1.2.2) :=
    aux_lem_18339 p1 (g := fun y : (ℕ × (h_step_6309)) × (h_step_6309) => ((y.1.1, y.1.2.1), y.1.2.2)) (by fun_prop)
  have aux_sym_6327 : Computable fun y : (ℕ × (h_step_6309)) × (h_step_6309) => List.range y.1.1 := by fun_prop
  have aux_sym_4544 : REPred fun y : (ℕ × (h_step_6309)) × (h_step_6309) => ∀ j ∈ List.range y.1.1,
      ‖complexDef_208 (y.2.1.getD j ((0, 0), 0)) - complexDef_208 (y.1.2.1.getD j ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖ := AuxNs3469.mem_of_computable_list_lem_7 c1 aux_sym_6327
  obtain ⟨F, f1, f2⟩ := computable_lem_572 (r := fun y : (ℕ × (h_step_6309)) × (h_step_6309) => P ((y.1.1 + 1, y.2.1), y.2.2) ∧
      (¬ P ((y.1.1, y.1.2.1), y.1.2.2) ∨ ∀ j ∈ List.range y.1.1,
        ‖complexDef_208 (y.2.1.getD j ((0, 0), 0)) - complexDef_208 (y.1.2.1.getD j ((0, 0), 0))‖ <
          ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖))
    (AuxNs3469.aux_lem_24742 aux_sym_10146.to_re (AuxNs3469.aux_lem_18321 aux_sym_10046.not.to_re aux_sym_4544)) fun y => by
      by_cases hy : P ((y.1, y.2.1), y.2.2)
      · obtain ⟨e, he⟩ := AuxNs4900.sound hL ((p2 _).2 ⟨_, hy⟩)
        obtain ⟨r, r1, r2⟩ := AuxNs4900.aux_sym_3679 (fun k => (L k).length) e (y.1 + 1)
          (η := 1 / 2 ^ y.1) (by positivity)
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        refine ⟨(r, n), hn, .inr fun j hj => ?_⟩
        have : j < y.1 := List.mem_range.1 hj
        rw [c2]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (e (computableDef_122 j)) _).trans_lt
          (add_lt_add (r2 j (by omega)) (he j this))
      · obtain ⟨e⟩ := ring_hom_complex_nonempty_lem_5
        obtain ⟨r, r1, -⟩ := AuxNs4900.aux_sym_3679 (fun k => (L k).length) e (y.1 + 1) one_pos
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        exact ⟨(r, n), hn, .inl hy⟩
  obtain ⟨s, hs, s1⟩ : ∃ s : ℕ → h_step_6309, Computable s ∧ ∀ n, s (n + 1) = F (n, s n) :=
    ⟨fun z => (List.range z).foldl (fun x n => F (n, x)) ([], 0),
      by fun_prop, fun n => by simp [List.range_succ]⟩
  have s2 : ∀ k, P ((k + 1, (s (k + 1)).1), (s (k + 1)).2) := fun k => by
    rw [s1]; exact (f2 (k, s k)).1
  refine ⟨fun k => (s k).1, by fun_prop, fun k => ⟨AuxNs4900.sound hL ((p2 _).2 ⟨_, s2 k⟩), fun j hj => ?_⟩⟩
  have := (f2 (k + 1, s (k + 1))).2.resolve_left (not_not.2 (s2 k)) j (List.mem_range.2 hj)
  rw [c2, ← s1] at this
  exact this.trans_eq (by ring)

theorem ring_hom_complex_exists_lem_5 [ComputableClass] : ∃ e : aux_sym_4014 →+* ℂ, AuxStruct232 e := by
  obtain ⟨r, hr, h⟩ := ring_hom_complex_lt_lem
  choose w hw using fun k => (h k).1
  obtain ⟨e, he⟩ := AuxNs6566.aux_lem_376 (hyperfilter ℕ) (fun k z => w k z) (by simp) (by simp) (by simp)
  have h1 : ∀ m j, j < m + 1 → ∀ k, m ≤ k →
      ‖complexDef_208 ((r (k + 1)).getD j ((0, 0), 0)) - complexDef_208 ((r (m + 1)).getD j ((0, 0), 0))‖ ≤
        2 / 2 ^ m - 2 / 2 ^ k := by
    intro m j hj k hk
    induction hk with
    | refl => simp
    | @step k hk ih =>
      have := (h k).2 j (by have : m ≤ k := hk; omega)
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add this.le ih).trans_eq ?_)
      rw [Nat.succ_eq_add_one]
      ring
  refine ⟨e, fun x => (r (Encodable.encode x.1 + x.2 + 1 + 1)).getD (Encodable.encode x.1) ((0, 0), 0),
    by fun_prop, fun z n => ?_⟩
  obtain ⟨k, aux_sym_5336, aux_sym_5555⟩ := ((he z).and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop (Encodable.encode z + n + 1)))).exists
  have a1 := hw k (Encodable.encode z) (by omega)
  have a2 := h1 (Encodable.encode z + n + 1) (Encodable.encode z) (by omega) k aux_sym_5555
  have a3 : computableDef_122 (Encodable.encode z) = z := by simp [computableDef_122]
  rw [a3, aux_sym_5336] at a1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a1.le a2).trans ?_)
  have aux_sym_6438 : (2 : ℝ) / 2 ^ (Encodable.encode z + n + 1) ≤ 1 / 2 ^ n := by
    rw [pow_succ, mul_comm, ← div_div, div_self two_ne_zero]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have aux_sym_6135 : (1 : ℝ) / 2 ^ (k + 1) ≤ 2 / 2 ^ k := by
    have : (1 : ℝ) / 2 ^ (k + 1) = 2 / 2 ^ k / 4 := by ring
    have : (0 : ℝ) < 2 / 2 ^ k := by positivity
    linarith
  linarith

end aux_sym_9224
