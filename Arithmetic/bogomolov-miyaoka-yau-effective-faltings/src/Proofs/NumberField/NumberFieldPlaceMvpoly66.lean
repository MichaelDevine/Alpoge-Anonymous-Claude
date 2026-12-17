import Proofs.NumberField.NumberFieldPlaceMvpoly84
import Proofs.Finset.FinsetSumLe4

open scoped BigOperators
open Classical
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

open AuxNs2294 aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 in
theorem aux_lem_17676 : AuxNs2294 := by
  intro h2 hloc hcc hfin hinf hsum h_step_39156 aux_sym_5024 hmono F _ _ x θ a b r hr hb hθ h_step_43670 hineq
  have aux_sym_4352 : 2 ≤ r := by omega
  have habc : a * b * (a + b) ≠ 0 := hb.eq.2
  have hS : ∀ v, v ∈ aux_sym_5528 a b habc ↔ a * b * (a + b) ∈ v.asIdeal := aux_iff_lem_533 a b habc
  have h_step_30401 := hsum F x θ a b (aux_sym_5528 a b habc) (top a b) (aux_sym_5624 a b) (low a b) hb hS
    (fun v _ => ⟨aux_sym_232 a b v, aux_eq_lem_3611 a b v⟩) (aux_sym_7602 a b)
  dsimp only at h_step_30401
  obtain ⟨A1, A2, aux_sym_8971, aux_sym_705, aux_sym_8648⟩ := h_step_30401
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_42243 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_127 v := fun v => Real.log_nonneg (by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this)
  have ha0 : a ≠ 0 := fun h => habc (by rw [h]; ring)
  have aux_sym_989 : b ≠ 0 := fun h => habc (by rw [h]; ring)
  have h_step_6154 : a + b ≠ 0 := fun h => habc (by rw [h]; ring)
  have h_step_26621 : ∀ v, ∀ i, aux_sym_61 v (![a, b, a + b] i) ≤ aux_sym_61 v (a * b * (a + b)) := by
    intro v i
    rw [aux_lem_136 v (mul_ne_zero ha0 aux_sym_989) h_step_6154, aux_lem_136 v ha0 aux_sym_989]
    fin_cases i <;> simp <;> omega
  have hex : ∀ v, aux_sym_5624 a b v ≤ aux_sym_61 v (a * b * (a + b)) := fun v => (Nat.sub_le _ _).trans (h_step_26621 v _)
  have h_step_53585 : 0 ≤ ∑ v ∈ aux_sym_5528 a b habc, (aux_sym_5624 a b v : ℝ) * aux_sym_127 v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_step_42243 v)
  have hr' : (10 : ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (4 * r : ℝ) ≤ θ := by
    have h_step_9739 : ∑ v ∈ aux_sym_5528 a b habc, (aux_sym_5624 a b v : ℝ) * aux_sym_127 v ≤
        ∑ v ∈ aux_sym_5528 a b habc, (aux_sym_61 v (a * b * (a + b)) : ℝ) * aux_sym_127 v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hex v) (h_step_42243 v)
    have h1 : (finrank ℚ F : ℝ) * (3 * aux_sym_4157.ht x - 8) ≤ finrank ℚ F * (3 * θ) := by linarith
    have := le_of_mul_le_mul_left h1 hd
    nlinarith
  have hT := aux_lt_lem_28 r (by omega)
  have hk := aux_lem_621 r (by omega)
  have h_step_54337 : 0 ≤ θ := le_trans (aux_le_lem_8466 a) hb.le.1
  choose t ht using aux_sym_3478 hcc aux_sym_4352 hfin hinf hb h4 (aux_sym_5528 a b habc) hS
  refine ⟨⟨θ, aux_sym_257 r, aux_sym_296 a b t, (fun f => f.aux_sym_282), (fun f => f.lead ^ aux_decl_196 r),
      (fun f => aux_decl_196 r * f.auxDef_488), (fun f ψ => ∏ s, f.aux_sym_198 s ^ (ψ s : ℕ)),
      (fun f ψ => ∑ s, (ψ s : ℕ) * f.auxDef_5871 s), use hcc aux_sym_4352 θ a b (aux_sym_5528 a b habc) t,
      aux_sym_5528 a b habc, aux_sym_205 hcc aux_sym_4352 a b, up hcc aux_sym_4352 θ a b t, (fun v => .inr (low a b v)),
      aux_decl_754 hcc aux_sym_4352 θ a b t, 250000 * r + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, fun i => ?_, ?_⟩
  · refine ⟨hb.le.2.2.2, aux_lem_576 r (by omega), fun l => ?_⟩
    obtain ⟨hw0, hwk⟩ := (h_step_39156 r (aux_decl_196 r) (auxDef_10076 r) (.inr 0) hT hk).1 l
    refine ⟨hw0, hwk, ?_⟩
    rcases l with i | ⟨f, i⟩
    · fin_cases i
      · exact ⟨aux_lem_29233 h2 hloc hb.mem.1, by simpa [aux_sym_296, aux_sym_257] using hb.le.1⟩
      · exact ⟨aux_lem_29233 h2 hloc hb.mem.2, by simpa [aux_sym_296, aux_sym_257] using hb.le.2.1⟩
    · exact ⟨((ht f).1.flat.2 i).1, by simpa [aux_sym_296, aux_sym_257] using ((ht f).1.flat.2 i).2⟩
  · intro f
    refine ⟨(h_step_39156 r (aux_decl_196 r) (auxDef_10076 r) f hT hk).2.1, ?_⟩
    rw [aeval_eq_of_mvpoly_lem_57 a b t f (aux_eq_lem_10044 f)]
    exact (ht f).1.rel
  · intro f
    refine ⟨(h_step_39156 r (aux_decl_196 r) (auxDef_10076 r) f hT hk).2.2.1, ?_, ?_⟩
    · rw [map_pow]; exact pow_ne_zero _ (aux_sym_794 θ a b t (ht f).1)
    · rw [map_pow]
      calc aux_sym_2211 (aeval (aux_sym_296 a b t) f.lead ^ aux_decl_196 r) ≤ aux_decl_196 r * aux_sym_2211 (aeval (aux_sym_296 a b t) f.lead) := aux_lem_26450 _ _
        _ ≤ aux_decl_196 r * (f.auxDef_488 * θ) := by gcongr; exact aeval_le_lem_9 θ a b t (ht f).1 h_step_54337
        _ = _ := by push_cast; ring
  · intro f ψ _
    refine ⟨(h_step_39156 r (aux_decl_196 r) (auxDef_10076 r) f hT hk).2.2.2.2 ψ, ?_⟩
    rw [map_prod]
    refine (sum_prod_lem_17 _ _).trans ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [map_pow, aeval_eq_of_mvpoly_lem_57 a b t f (aux_eq_lem_5052 f s)]
    refine (aux_lem_26450 _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((ht f).1.form s).2 (by positivity)
  · intro v aux_sym_6589 ψ hψ
    show _ ∈ v.asIdeal ^ ⌈aux_sym_3921 hcc aux_sym_4352 θ a b t (aux_sym_205 hcc aux_sym_4352 a b v) (.inl v)⌉₊
    generalize hf : aux_sym_205 hcc aux_sym_4352 a b v = f at hψ ⊢
    have hmem := (Finset.mem_filter.1 hψ).2 (.inl v) ⟨aux_sym_6589, hf⟩
    have aux_sym_8036 : ∀ s, aeval (aux_decl_682 a b (t f)) (f.aux_sym_198 s) ≠ 0 := fun s => ((ht f).1.form s).1
    apply aux_mem_lem_897
    have heq : aeval (aux_sym_296 a b t) (∏ s, f.aux_sym_198 s ^ (ψ s : ℕ)) =
        ∏ s, aeval (aux_decl_682 a b (t f)) (f.aux_sym_198 s) ^ (ψ s : ℕ) := by
      rw [map_prod]; exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aeval_eq_of_mvpoly_lem_57 a b t f (aux_eq_lem_5052 f s)]
    rw [heq, prod_of_finset_lem_6 v _ _ (fun s => pow_ne_zero _ (aux_sym_8036 s))]
    simp only [aux_lem_108 v (aux_sym_8036 _)]
    rw [Nat.ceil_le]
    push_cast
    exact hmem
  · intro v ψ hψ
    show v _ * Real.exp (aux_decl_754 hcc aux_sym_4352 θ a b t v + _) ≤ _
    unfold aux_decl_754
    have hmem := (Finset.mem_filter.1 hψ).2 (.inr v) rfl
    generalize hj : low a b v = j at hψ hmem ⊢
    have aux_sym_8036 : ∀ s, ((aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) s) : 𝓞 F) : F) ≠ 0 := fun s h =>
      ((ht (.inr j)).1.form s).1 (by exact_mod_cast h)
    have hpos : ∀ s, 0 < v ((aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) s) : 𝓞 F) : F) := fun s =>
      (InfinitePlace.pos_iff).2 (aux_sym_8036 s)
    have heq : aeval (aux_sym_296 a b t) (∏ s, aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) s ^ (ψ s : ℕ)) =
        ∏ s, aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) s) ^ (ψ s : ℕ) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun s _ => by rw [map_pow, aeval_eq_of_mvpoly_lem_57 a b t _ (aux_eq_lem_5052 _ s)]
    have hlead : aux_sym_371.lead (Sum.inr j : aux_sym_371 r) = aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) 5 := by
      simp [aux_sym_371.lead, aux_sym_371.aux_sym_303, aux_sym_371.shift, aux_sym_371.e, aux_sym_371.aux_sym_198]
    have heq' : aeval (aux_sym_296 a b t) (aux_sym_371.lead (Sum.inr j : aux_sym_371 r) ^ aux_decl_196 r) =
        aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) 5) ^ aux_decl_196 r := by
      rw [map_pow, aeval_eq_of_mvpoly_lem_57 a b t _ (aux_eq_lem_771 _), hlead]
    rw [heq, heq']
    push_cast
    rw [map_prod, map_pow]
    simp only [map_pow]
    have hA : 0 < ∏ s, v ((aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) s) : 𝓞 F) : F) ^ (ψ s : ℕ) :=
      Finset.prod_pos fun s _ => pow_pos (hpos s) _
    rw [← Real.exp_log hA, ← Real.exp_log (pow_pos (hpos 5) _), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
      Real.log_prod fun s _ => (pow_pos (hpos s) _).ne', Real.log_pow]
    simp only [Real.log_pow]
    have aux_sym_5417 : ∀ s, Real.log (v ((aeval (aux_decl_682 a b (t (.inr j))) (aux_sym_371.aux_sym_198 (Sum.inr j : aux_sym_371 r) s) : 𝓞 F) : F)) =
        aux_sym_371.auxDef_5871 (Sum.inr j : aux_sym_371 r) s * θ - aux_sym_4989 θ a b t (.inr j) (.inr v) s := fun s => by
      show _ = _ - (_ - _); ring
    simp only [aux_sym_5417]
    have hlo : aux_sym_371.auxDef_10798 (Sum.inr j : aux_sym_371 r) (aux_sym_4989 θ a b t (.inr j) (.inr v)) = aux_sym_4989 θ a b t (.inr j) (.inr v) 5 := by
      simp [aux_sym_371.auxDef_10798, aux_sym_371.e]
    have h_step_45958 : (aux_sym_371.auxDef_488 (Sum.inr j : aux_sym_371 r) : ℝ) = aux_sym_371.auxDef_5871 (Sum.inr j : aux_sym_371 r) 5 := by
      simp [aux_sym_371.auxDef_488, aux_sym_371.shift, aux_sym_371.e, aux_sym_371.auxDef_5871, aux_sym_371.aux_sym_257]
    rw [hlo]
    push_cast
    rw [h_step_45958]
    have h2 : ∑ s, (ψ s : ℝ) * (aux_sym_371.auxDef_5871 (Sum.inr j : aux_sym_371 r) s * θ - aux_sym_4989 θ a b t (.inr j) (.inr v) s) =
        (∑ s, (ψ s : ℝ) * aux_sym_371.auxDef_5871 (Sum.inr j : aux_sym_371 r) s) * θ - ∑ s, (ψ s : ℝ) * aux_sym_4989 θ a b t (.inr j) (.inr v) s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h2]
    push_cast at hmem
    nlinarith [hmem]
  · have hR : numberFieldFinrankLogDef_102 F ≤ θ := by
      have h := hb.le.2.2.2
      unfold numberFieldFinrankLogDef_47 at h
      push_cast at h
      nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
    exact sum_le_of_finset_lem_106 _ h_step_42243 (fun v => by positivity) (log_le_of_place_lem_8 hcc aux_sym_4352 θ a b _ t ht)
      (fun v aux_sym_6589 => aux_le_lem_78 hcc aux_sym_4352 θ a b _ t ht v aux_sym_6589 (aux_le_lem_5707 v habc ((hS v).1 aux_sym_6589)) (hex v))
      (log_le_of_place_lem_17 hcc aux_sym_4352 θ a b _ t ht) (by exact_mod_cast InfinitePlace.sum_mult_eq) aux_sym_8971 aux_sym_8648 hR h4
      (by exact_mod_cast aux_lt_lem_28 r (by omega)) (by positivity) hd.le (aux_le_lem_3635 r (by omega))
  · have hP : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) :=
      Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (log_le_of_place_lem_8 hcc aux_sym_4352 θ a b _ t ht v)
    have hT' : (aux_decl_196 r : ℝ) = 100000 * r := by unfold aux_decl_196; push_cast; ring
    have hF := Finset.sum_le_sum fun v aux_sym_6589 => mul_le_mul_of_nonneg_right
      (aeval_le_lem_6 hcc aux_sym_4352 θ a b (aux_sym_5528 a b habc) t ht v aux_sym_6589) (h_step_42243 v)
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left
      (log_le_of_place_lem_5 hcc aux_sym_4352 θ a b (aux_sym_5528 a b habc) t ht v) (by positivity : (0 : ℝ) ≤ v.mult)
    have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hL : (r : ℝ) * ∑ v ∈ aux_sym_5528 a b habc, (auxDef_576 hcc aux_sym_4352 a b v : ℝ) * aux_sym_127 v ≤
        r * ∑ v ∈ aux_sym_5528 a b habc, ((min (aux_sym_5624 a b v) 1 : ℕ) : ℝ) * aux_sym_127 v +
        (r + 2) * ∑ v ∈ aux_sym_5528 a b habc, (auxDef_8222 v : ℝ) * aux_sym_127 v + ∑ v ∈ aux_sym_5528 a b habc, (aux_sym_5624 a b v : ℝ) * aux_sym_127 v := by
      have := Finset.sum_le_sum fun v (_ : v ∈ aux_sym_5528 a b habc) => mul_le_mul_of_nonneg_right
        (by exact_mod_cast (aux_lem_20090 hcc aux_sym_4352 a b v).2.2 : (r : ℝ) * (auxDef_576 hcc aux_sym_4352 a b v : ℝ) ≤
          r * ((min (aux_sym_5624 a b v) 1 : ℕ) : ℝ) + (r + 2) * (auxDef_8222 v : ℝ) + (aux_sym_5624 a b v : ℝ)) (h_step_42243 v)
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at this
      linarith [this]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hF
    simp only [← mul_assoc a b (a + b)] at hF
    have hI' : ∀ v : InfinitePlace F, (v.mult : ℝ) * ((100000 * r - 100003 : ℝ) *
        (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) - (600000 * r ^ 2 + 20 * r)) =
        (100000 * r - 100003 : ℝ) * ((v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F)))) -
        (600000 * r ^ 2 + 20 * r) * (v.mult : ℝ) := fun v => by ring
    simp only [hI', Finset.sum_sub_distrib, ← Finset.mul_sum, hm] at hI
    set aux_sym_5618 := ∑ v ∈ aux_sym_5528 a b habc, (aux_sym_5624 a b v : ℝ) * aux_sym_127 v with h_step_18457
    set AuxNs6524 := ∑ v ∈ aux_sym_5528 a b habc, (aux_sym_61 v (![b, a, a] (top a b v)) : ℝ) * aux_sym_127 v with h_step_18968
    set SL := ∑ v ∈ aux_sym_5528 a b habc, (auxDef_576 hcc aux_sym_4352 a b v : ℝ) * aux_sym_127 v with h_step_48376
    set h_step_5545 := ∑ v ∈ aux_sym_5528 a b habc, (aux_sym_61 v (a * b * (a + b)) : ℝ) * aux_sym_127 v with h_step_24243
    set PP := ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - Real.log (v ((![a, b, a + b] (low a b v) : 𝓞 F) : F))) with h_step_5292
    have G := aux_le_lem_5105 r (finrank ℚ F) (aux_sym_4157.ht x) θ (aux_sym_4157.finrankIdealLogDef_6 x) (numberFieldFinrankLogDef_102 F) _ _ _ _ _ _ _ hr' hd hθ h_step_43670 hineq
      h_step_53585 hP hL aux_sym_705 aux_sym_8648 A1 A2 aux_sym_8971
    rw [hT'] at hF
    beta_reduce
    push_cast
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (le_trans G (le_trans (le_of_eq ?_) (add_le_add hF hI)))
    · clear * -; ring
    · clear_value aux_sym_5618 AuxNs6524 SL h_step_5545 PP
      clear * -
      ring
  · exact ⟨rfl, rfl⟩
  · intro p _ hp B A P h_step_6520 hP
    have aux_sym_9068 := aux_lem_13978 r (by omega)
    have h_step_18917 : aux_decl_196 r * auxDef_11620 r < p := by have := aux_le_lem_10322 r (by omega); omega
    have hp2 : p ≠ 2 := by have := aux_le_lem_10322 r (by omega); unfold aux_decl_196 at this h_step_18917; omega
    have h_step_28935 : P ∈ submoduleDef_45 p _ (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) 1 3 := by
      have h3 := (aux_sym_5024 p r (.inr 0) Empty (fun e => e.elim) (fun e => e.elim) (B 0) (A 0) hp2
        (by have := aux_sym_2272 r (by omega) (.inr 0 : aux_sym_371 r); omega) (h_step_6520 0) (fun e => e.elim)).1
      rw [← hP (.inr 0)]; exact h3
    refine ⟨?_, fun f => ?_⟩
    · have := aux_mem_lem_1507 h_step_28935 (aux_decl_196 r)
      rw [aux_sym_6919] at this ⊢
      intro m hm
      refine (this m hm).trans ?_
      have : (aux_decl_196 r : ℝ) * 3 ≤ auxDef_10076 r := by exact_mod_cast (by
          have h_step_21241 : 3 ≤ auxDef_11620 r := by unfold auxDef_11620; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
          have := aux_le_lem_10322 r (by omega)
          have := Nat.mul_le_mul_left (aux_decl_196 r) h_step_21241
          omega : aux_decl_196 r * 3 ≤ auxDef_10076 r)
      exact_mod_cast this
    · have hO := aux_sym_5024 p r f {w : aux_sym_9762 F // auxDef_3138 hcc aux_sym_4352 a b (aux_sym_5528 a b habc) f w}
        (fun w => aux_sym_4989 θ a b t f w.1) (fun w => aux_sym_5421 hcc aux_sym_4352 θ a b t f w.1) (B f.aux_sym_288) (A f.aux_sym_288) hp2
        (by have := aux_sym_2272 r (by omega) f; omega) (h_step_6520 _) (fun w => aux_lem_2899 hcc aux_sym_4352 θ a b _ t ht f w.1 w.2)
      rw [hP f] at hO
      have hmem := Submodule.mem_inf.1 hO.2
      refine hmono p (AuxNs4792 r) (aux_sym_371 r) {w : aux_sym_9762 F // auxDef_3138 hcc aux_sym_4352 a b (aux_sym_5528 a b habc) f w} (aux_sym_257 r)
        (fun f => f.aux_sym_282) f.aux_sym_198 f.auxDef_5871 (fun w => aux_sym_4989 θ a b t f w.1) (auxDef_11620 r) (aux_decl_196 r) (auxDef_10076 r)
        (250000 * r + 1 + aux_decl_196 r * f.auxDef_488) (f.auxDef_488 + 5 / 2 + 1 / (2 * p))
        (fun w => f.auxDef_10798 (aux_sym_4989 θ a b t f w.1) + aux_sym_5421 hcc aux_sym_4352 θ a b t f w.1 +
          (1 / 2 - 1 / (2 * p)) * aux_sym_4989 θ a b t f w.1 1) f.lead P (use hcc aux_sym_4352 θ a b (aux_sym_5528 a b habc) t f)
        (fun w s => (aux_lem_2899 hcc aux_sym_4352 θ a b _ t ht f w.1 w.2).nonneg s)
        (fun s => (h_step_39156 r (aux_decl_196 r) (auxDef_10076 r) f hT hk).2.2.2.1 s) hmem.1 hmem.2 ?_ aux_sym_9068 ?_
      · have hp' : (aux_decl_196 r : ℝ) < p := by exact_mod_cast h_step_18917.trans_le' (Nat.le_mul_of_pos_right _ (by unfold auxDef_11620; positivity))
        have h1 : (aux_decl_196 r : ℝ) * (1 / (2 * p)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith [(by positivity : (0 : ℝ) ≤ aux_decl_196 r)])]; linarith
        have hT' : (aux_decl_196 r : ℝ) = 100000 * r := by unfold aux_decl_196; push_cast; ring
        have e1 : (aux_decl_196 r : ℝ) * (f.auxDef_488 + 5 / 2 + 1 / (2 * p)) =
            aux_decl_196 r * f.auxDef_488 + 250000    * r + aux_decl_196 r * (1 / (2 * p)) := by
          linear_combination (5 / 2 : ℝ) * hT'
        refine le_trans (le_of_eq e1) ?_
        push_cast
        linarith
      · intro ψ hψ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun w hw => ?_⟩
        have h := hψ ⟨w, hw⟩
        have h_step_6791 := (aux_lem_2899 hcc aux_sym_4352 θ a b _ t ht f w hw).nonneg 1
        have hp' : (aux_decl_196 r : ℝ) ≤ p := by
          exact_mod_cast (h_step_18917.trans_le' (Nat.le_mul_of_pos_right _ (by unfold auxDef_11620; positivity))).le
        have h_step_41466 : (0 : ℝ) < aux_decl_196 r := by exact_mod_cast hT
        have hq : 1 / (2 * (p : ℝ)) ≤ 1 / (2 * aux_decl_196 r) := one_div_le_one_div_of_le (by linarith) (by linarith)
        have key : (aux_decl_196 r : ℝ) * ((1 / 2 - 1 / (2 * aux_decl_196 r)) * aux_sym_4989 θ a b t f w 1) ≤
            aux_decl_196 r * ((1 / 2 - 1 / (2 * p)) * aux_sym_4989 θ a b t f w 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h_step_6791) h_step_41466.le
        unfold aux_sym_3921
        simp only at h
        nlinarith [key, h]

end aux_sym_5167.Flat.AuxNs21
