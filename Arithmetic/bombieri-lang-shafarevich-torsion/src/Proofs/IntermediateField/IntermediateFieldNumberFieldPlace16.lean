import Proofs.General.AuxDefs8
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEqZero

noncomputable section

open NumberField Height Real Module aux_sym_4033 aux_sym_4033.aux_sym_7037.AuxNs1639 aux_sym_5167 aux_sym_7646.B

namespace aux_sym_7646.D

open IntermediateFieldNumberFieldNs49 in
theorem aux_lem_17595 : AuxStruct3 → AuxNs5216.AuxNs100 → numberFieldPlaceMvpolyDef_28 → derivationMatrixDetDef_18 → auxDef_12995 := by
  intro o aux_sym_6865 _ aux_sym_3081 E ι _ _ _ s p m x ψ τ f top ind aux_sym_1305 fr r₀
  classical
  obtain ⟨K, _, _, j, t, rfl, hj⟩ := aux_sym_60 τ
  obtain ⟨aux_sym_5862, d, δ, du, hd⟩ := aux_sym_363 o.aux_sym_7306 j t ind fun y => (hj _).2 ⟨y, rfl⟩
  obtain ⟨c, M₀, u, J, T, T₁, aux_sym_1090, aux_sym_4565, aux_sym_5952, h_step_48776, hb⟩ := aux_sym_3081 E ι s p m x ψ _ f top ind aux_sym_1305 fr δ du
  choose u₀ hu using fun a i => (hj _).1 ((aux_sym_5952 a).2.2 i)
  have u1 : ∀ a i, u a i ≠ 0 := fun a => aux_sym_139 (fun b => δ b) (u a) ((aux_sym_5952 a).1.symm.trans_ne (aux_sym_5952 a).2.1)
  have on : ∀ a, j (aux_sym_62 t a) = aux_sym_62 (j ∘ t) a := Fin.cases (map_one j) fun _ => rfl
  have aux_sym_9003 : ∀ a, aux_sym_62 (j ∘ t) a ≠ 0 := Fin.cases one_ne_zero ind.ne_zero
  let P : aux_sym_4157.Pair :=
    { K := K, M := p, x := aux_sym_62 t, x_zero := rfl, x_ne := fun a e => aux_sym_9003 a (by rw [← on, e, map_zero]), intermediate_field_fld_3 := aux_sym_5862
      n := p, aux_sym_1508 := d, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _, proper := ⟨0, by simp⟩ }
  have h_step_38518 : ∀ a, j (P.aux_sym_10671 (u₀ a)) = J a := fun a =>
    (aux_sym_211 j (fun b => d b) (fun b => δ b) hd (u₀ a)).trans (by simp only [hu]; exact (aux_sym_5952 a).1.symm)
  obtain ⟨G, hG⟩ := aux_sym_6865 P (Fin c) u₀ (fun a i e => u1 a i ((hu a i).symm.trans ((congrArg j e).trans (map_zero j))))
    (fun a e => (aux_sym_5952 a).2.1 ((h_step_38518 a).symm.trans ((congrArg j e).trans (map_zero j)))) (1 / (2 * (m + 1))) (by positivity)
  choose C hC using fun n => hG n (Set.mem_univ n)
  have lo : ∀ y, AuxNs1402 (j ∘ t) (j y) := fun y =>
    isAlgebraic_algebraMap (⟨j y, (hj _).2 ⟨y, rfl⟩⟩ : IntermediateField.adjoin ℚ (Set.range (j ∘ t)))
  obtain ⟨T₀, aux_sym_7933, aux_sym_1850, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_decl_384 (AuxNs1402 (j ∘ t)) (fun _ h => IsAlgebraic.inv h) (a := aux_sym_62 (j ∘ t)) (b := J)
    (c := u) (G := Finset.image (fun y : K => j y) G) aux_sym_4565 (fun a => on a ▸ lo _) (fun a => h_step_38518 a ▸ lo _) (fun a i => hu a i ▸ lo _) h_step_48776
    fun y h => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      exact lo z
  refine ⟨T₀, T₁, 2 * (m * ∑ n ∈ Finset.range (r₀ + 1), |C n| + r₀ * (m + 2) * (1 + log M₀)), aux_sym_7933,
    fun F _ _ M B ev hr M0 aux_sym_5197 ⟨φ, h⟩ good a₀ => ?_⟩
  have n0 : ∀ y ∈ T₀, y ≠ 0 → ev y ≠ 0 := fun y k => nz h (aux_sym_5197 k) (aux_sym_5197 (aux_sym_1850 y k))
  have h_step_11849 : (T : Set E) ⊆ B := fun y k => aux_sym_5197 (s1 k)
  obtain ⟨a, b, tt, S, ht, hS, k⟩ := aux_decl_171 (m := m) (τ := fun a => ev (aux_sym_62 (j ∘ t) a)) (u := fun a i => ev (u a i))
    (J := fun a => ev (J a)) M0 aux_sym_1090 (n0 f aux_sym_7098 aux_sym_1305) (fun a => n0 _ (aux_sym_9858 a) (aux_sym_9003 a)) (fun a => n0 _ (aux_sym_4813 a) (aux_sym_5952 a).2.1)
    (fun a i => n0 _ (aux_sym_2697 a i) (u1 a i)) (fun w => (hb B F ev w.1 h_step_11849 ⟨φ, h⟩).1
      fun q => (w.map_ratCast q).trans (by rw [← Rat.norm_cast_real, Real.norm_eq_abs]))
    (fun w => ((hb B F ev w.1 h_step_11849 ⟨φ, h⟩).2 w.add_le).1) fun w aux_sym_3055 aux_sym_2416 => by
      obtain ⟨B', aux_sym_6025, h', aux_sym_7769, aux_sym_4870, aux_sym_2778, y2⟩ := good w aux_sym_3055
      have q := ((hb B' F aux_sym_6025 w.1 (fun y k => (aux_sym_4870 y (s1 k)).1) h').2 w.add_le).2 aux_sym_7769 aux_sym_2416 aux_sym_2778 y2
      simp only [(aux_sym_4870 _ aux_sym_7098).2, fun a => (aux_sym_4870 _ (aux_sym_9858 a)).2, fun a => (aux_sym_4870 _ (aux_sym_4813 a)).2, fun a i => (aux_sym_4870 _ (aux_sym_2697 a i)).2] at q
      exact q
  obtain ⟨A, χ, hA, hq, hχ⟩ := aux_sym_7325 h j
  let z : V.AuxStruct13 K F := ⟨A, χ⟩
  have aux_sym_529 : ∀ (y : K) {y' : E}, j y = y' → y' ∈ T₀ → z.val y = ev y' := fun y y' e k => by
    subst e
    exact (dif_pos (hA y (aux_sym_5197 k))).trans (hχ ⟨y, hA y (aux_sym_5197 k)⟩)
  have main : V.aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u₀ β))) (fun β i => z.val (u₀ β i)) a b ≤
      1 / (2 * (m + 1)) * logHeight (fun i => z.val (aux_sym_62 t i)) + C (finrank ℚ F) * (1 + log |(discr F : ℝ)|) :=
    hC _ F rfl z (fun g k => hA g (aux_sym_5197 (s2 (Finset.mem_image_of_mem _ k)))) hq a b
  rw [funext fun β => aux_sym_529 _ (h_step_38518 β) (aux_sym_4813 β), funext₂ fun β i => aux_sym_529 _ (hu β i) (aux_sym_2697 β i), funext fun i => aux_sym_529 _ (on i) (aux_sym_9858 i)] at main
  have fs : ∑ w : InfinitePlace F, w.mult * log (w (ev (J (a w)))) + ∑ w ∈ S, (log (w (ev (J (b w)))) - tt w) ≤
      V.aux_sym_5267 (fun β => ev (J β)) (fun β i => ev (u β i)) a b := by
    rw [V.aux_sym_5267, finsum_eq_sum_of_support_subset (s := S) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 : w (ev (J (b w))) = 1 := (hS w r (b w)).1
      have aux_sym_1252 : ∀ i, w (ev (u (b w) i)) = 1 := (hS w r (b w)).2
      simp only [r2, aux_sym_1252, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ aux_le_lem_10587 w
      · exact e.ge
  exact (aux_sym_271 (τ := fun a => ev (aux_sym_62 (j ∘ t) a)) ((h 1).trans (map_one φ)) a₀.succ).trans
    (IntermediateFieldNumberFieldNs49.aux_sym_373 k (fs.trans main) (Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hr))) (logHeight_nonneg _) (Nat.cast_le.2 hr) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (aux_decl_142 F) (log_natCast_nonneg _) (log_natCast_nonneg _))

end aux_sym_7646.D
