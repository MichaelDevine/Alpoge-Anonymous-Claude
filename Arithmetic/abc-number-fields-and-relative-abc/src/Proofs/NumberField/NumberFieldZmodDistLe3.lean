import Proofs.NumberField.NumberFieldZmodDistLe4
import Proofs.WittVector.WittMatrixDet15

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open aux_sym_5167.aux_sym_10058.AuxNs4887.AuxNs4321 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)

namespace AuxNs4601
theorem sum_le_lem_421 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    finsetCardDef_61 top o ≤ ∑ α, o α := by
  classical
  rw [finsetCardDef_61, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem zmod_dist_le_lem_13 (aux_sym_1167 : auxDef_9707) (house : AuxNs2119) {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}
    (hN : L.AuxNs220) {K k : ℕ}
    (un : AuxNs4519 L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.AuxStruct209 (K + 2) L.ρ (K + 2) N u) {s : A.AuxStruct4}
    {q m : ℕ} (hq : 0 < q) (h_step_14307 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : aux_sym_2211 s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.AuxNs6603 L.μ₁ fun P => ∃ t : AuxNs265 P.1, IsUnit ((q ^ m : ℕ) : AuxNs265 P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : AuxNs265 P.1))) ∧ dist (A.auxDef_6224 P (aux_decl_476 C s (q ^ m)))
        (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) (fun v => A.auxDef_6224 P (u v))
                 (auxDef_5373 t)) ≤ 1 := by
  have M := aux_sym_1167 L.S
  have aux_sym_6704 := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.aux_sym_8652.1.red C
  have int := (house (0 : A.AuxStruct4) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.AuxStruct4) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.AuxStruct4) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (h_step_14307.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.fld_937 below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.fld_2681)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.aux_sym_5341.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : AuxNs265 P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : AuxNs265 P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : AuxNs265 P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.aux_sym_3494.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end AuxNs4601
open AuxNs4601

set_option maxHeartbeats 600000 in
theorem aux_lem_23439 : auxDef_6219 := by
  intro aux_sym_1167 house point move aux_sym_1260 metric gram aux_sym_8482 finish order aux_sym_3472 full aux aux_sym_566 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c aux_sym_7415 aux_sym_6569 aux_sym_8187 hs hY off lift Z aux_sym_662
  obtain ⟨y, ⟨fin, aux_sym_5829, hD⟩, rep⟩ := lift Z aux_sym_662
  obtain ⟨K, k, un⟩ : ∃ K k, AuxNs4519 L K k := ⟨_, _, aux_sym_9480 hN⟩
  have M := aux_sym_1167 L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o aux_sym_7415.order
  obtain ⟨h0, h_step_18052, hT, below, errs, -, aux_sym_9049, aux_sym_3388⟩ := un.height
  obtain ⟨-, h_step_50741, h_step_34740, space⟩ := un.aux_sym_5341
  obtain ⟨aux_sym_5923, aux_sym_6604, aux_sym_3545, x1, h_step_53784⟩ := un.range
  have sep : AuxNs163 top bot := ⟨fun β β' h =>
      Sum.inl_injective (aux_sym_6569.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (aux_sym_6569.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have h_step_24890 : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast aux_sym_7415.aux_sym_4293
  have aux_sym_1670 : ∑ α, o α ≤ L.U := le_of_add_le_left aux_sym_7415.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left aux_sym_7415.card
  have h_step_47251 := hN.aux_sym_10912.1
  have h_step_49238 := un.aux_sym_3494.1
  have aux_sym_3731 : 0 ≤ L.μ₁ := by linarith
  have h_step_53079 : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_step_24890 (by linarith))
  have aux_sym_1713 : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_step_24890 aux_sym_3731)
  have aux_sym_425 : ∀ p, L.π ≤ p → L.S.AuxStruct302 Z p :=
      fun p hp P hP => ((aux_sym_1260 Z _ L.x aux_sym_662).1 L.S aux_sym_7415.aux_sym_7269 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.aux_sym_10912).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, AuxNs6901 P w → ∀ t, AuxNs6901 P (auxDef_653 top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := aux_sym_425 _ le_rfl P hP
    ((point L.S P w E hP f hE.1).aux_sym_4519 top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, aux_sym_5829, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).aux_sym_4519 top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have aux_sym_5270 := L.S.fld_2906
  have h_step_28996 : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 aux_sym_1670
  have h_step_25612 : finsetCardDef_61 top o * L.S.κ ≤ aux_sym_1573 L.S (aux_sym_3699 o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sum_le_lem_421 sep.1 o)) aux_sym_5270
  have aux_sym_6430 : aux_sym_1573 L.S (aux_sym_3699 o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right h_step_28996 aux_sym_5270
  obtain ⟨small, h_step_54103, aux_sym_10202, aux_sym_6848⟩ := un.norm (aux_sym_1573 L.S (aux_sym_3699 o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left aux_sym_5270 (by exact_mod_cast pos)) aux_sym_6430
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have aux_sym_6612 : 0 < aux_sym_1573 L.S (aux_sym_3699 o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have aux_sym_6527 := un.weight.1
  have h_step_46351 : ∑ v : Fin (K + 2), aux_sym_182 v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, sum_eq_lem_825, NNReal.coe_natCast, aux_sym_6527])
  have obj : A.AuxNs12 L.ρ L.top y := ⟨fin, aux_sym_5829, hD.trans (below D c aux_sym_7415.ht (by linarith))⟩
  have aux_sym_8380 := h0.trans hT
  have aux_sym_1691 : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.AuxNs12 (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.AuxNs1402 x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans aux_sym_5923),
        h.2.2.trans (hX.trans aux_sym_9049)⟩
  have aux_sym_1626 : aux_sym_10349 (auxDef_1178 1 (aux_sym_387 id Z)) Z L.π :=
    le_trans (show aux_sym_297 (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [aux_sym_1256.aux_sym_297]) h_step_47251.le
  have aux_sym_5285 : aux_sym_7624 id (auxDef_653 top bot (fun _ => s) w) (auxDef_653 top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, aux_sym_7052⟩ := aux_sym_8187 Z aux_sym_662
  have label : ∀ P ∈ L.S.W, L.S.AuxNs4076 P Z w (aux_sym_3699 o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.AuxNs4076 P Z (auxDef_653 top bot (fun _ => N) w) (aux_sym_3699 o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := aux_sym_7052 N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ aux_sym_662.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ aux_sym_2211 s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have aux_sym_10177 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast aux_sym_3545
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ aux_sym_7415.order aux_sym_1670 aux_sym_6569 obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (aux_sym_10177.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨h_step_25601, aux_sym_4390⟩ := hC₀ s (by linarith) fun v aux_sym_6589 => off _ (by exact_mod_cast node aux_sym_6589)
  obtain ⟨y', obj', aux_sym_2317⟩ := finish L hN Z Z id _ _ (aux_sym_3699 o) (C₀.aux_sym_347 s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) h_step_25601.1
    (h_step_25601.2.2.trans_eq (by push_cast; ring)) (M.mono aux_sym_4390 le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (aux_sym_425 _ le_rfl) aux_sym_662.1 aux_sym_1626
    aux_sym_5285 card (weights.trans h_step_28996)
  have h_step_25962 : L.S.AuxNs1402 y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have h_step_41664 : L.S.AuxNs1402 y' := low (R := 1) (by rwa [one_mul]) (by omega) aux_sym_1691
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (aux_sym_425 _ (by linarith)) h_step_25962 h_step_25962 rep rep
      (by linarith)).2.2.1
  have h_step_26988 := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (aux_sym_425 _ (by linarith)) h_step_41664 h_step_41664 aux_sym_2317 aux_sym_2317
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, h_step_48861, qx, aux_sym_1175, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c aux_sym_662
    ⟨aux_sym_7415.card, aux_sym_7415.aux_sym_7269, aux_sym_7415.order, aux_sym_7415.sum, le_trans (by simp) aux_sym_7415.ht,
        le_of_add_le_right aux_sym_7415.aux_sym_4293⟩
    (le_of_add_le_left aux_sym_7415.aux_sym_4293) aux_sym_6569 obj rep aux_sym_7052 hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans aux_sym_10177) aux_sym_3545 (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [h_step_26988.2]) sne (by linarith)
  have aux_sym_1323 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := aux_le_lem_447 (a := NumberField.house (s : A.F)) aux_sym_1323
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have aux_sym_1605 : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul aux_sym_6604 (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (aux_sym_2211 s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have aux_sym_1480 : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans aux_sym_1605
  have aux_sym_3042 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans aux_sym_1605).trans
        (Real.exp_le_exp.2 hY)
  have h_step_13435 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨aux_sym_7714, aux_sym_3679⟩ := twist m m0
  obtain ⟨N, h_step_34140⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have aux_sym_3759 : ∀ v, N v ≠ 0 := fun v => by rw [h_step_34140]; simp only; omega
  have aux_sym_9257 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, h_step_34140]
    exact aux_sym_1480 v
  choose p aux_sym_2433 close using aux_lem_10597 fin aux_sym_5829 un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → aux_sym_4202, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.aux_sym_8186.aux_sym_5632.aux_sym_7923 (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [h_step_34140] at h; simp only at h; omega))
        (fun v => by rw [h_step_34140]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(aux_sym_2433 v).1.aux_sym_192 _, AuxNs2793.aux_lem_1490 (aux_sym_2433 v).2.1 _⟩
  have h_step_46820 : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.aux_eq_lem_5493 (G v) (aux_sym_2433 v).1).trans_le (aux_sym_2433 v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, sum_eq_lem_825, aux_sym_6527]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => aux_lem_13916 (pow_pos q.2.pos m) (aux_sym_3759 v) (by exact_mod_cast lo)
  have aux_sym_825 := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (zmod_dist_le_lem_13 aux_sym_1167 house hN un C q.2.pos qx (h_step_46820.trans aux_sym_825)
      (by linarith) ne fun v =>
    (aux_sym_9257 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨h_step_23005, h_step_32651⟩ := hN.aux_sym_8652.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (aux_sym_182 v • G v • y) ≤ 2 := fun v => by
    rw [show (aux_sym_182 v • G v • y : A.M.F) =
        G v • aux_sym_182 v • y from (A.toAuxStruct53.eq_of_nnreal_lem_290 _ _ _).symm, _root_.dist_smul]
    exact close v
  have aux_sym_4169 : ∀ P ∈ L.S.W, L.S.AuxNs4076 P Z w (aux_sym_3699 o) y (c * L.ε) (100 * L.π) → ∀ E,
      zmodDef_125 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.auxDef_6224 P (G v • y))
        (L.S.aux_sym_283 (auxDef_653 top bot (fun _ => (N v : A.AuxStruct4) * ((q : ℕ) ^ m : ℕ)) w) (aux_sym_3699 o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.auxDef_6224 P (G v • p v)) (aux_sym_182 v • A.auxDef_6224 P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨h_step_34140 ▸ aux_injective_lem_356 ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (aux_sym_9257 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← AuxStruct6.eq_of_nnreal_lem_449]
      exact ((AuxStruct6.aux_lem_20003 P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have h_step_3926 : L.S.AuxNs5071 Z (auxDef_653 top bot (fun _ => s) w) ((k : ℝ≥0) • aux_sym_3699 o)
      (aux_decl_476 C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := aux_sym_4169 P hP h E hE
      have := dist_sum_le_of_zmod_lem_10 l₁ l₂ hx inj
          (((aux_sym_3472 L.S P w E top bot o hP h.1 hE.1 aux_sym_6569 aux_sym_7415.order).fibre K _ N aux_sym_182 s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold aux_sym_182; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_step_25612.trans aux_sym_6430) zero_le_two)))
      rw [h_step_46351, ← aux_sym_6527] at this
      rw [AuxNs218.aux_sym_283, (L.S.cont P hP).aux_sym_5969.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.aux_sym_3494.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.aux_sym_7923 (M.and (M.and good aux_sym_2317)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := aux_sym_425 (90 * L.π) (by linarith) P hP
  have h_step_42058 : zmodDef_125 ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := aux_sym_4169 P hP h E hE
  have aux_sym_8186 := aux_sym_3472 L.S P w E top bot o hP h.1 hE.1 aux_sym_6569 aux_sym_7415.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (aux_sym_3699 o) (aux_sym_3699 o)).2
  have hm : aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 := A.aux_sym_127
  have aux_sym_864 : ∀ (a : aux_sym_4202) (x : A.M.F), aux_sym_2804 (a • x) = aux_sym_2804 x := fun a x =>
    (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1
        (by rw [← aux_sym_2604, ← aux_sym_2604]; exact A.toAuxStruct53.aux_eq_lem_13580 a x x)
  have lower := le_of_zmod_dist_lem_10 (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      aux_sym_8482 aux_sym_6612 small
    (fun v => (AuxStruct6.aux_eq_lem_7953 P _).trans (aux_sym_864 _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (aux_sym_8186.aux_sym_5632 _ _ N _ s t unit ht inj nodes)
  rw [← aux_eq_lem_12875, AuxStruct6.aux_eq_lem_7953] at lower
  have upper : aux_sym_2804 (aux_decl_476 C s ((q : ℕ) ^ m)).aux_sym_2728 ≤ k * (aux_sym_1573 L.S (aux_sym_3699 o) 0 + L.U * L.ε) := by
    have d := dist_sum_le_of_zmod_lem_10 l₁ l₂ hx inj
        ((aux_sym_8186.fibre K _ N aux_sym_182 s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold aux_sym_182; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_step_25612.trans aux_sym_6430) zero_le_two)))
    have aux_sym_9805 : aux_sym_2804 (A.auxDef_6224 P (aux_decl_476 C s ((q : ℕ) ^ m))) ≤ _ + aux_sym_10020.aux_sym_2804
        ((∑ v : Fin (K + 2), aux_sym_182 v) •
      L.S.aux_sym_283 (auxDef_653 top bot (fun _ => s) w) (aux_sym_3699 o) P E) := dist_triangle _ _ 0
    rw [AuxStruct6.aux_eq_lem_7953, aux_eq_lem_14871, (hr s).1] at aux_sym_9805
    rw [h_step_46351, ← aux_sym_6527] at d
    rw [h_step_46351, NNReal.coe_natCast] at aux_sym_9805
    linarith [aux_sym_6440.aux_le_lem_2853 hm (aux_decl_476 C s ((q : ℕ) ^ m)), un.aux_sym_3494.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have aux_sym_480 : ∑ v, aux_sym_2804 (G v • p v).aux_sym_2728 ≤ (2 + K / 2) * aux_sym_2804 y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (aux_sym_182 v : ℝ) * aux_sym_2804 y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have aux_sym_9805 : aux_sym_2804 (p v) ≤ _ + aux_sym_10020.aux_sym_2804 (aux_sym_182 v • y) := dist_triangle (p v) (aux_sym_182 v • y) 0
      rw [aux_eq_lem_14871] at aux_sym_9805
      linarith [aux_sym_6440.aux_le_lem_2853 hm (G v • p v), aux_sym_864 (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_lem_825]
      simp
      ring
  have prod := le_of_dist_lem_10 P (e := L.U * L.ε) ((h.2 E h_step_42058).trans (by linarith))
      ((h'.2 E h_step_42058).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (aux_sym_3699 o) (aux_sym_3699 o)).2.2.1
  have h_step_38698 := aux_sym_8186.gram s us
  simp only [show auxDef_653 top bot (fun _ => (0 : A.AuxStruct4)) w = w by funext α l; simp [auxDef_653]] at h_step_38698
  rw [h_step_38698, (hr s).1] at prod
  obtain ⟨h_step_52589, h_step_38670⟩ := un.small
  have μ₀ : 0 ≤ finsetCardDef_61 top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) aux_sym_5270
  generalize finsetCardDef_61 top o * L.S.κ = μ at *
  generalize aux_sym_1573 L.S (aux_sym_3699 o) 0 = r at h_step_25612 small h_step_54103 aux_sym_10202 aux_sym_6848 aux_sym_6612 ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have h_step_41364 := mul_le_mul_of_nonneg_right (show aux_sym_2804 y.aux_sym_2728 ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg aux_sym_6612.le e1
  have aux_sym_5421 := aux_le_lem_10386 (S := ∑ v, aux_sym_2804 (G v • p v).aux_sym_2728)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (aux_sym_6881 _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right aux_sym_480 aux_sym_6612.le, mul_le_mul_of_nonneg_left h_step_38670 aux_sym_6612.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.aux_sym_8652.1.aux_sym_5421 C q m R s x f l
      (by have := un.weight.2.2.1; omega) aux_sym_3759
    aux_sym_1175.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left aux_sym_5421 h_step_13435) errs))
  have aux_sym_5336 : (1 : ℝ) ≤ k := by linarith
  have aux_sym_2565 := mul_le_mul_of_nonneg_right aux_sym_5336 h0
  have h_step_50267 : L.S.AuxNs1402 (aux_decl_476 C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (aux_sym_5829.smul 0)
    simp only [AuxStruct6.logDef_120, Nat.cast_zero, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_9762.aux_lem_1131, aux_sym_9762.aux_eq_zero_lem_492, mul_zero,
        sub_zero] at flat
    refine low ⟨h_step_23005, h_step_32651, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul aux_sym_3042
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans aux_sym_6848) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left aux_sym_3388 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have h_step_45172 : L.S.AuxNs1402 ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.aux_eq_lem_9841 _ 0, A.aux_sym_2338, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have aux_sym_6434 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (aux_sym_425 _ (by linarith)) h_step_50267 h_step_45172 h_step_3926
      (M.mono aux_sym_2317 le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at aux_sym_6434
  have total := aux_sym_566 q y y' _ _ G aux_sym_182 m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (aux_sym_5829.smul m)) rfl
    close' (fun v => by rw [hG, h_step_34140, Nat.cast_pow]; exact aux_sym_3679 v (aux_sym_1480 v)) (by
      rw [h_step_46351, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) aux_sym_7714
  rw [h_step_46351, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (aux_sym_6129 y.aux_sym_2728 y'.aux_sym_2728 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - aux_sym_2804 y.aux_sym_2728 ^ 2 + 2 *
      (5 * (L.U * L.ε)) * aux_sym_2804 y.aux_sym_2728) +
      (K + 2 : ℕ) * 2 * aux_sym_2804 y.aux_sym_2728 ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ aux_sym_2804 y.aux_sym_2728 by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * aux_sym_2804 y.aux_sym_2728 ≤ k * (aux_sym_2804 y.aux_sym_2728 * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (aux_sym_6881 _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (aux_sym_6881 _) e1) aux_sym_5336)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (aux_decl_476 C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.aux_sym_7170 + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket h_step_13435
    have b := mul_le_mul_of_nonneg_right aux_sym_3042 (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.aux_sym_7170 = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [aux_sym_1884.aux_sym_7170]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_18052]
  obtain ⟨x, h_step_9069, h_step_29103⟩ := finish L hN Z Z id _ _ (aux_sym_3699 o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le aux_sym_5336) h_step_23005 height
    h_step_3926 (aux_sym_425 _ le_rfl) aux_sym_662.1 aux_sym_1626 aux_sym_5285 card (weights.trans h_step_28996)
  refine ⟨x, h_step_9069, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_step_29103

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
