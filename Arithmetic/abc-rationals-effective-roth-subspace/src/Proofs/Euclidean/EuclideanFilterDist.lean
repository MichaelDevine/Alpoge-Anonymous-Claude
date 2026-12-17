module

public import Proofs.Convex.ConvexDerivFilterEq
public import Proofs.Topology.TendstoNhdsFilter8
import Proofs.Calculus.DerivFilterFinset
import Proofs.Matrix.MatrixEuclideanDerivLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

theorem HasStrictFourCycleDiagonalCost.aux_sym_3472 {O : AuxNs5159} (h : HasStrictFourCycleDiagonalCost O) : HasMonotoneFlatCostWith O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.aux_eq_lem_11790 hF
  refine AuxNs1909.aux_lem_33358 (fun hno => hlt.not_ge ?_) hG
  simpa only [AuxStruct18.aux_eq_lem_2930, G.aux_sym_336 (i 2) (i 3)] using hno.aux_sym_3439 (i 0) (i 1) (i 2) (i 3)

noncomputable def euclideanDef_3 (l : Fin 2 × Bool) : AuxNs119 :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem aux_eq_lem_15612 (b : Bool) : euclideanDef_3 (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [euclideanDef_3]

private theorem aux_eq_lem_12182 (b : Bool) : euclideanDef_3 (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [euclideanDef_3]

private theorem aux_injective_lem_252 : Function.Injective euclideanDef_3 := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [euclideanDef_3])

private theorem norm_lt_lem_31 (l : Fin 2 × Bool) : 1 < ‖euclideanDef_3 l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (euclideanDef_3 l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [euclideanDef_3]

private theorem dist_eq_lem_67 (b c : Bool) : dist (euclideanDef_3 (1, b)) (euclideanDef_3 (0, c)) ^ 2 = 128 := by
  rw [aux_eq_lem_15612, aux_eq_lem_12182, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem aux_lem_24974 (i : Fin 3) : euclideanDef_3 (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → AuxNs119) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [euclideanDef_3]

private theorem norm_le_lem_185 (l : Fin 2 × Bool) : ‖euclideanDef_3 l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := AuxNs1909.dist_le_lem_200 0 (-3) 0 0
  rw [show (!₂[0, 0] : AuxNs119) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem norm_le_of_dist_sum_lem {Λ Q : Type} (pos : Λ → AuxNs119) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = euclideanDef_3 l)
    (G : AuxNs4435 Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h_step_25730 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.AuxNs462 O → F'.AuxNs462 O) ∧ F'.AuxNs5223 ∧ ∀ (x : AuxNs835 Λ) (N : ℝ), x.AuxNs1751 N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => aux_injective_lem_252 (by rw [← he, ← he, h])
  have h_step_51285 : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_eq_lem_67 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.aux_sym_1976 ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.aux_sym_336] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, aux_sym_2511, h_step_42453⟩ := AuxNs1909.deriv_dist_le_lem_3 G _ _ _ _ hδ hδ1 (h_step_51285 true false) (h_step_51285 true true)
    (h_step_51285 false false) (h_step_51285 false true) hs
  obtain ⟨F', aux_sym_2568, aux_sym_4641, aux_sym_9959⟩ := G.aux_decl_892 _ _ _ r θ hr hθ hab hq aux_sym_2511 _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', aux_sym_4641, aux_sym_2568, fun x N hN hx => ?_⟩
  choose l hl aux_sym_2961 aux_sym_2101 using fun v => AuxNs1909.sum_le_lem_161 _ (hx v)
  have h1 := aux_sym_9959 { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, aux_sym_2961 v⟩) fun v => by
    refine (AuxNs1909.aux_le_lem_2147 (R := 12) (hl v) (aux_sym_2961 v) h_step_42453 (fun _ => G.aux_sym_1976 ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [aux_sym_2101, ← aux_lem_24974, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (norm_lt_lem_31 (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [aux_sym_2101, ← aux_lem_24974, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (norm_le_lem_185 _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.aux_le_lem_6496 (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.aux_sym_8423, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← aux_sym_2101]
  exact AuxNs1909.dist_sum_le_lem_32 (hl v) (aux_sym_2961 v) h_step_42453

theorem aux_decl_93 (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → AuxNs119) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = euclideanDef_3 l) → ∀ (O : AuxNs5159) (G : AuxStruct18 Λ), G.AuxNs462 O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.AuxNs462 O ∧ F'.AuxNs5223 ∧ ∀ (x : AuxNs835 Λ) (N : ℝ), x.AuxNs1751 N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, h_step_9775⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.aux_eq_lem_11790 hG
  simp only [AuxStruct18.aux_eq_lem_2930] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := norm_le_of_dist_sum_lem pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end aux_sym_4249
