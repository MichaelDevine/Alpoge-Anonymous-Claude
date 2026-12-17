import Proofs.NumberField.NumberFieldDerivationMvpolyEq12
import Proofs.NumberField.NumberFieldPlaceValuationNeZero2

set_option autoImplicit false
noncomputable section
namespace AuxNs893.AuxNs643
open aux_sym_9078.aux_sym_3096 MvPolynomial Height
open aux_sym_3620 (aux_sym_6058 aux_sym_8248 Le)
open aux_sym_2832.aux_sym_7288 (AuxStruct297 ht finrankLogDef_3 aux_sym_7418)
open aux_sym_2832.aux_sym_7288.aux_sym_2880
variable {γ ν : Type} [Fintype γ] [Fintype ν] {k : AuxStruct297} [NumberField k] {X Y : ℕ} {κ : γ → k} {x : ν → k}
  {aux_sym_8494 : ValuationSubring ℂ → Prop} {t : ℝ}

theorem mvpoly_aeval_eq_lem_64 {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] (z : ι → A) (i : ι) (f : MvPolynomial ι ℤ) :
    aux_sym_3308 z (Pi.single i 1) f = aeval z (pderiv i f) := by simp [aux_sym_3308, Pi.single_apply]

theorem aux_sym_53 (aux_sym_9137 : H.numberFieldPlaceMvpolyDef_36 (aux_sym_8248 20)) (h : AuxStruct23 X Y (Sum.elim κ x)) (hW : aux_sym_7418 k aux_sym_8494 t) : aux_sym_1965 (aux_sym_10817 (aux_sym_8248 4 X) κ x) x aux_sym_8494
    (2 * ht (Sum.elim κ x) / Y + aux_sym_8248 20 Y * (finrankLogDef_3 k + Module.finrank ℚ k) + t + 2 * ht κ + X) := by
  classical
  intro τ _ ρ' a n d aux_sym_6360 s y y' ha hρ hd aux_sym_3129 hl
  obtain ⟨ρ, m, J, I, P, Q, c1, c2, ex⟩ := h.aux_sym_10633 .inl
  have aux_sym_4699 := (h.aux_sym_7269.aux_sym_8248 4).mono h.le
  have one : 1 ≤ aux_sym_8248 40 Y := le_trans (by norm_num) (aux_sym_4699.aux_sym_8248 40)
  have inj := aux_injective_lem_20 c1.ind one
  have cd := (Fintype.card_le_of_injective _ inj).trans h.card
  obtain rfl : ρ' = ρ := by
    let f : aux_sym_10817 (aux_sym_8248 4 X) κ x →ₗ[k] Fin ρ → k := ⟨⟨fun v j => Sum.elim (0 : γ → k) v.1 (J j), fun _ _ => funext fun j => by
      cases e : J j <;> simp [e]⟩, fun _ _ => funext fun j => by cases e : J j <;> simp [e]⟩
    rw [hρ, (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => Subtype.ext (funext fun i =>
      congrFun (c1.aux_lem_361 v.2 (funext (Sum.rec (congrFun e) fun _ => rfl))) (.inr i)), fun w => ?_⟩).finrank_eq,
      Module.finrank_fin_fun]
    obtain ⟨v, h1, h2⟩ := ex (Sum.elim w 0)
    have e : Sum.elim (0 : γ → k) (v ∘ .inr) = v := funext (Sum.rec (congrFun (c2.aux_lem_361 (aux_mem_lem_1408 (aux_le_lem_8982 h.le h1) .inl)
      (funext fun s => congrFun h2 (.inr s))).symm) fun _ => rfl)
    exact ⟨⟨v ∘ .inr, aux_iff_lem_1940.2 (e.symm ▸ aux_le_lem_8982 h.le h1)⟩, funext fun j =>
      (congrFun e (J j)).trans (congrFun h2 (.inl j))⟩
  generalize hz : Sum.elim κ x = z at c1 h ⊢
  generalize hI : Sum.elim J (Sum.inl ∘ I) = I' at c1 inj
  let V : Fin ρ' ⊕ Fin m → (Fin ρ' ⊕ Fin m) ⊕ γ ⊕ ν → k := fun s => Sum.elim (fun t => if s = t then 1 else 0) (aux_decl_24 z I' P s)
  have aux_sym_5086 : ∀ j, Sum.elim (z ∘ I') z ∘ aux_sym_8995 .inl (.inr j) = z ∘ aux_sym_8995 I' j := fun j => funext (Option.rec rfl fun _ => rfl)
  obtain ⟨A, B, A1, aux_sym_10729, g⟩ := aux_sym_2832.aux_sym_7288.K.aux_sym_7617 (Sum.elim (z ∘ I') z) V (fun _ _ => rfl) (fun i => Sum.elim (0 : γ → k) (d i))
    (Matrix.of fun i l => Sum.elim (0 : γ → k) (d i) (J l)) (fun i j => by
      have m1 : Sum.elim (0 : γ → k) (d i) ∈ submoduleFinsetAevalDef (aux_sym_8248 4 X) z := hz ▸ aux_iff_lem_1940.1 (hd i)
      refine (sum_eq_of_mvpoly_aeval_lem c1.sep (fun j => m1 _ (of_mvpoly_lem_49 (c1.sz j) _) (by rw [aeval_rename, c1.root])) j).trans ?_
      rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun c _ =>
        mul_eq_zero_of_left (by rw [← hI]; rfl) _, add_zero]
      exact Finset.sum_congr rfl fun l _ => congrArg (· * aux_decl_24 z I' P (.inl l) j) (by rw [← hI]; rfl))
    (κ := fun _ : Option τ => Fin 2) (fun b => b.elim ![y, y'] fun x => ![s x, 1]) (fun b => b.elim 1 fun _ => -n) a n hW
    (by
      rintro (_ | x) e
      · exact aux_sym_3129 (congrFun e 1)
      · exact one_ne_zero (congrFun e 1)) fun v u hs aux_sym_6589 => by
      subst hz
      obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := hl v
      obtain ⟨I, aux_sym_7635, aux_sym_4725, aux_sym_5959⟩ := matrix_det_ne_zero_of_exp_lem_2 ha v aux_sym_6360 x d s aux_sym_3129 hs aux_sym_6589 (fun j hj e => (aux_sym_1323 j hj e).1) aux_sym_1492
      refine ⟨fun j => .inr (I j), fun j => aux_sym_6360 (I j), aux_sym_4725, fun j => aux_sym_1323 _ (aux_sym_7635 j), le_trans (le_of_eq ?_) aux_sym_5959⟩
      refine (option_sum_eq_lem n _).trans (congrArg₂ (fun p q : ℝ => p - n * q) (congrArg Real.log (aux_sym_747 _ _))
        (Finset.sum_congr rfl fun x _ => (congrArg Real.log (aux_sym_747 _ _)).trans ?_))
      rw [map_one, max_comm, Real.posLog_eq_log_max_one (v.nonneg _)]
  have hc := h.card
  have q := aux_sym_9137 _ _ (fun j => rename (aux_sym_8995 .inl (.inr j)) (P j)) Y aux_sym_4699 (le_trans (by
      rw [Fintype.card_sum]; exact (show Le 4 X _ from .add (.aux_decl_256 cd) (.aux_decl_256 hc)) h.aux_sym_7269) h.le)
    (fun j => of_mvpoly_lem_49 ((c1.sz j).mono h.le) _) k (Sum.elim (z ∘ I') z) V ⟨fun j => by rw [aeval_rename, aux_sym_5086, c1.root], by
      rw [show (Matrix.of fun i j => aeval (Sum.elim (z ∘ I') z) (pderiv (.inr j) (rename (aux_sym_8995 .inl (.inr i)) (P i)))) =
        Matrix.diagonal fun j => aeval (z ∘ aux_sym_8995 I' j) (pderiv none (P j)) from Matrix.ext fun i j => by
          rw [Matrix.of_apply, ← mvpoly_aeval_eq_lem_64, mvpoly_aeval_eq_of_option_lem_3, aux_sym_5086]
          by_cases e : i = j <;> simp [e], Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun j _ => c1.sep j, fun _ _ => rfl, fun s j => (mvpoly_aeval_eq_of_option_lem_3 (V s) _ _ _).trans (by
        simp only [aux_sym_5086, V, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true, aux_decl_24]
        rw [div_mul_cancel₀ _ (c1.sep j), neg_add_cancel])⟩
    (aux_sym_1225 (aux_lem_1501 c1.ind (aux_sym_3620.aux_le_lem_2757 (by norm_num) Y)) fun _ => rfl) A B A1 aux_sym_10729
  have d0 := aux_sym_295 (k := k)
  have hs : ∀ {ι : Type} [Fintype ι] (w : ι → k), ∑ i, logHeight₁ (w i) = ht w * Module.finrank ℚ k := fun w =>
    (div_mul_cancel₀ _ d0.ne').symm
  rw [option_sum_eq_lem] at g
  simp only [Option.elim, ← logHeight₁_eq_logHeight, ← logHeight₁_div_eq_logHeight, div_one] at g
  rw [hs, hs] at g
  rw [hs, aux_eq_lem_13384, mul_div_right_comm] at q
  have a1 := div_le_div_of_nonneg_right (add_le_add_left (aux_sym_5261 z inj) (ht z)) (Nat.cast_nonneg (α := ℝ) Y)
  have a2 : ht (fun c => Sum.elim (z ∘ I') z (.inl (.inr c))) ≤ ht κ := by
    subst hz hI; exact aux_sym_5261 κ (aux_injective_lem_20 c2.ind one)
  have a3 : (ρ' + m : ℝ) ≤ X := by exact_mod_cast (by simpa using cd : ρ' + m ≤ X)
  rw [← two_mul] at a1
  change _ ≤ _ + _ * (_ * (finrankLogDef_3 k + _)) at q
  have a0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) d0.le
  rw [aux_sym_9766, div_le_iff₀ d0]
  linarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) a), mul_le_mul_of_nonneg_left a1 a0,
    mul_le_mul_of_nonneg_left a2 a0, mul_le_mul_of_nonneg_left a3 a0]

theorem aux_le_lem_2576 {K X : ℕ} (h : aux_sym_6058 X) : 4 * aux_sym_8248 K X * aux_sym_8248 16 X ≤ aux_sym_8248 (4 + (K + 26)) X := by
  refine (Le.mul (j := 13) (Le.mul (j := 12) .aux_sym_373 (.aux_decl_256 (aux_sym_3620.aux_le_lem_2757 (Nat.le_add_right K 16) X)))
    (.aux_decl_256 (aux_sym_3620.aux_le_lem_2757 (Nat.le_add_left 16 K) X)) (h.aux_sym_8248 _)).trans_eq ?_
  rw [aux_sym_3620.aux_eq_lem_8616]; congr 1; omega
theorem aux_lem_805 {K X P c n : ℕ} (h : aux_sym_6058 X) (h2 : X ≤ aux_sym_8248 ((44 + (K + 26)) * 2 ^ c) P) (m : c ≤ n) :
    1 + 2 * aux_sym_8248 K X * (aux_sym_8248 20 (aux_sym_8248 (4 + (K + 26)) X) + 2 + X) ≤ aux_sym_8248 ((K + 99) * (2 ^ n + 1)) P := by
  have aux_sym_8407 := (aux_sym_3620.aux_le_lem_2757 (show K ≤ 4 + (K + 26) by omega) X).trans (aux_sym_3620.aux_le_lem_8309 20 _)
  have aux_sym_6691 := (aux_sym_3620.aux_le_lem_8309 K X).trans aux_sym_8407
  refine (Le.add (j := 3) .aux_sym_373 (Le.mul (j := 2) (Le.mul (j := 1) .aux_sym_373 (.aux_decl_256 aux_sym_8407)) (Le.add (j := 1)
    (Le.add (j := 0) (.aux_decl_256 le_rfl) .aux_sym_373) (.aux_decl_256 aux_sym_6691))) ((h.aux_sym_8248 _).aux_sym_8248 20)).trans ?_
  rw [aux_sym_3620.aux_eq_lem_8616, aux_sym_3620.aux_eq_lem_8616]
  refine (aux_sym_3620.aux_lem_19385 _ h2).trans ?_
  rw [aux_sym_3620.aux_eq_lem_8616, mul_add (K + 99), mul_one, add_comm]
  exact aux_sym_3620.aux_le_lem_2757 (add_le_add (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right two_pos m)) (by omega)) P
theorem aux_lem_22738 {l t d c h z k U T Y X : ℝ} (p1 : 0 ≤ l) (p2 : 0 ≤ t) (aux_sym_838 : 1 ≤ d) (aux_sym_2364 : 0 ≤ c) (aux_sym_7726 : 0 ≤ h) (aux_sym_8279 : 0 ≤ z)
    (aux_sym_5270 : 0 ≤ k) (x0 : 0 ≤ X) (aux_sym_3415 : 0 < Y) (T1 : 1 ≤ T) (r1 : 4 * k * U ≤ Y) (a : z ≤ U * (c + h + 1))
    (b : c + (l + t + d) ≤ 2 * z / Y + T * (l + d) + t + 2 * c + X → h ≤ k * (2 * z / Y + T * (l + d) + t + 2 * c + X)) :
    h ≤ (1 + 2 * k * (T + 2 + X)) * (c + (l + t + d)) := by
  replace b := b (by
    have : 0 ≤ 2 * z / Y := by positivity
    linarith [le_mul_of_one_le_left (show 0 ≤ l + d by linarith) T1])
  have c1 : k * (2 * z / Y) ≤ (c + h + 1) / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ aux_sym_3415 two_pos]
    linarith [mul_le_mul_of_nonneg_left a aux_sym_5270, mul_le_mul_of_nonneg_left r1 (show 0 ≤ c + h + 1 by linarith)]
  have c2 : T * (l + d) + t + 2 * c + X ≤ (T + 2 + X) * (c + (l + t + d)) := by
    linarith [mul_nonneg (zero_le_one.trans T1) (add_nonneg aux_sym_2364 p2),
      mul_le_mul_of_nonneg_left (show 1 ≤ c + (l + t + d) by linarith) x0]
  linarith [mul_le_mul_of_nonneg_left c2 aux_sym_5270]

theorem aux_decl_771 (aux_sym_9137 : H.numberFieldPlaceMvpolyDef_36 (aux_sym_8248 20)) (hW : aux_sym_7418 k aux_sym_8494 t) {h_step_20693 : Type} [Fintype h_step_20693] (e : h_step_20693 → ν) {P n K : ℕ} (hP : aux_sym_6058 P)
    (m : Fintype.card (γ ⊕ ν) ≤ n) (aux_sym_8061 : n ≤ P) (inj : ∀ v ∈ submoduleFinsetAevalDef P (Sum.elim κ x), v ∘ Sum.map id e = 0 → v = 0)
    (h : ∀ X Y (B : ℝ), P ≤ X → AuxStruct23 X Y (Sum.elim κ x) → aux_sym_1965 (aux_sym_10817 (aux_sym_8248 4 X) κ x) x aux_sym_8494 B →
      ht κ + (finrankLogDef_3 k + t + Module.finrank ℚ k) ≤ B → ht (x ∘ e) ≤ aux_sym_8248 K X * B) :
    ht (x ∘ e) ≤ aux_sym_8248 ((K + 99) * (2 ^ n + 1)) P * (ht κ + (finrankLogDef_3 k + t + Module.finrank ℚ k)) := by
  obtain ⟨X, h1, h2, s⟩ := aux_sym_212 (Sum.elim κ x) (K + 26) hP (m.trans aux_sym_8061)
  obtain ⟨p1, p2, -⟩ := aux_lem_24013 k hW
  have aux_sym_838 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have a := s.ht (Sum.map id e) fun v aux_sym_6589 => inj v (aux_le_lem_8982 (h1.trans (aux_sym_3620.aux_le_lem_8309 _ _)) aux_sym_6589)
  rw [Sum.elim_comp_map, aux_eq_lem_13384 (κ ∘ id), Function.comp_id] at a
  have n1 := (Nat.cast_le (α := ℝ)).2 (aux_le_lem_2576 (K := K) s.aux_sym_7269)
  have aux_sym_6544 := (Nat.cast_le (α := ℝ)).2 (aux_lem_805 s.aux_sym_7269 h2 m)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at n1 aux_sym_6544
  exact (aux_lem_22738 p1 p2 aux_sym_838 (aux_sym_9449 κ) (aux_sym_9449 _) (aux_sym_9449 _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (s.aux_sym_7269.aux_sym_8248 _))) (Nat.one_le_cast.2 (le_trans (by norm_num)
      ((s.aux_sym_7269.aux_sym_8248 _).aux_sym_8248 20))) n1 a (h X _ _ h1 s (aux_sym_53 aux_sym_9137 s hW))).trans (mul_le_mul_of_nonneg_right aux_sym_6544 (by linarith [aux_sym_9449 κ]))

end AuxNs893.AuxNs643
