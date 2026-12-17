import Proofs.Valuation.ValuationDerivationAlgHomLt2

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : AuxNs2334 D B T}
local notation "ι" => algebraMap K F
def aux_sym_5344 (a b : K) : Fin 4 → K := ![a - b, a, b, 0]
def aux_sym_4369 (δ : F → F) (r : K) (i : Fin 4) : F := aux_sym_5344 (δ (ι 1)) (δ (ι r)) i
variable (D u) in
def aux_sym_3795 (a b : K) (δ : F → F) : Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ aux_sym_4070 (a⁻¹ • D) (aux_sym_130 m u) (aux_sym_130 m fun i => ι (aux_sym_5344 1 (b / a) i)) (aux_sym_130 m (aux_sym_4369 δ (b / a))) δ}
    {x | x ∈ aux_sym_4070 (a⁻¹ • D) (aux_sym_130 m u) (aux_sym_130 m fun i => ι (aux_sym_5344 1 (b / a) i)) (aux_sym_130 m (aux_sym_4369 δ (b / a))) δ}) ∪
  ⋃ q : Fin 4 × Fin 4, {aux_sym_6886 D u (fun i => ι (aux_sym_5344 a b i)) q.1 q.2, u q.1 / u q.2, ι 2, ι (aux_sym_5344 a b q.1 - aux_sym_5344 a b q.2)}
theorem aux_lem_29086 (a b : K) (δ : F → F) : (aux_sym_3795 D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem aux_eq_lem_2681 (c : K) (g : F) : aux_sym_165 (c • D) g = ι c * aux_sym_165 D g := by
  rw [aux_sym_165, aux_sym_165, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem aux_eq_lem_4425 (c : K) (δ q : F → F) (g h : F) : aux_sym_198 (c • D) δ q g h = ι c ^ 2 * aux_sym_198 D δ q g h := by
  simp only [aux_sym_198, aux_eq_lem_2681, aux_sym_4775, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem aux_eq_lem_14354 (a b : K) : ∀ i, aux_sym_5344 (ι a) (ι b) i = ι (aux_sym_5344 a b i) :=
  aux_decl_324 (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem aux_eq_lem_10708 (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : aux_sym_2701 D u i j = aux_sym_165 D (u i / u j) := (aux_eq_lem_13914 (hu i) (hu j)).symm
theorem aux_le_lem_6408 (N : ∀ i, u i ≠ 0) (hB : ∀ i, u i ∈ B) (aux_sym_638 : ∀ e i j, u i / u j ∈ aux_sym_2464 C e) (e : aux_sym_10287 C) {i j : Fin 4} (c : K)
    (hT : aux_sym_165 D (u i / u j) - ι c ∈ aux_sym_2464 C e) (a : W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e (aux_sym_165 D (u i / u j) - ι c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, aux_sym_8407, -, aux_sym_5404, -, aux_sym_7089⟩
  · have : ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [aux_eq_lem_13914 (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k : v (u i / u j) = 1 := aux_eq_lem_13886 aux_sym_8407 (div_ne_zero (N i) (N j)) (by
      rw [← (aux_sym_7089 _ (aux_sym_638 e i j)).1, map_div₀, a, div_self (aux_lt_lem_1207 _ (N j)).ne', aux_lem_10182])
    have := aux_mem_lem_2383 aux_sym_8407 aux_sym_5404 1 _ k.le
    rw [one_smul] at this
    rw [(aux_sym_7089 _ hT).1, aux_sym_165, div_eq_mul_inv (D _)]
    exact (aux_iff_lem_1548 aux_sym_8407).1 (sub_mem (mul_mem this (aux_lem_26548 k)) (aux_lem_19099 aux_sym_8407 c))

theorem aux_lem_29504 [IsAlgClosed K] [CharZero K] (s : aux_sym_6426.aux_sym_9970 D u) (f : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e) {a b : K}
    (hB : ∀ m, u m ∈ B ∧ aux_sym_10006 (a⁻¹ • D) (aux_sym_130 m u) ∈ B) (hT : ∀ δ q, aux_sym_3795 D u a b δ ⊆ T δ q) {l : K → K}
    (hl : ∀ x d c, (C.S x).δ d (ι c) = ι (l c)) (mv : ∃ e : aux_sym_10287 C, AuxNs3684 u (C.S e.1))
    (aux_sym_6833 : ∀ e m, aux_sym_10453 u m (W C e) → AuxNs149 u m (W C e)) {L : Γ} (h_step_43083 : L ≠ 0) (h_step_41564 : aux_sym_9748 L = 0)
    (hL : ∀ x, aux_sym_3254 u (C.S x).aux_sym_6643 → (∀ i j, i ≠ j → (C.S x).aux_sym_6643 (aux_sym_165 D (u i / u j)) = L) ∧
      (C.S x).aux_sym_6643 (aux_sym_9676 D u) ≤ (C.S x).aux_sym_6643 2 * L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).aux_sym_6643 (aux_sym_198 D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2)
    {e0 : aux_sym_10287 C} {v : Valuation F Γ} (aux_sym_6589 : valuationDef_6 (C.S e0.1) (C.q e0.1 e0.2) (aux_sym_2464 C e0) e0.2 v) (v0 : v (u 0) < aux_sym_4 v u)
    (va : v (u 1) = v (u 3) → v (aux_sym_165 D (u 1 / u 3) - ι a) < 1) (vb : v (u 2) = v (u 3) → v (aux_sym_165 D (u 2 / u 3) - ι b) < 1) :
    ∃ E θ η t, aux_sym_8455 E u θ η C t := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → F, ∀ i j, p i j = aux_sym_165 D (u i / u j) - ι (aux_sym_5344 a b i - aux_sym_5344 a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = aux_sym_6886 D u (fun i => ι (aux_sym_5344 a b i)) i j := fun i j => by rw [hp, aux_sym_6886, aux_eq_lem_10708 s.ne, map_sub]
  have tm : ∀ e i j, p i j ∈ aux_sym_2464 C e ∧ u i / u j ∈ aux_sym_2464 C e ∧ ι 2 ∈ aux_sym_2464 C e ∧ ι (aux_sym_5344 a b i - aux_sym_5344 a b j) ∈ aux_sym_2464 C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N : AuxStruct65 u C := ⟨s.ne, fun e i j => (tm e i j).2.1, aux_sym_6833, mv⟩
  have two : ∀ x, (C.S x).aux_sym_6643 2 = (C.S C.root).aux_sym_6643 2 := fun x => by
    simpa only [map_ofNat] using aux_eq_lem_10160 C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (aux_lt_lem_1207 (C.S C.root).aux_sym_6643 (two_ne_zero (α := F))).ne'
  have aux_sym_8995 := fun j => aux_eq_lem_427 (j := j) s.ne fun i j => (aux_sym_6589.2.2.2.2 _ (N.aux_sym_638 e0 i j)).2
  have s0 : aux_sym_10453 u 0 (W C e0) := (aux_sym_896 _ _ _).lt_of_ne fun z => v0.ne (aux_sym_8995 0 z)
  have aux_sym_543 : AuxNs149 u 0 v := fun i hi => aux_sym_8995 i (aux_sym_6833 e0 0 s0 i hi)
  have co : ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', aux_sym_6886, aux_sym_2701]; ring
  have pa : ∀ I J : Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = aux_sym_9676 D u) →
      ∀ x m, AuxNs149 u m (C.S x).aux_sym_6643 → (C.S x).aux_sym_6643 (p (I m) (J m)) ≤ (C.S C.root).aux_sym_6643 2 * L := fun I J h1 h2 h3 => by
    have r : ∀ e m, AuxNs149 u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact aux_le_lem_6408 s.ne (fun i => (hB i).1) N.aux_sym_638 e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.aux_sym_2433 (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 h_step_43083)
      (by rw [aux_lem_10337 t0 h_step_43083, h_step_41564, (C.S _).aux_sym_4058, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (aux_sym_6833 e m c)) fun e c => r e 0 (c.aux_decl_7 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact aux_sym_1626 (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).aux_sym_6643.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (aux_eq_lem_13886 aux_sym_6589.1 (k e0 0 s0).1 ((aux_sym_6589.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1 : v (p 1 3) < 1 := by
    rw [hp, show aux_sym_5344 a b 1 - aux_sym_5344 a b 3 = a from sub_zero a]; exact va ((aux_sym_543 1 (by decide)).trans (aux_sym_543 3 (by decide)).symm)
  have v2 : v (p 2 3) < 1 := by
    rw [hp, show aux_sym_5344 a b 2 - aux_sym_5344 a b 3 = b from sub_zero b]; exact vb ((aux_sym_543 2 (by decide)).trans (aux_sym_543 3 (by decide)).symm)
  have eg : p 2 3 - p 1 0 = aux_sym_9676 D u := by
    simp only [hp', aux_sym_6886, aux_sym_9676, ← aux_eq_lem_10708 s.ne, aux_sym_2701, map_sub, map_zero, aux_sym_5344,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h_step_1272 : p 2 1 - p 3 0 = aux_sym_9676 D u := by linear_combination eg - co 2 1 3 + co 1 3 0
  have aux_sym_1323 := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (aux_decl_324 (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have aux_sym_1492 := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (aux_decl_324 (Or.inl rfl) (Or.inr h_step_1272) (Or.inr h_step_1272) (Or.inl rfl))
  have pp : ∀ x i j, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u → (C.S x).aux_sym_6643 (u j) = aux_sym_4 (C.S x).aux_sym_6643 u →
      (C.S x).aux_sym_6643 (p i j) ≤ (C.S C.root).aux_sym_6643 2 * L := fun x i j hi hj => by
    obtain ⟨m, o, m1, aux_sym_1112⟩ : ∃ m, AuxNs149 u m (C.S x).aux_sym_6643 ∧ i ≠ m ∧ j ≠ m := by
      rcases aux_sym_9043 (C.S x).aux_sym_6643 u with c | ⟨m, c⟩
      · exact ((by decide : ∀ i j : Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.aux_decl_7 m, z⟩
      · exact ⟨m, (aux_sym_6833 ⟨x, (N.aux_decl_308 x).some⟩ m (c.aux_sym_9054 _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have aux_sym_6612 : ∀ i, (C.S x).aux_sym_6643 (p i i) ≤ (C.S C.root).aux_sym_6643 2 * L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr : ∀ {i j k}, (C.S x).aux_sym_6643 (p i j) ≤ (C.S C.root).aux_sym_6643 2 * L → (C.S x).aux_sym_6643 (p i k) ≤ (C.S C.root).aux_sym_6643 2 * L →
        (C.S x).aux_sym_6643 (p j k) ≤ (C.S C.root).aux_sym_6643 2 * L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).aux_sym_6643.map_sub_le c' c
    have key : ∀ m, AuxNs149 u m (C.S x).aux_sym_6643 → ∀ i, i ≠ m → (C.S x).aux_sym_6643 (p (aux_sym_130 m id 2) i) ≤ (C.S C.root).aux_sym_6643 2 * L :=
      aux_decl_324 (fun o => aux_decl_324 (fun z => (z rfl).elim) (fun _ => aux_sym_1492 x 0 o) (fun _ => aux_sym_6612 2) fun _ => aux_sym_1323 x 0 o)
        (fun o => aux_decl_324 (fun _ => aux_sym_1492 x 1 o) (fun z => (z rfl).elim) (fun _ => tr (aux_sym_1323 x 1 o) (aux_sym_6612 2)) fun _ => aux_sym_6612 3)
        (fun o => aux_decl_324 (fun _ => aux_sym_6612 0) (fun _ => tr (aux_sym_1323 x 2 o) (aux_sym_6612 1)) (fun z => (z rfl).elim)
          fun _ => tr (aux_sym_1492 x 2 o) (aux_sym_6612 3))
        fun o => aux_decl_324 (fun _ => aux_sym_1323 x 3 o) (fun _ => aux_sym_6612 1) (fun _ => tr (aux_sym_1492 x 3 o) (aux_sym_6612 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j aux_sym_1112)
  have sz : ∀ x i j, i ≠ j → (C.S x).aux_sym_6643 (ι (aux_sym_5344 a b i - aux_sym_5344 a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.aux_decl_215 m)).1 i j c
    have k' := (pp _ i j (N.aux_decl_215 m i) (N.aux_decl_215 m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 h_step_43083) AuxNs1900.aux_sym_7395)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [aux_eq_lem_10160 C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).aux_sym_6643.map_eq_of_sub_lt k', k]
  have aux_sym_6198 : ∀ x, (C.S x).aux_sym_6643 (ι a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show aux_sym_5344 a b 1 - aux_sym_5344 a b 3 = a from sub_zero a]
  have a0 : a ≠ 0 := fun z => inv_ne_zero h_step_43083 (by rw [← aux_sym_6198 C.root, z]; simp)
  have ta : ∀ i, ι (aux_sym_5344 1 (b / a) i) = ι a⁻¹ * ι (aux_sym_5344 a b i) := fun i => by
    rw [← map_mul]
    exact congrArg ι (aux_decl_324 (P := fun i => aux_sym_5344 1 (b / a) i = a⁻¹ * aux_sym_5344 a b i) (show 1 - b / a = a⁻¹ * (a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un : ∀ x i j, i ≠ j → (C.S x).aux_sym_6643 (ι (aux_sym_5344 1 (b / a) i) - ι (aux_sym_5344 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, aux_sym_6198, sz x i j c, inv_mul_cancel₀ h_step_43083]
  have sum : ∀ x y : K, ι (aux_sym_5344 x y 0) + ι (aux_sym_5344 x y 2) = ι (aux_sym_5344 x y 1) + ι (aux_sym_5344 x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg ι (show x - y + y = x + 0 by ring)
  refine ⟨a⁻¹ • D, fun i => ι (aux_sym_5344 1 (b / a) i), fun i => ι (aux_sym_5344 (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 aux_sym_10146 => ?_⟩
  · rw [show (fun i => ι (aux_sym_5344 (l 1) (l (b / a)) i)) = aux_sym_4369 (aux_decl_102 C e) (b / a) from funext fun i => by
      rw [aux_sym_4369, aux_decl_102, hl, hl, aux_eq_lem_14354]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show aux_sym_6886 (a⁻¹ • D) u (fun i => ι (aux_sym_5344 1 (b / a) i)) i j = p i j * ι a⁻¹ by
      simp only [hp', aux_sym_6886, aux_sym_2701, aux_eq_lem_2681, ta]; ring, map_mul, aux_sym_6198, mul_inv_le_iff₀ (zero_lt_iff.2 h_step_43083), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (aux_sym_5344 1 (b / a) i - aux_sym_5344 1 (b / a) j)
    have e1 : ι r * ι r = ι (aux_sym_5344 1 (b / a) i) - ι (aux_sym_5344 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨ι r, r * l r - (aux_sym_5344 (l 1) (l (b / a)) i - aux_sym_5344 (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := aux_lem_32320 (C.S x) d
    have o : ∀ i, (C.S x).aux_sym_6643 (ι (aux_sym_5344 1 (b / a) i)) ≤ (C.S x).aux_sym_6643 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [aux_sym_5344]
      · have := un x i 3 c
        rw [show aux_sym_5344 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k : ∀ i, ∃ y ∈ (C.S x).aux_sym_6643.valuationSubring,
        (C.S x).δ d (ι (aux_sym_5344 1 (b / a) i)) = ι (aux_sym_5344 (l 1) (l (b / a)) i) + 2 * 1 * y := by
      refine aux_decl_324 ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [aux_sym_5344, aux_sym_9322 ap]⟩
      have := aux_lem_7426 ap (o 1) (o 2)
      rwa [hl x d (aux_sym_5344 1 (b / a) 1), hl x d (aux_sym_5344 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨aux_sym_2778, _, aux_sym_5336⟩ := k i
    obtain ⟨y2, _, aux_sym_5555⟩ := k j
    obtain ⟨h_step_28263, _, aux_sym_3657⟩ := aux_lem_7426 ap (o i) (o j)
    obtain ⟨aux_sym_9215, _, aux_sym_9236⟩ := aux_lem_23233 ap (ι r) (ι r)
    have : ι r * ι r ∈ (C.S x).aux_sym_6643.valuationSubring :=
      (congrArg (C.S x).aux_sym_6643 e1).trans_le (((C.S x).aux_sym_6643.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at aux_sym_3657
    rw [hl x d r] at aux_sym_9236
    rw [show ι (r * l r - (aux_sym_5344 (l 1) (l (b / a)) i - aux_sym_5344 (l 1) (l (b / a)) j) / 2) = aux_sym_2778 - y2 + h_step_28263 - ι r * ι r * aux_sym_9215 by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (aux_sym_3657 - aux_sym_9236 + aux_sym_5336 - aux_sym_5555) / 2]
    vr
  · rw [aux_eq_lem_4425, map_mul, map_pow, aux_sym_6198, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 h_step_43083) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 aux_sym_10146

end aux_sym_5167.AuxNs1603
