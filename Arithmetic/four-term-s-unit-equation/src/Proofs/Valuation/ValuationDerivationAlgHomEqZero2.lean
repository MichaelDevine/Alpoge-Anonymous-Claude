import Proofs.Valuation.ValuationDerivationAlgHomMem2
import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem13

noncomputable section
namespace aux_sym_5167.AuxNs1603.AuxNs567
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426 Equiv

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D : Derivation K F F} {u : Fin 4 → F} {S : aux_sym_348 2 K F D} {L Θ : Γ} {d : S.Dir} {q : F → F} {T : Set F}
  {v : Valuation F Γ}
local notation "ι" => algebraMap K F

theorem aux_sym_1207 (hY : auxDef_13461) (s : aux_sym_6426.aux_sym_9970 D u) (hC : AuxNs699 K F) (hA : auxDef_14074 K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn : auxDef_8484 u S L Θ) (E : valuationDef_6 S q T d v) (hx : finsetDef_2 D (S.δ d) u ⊆ T) (aux_sym_10769 : ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (aux_sym_78 u m 0) = S.w d (aux_sym_78 u m 1) → v ((aux_sym_9003 D (aux_sym_78 u m) + ι c) ^ 7) ≤ 1) ∧
      (aux_sym_10149 (S.w d) (aux_sym_78 u m) → v (aux_sym_3150 D (aux_sym_78 u m) (ι c)) ≤ 1) ∧ (S.w d (aux_sym_78 u m 0) < S.w d (aux_sym_78 u m 1) →
        v (AuxNs30 D (aux_sym_78 u m) (ι c)) ≤ 1 ∧ (v (AuxNs30 D (aux_sym_78 u m) (ι c)) = 1 → ∀ i, aux_sym_61 v u i = 0 ∨ aux_sym_61 v u i = 8) ∧
        (aux_sym_9748 (S.w d (aux_sym_78 u m 0 / aux_sym_78 u m 1)) = 8 → lam D (aux_sym_78 u m) ∈ T →
          v (aux_sym_1100 D (aux_sym_78 u m) 1 - aux_sym_5656 D (aux_sym_78 u m) (ι c) - aux_sym_2679 D (aux_sym_78 u m)) < v (aux_sym_2679 D (aux_sym_78 u m))))) ∧
    ((¬ ∃ m, S.w d (aux_sym_78 u m 0) < S.w d (aux_sym_78 u m 1)) → v (aux_sym_3475 D u) ≤ 1 ∧ ∀ i, aux_sym_61 v u i = 0) := by
  obtain ⟨aux_sym_6589, ⟨t, ht⟩, h3, h4, aux_sym_4091⟩ := E
  have hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using aux_mem_lem_2383 aux_sym_6589 h3 1 g hg
  have aux_sym_5223 := hY K F D u s S L Θ hn hA d q ⟨v, aux_sym_6589, ⟨t, ht⟩, h3, h4, fun g hg => aux_sym_4091 g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := aux_lem_27832 s O.2.1
  have un : ∀ i j, aux_sym_9748 (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    aux_eq_lem_13886 aux_sym_6589 (div_ne_zero (s.ne i) (s.ne j)) ((aux_sym_4091 _ (aux_sym_10769 i j)).1.symm.trans h)
  have aux_sym_3782 : ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [aux_lem_6361 (s.ne j) h, aux_lem_10182])
  have aux_sym_7136 : ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, aux_sym_61 v u i = aux_sym_9748 (v (u i / u p)) := fun p h i => by
    rw [aux_sym_6426.aux_sym_61, ← of_valuation_lem_9.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      aux_eq_lem_12649 (s.ne i) (s.ne p)]
  have aux_sym_6977 : ∀ p, S.w d (u p) = aux_sym_4 (S.w d) u → ∀ i, aux_sym_61 v u i = aux_sym_9748 (v (u i / u p)) := fun p h =>
    aux_sym_7136 p fun i => (aux_sym_4091 _ (aux_sym_10769 i p)).2 (aux_le_lem_3676 (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (aux_mem_lem_1574 hE (aux_sym_3782 _ _ h)) (aux_lem_19099 aux_sym_6589 c)) 7 : _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, aux_sym_7858⟩ := (z.aux_sym_78 m).small (h.1.trans_le ((z.aux_sym_78 m).le 3))
    exact aux_lem_749 aux_sym_6589 ht hE (aux_lem_1210 s m).1 (aux_lem_19099 aux_sym_6589 c) (aux_sym_3782 _ _ (e2.trans aux_sym_7858.symm)) fun i => by
      have := hA v aux_sym_6589 ⟨t, ht⟩ (aux_sym_9982 m i)
      rwa [aux_sym_6977 _ aux_sym_7858] at this
  · obtain ⟨-, e2, aux_sym_7858⟩ := (z.aux_sym_78 m).aux_decl_166 h
    obtain ⟨m1, -, aux_sym_1112, -⟩ := aux_eq_lem_11898 s O h
    have n := (aux_lem_1210 s m).1
    have h1 : v (aux_sym_78 u m 1 / aux_sym_78 u m 3) = 1 := un _ _ (aux_sym_5223 _ m1).1
    have h2 : v (aux_sym_78 u m 2 / aux_sym_78 u m 3) = 1 := aux_sym_3782 _ _ (e2.trans aux_sym_7858.symm)
    have o : ∀ j, aux_sym_61 v u (aux_sym_9982 m j) = aux_sym_9748 (v (aux_sym_78 u m j / aux_sym_78 u m 3)) := fun j => aux_sym_6977 _ aux_sym_7858 _
    have aux_sym_543 : aux_sym_61 v u (aux_sym_9982 m 0) = aux_sym_9748 (v (aux_sym_78 u m 0 / aux_sym_78 u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := alg_hom_eq_zero_lem_28 aux_sym_6589 ht hE n (aux_lem_19099 aux_sym_6589 c) h1 h2 (aux_sym_543 ▸ hA v aux_sym_6589 ⟨t, ht⟩ (aux_sym_9982 m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((aux_sym_4091 _ (aux_sym_10769 _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := aux_eq_lem_1636 m i
      fin_cases j
      · exact aux_sym_543.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, aux_lem_10182]))
      · exact .inl ((o 2).trans (by rw [h2, aux_lem_10182]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, aux_lem_10182]))
    · exact aux_eq_lem_13886 aux_sym_6589 (fun e => hn.1 (by rw [← aux_sym_1112, e, map_zero])) (by rw [← (aux_sym_4091 _ hl).1, aux_sym_1112, hn.2.1])
    · exact AuxNs1900.IntermediateFieldValuationNs20.aux_decl_831 hC aux_sym_6589 (fun e => by simp [e, aux_sym_8994] at ht)
        (aux_sym_308 (E := D) (m := 1) aux_sym_6589 ht hE (fun e => by simp [e, aux_sym_8994] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := aux_eq_lem_10137 h
    have h1 : v (u 1 / u 3) = 1 := un _ _ (aux_sym_5223 u (by simp [a])).1
    have h0 := aux_sym_3782 _ _ e0
    have h2 := aux_sym_3782 _ _ e2
    have al : ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one] : v (u 0 / u 3) = 1), h1, h2,
        aux_sym_3782 3 3 rfl]
    refine ⟨(aux_decl_305 hE (aux_mem_lem_1574 hE h1) (aux_mem_lem_1574 hE h0) (zero_mem _) (by simpa using aux_mem_lem_1462 aux_sym_6589 7) ?_).1,
      fun i => by rw [aux_sym_7136 3 fun j => (al j).le, al, aux_lem_10182]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow, h0, h1, h2]; simp
end

theorem _root_.aux_sym_5167.AuxNs1603.aux_lem_20819 : auxDef_9141 := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (aux_sym_178 k m)
  refine ⟨{2, aux_sym_3475 D u} ∪ Set.range (fun p : Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ aux_sym_4070 D (aux_sym_78 u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, aux_sym_5432, z0, aux_sym_5270⟩
  have aux_sym_6501 : ∀ e, aux_sym_3475 D u ∈ aux_sym_2464 C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have aux_sym_10769 : ∀ e i j, u i / u j ∈ aux_sym_2464 C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have aux_sym_2321 : ∀ e m (j : Fin 6), (aux_sym_4070 D (aux_sym_78 u m) (κ m)).get j ∈ aux_sym_2464 C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have h_step_51756 : ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.aux_decl_308 s fun g hg => hB (.inl hg)
  obtain ⟨h_step_43083, h_step_41564, h_step_43669, h_step_824, h_step_11645, -⟩ := (hN x0).1
  have aux_sym_9333 := fun x => (hN x).1.2.2.2.2.2.1
  have aux_sym_3143 := fun e : aux_sym_10287 C => (hN e.1).1.2.2.2.2.2.2 e.2
  have aux_sym_7014 := fun x => aux_lem_27832 s (aux_sym_9333 x).2.1
  have aux_sym_619 := fun e => aux_lem_27832 s (aux_sym_3143 e).2.1
  have n := fun m => (aux_lem_1210 s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).aux_sym_6643 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := aux_eq_lem_10160 C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e : aux_sym_10287 C => alg_hom_eq_lem_27 (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have h_step_31902 : τ < 1 := c0 x0 ▸ (aux_lt_lem_1300 (C.S x0)).1
  have h_step_23458 : τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have h_step_41061 : aux_sym_9748 τ = 0 := c0 x0 ▸ (C.S x0).aux_sym_4058 2
  have aux_sym_3415 : ∀ a b c : ℕ, τ ^ a * Θ ^ b * L ^ c ≠ 0 := fun a b c => by simp [h_step_23458, h_step_43669, h_step_43083]
  have aux_sym_6212 : ∀ a b : ℕ, aux_sym_9748 (τ ^ a * Θ ^ b) = 0 := fun a b => by
    rw [aux_lem_10337 (pow_ne_zero _ h_step_23458) (pow_ne_zero _ h_step_43669), aux_eq_lem_11043 h_step_23458, aux_eq_lem_11043 h_step_43669, h_step_41061, h_step_824]; simp
  have h_step_25304 : ∀ a b c : ℕ, aux_sym_9748 (τ ^ a * Θ ^ b * L ^ c) = 0 := fun a b c => by
    rw [aux_lem_10337 (by simp [h_step_23458, h_step_43669]) (pow_ne_zero _ h_step_43083), aux_eq_lem_11043 h_step_43083, aux_sym_6212, h_step_41564]; simp
  have cross : ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, aux_iff_lem_1213 C he (s.ne i) (aux_sym_10769 e j i)]
  have h_step_13680 : ∀ e e', C.Edge e e' → ∀ m, aux_sym_10149 (W C e') (aux_sym_78 u m) ↔ aux_sym_10149 (W C e) (aux_sym_78 u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e : aux_sym_10287 C) v (E : valuationDef_6 (C.S e.1) (C.q e.1 e.2) (aux_sym_2464 C e) e.2 v) =>
    aux_sym_1207 hY s hC hA (hN e.1).1 E (hT _ _).1 (aux_sym_10769 e)
  have aux_sym_8611 : ∀ (e : aux_sym_10287 C) m g, g ∈ aux_sym_2464 C e → (∀ R : Subalgebra K F, (aux_sym_9003 D (aux_sym_78 u m) + κ m) ^ 7 ∈ R ∧
      aux_sym_3150 D (aux_sym_78 u m) (κ m) ∈ R ∧ aux_sym_3475 D (aux_sym_78 u m) ∈ R ∧ AuxNs30 D (aux_sym_78 u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, valuationDef_6 (C.S e.1) (C.q e.1 e.2) (aux_sym_2464 C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ aux_sym_9748 (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (aux_decl_202 (fun g h => (r2 g h).1) (fun i => r1 _ (h_step_51756 _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((aux_iff_lem_1548 E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have aux_sym_2728 : ∀ x d m, aux_sym_10149 ((C.S x).w d) (aux_sym_78 u m) → (∀ d', aux_sym_10149 ((C.S x).w d') (aux_sym_78 u m)) ∨
      ∀ i, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u := fun x d m h => by
    refine (Classical.em (aux_sym_10149 (C.S x).aux_sym_6643 (aux_sym_78 u m))).imp (fun a d' => ⟨aux_sym_348.aux_lt_lem_159 _ d' a.1, aux_sym_348.aux_lt_lem_159 _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := aux_eq_lem_1636 m i
    refine ((aux_sym_7014 x).aux_sym_78 m).all a (((aux_sym_7014 x).aux_sym_78 m).ex.elim (fun e => le_antisymm (((aux_sym_7014 x).aux_sym_78 m).le 3) ?_) id) j
    exact e ▸ aux_sym_348.aux_le_lem_8242 _ d h.2.le
  have g1 : aux_sym_9003 D (aux_sym_78 u 2) + κ 2 - (aux_sym_9003 D (aux_sym_78 u 1) + κ 1) = aux_sym_9676 D u := by
    show aux_sym_165 D (u 2 / u 3) + κ 1 - (aux_sym_165 D (u 1 / u 0) + κ 1) = _
    rw [aux_sym_9676, aux_sym_10012 (s.ne 1) (s.ne 0), aux_sym_10012 (s.ne 0) (s.ne 1)]; ring
  have h_step_40770 : ∀ x, (∀ i, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u) →
      (C.S x).aux_sym_6643 (1 * aux_sym_9676 D u ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧ (C.S x).aux_sym_6643 (1 * (-aux_sym_9676 D u) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [aux_sym_43, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have aux_sym_2105 : W C ⟨x0, d0⟩ (u 0) < aux_sym_4 (W C ⟨x0, d0⟩) u := ((aux_sym_619 ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (of_valuation_lem_9.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (aux_sym_5432.2.2.2.2 _ (aux_sym_10769 ⟨x0, d0⟩ j 0)).2 (aux_le_lem_3676 (((aux_sym_619 ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, aux_sym_8971⟩ := (aux_sym_619 ⟨x0, d0⟩).small aux_sym_2105
  have aux_sym_705 : ¬ aux_sym_10149 (W C ⟨x0, d0⟩) (aux_sym_78 u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I : ∀ e, W C e (if aux_sym_10149 (W C e) (aux_sym_78 u 2) then (aux_sym_9003 D (aux_sym_78 u 1) + κ 1) ^ 7 else (aux_sym_9003 D (aux_sym_78 u 2) + κ 2) ^ 7) ≤
      τ ^ 7 * Θ ^ 4 * L ^ 7 := by
    refine (aux_sym_4932 C _ (aux_sym_3415 _ _ _) (h_step_25304 _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (h_step_13680 e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [aux_sym_2321 e 1 2, aux_sym_2321 e 2 2]
    · by_cases a : aux_sym_10149 (W C ⟨x, d⟩) (aux_sym_78 u 2) <;> by_cases b : aux_sym_10149 (W C ⟨x, d'⟩) (aux_sym_78 u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (h_step_40770 x ((aux_sym_2728 x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := lt_of_valuation_lem_139 (C.S x).aux_sym_6643 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (h_step_40770 x ((aux_sym_2728 x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := lt_of_valuation_lem_139 (C.S x).aux_sym_6643 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((aux_sym_619 e).aux_sym_78 2).small (a.1.trans_le ((aux_sym_619 e).le 1))
        exact aux_sym_8611 e 1 _ (aux_sym_2321 e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine aux_sym_8611 e 2 _ (aux_sym_2321 e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (aux_sym_619 e).ex.elim (fun y => ((aux_sym_619 e).aux_sym_78 2).all a y 1) id
        exact ((aux_sym_619 e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg aux_sym_705] at h1 h2
      have aux_sym_3129 : (aux_sym_9003 D (aux_sym_78 u 2) + κ 2) ^ 7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have aux_sym_2778 := aux_eq_lem_13886 aux_sym_5432.1 aux_sym_3129 ((aux_sym_5432.2.2.2.2 _ (aux_sym_2321 ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := aux_eq_lem_13886 aux_sym_5432.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((aux_sym_5432.2.2.2.2 _ (aux_sym_10769 ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [aux_lem_6361 (s.ne 3) (A2.trans aux_sym_8971.symm), aux_lem_10182]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have h_step_28263 := aux_sym_5270 y2
      rw [sub_eq_add_neg, ← map_neg] at h_step_28263
      rw [map_pow] at aux_sym_2778
      exact (pow_lt_one₀ zero_le' h_step_28263 (by norm_num)).ne aux_sym_2778
  have U : ∀ x, (∀ i, (C.S x).aux_sym_6643 (u i) = aux_sym_4 (C.S x).aux_sym_6643 u) → ∀ m,
      (C.S x).aux_sym_6643 (aux_sym_9003 D (aux_sym_78 u m) + κ m) ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := aux_sym_7842 (C.S x) d (h_step_25304 _ _ _) (I ⟨x, d⟩)
    have b : (C.S x).aux_sym_6643 (1 * (aux_sym_9003 D (aux_sym_78 u 1) + κ 1) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧
        (C.S x).aux_sym_6643 (1 * (aux_sym_9003 D (aux_sym_78 u 2) + κ 2) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := by
      split_ifs at a <;> rw [← one_mul (_ ^ 7 : F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (aux_le_lem_8308 _ _ _ _ 7).trans (max_le (h_step_40770 x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show aux_sym_9003 D (aux_sym_78 u 1) + κ 1 = -aux_sym_9676 D u + (aux_sym_9003 D (aux_sym_78 u 2) + κ 2) by rw [← g1]; ring]
        exact (aux_le_lem_8308 _ _ _ _ 7).trans (max_le (h_step_40770 x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r : ∀ i j, aux_sym_165 D (u i / u j) + algebraMap K F k = -(aux_sym_165 D (u j / u i) + algebraMap K F (-k)) := fun i j => by
      rw [aux_sym_10012 (s.ne i) (s.ne j), aux_sym_10012 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II : ∀ m e, aux_sym_10149 (W C e) (aux_sym_78 u m) → W C e (aux_sym_3150 D (aux_sym_78 u m) (κ m)) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun m => by
    rcases aux_sym_4932 C (fun e => if aux_sym_10149 (W C e) (aux_sym_78 u m) then aux_sym_3150 D (aux_sym_78 u m) (κ m) else 0) (aux_sym_3415 7 4 7) (h_step_25304 _ _ _)
      (fun e => by split_ifs; exacts [.inr (aux_sym_2321 e m 3), .inl rfl]) (fun e e' he => if_congr (h_step_13680 e e' he m) rfl rfl)
      (fun x d d' h => by
        have a : aux_sym_10149 ((C.S x).w d) (aux_sym_78 u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases aux_sym_2728 x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e : ∀ i, (C.S x).aux_sym_6643 (aux_sym_78 u m i / aux_sym_78 u m 3) = 1 := fun i => aux_lem_6361 (n m 3) ((y _).trans (y _).symm)
          rw [aux_sym_3150, map_mul, map_div₀ _ (_ * _), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact aux_sym_8611 e m _ (aux_sym_2321 e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, aux_sym_8994])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a : ∀ x d, (C.S x).w d (aux_sym_78 u m 2) = aux_sym_4 ((C.S x).w d) u ∧ (C.S x).w d (aux_sym_78 u m 3) = aux_sym_4 ((C.S x).w d) u :=
      fun x d => (((aux_sym_619 ⟨x, d⟩).aux_sym_78 m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y : aux_sym_10149 _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((aux_sym_619 ⟨x, d⟩).aux_sym_78 m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.aux_sym_8187
    obtain ⟨i, rfl⟩ := aux_eq_lem_1636 m i
    obtain ⟨j, rfl⟩ := aux_eq_lem_1636 m j
    rcases aux_sym_192 (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (h_step_51756 _) _ (h_step_51756 _) y
    exacts [absurd y (((aux_sym_619 ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((aux_sym_619 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((aux_sym_619 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have h_step_24209 : ∀ m e, W C e (κ m) ≤ L := by
    have aux_sym_7933 : ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => h_step_43083 (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt h_step_31902
    have a : W C ⟨x0, d0⟩ (aux_sym_165 D (u 2 / u 3)) ≤ L := by
      by_cases y : W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, aux_sym_1112, aux_sym_9946⟩ := aux_eq_lem_11898 s (aux_sym_3143 ⟨x0, d0⟩) (m := 1) y
        exact (aux_sym_9560 (n 1) (aux_lem_1210 s 1).2.1 t1 ((aux_sym_619 ⟨x0, d0⟩).aux_sym_78 1) y.le aux_sym_8971 (aux_sym_7933 aux_sym_1112) h_step_11645.le aux_sym_9946).trans_eq aux_sym_1112
      · obtain ⟨aux_sym_1112, -, aux_sym_9946, -⟩ := aux_sym_3143 ⟨x0, d0⟩
        rw [show aux_sym_9590 ((C.S x0).w d0) u = u by
          unfold aux_sym_9590; rw [if_neg y, if_neg (A2.trans aux_sym_8971.symm).not_gt]; rfl] at aux_sym_1112 aux_sym_9946
        exact (aux_sym_9560 s.ne (aux_lem_1210 s 0).2.1 t1 (aux_sym_619 ⟨x0, d0⟩) (not_lt.1 y) aux_sym_8971 (aux_sym_7933 aux_sym_1112) h_step_11645.le aux_sym_9946).trans_eq aux_sym_1112
    have b := I ⟨x0, d0⟩
    rw [if_neg aux_sym_705, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (aux_le_lem_2026 (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' h_step_31902.le) (pow_le_one₀ zero_le' h_step_11645.le))))) a
    rw [show aux_sym_9003 D (aux_sym_78 u 2) + κ 2 - aux_sym_165 D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f : W C e (κ 2) ≤ L := ((alg_hom_eq_lem_27 _ e.2 _).trans ((aux_eq_lem_10160 C _ (fun e => aux_sym_2321 e 2 0) x0 e.1).trans
      (alg_hom_eq_lem_27 _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f : aux_sym_10287 C → F, (∀ e m, W C e (aux_sym_78 u m 0) < W C e (aux_sym_78 u m 1) → f e = AuxNs30 D (aux_sym_78 u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (aux_sym_78 u m 0) < W C e (aux_sym_78 u m 1)) → f e = aux_sym_3475 D u :=
    ⟨fun e => if h : ∃ m, W C e (aux_sym_78 u m 0) < W C e (aux_sym_78 u m 1) then AuxNs30 D (aux_sym_78 u h.choose) (κ h.choose) else aux_sym_3475 D u,
      fun e m h => by
        have y : ∃ m, W C e (aux_sym_78 u m 0) < W C e (aux_sym_78 u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (aux_sym_619 e).aux_lem_361 y.choose_spec h], fun e h => dif_neg h⟩
  have mid : ∀ x d, (¬ ∃ m, (C.S x).aux_sym_6643 (aux_sym_78 u m 0) < (C.S x).aux_sym_6643 (aux_sym_78 u m 1)) → ∃ a y r, f ⟨x, d⟩ = a * y ^ 4 ∧
      aux_sym_3475 D u = a * (y + r) ^ 4 ∧ (C.S x).aux_sym_6643 (a * r ^ 4) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := fun x d h => by
    by_cases y : ∃ m, (C.S x).w d (aux_sym_78 u m 0) < (C.S x).w d (aux_sym_78 u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, aux_sym_7858⟩ := ((aux_sym_619 ⟨x, d⟩).aux_sym_78 m).aux_decl_166 y
    obtain ⟨-, -, aux_sym_1112, aux_sym_9946⟩ := aux_eq_lem_11898 s (aux_sym_3143 ⟨x, d⟩) y
    refine ⟨_, _, aux_sym_5656 D (aux_sym_78 u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (aux_lem_1210 s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact aux_le_lem_9100 (n m) (aux_lt_lem_1300 _).1 ((aux_sym_348.aux_le_lem_8242 _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (aux_sym_348.aux_le_lem_8242 _ d (e2.trans aux_sym_7858.symm).le) (aux_sym_348.aux_le_lem_8242 _ d (e2.trans aux_sym_7858.symm).ge)) h_step_43669 h_step_11645.le
      (aux_lem_1161 _ d h_step_824 (aux_sym_9946 (aux_sym_7858.trans ((aux_sym_619 ⟨x, d⟩).aux_sym_78 m).aux_sym_2268.symm)).1) (aux_sym_7842 _ d h_step_41564 aux_sym_1112.le)
      (by rw [c0 x]; exact aux_sym_7842 _ d (h_step_25304 _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq aux_sym_7858.symm, e1.trans_eq aux_sym_7858.symm⟩))
  have aux_sym_3610 : ∀ e, f e ∈ aux_sym_2464 C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ aux_sym_2321 e m 4) fun y => f2 e y ▸ aux_sym_6501 e
  refine (aux_sym_4932 C f (aux_sym_3415 12 2 12) (h_step_25304 _ _ _) (fun e => .inr (aux_sym_3610 e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y : ∃ m, (C.S x).aux_sym_6643 (aux_sym_78 u m 0) < (C.S x).aux_sym_6643 (aux_sym_78 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (aux_sym_348.aux_lt_lem_159 _ d' y), ← f1 ⟨x, d⟩ m (aux_sym_348.aux_lt_lem_159 _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, aux_sym_7858⟩ := mid x d y
    obtain ⟨a', z', r', aux_sym_755, aux_sym_6595, aux_sym_8197⟩ := mid x d' y
    have aux_sym_8407 := lt_of_valuation_lem_139 (C.S x).aux_sym_6643 (a := a) (x := z) (y := z + r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact aux_sym_7858.trans_lt h)
    rw [← e1, ← e2] at aux_sym_8407
    have aux_sym_6691 := Valuation.map_eq_of_sub_lt _ aux_sym_8407
    have aux_sym_5404 := lt_of_valuation_lem_139 (C.S x).aux_sym_6643 (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← aux_sym_6595, aux_sym_6691]; exact aux_sym_8197.trans_lt h)
    rw [← aux_sym_755, ← aux_sym_6595, aux_sym_6691] at aux_sym_5404
    rw [← sub_add_sub_cancel _ (aux_sym_3475 D u)]
    exact Valuation.map_add_lt _ aux_sym_5404 aux_sym_8407
  · by_cases y : ∃ m, W C e (aux_sym_78 u m 0) < W C e (aux_sym_78 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact aux_sym_8611 e m _ (aux_sym_2321 e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact aux_sym_8611 e 0 _ (aux_sym_6501 e) (fun _ h => (aux_lem_1210 s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y : ∃ m, (C.S x).w d (aux_sym_78 u m 0) < (C.S x).w d (aux_sym_78 u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ aux_eq_lem_13886 E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (aux_sym_3610 ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st : ∀ d m, (C.S x).w d (aux_sym_78 u m 0) < (C.S x).w d (aux_sym_78 u m 1) → aux_sym_6603 D ((C.S x).w d) (aux_sym_78 u m) ≤ τ ^ 4 * Θ ^ 2 :=
    fun d m y => by
      obtain ⟨-, -, aux_sym_1112, aux_sym_9946⟩ := aux_eq_lem_11898 s (aux_sym_3143 ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact aux_le_lem_4674 (n m) ((aux_lt_lem_1300 _).2 d) ((aux_sym_619 ⟨x, d⟩).aux_sym_78 m) y h_step_43083 aux_sym_1112 h_step_11645.le aux_sym_9946 (h_step_24209 m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have aux_sym_1530 : ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (aux_sym_78 u m 0) < w (aux_sym_78 u m 1)) → w (aux_sym_3475 D u) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 →
      aux_sym_5578 D w u ≤ τ ^ 4 * Θ ^ 2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := aux_eq_lem_10137 y
    have l := o.1
    rw [a] at l
    have e := aux_lt_lem_1036 (w := w) s.ne fun e => h_step_43083 (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [aux_sym_5578, if_pos e2, a]
    exact (aux_lem_114 (pow_ne_zero 12 h_step_43083) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' h_step_31902.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun aux_sym_5284 b hb aux_sym_7354 => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y : ∃ m, (C.S x).aux_sym_6643 (aux_sym_78 u m 0) < (C.S x).aux_sym_6643 (aux_sym_78 u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (aux_sym_348.aux_lt_lem_159 _ d y)
      rw [aux_sym_6603, if_pos (aux_sym_348.aux_lt_lem_159 _ d y)] at a
      rw [(aux_eq_lem_11898 s (aux_sym_9333 x) y).2.1, aux_sym_6603, if_pos y]
      exact aux_sym_7842 _ d (aux_sym_6212 _ _) a
    · obtain ⟨a, z, r, e1, e2, aux_sym_7858⟩ := mid x d y
      exact aux_sym_1530 _ _ (aux_sym_9333 x) y (e2 ▸ (aux_le_lem_8308 _ _ _ _ 4).trans (max_le (e1 ▸ aux_sym_7842 _ d (h_step_25304 _ _ _) (h ⟨x, d⟩)) aux_sym_7858))
  · rw [c0 x]
    by_cases y : ∃ m, (C.S x).w d (aux_sym_78 u m 0) < (C.S x).w d (aux_sym_78 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(aux_eq_lem_11898 s (aux_sym_3143 ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact aux_sym_1530 _ _ (aux_sym_3143 ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (aux_sym_619 ⟨x, d⟩).aux_decl_16 hb fun e => by
    by_cases aux_sym_3389 : b 1 = 0
    · simp [aux_sym_3389, aux_sym_8994] at aux_sym_7354
    · rw [aux_lem_6361 aux_sym_3389 e, aux_lem_10182] at aux_sym_7354; omega
  rcases aux_sym_5284 with aux_sym_5284 | ⟨v, E⟩
  · rw [aux_eq_lem_12649 (n m 0) (n m 1), aux_eq_zero_lem_955 aux_sym_5284 (a := aux_sym_78 u m 0) (h_step_51756 _), aux_eq_zero_lem_955 aux_sym_5284 (a := aux_sym_78 u m 1) (h_step_51756 _)] at aux_sym_7354
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (aux_sym_178 k m)).2.2 y).2.2 aux_sym_7354 (aux_sym_2321 ⟨x, d⟩ m 1)
  have b : (C.S x).w d (aux_sym_1100 D (aux_sym_78 u m) 1 - aux_sym_5656 D (aux_sym_78 u m) (κ m)) = (C.S x).w d (aux_sym_2679 D (aux_sym_78 u m)) := by
    by_cases e : aux_sym_1100 D (aux_sym_78 u m) 1 - aux_sym_5656 D (aux_sym_78 u m) (κ m) - aux_sym_2679 D (aux_sym_78 u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have : v (_ / _) ≤ 1 := (E.2.2.2.2 _ (aux_sym_2321 ⟨x, d⟩ m 5)).2 (aux_le_lem_3676 c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, aux_sym_7858⟩ := ((aux_sym_619 ⟨x, d⟩).aux_sym_78 m).aux_decl_166 y
  have aux_sym_1112 := (aux_eq_lem_11898 s (aux_sym_3143 ⟨x, d⟩) y).2.2.1
  have aux_sym_7933 : lam D (aux_sym_78 u m) ≠ 0 := fun e => h_step_43083 (by rw [← aux_sym_1112, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have aux_sym_6544 := n m 2
  have aux_sym_1186 := n m 3
  rw [f1 ⟨x, d⟩ m y, AuxNs30, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (aux_sym_78 u m) * aux_sym_2679 D (aux_sym_78 u m) ^ 4 =
    aux_sym_78 u m 0 * aux_sym_78 u m 1 * (aux_sym_6470 D (aux_sym_78 u m) ^ 2 / 8) ^ 4 / aux_sym_78 u m 3 ^ 2 * lam D (aux_sym_78 u m) ^ 12 /
      (7 ^ 4 * (aux_sym_78 u m 2 / aux_sym_78 u m 3) ^ 3) by rw [wt, aux_sym_2679, aux_sym_6470, aux_sym_9003]; field_simp; ring, map_div₀ _ (_ * _ ^ 12),
    map_mul, map_mul, map_pow, map_pow, map_pow, aux_sym_1112, (aux_sym_4409 ((aux_lt_lem_1300 _).2 d)).1, aux_lem_6361 aux_sym_1186 (e2.trans aux_sym_7858.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8 : F) = 2 ^ 3 by norm_num] at c ⊢
  rw [map_pow (C.S x).aux_sym_6643, c0 x, ← pow_mul]
  exact aux_lem_114 (pow_ne_zero 12 h_step_43083) c

end aux_sym_5167.AuxNs1603.AuxNs567
