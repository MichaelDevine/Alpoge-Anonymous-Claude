import Proofs.PolynomialRings.EffectiveFormCoreArithmeticEq
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs446
open MvPolynomial V.SchemeSetting SearchHeights Encodable

theorem PolynomialRingsNs194.mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : PolynomialRingsNs194 b R) (hb : b ≤ b') : PolynomialRingsNs194 b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

def IsCoreArithmeticPropPred92 (CoreArithmeticNs3436 : ℕ → ℕ) : Prop := ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
  (∀ a ∈ l, encode a ≤ b) → encode l ≤ CoreArithmeticNs3436 b

theorem polynomial_rings_eq_lem_3584 (V : Type) (p : Prop) :
    PolynomialRingsNs194 (encode ([[(false, [])]] : List SearchProcedure)) fun _ : V → ℂ => p := by
  by_cases hp : p
  · exact ⟨[], fun _ => none, by simp, fun y => ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => hp⟩⟩
  · refine ⟨[[(false, [])]], fun _ => none, le_rfl, fun y => ⟨fun h => absurd h hp, fun ⟨z, hz⟩ => ?_⟩⟩
    have := hz _ List.mem_cons_self
    simp [SearchProcedure.val] at this

theorem polynomial_rings_eq_lem_5848 {N : List SearchProcedure → List SearchProcedure} (hN : ∀ E x, ¬IsLinearRecurrenceExistsPred2 E x ↔ IsLinearRecurrenceExistsPred2 (N E) x) {MatrixLinearNs1840 : ℕ → ℕ}
    (h_log_le_hyp_542 : ∀ a b, encode a ≤ b → encode (N a) ≤ MatrixLinearNs1840 b) (V : Type) (R : (V → ℂ) → Prop) (b : ℕ)
    (h : PolynomialRingsNs194 b R) : PolynomialRingsNs194 (MatrixLinearNs1840 b) fun y => ¬R y := by
  obtain ⟨E, v, hE, hR⟩ := h
  exact ⟨N E, v, h_log_le_hyp_542 E b hE, fun y => (not_congr (hR y)).trans (hN E _)⟩

theorem polynomial_rings_eq_of_card_lem_4 {A : List (List SearchProcedure) → List SearchProcedure} (hA : ∀ L x, IsComputableIffPred L x ↔ IsLinearRecurrenceExistsPred2 (A L) x) {MatrixLinearNs806 : ℕ → ℕ}
    (h_mem_hyp_440 : ∀ a b, encode a ≤ b → encode (A a) ≤ MatrixLinearNs806 b) {CoreArithmeticNs3436 : ℕ → ℕ} (h_has_deriv_hyp_10 : IsCoreArithmeticPropPred92 CoreArithmeticNs3436)
    (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) (matrix_eq_zero_lem_168 : Nat.card J ≤ b) (h : ∀ j, PolynomialRingsNs194 b (R j)) :
    PolynomialRingsNs194 (MatrixLinearNs806 (CoreArithmeticNs3436 b)) fun y => ∀ j, R j y := by
  classical
  choose E v hE hR using h
  let e : J ≃ Fin (Nat.card J) := Finite.equivFin J
  obtain ⟨L, hL⟩ : ∃ L, L = List.ofFn fun k : Fin (Nat.card J) => E (e.symm k) := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun m =>
    if h : m.unpair.1 < Nat.card J then v (e.symm ⟨_, h⟩) m.unpair.2 else none
  refine ⟨A L, v', h_mem_hyp_440 L _ (h_has_deriv_hyp_10 _ L b (by simpa [hL] using matrix_eq_zero_lem_168) fun a ha => ?_), fun y => ?_⟩
  · rw [hL] at ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hE _
  · have key : ∀ k (hk : k < Nat.card J),
        (IsLinearRecurrenceExistsPred2 (L.getD k []) fun i => (v' (Nat.pair k i)).elim 0 y) ↔ R (e.symm ⟨k, hk⟩) y := by
      intro k hk
      rw [hL, polynomial_rings_eq_lem_3998 _ _ hk, hR]
      have : (fun i => (v' (Nat.pair k i)).elim 0 y) = fun i => (v (e.symm ⟨k, hk⟩) i).elim 0 y :=
        funext fun i => by simp [v', hk]
      rw [this]
    rw [← hA]
    unfold IsComputableIffPred
    have hlen : L.length = Nat.card J := by rw [hL, List.length_ofFn]
    simp only [hlen, List.mem_range]
    constructor
    · exact fun hy k hk => (key k hk).2 (hy _)
    · intro hy j
      have := (key (e j) (e j).2).1 (hy _ (e j).2)
      simpa using this

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_182 (T : PolynomialRingsNs54) {CoreArithmeticNs3436 : ℕ → ℕ} (h_has_deriv_hyp_10 : IsCoreArithmeticPropPred92 CoreArithmeticNs3436) {Z : SearchProcedure → List SearchProcedure}
    (IsConvexMeasureExistsPred82 : ∀ c x, aeval x (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ IsLinearRecurrenceExistsPred2 (Z c) x) {matrixLinearDef_768 : ℕ → ℕ}
    (h_le_hyp_12694 : ∀ a b, encode a ≤ b → encode (Z a) ≤ matrixLinearDef_768 b) (V : Type) (p : MvPolynomial V ℤ) (b : ℕ)
    (hp : linear_recurrence_exists_of_abs_lem p ≤ b) : PolynomialRingsNs194 (matrixLinearDef_768 (CoreArithmeticNs3436 (b + (CoreArithmeticNs3436 (b * b + b) + 2) ^ 2))) fun y => aeval y p = 0 := by
  classical
  have val_fld_1682 : sum_le_lem_8 p ≤ b := by unfold linear_recurrence_exists_of_abs_lem at hp; unfold sum_le_lem_8; omega
  have IsPolyCoeffNatDegLePred6 : p.totalDegree ≤ b := by unfold linear_recurrence_exists_of_abs_lem at hp; omega
  let g : Fin p.vars.card → V := fun k => (p.vars.equivFin.symm k).1
  have gi : Function.Injective g := fun k k' h => p.vars.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p g gi
    (fun a ha => ⟨p.vars.equivFin ⟨a, ha⟩, by simp [g]⟩)
  let φ : V → ℕ := fun a => if h : a ∈ p.vars then (p.vars.equivFin ⟨a, h⟩ : ℕ) else 0
  have hφg : φ ∘ g = Fin.val := funext fun k => by simp [φ, g]
  have hf : rename Fin.val q = rename φ p := by
    calc rename Fin.val q = rename (φ ∘ g) q := by rw [hφg]
      _ = rename φ (rename g q) := (rename_rename g φ q).symm
      _ = rename φ p := by rw [hq]
  obtain ⟨r, hr, hlen, h_step_hyp_18768⟩ := (T.code [] []).2.2.2.2.2.2 (rename Fin.val q)
  let v : ℕ → Option V := fun k => if h : k < p.vars.card then some (g ⟨k, h⟩) else none
  refine ⟨Z r, v, h_le_hyp_12694 r _ ?_, fun y => ?_⟩
  · have hn : p.vars.card ≤ b * b :=
      (card_supp_le_of_mvpoly_poly_lem_8 p).trans (Nat.mul_le_mul val_fld_1682 IsPolyCoeffNatDegLePred6)
    have hfd : (rename Fin.val q).totalDegree ≤ b := by rw [hf]; exact (totalDegree_rename_le _ _).trans IsPolyCoeffNatDegLePred6
    have h_sum_eq_hyp_28 : r.length ≤ b := by
      rw [hlen]
      have := card_supp_le_of_mvpoly_poly_lem_6 φ p
      rw [← hf] at this
      exact this.trans val_fld_1682
    refine h_has_deriv_hyp_10 _ r _ (by omega) fun m hm => ?_
    have hd := h_step_hyp_18768 m hm
    have hml : m.2.length ≤ b := by
      have := le_totalDegree hd
      rw [show ((m.2 : Multiset ℕ).toFinsupp.sum fun _ e => e) = (m.2 : Multiset ℕ).toFinsupp.sum fun _ => id
        from rfl, Multiset.toFinsupp_sum_eq, Multiset.coe_card] at this
      omega
    have hmi : ∀ i ∈ m.2, encode i ≤ b * b + b := by
      intro i hi
      rw [encode_nat]
      have core_arithmetic_eq_lem_15176 : i ∈ (rename Fin.val q).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hd, by simpa [Multiset.toFinsupp_support] using hi⟩
      rw [hf] at core_arithmetic_eq_lem_15176
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (vars_rename φ p core_arithmetic_eq_lem_15176)
      have : φ a < p.vars.card := by simp only [φ, ha, dite_true]; exact Fin.isLt _
      omega
    have h2 := h_has_deriv_hyp_10 ℕ m.2 (b * b + b) (by nlinarith) hmi
    have h3 := polynomial_rings_le_lem_1440 m.1 m.2
    have h4 := polynomial_rings_le_lem_32 m.1
    have h5 : (encode m.1 + encode m.2 + 1) ^ 2 ≤ (CoreArithmeticNs3436 (b * b + b) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode m = encode (m.1, m.2) := rfl
    omega
  · rw [← IsConvexMeasureExistsPred82 r]
    change aeval y p = 0 ↔ aeval (fun i => (v i).elim 0 y) (SearchProcedure.val X r) = 0
    have hy : aeval y p = aeval (y ∘ g) q := by rw [← aeval_rename, hq]
    rw [hr, aeval_rename, hy]
    have : (fun i => (v i).elim 0 y) ∘ Fin.val = y ∘ g := funext fun k => by simp [v, k.2]
    rw [this]

theorem polynomial_rings_le_lem_830 {CoreArithmeticNs3436 : ℕ → ℕ} (h_has_deriv_hyp_10 : IsCoreArithmeticPropPred92 CoreArithmeticNs3436) (E : List SearchProcedure) (s : List (Option (Bool × ℕ))) (b : ℕ)
    (hE : encode E ≤ b) (hs : s.length ≤ b) (ht : ∀ q ∈ s, ∀ t ∈ q, t.2 ≤ b) :
    encode ((E, s) : PolynomialRingsStruct170) ≤ (b + CoreArithmeticNs3436 ((b + 2) ^ 2 + 1) + 1) ^ 2 := by
  have h1 := h_has_deriv_hyp_10 _ s ((b + 2) ^ 2 + 1) (by nlinarith) fun q hq => abs_le_lem_1142 q b (ht q hq)
  exact (polynomial_rings_le_lem_1440 E s).trans (Nat.pow_le_pow_left (by omega) 2)

theorem polynomial_rings_exists_lem_86 (S : IsTendstoCoeffNormIffPred) {U : PolynomialRingsStruct170 → List SearchProcedure} (hU : ∀ a x, IsPolynomialRingsExistsPred342 a x ↔ IsLinearRecurrenceExistsPred2 (U a) x) {coreArithmeticDef_302 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ coreArithmeticDef_302 b) {CoreArithmeticNs3436 : ℕ → ℕ} (h_has_deriv_hyp_10 : IsCoreArithmeticPropPred92 CoreArithmeticNs3436)
    (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) (h : PolynomialRingsNs194 b R) :
    PolynomialRingsNs194 (coreArithmeticDef_302 ((b + CoreArithmeticNs3436 ((b + 2) ^ 2 + 1) + 1) ^ 2)) fun y => ∃ a, R (Sum.elim y a) := by
  classical
  obtain ⟨E, v, hE, hR⟩ := h
  let kf : Option (V ⊕ W) → ℕ := fun o => if h : ∃ i, v i = o then Nat.find h else 0
  have abs_le_lem_2110 : ∀ i, kf (v i) ≤ i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_min' _ rfl
  have h_step_hyp_17314 : ∀ i, v (kf (v i)) = v i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_spec h
  let sf : ℕ → Option (Bool × ℕ) := fun i => match v i with
    | some (Sum.inl _) => some (false, i)
    | some (Sum.inr _) => some (true, kf (v i))
    | none => none
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => sf i := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun i => match v i with
    | some (Sum.inl a) => some a
    | _ => none
  refine ⟨U (E, s), v', hGU _ _ (polynomial_rings_le_lem_830 h_has_deriv_hyp_10 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun y => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    have hi : (i : ℕ) < b := lt_of_lt_of_le i.2 hE
    simp only [sf] at ht
    split at ht
    · simp at ht; rw [← ht]; exact hi.le
    · simp at ht; rw [← ht]; exact (abs_le_lem_2110 i).trans hi.le
    · simp at ht
  ·
    have pt : ∀ (z : ℕ → ℂ) (a : W → ℂ), (∀ i w, v i = some (Sum.inr w) → z (kf (v i)) = a w) →
        ∀ i < encode E, polynomialRingsDef_186 s (fun i => (v' i).elim 0 y) z i = (v i).elim 0 (Sum.elim y a) := by
      intro z a hza i hi
      have hsi : s.getD i none = sf i := by rw [hs, polynomial_rings_eq_lem_3998 _ _ hi]
      unfold polynomialRingsDef_186
      rw [hsi]
      rcases h_eq_hyp_7176 : v i with _ | a' | w
      · simp [sf, h_eq_hyp_7176]
      · simp [sf, v', h_eq_hyp_7176]
      · simp only [sf, h_eq_hyp_7176, Option.elim, Bool.cond_true, Sum.elim_inr]
        rw [← h_eq_hyp_7176]
        exact hza i w h_eq_hyp_7176
    rw [← hU]
    unfold IsPolynomialRingsExistsPred342
    simp only [hR]
    constructor
    · rintro ⟨a, ha⟩
      let z : ℕ → ℂ := fun k => match v k with
        | some (Sum.inr w) => a w
        | _ => 0
      refine ⟨z, (abs_iff_lem_180 S (pt z a fun i w hw => ?_)).2 ha⟩
      have hk := h_step_hyp_17314 i
      rw [hw] at hk
      simp only [z, hw, hk]
    · rintro ⟨z, hz⟩
      exact ⟨fun w => z (kf (some (Sum.inr w))), (abs_iff_lem_180 S (pt z _ fun i w hw => by rw [hw])).1 hz⟩

theorem polynomial_rings_iff_lem_30 (S : IsTendstoCoeffNormIffPred) {U : PolynomialRingsStruct170 → List SearchProcedure} (hU : ∀ a x, IsPolynomialRingsExistsPred342 a x ↔ IsLinearRecurrenceExistsPred2 (U a) x) {coreArithmeticDef_302 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ coreArithmeticDef_302 b) {CoreArithmeticNs3436 : ℕ → ℕ} (h_has_deriv_hyp_10 : IsCoreArithmeticPropPred92 CoreArithmeticNs3436)
    (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) (h : PolynomialRingsNs194 b R) (he : ∀ v, e v ≤ b) :
    ∃ E : List SearchProcedure, encode E ≤ coreArithmeticDef_302 ((b + CoreArithmeticNs3436 ((b + 2) ^ 2 + 1) + 1) ^ 2) ∧
      ∀ x : ℕ → ℂ, R (x ∘ e) ↔ IsLinearRecurrenceExistsPred2 E x := by
  obtain ⟨E, v, hE, hR⟩ := h
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => (v i).map fun a => (false, e a) := ⟨_, rfl⟩
  refine ⟨U (E, s), hGU _ _ (polynomial_rings_le_lem_830 h_has_deriv_hyp_10 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun x => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨a, -, rfl⟩ := Option.mem_map.1 ht
    exact he a
  · have pt : ∀ z : ℕ → ℂ, ∀ i < encode E, polynomialRingsDef_186 s x z i = (v i).elim 0 (x ∘ e) := by
      intro z i hi
      unfold polynomialRingsDef_186
      rw [hs, polynomial_rings_eq_lem_3998 _ _ hi]
      cases v i <;> simp
    rw [← hU, hR]
    unfold IsPolynomialRingsExistsPred342
    exact ⟨fun h => ⟨fun _ => 0, (abs_iff_lem_180 S (pt _)).2 h⟩, fun ⟨z, hz⟩ => (abs_iff_lem_180 S (pt z)).1 hz⟩

end PolynomialRingsNs446
end Arithmetic2.EffectiveForm
