import Proofs.General.AlgHom22
import Proofs.Valuation.ValuationDerivationMatrix4
import Proofs.IntermediateField.IntermediateFieldValuationDerivationMem13

noncomputable section
namespace aux_sym_5167.AuxNs1603
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {v w : Valuation F Γ}
theorem aux_lem_9990 : (aux_sym_3174 D u).Finite := (aux_lem_14174 u).union
  (((Set.finite_range fun q : Fin 4 × Fin 4 => aux_sym_165 D (u q.1 / u q.2)).union
    (Set.toFinite {aux_decl_357 D u ^ 4, (∏ i, u i) ^ 3})).subset (by
      rintro g (⟨i, j, rfl⟩ | h)
      exacts [Or.inl ⟨(i, j), rfl⟩, Or.inr h]))
theorem aux_eq_lem_6967 (e : v.IsEquiv w) {i : Fin 4} (h : v (u i) = aux_sym_4 v u) : w (u i) = aux_sym_4 w u :=
  of_valuation_lem_9.2 fun j => (e _ _).1 (of_valuation_lem_9.1 h j)
theorem aux_eq_lem_10832 (hu : ∀ i, u i ≠ 0) (aux_sym_6589 : aux_sym_9762 K v) (hw : aux_sym_9762 K w) (e : v.IsEquiv w) {s t : F} (hs : aux_sym_9748 (v s) = 1)
    (ht : aux_sym_9748 (w t) = 1) (i : Fin 4) : aux_sym_61 v u i = aux_sym_61 w u i := by
  have s0 : s ≠ 0 := fun z => by simp [z, aux_sym_8994] at hs
  have key : ∀ g, g ≠ 0 → v g ≤ 1 → aux_sym_9748 (w g) = aux_sym_9748 (v g) * aux_sym_9748 (w s) := fun g aux_sym_6713 h => by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((aux_iff_lem_1548 aux_sym_6589).1 h)
    have a : aux_sym_9748 (v g) = aux_sym_9748 (v (s ^ n)) := by rw [map_pow, aux_eq_lem_11043 (aux_lt_lem_1207 v s0).ne', hs, hn, mul_one]
    rw [le_antisymm ((e _ _).1 ((aux_lem_31275 aux_sym_6589 aux_sym_6713 (pow_ne_zero n s0)).2 a.ge))
      ((e _ _).1 ((aux_lem_31275 aux_sym_6589 (pow_ne_zero n s0) aux_sym_6713).2 a.le)), map_pow, aux_eq_lem_11043 (aux_lt_lem_1207 w s0).ne', hn]
  have a := key t (fun z => by simp [z, aux_sym_8994] at ht) (e.le_one_iff_le_one.2 ((aux_iff_lem_1548 hw).2 (by omega)))
  have b : aux_sym_9748 (w s) = 1 := Int.eq_one_of_mul_eq_one_left
    ((aux_iff_lem_1548 hw).1 (e.le_one_iff_le_one.1 ((aux_iff_lem_1548 aux_sym_6589).2 (by omega)))) (a.symm.trans ht)
  obtain ⟨k, hk⟩ := eq_of_valuation_lem_271 v u
  rw [aux_sym_61, aux_sym_61, ← aux_eq_lem_6967 e hk, ← hk, ← aux_eq_lem_12649 (hu i) (hu k), ← aux_eq_lem_12649 (hu i) (hu k), key _ (div_ne_zero (hu i) (hu k))
    (by rw [map_div₀, div_le_one₀ (aux_lt_lem_1207 v (hu k))]; exact of_valuation_lem_9.1 hk i), b, mul_one]
theorem aux_eq_lem_13434 (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : aux_sym_61 v (u ∘ σ) i = aux_sym_61 v u (σ i) := by
  rw [aux_sym_61, aux_sym_9759]; rfl
end

theorem aux_lem_15984 (aux_sym_2279 : auxDef_1482) (aux_sym_2814 : auxDef_9141) : auxDef_9366 := by
  intro hG hQ hR hE hY K F _ _ _ _ _ D u s hD hC hA f
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨v, aux_sym_6589, j, hj⟩ : ∃ v : Valuation F Γ, aux_sym_9762 K v ∧ ∃ j, v (u 0) < v (u j) := by
    by_contra c
    choose k hk using fun j => hD.const (u j / u 0) fun v aux_sym_6589 => by
      rw [map_div₀, div_le_one₀ (aux_lt_lem_1207 v (s.ne 0))]; exact le_of_not_gt fun z => c ⟨v, aux_sym_6589, j, z⟩
    obtain ⟨i, j, h⟩ := s.aux_sym_8187
    exact h (by rw [← div_div_div_cancel_right₀ (s.ne 0), hk, hk, ← map_div₀, Derivation.map_algebraMap])
  have hk : ∀ i l, ∃ c : K, v (u i) = v (u l) → v (aux_sym_165 D (u i / u l) - algebraMap K F c) < 1 := fun i l => by
    by_cases a : v (u i) = v (u l)
    · have b : v (u i / u l) = 1 := by rw [map_div₀, a, div_self (aux_lt_lem_1207 v (s.ne l)).ne']
      exact (AuxNs1900.IntermediateFieldValuationNs20.aux_decl_831 hC aux_sym_6589 (div_ne_zero (s.ne 0) (s.ne j))
        (by rwa [map_div₀, div_lt_one₀ (aux_lt_lem_1207 v (s.ne j))]) (y := aux_sym_165 D (u i / u l))
        (by rw [aux_sym_165, map_div₀, b, div_one]; exact hD.reg v aux_sym_6589 _ b.le)).imp fun _ z _ => z
    · exact ⟨0, fun z => (a z).elim⟩
  choose k hk using hk
  have aux_sym_6313 : ∀ σ : Equiv.Perm (Fin 4), auxDef_14074 K (u ∘ σ) fun _ e => e = 0 ∨ 7 ≤ e := fun σ w a b i => by
    rw [aux_eq_lem_13434]; exact f w a b _
  choose T₀ aux_sym_3610 hT using fun σ : Equiv.Perm (Fin 4) => aux_sym_2814 hE K F D _ (s.aux_decl_290 σ) hC (aux_sym_6313 σ) (k (σ 2) (σ 3))
  obtain ⟨B, T, aux_sym_10569, h_step_8711, aux_sym_8407, aux_sym_6691, t1, t2⟩ : ∃ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite ∧
      (∀ δ q, (T δ q).Finite) ∧ (∀ σ : Equiv.Perm (Fin 4), aux_sym_3174 D (u ∘ σ) ⊆ B) ∧ (∀ m, aux_sym_10006 ((k 1 3)⁻¹ • D) (aux_sym_130 m u) ∈ B) ∧
      (∀ δ q, aux_sym_3795 D u (k 1 3) (k 2 3) δ ⊆ T δ q) ∧ ∀ (σ : Equiv.Perm (Fin 4)) δ q, finsetDef_285 D δ q (u ∘ σ) ⊆ T δ q ∧
        finsetDef_2 D δ (u ∘ σ) ⊆ T δ q ∧ T₀ σ ⊆ T δ q :=
    ⟨(⋃ σ : Equiv.Perm (Fin 4), aux_sym_3174 D (u ∘ σ)) ∪ Set.range fun m => aux_sym_10006 ((k 1 3)⁻¹ • D) (aux_sym_130 m u),
      fun δ q => aux_sym_3795 D u (k 1 3) (k 2 3) δ ∪ ⋃ σ : Equiv.Perm (Fin 4), finsetDef_285 D δ q (u ∘ σ) ∪ (finsetDef_2 D δ (u ∘ σ) ∪ T₀ σ),
      (Set.finite_iUnion fun _ => aux_lem_9990).union (Set.finite_range _), fun δ _ => (aux_lem_29086 _ _ δ).union
        (Set.finite_iUnion fun σ => (of_list_lem_46 _ _).union ((of_list_lem_46 _ _).union (aux_sym_3610 σ))),
      fun σ _ h => Or.inl (Set.mem_iUnion.2 ⟨σ, h⟩), fun m => Or.inr ⟨m, rfl⟩, fun _ _ _ h => Or.inl h,
      fun σ _ _ => ⟨fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inl h⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inl h)⟩),
        fun _ h => Or.inr (Set.mem_iUnion.2 ⟨σ, Or.inr (Or.inr h)⟩)⟩⟩
  obtain ⟨C, ⟨l, hl⟩, aux_sym_4091⟩ := hA B T aux_sym_10569 h_step_8711
  have aux_sym_3389 : ∀ σ : Equiv.Perm (Fin 4), aux_sym_6426.aux_sym_363 (u ∘ σ) ⊆ B := fun σ _ h => aux_sym_8407 σ (Or.inl h)
  have ub : ∀ i, u i ∈ B := fun i => aux_sym_3389 1 (Or.inl ⟨i, rfl⟩)
  obtain ⟨x0, d0, v', e', hv'⟩ := aux_sym_4091 v aux_sym_6589 (by_contra fun c => hj.not_ge ((aux_lem_31275 aux_sym_6589 (s.ne j) (s.ne 0)).2 (by
    rw [not_not.1 fun z => c ⟨_, ub 0, z⟩, not_not.1 fun z => c ⟨_, ub j, z⟩])))
  have e : v.IsEquiv v' := Valuation.isEquiv_iff_val_le_one.2 (e' _)
  have v0 : v' (u 0) < aux_sym_4 v' u := (aux_sym_896 _ _ _).lt_of_ne fun z => hj.not_ge (of_valuation_lem_9.1 (aux_eq_lem_6967 e.symm z) j)
  have hk' : ∀ i l, v' (u i) = v' (u l) → v' (aux_sym_165 D (u i / u l) - algebraMap K F (k i l)) < 1 := fun i l a =>
    e.lt_one_iff_lt_one.1 (hk i l (le_antisymm ((e _ _).2 a.le) ((e _ _).2 a.ge)))
  have key : ∀ x d w, valuationDef_6 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d w → ∀ i, aux_sym_61 w u i = 0 ∨ aux_sym_61 w u i = 8 := by
    by_cases z : auxDef_5698 D (C.S C.root).aux_sym_6643 u
    · obtain ⟨i, hi⟩ := z
      obtain ⟨σ, h_step_6593, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧
          aux_sym_6426.aux_sym_6 D (C.S C.root).aux_sym_6643 (u ∘ σ) < aux_sym_6426.aux_sym_2 D (C.S C.root).aux_sym_6643 (u ∘ σ) :=
        ⟨Equiv.swap 1 i.succ, Equiv.swap_apply_of_ne_of_ne (by decide) i.succ_ne_zero.symm, hi.trans_eq (eq_of_valuation_lem_306 _ _ _).symm⟩
      obtain ⟨L, Θ, h⟩ := hR K F D _ (s.aux_decl_290 σ) (aux_sym_6313 σ) B (aux_sym_3389 σ) (C.mono fun δ q => (t2 σ δ q).1) C.root hσ
      replace h : ∀ y, auxDef_8484 (u ∘ σ) (C.S y) L Θ ∧ aux_decl_789 (u ∘ σ) (C.S y) L Θ := h
      have := (hT σ B T C L Θ (aux_sym_8407 σ) (fun δ q => (t2 σ δ q).2) h
        ⟨x0, d0, v', hv', by rwa [aux_sym_9759, Function.comp_apply, h_step_6593], hk' _ _⟩).resolve_right fun c =>
          hY K F D _ (s.aux_decl_290 σ) (aux_sym_6313 σ) B (aux_sym_8407 σ) (C.mono fun δ q => (t2 σ δ q).2.1) L Θ fun x => ⟨(h x).1, c x⟩
      intro x d w hw i
      simpa only [aux_eq_lem_13434, Equiv.apply_symm_apply] using this x d w hw (σ.symm i)
    · have C1 : ∀ δ q, finsetDef_285 D δ q u ⊆ T δ q := fun δ q => (t2 1 δ q).1
      have bu : aux_sym_6426.aux_sym_363 u ⊆ B := aux_sym_3389 1
      obtain ⟨aux_sym_6833, L, h_step_43083, h_step_41564, hL⟩ := aux_sym_2279 hG hQ K F D u s f B bu (C.mono C1) ⟨C.root, z⟩
      obtain ⟨x, mv⟩ := (C.mono C1).aux_sym_8187 s bu
      obtain ⟨E, θ, η, t, h⟩ := aux_lem_29504 s f (fun m => ⟨ub m, aux_sym_6691 m⟩) t1 hl ⟨⟨x, (C.aux_decl_308 s bu x).some⟩, mv⟩
        (fun e m a i => aux_sym_6833 e.1 e.2 m i a) h_step_43083 h_step_41564 hL (e0 := ⟨x0, d0⟩) hv' v0 (hk' 1 3) (hk' 2 3)
      exact fun x d w hw => h.aux_sym_2761 (e := ⟨x, d⟩) hw
  rintro w hw ⟨t, ht⟩ i
  by_cases c : ∃ g ∈ B, aux_sym_9748 (w g) ≠ 0
  · obtain ⟨x, d, w', a, b⟩ := aux_sym_4091 w hw c
    obtain ⟨t', ht'⟩ := b.2.1
    rw [aux_eq_lem_10832 s.ne hw b.1 (Valuation.isEquiv_iff_val_le_one.2 (a _)) ht ht']
    exact key x d w' b i
  · obtain ⟨n, hn⟩ := eq_of_valuation_lem_271 w u
    left
    rw [aux_sym_61, ← hn, not_not.1 fun z => c ⟨_, ub i, z⟩, not_not.1 fun z => c ⟨_, ub n, z⟩, sub_self]

end aux_sym_5167.AuxNs1603
