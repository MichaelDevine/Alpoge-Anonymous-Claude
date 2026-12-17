import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly59
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe2
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleLe3

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs2488
open MvPolynomial IntermediateField AuxNs5946 Set
open aux_sym_9017.AuxStruct27 (AuxNs200 aux_decl_252)
open aux_sym_9017.AuxNs6759 (mvpolyIdealRingHomDef_36 eval_iff_of_mvpoly_lem aux_lem_7972 aux_le_lem_2264 aux_subset_lem_95 aux_sym_3433 i_union_le_lem_5)
variable {k : Type} [Field k] {N : ℕ}

theorem aux_sym_5807 {K : Type} [Field K] [Algebra k K] {δ δ' : ℕ} (h : δ ≤ δ') (c : AuxNs345 δ k K) : AuxNs345 δ' k K := by
  obtain ⟨n, z, D, m, g, h1, h2, h3, h4, h5⟩ := c
  exact ⟨n, z, D, m, g, h1, h2, h3, h4.trans h, h5⟩

theorem aux_sym_287 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} {L : Type} [Field L] [Algebra k L] {ξ : Fin N → L} {a : Fin δ → MvPolynomial (Fin N) k}
    {b : MvPolynomial (Fin N) k} {W : IntermediateField k L} (h1 : ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) (h2 : ∀ i, (a i).totalDegree ≤ δ')
    (h3 : b.totalDegree ≤ δ') (h4 : W = adjoin k (range fun i => aeval ξ (a i) / aeval ξ b)) (h5 : W ≠ ⊥) (aux_sym_10106 : AuxNs345 δ' k W) : AuxNs4911 δ' X := by
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3, h4.trans (le_antisymm ?_ ?_), h5, aux_sym_10106⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using h2 _
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem aux_sym_94 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : AuxNs4911 δ X) : AuxNs4911 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, aux_sym_10106⟩ := c
  exact aux_sym_287 h h1 (fun i => (h2 i).trans h) (h3.trans h) h4 h5 (aux_sym_5807 h aux_sym_10106)

theorem aux_sym_294 {σ : ℕ} {s : ℕ → ℕ} (s0 : ∀ δ, δ ≤ s δ) {D : ℕ → Set (Fin N → k) → Prop} {K : Set k}
    (st : ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), AuxNs200 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ s δ ∧ ⋃₀ 𝒵 = X ∧
      ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s δ ∧ AuxNs200 e Z ∧ (D e Z → AuxNs397 (s δ) K Z)) (n : ℕ) :
    ∀ δ, σ ≤ δ → ∀ X : Set (Fin N → k), AuxNs200 δ X → (∀ Z, auxDef_7465 X Z → (N : ℕ∞) < (mvpolyIdealRingHomDef_36 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ ((s^[n] δ + 1) ^ n : ℕ) ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧
        ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ s^[n] δ ∧ AuxNs200 e Z ∧ ¬ D e Z := by
  induction n with
  | zero =>
    intro δ l X c h
    obtain ⟨𝒵, -, h2, h3⟩ := st δ l X c
    refine ⟨∅, by simp, fun x hx => ?_, fun Z aux_sym_5944 => aux_sym_5944.elim⟩
    obtain ⟨Z, aux_sym_5944, -⟩ := h2.ge hx.1
    refine ((h Z (h3 Z aux_sym_5944).1).not_ge ?_).elim
    simpa using aux_le_lem_2264 (h3 Z aux_sym_5944).1
  | succ n ih =>
    intro δ l X c h
    have h₃ := ih (s δ) (l.trans (s0 δ))
    have le : s δ ≤ s^[n] (s δ) := Function.id_le_iterate_of_id_le s0 n (s δ)
    rw [Function.iterate_succ_apply]
    generalize s^[n] (s δ) = M at h₃ le ⊢
    obtain ⟨𝒵, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := st δ l X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ ((M + 1) ^ n : ℕ) ∧ aux_decl_252 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, auxDef_7465 X Y ∧ ∃ e, σ ≤ e ∧ e ≤ M ∧ AuxNs200 e Y ∧ ¬ D e Y := fun Z aux_sym_5944 => by
      obtain ⟨iZ, e, e1, e2, aux_sym_6010, t⟩ := aux_sym_2634 Z aux_sym_5944
      by_cases q : D e Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, aux_sym_838⟩ := t q
        obtain ⟨𝒴, aux_sym_2778, y2, h_step_28263⟩ := h₃ {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := aux_sym_6010
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1, fun A hA => (hT A hA).trans e2⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := aux_lem_7972 iZ
            have := aux_lem_7972 iY
            have lt : mvpolyIdealRingHomDef_36 Z < mvpolyIdealRingHomDef_36 Y := ⟨fun A hA => eval_iff_of_mvpoly_lem.2 fun y hy => eval_iff_of_mvpoly_lem.1 hA y (aux_subset_lem_95 iY hy).1,
              fun le => p2 (eval_iff_of_mvpoly_lem.1 (le (eval_iff_of_mvpoly_lem.2 fun y hy => (aux_subset_lem_95 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, aux_sym_2778, fun y hy => y2 ⟨⟨hy.1, aux_sym_838 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, aux_sym_7719, aux_sym_2906, aux_sym_4386⟩ := h_step_28263 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he, aux_sym_7719, aux_sym_2906, aux_sym_4386⟩
        obtain ⟨T, -, hT⟩ := aux_sym_2906
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨aux_subset_lem_95 iZ (aux_subset_lem_95 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 (Nat.one_le_pow _ _ M.succ_pos), fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, e, e1, e2.trans le, aux_sym_6010, q⟩
    choose! f f1 f2 aux_sym_2616 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (i_union_le_lem_5 (finite_of_encard_le_coe aux_sym_7014) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' aux_sym_7014 le_rfl).trans ?_
      rw [← Nat.cast_mul, pow_succ']
      exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (le.trans M.le_succ))
    · obtain ⟨Z, aux_sym_5944, aux_sym_6084⟩ := aux_sym_619.ge hx.1
      obtain ⟨Y, hY, aux_sym_9477⟩ := f2 Z aux_sym_5944 ⟨aux_sym_6084, hx.2⟩
      exact ⟨Y, mem_biUnion aux_sym_5944 hY, aux_sym_9477⟩
    · obtain ⟨Z, aux_sym_5944, hY⟩ := mem_iUnion₂.1 hY
      exact aux_sym_2616 Z aux_sym_5944 Y hY

theorem aux_sym_6917 {s : ℕ → ℕ} (c : Computable s) : Computable fun σ => s^[σ + 1] σ :=
  (Computable.nat_rec (h := fun (_ : ℕ) (p : ℕ × ℕ) => s p.2) Computable.succ Computable.id
    (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun σ => by
    have : ∀ n : ℕ, Nat.rec (motive := fun _ => ℕ) σ (fun _ ih => s ih) n = s^[n] σ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg s ih).trans (Function.iterate_succ_apply' s n σ).symm
    exact this (σ + 1)

theorem aux_lem_30253 (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) (cmp : AuxNs2186.auxDef_10406) (aux_sym_3790 : auxDef_122) {μ : ℕ → ℕ} (aux_sym_1713 : Computable μ) : intermediateFieldDef_9 fun σ B K X =>
    ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ ∃ e, σ ≤ e ∧ e ≤ B ∧ AuxNs200 e Z ∧ ¬ AuxNs4911 (μ e) Z := by
  obtain ⟨c, cc, hc⟩ := cmp
  obtain ⟨G, cG, hG⟩ := aux_sym_3790
  have c1 : Computable fun δ => δ + c δ := ((aux_sym_3549 id c).2 Computable.id cc).1
  have c2 : Computable fun δ => δ + c δ + μ (δ + c δ) := ((aux_sym_3549 _ fun δ => μ (δ + c δ)).2 c1 (aux_sym_1713.comp c1)).1
  have aux_sym_10146 : Computable fun δ => δ + c δ + G (δ + c δ + μ (δ + c δ)) := ((aux_sym_3549 _ fun δ => G (δ + c δ + μ (δ + c δ))).2 c1 (cG.comp c2)).1
  obtain ⟨s, cs, hs⟩ : ∃ s : ℕ → ℕ, Computable s ∧ ∀ δ, s δ = δ + c δ + G (δ + c δ + μ (δ + c δ)) := ⟨_, aux_sym_10146, fun _ => rfl⟩
  refine ⟨fun σ => (s^[σ + 1] σ + 1) ^ (σ + 1), ((aux_sym_3549 (fun σ => s^[σ + 1] σ + 1) fun σ => σ + 1).2 (Computable.succ.comp (aux_sym_6917 cs)) Computable.succ).2.2.1,
    fun k _ _ _ σ N l t ht K hK X aux_sym_8599 => ?_⟩
  obtain ⟨𝒵, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_294 (σ := σ) (s := s) (fun δ => by rw [hs]; omega) (D := fun e Z => AuxNs4911 (μ e) Z) (K := (K : Set k)) (fun δ d Y aux_sym_2906 => by
    obtain ⟨𝒴, aux_sym_2778, y2, h_step_28263⟩ := hc δ k N (l.trans d) Y aux_sym_2906
    refine ⟨𝒴, aux_sym_2778.trans (Nat.cast_le.2 (by rw [hs]; omega)), y2, fun Z m => ⟨(h_step_28263 Z m).1, δ + c δ, by omega, by rw [hs]; omega,
      aux_sym_3433 (by omega) (h_step_28263 Z m).2, fun q => ?_⟩⟩
    obtain ⟨P, p, r⟩ := hG k (δ + c δ + μ (δ + c δ)) N (by omega) t ht K (hK.trans (Nat.cast_le.2 (by omega))) Z
      (aux_sym_3433 (by omega) (h_step_28263 Z m).2) (aux_sym_94 (by omega) q)
    exact ⟨P, p.trans (by rw [hs]; omega), r⟩) (σ + 1) σ le_rfl X aux_sym_8599 fun Z _ => (Nat.cast_lt.2 (Nat.lt_succ_of_le l)).trans_le le_add_self
  refine ⟨𝒵, aux_sym_7014, aux_sym_619, fun Z m => ⟨(aux_sym_2634 Z m).1, ?_⟩⟩
  obtain ⟨e, e1, e2, aux_sym_7858⟩ := (aux_sym_2634 Z m).2
  exact ⟨e, e1, (e2.trans (Nat.le_succ _)).trans (Nat.le_self_pow σ.succ_ne_zero _), aux_sym_7858⟩

theorem aux_sym_5928 (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) : AuxNs2186.auxDef_10081 := by
  intro cmp aux_sym_3790
  refine ⟨fun μ aux_sym_1713 => ?_, ?_⟩
  · obtain ⟨G, cG, h⟩ := aux_lem_30253 aux_sym_3549 cmp aux_sym_3790 aux_sym_1713
    refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X aux_sym_8599 => ?_⟩
    obtain ⟨𝒵, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := h k σ N l t ht K hK X aux_sym_8599
    exact ⟨𝒵, aux_sym_7014, aux_sym_619, fun Z m => ⟨(aux_sym_2634 Z m).1, (aux_sym_2634 Z m).2.imp fun _ q => q.2⟩⟩
  obtain ⟨G, cG, h⟩ := aux_lem_30253 aux_sym_3549 cmp aux_sym_3790 Computable.id
  refine ⟨G, cG, fun k _ _ _ σ N l t ht K hK X aux_sym_8599 hg => ?_⟩
  obtain ⟨𝒵, hc, hu, hz⟩ := h k σ N l t ht K hK X aux_sym_8599
  refine (aux_sym_9017.AuxNs2170.aux_sym_4293 𝒵 _ hu fun Z aux_sym_5944 => ?_).trans hc
  obtain ⟨iZ, e, e1, -, -, hd⟩ := hz Z aux_sym_5944
  obtain ⟨L, _, _, ξ, hξ⟩ := aux_sym_9017.AuxNs2170.gen Z iZ.2.1 iZ.2.2
  have hb : adjoin k (range ξ) = ⊥ := by
    by_contra hb
    refine hd (aux_sym_287 (δ' := e) (l.trans e1) (a := MvPolynomial.X) (b := 1) hξ (fun i => ?_) ?_ ?_ hb
      (aux_sym_5807 e1 (hg L ξ fun P hP => (hξ P).2 fun x hx => hP x (aux_subset_lem_95 iZ hx))))
    · rw [totalDegree_X]
      exact i.pos.trans_le (l.trans e1)
    · rw [totalDegree_one]
      exact Nat.zero_le _
    · simp only [aeval_X, map_one, div_one]
  intro x hx y hy
  funext i
  have hi : ξ i ∈ (⊥ : IntermediateField k L) := hb ▸ subset_adjoin k _ (mem_range_self i)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hi
  have h0 := (hξ (MvPolynomial.X i - C c)).1 (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  have h1 := h0 x hx
  have h2 := h0 y hy
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at h1 h2
  rw [h1, h2]

end AuxNs2186.AuxNs2488
