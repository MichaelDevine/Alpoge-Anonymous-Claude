import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix69
import Proofs.Matrix.MatrixSubgroupComplex13

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Z.AuxNs34
open Matrix MvPolynomial Filter Topology aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.aux_sym_2902
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138 aux_sym_4014)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open aux_sym_6671.aux_sym_10665 (auxDef_10560)
variable {M : ℕ} {D : AuxStruct54} (C : D.AuxNs171) (c₁ : Fin (C.r 3)) (T : Finset (Fin (C.r 3))) (c₀ : Fin (C.r M))

theorem complex_eq_lem_146 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) : O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm
    (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O c))))
theorem aux_lem_12891 (O : ValuationSubring ℂ) {κ : Type} [Finite κ] {u : κ → ℂ} (h : u ≠ 0) : ∃ a, u a ≠ 0 ∧ ∀ i, u i / u a ∈ O := by
  obtain ⟨b, aux_sym_3389⟩ := Function.ne_iff.1 h
  haveI : Nonempty κ := ⟨b⟩
  obtain ⟨a, e⟩ := Finite.exists_max fun i => O.valuation (u i)
  have p := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 aux_sym_3389)).trans_le (e b)
  exact ⟨a, O.valuation.ne_zero_iff.1 p.ne', fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact (div_le_one₀ p).2 (e i))⟩

def aux_sym_8258 : Set (Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ) := {e | ∃ x ∈ D.X, ∃ γ : Fin 2 → aux_sym_5527 D.n,
  γ 1 * (γ 0)⁻¹ ∉ D.aux_sym_5807 M ∧ C.θ 3 x c₁ ≠ 0 ∧ (fun i => e (.inl (some i))) = aux_sym_138 (C.θ 3) c₁ x ∧
  e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, γ s ∈ D.aux_sym_5807 3 ∧ C.θ M (aux_sym_47 (γ s) x) c₀ ≠ 0 ∧
    (fun i => e (.inr (s, i))) = aux_sym_138 (C.θ M) c₀ (aux_sym_47 (γ s) x)}
variable {C c₁ T c₀} (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M)
include M0 aux_sym_7414
theorem aux_ne_zero_lem_412 {e} (h : e ∈ aux_sym_8258 C c₁ T c₀) : ∃ b, e (.inr (1, b)) - e (.inr (0, b)) ≠ 0 := by
  obtain ⟨x, m, γ, n, -, -, -, a⟩ := h
  by_contra! k
  obtain ⟨β, b, e⟩ := ((C.base M M0 aux_sym_7414).1.sep _ (aux_sym_3705 (a 0).1 m) _ (aux_sym_3705 (a 1).1 m)).1 (aux_sym_4935 (a 0).2.1 (a 1).2.1 fun b =>
    (congrFun (a 1).2.2 b).symm.trans ((sub_eq_zero.1 (k b)).trans (congrFun (a 0).2.2 b)))
  have := congrArg Subtype.val (aux_sym_10665.P.aux_decl_202 aux_lem_8125 dvd_rfl m ⟨(γ 1)⁻¹ * (β * γ 0), mul_mem (inv_mem (a 1).1)
    (mul_mem (aux_sym_10111 aux_sym_7414 b) (a 0).1)⟩ (by rw [aux_sym_10665.P.aux_sym_10662, aux_sym_10665.P.aux_sym_10662, ← e, aux_sym_3653]))
  rw [inv_mul_eq_one.1 this, mul_inv_cancel_right] at n
  exact n b
theorem mem_of_ring_hom_complex_lem_7 (σ : ℂ ≃+* ℂ) (h : ∀ a ∈ aux_sym_4014, σ a = a) : ∀ e ∈ aux_sym_8258 C c₁ T c₀, (fun j => σ (e j)) ∈ aux_sym_8258 C c₁ T c₀ := by
  rintro e ⟨x, m, γ, n, n1, e1, e2, a⟩
  have ex := C.ex M σ M0 aux_sym_7414 (h _ (aux_mem_lem_1129 C M0 aux_sym_7414))
  obtain ⟨x', u, aux_sym_5336, aux_sym_5555⟩ := ex.1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl (h _ (aux_mem_lem_1129 C three_pos dvd_rfl))).2 _ _ _ aux_sym_5336 (C.wf _ _ _ _ aux_sym_5336).2.2.1
  have k : ∀ s, ∃ β ∈ D.aux_sym_5807 3, aux_sym_2711 M (γ s).1 β.1 ∧ aux_sym_9078.F.AuxNs39 D.X (C.θ M) σ (aux_sym_47 (γ s) x) (aux_sym_47 β x') := fun s => by
    obtain ⟨z, v, l1, aux_sym_1247⟩ := ex.1 _ (aux_sym_3705 (a s).1 m)
    obtain ⟨β, b, rfl, l⟩ := (auxDef_13783 C).aux_sym_192 aux_sym_5336 (a s).1 l1
    have := aux_lem_30736 (aux_lem_4726 (aux_sym_6724 aux_sym_1247 aux_sym_6933)) (aux_lem_30736 (l M M0) (aux_sym_6724 aux_sym_6933 aux_sym_5555))
    rw [one_mul, mul_one] at this
    exact ⟨β, b, this, ex.2 _ _ _ l1 aux_sym_1247⟩
  choose β aux_sym_8407 aux_sym_6691 aux_sym_5404 using k
  exact ⟨x', j.2.1, β, fun w => n ((aux_iff_lem_611 (a 1).1 (a 0).1).2 (aux_lem_30736 (aux_sym_6691 1) (aux_lem_30736 ((aux_iff_lem_611 (aux_sym_8407 1) (aux_sym_8407 0)).1 w)
    (aux_lem_4726 (aux_sym_6691 0))))), (of_complex_lem_913 j _).2 n1, _root_.funext fun i => (congrArg σ (congrFun e1 i)).trans (eq_of_complex_lem_246 j _ i),
    by rw [← map_prod σ, ← map_mul, e2, map_one], fun s => ⟨aux_sym_8407 s, (of_complex_lem_913 (aux_sym_5404 s) _).2 (a s).2.1,
      _root_.funext fun i => (congrArg σ (congrFun (a s).2.2 i)).trans (eq_of_complex_lem_246 (aux_sym_5404 s) _ i)⟩⟩
theorem aux_lem_19052 (c : AuxStruct68 D) (hT : T ∈ C.𝒯 3) : IsClosed (aux_sym_8258 C c₁ T c₀) := by
  refine isClosed_iff_ultrafilter.2 fun z 𝒰 le hE => ?_
  obtain ⟨p, hp⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun (e : Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ)
    (p : aux_sym_3583 D.n ℝ × (Fin 2 → aux_sym_5527 D.n)) => p.1 ∈ D.X ∧
    p.2 1 * (p.2 0)⁻¹ ∉ D.aux_sym_5807 M ∧ C.θ 3 p.1 c₁ ≠ 0 ∧ (fun i => e (Sum.inl (some i))) = aux_sym_138 (C.θ 3) c₁ p.1 ∧
    e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, p.2 s ∈ D.aux_sym_5807 3 ∧ C.θ M (aux_sym_47 (p.2 s) p.1) c₀ ≠ 0 ∧
      (fun i => e (.inr (s, i))) = aux_sym_138 (C.θ M) c₀ (aux_sym_47 (p.2 s) p.1))
    (Eventually.mono (f := 𝒰.toFilter) (p := fun e => e ∈ aux_sym_8258 C c₁ T c₀) hE fun e he => by
      obtain ⟨x, m, γ, a⟩ := he
      exact ⟨(x, γ), m, a⟩)
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((t _).mul (tendsto_finset_prod T fun i _ => t _)) tendsto_const_nhds (hp.mono fun _ a => a.2.2.2.2.1)
  obtain ⟨g, y, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := tendsto_eventually_ne_zero_of_finset_lem c (aux_sym_5404 C) three_pos 𝒰 (z := fun e => (p e).1) (hp.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl (some i))).congr' (hp.mono fun _ a => a.2.2.2.1)) hT (right_ne_zero_of_mul_eq_one e2)
  choose β aux_sym_8407 aux_sym_6691 using fun s => aux_sym_205 M0 𝒰 (g := fun e => (p e).2 s * (g e)⁻¹)
    ((hp.and y2).mono fun _ a => mul_mem (a.1.2.2.2.2.2 s).1 (inv_mem a.2))
  refine ⟨y, aux_sym_2778, β, fun w => ?_, aux_sym_9215, h_step_20990.symm, e2, fun s => ⟨aux_sym_8407 s, (ne_zero_of_tendsto_eventually_lem c (C.base M M0 aux_sym_7414).1 (aux_sym_3705 (aux_sym_8407 s) aux_sym_2778)
    (tendsto_nhds_of_filter_lem_5 (aux_sym_8407 s) h_step_28263) (x := fun e => aux_sym_47 ((p e).2 s) (p e).1) ((hp.and (aux_sym_6691 s)).mono fun e a => ⟨(a.1.2.2.2.2.2 s).2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr (s, i))).congr' (hp.mono fun _ a => (a.2.2.2.2.2 s).2.2))).imp_right Eq.symm⟩⟩
  · obtain ⟨e, a, a0, a1⟩ := (hp.and ((aux_sym_6691 0).and (aux_sym_6691 1))).exists
    refine a.2.1 ?_
    convert mul_mem (mul_mem (inv_mem a1) w) a0 using 1
    group
  · have := aux_lem_1605 (C.base M M0 aux_sym_7414).1 a.2 (aux_sym_3705 (a.1.2.2.2.2.2 s).1 a.1.1)
    rwa [← aux_sym_10665.P.aux_sym_10662, show β s * ((p e).2 s * (g e)⁻¹)⁻¹ * (p e).2 s = β s * g e by group, aux_sym_10665.P.aux_sym_10662] at this
theorem eval_ne_zero_lem_24 (cn : auxDef_10560) (c : AuxStruct68 D) : ∀ e ∈ aux_sym_8258 C c₁ T c₀, ∃ h, eval e h ≠ 0 ∧
    ∀ z, aux_sym_1100 (aux_sym_8258 C c₁ T c₀) z → eval z h ≠ 0 → z ∈ aux_sym_8258 C c₁ T c₀ := fun e he => by
  have B := (C.base M M0 aux_sym_7414).1
  obtain ⟨b, hb⟩ := aux_ne_zero_lem_412 M0 aux_sym_7414 he
  obtain ⟨x, m, γ, -, -, -, -, a⟩ := he
  choose S s1 s2 using fun s => B.model.aux_sym_4076 _ (aux_sym_3705 (a s).1 m)
  refine ⟨(∏ s, ∏ i ∈ S s, MvPolynomial.X (.inr (s, i))) * (MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))),
    ?_, fun z hz h => ?_⟩
  · simp only [map_mul, map_prod, map_sub, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i w =>
      (congrFun (a s).2.2 i).trans_ne (div_ne_zero (Finset.prod_ne_zero_iff.1 (s2 s) i w) (a s).2.1)) hb
  simp only [map_mul, map_prod, map_sub, eval_X] at h
  have o : z (.inl (some c₁)) = 1 := by
    simpa only [eval_X, map_one] using hz.eq (MvPolynomial.X (.inl (some c₁))) 1 fun e ⟨x, _, _, _, n, w, _⟩ => by
      rw [eval_X, map_one]; exact (congrFun w c₁).trans (div_self n)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := by
    simpa only [map_mul, map_prod, eval_X, map_one] using hz.eq (MvPolynomial.X (.inl none) *
      ∏ i ∈ T, MvPolynomial.X (.inl (some i))) 1 fun e ⟨x, _, _, _, _, _, w, _⟩ => by
        simpa only [map_mul, map_prod, eval_X, map_one] using w
  have k : ∀ s, ∃ y ∈ D.X, C.θ M y c₀ ≠ 0 ∧ (fun i => z (.inr (s, i))) = aux_sym_138 (C.θ M) c₀ y ∧
      (fun i => z (.inl (some i))) = aux_sym_138 (C.θ 3) c₁ y := fun s => by
    obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := aux_lem_18162 B (hz.map (fun i => .inr (s, i)) fun e ⟨x, m, γ, _, _, _, _, a⟩ =>
      ⟨_, aux_sym_3705 (a s).1 m, (a s).2⟩) ⟨_, s1 s, Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) s (Finset.mem_univ _)⟩
    exact ⟨y, aux_sym_2778, y2, h_step_28263, (eq_of_complex_lem_720 cn c aux_lem_20394 (fun γ g => ⟨γ, aux_sym_10111 aux_sym_7414 g, (one_mul _).trans (mul_one _).symm⟩) C M0 aux_sym_7414
      (hz.map (Sum.elim (fun i => .inr (s, i)) fun i => .inl (some i)) fun e ⟨x, m, γ, _, _, w, _, a⟩ =>
        ⟨_, aux_sym_3705 (a s).1 m, (a s).2.1, (a s).2.2, w.trans ((congrArg _ (aux_sym_1759 _)).trans
          (aux_lem_28525 (aux_lem_1605 (aux_sym_5404 C) (a s).1 m))).symm⟩) aux_sym_2778 y2 h_step_28263).trans (congrArg _ (aux_sym_1759 y))⟩
  choose y aux_sym_2778 y2 h_step_28263 aux_sym_9215 using k
  have n : ∀ s, C.θ 3 (y s) c₁ ≠ 0 := fun s => (div_ne_zero_iff.1 (((congrFun (aux_sym_9215 s) c₁).symm.trans o).trans_ne one_ne_zero)).1
  choose β aux_sym_8407 aux_sym_6691 using fun s => ((aux_sym_5404 C).sep _ (aux_sym_2778 0) _ (aux_sym_2778 s)).1 (aux_sym_4935 (n 0) (n s) (congrFun ((aux_sym_9215 s).symm.trans (aux_sym_9215 0))))
  refine ⟨y 0, aux_sym_2778 0, β, fun w => right_ne_zero_of_mul h (sub_eq_zero.2 ?_), n 0, aux_sym_9215 0, e2, fun s =>
    ⟨aux_sym_8407 s, by rw [← aux_sym_6691]; exact ⟨y2 s, h_step_28263 s⟩⟩⟩
  have := aux_lem_28525 (c₀ := c₀) (aux_lem_1605 B w (aux_sym_3705 (aux_sym_8407 0) (aux_sym_2778 0)))
  rw [← aux_sym_10665.P.aux_sym_10662, inv_mul_cancel_right, ← aux_sym_6691, ← aux_sym_6691, ← h_step_28263, ← h_step_28263] at this
  exact congrFun this b
omit M0 aux_sym_7414

theorem aux_sym_2410 (cn : auxDef_10560) (ch : aux_sym_298.auxDef_11976) (aux_sym_9054 : auxDef_4243) (aux_sym_8639 : aux_sym_9257) : complexDef_82 := by
  intro D C M M0 aux_sym_7414
  obtain ⟨c, -⟩ := ch D
  choose N aux_sym_3759 hN using fun t : Fin (C.r 3) × C.𝒯 3 × Fin (C.r M) => aux_sym_8639 _ _ (aux_sym_8258 C t.1 t.2.1.1 t.2.2)
    (fun b => MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))) (mem_of_ring_hom_complex_lem_7 M0 aux_sym_7414) fun z hz => by
      simpa only [map_sub, aeval_X] using aux_ne_zero_lem_412 M0 aux_sym_7414 ((aux_sym_9054 _).2 _ (aux_lem_19052 M0 aux_sym_7414 c t.2.1.2) (eval_ne_zero_lem_24 M0 aux_sym_7414 cn c) hz)
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => aux_sym_3759 t, fun x m γ g O c₀ v nb n n' h => by_contra fun w => ?_⟩
  obtain ⟨c₁, aux_sym_5336, aux_sym_5555⟩ := aux_lem_12891 O ((aux_sym_5404 C).model.ne x m)
  obtain ⟨T, hT, aux_sym_3657⟩ : ∃ T ∈ C.𝒯 3, 1 ≤ O.valuation (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁) := by
    by_contra! k
    exact nb ⟨c₁, aux_sym_5555, aux_sym_5336, k⟩
  obtain ⟨b, hb⟩ := hN (c₁, ⟨T, hT⟩, c₀) O (complex_eq_lem_146 O (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) v)
    (Sum.elim (fun o => o.elim (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁)⁻¹ (aux_sym_138 (C.θ 3) c₁ x))
      fun p => aux_sym_138 (C.θ M) c₀ (![x, aux_sym_47 γ x] p.1) p.2)
    ⟨x, m, ![1, γ], fun a => w (by simpa using a), aux_sym_5336, rfl,
      inv_mul_cancel₀ (O.valuation.ne_zero_iff.1 (zero_lt_one.trans_le aux_sym_3657).ne'), Fin.forall_fin_two.2
        ⟨⟨one_mem _, (congrArg (C.θ M · c₀) (aux_sym_10665.P.aux_sym_324 x)).trans_ne n, 
          congrArg (aux_sym_138 (C.θ M) c₀) (aux_sym_10665.P.aux_sym_324 x).symm⟩, g, n', rfl⟩⟩ (by
      rintro ((_ | i) | ⟨s, i⟩)
      · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ aux_sym_3657))
      · exact aux_sym_5555 i
      · revert s
        exact Fin.forall_fin_two.2 ⟨(h i).1, Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm
          (add_mem ((O.valuation_le_one_iff _).1 (h i).2.le) (h i).1)⟩)
  rw [map_sub (aeval _), aeval_X, aeval_X] at hb
  exact (h b).2.ne hb

end aux_sym_6671.Z.AuxNs34
