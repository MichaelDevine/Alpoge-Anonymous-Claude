import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldDerivationAlgHom10
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom20
import Proofs.IntermediateField.IntermediateFieldDerivationPolyLe4
set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs5387.C
open IntermediateField Set Filter
open aux_sym_9017 (AuxStruct153 AuxNs15)
open AuxNs2186.W (aux_sym_9729 AuxStruct101 aux_sym_6463)
open aux_sym_10583 (Over)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
open AuxNs5267.Val (Top)
open AuxNs2186.AuxNs2661.W (aux_sym_4527 eq_of_finset_lem_409 of_finset_lem_39 aux_lem_5791)
open AuxNs2186.AuxNs6587.W (aux_sym_299)
open scoped Classical
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype σ] [DecidableEq σ] {h : σ → K} {D : σ → Derivation k K K}

theorem aux_sym_7565 (aux_sym_1979 : AuxNs2186.W.auxDef_1839) (aux_sym_4243 : AuxStruct153 h D) (T : Finset K) (t0 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ aux_sym_9729 k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := aux_sym_1979
  obtain ⟨y, θ, tb, e⟩ := aux_sym_168 aux_sym_4243
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (Fintype.card σ + Module.finrank (adjoin k (range y)) K + T.card)).and
    ((eventually_all_finset (insert θ T)).2 fun τ _ => aux_sym_3558 tb τ)).exists
  obtain ⟨Ξ, -, -, aux_sym_3836⟩ := hc s _ k K y θ T ⟨by omega, tb, e, by omega, by omega, t0, s2⟩
  obtain ⟨A, β, g, -, m, c⟩ := aux_sym_3836 O o
  exact ⟨A, β, _, m, AuxNs2186.AuxNs5879.W.aux_sym_1669 c (Fintype.equivFin σ)⟩

theorem ext (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (fg : AuxNs15 k K) (aux_sym_4243 : AuxStruct153 h D) {T : Set K} {A : Finset K} {β x : K} (c : aux_sym_9729 k T A β h)
    (hx : (∀ i a, AuxStruct101 k A a → AuxStruct101 k A (h i * D i a)) → ∀ i, ∃ (r : K) (e : ℕ), AuxStruct101 k A r ∧ h i * D i x = r * x ^ e) : aux_sym_9729 k T (insert x A) β h := by
  obtain ⟨D', f', de⟩ := c.aux_sym_1508
  obtain rfl : D = D' := (aux_sym_7649 k K fg σ h aux_sym_4243.tb).1.unique aux_sym_4243 f'
  have up : ∀ {O : ValuationSubring K}, (∀ b ∈ insert x A, b ∈ O) → ∀ b ∈ A, b ∈ O := fun m b a => m b (Finset.mem_insert_of_mem a)
  have aux_sym_442 : ∀ i, h i ∈ insert x A := fun i => Finset.mem_insert_of_mem (c.mem.2.2 i)
  refine ⟨⟨Finset.mem_insert_of_mem c.mem.1, c.mem.2.1, aux_sym_442⟩, fun O o m => c.unit O o (up m), D, aux_sym_4243, fun i => ⟨fun O o m => (de i).1 O o (up m),
    fun a ha => aux_sym_4050 k K fg σ h D aux_sym_4243 _ (aux_sym_299 aux_sym_4243.tb aux_sym_442) _ fun O pa => ?_⟩⟩
  have o : Over k O := pa.2.elim fun _ a => a.elim fun _ d => aux_lem_5791 d.1
  refine (aux_sym_5353 k K fg σ _ O (h i • D i) pa).1 (Algebra.adjoin k (insert x (aux_sym_4527 k A : Set K))) (fun b m => Algebra.subset_adjoin ((Finset.mem_insert.1 m).imp id of_finset_lem_39))
    (top_le_iff.1 ((eq_of_finset_lem_409 aux_sym_4243.tb c.mem.2.2).ge.trans (adjoin.mono _ _ _ fun a m => Algebra.subset_adjoin (.inr m)))) (aux_sym_472 _ o fun w m => ?_) a trivial (ha O o pa.1)
  rcases m with e | m
  · obtain ⟨r, n, p, q⟩ := hx (fun i => (de i).2) i
    rw [e, show (h i • D i) x = _ from q]
    exact ⟨pa.1 _ (Finset.mem_insert_self _ _), mul_mem (Algebra.subset_adjoin (.inr p)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) n)⟩
  · exact ⟨m O o (up pa.1), Algebra.subset_adjoin (.inr ((de i).2 w m))⟩
end

theorem aux_sym_6458 (aux_sym_1979 : AuxNs2186.W.auxDef_1839) (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_8515 : AuxNs2186.W.auxDef_4557) (aux_sym_6753 : aux_sym_9017.auxDef_11963) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (d2 : aux_sym_9017.ringHomAlgHomProdDef) : AuxNs2186.C.auxDef_11313 := by
  intro F K _ _ _ _ fg σ _ _ z D aux_sym_4243 ι κ _ _ Θ b f m m0 h_step_43669 H O o
  refine or_iff_not_imp_left.2 fun aux_sym_1319 => ?_
  obtain ⟨_, ⟨j₁, rfl⟩, n1⟩ := not_subset.1 aux_sym_1319
  have : Nonempty κ := ⟨j₁⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (f j)
  have v1 : 1 < O.valuation (f j) := (not_le.1 fun a => n1 ((O.valuation_le_one_iff _).1 a)).trans_le (hj j₁)
  have aux_sym_1305 : f j ≠ 0 := fun e => by simp [e] at v1
  suffices s : ∃ (ε l : K) (h : σ → K), aux_sym_7980 D h ≠ 0 ∧ Top O l ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ f j * Θ ^ m / (ε * (aux_sym_7980 D h / ∏ a, h a)) ^ m ∈ O by
    obtain ⟨ε, l, h, aux_sym_3336, t, e, g⟩ := s
    obtain ⟨B, hB⟩ := aux_mem_lem_2097 t (aux_sym_5035 aux_sym_3336)
    refine ⟨ε, l, h, B, aux_sym_3336, t.1, (O.valuation_le_one_iff _).1 t.2.1.le, e, hB, fun a ha => aux_sym_1167 aux_sym_1305 ?_ g⟩
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [O.valuation.map_one.trans_le v1.le, hj i]
  obtain ⟨_, -, tb, -⟩ := aux_sym_168 aux_sym_4243
  obtain ⟨a, ta⟩ := AuxNs5267.Val.aux_lem_187 tb o fun e => n1 (e.ge trivial)
  obtain ⟨O₁, le, ne, aux_sym_5862⟩ := ta.aux_decl_670
  have o₁ : Over F O₁ := fun c => le (o c)
  obtain ⟨y, -, aux_sym_2778⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨T, t0, t1, t2, aux_sym_9222⟩ : ∃ T : Finset K, 0 ∉ T ∧ y ∈ T ∧ f j ∈ T ∧ ∀ i, b i = 0 ∨ b i ∈ T :=
    ⟨(insert y (insert (f j) (finite_range b).toFinset)).erase 0, Finset.notMem_erase _ _, Finset.mem_erase.2 ⟨fun e => aux_sym_2778 (e ▸ O₁.zero_mem), Finset.mem_insert_self _ _⟩,
      Finset.mem_erase.2 ⟨aux_sym_1305, by simp⟩, fun i => or_iff_not_imp_left.2 fun n => Finset.mem_erase.2 ⟨n, by simp⟩⟩
  obtain ⟨A, β, h, aux_sym_7235, c⟩ := aux_sym_7565 aux_sym_1979 aux_sym_4243 T t0 o
  obtain ⟨D', f', -⟩ := c.aux_sym_1508
  have aux_sym_3336 := ((aux_sym_7649 F K fg σ h f'.tb).2 z D aux_sym_4243).1
  have C := aux_sym_8515 F K fg σ h D' f' T
  have P : ∀ A, aux_sym_9729 F (T : Set K) A β h → (f j)⁻¹ ∈ A → ∀ U, aux_sym_6463 F σ A U → f j * Θ ^ m / (aux_sym_7980 D h / ∏ a, h a) ^ m ∈ U ∧
      ((∀ i, b i ∈ U) → U.valuation β < 1 → U.valuation (f j * Θ ^ m / (aux_sym_7980 D h / ∏ a, h a) ^ m) < 1) := fun A c q U pa => by
    obtain ⟨w, i, d, -⟩ := pa.2
    have aux_sym_8177 := (d2 F K fg σ U w i d).1
    obtain ⟨h1, h2⟩ := H U aux_sym_8177 j ((aux_sym_7269 aux_sym_1305).1 (pa.1 _ q))
    rcases ((U.valuation_le_one_iff _).2 (pa.1 β c.mem.1)).eq_or_lt with e | l
    · exact ⟨flat aux_sym_3336 (prod_mem fun i _ => pa.1 _ (c.mem.2.2 i)) (((aux_sym_2234 F K fg σ z D aux_sym_4243 U h aux_sym_8177.2 (((C A β c).2 U pa).1 e)).2.1 _ _ _).1 (h2 fun i => (aux_sym_9222 i).elim
        (fun e => e ▸ U.zero_mem) fun t => (U.valuation_le_one_iff _).1 (c.unit U aux_sym_8177.2 pa.1 e _ (.inl t)).le)), fun _ l => (l.ne e).elim⟩
    · obtain ⟨π, un, p⟩ := aux_decl_50 fg aux_sym_4243 aux_sym_9394 aux_sym_7649 d2 f' d (((C A β c).2 U pa).2 l)
      exact ⟨aux_sym_23 un.1 (p m _ (h1 π un)), fun r _ => (p m _ (h2 r)).trans_lt (pow_lt_one₀ zero_le un.2.1 m0.ne')⟩
  have G : ∀ A, aux_sym_9729 F (T : Set K) A β h → (f j)⁻¹ ∈ A → AuxStruct101 F A (f j * Θ ^ m / (aux_sym_7980 D h / ∏ a, h a) ^ m) := fun A c q =>
    aux_sym_4050 F K fg σ z D aux_sym_4243 A (aux_sym_299 f'.tb c.mem.2.2) _ fun U pa => (P A c q U pa).1
  have c1 := ext aux_sym_4050 aux_sym_5353 aux_sym_7649 fg f' c (x := (f j)⁻¹) fun _ i => ⟨_, 1, (aux_sym_4527 F A).neg_mem ((C A β c).1 i _ t2), (aux_sym_3037 _ _ _).2⟩
  have m1 : ∀ x ∈ insert (f j)⁻¹ A, x ∈ O := Finset.forall_mem_insert _ _ _ |>.2 ⟨(aux_sym_7269 aux_sym_1305).2 v1.le, aux_sym_7235⟩
  have aux_sym_1323 := Finset.mem_insert_self (f j)⁻¹ A
  generalize insert (f j)⁻¹ A = A at c1 m1 aux_sym_1323
  by_cases r : ∀ i, b i ∈ O₁
  swap
  · obtain ⟨i, r⟩ := not_forall.1 r
    refine ⟨1, (b i)⁻¹, h, aux_sym_3336, aux_sym_5862 _ (inv_ne_zero fun e => r (e ▸ O₁.zero_mem)) ?_, .inr ⟨rfl, i, (inv_inv _).symm⟩, by rw [one_mul]; exact G A c1 aux_sym_1323 O o m1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun a => r ((O₁.valuation_le_one_iff _).1 a))
  have aux_sym_6713 := mul_ne_zero aux_sym_1305 (pow_ne_zero m h_step_43669)
  have l : O₁.valuation (f j * Θ ^ m / (aux_sym_7980 D h / ∏ a, h a) ^ m) < 1 := not_le.1 fun l => by
    have aux_sym_4746 := div_ne_zero aux_sym_6713 (pow_ne_zero m (div_ne_zero aux_sym_3336 (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => aux_sym_5035 aux_sym_3336 a)))
    have c2 := ext aux_sym_4050 aux_sym_5353 aux_sym_7649 fg f' c1 fun d i => ⟨_, 2, (aux_sym_4527 F A).neg_mem (d i _ (G A c1 aux_sym_1323)), (aux_sym_3037 _ _ _).1⟩
    have aux_sym_10146 : ∀ S : Finset K, ↑S ⊆ range b → aux_sym_9729 F (T : Set K) (S ∪ insert (f j * Θ ^ m / (aux_sym_7980 D h / ∏ a, h a) ^ m)⁻¹ A) β h := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact c2
      | insert x S _ ih =>
        intro s
        rw [Finset.coe_insert, insert_subset_iff] at s
        obtain ⟨⟨i, rfl⟩, s⟩ := s
        rw [Finset.insert_union]
        refine ext aux_sym_4050 aux_sym_5353 aux_sym_7649 fg f' (ih s) fun _ a => (aux_sym_9222 i).elim (fun e => ⟨0, 0, (aux_sym_4527 F _).zero_mem, by simp [e]⟩) fun t => ⟨_, 1, (C _ β (ih s)).1 a _ t, ?_⟩
        rw [pow_one, div_mul_cancel₀ _ (ne_of_mem_of_not_mem t t0)]
    have aux_sym_10046 := aux_sym_10146 _ (finite_range b).coe_toFinset.le
    have aux_sym_3185 := Finset.forall_mem_union.2 ⟨fun x (a : x ∈ (finite_range b).toFinset) => ((finite_range b).mem_toFinset.1 a).elim fun i e => e ▸ r i,
      (Finset.forall_mem_insert _ _ (· ∈ O₁)).2 ⟨(aux_sym_7269 aux_sym_4746).2 l, fun x a => le (m1 x a)⟩⟩
    have u := (aux_sym_7269 c.mem.2.1).1 (aux_sym_4050 F K fg σ z D aux_sym_4243 _ (aux_sym_299 f'.tb aux_sym_10046.mem.2.2) β⁻¹ (fun U pa => (aux_sym_7269 c.mem.2.1).2 (not_lt.1 fun v =>
      ((P _ aux_sym_10046 (Finset.mem_union_right _ (Finset.mem_insert_of_mem aux_sym_1323)) U pa).2 (fun i => pa.1 _ (Finset.mem_union_left _ ((finite_range b).mem_toFinset.2 ⟨i, rfl⟩))) v).not_ge
        ((aux_sym_7269 aux_sym_4746).1 (pa.1 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))))) O₁ o₁ aux_sym_3185)
    exact aux_sym_2778 ((O₁.valuation_le_one_iff _).1 (aux_sym_10046.unit O₁ o₁ aux_sym_3185 (((O₁.valuation_le_one_iff _).2 (aux_sym_3185 _ aux_sym_10046.mem.1)).antisymm u) y (.inl t1)).le)
  obtain ⟨ε, h, aux_sym_3336, t, e⟩ := aux_decl_754 fg aux_sym_4243 aux_sym_6753 o le aux_sym_5862 m0 aux_sym_6713 (fun aux_sym_8177 => (H O₁ aux_sym_8177 j ((aux_sym_7269 aux_sym_1305).1 (le (m1 _ aux_sym_1323)))).2 r) aux_sym_3336 l
  exact ⟨ε, ε, h, aux_sym_3336, t, .inl rfl, e⟩
end AuxNs2186.AuxNs5387.C
