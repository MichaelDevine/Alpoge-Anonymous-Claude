import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom20
import Proofs.IntermediateField.IntermediateFieldFinsetCardExists
import Proofs.IntermediateField.IntermediateFieldDerivationFilterEq
set_option autoImplicit false

namespace AuxNs2186.AuxNs4195.C
open aux_sym_9017 Set IntermediateField Filter
open AuxNs2186.AuxNs6587.W (aux_decl_399 aux_lem_28074)
open AuxNs2186.P (aux_sym_998 auxDef_250)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

theorem aux_sym_1979 (aux_sym_2072 : AuxNs2186.W.auxDef_1839) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_4243 : AuxStruct153 z D) (T : Finset K) (t0 : 0 ∉ T) : ∃ Ξ : Finset K, AuxNs2186.W.aux_sym_8690 k σ (T : Set K) Ξ := by
  classical
  obtain ⟨c, -, al⟩ := aux_sym_2072
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have f := of_derivation_lem_113 aux_sym_4243 e.symm
  obtain ⟨θ, top⟩ := aux_sym_168 f
  have aux_sym_3558 : ∀ τ, ∀ᶠ s in atTop, AuxNs2186.W.aux_sym_9049 k (z ∘ e.symm) s ![τ] := fun τ => by
    obtain ⟨d, d0, l, h⟩ := aux_sym_5807 k K _ _ (z ∘ e.symm) ![τ] fun i => f.tb.isAlgebraic_field.1 _
    exact (eventually_ge_atTop l).mono fun s le => ⟨d, d0, fun O o => (h O o).trans (pow_le_pow_right' (aux_le_lem_338 _ O) le)⟩
  obtain ⟨s, ⟨aux_sym_1323, aux_sym_1492⟩, aux_sym_4257, aux_sym_9620, aux_sym_4065⟩ := (((eventually_ge_atTop (Fintype.card σ)).and (eventually_ge_atTop (Module.finrank (adjoin k (range (z ∘ e.symm))) K))).and
    ((eventually_ge_atTop T.card).and ((aux_sym_3558 θ).and ((eventually_all_finset T).2 fun τ _ => aux_sym_3558 τ)))).exists
  obtain ⟨Ξ, -, -, aux_sym_3836⟩ := al s _ k K (z ∘ e.symm) θ T ⟨aux_sym_1323, f.tb, top, aux_sym_1492, aux_sym_4257, t0, fun τ m => by
    rcases (by simpa using m : τ = θ ∨ τ ∈ T) with rfl | q
    exacts [aux_sym_9620, aux_sym_4065 τ q]⟩
  refine ⟨Ξ, fun O o => ?_⟩
  obtain ⟨A, β, h, a, b, ⟨c1, c2, aux_sym_10146⟩, u, aux_sym_5554, aux_sym_10434, d⟩ := aux_sym_3836 O o
  exact ⟨A, β, h ∘ e, a, b, ⟨c1, c2, fun i => aux_sym_10146 _⟩, fun O o m q τ w => u O o m q τ (Or.imp_right (fun ⟨i, y⟩ => ⟨e i, y⟩) w), aux_sym_5554 ∘ e, of_derivation_lem_113 aux_sym_10434 e, fun i => d _⟩

theorem aux_sym_110 (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_8515 : AuxNs2186.W.auxDef_4557) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4243 : AuxStruct153 z D) {T : Set K} {A A' : Finset K} {β : K} {h : σ → K} (aux_sym_1771 : AuxNs2186.W.aux_sym_9729 k T A β h)
    (s1' : A ⊆ A') (s2' : ∀ c ∈ A', c ∈ A ∨ c ∈ T ∨ c = 0) {O : ValuationSubring K} (pa : AuxNs2186.W.aux_sym_6463 k σ A' O) {π g : K} (un : AuxNs2909 O π) {m : ℕ} :
    (O.valuation β = 1 → aux_sym_6738 D O m g 1 → g * ((∏ j, h j) / aux_sym_7980 D h) ^ m ∈ O) ∧
      (O.valuation β < 1 → ∀ r ≤ m, aux_sym_6738 D O m (g * π ^ (m - r)) 1 → O.valuation (g * ((∏ j, h j) / aux_sym_7980 D h) ^ m) ≤ O.valuation π ^ r) := by
  obtain ⟨aux_sym_5554, aux_sym_10434, aux_sym_4684⟩ := aux_sym_1771.aux_sym_1508
  obtain ⟨aux_sym_9461, aux_sym_5952⟩ := (aux_sym_7649 k K aux_sym_4243.fg σ h aux_sym_10434.tb).2 z D aux_sym_4243
  have st := fun i => aux_sym_5353 k K aux_sym_4243.fg σ A' O (h i • aux_sym_5554 i) pa
  obtain ⟨a1, u, i, du, -⟩ := pa
  obtain ⟨aux_sym_8177, -, -, aux_sym_5663, -⟩ := aux_sym_1466 k K aux_sym_4243.fg σ O u i du
  obtain ⟨R, r1, r2, aux_sym_1252⟩ : ∃ R : Subalgebra k K, (∀ b ∈ A', b ∈ R) ∧ adjoin k (R : Set K) = ⊤ ∧ ∀ i, ∀ a ∈ R, a ∈ O ∧ (h i • aux_sym_5554 i) a ∈ R := by
    have l : ∀ a, AuxNs2186.W.AuxStruct101 k A a → a ∈ Algebra.adjoin k ({a | AuxNs2186.W.AuxStruct101 k A a} ∪ (A' : Set K)) := fun a m => Algebra.subset_adjoin (.inl m)
    refine ⟨Algebra.adjoin k ({a | AuxNs2186.W.AuxStruct101 k A a} ∪ (A' : Set K)), fun b m => Algebra.subset_adjoin (.inr m),
      top_unique ((AuxNs2661.W.eq_of_finset_lem_409 aux_sym_10434.tb aux_sym_1771.mem.2.2).ge.trans (adjoin.mono k _ _ l)), fun i a m => ?_⟩
    induction m using Algebra.adjoin_induction with
    | mem a m =>
      rcases m with m | m
      · exact ⟨m O aux_sym_8177.2 fun b q => a1 b (s1' q), l _ ((aux_sym_4684 i).2 a m)⟩
      refine ⟨a1 a m, ?_⟩
      rcases eq_or_ne a 0 with rfl | a0
      · rw [map_zero]
        exact zero_mem _
      refine (s2' a m).elim (fun q => l _ ((aux_sym_4684 i).2 a fun O _ w => w a q)) fun q => ?_
      rw [← div_mul_cancel₀ ((h i • aux_sym_5554 i) a) a0]
      exact mul_mem (l _ ((aux_sym_8515 k K aux_sym_4243.fg σ h aux_sym_5554 aux_sym_10434 T A β aux_sym_1771).1 i a (q.resolve_right a0))) (Algebra.subset_adjoin (.inr m))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact ⟨aux_sym_8177.2 c, zero_mem _⟩
    | add a b _ _ p q =>
      rw [map_add]
      exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
    | mul a b aux_sym_9440 aux_sym_9404 p q =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_mem p.1 q.1, add_mem (mul_mem aux_sym_9440 q.2) (mul_mem aux_sym_9404 p.2)⟩
  refine ⟨fun _ ⟨w, h_step_5050, hw⟩ => ?_, fun e r l a => ?_⟩
  · rw [aux_sym_5952 aux_sym_5554 aux_sym_10434 w] at hw
    have := aux_decl_399 (N := 1) aux_sym_9461 one_ne_zero hw (aux_lem_28074 O _ h (fun _ => 1) i (fun _ => one_mem _) fun a b =>
      ((O.valuation_le_one_iff _).2 ((st a).1 R r1 r2 (aux_sym_1252 a) _ trivial (h_step_5050 b))).trans_eq (map_one _).symm) (pow_one _).le
    rwa [pow_one, one_pow, div_one] at this
  · have hw := ((aux_sym_9394 k K aux_sym_4243.fg σ z D aux_sym_4243 O aux_sym_8177).2.1 _ i m _ 1 (aux_sym_5663 π un) (by rwa [Function.update_self])).1 a
    rw [aux_sym_5952 aux_sym_5554 aux_sym_10434] at hw
    exact aux_decl_336 l un.1 (aux_decl_399 aux_sym_9461 un.1 hw ((aux_lem_28074 O _ h _ i (aux_sym_1466 k K aux_sym_4243.fg σ O _ i (aux_sym_5663 π un)).2.1 fun a b => (st a).2 β aux_sym_1771.mem.2.1 e
      (fun c q => (aux_sym_1252 a _ (aux_sym_1252 a c (r1 c q)).2).1) ((aux_sym_4684 a).1 O aux_sym_8177.2 fun b q => a1 b (s1' q)) _).trans_eq (by rw [Function.update_self])) (pow_one _).le)

theorem aux_sym_7416 (aux_sym_2072 : AuxNs2186.W.auxDef_1839) (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_5353 : AuxNs2186.W.auxDef_4493) (aux_sym_8515 : AuxNs2186.W.auxDef_4557) (aux_sym_8170 : AuxNs2186.P.prodDef_74) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_4978 : aux_sym_9017.auxDef_7272) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_5807 : aux_sym_9017.AuxNs4880) :
    AuxNs2186.C.auxDef_6711 := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 ι _ b μ w ⟨T₀, h₀⟩ hμ
  classical
  have m1 : ∀ O : ValuationSubring K, (∀ i, b i ∈ O) → 0 < μ O ∧ μ O ≤ w := fun O o => by
    have := hμ O
    rwa [ite_eq_left o] at this
  have aux_sym_1112 : ∀ O : ValuationSubring K, (¬ ∀ i, b i ∈ O) → μ O = 0 := fun O o => by
    have := hμ O
    rwa [ite_eq_right o] at this
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ c, c ∈ B ↔ c ∈ range b := ⟨_, fun c => (finite_range b).mem_toFinset⟩
  obtain ⟨Ξ, aux_sym_3836⟩ := aux_sym_1979 aux_sym_2072 aux_sym_5807 aux_sym_4243 ((T₀ ∪ B).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨N, aux_sym_3759, hN⟩ := aux_sym_4440 (σ := σ) aux_sym_7649 aux_sym_1466 aux_sym_4978 fg (Ξ ∪ B).finite_toSet
  obtain ⟨W, h_step_11895, aux_sym_3055, aux_sym_2416⟩ : ∃ W : Set K, W.Finite ∧ (∀ c ∈ Ξ ∪ B, c ∈ W) ∧ ∀ a ∈ Ξ, ∀ c ∈ Ξ, ∀ p ≤ N * w * N, ∀ q ≤ N * w * N, a ^ p / c ^ q ∈ W :=
    have f := Ξ.finite_toSet.image2 (fun (a : K) (p : ℕ) => a ^ p) (finite_Iic (N * w * N))
    ⟨_, (Ξ ∪ B).finite_toSet.union (f.image2 (· / ·) f), fun c m => .inl m, fun a u c v p l q l' => .inr ⟨_, ⟨a, u, p, l, rfl⟩, _, ⟨c, v, q, l', rfl⟩, rfl⟩⟩
  obtain ⟨x, -, -, ch⟩ := AuxNs2683.W.aux_decl_144 (Subtype.val : h_step_11895.toFinset → K)
  refine ⟨_, x, {O | ∃ (u : σ → K) (i : σ), aux_sym_2744 k O u i ∧ ∀ j ≠ i, u j ∈ W}, fun O ⟨u, i, d, q⟩ => (ch O).imp fun c e => ⟨e.1, e.2.1, u, i, d, fun j n =>
    e.2.2 _ ⟨⟨_, h_step_11895.mem_toFinset.2 (q j n)⟩, rfl⟩ ((aux_sym_1466 k K fg σ O u i d).2.1 j)⟩, (finite_iUnion fun i : {i // b i ≠ 0} => aux_sym_8275 (σ := σ) aux_sym_7649 aux_sym_1466 aux_sym_4978 fg h_step_11895 (inv_ne_zero i.2)).subset
      fun O o => ?_, fun m g H => Submodule.subset_span fun O aux_sym_8177 π un => ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 fun q : ∀ i, b i ∈ O => (m1 O q).1.ne' o.2
    refine mem_iUnion.2 ⟨⟨i, fun q => n (by rw [q]; exact zero_mem _)⟩, ?_, o.1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
  obtain ⟨A, β, h, h_step_48079, aux_sym_7411, aux_sym_1771⟩ := aux_sym_3836 O aux_sym_8177.2
  replace h_step_48079 := Finset.coe_subset.1 h_step_48079
  obtain ⟨h_step_42040, h_step_31829, hA⟩ := aux_sym_1771.mem
  obtain ⟨aux_sym_5554, aux_sym_10434, -⟩ := aux_sym_1771.aux_sym_1508
  have h0 : ∀ j, h j ≠ 0 := aux_sym_10434.tb.1.ne_zero
  have loc : ∀ A' : Finset K, A ⊆ A' → A' ⊆ A ∪ B → ∀ O', AuxNs2186.W.aux_sym_6463 k σ A' O' → ∃ π', AuxNs2909 O' π' ∧ (∀ a ∈ A, a ≠ 0 → O'.valuation π' ^ N ≤ O'.valuation a) ∧
      ((O'.valuation β = 1 ∧ (∀ j, O'.valuation (h j) = 1) ∧ g * ((∏ j, h j) / aux_sym_7980 D h) ^ m ∈ O') ∨
        O'.valuation β < 1 ∧ O'.valuation (g * ((∏ j, h j) / aux_sym_7980 D h) ^ m) ≤ O'.valuation π' ^ (m ⌈/⌉ μ O')) := fun A' s1' s2' O' pa => by
    have aux_sym_2730 := fun π' u => aux_sym_110 aux_sym_5353 aux_sym_8515 aux_sym_1466 aux_sym_9394 aux_sym_7649 aux_sym_4243 aux_sym_1771 s1' (fun c q => (Finset.mem_union.1 (s2' q)).imp_right fun q => or_iff_not_imp_right.2 fun n =>
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_right _ q⟩)) pa (π := π') (g := g) u (m := m)
    obtain ⟨a1, u, i, du, aux_sym_9707⟩ := pa
    have h_step_51722 := fun j n => Finset.union_subset_union h_step_48079 (Finset.Subset.refl B) (s2' (aux_sym_9707 j n))
    obtain ⟨h_step_3125, -, ⟨π', aux_sym_3782⟩, -⟩ := aux_sym_1466 k K fg σ O' u i du
    have am := H O' ⟨u, i, du, fun j n => aux_sym_3055 _ (h_step_51722 j n)⟩ π' aux_sym_3782
    refine ⟨π', aux_sym_3782, fun a q a0 => hN a (Finset.mem_coe.2 (Finset.mem_union_left _ (h_step_48079 q))) a0 O' u i π' du h_step_51722 aux_sym_3782,
      ((O'.valuation_le_one_iff β).2 (a1 β (s1' h_step_42040))).eq_or_lt.imp (fun e => ?_) fun e => ⟨e, (aux_sym_2730 π' aux_sym_3782).2 e _ (AuxNs490.P.aux_le_lem_2129 _ _) am⟩⟩
    have aux_sym_10534 := aux_sym_1771.unit O' h_step_3125.2 (fun c q => a1 c (s1' q)) e
    rw [h₀ O' h_step_3125 fun t q => (eq_or_ne t 0).elim (fun n => by rw [n]; exact zero_mem _) fun n => (O'.valuation_le_one_iff t).1
      (aux_sym_10534 t (.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_left _ q⟩)))).le, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at am
    exact ⟨e, fun j => aux_sym_10534 _ (.inr ⟨j, rfl⟩), (aux_sym_2730 π' aux_sym_3782).1 e am⟩
  obtain ⟨l1, aux_sym_1247⟩ := aux_sym_8170 k K fg σ z D aux_sym_4243 μ O h aux_sym_5554 m g 1 aux_sym_8177 aux_sym_10434 (fun j => aux_sym_7411 _ (hA j)) one_ne_zero
  rw [div_one, map_one] at l1 aux_sym_1247
  generalize g * ((∏ j, h j) / aux_sym_7980 D h) ^ m = G at loc l1 aux_sym_1247
  have h_step_9374 : G ∈ O := aux_sym_4050 k K fg σ z D aux_sym_4243 A (AuxNs6587.W.aux_sym_299 aux_sym_10434.tb hA) G (fun O' pa => (loc A subset_rfl Finset.subset_union_left O' pa).elim fun π' q => q.2.2.elim (fun e => e.2.2)
    fun e => (O'.valuation_le_one_iff G).1 (e.2.trans (pow_le_one₀ zero_le q.1.2.1.le))) O aux_sym_8177.2 aux_sym_7411
  refine (Classical.em (auxDef_250 k O h)).elim (fun lp => ?_) fun n => l1 n h_step_9374 π un
  refine (Classical.em (∀ i, b i ∈ O)).elim (fun aux_sym_7225 => ?_) fun n => (aux_sym_1247 lp).2.2 ⟨h_step_9374, fun _ => by rw [aux_sym_1112 O n, ceilDiv_zero]; exact Nat.zero_le _⟩ π un
  have aux_sym_10871 : ∀ O', AuxNs2186.W.aux_sym_6463 k σ (A ∪ B) O' → G ^ (N * w) / β ^ m ∈ O' ∧ ∀ j, β ^ N / h j ∈ O' := fun O' pa => by
    obtain ⟨π', aux_sym_3782, aux_sym_6407, q⟩ := loc _ Finset.subset_union_left subset_rfl O' pa
    have mm := m1 O' fun i => pa.1 _ (Finset.mem_union_right _ ((hB _).2 ⟨i, rfl⟩))
    simp only [AuxNs6587.W.aux_sym_3308 (pow_ne_zero m h_step_31829), AuxNs6587.W.aux_sym_3308 (h0 _), map_pow]
    rcases q with ⟨e, e', e''⟩ | ⟨e, e'⟩
    · exact ⟨(pow_le_one₀ zero_le ((O'.valuation_le_one_iff G).2 e'')).trans_eq (by rw [e, one_pow]), fun j => le_of_eq (by rw [e, e', one_pow])⟩
    · exact ⟨((pow_le_pow_left₀ zero_le e' _).trans_eq (pow_mul _ _ _).symm).trans ((pow_le_pow_of_le_one zero_le aux_sym_3782.2.1.le (aux_sym_4323 mm.1 mm.2 N)).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ zero_le (aux_sym_6407 β h_step_42040 h_step_31829) m))), fun j => (pow_le_pow_left₀ zero_le (aux_sym_3782.2.2 β e) N).trans (aux_sym_6407 _ (hA j) (h0 j))⟩
  have I := fun a q => aux_sym_4050 k K fg σ z D aux_sym_4243 (A ∪ B) (AuxNs6587.W.aux_sym_299 aux_sym_10434.tb fun j => Finset.mem_coe.2 (Finset.mem_union_left _ (hA j))) a q O aux_sym_8177.2 fun c q =>
    (Finset.mem_union.1 q).elim (aux_sym_7411 c) fun q => ((hB c).1 q).elim fun i e => e ▸ aux_sym_7225 i
  have aux_sym_7635 := (AuxNs6587.W.aux_sym_3308 (pow_ne_zero m h_step_31829)).1 (I _ fun O' pa => (aux_sym_10871 O' pa).1)
  have aux_sym_4725 := fun j => (AuxNs6587.W.aux_sym_3308 (h0 j)).1 (I _ fun O' pa => (aux_sym_10871 O' pa).2 j)
  simp only [map_pow] at aux_sym_7635 aux_sym_4725
  rcases le_total (O.valuation β) (O.valuation π ^ (N * w)) with q | q
  · refine (aux_sym_1247 lp).2.2 ⟨h_step_9374, fun aux_sym_4746 => (AuxNs490.P.aux_le_lem_2129 _ _).trans ((aux_sym_4911 aux_sym_8177.1 un h_step_9374 aux_sym_4746 m).1 (le_of_pow_le_pow_left₀
      (mul_ne_zero aux_sym_3759 ((m1 O aux_sym_7225).1.trans_le (m1 O aux_sym_7225).2).ne') zero_le ?_))⟩ π un
    exact aux_sym_7635.trans ((pow_le_pow_left₀ zero_le q m).trans_eq (pow_right_comm _ _ _))
  obtain ⟨i, y, aux_sym_8322, -, r⟩ := lp
  have ol := fun j => (aux_sym_4911 aux_sym_8177.1 un (aux_sym_7411 _ (hA j)) (h0 j) (N * w * N)).2 ((pow_mul _ _ _).trans_le ((pow_le_pow_left₀ zero_le q N).trans (aux_sym_4725 j)))
  exact H O ⟨y, i, aux_sym_8322, fun j n => Set.mem_of_eq_of_mem (r j n) (aux_sym_2416 _ (h_step_48079 (hA j)) _ (h_step_48079 (hA i)) _ (ol i) _ (ol j))⟩ π un

end AuxNs2186.AuxNs4195.C
