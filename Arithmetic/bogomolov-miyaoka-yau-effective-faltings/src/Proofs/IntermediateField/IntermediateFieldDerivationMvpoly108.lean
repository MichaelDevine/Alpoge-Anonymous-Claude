module

public import Proofs.Derivation.DerivationMatrixDet3
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479.AuxNs370
open Fintype (card)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem aux_lem_19447 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_9536 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simp [MvPolynomial.support_X]
    exact Nat.one_le_two_pow

private theorem aux_le_lem_5447 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g ≤ G' g ∧ G g ≤ G' g ∧ G (G g) ≤ G' g :=
  ⟨(hG.1.aux_sym_582 99 g).trans (hG.2 g),
    (hG.1.aux_sym_3857 (i := 1) (by norm_num) le_rfl).trans (hG.2 g),
    (hG.1.aux_sym_3857 (i := 2) (by norm_num) le_rfl).trans (hG.2 g)⟩

private theorem sum_eq_lem_245 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

variable (X : AuxStruct121)

private abbrev auxDef_4941 (g : ℕ) (hS : X.AuxNs32 g) : AuxNs1828 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }

private theorem eq_zero_of_derivation_lem_29 (hV : intermediateFieldDerivationSumDef_2) (d : Derivation ℚ X.K X.K)
    (hκ : ∀ x ∈ X.κ, d x = 0) (hT : ∀ i, d (X.T i) = 0) : d = 0 := by
  rw [hV X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ d hκ]
  simp [hT]

private theorem sum_eq_zero_lem_10 (w : Fin X.s → X.K) : ∀ x ∈ X.κ, (∑ j, w j • X.D j) x = 0 := by
  intro x hx
  rw [sum_eq_lem_245]
  simp [X.vertical _ x hx]

private theorem sum_eq_lem_134 (w : Fin X.s → X.K) (i : Fin X.s) : (∑ j, w j • X.D j) (X.T i) = w i := by
  rw [sum_eq_lem_245]
  simp [X.dual]

private theorem aux_eq_zero_lem_20 (hV : intermediateFieldDerivationSumDef_2) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (aux_sym_6589 : LinearIndependent X.K v) (c : κ → X.K)
    (hc : ∀ i, ∑ a, c a * v a (X.T i) = 0) : c = 0 := by
  have h0 : ∑ a, c a • v a = 0 := eq_zero_of_derivation_lem_29 X hV _
    (fun x hx => by rw [sum_eq_lem_245]; simp [hκ _ x hx]) (fun i => by rw [sum_eq_lem_245]; exact hc i)
  funext a
  exact Fintype.linearIndependent_iff.1 aux_sym_6589 c h0 a

private theorem aux_lem_451 (hV : intermediateFieldDerivationSumDef_2) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (aux_sym_6589 : LinearIndependent X.K v) : card κ ≤ X.s := by
  let L : Derivation ℚ X.K X.K →ₗ[X.K] (Fin X.s → X.K) :=
    { toFun := fun d i => d (X.T i)
      map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent X.K (L ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := aux_eq_zero_lem_20 X hV v hκ aux_sym_6589 c (fun i => by
      have := congrFun hc i
      simpa [L, Finset.sum_apply] using this)
    exact fun a => congrFun h a
  simpa using hL.fintype_card_le_finrank

private theorem aux_lem_3306 {G : ℕ → ℕ} (hL : AuxNs32.AuxNs263 G) {g : ℕ} (hS : X.AuxNs32 g) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (h_step_31574 : X.AuxNs670 g v) (a : κ) (f : X.K) (hf : aux_sym_9536 g X.y f) :
    aux_sym_9536 (G g) X.y (v a f) := by
  have hS' : aux_sym_5167.V.aux_sym_7037.Field.AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hS
  have hcard := hS'.card_le
  have h1 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  refine hL.2.2.2.2.2.2.2.1 (auxDef_4941 X g hS) g (v a) f ⟨h1, h1, ?_⟩ hf
  rintro (k | i)
  · have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS'.base]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    show aux_sym_9536 g X.y (v a (X.c (X.j k)))
    rw [h_step_31574.1 a _ hmem]
    have : 0 < card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    exact aux_lem_19447 _ (by omega)
  · exact h_step_31574.2.2 a i

private theorem aux_lem_20575 {G : ℕ → ℕ} (hV : intermediateFieldDerivationSumDef_2) (hC : AuxNs32.AuxNs1834 G) {g : ℕ} (hS : X.AuxNs32 g)
    {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K) (h_step_31574 : X.AuxNs670 g v) (c : κ → X.K)
    (hc : ∀ i, aux_sym_9536 g X.y ((∑ a, c a • v a) (X.T i))) (a : κ) : aux_sym_9536 (G g) X.y (c a) := by
  have hS' : aux_sym_5167.V.aux_sym_7037.Field.AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  have hle : card κ ≤ g := (aux_lem_451 X hV v h_step_31574.1 h_step_31574.2.1).trans hsg
  obtain ⟨c', hc', heq⟩ := hC (auxDef_4941 X g hS) g ⊤ (Fin X.s) κ (fun i a => v a (X.T i))
    (fun i => (∑ a, c a • v a) (X.T i)) hle
    (fun i => ⟨⟨IntermediateField.mem_top, hc i⟩, fun a => ⟨IntermediateField.mem_top, h_step_31574.2.2 a i⟩⟩)
    ⟨c, fun i => by rw [sum_eq_lem_245]; simp only [mul_comm]⟩
  have h : c - c' = 0 := aux_eq_zero_lem_20 X hV v h_step_31574.1 h_step_31574.2.1 _ (fun i => by
    have h := heq i
    rw [sum_eq_lem_245] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm])
  rw [sub_eq_zero.1 h]
  exact (hc' a).2

private theorem finset_sum_eq_zero_lem_2 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ F : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ F, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ F, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun F => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ F, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have h_step_50015 : P F := (Finset.mem_filter.1 hF).2
  refine ⟨F, h_step_50015, fun x hx h0 => ?_⟩
  by_contra aux_sym_8036
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (funext h)
  have h_step_54402 : i ∉ F := fun h => hi (h0 i h)
  have hPi : P (insert i F) := by
    intro t
    obtain ⟨w, hw, h_step_35565⟩ := h_step_50015 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [h_step_35565 f hf, h0 f hf]
  have := hmax (insert i F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem h_step_54402] at this
  omega

private theorem aux_decl_127 {G G' : ℕ → ℕ} (hV : intermediateFieldDerivationSumDef_2) (hG : Lift G G') (hL : AuxNs32.AuxNs263 G)
    (hC : AuxNs32.AuxNs1834 G) {g : ℕ} (hS : X.AuxNs32 g) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (h_step_31574 : X.AuxNs670 g v) (μ : Type) (A : μ → Fin X.s → X.K) (hA : ∀ m i, aux_sym_9536 g X.y (A m i))
    (h_step_3190 : ∀ m a, ∑ i, A m i * v a (X.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.AuxNs670 (G' g) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ X.K X.K, d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔
        (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0 := by
  classical
  have hS' : aux_sym_5167.V.aux_sym_7037.Field.AuxNs302 g X.toAuxStruct16 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  obtain ⟨aux_sym_4939, aux_sym_7803, aux_sym_7114⟩ := aux_le_lem_5447 hG g
  have h_step_47354 : g ≤ G g := (hG.1.aux_sym_117 g).le
  obtain ⟨F, hsurj, hinj⟩ := finset_sum_eq_zero_lem_2 A
  have hw : ∀ f : F, ∃ w : Fin X.s → X.K, (∀ j, aux_sym_9536 (G (G g)) X.y (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : F, w f' = if f' = f then 1 else 0 := by
    intro f
    have hT := hS'.size.2.2 (f : Fin X.s)
    have hint := (hL.1 (auxDef_4941 X g hS) g _ _ hT hT).2.2.2.2.2
    have h0 : aux_sym_9536 (G g) X.y (0 : X.K) := by simpa using hint 0 (by simp)
    have h1 : aux_sym_9536 (G g) X.y (1 : X.K) := by simpa using hint 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin X.s) then 1 else 0)
    obtain ⟨c, hc, h_step_12045⟩ := hC (auxDef_4941 X g hS) (G g) ⊤ (μ ⊕ F) (Fin X.s)
      (Sum.elim A fun f' i => if i = (f' : Fin X.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by simp only [Fintype.card_fin]; omega)
      (by
        rintro (m | f')
        · exact ⟨⟨IntermediateField.mem_top, h0⟩,
            fun j => ⟨IntermediateField.mem_top, aux_sym_10705 h_step_47354 (hA m j)⟩⟩
        · refine ⟨⟨IntermediateField.mem_top, ?_⟩, fun j => ⟨IntermediateField.mem_top, ?_⟩⟩ <;>
            dsimp only [Sum.elim_inr] <;> split_ifs <;> assumption)
      ⟨x, by
        rintro (m | f')
        · simpa using hx m
        · simp [hxF _ f'.2]⟩
    exact ⟨c, fun j => (hc j).2, fun m => by simpa using h_step_12045 (.inl m),
      fun f' => by simpa using h_step_12045 (.inr f')⟩
  choose w h_step_40115 h_step_16462 h_step_35565 using hw
  let U : F → Derivation ℚ X.K X.K := fun f => ∑ j, w f j • X.D j
  have h_step_3311 : ∀ f, ∀ x ∈ X.κ, U f x = 0 := fun f => sum_eq_zero_lem_10 X (w f)
  have hUT : ∀ f i, U f (X.T i) = w f i := fun f => sum_eq_lem_134 X (w f)
  let Q : Submodule X.K (Derivation ℚ X.K X.K) :=
    { carrier := {d | (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0}
      add_mem' := by
        rintro d e ⟨aux_sym_1538, aux_sym_5488⟩ ⟨he1, aux_sym_5187⟩
        refine ⟨fun x hx => by simp [aux_sym_1538 x hx, he1 x hx], fun m => ?_⟩
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, aux_sym_5488 m, aux_sym_5187 m, add_zero]
      zero_mem' := ⟨fun x _ => by simp, fun m => by simp⟩
      smul_mem' := by
        rintro c d ⟨aux_sym_1538, aux_sym_5488⟩
        refine ⟨fun x hx => by simp [aux_sym_1538 x hx], fun m => ?_⟩
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, aux_sym_5488 m, mul_zero] }
  let t₀ : Set (Derivation ℚ X.K X.K) := Set.range v ∪ Set.range U
  have h_step_40601 : t₀ ⊆ Q := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨h_step_31574.1 a, fun m => h_step_3190 m a⟩
    · exact ⟨h_step_3311 f, fun m => by simp only [hUT]; exact h_step_16462 f m⟩
  have h_step_31236 : ∀ d ∈ t₀, ∀ i, aux_sym_9536 (G' g) X.y (d (X.T i)) := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩) i
    · exact aux_sym_10705 aux_sym_4939 (h_step_31574.2.2 a i)
    · rw [hUT]
      exact aux_sym_10705 aux_sym_7114 (h_step_40115 f i)
  have h_step_23809 : Function.Injective v := h_step_31574.2.1.injective
  obtain ⟨b, hbt, aux_sym_8090, aux_sym_8993, hb⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff h_step_23809).2 h_step_31574.2.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hbt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ X.K X.K := fun k => (e k : Derivation ℚ X.K X.K)
  have hu : ∀ k, u k ∈ b \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have h_step_55736 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = b := by
    rw [Set.Sum.elim_range]
    have : Set.range u = b \ Set.range v := by
      ext d
      constructor
      · rintro ⟨k, rfl⟩
        exact hu k
      · intro hd
        exact ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩
    rw [this, Set.union_sdiff_cancel aux_sym_8090]
  have h_step_21209 : Function.Injective (Sum.elim v u) :=
    h_step_23809.sumElim h_step_55736 (fun a k h => (hu k).2 ⟨a, h⟩)
  have hli : LinearIndependent X.K (Sum.elim v u) := (linearIndepOn_id_range_iff h_step_21209).1 (by rw [hrange]; exact hb)
  have h_step_26873 : Submodule.span X.K (Set.range (Sum.elim v u)) = Submodule.span X.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 aux_sym_8993)
  have hmem : ∀ a, Sum.elim v u a ∈ t₀ := fun a => hbt (hrange.subset (Set.mem_range_self a))
  refine ⟨_, u, ⟨fun a x hx => (h_step_40601 (hmem a)).1 x hx, hli, fun a i => h_step_31236 _ (hmem a) i⟩, fun d => ?_⟩
  rw [h_step_26873]
  constructor
  · intro hd
    exact Submodule.span_le.2 h_step_40601 hd
  · rintro ⟨aux_sym_1538, aux_sym_5488⟩
    have aux_sym_4200 : d = ∑ f : F, d (X.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : F, d (X.T f) • U f) (X.T i)) (fun m => ?_) (fun f hf => ?_)
      · refine eq_zero_of_derivation_lem_29 X hV _ (fun x hx => ?_) (fun i => congrFun hy i)
        simp [aux_sym_1538 x hx, h_step_3311 _ x hx]
      · simp only [Derivation.sub_apply, sum_eq_lem_245, hUT, mul_sub, Finset.sum_sub_distrib, aux_sym_5488 m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, h_step_16462 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : F => h_step_35565 f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [aux_sym_4200]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

theorem aux_lem_14361 : auxDef_8078 := by
  intro hV G G' hG hL hC X g κ _ v hS h_step_31574
  exact ⟨aux_lem_451 X hV v h_step_31574.1 h_step_31574.2.1,
    fun a f hf => aux_sym_10705 (aux_le_lem_5447 hG g).2.1 (aux_lem_3306 X hL hS v h_step_31574 a f hf),
    fun c hc a => aux_sym_10705 (aux_le_lem_5447 hG g).2.1 (aux_lem_20575 X hV hC hS v h_step_31574 c hc a),
    fun μ A hA h_step_3190 => aux_decl_127 X hV hG hL hC hS v h_step_31574 μ A hA h_step_3190⟩

end aux_sym_5167.V.AuxNs1934.aux_sym_66
