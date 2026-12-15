module

public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open Fintype (card)

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simp [MvPolynomial.support_X]
    exact Nat.one_le_two_pow

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g ≤ G' g ∧ G g ≤ G' g ∧ G (G g) ≤ G' g :=
  ⟨(hG.1.core_arithmetic_le_lem_262 99 g).trans (hG.2 g),
    (hG.1.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl).trans (hG.2 g),
    (hG.1.core_arithmetic_le_lem_2330 (i := 2) (by norm_num) le_rfl).trans (hG.2 g)⟩

private theorem sum_mem_lem_590 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

variable (X : ComplexAnalyticNs64)

private abbrev artinGaloisDef_576 (g : ℕ) (hS : X.PolynomialRingsNs10 g) : ArtinGaloisNs758 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }

private theorem matrix_linear_eq_zero_lem_338 (hV : SumStruct56) (d : Derivation ℚ X.K X.K)
    (hκ : ∀ x ∈ X.κ, d x = 0) (hT : ∀ i, d (X.T i) = 0) : d = 0 := by
  rw [hV X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ d hκ]
  simp [hT]

private theorem sum_eq_zero_lem_50 (w : Fin X.s → X.K) : ∀ x ∈ X.κ, (∑ j, w j • X.D j) x = 0 := by
  intro x hx
  rw [sum_mem_lem_590]
  simp [X.vertical _ x hx]

private theorem lin_indep_sum_eq_zero_lem (w : Fin X.s → X.K) (i : Fin X.s) : (∑ j, w j • X.D j) (X.T i) = w i := by
  rw [sum_mem_lem_590]
  simp [X.dual]

private theorem witt_subspace_eq_zero_lem_10 (hV : SumStruct56) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (core_arithmetic_eq_lem_15176 : LinearIndependent X.K v) (c : κ → X.K)
    (hc : ∀ i, ∑ a, c a * v a (X.T i) = 0) : c = 0 := by
  have h0 : ∑ a, c a • v a = 0 := matrix_linear_eq_zero_lem_338 X hV _
    (fun x hx => by rw [sum_mem_lem_590]; simp [hκ _ x hx]) (fun i => by rw [sum_mem_lem_590]; exact hc i)
  funext a
  exact Fintype.linearIndependent_iff.1 core_arithmetic_eq_lem_15176 c h0 a

private theorem card_le_of_matrix_lem_2 (hV : SumStruct56) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (core_arithmetic_eq_lem_15176 : LinearIndependent X.K v) : card κ ≤ X.s := by
  let L : Derivation ℚ X.K X.K →ₗ[X.K] (Fin X.s → X.K) :=
    { toFun := fun d i => d (X.T i)
      map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent X.K (L ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := witt_subspace_eq_zero_lem_10 X hV v hκ core_arithmetic_eq_lem_15176 c (fun i => by
      have := congrFun hc i
      simpa [L, Finset.sum_apply] using this)
    exact fun a => congrFun h a
  simpa using hL.fintype_card_le_finrank

private theorem artin_galois_prop_lem_292 {G : ℕ → ℕ} (hL : PolynomialRingsNs10.CoreArithmeticNs134 G) {g : ℕ} (hS : X.PolynomialRingsNs10 g) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (h_supp_mem_hyp_54 : X.MatrixLinearNs220 g v) (a : κ) (f : X.K) (hf : AlgOfSize g X.y f) :
    AlgOfSize (G g) X.y (v a f) := by
  have hS' : Arithmetic2.V.EffectiveForm.Field.Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hS
  have hcard := hS'.card_le
  have h1 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  refine hL.2.2.2.2.2.2.2.1 (artinGaloisDef_576 X g hS) g (v a) f ⟨h1, h1, ?_⟩ hf
  rintro (k | i)
  · have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS'.base]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    show AlgOfSize g X.y (v a (X.c (X.j k)))
    rw [h_supp_mem_hyp_54.1 a _ hmem]
    have : 0 < card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    exact matrix_linear_le_lem_1434 _ (by omega)
  · exact h_supp_mem_hyp_54.2.2 a i

private theorem coeff_prop_of_poly_card_lem {G : ℕ → ℕ} (hV : SumStruct56) (hC : PolynomialRingsNs10.MatrixLinearNs724 G) {g : ℕ} (hS : X.PolynomialRingsNs10 g)
    {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K) (h_supp_mem_hyp_54 : X.MatrixLinearNs220 g v) (c : κ → X.K)
    (hc : ∀ i, AlgOfSize g X.y ((∑ a, c a • v a) (X.T i))) (a : κ) : AlgOfSize (G g) X.y (c a) := by
  have hS' : Arithmetic2.V.EffectiveForm.Field.Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  have hle : card κ ≤ g := (card_le_of_matrix_lem_2 X hV v h_supp_mem_hyp_54.1 h_supp_mem_hyp_54.2.1).trans hsg
  obtain ⟨c', hc', heq⟩ := hC (artinGaloisDef_576 X g hS) g ⊤ (Fin X.s) κ (fun i a => v a (X.T i))
    (fun i => (∑ a, c a • v a) (X.T i)) hle
    (fun i => ⟨⟨IntermediateField.mem_top, hc i⟩, fun a => ⟨IntermediateField.mem_top, h_supp_mem_hyp_54.2.2 a i⟩⟩)
    ⟨c, fun i => by rw [sum_mem_lem_590]; simp only [mul_comm]⟩
  have h : c - c' = 0 := witt_subspace_eq_zero_lem_10 X hV v h_supp_mem_hyp_54.1 h_supp_mem_hyp_54.2.1 _ (fun i => by
    have h := heq i
    rw [sum_mem_lem_590] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm])
  rw [sub_eq_zero.1 h]
  exact (hc' a).2

private theorem sum_eq_zero_lem_44 {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ F : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ F, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ F, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun F => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ F, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have h_step_hyp_56518 : P F := (Finset.mem_filter.1 hF).2
  refine ⟨F, h_step_hyp_56518, fun x hx h0 => ?_⟩
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (funext h)
  have h_step_hyp_61480 : i ∉ F := fun h => hi (h0 i h)
  have hPi : P (insert i F) := by
    intro t
    obtain ⟨w, hw, h_step_hyp_40286⟩ := h_step_hyp_56518 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [h_step_hyp_40286 f hf, h0 f hf]
  have := hmax (insert i F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem h_step_hyp_61480] at this
  omega

private theorem submodule_sum_iff_lem {G G' : ℕ → ℕ} (hV : SumStruct56) (hG : Lift G G') (hL : PolynomialRingsNs10.CoreArithmeticNs134 G)
    (hC : PolynomialRingsNs10.MatrixLinearNs724 G) {g : ℕ} (hS : X.PolynomialRingsNs10 g) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (h_supp_mem_hyp_54 : X.MatrixLinearNs220 g v) (μ : Type) (A : μ → Fin X.s → X.K) (hA : ∀ m i, AlgOfSize g X.y (A m i))
    (h_det_lt_hyp_2 : ∀ m a, ∑ i, A m i * v a (X.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.MatrixLinearNs220 (G' g) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ X.K X.K, d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔
        (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0 := by
  classical
  have hS' : Arithmetic2.V.EffectiveForm.Field.Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  obtain ⟨val_fld_2938, val_fld_4718, val_fld_4290⟩ := polynomial_rings_le_lem_1000 hG g
  have h_le_hyp_13138 : g ≤ G g := (hG.1.core_arithmetic_le_lem_36 g).le
  obtain ⟨F, hsurj, hinj⟩ := sum_eq_zero_lem_44 A
  have hw : ∀ f : F, ∃ w : Fin X.s → X.K, (∀ j, AlgOfSize (G (G g)) X.y (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : F, w f' = if f' = f then 1 else 0 := by
    intro f
    have hT := hS'.size.2.2 (f : Fin X.s)
    have hint := (hL.1 (artinGaloisDef_576 X g hS) g _ _ hT hT).2.2.2.2.2
    have h0 : AlgOfSize (G g) X.y (0 : X.K) := by simpa using hint 0 (by simp)
    have h1 : AlgOfSize (G g) X.y (1 : X.K) := by simpa using hint 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin X.s) then 1 else 0)
    obtain ⟨c, hc, h_step_hyp_13646⟩ := hC (artinGaloisDef_576 X g hS) (G g) ⊤ (μ ⊕ F) (Fin X.s)
      (Sum.elim A fun f' i => if i = (f' : Fin X.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by simp only [Fintype.card_fin]; omega)
      (by
        rintro (m | f')
        · exact ⟨⟨IntermediateField.mem_top, h0⟩,
            fun j => ⟨IntermediateField.mem_top, artin_galois_prop_lem_3028 h_le_hyp_13138 (hA m j)⟩⟩
        · refine ⟨⟨IntermediateField.mem_top, ?_⟩, fun j => ⟨IntermediateField.mem_top, ?_⟩⟩ <;>
            dsimp only [Sum.elim_inr] <;> split_ifs <;> assumption)
      ⟨x, by
        rintro (m | f')
        · simpa using hx m
        · simp [hxF _ f'.2]⟩
    exact ⟨c, fun j => (hc j).2, fun m => by simpa using h_step_hyp_13646 (.inl m),
      fun f' => by simpa using h_step_hyp_13646 (.inr f')⟩
  choose w h_step_hyp_45446 h_le_hyp_4532 h_step_hyp_40286 using hw
  let U : F → Derivation ℚ X.K X.K := fun f => ∑ j, w f j • X.D j
  have h_mem_hyp_302 : ∀ f, ∀ x ∈ X.κ, U f x = 0 := fun f => sum_eq_zero_lem_50 X (w f)
  have hUT : ∀ f i, U f (X.T i) = w f i := fun f => lin_indep_sum_eq_zero_lem X (w f)
  let Q : Submodule X.K (Derivation ℚ X.K X.K) :=
    { carrier := {d | (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0}
      add_mem' := by
        rintro d e ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ ⟨he1, matrix_linear_eq_lem_6442⟩
        refine ⟨fun x hx => by simp [core_arithmetic_eq_lem_3242 x hx, he1 x hx], fun m => ?_⟩
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, has_deriv_eq_lem_62 m, matrix_linear_eq_lem_6442 m, add_zero]
      zero_mem' := ⟨fun x _ => by simp, fun m => by simp⟩
      smul_mem' := by
        rintro c d ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩
        refine ⟨fun x hx => by simp [core_arithmetic_eq_lem_3242 x hx], fun m => ?_⟩
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, has_deriv_eq_lem_62 m, mul_zero] }
  let t₀ : Set (Derivation ℚ X.K X.K) := Set.range v ∪ Set.range U
  have h_subset_hyp_192 : t₀ ⊆ Q := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨h_supp_mem_hyp_54.1 a, fun m => h_det_lt_hyp_2 m a⟩
    · exact ⟨h_mem_hyp_302 f, fun m => by simp only [hUT]; exact h_le_hyp_4532 f m⟩
  have h_mem_hyp_2412 : ∀ d ∈ t₀, ∀ i, AlgOfSize (G' g) X.y (d (X.T i)) := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩) i
    · exact artin_galois_prop_lem_3028 val_fld_2938 (h_supp_mem_hyp_54.2.2 a i)
    · rw [hUT]
      exact artin_galois_prop_lem_3028 val_fld_4290 (h_step_hyp_45446 f i)
  have h_inj_hyp_140 : Function.Injective v := h_supp_mem_hyp_54.2.1.injective
  obtain ⟨b, hbt, finrank_le_lem_260, val_prod_le_lem_4, hb⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff h_inj_hyp_140).2 h_supp_mem_hyp_54.2.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hbt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ X.K X.K := fun k => (e k : Derivation ℚ X.K X.K)
  have hu : ∀ k, u k ∈ b \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have h_inj_hyp_352 : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = b := by
    rw [Set.Sum.elim_range]
    have : Set.range u = b \ Set.range v := by
      ext d
      constructor
      · rintro ⟨k, rfl⟩
        exact hu k
      · intro hd
        exact ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩
    rw [this, Set.union_sdiff_cancel finrank_le_lem_260]
  have h_inj_hyp_128 : Function.Injective (Sum.elim v u) :=
    h_inj_hyp_140.sumElim h_inj_hyp_352 (fun a k h => (hu k).2 ⟨a, h⟩)
  have hli : LinearIndependent X.K (Sum.elim v u) := (linearIndepOn_id_range_iff h_inj_hyp_128).1 (by rw [hrange]; exact hb)
  have h_mem_hyp_2074 : Submodule.span X.K (Set.range (Sum.elim v u)) = Submodule.span X.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 val_prod_le_lem_4)
  have hmem : ∀ a, Sum.elim v u a ∈ t₀ := fun a => hbt (hrange.subset (Set.mem_range_self a))
  refine ⟨_, u, ⟨fun a x hx => (h_subset_hyp_192 (hmem a)).1 x hx, hli, fun a i => h_mem_hyp_2412 _ (hmem a) i⟩, fun d => ?_⟩
  rw [h_mem_hyp_2074]
  constructor
  · intro hd
    exact Submodule.span_le.2 h_subset_hyp_192 hd
  · rintro ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩
    have matrix_linear_eq_lem_5150 : d = ∑ f : F, d (X.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : F, d (X.T f) • U f) (X.T i)) (fun m => ?_) (fun f hf => ?_)
      · refine matrix_linear_eq_zero_lem_338 X hV _ (fun x hx => ?_) (fun i => congrFun hy i)
        simp [core_arithmetic_eq_lem_3242 x hx, h_mem_hyp_302 _ x hx]
      · simp only [Derivation.sub_apply, sum_mem_lem_590, hUT, mul_sub, Finset.sum_sub_distrib, has_deriv_eq_lem_62 m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, h_le_hyp_4532 _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : F => h_step_hyp_40286 f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [matrix_linear_eq_lem_5150]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

theorem matrix_linear_eq_lem_6098 : IsMatrixLinearEqPred1118 := by
  intro hV G G' hG hL hC X g κ _ v hS h_supp_mem_hyp_54
  exact ⟨card_le_of_matrix_lem_2 X hV v h_supp_mem_hyp_54.1 h_supp_mem_hyp_54.2.1,
    fun a f hf => artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1000 hG g).2.1 (artin_galois_prop_lem_292 X hL hS v h_supp_mem_hyp_54 a f hf),
    fun c hc a => artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1000 hG g).2.1 (coeff_prop_of_poly_card_lem X hV hC hS v h_supp_mem_hyp_54 c hc a),
    fun μ A hA h_det_lt_hyp_2 => submodule_sum_iff_lem X hV hG hL hC hS v h_supp_mem_hyp_54 μ A hA h_det_lt_hyp_2⟩

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
