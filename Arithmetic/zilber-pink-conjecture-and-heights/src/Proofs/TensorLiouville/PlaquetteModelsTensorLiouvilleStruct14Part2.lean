module

public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasure372Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

lemma TensorLiouvilleStruct14 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, LinearRecurrenceNs152 (a · i)) → (∀ i, LinearRecurrenceNs152 (b · i)) → (∀ i, LinearRecurrenceNs152 (c · i)) → LinearRecurrenceNs152 ci →
    TensorLiouvilleNs122 (6 * n + 1) fun x => propIndicator (matrixDef_726 (c x) = matrixDef_726 (a x) + matrixDef_726 (b x) + (ci x).val) := by
  induction n with
  | zero =>
    exact fun _ _ _ hi => (tensor_liouville_eq_lem_718 hi hi hi fun i _ _ => 0 = i.val).mono le_rfl fun x => by
      simp [inj_sum_eq_lem_4]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Bool → F => x (Sum.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
    refine (((((tensor_liouville_eq_lem_718 (v false) ((ha 0).core_arithmetic_eq_lem_22754 Sum.inl) ((hb 0).core_arithmetic_eq_lem_22754 Sum.inl)
      fun y p q => y = p + q).core_arithmetic_eq_lem_264
      (tensor_liouville_eq_lem_718 (v false) (v true) ((ha 0).core_arithmetic_eq_lem_22754 Sum.inl) fun y z p => y = 0 → z = p)).core_arithmetic_eq_lem_264
      ((tensor_liouville_eq_lem_718 (v false) (v true) (hi.core_arithmetic_eq_lem_22754 Sum.inl) fun y z i => y = 1 → z = i).core_arithmetic_eq_lem_264
      (tensor_liouville_eq_lem_718 ((hc 0).core_arithmetic_eq_lem_22754 Sum.inl) (v false) (hi.core_arithmetic_eq_lem_22754 Sum.inl) fun r y i => r = y + i))).core_arithmetic_eq_lem_264
      (ih (fun i => (ha i.succ).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hb i.succ).core_arithmetic_eq_lem_22754 Sum.inl)
        (fun i => (hc i.succ).core_arithmetic_eq_lem_22754 Sum.inl) (v true))).elim
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0))
      fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ d : Fin (n + 1) → F, matrixDef_726 d = (d 0).val + 2 * matrixDef_726 fun i => d i.succ := fun d => by
      rw [inj_sum_eq_lem_4, inj_sum_eq_lem_4, Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool,
      cond]
    generalize (matrixDef_726 fun i => a x i.succ) = A, (matrixDef_726 fun i => b x i.succ) = B,
      (matrixDef_726 fun i => c x i.succ) = C, a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y,
      u true = z
    have k : ∀ p q i y z r : F, ((y = p + q ∧ (y = 0 → z = p)) ∧ (y = 1 → z = i) ∧ r = y + i) ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r = p + q + i := by decide
    have linear_recurrence_eq_lem_500 : ∀ p q i : F,
        (if p = q then p else i).val * 2 + (p + q + i).val = p.val + q.val + i.val := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    rw [h.2, ← (ZMod.val_injective _).eq_iff]
    have := linear_recurrence_eq_lem_500 p q i; have := ZMod.val_lt r; have := ZMod.val_lt (p + q + i)
    omega

def matrix_linear_le_lem_368 {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma abs_eq_lem_686 {J : Type} [Fintype J] (S : J → Prop) : matrix_linear_le_lem_368 S (card J) = #{j | S j} := by
  simp [matrix_linear_le_lem_368]

private lemma tensor_liouville_eq_lem_636 {J : Type} [Fintype J] (S : J → Prop) (t : Fin (card J)) :
    matrix_linear_le_lem_368 S (t + 1) = matrix_linear_le_lem_368 S t + if S ((Fintype.equivFin J).symm t) then 1 else 0 := by
  simp only [matrix_linear_le_lem_368, card_filter]
  rw [← Fintype.sum_ite_eq' ((Fintype.equivFin J).symm t) fun j => if S j then 1 else 0,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases hS : S j <;> simp only [hS, true_and, false_and, ite_false] <;> split_ifs <;> omega

lemma tensor_liouville_eq_lem_648 {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j))
    (hr : ∀ t k, LinearRecurrenceNs152 (r · t k)) :
    TensorLiouvilleNs122 ((card J + 1) * (6 * w + 1)) fun x =>
      propIndicator (∀ t, matrixDef_726 (r x t) = matrix_linear_le_lem_368 (act x · = 1) t) := by
  refine tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_780 (TensorLiouvilleStruct14 w (fun _ => LinearRecurrenceNs152.const 0) (fun _ => LinearRecurrenceNs152.const 0) (hr 0)
    (LinearRecurrenceNs152.const 0)) (card_eq_lem_458 fun t : Fin (card J) => TensorLiouvilleStruct14 w (hr t.castSucc) (fun _ => LinearRecurrenceNs152.const 0)
      (hr t.succ) (ha ((Fintype.equivFin J).symm t)))) fun x => core_arithmetic_eq_lem_7614 ?_)
    (by simp only [Fintype.card_fin]; nlinarith)
  have n0 : ∀ m, matrixDef_726 (fun _ : Fin m => (0 : F)) = 0 := fun m => by simp [inj_sum_eq_lem_4]
  have core_arithmetic_eq_lem_15176 : ∀ a : F, a.val = if a = 1 then 1 else 0 := by decide
  simp only [n0, ZMod.val_zero, add_zero]
  have c0 : matrix_linear_le_lem_368 (act x · = 1) 0 = 0 := by simp [matrix_linear_le_lem_368]
  constructor
  · exact fun h => ⟨(h 0).trans c0, fun t => by
      rw [h, h, Fin.val_succ, tensor_liouville_eq_lem_636, Fin.val_castSucc, core_arithmetic_eq_lem_15176]; split_ifs <;> rfl⟩
  · rintro ⟨h0, h⟩ t
    induction t using Fin.induction with
    | zero => rw [h0]; exact c0.symm
    | succ t ih => rw [h t, ih, Fin.val_succ, tensor_liouville_eq_lem_636, core_arithmetic_eq_lem_15176, Fin.val_castSucc]; split_ifs <;> rfl

lemma sum_eq_lem_48 {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → ConvexMeasureNs1494) :
    ∑ u : J → V, propIndicator ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) *
      G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose n hn using h
  symm
  refine Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j))
    (fun a b e => funext fun a' => ?_)
    _ _ (fun u hu => ?_) fun a => ?_
  · simpa [hn] using congrFun e (n a')
  · rw [core_arithmetic_eq_zero_lem_742, zero_mul]
    rintro ⟨h1, h2⟩
    refine hu ⟨fun a => u (n a), funext fun j => ?_⟩
    rcases hj : nm j with i | a
    · simp [hj, h2 j i hj]
    · simp [hj, h1 _ _ ((hn a).trans hj.symm)]
  · rw [core_arithmetic_eq_zero_lem_194, one_mul]
    exact ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩

private lemma prod_eq_of_sum_lem_10 {ι : Type} {s : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : IsTensorLiouvilleEqPred58 s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A)
      (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : ConvexMeasureNs1494) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (Sum.inl t),
    fun c => (rel c).elim id fun p => Empty.elim p.1,
    h1, h2, fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | ⟨t, _⟩
  · rfl
  · exact Empty.elim t

private lemma prod_eq_of_sum_lem_12 {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : IsTensorLiouvilleEqPred58 s Φ)
    (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A)
      (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : ConvexMeasureNs1494) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := prod_eq_of_sum_lem_10 h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hf : ∀ o, Function.invFun f (f o) = o := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun p => p.2.elim (Sum.inr (Function.invFun e p.1)) fun t =>
      (Function.invFun f p.1).elim (Sum.inr (Sum.inr ())) fun c => (arg c t).map id Sum.inl,
    fun c => if c ∈ Set.range f then
      (Function.invFun f c).elim (fun v => if v 0 = 0 then 1 else 0) rel
      else fun _ => 1, by simp; omega,
    fun a => ⟨(e a, none), by simp [Function.leftInverse_invFun e.injective a]⟩, fun x => ?_⟩
  rw [h3, sum_eq_lem_2580]
  refine sum_congr rfl fun a _ =>
    Eq.trans ?_ (Fintype.sum_eq_single (fun _ => 0) fun b hb => ?_).symm
  · rw [← prod_subset (subset_univ (univ.map f)) fun c _ hc => ?_, prod_map, Fintype.prod_option]
    · simp [hf, Sum.elim_map]
    · have : c ∉ Set.range f := by simpa using hc
      simp [this]
  · have : b () ≠ 0 := fun h => hb (funext fun _ => h)
    exact prod_eq_zero (mem_univ (f none)) (by simp [hf, this])

private lemma tensor_liouville_iff_lem_52 {G Q P A K : Type} (code : (G × P) ⊕ A ↪ (K → F)) (nm : G × Q → (G × P) ⊕ A)
    (u : G × Q → F) (x : G × P → F) :
    (∀ g j g' j', code (Sum.elim (fun q => nm (g, q)) (fun p => .inl (g, p)) j) =
        code (Sum.elim (fun q => nm (g', q)) (fun p => .inl (g', p)) j') →
      (fun _ : Unit => Sum.elim (fun q => u (g, q)) (fun p => x (g, p)) j) =
        fun _ => Sum.elim (fun q => u (g', q)) (fun p => x (g', p)) j') ↔
    (∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i := by
  simp only [code.injective.eq_iff, funext_iff, forall_const]
  refine ⟨fun h => ⟨fun j j' e => h j.1 (Sum.inl j.2) j'.1 (Sum.inl j'.2) e,
    fun j i e => h j.1 (Sum.inl j.2) i.1 (Sum.inr i.2) e⟩, ?_⟩
  rintro ⟨h1, h2⟩ g (q | p) g' (q' | p') e
  · exact h1 _ _ e
  · exact h2 _ _ e
  · exact (h2 _ _ e.symm).symm
  · exact congrArg x (Sum.inl_injective e)

private lemma artin_galois_eq_lem_1960 (ρ : (Fin 3 → F) → SignType) (y : Fin 3 → F) :
    ∏ core_arithmetic_eq_lem_9548 : (Fin 3 → F) × SignType, (if (propIndicator (ρ core_arithmetic_eq_lem_9548.1 = core_arithmetic_eq_lem_9548.2) : F) = 1 then
      ((if y = core_arithmetic_eq_lem_9548.1 then core_arithmetic_eq_lem_9548.2 else 1 : SignType) : ConvexMeasureNs1494) else 1) = (ρ y : ConvexMeasureNs1494) := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single y fun v core_arithmetic_eq_lem_15176 =>
      prod_eq_one fun sg _ => by simp [Ne.symm core_arithmetic_eq_lem_15176],
    Fintype.prod_eq_single (ρ y) fun sg hsg => by simp [propIndicator, Ne.symm hsg]]
  simp [propIndicator]

theorem tensor_liouville_eq_lem_526 : TensorLiouvilleStruct44 := tensor_liouville_eq_lem_424
theorem tensor_liouville_eq_lem_876 : IsTensorLiouvilleLePred2 := core_arithmetic_eq_lem_12736
theorem tensor_liouville_eq_lem_704 : CoreArithmeticNs66 := fun ι J Kv _ _ σ n act val out matrix_eq_zero_lem_168 ha core_arithmetic_eq_lem_15176 ho => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e := Fintype.equivFin J
  have polynomial_rings_eq_lem_2330 : ∀ {α β γ : Type} {f f' : α → γ} {g g' : β → γ},
      Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
    ⟨fun h => ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h2 := Nat.one_le_two_pow (n := σ)
  have hN : card J < 2 ^ (σ + 1) := by rw [pow_succ]; omega
  have core_arithmetic_prop_lem_2620 : ∀ i : Fin n, (i : ℕ) < 2 ^ (σ + 1) := fun i => by have := i.isLt; rw [pow_succ]; omega
  have hl : ∀ j, (e j : ℕ) + 1 < 2 ^ (σ + 1) := fun j => by have := (e j).isLt; omega
  have h_step_hyp_20272 : ∀ {m}, m < 2 ^ (σ + 1) → matrixDef_726 (normDef_18 (σ + 1) m) = m := abs_le_lem_134
  have artin_galois_mem_lem_416 : ∀ {m m'}, m < 2 ^ (σ + 1) → m' < 2 ^ (σ + 1) → normDef_18 (σ + 1) m = normDef_18 (σ + 1) m' →
      m = m' := fun h h' e => (h_step_hyp_20272 h).symm.trans ((congrArg matrixDef_726 e).trans (h_step_hyp_20272 h'))
  have witt_subspace_ne_zero_lem_48 : ∀ j, normDef_18 (σ + 1) (e j + 1) ≠ 0 := fun j h => by
    have := congrArg matrixDef_726 h; rw [h_step_hyp_20272 (hl j)] at this; simp [inj_sum_eq_lem_4] at this
  have PolynomialRingsNs244 := tensor_liouville_eq_lem_648 (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (w := σ + 1)
    (fun j => (ha j).core_arithmetic_eq_lem_22754 Sum.inl) fun t k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (Sum.inl (t, k)))
  have BinaryPolynomial := card_eq_lem_458 fun i : Fin n => TensorLiouvilleNs80.TensorLiouvilleStruct24 (σ + 1)
    (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (fun k => LinearRecurrenceNs152.const (normDef_18 (σ + 1) i k))
    (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (Sum.inl (Fin.last _, k)))) (LinearRecurrenceNs152.const 0)
    (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (Sum.inr i)))
  have MatrixLinearNs1854 := card_eq_lem_458 fun p : Fin n × Kv =>
    tensor_liouville_eq_lem_718 (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n))
    (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (Sum.inr p.1))) ((ho p.1 p.2).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (Sum.inr p.1)))
    fun f o _ => f ≠ 1 → o = 0
  refine tensor_liouville_eq_lem_548 ((((PolynomialRingsNs244.core_arithmetic_eq_lem_264 BinaryPolynomial).core_arithmetic_eq_lem_264 MatrixLinearNs1854).core_arithmetic_eq_lem_264
    (core_arithmetic_eq_lem_12736 _ (J ⊕ Fin n) (Fin (σ + 1) ⊕ Fin (σ + 1)) Kv σ
      (fun y => Sum.elim (fun j => Sum.elim (fun k => y (Sum.inr (Sum.inl ((e j).castSucc, k))))
        (if act (fun i => y (Sum.inl i)) j = 1 then 0 else normDef_18 (σ + 1) (e j + 1)))
        fun i : Fin n => Sum.elim (normDef_18 (σ + 1) i) 0)
      (fun y => Sum.elim (val fun i => y (Sum.inl i)) (out fun i => y (Sum.inl i)))
      (by simpa using matrix_eq_zero_lem_168) (by
        rintro (j | i) (k | k)
        exacts [LinearRecurrenceNs152.polynomialRingsDef_42 _, ((ha j).core_arithmetic_eq_lem_22754 Sum.inl).map fun a =>
          (if a = 1 then 0 else normDef_18 (σ + 1) (e j + 1)) k, LinearRecurrenceNs152.const _, LinearRecurrenceNs152.const _])
      (by rintro (j | i) k; exacts [(core_arithmetic_eq_lem_15176 j k).core_arithmetic_eq_lem_22754 _, (ho i k).core_arithmetic_eq_lem_22754 _]))).elim
    (fun x => Sum.elim (fun p => normDef_18 (σ + 1) (matrix_linear_le_lem_368 (act x · = 1) p.1) p.2) fun i : Fin n =>
      propIndicator ((i : ℕ) < matrix_linear_le_lem_368 (act x · = 1) (card J))) fun x b => ?_) ?_
  · obtain ⟨r, fl, rfl⟩ : ∃ r fl, b = Sum.elim r fl := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, Prod.forall, polynomial_rings_eq_lem_2330]
    have cl : ∀ t, matrix_linear_le_lem_368 (act x · = 1) t < 2 ^ (σ + 1) := fun t => (card_le_univ _).trans_lt hN
    have h_step_hyp_44088 : ∀ j, artinGaloisDef_56 (act x · = 1) j = matrix_linear_le_lem_368 (act x · = 1) (e j) := fun j => rfl
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr : r = fun p => normDef_18 (σ + 1) (matrix_linear_le_lem_368 (act x · = 1) p.1) p.2 := funext fun p =>
        congrFun (inj_eq_lem_192 ((h1 p.1).trans (h_step_hyp_20272 (cl _)).symm)) p.2
      have hfl : fl = fun i : Fin n => propIndicator ((i : ℕ) < matrix_linear_le_lem_368 (act x · = 1) (card J)) :=
        funext fun i => by rw [core_arithmetic_iff_lem_458, h2, h1, h_step_hyp_20272 (core_arithmetic_prop_lem_2620 i), Fin.val_last]
      refine ⟨⟨hr, hfl⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < matrix_linear_le_lem_368 (act x · = 1) (card J)
      · obtain ⟨j, hS, hj⟩ := tensor_liouville_exists_of_abs_lem (by rwa [abs_eq_lem_686] at hi)
        have := h4 (Sum.inl j) (Sum.inr i) (by simp [hS, hr, ← hj, h_step_hyp_44088])
        rw [← hj, tensor_liouville_exists_lem_44 (S := (act x · = 1)) hS]; exact this.symm
      · rw [tensor_liouville_eq_zero_of_abs_lem_2 (by rw [← abs_eq_lem_686]; exact not_lt.1 hi)]
        exact funext fun k => h3 i k (by simp [hfl, hi])
    · rintro ⟨⟨rfl, rfl⟩, ho⟩
      dsimp only
      refine ⟨⟨⟨fun t => h_step_hyp_20272 (cl _), fun i => ?_⟩, fun i k h => ?_⟩, ?_⟩
      · rw [h_step_hyp_20272 (core_arithmetic_prop_lem_2620 i), h_step_hyp_20272 (cl _), Fin.val_last]; exact core_arithmetic_iff_lem_458.1 rfl
      · rw [ho i, tensor_liouville_eq_zero_of_abs_lem_2 (by rw [← abs_eq_lem_686]; exact not_lt.1 fun hi => h (by simp [hi]))]; rfl
      rintro (j | i) (j' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr, polynomial_rings_eq_lem_2330] at he ⊢
      · by_cases hS : act x j = 1 <;> by_cases hS' : act x j' = 1 <;>
          simp only [hS, hS', ite_true, ite_false] at he
        · obtain rfl := tensor_liouville_lt_lem_4 (S := (act x · = 1)) hS hS' (artin_galois_mem_lem_416 (cl _) (cl _) he.1); rfl
        · exact absurd he.2.symm (witt_subspace_ne_zero_lem_48 j')
        · exact absurd he.2 (witt_subspace_ne_zero_lem_48 j)
        · obtain rfl := e.injective (Fin.ext (by simpa using artin_galois_mem_lem_416 (hl j) (hl j') he.2)); rfl
      · have hS : act x j = 1 := by by_contra hS; simp [hS] at he; exact witt_subspace_ne_zero_lem_48 j he.2
        rw [ho, ← artin_galois_mem_lem_416 (cl _) (core_arithmetic_prop_lem_2620 i') (by simpa [hS] using he.1), ← h_step_hyp_44088,
          tensor_liouville_exists_lem_44 (S := (act x · = 1)) hS]
      · have hS : act x j' = 1 := by by_contra hS; simp [hS] at he; exact witt_subspace_ne_zero_lem_48 j' he.2.symm
        rw [ho, artin_galois_mem_lem_416 (core_arithmetic_prop_lem_2620 i) (cl _) (by simpa [hS] using he.1), ← h_step_hyp_44088,
          tensor_liouville_exists_lem_44 (S := (act x · = 1)) hS]
      · rw [Fin.ext (artin_galois_mem_lem_416 (core_arithmetic_prop_lem_2620 i) (core_arithmetic_prop_lem_2620 i') he.1)]
  · have hQ : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hs : (card J + 1) * (σ + 1) + n + (card J + 1) * (6 * (σ + 1) + 1) +
        n * (5 * (σ + 1) + 1) + n * card Kv ≤ 20 * ((card J + n) * (card Kv + σ + 1)) := by
      nlinarith [Nat.mul_le_mul_right σ hn, Nat.mul_le_mul_right (card Kv) hn]
    have hb : 1000 * (card J + n) * (2 * (σ + 1) + card Kv + 1) * (σ + 1) ^ 2 ≤
        1000 * (card J + n) * (3 * (card Kv + σ + 1)) * (σ + 1) ^ 2 := by gcongr; omega
    have hP : (card J + n) * (card Kv + σ + 1) ≤ (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hQ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2)]
theorem tensor_liouville_eq_lem_754 : CoreArithmeticNs46 := fun P _ T s σ hσ hT => by
  have hsg : Fintype.card SignType = 3 := rfl
  obtain ⟨h_step_hyp_10594, hc1, norm_le_lem_26⟩ := abs_lt_lem_260 (((Fin T ⊕ ((Fin (s + 1) × (Fin 3 → F) × SignType) ⊕
      (((Fin (s + 1) × Option (Fin 3)) ⊕ P) × Fin (σ + T)))) ⊕ P) ⊕ (Fin (s + 1) × Option (Fin 3)))
    _ (Fin (σ + T)) Unit (σ + 2) T (fun i => Sum.inl (Sum.inl (Sum.inl i)))
    (fun w j k => w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (j, k))))))
    (fun w j _ => Sum.elim (fun q => w (Sum.inr q)) (fun p => w (Sum.inl (Sum.inr p))) j)
    (by simp [pow_add]; omega) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun j _ => by cases j <;> exact LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine ⟨_, inferInstance, _, ?_, tensor_liouville_eq_lem_788.mono (tensor_liouville_eq_lem_788.sum (tensor_liouville_eq_lem_788.mul hc1 (tensor_liouville_eq_lem_788.loc (card_prod_eq_lem_10 fun i =>
    card_prod_eq_lem_10 fun core_arithmetic_eq_lem_9548 : (Fin 3 → F) × SignType => tensor_liouville_eq_lem_942 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (Sum.inl (Sum.inr
      (Sum.inl (i, core_arithmetic_eq_lem_9548)))))) (Sum.elim (fun t => Sum.inr (i, some t)) fun _ => Sum.inr (i, none))
      (Sum.inl fun y => if y = core_arithmetic_eq_lem_9548.1 then core_arithmetic_eq_lem_9548.2 else 1))))) ?_, fun Φ hΦ => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, hsg]
    nlinarith [Nat.mul_le_mul_left (σ + T) (show 1 ≤ s + card P + 1 by omega)]
  · have hX : 1 ≤ (σ + T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have PolynomialRingsNs1186 : 1000 * ((s + 1) * 4 + card P) * (σ + T + 2) * (σ + T + 3) ^ 2 ≤
        72000 * ((s + card P + 1) * (σ + T + 1) ^ 3) :=
      calc _ ≤ 1000 * (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by
            gcongr <;> omega
        _ = _ := by ring
    have MatrixLinearNs1124 : s + 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hX)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, Fintype.card_unit, hsg]
    nlinarith [Nat.zero_le ((s + card P + 1) * (σ + T + 1) ^ 3)]
  obtain ⟨A, _, nm, rel, hA, hnm, h_step_hyp_17968⟩ := prod_eq_of_sum_lem_12 (S := BitHypercube T × Fin (s + 1)) hΦ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.one_le_two_pow (n := T)])
  obtain ⟨code⟩ : Nonempty ((BitHypercube T × P) ⊕ A ↪ BitHypercube (σ + T)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        pow_add]
      nlinarith [Nat.one_le_two_pow (n := T),
        Nat.mul_le_mul_left (2 ^ T) (show card P + s + 1 ≤ 2 ^ σ by omega)])
  refine ⟨fun g => Sum.elim (fun i => g i) (Sum.elim
    (fun q => (propIndicator (rel (g, q.1) q.2.1 = q.2.2) : F)) fun q =>
      code (Sum.elim (fun o => nm ((g, o.1), o.2)) (fun p => Sum.inl (g, p)) q.1) q.2),
    fun x => ?_⟩
  rw [h_step_hyp_17968]
  refine Eq.trans ?_ (sum_eq_lem_48
    (fun p : BitHypercube T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2))
    (fun a => let ⟨j, hj⟩ := hnm a; ⟨(j.1.1, j.1.2, j.2), hj⟩) (fun p => x p.1 p.2) fun u =>
      ∏ c : BitHypercube T × Fin (s + 1), ((rel c fun t => u (c.1, c.2, t) : SignType) : ConvexMeasureNs1494))
  rw [← sum_eq_lem_208]
  refine sum_congr rfl fun u _ => ?_
  rw [norm_le_lem_26 _ ?_, show ∀ f : BitHypercube T × Fin (s + 1) → ConvexMeasureNs1494, ∏ c, f c = ∏ g, ∏ i, f (g, i) from
    fun f => Fintype.prod_prod_type f]
  · exact congrArg₂ (· * ·) (core_arithmetic_eq_lem_7614 (tensor_liouville_iff_lem_52 code
      (fun p : BitHypercube T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2)) u
      fun p => x p.1 p.2)) (prod_congr rfl fun g _ => prod_congr rfl fun i _ => artin_galois_eq_lem_1960 _ _)
  · exact fun g i => rfl
theorem matrixMatrixDef_14 : ProdStruct10 := tensor_liouville_eq_lem_788

end
end PlacedTensorLiouville.PlaquetteModels
