import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly33
import Proofs.MvPolynomial.MvpolyMatrixDet19
import Proofs.NumberField.NumberFieldMvpolyMatrixEq11
import Proofs.MvPolynomial.MvpolyCard2
set_option autoImplicit false

namespace AuxNs6005.P
end AuxNs6005.P
namespace AuxNs3345.P
open AuxNs6005 AuxNs6005.P
variable [AuxNs51]
open MvPolynomial hiding funext
open aux_sym_10583 AuxNs AuxNs5267 AuxNs3482 aux_sym_5167.V.aux_sym_7037 AuxNs3482.C.AuxNs1804 Finset
noncomputable section
attribute [local irreducible] AuxNs3482.aux_sym_8248
variable {A B : Type} {M e : ℕ}
theorem eq_of_ring_hom_lem_178 [CommRing A] [CommRing B] (φ : A →+* B) (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) :
    φ (aux_sym_403 c x) = aux_sym_403 (fun μ => φ (c μ)) fun l => φ (x l) := by
  simp only [aux_sym_403, map_sum, map_mul, apply_ite φ, map_prod, map_pow, map_zero]
theorem alg_hom_aeval_eq_lem_19 [Field A] [CommRing B] [Algebra A B] (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → B) :
    aeval x (C.aux_sym_7649 c) = aux_sym_403 (fun μ => algebraMap A B (c μ)) x := by
  simp only [C.aux_sym_7649, aux_sym_403, aux_sym_10004.aux_sym_6281, map_sum, map_smul, Algebra.smul_def, apply_ite (aeval x), map_prod, map_pow, map_zero, aeval_X,
    map_mul, AlgHom.commutes]
theorem aux_lem_32106 [Field A] (c : (Fin (M + 1) → Fin (e + 1)) → A) : (C.aux_sym_7649 c).IsHomogeneous e :=
  (homogeneousSubmodule _ A e).sum_mem fun μ _ => (homogeneousSubmodule _ A e).smul_mem _ (aux_sym_10004.aux_lem_21225 μ)
theorem aux_le_lem_5927 [Field A] (O : ValuationSubring A) {c : (Fin (M + 1) → Fin (e + 1)) → A} (h : ∀ μ, c μ ∈ O) (x : Fin (M + 1) → A) :
    O.valuation (aux_sym_403 c x) ≤ aux_sym_9734 O x ^ e := O.valuation.map_sum_le fun μ _ => by
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h μ))).trans ?_
  split_ifs with q
  · rw [map_prod]
    exact (prod_le_prod fun l _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (AuxStruct286.aux_le_lem_3050 O x l) _)).trans_eq
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ q))
  · exact (map_zero _).trans_le zero_le
theorem aux_eq_lem_12675 [Field A] {ι : Type} [Fintype ι] [Nonempty ι] (O : ValuationSubring A) (x : ι → A) : ∃ i, aux_sym_9734 O x = O.valuation (x i) :=
  (exists_mem_eq_sup univ univ_nonempty fun i => O.valuation (x i)).imp fun _ h => h.2

section
variable {σ τ τ' : Type} [Fintype τ] [Fintype τ'] {j m : ℕ} {P Q : MvPolynomial σ ℤ}
def aux_sym_7419 (j m : ℕ) (P : MvPolynomial σ ℤ) : Prop := aux_sym_388 (T j m) P
theorem aux_decl_728 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a + b ≤ T (j + 1) m := aux_decl_769 1 j ((Le.aux_decl_256 p).add (Le.aux_decl_256 q))
theorem aux_decl_118 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a * b ≤ T (j + 1) m := aux_decl_769 1 j ((Le.aux_decl_256 p).mul (Le.aux_decl_256 q))
theorem aux_lem_7976 {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a ^ b ≤ T (j + 2) m := aux_decl_769 2 j ((Le.aux_decl_256 p).pow (Le.aux_decl_256 q))
theorem aux_decl_148 {a : ℕ} (h : a ≤ m + 65536 := by omega) : a ≤ T j m := h.trans (aux_le_lem_8309 j _)
theorem aux_sym_7419.up {i : ℕ} (p : aux_sym_7419 j m P) (h : j ≤ i := by omega) : aux_sym_7419 i m P := aux_lem_6453 (aux_le_lem_5015 h le_rfl) p
theorem aux_lem_4625 (i : σ) : aux_sym_7419 j m (X i) := aux_lem_6453 aux_decl_148 (mvpoly_lem_228 i)
theorem aux_lem_5812 : aux_sym_7419 j m (1 : MvPolynomial σ ℤ) := aux_lem_6453 zero_le mvpoly_lem_108
theorem aux_sym_7419.mul (p : aux_sym_7419 j m P) (q : aux_sym_7419 j m Q) : aux_sym_7419 (j + 1) m (P * Q) := aux_lem_6453 (aux_decl_728 le_rfl le_rfl) (aux_lem_18098 p q)
theorem aux_sym_7419.aux_sym_60 (p : aux_sym_7419 j m P) (q : aux_sym_7419 j m Q) : aux_sym_7419 (j + 1) m (P - Q) := aux_lem_6453 (aux_decl_728 le_rfl aux_decl_148) (aux_lem_22836 p q)
theorem aux_sym_7419.pow (p : aux_sym_7419 j m P) {n : ℕ} (h : n ≤ T j m) : aux_sym_7419 (j + 1) m (P ^ n) := aux_lem_6453 (aux_decl_118 h le_rfl) (aux_lem_20122 p n)
theorem sum_lem_37 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, aux_sym_7419 j m (f i)) : aux_sym_7419 (j + 1) m (∑ i, f i) :=
  aux_lem_6453 (aux_decl_728 le_rfl h) (card_sum_of_mvpoly_lem_3 p).1
theorem prod_lem_79 {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, aux_sym_7419 j m (f i)) : aux_sym_7419 (j + 1) m (∏ i, f i) :=
  aux_lem_6453 (aux_decl_118 h le_rfl) (card_sum_of_mvpoly_lem_3 p).2
theorem det_lem_48 [DecidableEq τ] {f : τ → τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i l, aux_sym_7419 j m (f i l)) :
    aux_sym_7419 (j + 2) m (Matrix.of f).det := aux_lem_6453 (aux_decl_118 (aux_decl_548 h) (aux_decl_728 le_rfl h)) (det_card_of_mvpoly_lem_2 p)
theorem aux_sym_2132 {n : ℕ} (h : n ≤ m + 65536 := by omega) : Fintype.card (Fin n) ≤ T j m := (Fintype.card_fin n).trans_le (aux_decl_148 h)
theorem aux_sym_7069 [DecidableEq τ] (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ → τ') ≤ T (j + 2) m :=
  Fintype.card_fun.trans_le (aux_lem_7976 q p)
theorem aux_sym_3026 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ × τ') ≤ T (j + 1) m :=
  (Fintype.card_prod _ _).trans_le (aux_decl_118 p q)
theorem aux_sym_8898 (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ ⊕ τ') ≤ T (j + 1) m :=
  Fintype.card_sum.trans_le (aux_decl_728 p q)
theorem card_option_le_lem_3 (p : Fintype.card τ ≤ T j m) : Fintype.card (Option τ) ≤ T (j + 1) m := Fintype.card_option.trans_le (aux_decl_728 p aux_decl_148)
theorem card_le_lem_39 {ρ : Fin 2 → Type} [∀ a, Fintype (ρ a)] (p : ∀ a, Fintype.card (ρ a) ≤ T j m) : Fintype.card (Σ a, ρ a) ≤ T (j + 1) m :=
  (Fintype.card_sigma.trans (Fin.sum_univ_two _)).trans_le (aux_decl_728 (p 0) (p 1))
theorem of_mvpoly_lem_30 (h : M ≤ m) (h' : e ≤ m + 9) {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ ℤ} {x : Fin (M + 1) → MvPolynomial σ ℤ}
    (p : ∀ μ, aux_sym_7419 j m (c μ)) (q : ∀ l, aux_sym_7419 j m (x l)) : aux_sym_7419 (j + 4) m (aux_sym_403 c x) := sum_lem_37 (aux_sym_7069 (j := j + 1) aux_sym_2132 aux_sym_2132) fun μ =>
  aux_sym_7419.mul (j := j + 2) (p μ).up (by
    split_ifs
    exacts [prod_lem_79 aux_sym_2132 fun l => (q l).pow (aux_decl_148 (by have := (μ l).2; omega)), aux_sym_4556])
end

theorem aux_le_lem_3903 {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → aux_sym_7787) (y : ι' → aux_sym_7787) :
    aux_decl_372 (fun p : ι × ι' => x p.1 * y p.2) ≤ aux_decl_372 x + aux_decl_372 y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, aux_sym_10840]
    exact add_nonneg (aux_le_lem_7207 _) (aux_le_lem_7207 _)
  · exact (aux_eq_lem_14068 (not_or.1 h).1 (not_or.1 h).2).le
theorem sum_le_lem_290 {ι : Type} [Fintype ι] (d : ℕ) (v : Fin d → ι → aux_sym_7787) : aux_decl_372 (fun J : Fin d → ι => ∏ s, v s (J s)) ≤ ∑ s, aux_decl_372 (v s) := by
  induction d with
  | zero => exact ((congrArg aux_decl_372 (funext fun J => Fin.prod_univ_zero _)).trans (aux_sym_10840 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show (fun J : Fin (d + 1) → ι => ∏ s, v s (J s)) = (fun p : ι × (Fin d → ι) => v 0 p.1 * ∏ s : Fin d, v s.succ (p.2 s)) ∘
      fun J => (J 0, fun s => J s.succ) from funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (AuxNs223.aux_le_lem_6177 _ _).trans ((aux_le_lem_3903 (v 0) fun J : Fin d → ι => ∏ s : Fin d, v s.succ (J s)).trans
      (add_le_add le_rfl (ih fun s => v s.succ)))
theorem option_sum_le_lem_4 {d : ℕ} (b : Fin d → aux_sym_7787) : aux_decl_372 (fun o : Option (Fin d) => o.elim 1 b) ≤ ∑ s, aux_decl_372 ![1, b s] := by
  refine le_trans (le_of_eq (congrArg aux_decl_372 (funext fun o => ?_))) ((AuxNs223.aux_le_lem_6177 _ fun (o : Option (Fin d)) s =>
    if o = some s then 1 else 0).trans (sum_le_lem_290 d fun s => ![1, b s]))
  cases o <;> simp [apply_ite (Matrix.vecCons (1 : aux_sym_7787) _)]
theorem aux_le_lem_2351 {ι : Type} [Fintype ι] (t : aux_sym_7787) (x : ι → aux_sym_7787) : aux_decl_372 (t • x) ≤ aux_decl_372 x := by
  rcases eq_or_ne t 0 with rfl | h
  exacts [(congrArg aux_decl_372 (zero_smul _ _)).trans_le ((aux_sym_10840 0).trans_le (aux_le_lem_7207 x)), (aux_eq_lem_2850 x h).le]

variable {κ δ k j G m : ℕ} {U : ℝ} {D : aux_sym_9860 M κ δ} (R : aux_sym_9034 D k j G U)
theorem aux_eq_lem_13234 {x : auxDef_7064 M} (h : x ∈ D.P G) {l} (z : x l ≠ 0) : ∃ y : Fin (M + 1) → auxDef_177, y l = 1 ∧ (fun l => (y l : aux_sym_7787)) ∈ D.P G ∧
    x = x l • fun l => (y l : aux_sym_7787) := by
  choose q hq using h.2.2.1
  have e : (fun i => ((q i / q l : auxDef_177) : aux_sym_7787)) = (x l)⁻¹ • x := funext fun i => by
    rw [Pi.smul_apply, hq i, hq l, smul_eq_mul, ← div_eq_inv_mul]; rfl
  refine ⟨fun i => q i / q l, div_self fun c => z (by rw [hq, c]; rfl), ⟨e ▸ smul_ne_zero (inv_ne_zero z) h.1,
    e ▸ aux_sym_9861.aux_le_lem_1979 D.hom h.2.1 _, fun i => ⟨_, rfl⟩, ?_⟩, by rw [e, smul_inv_smul₀ z]⟩
  rw [e]
  exact D.aux_lem_5355 (inv_ne_zero z) h.2.2.2
theorem aux_eq_lem_9006 [CommRing A] [CommRing B] (φ : A →+* B) (b : Fin R.s → A) (ν : ℕ) (x : Fin (M + 1) → A) :
    φ ∘ (fun x l => aux_sym_403 (b ∘ R.f l) x)^[ν] x = (fun x l => aux_sym_403 ((φ ∘ b) ∘ R.f l) x)^[ν] (φ ∘ x) :=
  ν.rec rfl fun ν i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i]
    exact funext fun _ => eq_of_ring_hom_lem_178 φ _ _
theorem eq_of_ring_hom_lem_360 [CommRing A] [CommRing B] (φ : A →+* B) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) :
    φ (aux_sym_212 R w ν v o) = aux_sym_212 R w ν (φ ∘ v) o := by
  simp only [aux_sym_212, map_mul, map_pow, map_prod]
  exact congrArg₂ _ (congrArg (· ^ _) (o.1.rec (map_one φ) fun _ => rfl)) (prod_congr rfl fun i _ =>
    congrArg (· ^ w) (congrFun (aux_eq_lem_9006 R φ (v ∘ .inl) ν _) _))
theorem aeval_eq_lem_8 [CommRing A] [Algebra ℤ A] (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) : aeval (R := ℤ) v (aux_sym_212 R w ν X o) = aux_sym_212 R w ν v o :=
  (eq_of_ring_hom_lem_360 R (aeval v : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom w ν X o).trans (congrArg (aux_sym_212 R w ν · o) (funext (aeval_X v)))
attribute [local irreducible] aux_sym_7419 aux_sym_403 in
theorem aux_lem_6824 {n w ν : ℕ} (h : M + δ ≤ n) (h' : R.s ≤ n) (q : m ≤ n) (q' : ν ≤ n) (hw : w ≤ T 3 n) (o) :
    aux_sym_7419 (4 * ν + 7) n (aux_sym_212 R (m := m) w ν X o) := by
  obtain ⟨v, e, p⟩ : ∃ v : Fin R.s ⊕ Fin m × Fin (M + 1) → MvPolynomial _ ℤ, X = v ∧ ∀ a l, aux_sym_7419 a n (v l) := ⟨X, rfl, fun _ => aux_lem_4625⟩
  have aux_sym_5336 : ∀ ν i l, aux_sym_7419 (4 * ν + 3) n ((fun x l => aux_sym_403 (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) l) := fun ν i => by
    induction ν with
    | zero => exact fun _ => p _ _
    | succ ν ih =>
      intro l
      rw [Function.iterate_succ_apply']
      exact (of_mvpoly_lem_30 (c := v ∘ .inl ∘ R.f l) (by omega) (by omega) (fun _ => p _ _) ih).up
  have aux_sym_5555 : aux_sym_7419 3 n (o.1.elim 1 (v ∘ .inl)) := by
    cases o.1
    exacts [aux_lem_5812, p _ _]
  have aux_sym_3657 : (R.s + 1) * δ ^ ν ≤ T 3 n := aux_decl_118 (j := 2) aux_decl_148 (aux_lem_7976 (j := 0) aux_decl_148 aux_decl_148)
  have aux_sym_9236 := prod_lem_79 (τ := Fin m) aux_sym_2132 fun i => (aux_sym_5336 ν i (o.2 i)).pow (aux_decl_548 hw)
  rw [e, aux_sym_212]
  exact (((aux_sym_5555.pow aux_sym_3657).up (i := 4 * ν + 3 + 1 + 1)).mul aux_sym_9236).up
theorem prod_lem_94 [Field A] (O : ValuationSubring A) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) : aux_sym_9734 O (aux_sym_212 R w ν v) =
    max 1 (aux_sym_9734 O (v ∘ .inl)) ^ ((R.s + 1) * δ ^ ν) * ∏ i, aux_sym_9734 O ((fun x l => aux_sym_403 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l))) ^ w := by
  rw [← aux_sym_7320.option_eq_lem_8]
  obtain ⟨o, p⟩ := aux_eq_lem_12675 O fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)
  choose J q using fun i => aux_eq_lem_12675 O ((fun x l => aux_sym_403 (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l)))
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (le_trans (le_of_eq ?_) (AuxStruct286.aux_le_lem_3050 O _ (o, J))) <;>
    simp only [aux_sym_212, map_mul, map_pow, map_prod]
  · exact mul_le_mul' (pow_le_pow_left' (AuxStruct286.aux_le_lem_3050 O (fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)) u.1) _)
      (prod_le_prod fun i _ => pow_le_pow_left' (AuxStruct286.aux_le_lem_3050 O _ _) _)
  · rw [p, prod_congr rfl fun i _ => congrArg (· ^ w) (q i)]
theorem aux_eq_lem_9448 {k' G' : ℕ} (ok : D.AuxNs149 k' G') {x : auxDef_7064 M} (ν : ℕ) : ∀ n, x ∈ D.P (δ ^ ν * n) → ∃ c : aux_sym_7787, ∃ y ∈ D.P n,
    (fun x l => aux_sym_403 ((fun i => (R.b i : aux_sym_7787)) ∘ R.f l) x)^[ν] x = c • y := by
  obtain ⟨a, -, sp⟩ := R.sp
  refine ν.rec (fun n h => ⟨1, x, D.aux_sym_19 (by simp) h, (one_smul _ _).symm⟩) fun ν ih n h => ?_
  obtain ⟨c, y, p, e⟩ := ih (δ * n) (by rwa [← mul_assoc, ← pow_succ])
  obtain ⟨t, q⟩ := ok.next p
  refine ⟨a * c ^ δ * t⁻¹, _, q, ?_⟩
  rw [Function.iterate_succ_apply', e, smul_smul, inv_mul_cancel_right₀ fun z => q.1 (by rw [z, zero_smul]), mul_smul,
    ← aux_sym_9861.aux_eq_lem_140 D.aux_sym_2222]
  refine funext fun l => ?_
  have := RingHom.mem_ker.1 (aux_sym_9861.aux_le_lem_1979 D.hom p.2.1 c (sp l).1)
  rw [map_sub, map_mul, aeval_C, sub_eq_zero, alg_hom_aeval_eq_lem_19] at this
  exact this
theorem aux_sym_5331 {k' G' : ℕ} (ok : D.AuxNs149 k' G') {z : Fin (M + 1) → auxDef_177} (h : (fun l => (z l : aux_sym_7787)) ∈ D.P m) (O : ValuationSubring auxDef_177)
    (hb : ∀ l, R.b l ∈ O) (ν : ℕ) : aux_sym_9734 O ((fun x l => aux_sym_403 (R.b ∘ R.f l) x)^[ν] z) = aux_sym_9734 O z ^ δ ^ ν := by
  refine ν.rec (pow_one _).symm fun ν ih => ?_
  obtain ⟨c, y, p, e⟩ := aux_eq_lem_9448 R ok ν 0 (D.aux_sym_19 m.zero_le h)
  replace e := (aux_eq_lem_9006 R (algebraMap auxDef_177 aux_sym_7787) R.b ν z).trans e
  rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
  generalize (fun x l => aux_sym_403 (R.b ∘ R.f l) x)^[ν] z = u at e
  refine le_antisymm (Finset.sup_le fun l _ => aux_le_lem_5927 O (fun _ => hb _) u) ?_
  obtain ⟨i, q⟩ := aux_eq_lem_12675 O u
  have := RingHom.mem_ker.1 ((e ▸ aux_sym_9861.aux_le_lem_1979 D.hom p.2.1 c) (R.sp.choose_spec.2 i).2)
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, alg_hom_aeval_eq_lem_19, sub_eq_zero] at this
  replace : u i ^ (R.t + δ) = ∑ l, aux_sym_403 (R.b ∘ R.c i l) u * aux_sym_403 (R.b ∘ R.f l) u := (algebraMap auxDef_177 aux_sym_7787).injective (by
    simp only [map_sum, map_mul, map_pow, eq_of_ring_hom_lem_178]; exact this)
  rcases eq_or_ne (aux_sym_9734 O u) 0 with c | c
  · rw [c, zero_pow (by have := D.two; omega)]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 c) R.t)
  refine ((pow_add _ _ _).symm.trans ((congrArg (· ^ _) q).trans ((map_pow _ _ _).symm.trans (congrArg _ this)))).trans_le
    (O.valuation.map_sum_le fun l _ => (map_mul _ _ _).trans_le (mul_le_mul' (aux_le_lem_5927 O (fun _ => hb _) u) ?_))
  exact AuxStruct286.aux_le_lem_3050 O (fun l => aux_sym_403 (R.b ∘ R.f l) u) l

end
end AuxNs3345.P
