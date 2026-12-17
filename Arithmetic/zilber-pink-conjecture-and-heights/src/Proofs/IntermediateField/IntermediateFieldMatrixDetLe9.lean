import Proofs.MvPolynomial.MvpolyMatrixFinrank26
import Proofs.Norm.NormLe3
import Proofs.General.AuxLeLemmas198
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly158

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729
open AuxNs924 Matrix
variable {F : ℕ → ℕ} (g : AuxStruct114 F) {R : ℕ}
include g
theorem AuxStruct114.aux_sym_3 (R : ℕ) : R ≤ F R := (AuxNs4961.aux_sym_151 le_rfl).trans (g.le R)
theorem AuxStruct114.aux_sym_7235 {j : ℕ} (h : j ≤ 9 := by decide) : A j R ≤ F R := (AuxNs4961.aux_le_lem_8047 h).trans (g.le R)
theorem AuxStruct114.aux_sym_4537 (j : ℕ) (h : j ≤ 99 := by decide) : F^[j] R ≤ aux_sym_8270 F R := Function.monotone_iterate_of_id_le g.aux_sym_3 h R
theorem AuxStruct114.aux_sym_78 (b : aux_sym_6058 R) : 65536 ≤ R ∧ R ≤ F R ∧ F R ≤ F (F R) ∧ F (F R) ≤ F (F (F R)) ∧ F (F (F R)) ≤ F (F (F (F R))) ∧
    F (F (F (F R))) ≤ F (F (F (F (F R)))) ∧ F (F (F (F (F R)))) ≤ F (F (F (F (F (F R))))) ∧
    F (F (F (F (F (F R))))) ≤ F (F (F (F (F (F (F R)))))) ∧ F (F (F (F (F (F (F R)))))) ≤ F (F (F (F (F (F (F (F R))))))) ∧
    F (F (F (F (F (F (F (F R))))))) ≤ aux_sym_8270 F R :=
  ⟨b, g.aux_sym_3 _, g.aux_sym_3 _, g.aux_sym_3 _, g.aux_sym_3 _, g.aux_sym_3 _, g.aux_sym_3 _, g.aux_sym_3 _, g.aux_sym_3 _, g.aux_sym_4537 8⟩
variable (R) {a c : ℕ}
theorem AuxStruct114.mul (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a * c ≤ F R := (AuxNs4961.aux_sym_255 (j := 0) b x y).trans g.aux_sym_7235
theorem AuxStruct114.pow (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a ^ c ≤ F R := (AuxNs4961.aux_sym_9569 (j := 0) b x y).trans g.aux_sym_7235
theorem AuxStruct114.aux_sym_111 (x : a ≤ R := by omega) (b : 65536 ≤ R := by omega) : a.factorial ≤ F R := (AuxNs4961.aux_sym_3081 (j := 0) b x).trans g.aux_sym_7235
omit g
variable {R} {K : Type} [Field K] {x y : K} {n : Type} [Fintype n] [DecidableEq n]
theorem aux_sym_1701.up (h : aux_sym_1701 R x) {R' : ℕ} (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_1701 R' x := aux_sym_8505 h l
theorem M.aux_lem_3202 (b : aux_sym_6058 R) (h : aux_sym_1701 R x) (k : aux_sym_1701 R y) : aux_sym_1701 (A 1 R) (x * y) := aux_sym_8505 (aux_lem_24486 h k (aux_sym_4729.K.P.aux_sym_105 b)) (aux_le_lem_5047 b)
theorem M.aux_sym_5847 (b : aux_sym_6058 R) (h : aux_sym_1701 R x) (k : aux_sym_1701 R y) : aux_sym_1701 (A 1 R) (x + y) := aux_sym_8505 (aux_lem_16060 h k (aux_sym_4729.K.P.aux_sym_105 b)) (aux_le_lem_5047 b)
theorem M.aux_lem_15005 (b : aux_sym_6058 R) {c : ℤ} (h : |c| ≤ 1) : aux_sym_1701 R (c : K) := aux_lem_17504 (h.trans (by exact_mod_cast aux_sym_4729.K.P.aux_sym_105 b)) (aux_sym_4729.K.P.aux_sym_105 b)
theorem M.aux_decl_778 (b : aux_sym_6058 R) (c : Fintype.card n ≤ R) {E : Matrix n n K} (h : ∀ i j, aux_sym_1701 R (E i j)) : aux_sym_1701 (A 3 R) E.det := by
  rw [det_apply']
  have aux_sym_8407 := AuxNs4961.aux_sym_7269 (j := 1) b
  refine aux_sym_8505 (sum_mem_of_card_lem_2 (R := A 2 R) (by rw [Finset.card_univ, Fintype.card_perm]; exact AuxNs4961.up (AuxNs4961.aux_sym_3081 (j := 0) b c)) fun σ _ => ?_)
    ((aux_le_lem_5047 (AuxNs4961.aux_sym_7269 b)).trans AuxNs4961.aux_eq_lem_6854.le)
  exact AuxNs4961.aux_eq_lem_6854 (j := 1) (k := 1) ▸ M.aux_lem_3202 aux_sym_8407 (M.aux_lem_15005 aux_sym_8407 (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]))
    (aux_sym_8505 (prod_lem_103 c fun i _ => h _ _) (aux_le_lem_5047 b))
include g
theorem AuxStruct114.aux_lem_31527 (h : aux_sym_1701 R x) (k : aux_sym_1701 R y) (b : 65536 ≤ R := by omega) : aux_sym_1701 (F R) (x * y) := aux_sym_8505 (M.aux_lem_3202 b h k) g.aux_sym_7235
theorem AuxStruct114.aux_lem_30478 (h : aux_sym_1701 R x) (k : aux_sym_1701 R y) (b : 65536 ≤ R := by omega) : aux_sym_1701 (F R) (x / y) := div_eq_mul_inv x y ▸ g.aux_lem_31527 h (aux_lem_4805 k)
theorem AuxStruct114.aux_lem_13541 (h : aux_sym_1701 R x) (k : aux_sym_1701 R y) (b : 65536 ≤ R := by omega) : aux_sym_1701 (F R) (x - y) := by
  have := M.aux_sym_5847 (AuxNs4961.aux_sym_7269 (j := 1) b) (aux_sym_8505 h (AuxNs4961.aux_sym_151 le_rfl)) (M.aux_lem_3202 b (M.aux_lem_15005 (c := -1) b (by simp)) k)
  rw [AuxNs4961.aux_eq_lem_6854] at this
  simpa [sub_eq_add_neg] using aux_sym_8505 this g.aux_sym_7235
theorem AuxStruct114.det_lem_27 {E : Matrix n n K} (h : ∀ i j, aux_sym_1701 R (E i j)) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : aux_sym_1701 (F R) E.det :=
  aux_sym_8505 (M.aux_decl_778 b c h) g.aux_sym_7235
theorem AuxStruct114.of_matrix_lem_197 {l m : Type} {E : Matrix l n K} {E' : Matrix n m K} (h : ∀ i j, aux_sym_1701 R (E i j)) (k : ∀ i j, aux_sym_1701 R (E' i j))
    (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : ∀ i j, aux_sym_1701 (F R) ((E * E') i j) := fun i j =>
  aux_sym_8505 (sum_mem_of_card_lem_2 (R := A 1 R) (AuxNs4961.aux_sym_151 c) fun _ _ => M.aux_lem_3202 b (h _ _) (k _ _)) (((aux_le_lem_5047 (AuxNs4961.aux_sym_7269 b)).trans AuxNs4961.aux_eq_lem_6854.le).trans g.aux_sym_7235)
theorem AuxStruct114.aux_lem_18589 {E E' : Matrix n n K} (h : ∀ i j, aux_sym_1701 R (E i j)) (e : E' * E = 1) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) :
    ∀ i j, aux_sym_1701 (F R) (E' i j) := fun i j => by
  rw [← inv_eq_left_inv e, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine aux_sym_8505 (M.aux_lem_3202 (AuxNs4961.aux_sym_7269 b) (aux_lem_4805 (M.aux_decl_778 b c h)) (M.aux_decl_778 b c fun s t => ?_)) (AuxNs4961.aux_eq_lem_6854.le.trans g.aux_sym_7235)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using M.aux_lem_15005 (K := K) (c := 1) b (by simp), aux_sym_738 (aux_sym_4729.K.P.aux_sym_105 b), h s t]
end aux_sym_4729

namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 Matrix AuxNs924
open AuxNs6498 (aux_sym_360 aux_sym_10430 aux_sym_3395 aux_decl_38 aux_sym_79 auxDef_501 auxDef_8790)
variable {F : ℕ → ℕ} {S : aux_sym_10109} {a b R R' N : ℕ} {c : ℂ}
theorem aux_lem_24355 {q : ℚ} (h : aux_sym_1701 R q) : aux_sym_1701 R (q : ℂ) := aux_sym_4729.K.P.aux_sym_2284 (Rat.castHom ℂ) h
theorem aux_lem_32994 {K : Type} [CommRing K] {q : ℤ} (h : aux_sym_1701 R q) : aux_sym_1701 R (q : K) := aux_sym_4729.K.P.aux_sym_2284 (Int.castRingHom K) h
theorem aux_lem_1861 (h : aux_sym_1701 R c) : IsAlgebraic ℚ c :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem aux_mem_lem_1340 (h : aux_sym_1701 R c) : c ∈ aux_sym_4014 := mem_algebraicClosure_iff.2 (aux_lem_1861 h)
theorem aux_mem_lem_1024 (h : aux_sym_1701 R c) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : c ∈ aux_sym_10787 b := IntermediateField.subset_adjoin _ _ (aux_sym_8505 h l)
theorem aux_le_lem_9066 (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : aux_sym_10787 a ≤ aux_sym_10787 b := IntermediateField.adjoin.mono _ _ _ fun _ h => aux_sym_8505 h l
instance h_step_40249 (b : ℕ) : FiniteDimensional ℚ (aux_sym_10787 b) :=
  have := (aux_sym_4729.K.AuxNs4807.aux_lem_8175 b).to_subtype; IntermediateField.finiteDimensional_adjoin fun _ h => (aux_lem_1861 h).isIntegral
theorem eq_of_ring_hom_complex_lem_9 {σ : ℂ ≃+* ℂ} (h : ∀ z, aux_sym_1701 b z → σ z = z) : ∀ z ∈ aux_sym_10787 b, σ z = z := fun _ k =>
  (IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2 h k
theorem aux_lem_1314 {V p} (h : AuxNs4126 (aux_sym_10787 b) V p) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : AuxNs4126 (aux_sym_10787 a) V p := fun z k => h z (aux_le_lem_9066 l k)
section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {ι : Sort _}
theorem of_prime_lem_133 (h : Ab a P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b Q :=
  fun p hp t V v => k p V hp v (h p hp (l.trans_lt t) V v)
theorem aux_lem_18025 (h : Ab a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b P := of_prime_lem_133 h (fun _ _ _ _ => id) l
theorem aux_lem_20271 (k : ∀ p V, P p V) : Ab b P := fun _ _ _ _ _ => k _ _
theorem aux_lem_9917 (h : Ab a P) (k : Ab b Q) : Ab (max a b) fun p V => P p V ∧ Q p V :=
  fun p hp t V v => ⟨h p hp (max_lt_iff.1 t).1 V v, k p hp (max_lt_iff.1 t).2 V v⟩
theorem of_complex_lem_823 {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, Ab b (P i)) : Ab b fun p V => ∀ i, P i p V :=
  fun p hp t V v i => h i p hp t V v
theorem aux_lem_23606 (h : Ab b P) : aux_sym_3372 P := ⟨_, b.factorial_pos, fun p hp n => h p hp (not_le.1 (mt hp.dvd_factorial.2 n))⟩
theorem aux_lem_24926 (h : Ab b P) : aux_sym_10112 b fun p v => P p v.V := fun p hp t V v _ => h p hp t V v
theorem aux_lem_13102 (h : Ab b P) : AuxStruct50 b fun p v => P p v.V := fun p hp t V v _ _ => h p hp t V v
theorem aux_lt_lem_721 (N : ℕ) : Ab N fun p _ => N < p := fun _ _ t _ _ => t
theorem coprime_lem_5 (h : 0 < N) : Ab N fun p _ => N.Coprime p := fun _ hp t _ _ => (Nat.coprime_of_lt_prime h.ne' t hp).symm
theorem aux_lem_23978 (h : 0 < N) : Ab N fun p _ => ¬ p ∣ N := fun _ _ t _ _ => Nat.not_dvd_of_pos_of_lt h t
theorem aux_mem_lem_463 (h : aux_sym_1701 b c) : Ab b fun _ V => c ∈ V := (aux_sym_4729.K.AuxNs366.aux_sym_1298 b c h).2.2.2.2.2.1
theorem aux_eq_lem_7309 (h : aux_sym_1701 b c) (z : c ≠ 0) : Ab b fun _ V => V.valuation c = 1 := of_prime_lem_133 (aux_lem_9917 (aux_mem_lem_463 h) (aux_mem_lem_463 (aux_lem_4805 h))) fun _ V _ _ k =>
  (AuxNs462.T.aux_iff_lem_1376 V k.1).2 fun l => ((AuxNs462.T.aux_sym_236 V).1 l).elim z fun n => n k.2
theorem aux_mem_lem_972 (g : AuxStruct114 F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    Ab (F R) fun p _ => N ∈ auxDef_501 n p := fun p _ t _ _ => ⟨h, fun l hl d => by
  have := Fact.mk hl
  have lR := (Nat.le_of_dvd h d).trans y
  refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hl.pos Nat.card_pos) (lt_of_le_of_lt ?_ t)
  have : Nat.card (GL (Fin n) (ZMod l)) ≤ (l ^ n) ^ n := (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    simp [Matrix])
  exact (AuxNs4961.aux_sym_255 (j := 2) B (AuxNs4961.aux_sym_151 lR) (this.trans (AuxNs4961.aux_sym_9569 B (AuxNs4961.aux_sym_9569 (j := 0) B lR x) (AuxNs4961.aux_sym_151 x)))).trans g.aux_sym_7235⟩
end
section
variable {P Q : ∀ p, aux_sym_360 p → Prop} {ι : Sort _}
theorem of_prime_lem_76 (h : aux_sym_10112 a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : aux_sym_10112 b Q :=
  fun p hp t V v w => k p _ hp (h p hp (l.trans_lt t) V v w)
theorem aux_lem_9495 (h : aux_sym_10112 a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : aux_sym_10112 b P := of_prime_lem_76 h (fun _ _ _ => id) l
theorem aux_lem_22987 (h : aux_sym_10112 a P) (k : aux_sym_10112 b Q) : aux_sym_10112 (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w => ⟨h p hp (max_lt_iff.1 t).1 V v w, k p hp (max_lt_iff.1 t).2 V v w⟩
theorem aux_lem_13018 {P : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_10112 b (P i)) : aux_sym_10112 b fun p v => ∀ i, P i p v := fun p hp t V v w i => h i p hp t V v w
theorem aux_lem_19645 (h : aux_sym_10112 b P) : AuxStruct50 b P := fun p hp t V v w _ => h p hp t V v w
theorem aux_lem_27277 (h : aux_sym_10112 b P) : AuxStruct50 b P := aux_lem_19645 h
theorem of_prime_lem_143 (h : aux_sym_10112 b P) {p} (hp : p.Prime) (v : aux_sym_360 p) (l : b < p := by omega) : P p v := h p hp l v.V v.lt v.lt
theorem of_prime_lem_42 (h : AuxStruct50 a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : AuxStruct50 b Q :=
  of_prime_lem_76 h (fun p v hp x s => k p v hp (x (aux_lem_1314 s l))) l
theorem aux_lem_32775 (h : AuxStruct50 a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : AuxStruct50 b P := of_prime_lem_42 h (fun _ _ _ => id) l
theorem of_prime_lem_48 (h : AuxStruct50 a P) (k : ∀ p v, p.Prime → b < p → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : AuxStruct50 b Q :=
  fun p hp t V v w s => k p _ hp t (aux_lem_32775 h l p hp t V v w s)
theorem aux_lem_18178 (h : AuxStruct50 a P) (k : AuxStruct50 b Q) : AuxStruct50 (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w s => ⟨aux_lem_32775 h (le_max_left a b) p hp t V v w s, aux_lem_32775 k (le_max_right a b) p hp t V v w s⟩
theorem aux_lem_25320 {P : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, AuxStruct50 b (P i)) : AuxStruct50 b fun p v => ∀ i, P i p v := fun p hp t V v w s i => h i p hp t V v w s
theorem aux_lem_12906 (b : ℕ) : AuxStruct50 b fun p v => AuxNs4126 (aux_sym_10787 b) v.V p := fun _ _ _ _ _ _ s => s
theorem aux_lt_lem_1050 (N : ℕ) : aux_sym_10112 N fun p _ => N < p := aux_lem_24926 (aux_lt_lem_721 N)
theorem aux_lt_lem_747 (N : ℕ) : AuxStruct50 N fun p _ => N < p := aux_lem_13102 (aux_lt_lem_721 N)
theorem aux_ne_lem_28 : aux_sym_10112 3 fun p _ => p ≠ 3 := fun _ _ t _ _ _ => t.ne'
theorem coprime_lem_3 (h : 0 < N) : aux_sym_10112 N fun p _ => N.Coprime p := aux_lem_24926 (coprime_lem_5 h)
theorem aux_lem_3875 (h : 0 < N) : AuxStruct50 N fun p _ => ¬ p ∣ N := aux_lem_13102 (aux_lem_23978 h)
theorem aux_mem_lem_838 (h : aux_sym_1701 b c) : aux_sym_10112 b fun _ v => c ∈ v.V := aux_lem_24926 (aux_mem_lem_463 h)
theorem aux_eq_lem_12777 (h : aux_sym_1701 b c) (z : c ≠ 0) : AuxStruct50 b fun _ v => v.V.valuation c = 1 := aux_lem_13102 (aux_eq_lem_7309 h z)
theorem of_matrix_complex_lem_122 {l m : Type} {E : Matrix l m ℂ} (h : ∀ i j, aux_sym_1701 b (E i j)) : aux_sym_10112 b fun _ v => aux_sym_9823.aux_sym_10149.AuxNs133 v.V.toSubring E :=
  aux_lem_13018 fun i => aux_lem_13018 fun j => aux_mem_lem_838 (h i j)
theorem aux_mem_lem_733 (g : AuxStruct114 F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    AuxStruct50 (F R) fun p _ => ∀ j, N ^ j ∈ auxDef_501 n p :=
  of_prime_lem_42 (aux_lem_13102 (aux_mem_lem_972 g R n h)) fun _ _ _ k j => ⟨pow_pos h j, fun l t d => k.2 l t (t.dvd_of_dvd_pow d)⟩
theorem AuxNs3461.ex (aux_sym_3939 : AuxNs3461 F) (h : AuxStruct50 a P) (R : ℕ) (l : a ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ∃ (r : ℕ) (w : aux_sym_360 r), r.Prime ∧ R < r ∧ r ≤ F R ∧ P r w :=
  let ⟨r, w, hr, x, y, s⟩ := (aux_sym_3939 R B).2; ⟨r, w, hr, x, y, aux_lem_32775 h l r hr x w.V w.lt w.lt s⟩
theorem AuxNs3461.aux_decl_371 (aux_sym_3939 : AuxNs3461 F) (R : ℕ) (B : 65536 ≤ R := by omega) :
    aux_sym_10112 (F R) fun p v => ∀ σ, aux_sym_3981 v.V 1 σ ∨ (AuxNs4126 (aux_sym_10787 R) v.V p ∧ aux_sym_3981 v.V p σ) → ∀ a ∈ aux_sym_10787 R, σ a = a := of_prime_lem_76 (aux_sym_3939 R B).1 fun _ _ _ k => k.2
theorem AuxNs3461.aux_sym_8374 (aux_sym_3939 : AuxNs3461 F) (R : ℕ) (B : 65536 ≤ R := by omega) : AuxStruct50 (max R (F R)) fun _ v => ∀ c ∈ aux_sym_10787 R, c ∈ v.V → c ∈ aux_sym_9823.aux_sym_10149.aux_sym_3135 v :=
  of_prime_lem_42 (aux_lem_18178 (aux_lem_12906 R) (aux_lem_19645 (aux_sym_3939 R B).1)) fun p v hp k c h i =>
    let ⟨z, e⟩ := aux_sym_2206.aux_sym_9015.lt_of_prime_complex_lem hp v.lt i (k.1 c h i)
    ⟨z, _, k.2.1 _ (sub_mem h (intCast_mem _ z)) e, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), add_sub_cancel]⟩
theorem AuxNs3461.aux_mem_lem_2650 (aux_sym_3939 : AuxNs3461 F) (h : aux_sym_1701 R c) (B : 65536 ≤ R := by omega) : AuxStruct50 (max R (F R)) fun _ v => c ∈ aux_sym_9823.aux_sym_10149.aux_sym_3135 v :=
  of_prime_lem_42 (aux_lem_18178 (aux_sym_3939.aux_sym_8374 R) (aux_lem_19645 (aux_mem_lem_838 h))) fun _ _ _ k => k.1 c (aux_mem_lem_1024 h) k.2
theorem aux_lem_22582 (al : auxDef_8567 F S) {D : AuxStruct54} {C : D.AuxNs171} (e : C = S.C D) (s : aux_sym_2788 D R) :
    aux_sym_10112 (F R) fun _ v => ∀ d α y, aux_sym_10430 D D d α → auxDef_8790 v C y → auxDef_8790 v C (aux_sym_79 α y) := e ▸ of_prime_lem_76 (al D D R s s) fun _ _ _ k => k.2.1
end

variable {D D' : AuxStruct54} {T : aux_sym_6157} {m : T.aux_sym_6412} {o : AuxNs895 T D} {C : D.AuxNs171} {M r : ℕ} {y : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {x : T.X} {f : T.R}
theorem aux_lem_20038 {n} {L : MatrixSumStruct n} (h : aux_sym_270 L R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_270 L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem aux_lem_25768 {K α : Type} [Field K] [AuxNs165 K α] {z : α} (h : auxDef_6426 K R z) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : auxDef_6426 K R' z := fun j => aux_sym_8505 (h j) l
theorem aux_lem_33514 {σ τ : Type} {α : Matrix σ τ ℚ} (h : AuxNs4330 R α) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AuxNs4330 R' α := fun i j => aux_sym_8505 (h i j) l
theorem aux_lem_30134 (h : aux_sym_2788 D R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_2788 D R' := ⟨h.1.trans l, aux_lem_20038 h.2.1 l, aux_lem_25768 h.2.2 l⟩
theorem aux_lem_24564 (h : AuxNs34 M R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AuxNs34 M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem aux_sym_862 (h : 65536 ≤ R := by omega) : AuxNs34 3 R := ⟨three_pos, dvd_rfl, by omega⟩
theorem aux_lem_3846 {n} {U : aux_sym_5898 n} (h : aux_sym_2902.AuxNs4273 U R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_2902.AuxNs4273 U R' :=
  h.trans (Submodule.span_mono fun _ ⟨u, z, e, k⟩ => ⟨u, z, e, fun i => (k i).trans (Int.ofNat_le.2 l)⟩)
theorem aux_sym_3305.up (h : aux_sym_3305 D y 𝔱 R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_3305 D y 𝔱 R' := ⟨aux_lem_30134 h.1 l, h.2.1, aux_lem_25768 h.2.2.1 l, aux_lem_3846 h.2.2.2 l⟩
theorem aux_sym_5292.up {ρ : AuxNs64.aux_sym_9152 D 𝔱} (h : aux_sym_5292 ρ R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_5292 ρ R' :=
  ⟨h.1, aux_lem_3846 h.2.1 l, fun i => aux_lem_25768 (h.2.2.1 i) l, aux_lem_33514 h.2.2.2 l⟩
theorem aux_sym_5292.aux_sym_8675 {ρ : AuxNs64.aux_sym_9152 D 𝔱} (h : aux_sym_5292 ρ R) (s : aux_sym_2788 D R) : aux_sym_3305 D D.y₀ 𝔱 R := ⟨s, h.1.1, s.2.2, h.2.1⟩
theorem aux_sym_5458.up (h : aux_sym_5458 m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_5458 m R' f := h.imp fun _ k => ⟨aux_sym_2248 k.1 l, k.2⟩
theorem AuxNs367.up (h : AuxNs367 m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AuxNs367 m R' f := h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).up l, k.2.2.2⟩
theorem aux_sym_67.up (h : aux_sym_67 m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_67 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, aux_sym_4729.K.P.aux_lem_13039 h.2.2.2.2.2 l⟩
theorem aux_sym_7035.up (h : aux_sym_7035 m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_7035 m R' := ⟨h.1.up l, fun I => (h.2 I).up l⟩
theorem aux_sym_2741.up (h : aux_sym_2741 m R x) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_2741 m R' x := aux_lem_25768 h l
theorem aux_sym_4881.up {m' : T.aux_sym_6412} {γ} (h : aux_sym_4881 m R m' γ) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_4881 m R' m' γ := fun j => (h j).up l
theorem aux_sym_899.up {T₀ : aux_sym_6157} {m₀ : T₀.aux_sym_6412} {L} (h : aux_sym_899 m R m₀ L) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : aux_sym_899 m R' m₀ L := ⟨h.1.trans l, fun a i => (h.2 a i).up l⟩
theorem AuxStruct101.up {α} {C : D'.AuxNs171} (h : AuxStruct101 R o α C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AuxStruct101 R' o α C M m :=
  ⟨⟨aux_lem_30134 h.sz.1 l, aux_lem_30134 h.sz.2.1 l, aux_lem_24564 h.sz.2.2.1 l, h.sz.2.2.2.1.up l, h.sz.2.2.2.2⟩, h.is,
    fun σ y y' u k => h.aux_sym_1274 σ y y' u fun z t => k z (aux_le_lem_9066 l t)⟩
theorem Z.up (h : Z S R o C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Z S R' o C M m := ⟨h.toAuxStruct101.up l, h.eq⟩
theorem Z.sd (h : Z S R o C M m) : aux_sym_2788 D R := h.sz.1
theorem Z.aux_sym_326 (h : Z S R o C M m) : AuxNs34 M R := h.sz.2.2.1
theorem Z.aux_decl_170 (h : Z S R o C M m) : aux_sym_7035 m R := h.sz.2.2.2.1
theorem Z.aux_sym_9570 (h : Z S R o C M m) : AuxStruct101 R o 1 (S.C D) M m := h.eq ▸ h.toAuxStruct101
theorem Z.aux_sym_6542 (h : Z S R o C M m) : 0 < M ∧ 3 ∣ M ∧ Is o 1 C M m ∧ M ≤ R ∧ D.n ≤ R := ⟨h.aux_sym_326.1, h.aux_sym_326.2.1, h.is, h.aux_sym_326.2.2, h.sd.2.1.1⟩
theorem AuxNs3567.up (h : AuxNs3567 R C y 𝔱) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AuxNs3567 R' C y 𝔱 := ⟨⟨aux_lem_9495 h.1.1 l, aux_lem_32775 h.1.2 l⟩, aux_lem_32775 h.2 l⟩
theorem AuxNs313.up (h : AuxNs313 R y o m M r) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : AuxNs313 R' y o m M r := aux_lem_32775 h l
theorem aux_sym_2741.aux_decl_274 (h : aux_sym_2741 m R x) (i : m.κ) : aux_sym_1701 R (T.ev x (m.z i)) := h (i, ())
theorem aux_sym_2741.aux_decl_157 (h : ∀ i, aux_sym_1701 R (T.ev x (m.z i))) : aux_sym_2741 m R x := fun j => h j.1
theorem aux_sym_2741.aux_sym_138 (h : aux_sym_2741 m R x) : m.AuxNs243 aux_sym_4014 x := fun i => aux_mem_lem_1340 (h.aux_decl_274 i)
theorem aux_sym_2741.aux_sym_1352 (h : aux_sym_2741 m R x) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : m.AuxNs243 (aux_sym_10787 b) x := fun i => aux_mem_lem_1024 (h.aux_decl_274 i) l
theorem aux_sym_2741.aux_sym_283 (h : aux_sym_2741 m R x) : Ab R fun _ V => m.aux_sym_3628 V x := by
  obtain ⟨c, hc, n⟩ := ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1
  refine fun p hp t V v => ⟨fun i => aux_mem_lem_463 (h.aux_decl_274 i) p hp t V v, c, hc, ?_⟩
  simp only [aux_sym_6412.aux_sym_176, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [aux_eq_lem_7309 (h.aux_decl_274 i) (n i q) p hp t V v, one_pow]
theorem AuxNs3205.aux_sym_8248 (aux_sym_9439 : AuxNs3205 F S) (e : C = S.C D) (s : aux_sym_2788 D R) (l : AuxNs34 M R) : ∃ (T : aux_sym_6157) (o : AuxNs895 T D) (m : T.aux_sym_6412), Z S (F R) o C M m :=
  let ⟨T, o, m, z, _⟩ := aux_sym_9439 D M R s l; ⟨T, o, m, e ▸ z⟩
theorem AuxNs3633.at (aux_sym_3081 : AuxNs3633 F S) (e : C = S.C D) (s : aux_sym_2788 D R) (l : AuxNs34 M R) (cm : D.aux_sym_3590 y) (k : auxDef_6426 ℝ R y) (σ : ℂ ≃+* ℂ)
    (h : ∀ a ∈ aux_sym_10787 (F R), σ a = a) : σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.AuxNs1714 σ y y u) ∧ ∀ u, C.AuxNs1714 σ y y u → aux_sym_2711 M (u M) 1 :=
  e ▸ aux_sym_3081 D y M R s l cm k σ h
theorem aux_eq_lem_4685 {q : ℚ} (h : aux_sym_1701 R q) : ((R.factorial : ℚ) * q).den = 1 := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos ((aux_sym_4729.K.AuxNs366.aux_sym_1298 R _ (aux_lem_24355 h)).2.2.2.2.2.2 q rfl).1
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
theorem aux_sym_5302 (g : AuxStruct114 F) {α d} (s : aux_sym_2788 D R) (q : AuxNs4330 R α) (h : aux_sym_10430 D D d α) : aux_sym_10430 D D (F R).factorial α :=
  ⟨Nat.factorial_pos _, h.2.1, h.2.2.imp fun β k => ⟨k.1, k.2.1, k.2.2.1, fun i j => ⟨aux_eq_lem_4685 (aux_sym_8505 (q i j) (g.aux_sym_3 R)),
    aux_eq_lem_4685 (g.aux_lem_18589 q k.2.1 ((Fintype.card_fin _).trans_le s.2.1.1) s.1 j i)⟩⟩⟩

end aux_sym_4729.M
