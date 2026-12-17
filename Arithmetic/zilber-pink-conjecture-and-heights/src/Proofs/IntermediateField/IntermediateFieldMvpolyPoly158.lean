import Proofs.Matrix.MatrixSubgroupPrime2
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_9823.aux_sym_10149
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000 aux_sym_6671.L
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_6058 aux_sym_3395 aux_decl_38 aux_sym_79 AuxNs104)

section
variable {P Q : ∀ p, aux_sym_360 p → Prop} {p : ℕ} {v : aux_sym_360 p} {a x : ℂ}
theorem of_prime_lem_42 (h : aux_sym_298 P) (k : ∀ p v, p.Prime → P p v → Q p v) : aux_sym_298 Q :=
  let ⟨K, f, N, a, b⟩ := h; ⟨K, f, N, a, fun p c d V l l' s => k p _ c (b p c d V l l' s)⟩
theorem aux_lem_18178 (h : aux_sym_298 P) (k : aux_sym_298 Q) : aux_sym_298 fun p v => P p v ∧ Q p v :=
  let ⟨K, _, M, a, b⟩ := h; let ⟨K', _, N, c, d⟩ := k
  ⟨K ⊔ K', inferInstance, M * N, Nat.mul_pos a c, fun p i j V l l' s =>
    ⟨b p i (mt (·.mul_right N) j) V l l' fun x m => s x (le_sup_left (a := K) m),
      d p i (mt (·.mul_left M) j) V l l' fun x m => s x (le_sup_right (b := K') m)⟩⟩
theorem aux_lem_27277 (h : aux_sym_1633 P) : aux_sym_298 P := ⟨⊥, inferInstance, h.imp fun _ a => ⟨a.1, fun p c d V l l' _ => a.2 p c d V l l'⟩⟩
theorem aux_lt_lem_747 (N : ℕ) : aux_sym_298 fun p _ => N < p :=
  aux_lem_27277 ⟨_, N.factorial_pos, fun _ c d _ _ _ => not_le.1 (mt c.dvd_factorial.2 d)⟩
theorem aux_lem_12906 (K : aux_sym_6424) (f : FiniteDimensional ℚ K) : aux_sym_298 fun p v => AuxNs4126 K v.V p := ⟨K, f, 1, one_pos, fun _ _ _ _ _ _ s => s⟩
theorem aux_lem_25320 {ι : Type} [Finite ι] {P : ι → ∀ p, aux_sym_360 p → Prop} (h : ∀ i, aux_sym_298 (P i)) : aux_sym_298 fun p v => ∀ i, P i p v := by
  have k : ∀ s : Finset ι, aux_sym_298 fun p v => ∀ i ∈ s, P i p v := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact of_prime_lem_42 (aux_lt_lem_747 0) fun _ _ _ _ _ m => absurd m (Finset.notMem_empty _)
    | cons i s _ e => exact of_prime_lem_42 (aux_lem_18178 (h i) e) fun _ _ _ a => (Finset.forall_mem_cons _ _).2 a
  have := Fintype.ofFinite ι
  exact of_prime_lem_42 (k .univ) fun _ _ _ a i => a i (Finset.mem_univ i)
theorem aux_sym_4613 (h : x ∈ v.V) : v.V.valuation x ≤ 1 := (v.V.valuation_le_one_iff x).2 h
theorem aux_mem_lem_1664 (h : v.V.valuation x ≤ 1) : x ∈ v.V := (v.V.valuation_le_one_iff x).1 h
theorem aux_sym_10448 (h : x ∈ v.V) (k : v.V.valuation a < 1) : v.V.valuation (a * x) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' (aux_sym_4613 h)).trans_lt k
theorem aux_lem_13051 (hp : p.Prime) {k : ℤ} (h : v.V.valuation k < 1) : (p : ℤ) ∣ k := by_contra fun n => by
  obtain ⟨s, t, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 n
  have := v.V.valuation.map_add_lt (aux_sym_10448 (intCast_mem _ s) v.lt) (aux_sym_10448 (intCast_mem _ t) h)
  rw [show (p : ℂ) * s + k * t = 1 by exact_mod_cast (by linear_combination e : (p : ℤ) * s + k * t = 1), map_one] at this
  exact lt_irrefl _ this
theorem eq_of_prime_lem_144 (hp : p.Prime) {k : ℤ} (h : ¬ (p : ℤ) ∣ k) : v.V.valuation k = 1 :=
  (aux_sym_4613 (intCast_mem _ k)).eq_of_not_lt (mt (aux_lem_13051 hp) h)
theorem aux_mem_lem_1115 (h : IsAlgebraic ℚ a) : aux_sym_298 fun _ v => a ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine aux_lem_27277 ⟨d.natAbs, Int.natAbs_pos.2 d0, fun p a b V _ l => ?_⟩
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  have := aux_sym_4613 (v := ⟨V, l⟩) (show algebraMap V ℂ y ∈ V from y.2)
  rw [e, zsmul_eq_mul, map_mul, eq_of_prime_lem_144 a (mt Int.natCast_dvd.1 b), one_mul] at this
  exact aux_mem_lem_1664 this
theorem aux_eq_lem_2561 (h : IsAlgebraic ℚ a) (n : a ≠ 0) : aux_sym_298 fun _ v => v.V.valuation a = 1 :=
  of_prime_lem_42 (aux_lem_18178 (aux_mem_lem_1115 h) (aux_mem_lem_1115 h.inv)) fun _ v _ k => (aux_sym_4613 k.1).eq_of_not_lt fun l => by
    have := aux_sym_10448 k.2 l
    rw [mul_inv_cancel₀ n, map_one] at this
    exact lt_irrefl _ this

def aux_sym_3135 (v : aux_sym_360 p) : Subring ℂ where
  carrier := {x | ∃ k : ℤ, ∃ y ∈ v.V, x = k + p * y}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k + k', y + y', add_mem m m', by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨k, y, m, rfl⟩
    exact ⟨-k, -y, neg_mem m, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨k, y, m, rfl⟩ ⟨k', y', m', rfl⟩
    exact ⟨k * k', k * y' + y * (k' + p * y'), add_mem (mul_mem (intCast_mem _ k) m')
      (mul_mem m (add_mem (intCast_mem _ k') (mul_mem (natCast_mem _ p) m'))), by push_cast; ring⟩
theorem aux_le_lem_4959 : aux_sym_3135 v ≤ v.V.toSubring := by
  rintro _ ⟨k, y, m, rfl⟩
  exact add_mem (intCast_mem v.V k) (mul_mem (natCast_mem v.V p) m)
theorem eq_of_prime_lem_123 (hp : p.Prime) (h : x ∈ aux_sym_3135 v) (l : v.V.valuation x < 1) : ∃ y ∈ v.V, x = p * y := by
  obtain ⟨k, y, m, rfl⟩ := h
  obtain ⟨j, rfl⟩ := aux_lem_13051 (v := v) (k := k) hp (by simpa using v.V.valuation.map_sub_lt l (aux_sym_10448 m v.lt))
  exact ⟨j + y, add_mem (intCast_mem _ j) m, by push_cast; ring⟩
theorem mem_of_prime_lem_55 (hp : p.Prime) (h : x ∈ aux_sym_3135 v) (l : v.V.valuation x = 1) : x⁻¹ ∈ aux_sym_3135 v := by
  have n : x ≠ 0 := fun e => by simp [e] at l
  obtain ⟨k, y, m, e⟩ := h
  obtain ⟨s, t, b⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 (show ¬ _ ∣ k by
    rintro ⟨j, rfl⟩
    refine (aux_sym_10448 (add_mem (intCast_mem _ j) m) v.lt).ne (Eq.trans (congrArg _ ?_) l)
    rw [e]; push_cast; ring)
  have b' : (s : ℂ) * p + t * k = 1 := by exact_mod_cast b
  refine ⟨t, x⁻¹ * (s - t * y), mul_mem (aux_mem_lem_1664 (by simp [l])) (sub_mem (intCast_mem _ s) (mul_mem (intCast_mem _ t) m)), ?_⟩
  field_simp
  linear_combination -b' - t * e
theorem aux_lem_21176 (a : v.V) : IsLocalRing.residue v.V a = 0 ↔ v.V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff a).trans (v.V.valuation_lt_one_iff a)
theorem aux_sym_6144 (hp : p.Prime) : CharP (IsLocalRing.ResidueField v.V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue v.V) p).symm.trans ((aux_lem_21176 _).2 v.lt))
open Polynomial in
theorem aux_decl_321 (n : ℕ) : ∀ f : ℤ[X], f.natDegree = n → f ≠ 0 → aeval a f = 0 → ∃ g : ℤ[X], aeval a g = 0 ∧ aeval a g.derivative ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f d aux_sym_1305 z
  by_cases e : aeval a f.derivative = 0
  · have k : f.natDegree ≠ 0 := fun k => by
      rw [eq_C_of_natDegree_eq_zero k] at z aux_sym_1305
      exact aux_sym_1305 (by simpa using z)
    exact ih _ (d ▸ natDegree_derivative_lt k) _ rfl (mt derivative_eq_zero.1 k) e
  · exact ⟨f, z, e⟩
open Polynomial IntermediateField in
theorem aux_mem_lem_2650 (h : IsAlgebraic ℚ a) : aux_sym_298 fun _ v => a ∈ aux_sym_3135 v := by
  obtain ⟨f, aux_sym_1305, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h
  obtain ⟨g, z, n⟩ := aux_decl_321 _ f rfl aux_sym_1305 z
  have al : IsAlgebraic ℚ (aeval a g.derivative) := mem_algebraicClosure_iff.1 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => zsmul_mem (pow_mem (mem_algebraicClosure_iff.2 h) i) _)
  refine of_prime_lem_42 (aux_lem_18178 (aux_lem_12906 ℚ⟮a⟯ (adjoin.finiteDimensional h.isIntegral)) (aux_lem_18178 (aux_mem_lem_1115 h) (aux_eq_lem_2561 al n))) fun p v hp ⟨s, m, u⟩ => ?_
  have := Fact.mk hp
  have := aux_sym_6144 (v := v) hp
  obtain ⟨k, e⟩ := (bot_le (a := (ZMod.castHom (dvd_refl p) _).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self _ p
    (x := IsLocalRing.residue v.V ⟨a, m⟩)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, aux_lem_21176]; exact s a (mem_adjoin_simple_self ℚ a) m))
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [map_intCast, ← map_intCast (IsLocalRing.residue v.V), ← sub_eq_zero, ← map_sub, aux_lem_21176] at e
  obtain ⟨κ, b⟩ := (g.map (algebraMap ℤ v.V)).binomExpansion ⟨a, m⟩ (k - ⟨a, m⟩)
  have b' := congrArg (v.V.subtype.toIntAlgHom) b
  simp only [derivative_map, eval_map_algebraMap, add_sub_cancel, map_add, map_mul, map_pow, ← aeval_algHom_apply, map_intCast, map_sub] at b'
  change _ = aeval a g + aeval a (derivative g) * (k - a) + κ * (k - a) ^ 2 at b'
  change v.V.valuation (k - a) < 1 at e
  rw [z, show aeval (k : ℂ) g = (eval k g : ℤ) from aeval_algebraMap_apply_eq_algebraMap_eval k g] at b'
  have w : v.V.valuation (aeval a (derivative g) + (k - a) * κ) = 1 :=
    (v.V.valuation.map_add_eq_of_lt_left (u ▸ aux_sym_10448 κ.2 e)).trans u
  obtain ⟨j, c⟩ := aux_lem_13051 (v := v) (k := eval k g) hp (by
    refine Eq.trans_lt (congrArg _ ?_) (aux_sym_10448 (aux_mem_lem_1664 w.le) e)
    rw [b']; ring)
  have n' : aeval a (derivative g) + (k - a) * κ ≠ 0 := fun e => by simp [e] at w
  refine ⟨k, -(j * (aeval a (derivative g) + (k - a) * κ)⁻¹), neg_mem (mul_mem (intCast_mem _ j) (aux_mem_lem_1664 (by simp [w]))), ?_⟩
  rw [c] at b'
  push_cast at b'
  field_simp
  linear_combination b'
end

section
variable {A : Type} [CommRing A] {S : Subring A} {l m o : Type} {n : ℕ}
def AuxNs133 (S : Subring A) (M : Matrix l m A) : Prop := ∀ i j, M i j ∈ S
def aux_sym_5750 (S : Subring A) (x : l → A) : Prop := ∀ i, x i ∈ S
variable {M M' : Matrix l m A} {x : m → A}
theorem AuxNs133.add (h : AuxNs133 S M) (k : AuxNs133 S M') : AuxNs133 S (M + M') := fun i j => add_mem (h i j) (k i j)
theorem AuxNs133.aux_sym_60 (h : AuxNs133 S M) (k : AuxNs133 S M') : AuxNs133 S (M - M') := fun i j => sub_mem (h i j) (k i j)
theorem AuxNs133.smul (h : AuxNs133 S M) {t : A} (k : t ∈ S) : AuxNs133 S (t • M) := fun i j => mul_mem k (h i j)
theorem AuxNs133.le {S' : Subring A} (h : AuxNs133 S M) (k : S ≤ S') : AuxNs133 S' M := fun i j => k (h i j)
theorem AuxNs133.ad {L : MatrixSumStruct n} {x : Fin n → A} (h : aux_sym_5750 S x) : AuxNs133 S (ad L A x) := fun i j => by
  rw [aux_sym_6671.ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem _ _)
variable [Fintype m]
theorem AuxNs133.mul {N : Matrix m o A} (h : AuxNs133 S M) (k : AuxNs133 S N) : AuxNs133 S (M * N) := fun i j => sum_mem fun a _ => mul_mem (h i a) (k a j)
theorem AuxNs133.aux_sym_317 (h : AuxNs133 S M) (k : aux_sym_5750 S x) : aux_sym_5750 S (M *ᵥ x) := fun i => sum_mem fun a _ => mul_mem (h i a) (k a)
variable [DecidableEq m] {M : Matrix m m A}
omit [Fintype m] in
theorem AuxNs133.aux_sym_62 : AuxNs133 S (1 : Matrix m m A) := fun i j => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem AuxNs133.det (h : AuxNs133 S M) : M.det ∈ S := by
  rw [det_apply']; exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
theorem AuxNs133.aux_sym_3958 (h : AuxNs133 S M) {t : A} (k : t ∈ S) (e : t * M.det = 1) (b : aux_sym_5750 S (M *ᵥ x)) : aux_sym_5750 S x := fun i => by
  have : x = t • cramer M (M *ᵥ x) := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_smul, e, one_mulVec, one_smul]
  rw [this]
  refine mul_mem k (AuxNs133.det fun a c => ?_)
  rw [updateCol_apply]; split_ifs; exacts [b a, h a c]
end

theorem AuxNs334 {ι Y : Type} [Fintype ι] (μ : Y → ι → ℚ) : ∃ (J : Type) (_ : Fintype J) (a : J → Y) (Λ : Matrix J ι ℚ),
    ∀ y, μ y = ∑ j, (Λ *ᵥ μ y) j • μ (a j) := by
  classical
  obtain ⟨b, s, e, i⟩ := exists_linearIndependent ℚ (Set.range μ)
  have := i.finite
  have := Fintype.ofFinite b
  choose a ha using fun j : b => s j.2
  obtain ⟨g, k⟩ := (Fintype.linearCombination ℚ (Subtype.val : b → _)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c e => funext (Fintype.linearIndependent_iff.1 i c e))
  refine ⟨b, inferInstance, a, LinearMap.toMatrix' g, fun y => ?_⟩
  obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ (v := (Subtype.val : b → _)) (x := μ y)).1 (by
    rw [Subtype.range_val, e]; exact Submodule.subset_span ⟨y, rfl⟩)
  rw [LinearMap.toMatrix'_mulVec, show g (μ y) = c from h ▸ LinearMap.congr_fun k c]
  simp only [ha, h]
theorem det_complex_eq_lem_11 {n : ℕ} (T q Y r : aux_sym_5046 n ℂ) : ∃ c : (Fin n → Fin n × Fin n) → ℂ, ∀ B : aux_sym_5046 n ℂ,
    (T * B * q + Y * B * r).det = ∑ f, c f * ∏ i, B (f i).1 (f i).2 := by
  refine ⟨fun f => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i, (T (σ i) (f i).1 * q (f i).2 i + Y (σ i) (f i).1 * r (f i).2 i), fun B => ?_⟩
  have e : ∀ a b, (T * B * q + Y * B * r) a b = ∑ t : Fin n × Fin n, (T a t.1 * q t.2 b + Y a t.1 * r t.2 b) * B t.1 t.2 := fun a b => by
    simp only [Matrix.add_apply, mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [det_apply', e]
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib, mul_assoc]
  exact Finset.sum_comm
theorem aux_decl_297 {F J : Type} [Field F] [Fintype J] (S : Finset F) {k d : ℕ} (Q : J → MvPolynomial (Fin k) F) (h : ∀ j, Q j ≠ 0)
    (b : ∀ j, (Q j).totalDegree ≤ d) (c : Fintype.card J * d < S.card) : ∃ Z : Finset (Option J × (Fin k → F)), Z.card < 2 * S.card ^ k ∧
      ∀ u, (∀ i, u i ∈ S) → (none, u) ∈ Z ∧ ∀ j, MvPolynomial.eval u (Q j) = 0 → (some j, u) ∈ Z := by
  classical
  have s0 : 0 < S.card := (Nat.zero_le _).trans_lt c
  let N := fun j => (Fintype.piFinset fun _ : Fin k => S).filter fun f => MvPolynomial.eval f (Q j) = 0
  have e : ∀ j, (N j).card * S.card ≤ d * S.card ^ k := fun j => by
    have := MvPolynomial.schwartz_zippel_totalDegree (h j) S
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul_right _ (b j))
  refine ⟨(Fintype.piFinset fun _ => S).image (none, ·) ∪ Finset.univ.biUnion fun j => (N j).image (some j, ·), ?_, fun u m =>
    ⟨by simp [m], fun j z => by simp [N, m, z]⟩⟩
  refine ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))).trans_lt ?_
  rw [Fintype.card_piFinset_const, two_mul, add_lt_add_iff_left]
  refine lt_of_mul_lt_mul_right (a := S.card) ?_ s0.le
  rw [Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => e j).trans_lt ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm (_ ^ k)]
  exact mul_lt_mul_of_pos_right c (by positivity)

section
variable {D : AuxStruct54} {p d d' M n : ℕ} {α β : aux_sym_5046 D.n ℚ} {v : aux_sym_360 p}
theorem aux_eq_lem_7136 (A B : aux_sym_5046 n ℤ) : aux_sym_3395 (A * B) = aux_sym_3395 A * aux_sym_3395 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_sym_1308 : aux_sym_3395 (1 : aux_sym_5046 n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem aux_lem_3805 : Function.Injective (aux_sym_3395 : aux_sym_5046 n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem aux_eq_lem_12289 (α β : aux_sym_5046 n ℚ) : aux_decl_38 (α * β) = aux_decl_38 α * aux_decl_38 β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_8533 : aux_decl_38 (1 : aux_sym_5046 n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem aux_lem_12298 (α β : aux_sym_5046 D.n ℚ) (y) : aux_sym_79 (α * β) y = aux_sym_79 α (aux_sym_79 β y) := (congrArg (· *ᵥ y) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec ..).symm
theorem aux_lem_7875 (y) : aux_sym_79 (1 : aux_sym_5046 D.n ℚ) y = y := (congrArg (· *ᵥ y) aux_eq_lem_4667).trans (one_mulVec y)
theorem aux_lem_4254 (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) :=
  ⟨L.aux_sym_10576.mul h.1 h'.1, fun y a => Set.mem_of_eq_of_mem (aux_lem_12298 α β y) (h.2 _ (h'.2 y a))⟩
theorem aux_lem_21038 : D.Hom D 1 := ⟨fun x => by simp, fun y a => Set.mem_of_eq_of_mem (aux_lem_7875 y) a⟩
theorem aux_sym_10118 {α : aux_sym_5046 n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, aux_sym_3395 A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem aux_iff_lem_2089 : aux_sym_10430 D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, aux_sym_3395 A = (d : ℚ) • α) ∧
    ∃ A, aux_sym_3395 A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨aux_sym_10118.2 h4 i j, aux_sym_10118.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, aux_sym_10118.1 fun i j => (h4 i j).1, aux_sym_10118.1 fun i j => (h4 j i).2⟩
theorem aux_eq_lem_8832 (h : aux_sym_10430 D D d α) : α * α⁻¹ = 1 := (aux_iff_lem_2089.1 h).2.1
theorem aux_eq_lem_14076 (h : aux_sym_10430 D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (aux_eq_lem_8832 h)
theorem aux_eq_lem_11144 (h : aux_sym_10430 D D d α) : α⁻¹⁻¹ = α := inv_eq_right_inv (aux_eq_lem_14076 h)
theorem aux_lem_33225 (h : aux_sym_10430 D D d α) : aux_sym_10430 D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := aux_iff_lem_2089.1 h
  exact ⟨h0, h3, _, h2, h1, aux_eq_lem_14076 h, fun i j => ⟨aux_sym_10118.2 h5 i j, aux_sym_10118.2 h4 j i⟩⟩
theorem aux_lem_5129 (h : aux_sym_10430 D D d α) (h' : aux_sym_10430 D D d' β) : aux_sym_10430 D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := aux_iff_lem_2089.1 h
  obtain ⟨aux_sym_6713, g1, g2, aux_sym_8244, ⟨A', aux_sym_10718⟩, B', aux_sym_1654⟩ := aux_iff_lem_2089.1 h'
  rw [aux_iff_lem_2089, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 aux_sym_6713, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], aux_lem_4254 h2 g2, aux_lem_4254 aux_sym_8244 h3,
    ⟨A * A', by rw [aux_eq_lem_7136, h4, aux_sym_10718, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [aux_eq_lem_7136, h5, aux_sym_1654, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem aux_lem_3587 (h : 0 < d) : aux_sym_10430 D D d 1 := ⟨h, aux_lem_21038, 1, aux_lem_21038, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem aux_eq_lem_4216 (h : aux_sym_10430 D D d α) : aux_decl_38 α * aux_decl_38 α⁻¹ = 1 := by rw [← aux_eq_lem_12289, aux_eq_lem_8832 h, aux_eq_lem_8533]
theorem aux_eq_lem_10626 (h : aux_sym_10430 D D d α) : aux_decl_38 α⁻¹ * aux_decl_38 α = 1 := by rw [← aux_eq_lem_12289, aux_eq_lem_14076 h, aux_eq_lem_8533]
theorem aux_eq_lem_14840 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_79 (aux_sym_3395 γ.1) y = aux_sym_47 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem aux_eq_lem_10227 {L : MatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : aux_sym_3583 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
theorem aux_lem_11536 (h : aux_sym_10430 D D d α) {A B : aux_sym_5046 D.n ℤ} (e : aux_sym_3395 A = α) (e' : aux_sym_3395 B = α⁻¹) : ∃ γ, auxDef_4889 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := aux_iff_lem_2089.1 h
  have i : A * B = 1 := aux_lem_3805 (by rw [aux_eq_lem_7136, e, e', h1, aux_sym_1308])
  let γ : aux_sym_5527 D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, aux_sym_47 γ y = aux_sym_79 α y := fun y => e ▸ (aux_eq_lem_14840 γ y).symm
  have z : ∀ x, aux_sym_3395 (ad D.L ℤ x) = ad D.L ℚ (aux_sym_7755 x) := aux_eq_lem_10227 (Int.castRingHom ℚ)
  refine ⟨γ, ⟨fun x => aux_lem_3805 ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((aux_lem_12298 _ _ y).symm.trans (by rw [h1, aux_lem_7875]))⟩⟩, rfl⟩
  rw [aux_eq_lem_7136, aux_eq_lem_7136, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem aux_lem_11211 (h : aux_sym_10430 D D d α) : L.aux_sym_10576 D.L (aux_decl_38 α) := fun x => by
  have e : ∀ i, aux_decl_38 α * aux_sym_5248 D.L ℂ (Pi.single i 1) = aux_sym_5248 D.L ℂ (aux_decl_38 α *ᵥ Pi.single i 1) * aux_decl_38 α := fun i => by
    have := congrArg aux_decl_38 (h.2.1.1 (Pi.single i 1))
    rw [aux_eq_lem_12289, aux_eq_lem_12289] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (aux_eq_lem_10227 (Rat.castHom ℂ) _).symm)).trans
      (this.trans (congrArg (· * aux_decl_38 α) ((aux_eq_lem_10227 (Rat.castHom ℂ) _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    · simp
  rw [aux_eq_lem_15803, aux_eq_lem_15803, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem aux_eq_lem_2452 (α : aux_sym_5046 D.n ℚ) (y) : aux_sym_135 (aux_sym_79 α y) = aux_decl_38 α *ᵥ aux_sym_135 y :=
  (eq_of_matrix_lem_759 _ y).trans (congrArg (· *ᵥ aux_sym_135 y) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
theorem of_prime_coprime_lem_5 (hp : p.Prime) (c : d.Coprime p) (h : aux_sym_10430 D D d α) : AuxNs133 (aux_sym_3135 v) (aux_decl_38 α) := fun i j => by
  obtain ⟨d0, -, -, -, ⟨A, e⟩, -⟩ := aux_iff_lem_2089.1 h
  have k := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  have := mul_mem (mem_of_prime_lem_55 hp (intCast_mem (aux_sym_3135 v) (d : ℤ)) (eq_of_prime_lem_144 hp (mt Int.natCast_dvd_natCast.1
    (hp.coprime_iff_not_dvd.1 c.symm)))) (intCast_mem _ (A i j))
  simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at k
  rwa [k, Int.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d0.ne')] at this
theorem aux_lem_4247 (hp : p.Prime) {α : aux_sym_5046 n ℚ} (h : AuxNs133 v.V.toSubring (aux_decl_38 α)) (k : ℕ) : (∃ A, aux_sym_3395 A = (p ^ k : ℚ) • α) → ∃ A, aux_sym_3395 A = α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rintro ⟨A, e⟩
    have : ∀ i j, (p : ℤ) ∣ A i j := fun i j => aux_lem_13051 (v := v) hp (by
      refine Eq.trans_lt (congrArg _ ?_) (aux_sym_10448 (mul_mem (pow_mem (natCast_mem _ p) k) (h i j)) v.lt)
      simpa [pow_succ', mul_assoc] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))
    choose B b using this
    refine ih ⟨of B, Matrix.ext fun i j => mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) ?_⟩
    simpa [pow_succ', mul_assoc, b] using congrFun₂ e i j
theorem aux_lem_5527 (c : M.Coprime p) {A B : aux_sym_5046 n ℤ} (h : Eqv p M (aux_sym_3395 A) (aux_sym_3395 B)) : aux_sym_2711 M A B := fun i j => by
  obtain ⟨k, Z, e⟩ := h
  refine (Nat.isCoprime_iff_coprime.2 (c.pow_right k)).dvd_of_dvd_mul_left ⟨Z i j, ?_⟩
  have := congrFun₂ e i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at this ⊢
  exact_mod_cast this
theorem aux_lem_5075 {α β : aux_sym_5046 n ℚ} (h : Eqv p M α β) : Eqv p M β α :=
  let ⟨k, A, e⟩ := h; ⟨k, -A, by rw [← neg_sub, smul_neg, e, ← smul_neg]; exact congrArg _ (map_neg (Int.castRingHom ℚ).mapMatrix A).symm⟩
theorem aux_sym_7850 (k : ℤ) (A : aux_sym_5046 n ℤ) : aux_sym_3395 (k • A) = (k : ℚ) • aux_sym_3395 A := Matrix.ext fun i j => Int.cast_mul k (A i j)
theorem aux_lem_4045 {α β γ : aux_sym_5046 n ℚ} (h : Eqv p M α β) (h' : Eqv p M β γ) : Eqv p M α γ :=
  let ⟨k, A, e⟩ := h; let ⟨k', A', e'⟩ := h'
  ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A', by
    rw [show aux_sym_3395 (_ + _) = aux_sym_3395 _ + aux_sym_3395 _ from map_add (Int.castRingHom ℚ).mapMatrix _ _, aux_sym_7850, aux_sym_7850]
    push_cast
    linear_combination (norm := module) (p : ℚ) ^ k' • e + (p : ℚ) ^ k • e'⟩
theorem aux_lem_1844 {α β γ : aux_sym_5046 n ℚ} {j : ℕ} (g : ∃ A, aux_sym_3395 A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (γ * α) (γ * β) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨j + k, B * A, by rw [aux_eq_lem_7136, b, ← mul_smul_comm, ← e, smul_mul_smul_comm, mul_sub, pow_add, Nat.cast_pow]⟩
theorem aux_lem_25132 {α β γ : aux_sym_5046 n ℚ} {j : ℕ} (g : ∃ A, aux_sym_3395 A = ((p ^ j : ℕ) : ℚ) • γ) (h : Eqv p M α β) : Eqv p M (α * γ) (β * γ) :=
  let ⟨k, A, e⟩ := h; let ⟨B, b⟩ := g
  ⟨k + j, A * B, by rw [aux_eq_lem_7136, b, ← smul_mul_assoc, ← e, smul_mul_smul_comm, sub_mul, pow_add, Nat.cast_pow]⟩
theorem aux_lem_7013 {α β : aux_sym_5046 n ℚ} {N : ℕ} (d : N ∣ M) (h : Eqv p M α β) : Eqv p N α β :=
  let ⟨k, A, e⟩ := h; let ⟨c, b⟩ := d
  ⟨k, (c : ℤ) • A, by rw [e, aux_sym_7850, smul_smul, b]; push_cast; rfl⟩
theorem aux_lem_24660 (hp : p.Prime) (c : M.Coprime p) {j j' : ℕ} (h : aux_sym_10430 D D (p ^ j) α) (h' : aux_sym_10430 D D (p ^ j') β) (e : Eqv p M α β)
    (m : AuxNs133 v.V.toSubring (aux_decl_38 (α⁻¹ * β))) (m' : AuxNs133 v.V.toSubring (aux_decl_38 (β⁻¹ * α))) : ∃ γ ∈ D.aux_sym_5807 M, β = α * aux_sym_3395 γ.1 := by
  have k := aux_lem_5129 (aux_lem_33225 h) h'
  obtain ⟨-, -, -, -, a, b⟩ := aux_iff_lem_2089.1 k
  rw [← pow_add, Nat.cast_pow] at a b
  obtain ⟨A, a⟩ := aux_lem_4247 hp m _ a
  obtain ⟨B, b⟩ := aux_lem_4247 hp (by rwa [Matrix.mul_inv_rev, aux_eq_lem_11144 h]) _ b
  obtain ⟨γ, g, rfl⟩ := aux_lem_11536 k a b
  refine ⟨γ, Subgroup.subset_closure ⟨g, aux_lem_5527 c ?_⟩, by rw [a, ← mul_assoc, aux_eq_lem_8832 h, one_mul]⟩
  rw [a, aux_sym_1308, ← aux_eq_lem_14076 h]
  exact aux_lem_1844 (aux_iff_lem_2089.1 h).2.2.2.2.2 (aux_lem_5075 e)
theorem aux_lem_2171 (hp : p.Prime) {j : ℕ} (h : aux_sym_10430 D D (p ^ j) α) (k : AuxNs133 v.V.toSubring ((p : ℂ) • aux_decl_38 α)) : ∃ A, aux_sym_3395 A = (p : ℚ) • α :=
  let ⟨A, e⟩ := (aux_iff_lem_2089.1 h).2.2.2.2.1
  aux_lem_4247 hp (fun i j => by simpa using k i j) j ⟨(p : ℤ) • A, by rw [aux_sym_7850, e, smul_comm]; push_cast; rfl⟩
theorem of_matrix_complex_lem_125 {l m : Type} [Finite l] [Finite m] {A : Matrix l m ℂ} (h : AuxNs133 aux_sym_4014.toSubalgebra.toSubring A) : aux_sym_298 fun _ v => AuxNs133 (aux_sym_3135 v) A :=
  aux_lem_25320 fun i => aux_lem_25320 fun j => aux_mem_lem_2650 (mem_algebraicClosure_iff.1 (h i j))
theorem of_matrix_lem_245 {l m : Type} (A : Matrix l m ℚ) : AuxNs133 aux_sym_4014.toSubalgebra.toSubring (A.map Rat.cast) := fun _ _ => SubfieldClass.ratCast_mem aux_sym_4014 _
end

end aux_sym_6671.aux_sym_9823.aux_sym_10149
