import Proofs.Matrix.MatrixLinearMapIdeal
import Proofs.Matrix.MatrixLocalRingSubring
import Proofs.Matrix.MatrixDetFinset22

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5566
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_5566
open aux_sym_7836 (AuxNs4060)
open aux_sym_10 (AuxNs1249 aux_sym_87 auxDef_3015)
variable {n N l l₀ R t d e k : ℕ} {H : AuxNs4060 N l} {H₀ : AuxNs4060 n l₀} {x y : ℤ}

section
variable (σ : Std H)
include σ
theorem aux_sym_302 {i} (a : 0 ≤ H.wt i) (z : H.wt i ≠ 0) : ∃ k b s j, H.wt b = Pi.single k 1 ∧ H.L.c i b s ≠ 0 ∧ H.wt j + H.wt s = 0 ∧
    H.wt i = H.wt j + H.wt b ∧ 0 ≤ H.wt j := by
  obtain ⟨_, _, ν, cr⟩ := σ.aux_lem_22895 z
  obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
    by_contra! f
    have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
    rw [cr.two] at this; omega
  have aux_sym_5336 : 0 < ν k := pos_of_mul_pos_right hk (a k)
  have aux_sym_5555 : 0 < H.wt i k := pos_of_mul_pos_left hk aux_sym_5336.le
  obtain ⟨b, hb⟩ := σ.base.1 k
  obtain ⟨s, hs⟩ := aux_sym_10.aux_decl_44 cr (a := b) (by rw [hb]; simpa using aux_sym_5336)
  obtain ⟨j, e⟩ := aux_sym_10.aux_sym_2786 σ s
  have e2 : H.wt i = H.wt j + H.wt b := by rw [H.aux_sym_8744 _ _ _ hs, eq_neg_of_add_eq_zero_right e]; abel
  refine ⟨k, b, s, j, hb, hs, (add_comm _ _).trans e, e2, fun u => ?_⟩
  have := congrFun e2 u
  have := a u
  by_cases f : u = k <;> simp_all
theorem aux_le_lem_5834 {p : ℕ → Fin N → Prop} (h0 : ∀ i, H.wt i = 0 → p 0 i) (h : ∀ (M : ℕ) i k b s j, H.wt b = Pi.single k 1 → H.L.c i b s ≠ 0 →
    H.wt j + H.wt s = 0 → H.wt i = H.wt j + H.wt b → H.wt i ⬝ᵥ 1 = M + 1 → p M j → p (M + 1) i) (M : ℕ) :
    ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 = M → p M i := by
  induction M with
  | zero => exact fun i a c => h0 i (by_contra fun z => (aux_sym_10.aux_lt_lem_574 a z).ne' c)
  | succ M ih =>
    intro i a c
    obtain ⟨k, b, s, j, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := aux_sym_302 σ a fun z => by simp [z] at c; omega
    exact h M i k b s j p1 p2 aux_sym_838 aux_sym_2364 c (ih j aux_sym_7726 (by rw [aux_sym_2364, add_dotProduct, p1] at c; simpa using c))
theorem aux_sym_2116 (i) : (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := by
  have p : ∀ i, 0 ≤ H.wt i → (H.wt i ⬝ᵥ 1).natAbs < N ∧ ∀ k, (H.wt i k).natAbs < N := fun i a => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    have := aux_le_lem_5834 σ (p := fun M _ => Finset.range (M + 1) ⊆ Finset.univ.image fun j => (H.wt j ⬝ᵥ 1).natAbs)
      (fun i z => by simpa using ⟨i, by simp [z]⟩) (fun M i _ _ _ _ _ _ _ _ c ih => by
        rw [Finset.range_add_one]; exact Finset.insert_subset (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩) ih) M i a c
    have := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at this
    refine ⟨by omega, fun k => ?_⟩
    have q : H.wt i k * 1 ≤ H.wt i ⬝ᵥ 1 := Finset.single_le_sum (f := fun k => H.wt i k * 1) (fun k _ => by simpa using a k) (Finset.mem_univ k)
    have : 0 ≤ H.wt i k := a k
    omega
  refine (σ.base.2 i).elim (p i) fun a => ?_
  obtain ⟨j, e⟩ := aux_sym_10.aux_sym_2786 σ i
  simpa [eq_neg_of_add_eq_zero_right e] using p j (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 a)
theorem aux_sym_7452 {i} (c : H.wt i ⬝ᵥ 1 = 1) : ∃ k, H.wt i = Pi.single k 1 := by
  have a := (σ.base.2 i).resolve_right fun a => (c ▸ one_pos : 0 < H.wt i ⬝ᵥ 1).not_ge (Finset.sum_nonpos fun k _ => by simpa using a k)
  obtain ⟨k, b, s, j, p1, -, -, aux_sym_2364, aux_sym_7726⟩ := aux_sym_302 σ a fun z => by simp [z] at c
  rw [aux_sym_2364, add_dotProduct, p1] at c
  exact ⟨k, by rw [aux_sym_2364, p1, show H.wt j = 0 from by_contra fun z => (aux_sym_10.aux_lt_lem_574 aux_sym_7726 z).ne' (by simpa using c), zero_add]⟩
theorem aux_le_lem_36 : l ≤ N := σ.rank ▸ (Finset.card_filter_le _ _).trans (by simp)
theorem Sc.wt (s : Sc R H.L) (i k) : aux_sym_7419 R 1 (H.wt i k) := by have := (aux_sym_2116 σ i).2 k; have := s.1; rw [aux_sym_7419, pow_one]; omega
end
section
variable (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem aux_le_lem_104 : (aux_sym_9261 H.L ℤ).det.natAbs + 3 ≤ aux_sym_6157 R 3 := by
  have := (det_lem_48 h s.1 s.aux_sym_9261).aux_sym_8248 (k := 2) h (by nlinarith)
  have : 99 * aux_sym_6157 R 2 ≤ aux_sym_6157 R 3 := aux_lem_8076 h
  have := aux_le_lem_8309 (k := 2) h
  omega
omit σ in
theorem aux_sym_2600 {i j m ν} (c : AuxNs1361 H i j m ν) : m.natAbs ≤ aux_sym_6157 R 3 := c.aux_sym_5494 ▸ (s.aux_sym_1028 h _ _ _ _).aux_sym_8248 h ((by omega : 4 ≤ R).trans (Nat.le_self_pow (by omega) R))
theorem aux_lem_24504 {c : ℕ} (e : aux_sym_6157 R 3 ≤ c) (A : Type) [CommRing A] (u : IsUnit (c.factorial : A)) : aux_sym_8465 H A ∧ AuxNs1249 H A ∧ aux_sym_1905 H A := by
  have γ := σ.aux_sym_1573 ((aux_le_lem_104 σ s h).trans e) u
  have ln := (aux_le_lem_36 σ).trans s.1
  have k : ∀ {d z}, aux_sym_7419 R d z → d ≤ R ^ 2 → z ≠ 0 → IsUnit (z : A) := fun a b z => aux_sym_9398 u z ((a.aux_sym_8248 h b).trans ((aux_le_lem_3308 h (by omega)).trans e))
  obtain ⟨μ, hμ⟩ := aux_sym_10436 h ln 2
  refine ⟨⟨γ, σ, fun d => aux_sym_9398 u d.ne ((aux_sym_2600 s h d).trans e), μ, fun a b f => ?_⟩, ⟨γ, σ, fun i j a b => ?_,
    fun a b j => k ((s.wt σ a j).aux_sym_60 h (s.wt σ b j)) (by nlinarith), fun i a b => k (s.c i a b) (by nlinarith)⟩, fun f a b j =>
      k (((s.wt σ a j).le h).aux_sym_60 h (sum_lem_37 (by simpa using ln) fun i => (s.wt σ b i).mul (s.wt σ (f i) j))) (by nlinarith)⟩
  · obtain ⟨p, q⟩ := hμ (H.wt a - H.wt b) fun j => (s.wt σ a j).aux_sym_60 h (s.wt σ b j)
    rw [← sub_dotProduct]
    exact k q (by nlinarith) (mt p (sub_ne_zero.2 f))
  · obtain ⟨m, ν, d⟩ := σ.aux_sym_3150 a b
    exact ⟨m, ν, d, aux_sym_9398 u d.ne ((aux_sym_2600 s h d).trans e)⟩
end

variable (H H₀) in
structure AuxStruct196 (r : Fin N → Fin n) {K : Type} [Field K] (Q : Matrix (Fin N) (Fin n) K) : Prop where
  aux_sym_1573 : AuxNs1249 H K
  hm : ∀ x, Q * ad H₀.L K x = ad H.L K (Q *ᵥ x) * Q
  aux_sym_638 : ∀ i, H.wt i ≠ 0 → H₀.wt (r i) ≠ 0 ∧ Q i (r i) ≠ 0 ∧ (∀ a, a ≠ i → Q a (r i) = 0) ∧ ∀ j, j ≠ r i → Q i j = 0
  aux_sym_1389 : ∀ a j, H.wt a = 0 → H₀.wt j ≠ 0 → Q a j = 0
  aux_sym_2804 : ∀ i k, H.wt i = Pi.single k 1 → Q i (r i) = 1
section
variable {r : Fin N → Fin n} {K : Type} [Field K] {Q : Matrix (Fin N) (Fin n) K} (q : AuxStruct196 H H₀ r Q) {i j : Fin N}
include q
theorem AuxStruct196.aux_sym_6188 {A : aux_sym_5046 n K} {B : aux_sym_5046 N K} (e : Q * A = B * Q) (a : H.wt i ≠ 0) (b : H.wt j ≠ 0) : Q i (r i) * A (r i) (r j) = B i j * Q j (r j) := by
  have := congrFun₂ e i (r j)
  rwa [mul_apply, mul_apply, Finset.sum_eq_single_of_mem (r i) (Finset.mem_univ _) fun c _ f => by rw [(q.aux_sym_638 i a).2.2.2 c f, zero_mul],
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun c _ f => by rw [(q.aux_sym_638 j b).2.2.1 c f, mul_zero]] at this
theorem AuxStruct196.E (a : H.wt i ≠ 0) : Q * (H₀.L.c (r i)).map (Int.cast : ℤ → K) = Q i (r i) • (H.L.c i).map (Int.cast : ℤ → K) * Q := by
  rw [← aux_sym_7816, ← aux_sym_7816, q.hm, ← aux_sym_8511]
  exact congrArg (ad H.L K · * Q) (funext fun c => by by_cases f : c = i <;> simp [f, (q.aux_sym_638 i a).2.2.1 c])
theorem AuxStruct196.aux_decl_385 (a : H.wt i ≠ 0) (e : H.wt i + H.wt j = 0) : (((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) : K) ≠ 0 ∧
    ((H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)) (r i) (r i) : ℤ) =
      Q i (r i) * Q j (r j) * ((H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i : ℤ) := by
  obtain ⟨m, ν, c, u⟩ := q.aux_sym_1573.aux_sym_3150 i j a e
  have := q.aux_sym_6188 (A := (Int.castRingHom K).mapMatrix (H₀.L.c (r i) * H₀.L.c (r j) - H₀.L.c (r j) * H₀.L.c (r i)))
    (B := (Q i (r i) * Q j (r j)) • (Int.castRingHom K).mapMatrix (H.L.c i * H.L.c j - H.L.c j * H.L.c i)) (by
      simp only [map_sub, map_mul, RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.mul_sub, ← Matrix.mul_assoc, q.E a, q.E c.aux_lem_193]
      simp only [Matrix.mul_assoc, q.E a, q.E c.aux_lem_193, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul]
      module) a a
  exact ⟨c.aux_sym_5494 ▸ u.ne_zero, mul_left_cancel₀ (q.aux_sym_638 i a).2.1 (this.trans (mul_comm _ _))⟩
end
variable (H H₀) in
def aux_sym_2504 (r : Fin N → Fin n) (t d : ℕ) (a : Fin N) (j : Fin n) : Prop := ∃ u v : ℤ, aux_sym_7419 t d u ∧ aux_sym_7419 t d v ∧
  ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), AuxStruct196 H H₀ r Q → (v : K) ≠ 0 ∧ v * Q a j = u
theorem aux_sym_4111 (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) (a j) : aux_sym_2504 H H₀ r R (R ^ 2) a j := by
  have z : ∀ {d a j}, (∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), AuxStruct196 H H₀ r Q → Q a j = 0) → aux_sym_2504 H H₀ r R d a j := fun f =>
    ⟨0, 1, aux_lem_21789, aux_lem_20130 h, fun K _ Q q => by simp [f K Q q]⟩
  have p : ∀ i, 0 ≤ H.wt i → H.wt i ≠ 0 → aux_sym_2504 H H₀ r R (5 * R) i (r i) := fun i a b => by
    obtain ⟨M, c⟩ := Int.eq_ofNat_of_zero_le (dotProduct_nonneg_of_nonneg a zero_le_one)
    obtain ⟨u, v, f1, f2, aux_sym_2616⟩ := aux_le_lem_5834 σ (p := fun M i => H.wt i ≠ 0 → aux_sym_2504 H H₀ r R (5 * M) i (r i)) (fun i z f => (f z).elim)
      (fun M i k b s' j p1 p2 aux_sym_838 aux_sym_2364 _ ih i0 => by
        by_cases aux_sym_3336 : H.wt j = 0
        · exact ⟨1, 1, aux_lem_20130 h, aux_lem_20130 h, fun K _ Q q => by simp [q.aux_sym_2804 i k (by rw [aux_sym_2364, aux_sym_3336, zero_add, p1])]⟩
        obtain ⟨u, v, f1, f2, aux_sym_2616⟩ := ih aux_sym_3336
        refine ⟨_, _, (f1.mul (s.aux_sym_1028 h j s' j j)).mul (s₀.c (r i) (r b) (r s')), (f2.mul (s₀.aux_sym_1028 h (r j) (r s') (r j) (r j))).mul (s.c i b s'),
          fun K _ Q q => ?_⟩
        obtain ⟨g1, g2⟩ := aux_sym_2616 K Q q
        obtain ⟨aux_sym_8244, aux_sym_10718⟩ := q.aux_decl_385 aux_sym_3336 aux_sym_838
        have aux_sym_1654 := q.aux_sym_6188 (q.E i0) (i := b) (by simp [p1]) (aux_sym_10.aux_ne_zero_lem_1050 aux_sym_838 aux_sym_3336)
        rw [q.aux_sym_2804 b k p1, Matrix.smul_apply, map_apply, map_apply, smul_eq_mul, one_mul] at aux_sym_1654
        simp only [Int.cast_mul, aux_sym_10718, aux_sym_1654, ← g2]
        exact ⟨mul_ne_zero (mul_ne_zero g1 (mul_ne_zero (mul_ne_zero (q.aux_sym_638 j aux_sym_3336).2.1 (q.aux_sym_638 _ (aux_sym_10.aux_ne_zero_lem_1050 aux_sym_838 aux_sym_3336)).2.1) aux_sym_8244))
          (q.aux_sym_1573.str _ _ _ p2).ne_zero, by ring⟩) M i a c b
    have := (aux_sym_2116 σ i).1
    have := s.1
    exact ⟨u, v, f1.le h, f2.le h, aux_sym_2616⟩
  have aux_sym_7689 : 5 * R + 4 ≤ R ^ 2 := by nlinarith
  by_cases a0 : H.wt a = 0
  · by_cases aux_sym_3336 : H₀.wt j = 0
    swap
    · exact z fun K _ Q q => q.aux_sym_1389 a j a0 aux_sym_3336
    refine ⟨cramer (aux_sym_9261 H.L ℤ) (fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) a, (aux_sym_9261 H.L ℤ).det,
      (det_lem_48 (d := 4) h s.1 fun b c => ?_).le h, (det_lem_48 h s.1 s.aux_sym_9261).le h, fun K _ Q q => ⟨det_eq_lem_81 (H := H) (R := K) ▸ q.aux_sym_1573.aux_sym_9261.ne_zero, ?_⟩⟩
    · rw [updateCol_apply]
      split_ifs
      exacts [(sum_lem_37 (by simpa using s.1) fun i => (s.c b i i).mul (e := 1) (by split_ifs; exacts [aux_lem_21789, s₀.c _ _ _])).le h, s.aux_sym_9261 b c]
    have c : Q *ᵥ Pi.single j 1 ∈ submoduleDef_96 H K {0} := fun i f => by simpa using (q.aux_sym_638 i f).2.2.2 j fun g => (q.aux_sym_638 i f).1 (g ▸ aux_sym_3336)
    obtain ⟨t, e⟩ := σ.aux_eq_lem_10311 c
    have e2 : ∀ i, (((if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i) : ℤ)) : K) = aux_sym_92 H t i i := fun i => by
      split_ifs with f
      · simp [aux_sym_92, f]
      · have := q.aux_sym_6188 (q.hm (Pi.single j 1)) f f
        rw [aux_sym_7816, e, mul_comm] at this
        exact mul_right_cancel₀ (q.aux_sym_638 i f).2.1 this
    have aux_sym_7858 := congrArg ((Int.castRingHom K) ∘ ·) (mulVec_cramer (aux_sym_9261 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i))
    have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 q.aux_sym_1573.aux_sym_9261) (a₁ := ((aux_sym_9261 H.L ℤ).det : K) • Q *ᵥ Pi.single j 1)
      (a₂ := (Int.castRingHom K) ∘ cramer (aux_sym_9261 H.L ℤ) fun b => ∑ i, H.L.c b i i * if H.wt i = 0 then 0 else H₀.L.c j (r i) (r i)) (funext fun b => by
        rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct b (aux_sym_9261 H.L K *ᵥ Q *ᵥ _), trace_eq_lem_82, e, aux_sym_7816]
        refine Eq.trans ?_ ((congrFun aux_sym_7858 b).symm.trans ((Int.castRingHom K).map_mulVec _ _ b))
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eq_intCast, e2]
        simp [aux_sym_92, trace])
    simpa using congrFun this a
  by_cases f : j = r a
  swap
  · exact z fun K _ Q q => (q.aux_sym_638 a a0).2.2.2 j f
  subst f
  rcases σ.base.2 a with b | b
  · exact let ⟨u, v, f1, f2, aux_sym_2616⟩ := p a b a0; ⟨u, v, f1.le h, f2.le h, aux_sym_2616⟩
  obtain ⟨i, e⟩ := aux_sym_10.aux_sym_2786 σ a
  have i0 := aux_sym_10.aux_ne_zero_lem_1050 e a0
  obtain ⟨u, v, f1, f2, aux_sym_2616⟩ := p i (eq_neg_of_add_eq_zero_right e ▸ neg_nonneg.2 b) i0
  refine ⟨_, _, (f2.mul (s₀.aux_sym_1028 h (r a) (r i) (r a) (r a))).le h, (f1.mul (s.aux_sym_1028 h a i a a)).le h, fun K _ Q q => ?_⟩
  obtain ⟨g1, g2⟩ := aux_sym_2616 K Q q
  obtain ⟨aux_sym_8244, aux_sym_10718⟩ := q.aux_decl_385 a0 e
  simp only [Int.cast_mul, aux_sym_10718, ← g2]
  exact ⟨mul_ne_zero (mul_ne_zero g1 (q.aux_sym_638 i i0).2.1) aux_sym_8244, by ring⟩
theorem den (σ : Std H) (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R) (r : Fin N → Fin n) : ∃ (D : ℤ) (δ : Matrix (Fin N) (Fin n) ℤ),
    aux_sym_7419 R (R ^ 5) D ∧ (∀ a j, aux_sym_7419 R (R ^ 5) (δ a j)) ∧ ∀ (K : Type) [Field K] (Q : Matrix (Fin N) (Fin n) K), AuxStruct196 H H₀ r Q →
      (D : K) ≠ 0 ∧ δ.map (Int.cast : ℤ → K) = (D : K) • Q := by
  choose u v f1 f2 aux_sym_2616 using fun p : Fin N × Fin n => aux_sym_4111 σ s s₀ h r p.1 p.2
  have c : ∀ T : Finset (Fin N × Fin n), R ^ 2 + R ^ 2 * T.card ≤ R ^ 5 := fun T => by
    have a : T.card ≤ R * R := T.card_le_univ.trans (by simpa using Nat.mul_le_mul s.1 s₀.1)
    rw [← mul_one_add, pow_add R 2 3]
    exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h h])
  refine ⟨∏ p, v p, of fun a j => u (a, j) * ∏ p ∈ Finset.univ.erase (a, j), v p, (prod_lem_79 f2).le h (le_of_add_le_right (c _)),
    fun a j => ((f1 _).mul (prod_lem_79 f2)).le h (c _), fun K _ Q q =>
      ⟨by rw [Int.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun p _ => (aux_sym_2616 p K Q q).1, Matrix.ext fun a j => ?_⟩⟩
  rw [map_apply, of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (a, j)), Int.cast_mul, Int.cast_mul, ← (aux_sym_2616 (a, j) K Q q).2]
  exact mul_right_comm _ _ _
section
variable {K : Type} [Field K] {w : auxDef_3015 l} {g g' : aux_sym_5046 N K} (σ : Std H) (ht : ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1) (s : aux_sym_9970 H w g g')
include σ ht s
theorem aux_lem_17033 : aux_sym_9970 H w.symm g' g := ⟨mul_eq_one_comm.1 s.inv, s.hm.aux_decl_130 s.inv, s.mon.aux_decl_130 s.inv, fun a b k p q => by
  have e : H.wt b = w (H.wt a) := by rw [q, w.apply_symm_apply]
  obtain ⟨k', f⟩ := aux_sym_7452 σ (i := a) (by rw [← ht, ← e, p]; simp)
  have := congrFun₂ (show g' * g = 1 from mul_eq_one_comm.1 s.inv) a a
  rwa [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun c _ u => by rw [s.mon.aux_sym_139 (by simp [f]) e c u, mul_zero],
    s.aux_sym_2804 b a k' f e, mul_one, one_apply_eq] at this⟩
theorem aux_lem_27244 (δ : AuxNs1249 H K) {r} (e : ∀ a, H.wt a = w (H.wt (r a))) : AuxStruct196 H H r g := ⟨δ, s.hm, fun i a =>
    have z : H.wt (r i) ≠ 0 := fun z => a (by rw [e, z, map_zero])
    ⟨z, let ⟨b, f⟩ := aux_sym_10.aux_ne_zero_lem_562 s.inv (r i); not_not.1 (mt (s.mon.aux_sym_139 z (e i) b) f) ▸ f, s.mon.aux_sym_139 z (e i), fun j f => s.mon i j fun u =>
      f (H.one _ _ (w.injective ((e i).symm.trans u)) z).symm⟩,
  fun a j p q => s.mon a j fun u => q (w.map_eq_zero_iff.1 (u.symm.trans p)), fun i k p =>
    let ⟨k', f⟩ := aux_sym_7452 σ (i := r i) (by rw [← ht, ← e, p]; simp); s.aux_sym_2804 i _ k' f (e i)⟩
end
theorem aux_eq_lem_13728 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : auxDef_3015 l} (d : auxDef_12314 H w) (c : ℕ) (e : aux_sym_6157 R 6 ≤ c) : ∃ δ δ' : aux_sym_5046 N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : aux_sym_5046 N k, aux_sym_9970 H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → aux_sym_9970 H w (aux_sym_43 r δ) (aux_sym_43 r δ') := by
  choose r hr using d.2.1
  choose r' hr' using d.1
  obtain ⟨D, δ, a1, a2, a3⟩ := den σ s s h r
  obtain ⟨D', δ', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := den σ s s h r'
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (aux_lem_24504 σ s h ((aux_le_lem_3308 h (by omega)).trans e) k u).2.1
  obtain ⟨c1, c2⟩ := a3 k g (aux_lem_27244 σ d.2.2 q γ fun a => by rw [hr, w.apply_symm_apply])
  obtain ⟨aux_sym_10146, aux_sym_10046⟩ := aux_sym_5404 k g' (aux_lem_27244 σ (fun v => by rw [← d.2.2, w.apply_symm_apply]) (aux_lem_17033 σ d.2.2 q) γ fun a => by
    rw [hr', w.symm_apply_apply])
  have aux_sym_5882 : 2 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, aux_sym_7419 R (2 * R ^ 5 + 8) x → aux_sym_7419 R (2 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (aux_sym_9398 u o (((a.aux_sym_60 h b).aux_sym_8248 h aux_sym_5882).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, aux_sym_7419 R (R ^ 5) D → (D : k) ≠ 0 → ∀ δ : aux_sym_5046 N ℤ, ∃ y : A, y * D = 1 ∧ aux_sym_43 x (((c.factorial : ℤ) / D) • δ) = aux_sym_43 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.aux_sym_8248 h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [aux_sym_43, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := i D a1 c1 δ
  obtain ⟨y', h_step_28263, aux_sym_9215⟩ := i D' aux_sym_8407 aux_sym_10146 δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ aux_sym_10046
  rw [y2, aux_sym_9215]
  refine ⟨Matrix.ext fun a b => ?_, aux_lem_1673 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((aux_lem_16979 s.1 a2 aux_sym_6691 a b).le h) (((a1.mul aux_sym_8407).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [aux_lem_20130 h, aux_lem_21789])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [aux_sym_43, aux_sym_43, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, aux_sym_2778, h_step_28263, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (aux_lem_16979 s.1 a2 (s.c j) a b)).le h) ((aux_lem_16979 (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => sum_lem_37 (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [aux_sym_7816] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [aux_sym_7816]
    simp only [aux_sym_43, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, aux_sym_2778, one_mul]
  · simp [aux_sym_43, z ((a2 a b).le h) aux_lem_21789 (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [aux_sym_43, z ((a2 a b).le h) (a1.le h) (by rw [en, q.aux_sym_2804 a b j p f, mul_one])] using aux_sym_2778
theorem aux_lem_356 {M ι : Type} [Monoid M] [Fintype ι] {S : Set M} (f : M → ι) (i : Set.InjOn f (Submonoid.closure S)) {x}
    (m : x ∈ Submonoid.closure S) : ∃ L : List M, L.length ≤ Fintype.card ι ∧ (∀ y ∈ L, y ∈ S) ∧ L.prod = x := by
  obtain ⟨L, a, rfl⟩ := Submonoid.exists_list_of_mem_closure m
  induction e : L.length using Nat.strong_induction_on generalizing L with | _ n ih =>
  subst e
  by_cases! c : L.length ≤ Fintype.card ι
  · exact ⟨L, c, a, rfl⟩
  have t : ∀ j, (L.take j).prod ∈ Submonoid.closure S := fun j => list_prod_mem fun y u => Submonoid.subset_closure (a y (List.mem_of_mem_take u))
  obtain ⟨p, q, lt, e⟩ : ∃ p q : Fin L.length, p < q ∧ f (L.take p).prod = f (L.take q).prod := by
    obtain ⟨p, q, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin L.length => f (L.take j).prod) (by simpa using c)
    exact ne.lt_or_gt.elim (fun u => ⟨p, q, u, e⟩) fun u => ⟨q, p, u, e.symm⟩
  have e' : (L.take p ++ L.drop q).prod = L.prod := by rw [List.prod_append, i (t p) (t q) e, List.prod_take_mul_prod_drop]
  exact e' ▸ ih _ (by have := q.2; have : p.1 < q.1 := lt; simp; omega) _
    (fun y u => a y ((List.mem_append.1 u).elim List.mem_of_mem_take List.mem_of_mem_drop)) (e'.symm ▸ m) rfl
open aux_sym_10 in
theorem mem_of_subring_lem_11 (σ : Std H) (Λ : AuxStruct24 l) (A : Type) [CommRing A] (B : Subring A) (γ : AuxNs1249 H B) : ∀ g ∈ aux_sym_3053 H Λ B,
    aux_sym_7815 H B (aux_sym_9284 H B {i | H.wt i ∈ Λ}) (3 * (N + 1) ^ N) g := fun g ⟨a, w, b, ω, c, d⟩ => by
  classical
  obtain ⟨L, l1, aux_sym_1247, rfl⟩ := aux_lem_356 (ι := Fin N → Option (Fin N)) (fun ω j => if u : ω (H.wt j) ∈ Set.range H.wt then some u.choose else none)
    (fun ω p ω' q e => LinearMap.pi_ext fun k z => by
      obtain ⟨j, f⟩ := σ.base.1 k
      have p' := (σ.aux_mem_lem_99 p).1 _ ⟨j, rfl⟩
      have q' := (σ.aux_mem_lem_99 q).1 _ ⟨j, rfl⟩
      have := congrFun e j
      simp only [dif_pos p', dif_pos q', Option.some.injEq] at this
      rw [← mul_one z, ← smul_eq_mul, Pi.single_smul, map_smul, map_smul, ← f, ← p'.choose_spec, ← q'.choose_spec, this]) c
  have k : ∀ L : List (aux_decl_845 l), (∀ y ∈ L, y ∈ aux_sym_4259 H (· ∈ Λ)) → ∃ (g : aux_sym_5046 N A) (w : auxDef_3015 l), aux_sym_87 H w g ∧ (∀ v, w v = L.prod v) ∧
      aux_sym_7815 H B (aux_sym_9284 H B {i | H.wt i ∈ Λ}) (3 * L.length) g := fun L u => by
    induction L with
    | nil => exact ⟨1, _, aux_lem_4425 (one_mem (T H B)), fun _ => rfl, .tor (one_mem _)⟩
    | cons y L ih =>
      obtain ⟨g', w', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := ih fun y v => u y (List.mem_cons_of_mem _ v)
      obtain ⟨i, j, m, ν, c, h, rfl⟩ := u y List.mem_cons_self
      obtain ⟨m', _, c', u⟩ := γ.aux_sym_3150 i j c.aux_sym_231 c.aux_sym_2786
      obtain ⟨b, p, q⟩ := γ.aux_mem_lem_1192 c (by rwa [c.aux_sym_5494, ← c'.aux_sym_5494])
      have r : aux_sym_9284 H B {i | H.wt i ∈ Λ} i 1 := ⟨c.aux_sym_231, h, one_mem _⟩
      have r' : aux_sym_9284 H B {i | H.wt i ∈ Λ} j b := ⟨c.aux_lem_193, aux_mem_lem_1490 c.aux_sym_2786 h, p⟩
      exact ⟨_, _, q.mul aux_sym_8407, fun v => by rw [AddEquiv.trans_apply, aux_sym_6691]; rfl, (aux_sym_7815.mul aux_decl_244 (N := 3)
        ⟨[(i, 1), (j, b), (i, 1)], le_rfl, by simp [r, r'], 1, one_mem _, by simp [mul_assoc]⟩ aux_sym_5404).mono (by simp; omega) fun _ _ => id⟩
  obtain ⟨aux_sym_6713, aux_sym_6643, p, q, r⟩ := k L aux_sym_1247
  obtain ⟨t, t1, rfl⟩ := (γ.map B.subtype).aux_decl_310 γ.two a r.G (fun s t z => b s t (by rwa [d, ← q])) p
  exact (r.mul aux_decl_244 (.tor t1)).mono (by simpa using l1) fun _ _ => id

end aux_sym_4729.aux_sym_5566
