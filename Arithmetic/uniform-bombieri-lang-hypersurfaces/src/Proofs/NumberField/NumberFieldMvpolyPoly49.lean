import Proofs.NumberField.NumberFieldMvpolyPoly44
import Proofs.NumberField.NumberFieldMvpolyPoly14
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs MvPolynomial AuxNs604
noncomputable section
section
variable {k Φ ι κ : Type} [Field k] [Field Φ] [Algebra k Φ] [Fintype ι] [Fintype κ] {v O : aux_sym_9762 k Φ} {x : Φ}
  {y : ι → Φ} {p : ι → k}
omit [Fintype ι] in
theorem aux_lem_23878 {h : Φ} (c : v.AuxNs4442 (h • y) p) : v.AuxNs4442 y p :=
  ⟨c.1, c.2.elim fun a e => ⟨a * h, fun i => by rw [mul_assoc]; exact e i⟩⟩
omit [Fintype κ] in
theorem aux_lem_18597 (c : v.AuxNs4442 y p) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : v.AuxNs4442 (fun i => aeval y (G i)) fun i => eval p (G i) :=
  ⟨fun e => c.1 (nd p (congrFun e)), c.2.elim fun s e => ⟨s ^ a, fun i => by
    rw [← aeval_eq_lem_68 (hG i)]; exact aux_sym_6874 zero_le_one e _⟩⟩
theorem aux_sym_8476 [Infinite k] {A : MvPolynomial (Fin 2) k} {m : ℕ} (hA : A.IsHomogeneous m) (hx : Transcendental k x)
    (h : aeval ![x, 1] A = 0) : A = 0 := by
  have ev : ∀ {L : Type} [CommRing L] [Algebra k L] (c : L),
      Polynomial.aeval c (aeval ![Polynomial.X, 1] A : Polynomial k) = aeval ![c, 1] A := fun c => by
    rw [comp_aeval_apply]
    exact congrArg (aeval · A) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := _root_.transcendental_iff.1 hx _ ((ev x).trans h)
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right (X_ne_zero 1)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, map_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_eq_lem_68 hA] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))
theorem aux_lem_7839 {c : k} (h : aux_sym_9184 v x c) : v.AuxNs4442 ![x, 1] ![c, 1] :=
  ⟨fun e => one_ne_zero (congrFun e 1), 1, Fin.forall_fin_two.2 ⟨by simpa [aux_sym_9184] using h, by simp⟩⟩
theorem aux_lem_654 (h : O.aux_sym_61 x < 0) : O.AuxNs4442 ![x, 1] ![1, 0] :=
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  ⟨fun e => one_ne_zero (congrFun e 0), x⁻¹, Fin.forall_fin_two.2
    ⟨by simp [x0], by simpa using (O.aux_lem_9524 x⁻¹).mono (m := 1) (by rw [O.aux_eq_lem_15486]; omega)⟩⟩
omit [Fintype ι] in
theorem aux_lem_22174 (c : v.AuxNs4442 y p) {a : k} (a0 : a ≠ 0) : v.AuxNs4442 y (a • p) :=
  ⟨smul_ne_zero a0 c.1, c.2.elim fun u e => ⟨a • u, fun j => by
    convert (e j).smul a using 1
    rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩⟩
theorem aux_sym_567.aux_decl_853 (h : aux_sym_567 O x) : O.aux_decl_853 ![x, 1] = O.aux_sym_61 x ∧ ∀ v, v ≠ O → v.aux_decl_853 ![x, 1] = 0 :=
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  ⟨aux_sym_9762.aux_eq_lem_7032 (i := 0) (Fin.forall_fin_two.2 ⟨O.aux_lem_9524 x, O.aux_sym_6020.mono h.neg.le⟩) (by simp [O.aux_iff_lem_29 x0]),
    fun v aux_sym_6589 => aux_sym_9762.aux_eq_lem_7032 (i := 1) (Fin.forall_fin_two.2 ⟨h.reg v aux_sym_6589, v.aux_sym_6020⟩) (by simp [aux_sym_9762.aux_sym_6017])⟩

variable [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ]
theorem aux_sym_10539 (hy : y ≠ 0) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) (v : aux_sym_9762 k Φ) :
    (fun i => aeval y (G i)) ≠ 0 ∧ v.aux_decl_853 (fun i => aeval y (G i)) = a * v.aux_decl_853 y := by
  obtain ⟨t, ht⟩ := v.aux_lem_30106 hy
  obtain ⟨i, hi⟩ := not_forall.1 (mt (nd t) ht.1)
  rw [← ht.aux_iff_lem_1017 (hG i), aux_sym_9762.aux_iff_lem_1017 (hG i)] at hi
  exact ⟨fun e => hi ((congrFun e i).symm ▸ v.aux_sym_9741 _), aux_sym_9762.aux_eq_lem_7032 (i := i)
    (fun j => by simpa using (aux_sym_9762.aux_iff_lem_1017 (hG j)).1 (v.aux_lem_30857 y _)) hi⟩
theorem aux_sym_567.aux_sym_195 (h : aux_sym_567 O x) {t : Fin 2 → k} (ht : t ≠ 0) : ∃ v : aux_sym_9762 k Φ, v.AuxNs4442 ![x, 1] t := by
  by_cases e : t 1 = 0
  · refine ⟨O, ?_⟩
    convert aux_lem_22174 (aux_lem_654 h.neg) (a := t 0) fun s => ht (_root_.funext (Fin.forall_fin_two.2 ⟨s, e⟩))
    exact _root_.funext (Fin.forall_fin_two.2 (by simp [e]))
  obtain ⟨a1, -, -⟩ := h.aux_sym_60 (t 0 / t 1)
  obtain ⟨T, t1, t2⟩ := finset_sum_lem_13 (k := k) (x - algebraMap k Φ (t 0 / t 1))
  obtain ⟨v, aux_sym_6589, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by have := a1.neg; rw [a1.reg.aux_lem_15331]; omega))
  refine ⟨v, ?_⟩
  convert aux_lem_22174 (aux_lem_7839 (v.aux_sym_6017.2 (.inr ((t1 v).1 aux_sym_6589)))) e
  exact _root_.funext (Fin.forall_fin_two.2 (by simp [mul_div_cancel₀ _ e]))
theorem aux_sym_567.aux_decl_80 (h : aux_sym_567 O x) (h1 : O.aux_sym_61 x = -1) (N : ℕ) : ∀ b, aux_sym_8954 O b → O.aux_sym_10637 b (-N) →
    ∃ A : MvPolynomial (Fin 2) k, A.IsHomogeneous N ∧ aeval ![x, 1] A = b := by
  induction N with
  | zero =>
    intro b r e
    obtain ⟨c, rfl⟩ := r.const ((aux_lem_1161 O le_rfl).1 e)
    exact ⟨C c, isHomogeneous_C _ c, aeval_C _ c⟩
  | succ N ih =>
    intro b r e
    obtain ⟨c, hc⟩ := aux_sym_27 (pow_ne_zero (N + 1) fun e : x = 0 => by simp [e] at h1) (e.mono (by simp [h1]))
    obtain ⟨A, a1, a2⟩ := ih _ (fun v aux_sym_6589 => (r v aux_sym_6589).aux_sym_60 ((h.reg.pow _ v aux_sym_6589).smul c)) (hc.mono (by simp [h1]))
    exact ⟨_, (a1.mul (isHomogeneous_X k 1)).add ((isHomogeneous_X_pow 0 _).C_mul c), by simp [a2, Algebra.smul_def]⟩
end

variable {K : Type} [Field K] [NumberField K] {P P' : aux_sym_3628 (aux_sym_7932 K) 2}
theorem aux_decl_209 {ι τ : Type} (A : ι → MvPolynomial τ (aux_sym_7932 K)) {j : ι} (h0 : A j ≠ 0)
    (h : ∀ σ : aux_sym_7932 K ≃ₐ[K] aux_sym_7932 K, ∃ c, ∀ i, map (σ : aux_sym_7932 K →+* aux_sym_7932 K) (A i) = C c * A i) :
    ∃ (s : aux_sym_7932 K) (B : ι → MvPolynomial τ K), s ≠ 0 ∧ ∀ i, map (algebraMap K (aux_sym_7932 K)) (B i) = C s * A i := by
  obtain ⟨α, a0⟩ := exists_coeff_ne_zero h0
  choose B hB using fun i => (mem_range_map_iff_coeffs_subset (f := algebraMap K (aux_sym_7932 K))
    (x := C ((A j).coeff α)⁻¹ * A i)).2 fun t ht => (InfiniteGalois.mem_range_algebraMap_iff_fixed t).2 fun σ => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 ht
      obtain ⟨c, hc⟩ := h σ
      have e : ∀ i β, σ ((A i).coeff β) = c * (A i).coeff β := fun i β => by
        rw [← coeff_C_mul, ← hc, coeff_map]; rfl
      have c0 : c ≠ 0 := left_ne_zero_of_mul (e j α ▸ (map_ne_zero σ).2 a0)
      rw [coeff_C_mul, map_mul, map_inv₀, e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ c0]
  exact ⟨_, B, inv_ne_zero a0, hB⟩
omit [NumberField K] in
theorem aux_sym_6157.map {σ : aux_sym_7932 K ≃ₐ[K] aux_sym_7932 K} {τ : P.Φ →+* P.Φ} (t : aux_sym_6157 P σ τ) {ι : Type} {y : ι → P.Φ} (h : ∀ i, τ (y i) = y i)
    (A : MvPolynomial ι (aux_sym_7932 K)) : τ (MvPolynomial.aeval y A) = MvPolynomial.aeval y (map (σ : aux_sym_7932 K →+* aux_sym_7932 K) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, t.1]; rfl
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h]
theorem aux_decl_124 (d : aux_sym_7622 P) : ∃ (s : aux_sym_7932 K) (q : AuxNs223 K 2), s ≠ 0 ∧ map (algebraMap K (aux_sym_7932 K)) q = C s * P.H := by
  obtain ⟨s, B, a, b⟩ := aux_decl_209 (fun _ : Unit => P.H) (j := ()) P.aux_lem_14657.1 fun σ => by
    obtain ⟨τ, t⟩ := d σ
    have h1 := P.aux_lem_14657.2.map (σ : aux_sym_7932 K →+* aux_sym_7932 K)
    obtain ⟨R, e⟩ := (P.aux_iff_lem_739 h1).1 (by
      rw [← t.map t.2, (P.aux_iff_lem_739 P.aux_lem_14657.2).2 dvd_rfl, map_zero])
    rcases eq_or_ne R 0 with rfl | aux_sym_6612
    · exact ⟨0, fun _ => by rw [e, mul_zero, C_0, zero_mul]⟩
    have h2 := h1.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain P.aux_lem_14657.1 aux_sym_6612, add_le_iff_nonpos_right, Nat.le_zero,
      totalDegree_eq_zero_iff_eq_C] at h2
    exact ⟨_, fun _ => by rw [e, mul_comm, ← h2]⟩
  exact ⟨s, _, a, b ()⟩

def aux_sym_10849 {ι : Type} (m : ℕ) (A : ι → AuxNs223 K 1) : Prop :=
  (∀ i, (A i).IsHomogeneous m) ∧ ∀ t, (∀ i, eval t (map (algebraMap K (aux_sym_7932 K)) (A i)) = 0) → t = 0
def aux_decl_338 {ι : Type} (x : P.Φ) (A : ι → AuxNs223 K 1) (i : ι) : P.Φ := aeval ![x, 1] (map (algebraMap K (aux_sym_7932 K)) (A i))
variable {O : aux_sym_9762 (aux_sym_7932 K) P.Φ} {x : P.Φ}

theorem aux_sym_350 (d : aux_sym_7622 P) (hO : aux_sym_34 P O) (h : AuxNs165 P O x) (h1 : O.aux_sym_61 x = -1) :
    ∃ (A : Fin 3 → AuxNs223 K 1) (u : P.Φ), aux_sym_10849 P.e A ∧ aux_decl_338 x A = u • P.y := by
  classical
  have aux_sym_4382 := O.aux_lem_29045 h.1.neg.ne
  obtain ⟨_, ⟨u, ⟨u0, u1⟩, rfl⟩, aux_sym_8753⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ u, (u ≠ 0 ∧ ∀ i, aux_sym_8954 O (u * P.y i)) ∧ O.aux_sym_61 u = n)
    ⟨0, fun _ ⟨u, a, e⟩ => e ▸ by simpa [P.one] using (a.2 P.b).le⟩ (by
      choose p p0 p1 p2 _ using fun i => h.1.clear (P.y i)
      refine ⟨_, ∏ i, p i, ⟨Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i v aux_sym_6589 => ?_⟩, rfl⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      simpa using (aux_sym_9762.aux_sym_10637.aux_decl_100 (s := Finset.univ.erase i) (n := fun _ => 0) fun j _ => p1 j v aux_sym_6589).mul (p2 i v aux_sym_6589))
  have aux_sym_5336 : ∀ v, v ≠ O → v.aux_decl_853 (u • P.y) = 0 := fun v aux_sym_6589 => by
    obtain ⟨i, hi⟩ : ∃ i, ¬ v.aux_sym_10637 (u * P.y i) 1 := by_contra fun n => by
      obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := aux_eq_zero_lem_1637 (fun s => s O x h.1.reg h1) aux_sym_6589
      have z0 : z⁻¹ ≠ 0 := inv_ne_zero fun e => by simp [e] at aux_sym_619
      have := aux_sym_8753 _ ⟨z⁻¹ * u, ⟨mul_ne_zero z0 u0, fun i w hw => by
        rw [mul_assoc, aux_sym_9762.aux_iff_lem_531 z0, w.aux_eq_lem_15486]
        by_cases e : w = v
        · rw [e, aux_sym_2634]; exact by_contra fun s => n ⟨i, s⟩
        · rw [aux_sym_6603 w e hw]; exact u1 i w hw⟩, rfl⟩
      rw [O.aux_lem_136 z0 u0, O.aux_eq_lem_15486] at this
      omega
    exact aux_sym_9762.aux_eq_lem_7032 (i := i) (fun j => u1 j v aux_sym_6589) hi
  have aux_sym_5555 : O.aux_decl_853 (u • P.y) = -P.e := by
    rw [P.aux_sym_3761, ← aux_eq_lem_14797 P.y u0, AuxNs.ht, finsum_eq_single _ O fun v aux_sym_6589 => by rw [aux_sym_5336 v aux_sym_6589, neg_zero], neg_neg]
  choose A a1 a2 using fun i => h.1.aux_decl_80 h1 P.e _ (u1 i) (aux_sym_5555 ▸ O.aux_lem_13899 (u • P.y) i)
  obtain ⟨s, B, s0, b⟩ := aux_decl_209 A (j := P.b) (fun e => u0 (by simpa [e, P.one] using (a2 P.b).symm)) fun σ => by
    obtain ⟨τ, t⟩ := d σ
    obtain ⟨c, hc⟩ := aux_sym_8954.const (O := O) (a := τ u / u) (fun v aux_sym_6589 => by
      obtain ⟨i, i0, aux_sym_7635⟩ := v.aux_ne_zero_lem_939 (smul_ne_zero u0 P.aux_ne_zero_lem_382)
      have r := (hO.aux_decl_305 t (u1 i) v aux_sym_6589).mul (v.aux_lem_9524 (u * P.y i)⁻¹)
      rwa [v.aux_eq_lem_15486, show v.aux_sym_61 (u * P.y i) = 0 from aux_sym_7635.trans (aux_sym_5336 v aux_sym_6589), map_mul, t.2, ← div_eq_mul_inv,
        mul_div_mul_right _ _ (right_ne_zero_of_mul i0)] at r)
      (by rw [O.aux_eq_lem_10546 ((map_ne_zero τ).2 u0) u0, hO σ τ t, sub_self])
    refine ⟨c, fun i => sub_eq_zero.1 (aux_sym_8476 (((a1 i).map _).sub ((a1 i).C_mul c)) aux_sym_4382 ?_)⟩
    rw [map_sub, ← t.map (Fin.forall_fin_two.2 ⟨h.2 σ τ t, map_one τ⟩), map_mul, aeval_C, a2, ← hc, map_mul, t.2,
      ← mul_assoc, div_mul_cancel₀ _ u0, sub_self]
  refine ⟨B, algebraMap _ _ s * u, ⟨fun i => IsHomogeneous.of_map (algebraMap K (aux_sym_7932 K)).injective
    (b i ▸ (a1 i).C_mul s), fun t ht => by_contra fun n => ?_⟩,
    _root_.funext fun i => by rw [aux_decl_338, b, map_mul, aeval_C, a2, ← mul_assoc]; rfl⟩
  obtain ⟨v, aux_sym_6589⟩ := h.1.aux_sym_195 n
  obtain ⟨i, i0, aux_sym_7635⟩ := v.aux_ne_zero_lem_939 (smul_ne_zero u0 P.aux_ne_zero_lem_382)
  have r := (aux_sym_6589.aux_iff_lem_1017 (a1 i)).2 (by simpa [b, s0] using ht i)
  rw [aux_sym_9762.aux_iff_lem_1017 (a1 i), a2] at r
  replace r := ((v.aux_iff_lem_29 i0).1 r).trans_eq aux_sym_7635
  by_cases e : v = O
  · rw [e, aux_sym_5555, h.1.aux_decl_853.1, h1] at r; omega
  · rw [aux_sym_5336 v e, h.1.aux_decl_853.2 v e] at r; omega

theorem aux_eq_lem_1397 (h : aux_sym_567 O x) {A B : Fin 3 → AuxNs223 K 1} {a b : ℕ} (hA : aux_sym_10849 a A) (hB : aux_sym_10849 b B) {α β : P.Φ}
    {u : Fin 3 → P.Φ} (e : aux_decl_338 x A = α • u) (e' : aux_decl_338 x B = β • u) : a = b ∧ ∃ c : K, ∀ i, A i = C c * B i := by
  have n1 : (![x, 1] : Fin 2 → P.Φ) ≠ 0 := fun s => one_ne_zero (congrFun s 1)
  have aux_sym_5336 : ∀ v : aux_sym_9762 (aux_sym_7932 K) P.Φ, aux_decl_338 x A ≠ 0 ∧ v.aux_decl_853 (aux_decl_338 x A) = _ := aux_sym_10539 n1 (fun i => (hA.1 i).map _) hA.2
  have aux_sym_5555 : ∀ v : aux_sym_9762 (aux_sym_7932 K) P.Φ, aux_decl_338 x B ≠ 0 ∧ v.aux_decl_853 (aux_decl_338 x B) = _ := aux_sym_10539 n1 (fun i => (hB.1 i).map _) hB.2
  obtain ⟨a0, u0⟩ := smul_ne_zero_iff.1 (e ▸ (aux_sym_5336 O).1)
  obtain ⟨aux_sym_3389, -⟩ := smul_ne_zero_iff.1 (e' ▸ (aux_sym_5555 O).1)
  have aux_sym_3657 := fun v : aux_sym_9762 (aux_sym_7932 K) P.Φ => (v.aux_eq_lem_15894 u0 a0).symm.trans (e ▸ (aux_sym_5336 v).2)
  have aux_sym_9236 := fun v : aux_sym_9762 (aux_sym_7932 K) P.Φ => (v.aux_eq_lem_15894 u0 aux_sym_3389).symm.trans (e' ▸ (aux_sym_5555 v).2)
  obtain ⟨c, c0, rfl⟩ := aux_lem_24965 O a0 aux_sym_3389 fun v aux_sym_6589 => by
    have := aux_sym_3657 v
    have := aux_sym_9236 v
    rw [h.aux_decl_853.2 v aux_sym_6589] at *
    omega
  obtain rfl : a = b := by
    have s := aux_sym_3657 O
    rw [O.aux_lem_136 ((map_ne_zero _).2 c0) aux_sym_3389, O.alg_hom_eq_zero_lem_20, zero_add, aux_sym_9236, h.aux_decl_853.1] at s
    exact_mod_cast (mul_right_cancel₀ h.neg.ne s).symm
  have aux_sym_4183 : ∀ i, map (algebraMap K (aux_sym_7932 K)) (A i) = C c * map (algebraMap K (aux_sym_7932 K)) (B i) := fun i =>
    sub_eq_zero.1 (aux_sym_8476 (((hA.1 i).map _).sub (((hB.1 i).map _).C_mul c)) (O.aux_lem_29045 h.neg.ne) (by
      rw [map_sub, map_mul, aeval_C, sub_eq_zero]
      exact (congrFun e i).trans ((mul_assoc _ _ _).trans (congrArg _ (congrFun e' i).symm))))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (aux_sym_5555 O).1
  obtain ⟨γ, aux_sym_6713⟩ := exists_coeff_ne_zero (show B j ≠ 0 from fun s => hj (by simp [aux_decl_338, s]))
  refine ⟨rfl, (A j).coeff γ / (B j).coeff γ, fun i => map_injective _ (algebraMap K (aux_sym_7932 K)).injective ?_⟩
  rw [aux_sym_4183, map_mul, map_C, map_div₀, ← coeff_map _ (A j), aux_sym_4183, coeff_C_mul, coeff_map,
    mul_div_cancel_right₀ _ ((map_ne_zero _).2 aux_sym_6713)]

omit [NumberField K] in
theorem aux_sym_328.aux_sym_115 {m : ℕ} (ψ : aux_sym_328 K 1 m) : aux_sym_10849 m ψ.F := ⟨ψ.hom, fun t h => ψ.aux_sym_5360 t fun i => by
  rw [aeval_def, ← eval_map]; exact h i⟩
omit [NumberField K] in
theorem alg_hom_aeval_of_mvpoly_lem_6 {L ι τ : Type} [CommRing L] [Algebra (aux_sym_7932 K) L] (y : τ → L) (F : ι → MvPolynomial τ K) (G : MvPolynomial ι K) :
    aeval y (map (algebraMap K (aux_sym_7932 K)) (bind₁ F G)) =
      aeval (fun i => aeval y (map (algebraMap K (aux_sym_7932 K)) (F i))) (map (algebraMap K (aux_sym_7932 K)) G) := by
  rw [map_bind₁, aeval_bind₁]

theorem aux_eq_lem_3258 {δ m : ℕ} (f : AuxNs1847 K δ) (δ0 : 0 < δ) (o : Over (aux_sym_2528 f δ0) P P') (h : aux_sym_567 O x) {z : P'.Φ}
    (ψ : aux_sym_328 K 1 m) (hψ : aux_decl_338 x ψ.F 0 = aux_decl_338 x ψ.F 1 * o.φ z) {A A' : Fin 3 → AuxNs223 K 1} {u : P.Φ} {u' : P'.Φ}
    (n : aux_sym_10849 P.e A) (e : aux_decl_338 x A = u • P.y) (n' : aux_sym_10849 P'.e A') (e' : aux_decl_338 z A' = u' • P'.y) :
    m * P'.e = δ * P.e ∧ ∃ c : K, ∀ i, bind₁ ψ.F (A' i) = C c * bind₁ A (f.F i) := by
  rw [mul_comm δ]
  refine aux_eq_lem_1397 h ⟨fun i => (n'.1 i).aeval _ ψ.hom, fun t s => (aux_sym_328.aux_sym_115 ψ).2 t (congrFun (n'.2 _ fun i =>
      (alg_hom_aeval_of_mvpoly_lem_6 t _ _).symm.trans (s i)))⟩ ⟨fun i => (f.hom i).aeval _ n.1, fun t s => n.2 t (congrFun
      ((aux_sym_2528 f δ0).aux_sym_8135 _ fun i => (alg_hom_aeval_of_mvpoly_lem_6 t _ _).symm.trans (s i)))⟩ (α := aux_decl_338 x ψ.F 1 ^ P'.e * (o.φ u' * o.c))
    (β := u ^ δ) (u := (aux_sym_2528 f δ0).aux_sym_387 P.y) (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · have k : aux_decl_338 x ψ.F = aux_decl_338 x ψ.F 1 • fun i => o.φ (![z, 1] i) :=
      _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)
    refine (alg_hom_aeval_of_mvpoly_lem_6 _ _ _).trans ((congrArg (aeval · _) k).trans ?_)
    rw [aeval_eq_lem_68 ((n'.1 i).map _), ← aeval_eq_of_mvpoly_alg_hom_lem_9, show aeval _ _ = u' * P'.y i from congrFun e' i, map_mul, o.eq,
      Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]
  · exact (alg_hom_aeval_of_mvpoly_lem_6 _ _ _).trans ((congrArg (aeval · _) e).trans (aeval_eq_lem_68 ((f.hom i).map _) _ _))

def aux_sym_9431 (x : P.Φ) (S : Set (aux_sym_9762 (aux_sym_7932 K) P.Φ)) : Set (auxDef_270 K 1) :=
  aux_sym_8458 '' {a | ∃ v ∈ S, v.AuxNs4442 ![x, 1] (up (aux_sym_8458 a))}
omit [NumberField K] in
theorem aux_eq_lem_4832 {ι : Type} {t t' : ι → K} {c : aux_sym_7932 K} (h : up t' = c • up t) : ∃ a : K, t' = a • t := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, _root_.funext fun i => (algebraMap K (aux_sym_7932 K)).injective (by simpa [up] using congrFun h i)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun j => (algebraMap K (aux_sym_7932 K)).injective ?_⟩
  have a : algebraMap K (aux_sym_7932 K) (t' i) = c * algebraMap K _ (t i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact congrFun h j
omit [NumberField K] in
theorem aux_lem_6285 {S : Set (aux_sym_9762 (aux_sym_7932 K) P.Φ)} (h : S.Finite) : (aux_sym_9431 x S).Finite ∧ 0 ∉ aux_sym_9431 x S := by
  refine ⟨((h.biUnion fun v _ => Set.Subsingleton.finite (s := {a | v.AuxNs4442 ![x, 1] (up (aux_sym_8458 a))})
    fun a s b s' => ?_).subset fun a z => ?_).image _, ?_⟩
  · obtain ⟨c, e⟩ := (s.aux_lem_392 s').elim fun _ => aux_eq_lem_4832
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    clear e s s'
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (e1.trans (mul_zero c)) one_ne_zero
    · obtain rfl : 0 = c := e1.trans (mul_one c)
      exact absurd (e0.trans (zero_mul a)) one_ne_zero
    · obtain rfl : 1 = c := e1.trans (mul_one c)
      exact congrArg some (e0.trans (one_mul a)).symm
  · exact z.elim fun v s => Set.mem_iUnion₂.2 ⟨v, s.1, s.2⟩
  · rintro ⟨a, ⟨v, -, s⟩, e⟩
    exact s.1 (by rw [e]; exact _root_.funext fun _ => map_zero _)
theorem AuxNs165.aux_sym_5619 (h : AuxNs165 P O x) (d : aux_sym_7622 P) {v : aux_sym_9762 (aux_sym_7932 K) P.Φ} (aux_sym_6589 : aux_sym_34 P v) :
    ∃ a, v.AuxNs4442 ![x, 1] (up (aux_sym_8458 a)) := by
  by_cases e : v = O
  · exact ⟨none, by
      convert e ▸ aux_lem_654 h.1.neg
      exact _root_.funext (Fin.forall_fin_two.2 ⟨map_one _, map_zero _⟩)⟩
  obtain ⟨c, hc⟩ := v.aux_lem_9818 (h.1.reg v e)
  obtain ⟨a, rfl⟩ := h.val d aux_sym_6589 hc
  exact ⟨some a, by
    convert aux_lem_7839 hc
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)⟩
omit [NumberField K] in
theorem aux_sym_10849.aux_sym_5619 {ι : Type} {m : ℕ} {A : ι → AuxNs223 K 1} (n : aux_sym_10849 m A) {v : aux_sym_9762 (aux_sym_7932 K) P.Φ} {t : auxDef_270 K 1}
    (h : v.AuxNs4442 ![x, 1] (up t)) : v.AuxNs4442 (aux_decl_338 x A) (up fun i => eval t (A i)) := by
  rw [show (up fun i => eval t (A i)) = fun i => eval (up t) (map (algebraMap K (aux_sym_7932 K)) (A i)) from
    _root_.funext fun i => MvPolynomial.map_eval (algebraMap K (aux_sym_7932 K)) t (A i)]
  exact aux_lem_18597 h (fun i => (n.1 i).map _) n.2
theorem of_alg_hom_lem_60 {m : ℕ} (φ : P'.Φ →ₐ[aux_sym_7932 K] P.Φ) {O' : aux_sym_9762 (aux_sym_7932 K) P'.Φ} {z : P'.Φ} (h : AuxNs165 P' O' z) (d : aux_sym_7622 P')
    (ψ : aux_sym_328 K 1 m) (hψ : aux_decl_338 x ψ.F 0 = aux_decl_338 x ψ.F 1 * φ z) {S : Set (aux_sym_9762 (aux_sym_7932 K) P.Φ)} {S' : Set (aux_sym_9762 (aux_sym_7932 K) P'.Φ)}
    (hS : ∀ v ∈ S, aux_sym_81 φ v ∈ S' ∧ aux_sym_34 P' (aux_sym_81 φ v)) : ψ.AuxNs8 (aux_sym_9431 x S) (aux_sym_9431 z S') := by
  rintro _ ⟨a, ⟨v, aux_sym_6589, s⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.aux_sym_5619 d (hS v aux_sym_6589).2
  have aux_sym_5336 := (aux_sym_328.aux_sym_115 ψ).aux_sym_5619 s
  rw [show aux_decl_338 x ψ.F = aux_decl_338 x ψ.F 1 • fun i => φ (![z, 1] i) from
    _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)] at aux_sym_5336
  obtain ⟨c, e⟩ := ((aux_lem_23878 aux_sym_5336).aux_lem_392 ⟨hb.1, hb.2.elim fun u e => ⟨φ u, fun i => by
    simpa only [map_sub, map_mul, AlgHom.commutes] using (iff_of_alg_hom_lem_34 φ v _).2 (e i)⟩⟩).elim fun _ => aux_eq_lem_4832
  exact ⟨c, fun n => hb.1 (by rw [e, n, zero_smul]; exact _root_.funext fun _ => map_zero _), b,
    ⟨_, (hS v aux_sym_6589).1, hb⟩, e⟩

end
end aux_sym_10004.C
