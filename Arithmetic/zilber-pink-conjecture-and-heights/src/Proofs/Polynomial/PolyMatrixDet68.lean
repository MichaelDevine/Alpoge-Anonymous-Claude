import Proofs.General.AuxLemmas1632
import Proofs.Matrix.MatrixDetLe2
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.Polynomial.PolyRingHomComplex2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5566
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_5566 aux_sym_6671.LT.A aux_sym_6671.aux_sym_6390.aux_sym_8820 aux_sym_6671.aux_sym_4504 AuxNs924
open aux_sym_7836 (AuxNs4060)
variable {n N l l₀ R b p : ℕ} {H : AuxNs4060 N l} {H₀ : AuxNs4060 n l₀}

def aux_sym_10880 (R : ℕ) {D : AuxStruct54} {C : D.AuxNs171} (g : AuxStruct292 D C) : Prop := aux_sym_6058 R ∧ Sc R g.s.L ∧ Sc R g.H₀.L ∧ ∀ i j, aux_sym_1701 R (g.P₀ i j)
def aux_sym_8546 (F : ℕ → ℕ) (X : Prop) {P : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop} (_ : X = primeDef_117 P) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) (g : AuxStruct292 D C), Top.auxDef_13952 D → ∀ R, aux_sym_10880 R g → ∃ c ≤ F R, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D C p), e.toAuxStruct292 = g → c < p → P e c
theorem aux_sym_10880.aux_decl_53 {D : AuxStruct54} {C : D.AuxNs171} {g : AuxStruct292 D C} (h : aux_sym_10880 R g) : Sc R g.H.L := g.hH.2.1 ▸ h.2.1
def aux_sym_4191 (R k : ℕ) : ℕ := aux_sym_9569^[k] R
theorem aux_eq_lem_5832 (k) : aux_sym_9569 (aux_sym_4191 R k) = aux_sym_4191 R (k + 1) := (Function.iterate_succ_apply' _ _ _).symm
theorem aux_eq_lem_6144 (j k) : aux_sym_9569^[j] (aux_sym_4191 R k) = aux_sym_4191 R (j + k) := (Function.iterate_add_apply _ _ _ _).symm
theorem aux_sym_2354 (k) : aux_sym_9569 R ≤ aux_sym_4191 R (k + 1) := aux_lem_25700 (k := 1) le_add_self R
theorem aux_le_lem_616 (h : 99 ≤ R) {k} (a : k ≤ 99 := by omega) : aux_sym_6157 R k ≤ aux_sym_4191 R 2 :=
  aux_sym_32 (x := aux_sym_9569 R) ((aux_le_lem_10351 R).trans le_self_add) ((aux_sym_32 le_self_add (by omega)).trans le_self_add)
theorem aux_sym_611 (h : 99 ≤ R) (k) : 99 * aux_sym_4191 R k ≤ aux_sym_4191 R (k + 1) := (aux_sym_351 (h.trans (aux_sym_2349 k R)) le_rfl).trans (aux_eq_lem_5832 k).le
theorem sum_le_lem_313 {f : Fin n × Fin n → ℕ} (c : n ≤ R) {k} (a : ∀ s, f s ≤ aux_sym_4191 R (k + 1)) : ∑ s, f s ≤ aux_sym_4191 R (k + 2) :=
  (Finset.sum_le_card_nsmul _ _ _ fun s _ => a s).trans ((aux_sym_351 (by simpa using (aux_sym_351 c c).trans (aux_sym_2354 k)) le_rfl).trans (aux_eq_lem_5832 _).le)
theorem aux_lem_30349 (h : aux_sym_6058 R) : 99 ≤ R ∧ R ≤ aux_sym_4191 R 30 ∧ aux_sym_6157 R 3 ≤ aux_sym_4191 R 30 ∧ aux_sym_6157 R 5 ≤ aux_sym_4191 R 30 ∧ aux_sym_6157 R 6 ≤ aux_sym_4191 R 30 ∧ 99 * aux_sym_4191 R 30 ≤ aux_sym_4191 R 31 ∧
    99 * aux_sym_4191 R 31 ≤ aux_sym_4191 R 32 ∧ 99 * aux_sym_4191 R 32 ≤ aux_sym_4191 R 33 :=
  have a := aux_le_lem_8616 h
  have b : aux_sym_4191 R 2 ≤ aux_sym_4191 R 30 := aux_lem_25700 (by omega) R
  ⟨a, aux_sym_2349 _ _, (aux_le_lem_616 a).trans b, (aux_le_lem_616 a).trans b, (aux_le_lem_616 a).trans b, aux_sym_611 a _, aux_sym_611 a _, aux_sym_611 a _⟩

open Polynomial in
theorem complex_eq_of_ring_hom_lem_3 {a : ℂ} (h : aux_sym_1701 R a) (r : 2 ≤ R) {W : Type} [CommRing W] {V : ValuationSubring ℂ} {ι : W →+* V} (k : aux_sym_6390.AuxNs4163.AuxNs254 p ι)
    (c : aux_sym_4191 R 13 < p) : ∃ w, (ι w : ℂ) = a := by
  have i := (K.AuxNs6209.aux_sym_1298 R a h).2.2.2.2.1
  have r' : ∀ j, 2 ≤ aux_sym_4191 R j := fun j => r.trans (aux_sym_2349 j R)
  have h1 : aux_sym_1701 (aux_sym_4191 R 5) (R.factorial * a) := aux_eq_lem_6144 4 1 ▸ aux_lem_24486 (by
    simpa using aux_lem_17504 (K := ℂ) (c := R.factorial) (R := aux_sym_4191 R 1) (by simpa using (aux_lem_14268 R).trans (aux_sym_2354 0)) (one_le_two.trans (r' 1))) (aux_sym_8505 h (aux_le_lem_10351 R)) (r' 1)
  obtain ⟨u, hu⟩ := (k.int (m := R.factorial) fun z => (((aux_sym_2349 13 R).trans_lt c).trans_le
    (k.hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 z))).false).exists_left_inv
  suffices ∃ w, (ι w : ℂ) = R.factorial * a from let ⟨w, e⟩ := this; ⟨u * w, by
    have := congrArg (V.subtype.comp ι) hu
    rw [map_mul, map_intCast, map_one, Int.cast_natCast] at this
    exact (map_mul (V.subtype.comp ι) u w).trans ((congrArg _ e).trans (by rw [← mul_assoc, this, one_mul]))⟩
  generalize R.factorial * a = s at *
  have m := (minpoly.monic i).map (algebraMap ℤ ℂ)
  have aux_sym_3389 : aeval s (minpoly ℤ s).derivative ≠ 0 := by
    have := (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ s)
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, derivative_map, aeval_map_algebraMap] at this
  have bi : (aeval s (minpoly ℤ s).derivative)⁻¹ ∈ V := by
    classical
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative m ((mem_roots m.ne_zero).2
      ((eval_map_algebraMap _ _).trans (minpoly.aeval ℤ s))), ← Multiset.prod_map_inv]
    refine multiset_prod_mem _ fun x u => ?_
    obtain ⟨t, v, rfl⟩ := Multiset.mem_map.1 u
    have h2 : aux_sym_1701 (aux_sym_4191 R 5) t := h1.imp fun P q => ⟨q.1, q.2.1, q.2.2.1, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd i q.2.2.2)
      ((eval_map_algebraMap _ _).symm.trans ((mem_roots m.ne_zero).1 (Multiset.mem_of_mem_erase v)))⟩
    have h3 := aux_lem_16060 (aux_sym_8505 h1 (aux_sym_2349 4 _)) (aux_lem_24486 (aux_lem_17504 (c := -1) (by simpa using one_le_two.trans (r' 5)) (one_le_two.trans (r' 5))) h2 (r' 5))
      ((r' 5).trans (aux_sym_2349 4 _))
    rw [aux_eq_lem_6144, aux_eq_lem_6144, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h3
    exact (K.AuxNs6209.aux_sym_1298 _ _ (K.AuxNs6209.aux_lem_4805 h3)).2.2.2.2.2.1 p k.hp c V (by
      simpa using (V.valuation_lt_one_iff _).1 ((k.mem p).1 dvd_rfl))
  exact k.aux_sym_196 ((minpoly.monic i).map (Int.castRingHom W)) (by
    rw [eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]; exact minpoly.aeval ℤ _) fun y z =>
      .of_mul_eq_one ⟨_, bi⟩ (Subtype.ext ((map_mul V.subtype _ _).trans (by
        rw [hom_eval₂, derivative_map, eval₂_map, RingHom.ext_int (_root_.RingHom.comp _ _) (algebraMap ℤ ℂ)]
        exact (congrArg (aeval · (minpoly ℤ s).derivative * _) z).trans (mul_inv_cancel₀ aux_sym_3389))))
theorem det_lem_22 {P : aux_sym_5046 n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, aux_sym_1701 R (P i j)) : aux_sym_1701 (aux_sym_4191 R 12) P.det := by
  have r' := r.trans (aux_sym_2349 4 R)
  rw [det_apply', ← aux_eq_lem_6144 4 8]
  refine sum_mem_of_card_lem_2 (by simpa [Fintype.card_perm] using ((Nat.factorial_le c).trans (aux_lem_14268 R)).trans (aux_sym_2354 7))
    fun σ _ => aux_eq_lem_6144 4 4 ▸ aux_lem_24486 (aux_lem_17504 ?_ (one_le_two.trans r')) (prod_lem_103 (by simpa using c) fun i _ => a _ _) r'
  rw [Int.abs_eq_natAbs, Int.units_natAbs]
  exact_mod_cast one_le_two.trans r'
theorem det_complex_le_lem (w : auxDef_6781) {P : aux_sym_5046 n ℂ} (c : n ≤ R) (r : 2 ≤ R) (a : ∀ i j, aux_sym_1701 R (P i j)) :
    (∃ c : Fin n × Fin n → ℕ, ∑ s, c s ≤ aux_sym_4191 R 30 ∧ ∀ s p (e : Loc p), c s < p → ∃ w, (e.ι w : ℂ) = P s.1 s.2) ∧
      ∃ c ≤ aux_sym_4191 R 30, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = P.det⁻¹ :=
  ⟨⟨fun _ => aux_sym_4191 R 13, sum_le_lem_313 c fun _ => aux_lem_25700 (by omega) R, fun _ _ e => complex_eq_of_ring_hom_lem_3 (a _ _) r (aux_sym_6390.AuxNs4163.aux_sym_228 w e)⟩, _,
    (aux_eq_lem_6144 13 12).le.trans (aux_lem_25700 (by omega) R), fun _ e => complex_eq_of_ring_hom_lem_3 (K.AuxNs6209.aux_lem_4805 (det_lem_22 c r a)) (r.trans (aux_sym_2349 _ _)) (aux_sym_6390.AuxNs4163.aux_sym_228 w e)⟩

def aux_sym_10647 (b : ℕ) {σ τ : Type} (M : Matrix σ τ ℂ) : Prop := ∃ D : ℤ, D ≠ 0 ∧ D.natAbs ≤ b ∧ ∀ i j, D * M i j ∈ (Int.castRingHom ℂ).range
theorem matrix_le_of_complex_lem_2 (w : auxDef_6781) {ι σ τ : Type} (T : ι → Matrix σ τ ℂ → Prop) (h : ∀ i M, T i M → aux_sym_10647 b M) :
    ∃ c ≤ b, ∀ p (e : Loc p), c < p → ∀ i M, T i M → ∃ M₀ : Matrix σ τ e.W, M₀.map (aux_sym_7538 e) = M := ⟨b, le_rfl, fun p e l i M t => by
  obtain ⟨D, d0, d1, d2⟩ := h i M t
  choose z hz using d2
  obtain ⟨u, hu⟩ := ((aux_sym_6390.AuxNs4163.aux_sym_228 w e).int fun q => d0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs q (d1.trans_lt l))).exists_left_inv
  refine ⟨of fun i j => u * z i j, Matrix.ext fun i j => ?_⟩
  rw [map_apply, of_apply, map_mul, map_intCast, show (z i j : ℂ) = _ from hz i j, ← mul_assoc, ← map_intCast (aux_sym_7538 e), ← map_mul, hu, map_one, one_mul]⟩
theorem aux_eq_lem_13760 (L : MatrixSumStruct n) : aux_sym_9261 L ℂ = (Int.castRingHom ℂ).mapMatrix (aux_sym_9261 L ℤ) := Matrix.ext fun _ _ => by simp [aux_sym_9261]
theorem solve {L : MatrixSumStruct n} {x : aux_sym_3583 n ℂ} (h : ∀ i, (aux_sym_9261 L ℂ *ᵥ x) i ∈ (Int.castRingHom ℂ).range) (i) :
    (aux_sym_9261 L ℤ).det * x i ∈ (Int.castRingHom ℂ).range := by
  have := mem_of_matrix_complex_lem_16 (M := (aux_sym_9261 L ℂ).adjugate) (fun i j => by rw [aux_eq_lem_13760, ← RingHom.map_adjugate]; exact ⟨_, rfl⟩) h i
  rwa [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, aux_eq_lem_13760, ← RingHom.map_det] at this
theorem det_ne_zero_lem_23 (σ : Std H) : (aux_sym_9261 H.L ℤ).det ≠ 0 := fun z => aux_sym_5284 σ (by rw [det_eq_lem_81, z, Int.cast_zero])
variable {Q : Matrix (Fin N) (Fin n) ℂ} (s : Sc R H.L) (s₀ : Sc R H₀.L) (h : 99 ≤ R)
include s h
theorem of_finset_lem_393 (σ : Std H) {J : Finset (Fin N)} {π} (a : AuxStruct245 H.L π) (e : ∀ i, H.wt i ≠ 0 → π *ᵥ aux_sym_8738 i = if i ∈ J then aux_sym_8738 i else 0) : aux_sym_10647 (aux_sym_6157 R 3) π := by
  refine ⟨_, det_ne_zero_lem_23 σ, le_of_add_le_left (aux_le_lem_104 σ s h), fun i j => ?_⟩
  rw [show π i j = (π *ᵥ aux_sym_8738 j) i by simp]
  by_cases f : H.wt j = 0
  swap
  · refine mul_mem (intCast_mem _ _) ?_
    rw [e j f, ite_apply, aux_sym_8738, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, zero_mem _]
  have c : π *ᵥ aux_sym_8738 j ∈ aux_sym_8497 H := aux_mem_lem_1709 σ fun y m => by rw [← a.r, aux_eq_zero_lem_194 σ m (aux_mem_lem_393 (S := {0}) f), mulVec_zero]
  refine solve (fun t => ?_) i
  rw [← single_one_dotProduct t (_ *ᵥ _), trace_eq_lem_82, complex_eq_lem_502 c, aux_sym_7816]
  refine sum_mem fun i _ => ?_
  rw [diag_apply, mul_diagonal]
  refine mul_mem (intCast_mem _ _) ((em (H.wt i = 0)).elim (fun z => ?_) fun z => ?_)
  · rw [aux_eq_zero_lem_2003 σ c z]; exact zero_mem _
  have := congrFun ((aux_eq_lem_7534 c i).symm.trans ((a.aux_sym_4565 _ _).symm.trans (a.r _ _))) i
  rw [e i z, Pi.smul_apply, show aux_sym_8738 i i = 1 from Pi.single_eq_same _ _, smul_eq_mul, mul_one] at this
  rw [this]
  split_ifs
  exacts [by simp [complex_eq_lem_416, aux_sym_7816], by simp]
include s₀
theorem aux_lem_27121 (q : AuxNs1334 H H₀ Q) {b : Fin l → Fin N} {t : Fin l → Fin n} (hb : ∀ k, H.wt (b k) = Pi.single k 1) (e : ∀ k, Q (b k) (t k) = 1) : aux_sym_10647 (aux_sym_6157 R 5) Q := by
  choose r u using q.row
  obtain ⟨V, w⟩ := q.aux_sym_5312
  have k : ∀ i j, H.wt i ≠ 0 → Q i j ≠ 0 → r i = j := fun i j a c => H₀.one _ _ ((w _ _ (u i)).trans (w i j c).symm) (q.aux_sym_4381 (u i) a)
  obtain ⟨D, δ, a, -, c⟩ := den q.σ s s₀ h r
  obtain ⟨c, d⟩ := c ℂ Q ⟨(aux_sym_5889 q.σ).2, q.hm, fun i f => ⟨q.aux_sym_4381 (u i) f, u i, fun a g => not_not.1 fun z => g (H.one _ _ (q.aux_eq_lem_5298 (u i) z rfl) f).symm,
    fun j g => not_not.1 fun z => g (k i j f z).symm⟩, fun a j f g => not_not.1 fun z => q.aux_ne_zero_lem_383 z g f, fun i j f => by
      obtain rfl := H.one i (b j) (f.trans (hb j).symm) (by simp [f])
      rw [k _ (t j) (by simp [f]) (e j ▸ one_ne_zero), e]⟩
  exact ⟨D, Int.cast_ne_zero.1 c, a, fun i j => ⟨_, congrFun₂ d i j⟩⟩
omit s in
theorem of_matrix_complex_lem_36 (q : AuxNs1334 H H₀ Q) (d : aux_sym_10647 (aux_sym_6157 R 5) Q) {S : Matrix (Fin n) (Fin N) ℂ} (e : Q * S = 1) (c : AuxStruct245 H₀.L (S * Q)) : aux_sym_10647 (aux_sym_6157 R 6) S := by
  obtain ⟨D, d0, d1, d2⟩ := d
  refine ⟨_, mul_ne_zero (det_ne_zero_lem_23 q.σ₀) d0, (Int.natAbs_mul _ _).trans_le ((Nat.mul_le_mul ((le_of_add_le_left (aux_le_lem_104 q.σ₀ s₀ h)).trans
    (aux_le_lem_3308 h (by omega))) d1).trans ((sq _).symm.trans_le (aux_le_lem_6745 (e := 1) h (by rw [pow_one]; omega)))), fun i j => ?_⟩
  have k : ad H₀.L ℂ (S *ᵥ aux_sym_8738 j) = S * ad H.L ℂ (aux_sym_8738 j) * Q := ext_iff_mulVec.2 fun v => by
    rw [← complex_eq_lem_416, ← Matrix.mul_one S, ← e, ← Matrix.mul_assoc, ← mulVec_mulVec, ← c.aux_sym_4565, ← mulVec_mulVec, q.aux_sym_1028, mulVec_mulVec (aux_sym_8738 j), e, one_mulVec,
      Matrix.mul_assoc S, e, Matrix.mul_one, ← mulVec_mulVec, ← mulVec_mulVec, complex_eq_lem_416]
  have := solve (L := H₀.L) (x := (D : ℂ) • S *ᵥ aux_sym_8738 j) (fun t => by
    rw [mulVec_smul, Pi.smul_apply, ← single_one_dotProduct t (_ *ᵥ _), trace_eq_lem_82, k, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, q.hm,
      Matrix.mul_assoc, ← Matrix.mul_assoc Q, e, Matrix.one_mul, ← trace_eq_lem_82, ← smul_dotProduct, aux_eq_lem_13760]
    exact sum_mem fun a _ => mul_mem (by rw [mulVec_single_one]; exact d2 a t) ⟨aux_sym_9261 H.L ℤ a j, by simp⟩) i
  rw [mulVec_single_one] at this
  rw [Int.cast_mul, mul_assoc]
  exact this
omit s₀
theorem aux_le_lem_115 {z : ℤ} (a : aux_sym_7419 R (3 + (3 + 1) * R + 1) z) : 2 ^ z.natAbs ≤ aux_sym_4191 R 3 :=
  (aux_sym_32 le_add_self (((a.aux_sym_8248 (k := 2) h (by nlinarith)).trans (aux_le_lem_616 h)).trans le_self_add)).trans (aux_eq_lem_5832 2).le
theorem sum_ne_zero_lem_18 (σ : Std H) : ∃ ν, ∑ t : Fin N × Fin N, 2 ^ (H.wt t.1 ⬝ᵥ ν - H.wt t.2 ⬝ᵥ ν).natAbs ≤ aux_sym_4191 R 30 ∧
    ∀ t : {t : Fin N × Fin N // H.wt t.1 ≠ H.wt t.2}, (H.wt t.1.1 - H.wt t.1.2) ⬝ᵥ ν ≠ 0 := (aux_sym_10436 h ((aux_le_lem_36 σ).trans s.1) 3).imp fun ν a =>
  have b := fun i j => a (H.wt i - H.wt j) fun k => ((s.wt σ i k).aux_sym_60 h (s.wt σ j k)).le h
  ⟨sum_le_lem_313 s.1 fun t => (aux_le_lem_115 s h (sub_dotProduct _ _ ν ▸ (b t.1 t.2).2)).trans (aux_lem_25700 (by omega) R), fun t => mt (b _ _).1 (sub_ne_zero.2 t.2)⟩
theorem prime_ne_zero_lem_5 (σ : Std H) {op : Fin N → Fin N} {m : Fin N → ℤ} {ν : Fin N → Fin l → ℤ} (c : ∀ o, H.wt o ≠ 0 → AuxNs1361 H o (op o) (m o) (ν o)) : ∃ ν₁, ∃ c ≤ aux_sym_4191 R 30, ∀ t, aux_sym_8367 H ν t ≠ 0 →
    ∀ (F : Type) [Field F] (p : ℕ), p.Prime → c < p → (p : F) = 0 → (2 : F) ^ (aux_sym_8367 H ν t ⬝ᵥ ν₁) ≠ 1 := by
  obtain ⟨μ, a⟩ := aux_sym_10436 h ((aux_le_lem_36 σ).trans s.1) 3
  refine ⟨μ, aux_sym_4191 R 3, aux_lem_25700 (by omega) R, fun t f F _ p q d z e => ?_⟩
  obtain ⟨u, v⟩ := a (aux_sym_8367 H ν t) fun k => by
    have w := fun i => ((aux_sym_2116 σ i).2 k).le.trans s.1
    have : (∑ o ∈ t.2.2.1, (1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o * H.wt o k).natAbs ≤ R * (2 * 4 * R) :=
      (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun o _ => (em (H.wt o = 0)).elim (fun z => by simp [z]) fun z => by
        have := (c o z).aux_sym_2926 t.1
        have := (c o z).aux_sym_2926 t.2.1
        have := Int.units_natAbs (t.2.2.2 o)
        rw [Int.natAbs_mul, Int.natAbs_mul, sub_dotProduct]
        exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (w o)).trans
          (Nat.mul_le_mul_right _ (t.2.2.1.card_le_univ.trans (by simpa using s.1))))
    have := w t.1
    have := w t.2.1
    have : 4 * R + R * (2 * 4 * R) ≤ R ^ 3 := by nlinarith [Nat.mul_le_mul h h]
    simp only [aux_sym_7419, aux_sym_8367, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    omega
  have g := aux_le_lem_115 s h v
  generalize aux_sym_8367 H ν t ⬝ᵥ μ = r at *
  have o := one_lt_pow₀ (one_lt_two (α := ℤ)) (Int.natAbs_ne_zero.2 (mt u f))
  refine ne_zero_of_prime_lem_17 q z (sub_ne_zero.2 o.ne') (by zify at g d ⊢; rw [abs_lt]; omega) ?_
  rcases r.natAbs_eq with t | t <;> rw [t] at e <;> simpa [sub_eq_zero, -Nat.cast_natAbs] using e

end aux_sym_4729.aux_sym_5566
