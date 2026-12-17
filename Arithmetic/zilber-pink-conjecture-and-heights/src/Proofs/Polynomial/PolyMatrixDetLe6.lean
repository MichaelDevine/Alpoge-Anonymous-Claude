import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLe3
import Proofs.Matrix.MatrixDetTraceEq8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.aux_sym_5562
open Matrix aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
open aux_sym_2859 (aux_sym_3395)
variable {n : ℕ} {U V W : aux_sym_5898 n} {X Y : ℕ}

theorem aux_decl_11 (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : AuxNs4273 U X) (l : X ≤ Y) : AuxNs4273 U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem aux_decl_213 (h : AuxNs4273 U X) (k : AuxNs4273 V X) : AuxNs4273 (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem aux_sym_294 (h : AuxNs4273 U X) (k : ∀ a, aux_sym_7755 a ∈ U → (∀ i, |a i| ≤ X) → aux_sym_7755 a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem aux_sym_2926 {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := aux_sym_2859.Z.sum_le_lem_22 (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def AuxNs200 (U : aux_sym_5898 n) (X : ℕ) : Prop := ∃ S : Set (aux_sym_3583 n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ aux_sym_7755 s = 0
theorem aux_decl_255 (n : ℕ) : ∃ c, ∀ (W : aux_sym_5898 n) X, AuxNs200 W X → AuxNs4273 W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := aux_sym_2859.Z.aux_sym_7014 (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : aux_sym_5046 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (aux_sym_7755 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ aux_sym_2859.aux_sym_1099 _ from fun _ => aux_sym_2859.Z.trace_eq_zero_of_matrix_submodule_lem_2 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (aux_sym_3395 z) (aux_sym_7755 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
def aux_decl_262 (x : aux_sym_3583 n ℚ) : aux_sym_5898 n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem aux_sym_23 (n : ℕ) : ∃ c, ∀ (V : aux_sym_5898 n) X, AuxNs4273 V X → AuxNs200 V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := aux_decl_255 n
  refine ⟨c, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, aux_decl_262 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (aux_sym_294 (W := aux_decl_262 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (aux_sym_7755 a ∈ ⨅ x ∈ V, aux_decl_262 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (aux_sym_294 (W := aux_decl_262 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : AuxStruct54}
theorem aux_eq_lem_12982 (a : aux_sym_3583 D.n ℤ) : ad D.L ℚ (aux_sym_7755 a) = aux_sym_3395 (ad D.L ℤ a) := by
  ext p q
  simp only [ad, aux_sym_7755, aux_sym_3395, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem aux_iff_lem_523 {U V : aux_sym_5898 D.n} {z : aux_sym_3583 D.n ℚ} : z ∈ aux_sym_6519 D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [aux_sym_6519, Submodule.mem_iInf]; rfl
theorem aux_le_lem_2249 (D : AuxStruct54) : ∃ C : ℕ, ∀ (a : aux_sym_3583 D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact aux_sym_2926 b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : AuxStruct54) : ∃ C c : ℕ, ∀ U X y, AuxNs4273 U X → D.aux_sym_5787 U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (aux_sym_9261 D.L ℤ).det.natAbs ^ 2, D.AuxNs313 U N := by
  obtain ⟨C, hC⟩ := aux_le_lem_2249 D
  obtain ⟨c, H⟩ := aux_sym_2859.Z.aux_sym_7014 (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨aux_sym_3759, d⟩, b⟩ := (H (U.map (aux_sym_5248 D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (aux_sym_294 h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, aux_eq_lem_12982 a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [aux_sym_122.aux_sym_5360 o m fun a q => (trace_eq_lem_82 _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have aux_sym_5270 : ((aux_sym_9261 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (det_ne_zero_lem_7 (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos aux_sym_3759 (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 aux_sym_5270)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : aux_sym_7755 (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = aux_sym_3395 (aux_sym_9261 D.L ℤ) *ᵥ w := funext fun i => by
    have := trace_eq_lem_82 (L := D.L) (aux_sym_7755 (Pi.single i 1)) w
    rw [aux_eq_lem_12982, aux_eq_lem_15803 w, e, aux_sym_2859.Z.trace_eq_of_matrix_lem_2, show aux_sym_7755 (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [aux_sym_7755, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : aux_sym_7755 (((aux_sym_9261 D.L ℤ).det • (aux_sym_9261 D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((aux_sym_9261 D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (aux_sym_9261 D.L ℤ).det (aux_sym_9261 D.L ℤ).adjugate (aux_sym_9261 D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [aux_eq_lem_11509, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← aux_eq_lem_12982, ← e, aux_eq_lem_15803, ← map_smul, ← map_sub, ← aux_eq_lem_15803, ← aux_eq_lem_15803, ← trace_eq_lem_82] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]

open Polynomial in
theorem aux_sym_10448 : aux_sym_5618 := fun D => by
  obtain ⟨a, ha⟩ := aux_decl_255 D.n
  obtain ⟨b, hb⟩ := aux_sym_23 D.n
  obtain ⟨e, he⟩ := aux_le_lem_2249 D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := aux_decl_11 ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((aux_sym_9261 D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | aux_sym_7755 a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact aux_sym_2926 (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ aux_sym_7755 (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (aux_sym_7755 a) *ᵥ z) ⬝ᵥ aux_sym_7755 s := fun s a => by
      rw [← mulVec_transpose, aux_eq_lem_11509, dotProduct_mulVec, ← mulVec_transpose, aux_eq_lem_12982]
      rfl
    simp only [aux_iff_lem_523, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [aux_eq_lem_10312]
    exact neg_mem (aux_sym_294 (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)

end aux_sym_6671.aux_sym_2902.aux_sym_5562
