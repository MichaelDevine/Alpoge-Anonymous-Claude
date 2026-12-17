import Proofs.Derivation.DerivationMvpolyMatrixDefs4
import Proofs.Derivation.DerivationMatrixDetEq11
import Proofs.Matrix.MatrixDetTrace45
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7961.P
open Matrix Finset Complex Filter Topology aux_sym_6671.L
open aux_sym_2962 (AuxStruct76)
open aux_sym_298.aux_sym_9507 (aux_sym_6643 aux_sym_1400 aux_sym_8728 shift eq_of_complex_lem_819 eq_of_complex_lem_411 eq_of_complex_lem_754 aux_mem_lem_2691 aux_eq_lem_4368 complex_eq_lem_656)
variable {D : AuxStruct54} {K : AuxStruct76 D} {μ : aux_sym_601 K} {n n' : ℕ} (c : AuxNs165 μ n) {y : aux_sym_3583 D.n ℝ} {x : aux_sym_3583 D.n ℂ}

theorem complex_eq_zero_lem_55 (h : y ∈ D.X) {u z : aux_sym_3583 D.n ℂ} (a : D.aux_sym_905 y *ᵥ u = -I • u) (b : D.aux_sym_905 y *ᵥ z = -I • z) : ad D.L ℂ u *ᵥ z = 0 :=
  aux_sym_6643 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) aux_sym_1400 (aux_sym_8728 (aux_mem_lem_2691 h)) (shift a) b
theorem aux_eq_lem_15857 (p : Fin K.N) : D.aux_sym_905 D.y₀ *ᵥ K.Bᵀ p = -I • K.Bᵀ p := by
  have := aux_sym_298.MatrixDetNs28.aux_sym_1307 K.toAuxStruct68 (Pi.single p 1)
  rwa [mulVec_single_one] at this
theorem aux_sym_113 (s : Fin K.N → μ.M) (a : μ.M) :
    ∑ p, s p * μ.ξ (K.Bᵀ p) a = ∑ i, (∑ p, s p * μ.ξ (K.Bᵀ p) (c.t i)) * c.δ i a := by
  simp only [c.ch _ a, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
theorem sum_eq_lem_272 (c' : AuxNs165 μ n') (j : Fin n') (a : μ.M) : c'.δ j a = ∑ i, c'.δ j (c.t i) * c.δ i a := by
  rw [c'.sp j a, aux_sym_113 c]
  simp only [← c'.sp]
theorem aux_eq_lem_6951 (i j : Fin n) (a : μ.M) : c.δ i (c.δ j a) = c.δ j (c.δ i a) := by
  have e : ∀ i j a, c.δ i (c.δ j a) = ∑ p, c.δ i (c.δ j (μ.v p)) * μ.ξ (K.Bᵀ p) a +
      ∑ p, ∑ q, c.δ j (μ.v p) * c.δ i (μ.v q) * μ.ξ (K.Bᵀ q) (μ.ξ (K.Bᵀ p) a) := fun i j a => by
    rw [c.sp j a, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, c.sp i (μ.ξ _ _), smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    simp only [mul_assoc]
  have k : ∀ a, c.δ i (c.δ j a) - c.δ j (c.δ i a) =
      ∑ p, (c.δ i (c.δ j (μ.v p)) - c.δ j (c.δ i (μ.v p))) * μ.ξ (K.Bᵀ p) a := fun a => by
    rw [e i j a, e j i a, sum_comm]
    simp only [sub_mul, sum_sub_distrib]
    refine (congrArg (_ + · - _) (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_)).trans (add_sub_add_right_eq_sub _ _ _)
    have := μ.aux_sym_1028 (K.Bᵀ p) (K.Bᵀ q) a
    rw [complex_eq_zero_lem_55 aux_sym_10665.P.aux_sym_4150 (aux_eq_lem_15857 p) (aux_eq_lem_15857 q), map_zero, Derivation.zero_apply, neg_zero, sub_eq_zero] at this
    rw [this, mul_comm (c.δ j _)]
  rw [← sub_eq_zero, k, aux_sym_113 c]
  simp [← k, c.dt, apply_ite (c.δ _)]

theorem aux_sym_1457 : auxDef_1838 := fun D K μ n c => ⟨aux_eq_lem_6951 c, fun n' c' B h k => by
  have aux_sym_10448 : ∀ {k} {b r}, b ∈ B → r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} →
      b • r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} := fun p q => Submodule.smul_mem _ (⟨_, p⟩ : B) q
  have aux_sym_7392 : ∀ i (b : μ.M) (r : aux_sym_3583 D.n μ.M), c.δ i ∘ (b • r) = b • c.δ i ∘ r + c.δ i b • r := fun i b r =>
    funext fun l => by simp [mul_comm]
  have up : ∀ k i, ∀ r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a},
      c.δ i ∘ r ∈ Submodule.span B {r | ∃ u a, u.length < k + 1 ∧ r = c.row u a} := fun k i r m => by
    induction m using Submodule.span_induction with
    | mem r a => obtain ⟨u, a, p, rfl⟩ := a; exact Submodule.subset_span ⟨i :: u, a, Nat.succ_lt_succ p, rfl⟩
    | zero => exact (congrArg (· ∈ _) (funext fun l => map_zero (c.δ i))).mpr (zero_mem _)
    | add r r' _ _ a b => exact (congrArg (· ∈ _) (funext fun l => map_add (c.δ i) _ _)).mpr (add_mem a b)
    | smul b r m a => exact (congrArg (· ∈ _) (aux_sym_7392 i b r)).mpr (add_mem (aux_sym_10448 b.2 a) (aux_sym_10448 ((h i).1 _ b.2)
        (Submodule.span_mono (by rintro _ ⟨u, a, p, e⟩; exact ⟨u, a, p.trans k.lt_succ_self, e⟩) m)))
  induction k with
  | zero => exact fun w b => (congrArg (· ∈ _) (funext fun l => by simp [AuxNs165.row, c.ch _ (c'.t b), mul_comm])).mpr (zero_mem _)
  | succ k ih =>
    intro w b
    refine (congrArg (· ∈ _) (funext fun l => ?_)).mpr (sum_mem (t := univ) fun i _ => aux_sym_10448 ((h i).2 (w 0)).2 (add_mem
      (up k i _ (ih (fun j => w j.succ) b)) (sum_mem (t := univ) fun u : Fin k → Fin n => fun _ => sum_mem (t := univ) fun a _ =>
        aux_sym_10448 ((h i).1 _ (B.mul_mem (B.prod_mem (t := univ) fun j _ => ((h (u j)).2 (w j.succ)).2) ((h a).2 b).1))
          (Submodule.subset_span ⟨List.ofFn u, a, by simp, rfl⟩))))
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, List.ofFn_succ, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, show c'.row (_ :: _) b l = c'.δ (w 0) (c'.row _ b l) from rfl, sum_eq_lem_272 c c', ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub, map_sum, smul_eq_mul,
      show ∀ u a, c.row (i :: u) a l = c.δ i (c.row u a l) from fun _ _ => rfl, fun x u a => (c.δ i).leibniz x (c.row u a l)]
    rw [sub_add, mul_sub, ← sum_sub_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by ring⟩

variable (μ y) in
def aux_sym_9184 (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
section
variable (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem aux_sym_9184.add (h : aux_sym_9184 μ y a z) (h' : aux_sym_9184 μ y a' z') : aux_sym_9184 μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem aux_sym_9184.mul (h : aux_sym_9184 μ y a z) (h' : aux_sym_9184 μ y a' z') : aux_sym_9184 μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem aux_sym_9184.const (z : ℂ) : aux_sym_9184 μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem aux_sym_9184.aux_sym_256 : aux_sym_9184 μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ aux_sym_9184.const hy 0
theorem aux_sym_9184.aux_sym_62 : aux_sym_9184 μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ aux_sym_9184.const hy 1
theorem aux_sym_9184.smul (s : ℂ) (h : aux_sym_9184 μ y a z) : aux_sym_9184 μ y (s • a) (s * z) := Algebra.smul_def s a ▸ (aux_sym_9184.const hy s).mul hy h
theorem aux_sym_9184.aux_sym_191 (h : aux_sym_9184 μ y a z) : aux_sym_9184 μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem aux_sym_9184.aux_sym_39 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, aux_sym_9184 μ y (a i) (z i)) (s : Finset ι) :
    aux_sym_9184 μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_9184.aux_sym_256 hy
  | cons i s m ih => rw [sum_cons, sum_cons]; exact (h i).add hy ih
theorem aux_sym_9184.aux_decl_100 {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, aux_sym_9184 μ y (a i) (z i)) (s : Finset ι) :
    aux_sym_9184 μ y (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_sym_9184.aux_sym_62 hy
  | cons i s m ih => rw [prod_cons, prod_cons]; exact (h i).mul hy ih
theorem aux_sym_9184.sum_lem_43 {ι : Type} [Fintype ι] {a b : ι → μ.M} (h : ∀ i, a i ∈ μ.O y ∧ aux_sym_9184 μ y (b i) 0) : aux_sym_9184 μ y (∑ i, a i * b i) 0 := by
  simpa using aux_sym_9184.aux_sym_39 hy (fun i => aux_sym_9184.mul hy ⟨(h i).1, rfl⟩ (h i).2) univ
theorem mem_of_complex_lem_68 (h : a ∈ μ.O y) (x : aux_sym_3583 D.n ℂ) : μ.ξ x a ∈ μ.O y := ((μ.hom y hy).2.2.2 a h).2.1 x
theorem of_complex_lem_379 (x : aux_sym_3583 D.n ℂ) (p : Fin K.N) : aux_sym_9184 μ y (μ.ξ x (μ.v p)) ((K.A *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x) p) := by
  have mv : ∀ {ι κ : Type} [Fintype κ] {S : Matrix ι κ μ.M} {S' : Matrix ι κ ℂ} {u u'}, (∀ i j, aux_sym_9184 μ y (S i j) (S' i j)) →
      (∀ j, aux_sym_9184 μ y (u j) (u' j)) → ∀ i, aux_sym_9184 μ y ((S *ᵥ u) i) ((S' *ᵥ u') i) := fun h h' i =>
    aux_sym_9184.aux_sym_39 hy (fun j => (h i j).mul hy (h' j)) univ
  have Z : ∀ i j, aux_sym_9184 μ y (ad D.L μ.M (K.B.map (algebraMap ℂ μ.M) *ᵥ μ.v) i j) (ad D.L ℂ (D.co D.y₀ y) i j) := fun i j => by
    rw [← (K.bij.2 y hy).2.2, ad, ad, Matrix.sum_apply, Matrix.sum_apply]
    exact aux_sym_9184.aux_sym_39 hy (fun k => (mv (fun i j => aux_sym_9184.const hy (K.B i j)) (μ.hom y hy).2.1 k).mul hy
      ((congrArg (aux_sym_9184 μ y · _) (map_intCast (algebraMap ℂ μ.M) (D.L.c k i j))).mp (aux_sym_9184.const hy _))) univ
  have aux_sym_822 := fun j => aux_sym_9184.const (μ := μ) hy (x j)
  rw [congrFun (μ.aux_sym_1878 x) p, AuxStruct54.e2, aux_eq_lem_14178, neg_sq, sub_eq_add_neg]
  simp only [add_mulVec, one_mulVec, neg_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  exact mv (fun i j => aux_sym_9184.const hy (K.A i j)) (fun j => ((aux_sym_822 j).add hy ((mv Z aux_sym_822 j).aux_sym_191 hy)).add hy
    (aux_sym_9184.mul hy (by simpa only [map_inv₀, map_ofNat] using aux_sym_9184.const (μ := μ) hy 2⁻¹) (mv Z (mv Z aux_sym_822) j))) p
end

theorem aux_eq_lem_12431 (w : List (Fin n)) (b : Fin n) (x : aux_sym_3583 D.n ℂ) :
    c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = w.foldr (c.δ · ·) (μ.ξ x (c.t b)) := by
  induction w with
  | nil =>
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    exact (sum_congr rfl fun k _ => by rw [map_smul, Derivation.smul_apply, Algebra.smul_def, mul_comm]; rfl).trans
      (aux_sym_3244 _ _ _).symm
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, dotProduct, dotProduct, map_sum]
    exact sum_congr rfl fun k _ => by simp [AuxNs165.row, mul_comm]
variable {c}
theorem aux_mem_lem_1911 (r : c.aux_sym_8954 y) (w : List (Fin n)) {a : μ.M} (h : a ∈ μ.O y) : w.foldr (c.δ · ·) a ∈ μ.O y := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (r.2 i).2 _ ih
theorem aux_sym_7001 (r : c.aux_sym_8954 y) (w : List (Fin n)) (b : Fin n) (k : Fin D.n) : c.row w b k ∈ μ.O y :=
  aux_mem_lem_1911 r w (mem_of_complex_lem_68 r.1 (r.2 b).1 _)
theorem of_complex_list_lem (r : c.aux_sym_8954 y) (w : List (Fin n)) (b : Fin n) (x : aux_sym_3583 D.n ℂ) :
    aux_sym_9184 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) ((μ.val y ∘ c.row w b) ⬝ᵥ x) :=
  aux_eq_lem_12431 c w b x ▸ aux_sym_9184.aux_sym_39 r.1 (fun k => aux_sym_9184.mul r.1 ⟨aux_sym_7001 r w b k, rfl⟩ (aux_sym_9184.const r.1 (x k))) univ
theorem list_iff_lem_8 (r : c.aux_sym_8954 y) {k : ℕ} : c.AuxNs6495 y k x ↔ ∀ (w : List (Fin n)) b, w.length ≤ k →
    aux_sym_9184 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) 0 :=
  forall₃_congr fun w b _ => ⟨fun e => e ▸ of_complex_list_lem r w b x, fun e => (of_complex_list_lem r w b x).2.symm.trans e.2⟩

variable (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238)
include ch aux_sym_1524
theorem aux_lem_1767 (hy : y ∈ D.X) : D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := by
  have m := aux_sym_10665.P.aux_lem_6142 ch aux_sym_1524 hy
  have i := mul_nonsing_inv _ m.u
  have p := (((ch D).1 _ aux_sym_10665.P.aux_sym_4150).2 y hy).1
  rw [← inv_eq_left_inv (aux_sym_298.aux_sym_9507.aux_eq_lem_2314 D.mem (p ▸ eq_of_complex_lem_819 D.mem _))]
  have k : ∀ u z, aux_sym_298.MatrixDetNs28.aux_decl_12 D (aux_sym_10665.P.E D y *ᵥ u) z = aux_sym_298.MatrixDetNs28.aux_decl_12 D u ((aux_sym_10665.P.E D y)⁻¹ *ᵥ z) := fun u z => by
    conv_lhs => rw [← one_mulVec z, ← i, ← mulVec_mulVec, aux_sym_298.MatrixDetNs28.complex_eq_lem_137, aux_sym_10576.aux_sym_9261 (aux_sym_10665.P.aux_sym_7565 ch aux_sym_1524 hy).1.2 i]
    exact (toBilin'_apply' _ _ _).symm
  have nd : ∀ z, (∀ u, aux_sym_298.MatrixDetNs28.aux_decl_12 D u z = 0) → z = 0 := fun z h => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (funext fun j =>
    (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (h _)))
  refine ⟨fun h => nd _ fun u => ?_, fun h => nd _ fun u => ?_⟩
  · rw [aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, ← mul_nonsing_inv_cancel_left _ (D.aux_sym_68 y) m.u, ← m.b, ← mulVec_mulVec, k, ← mulVec_mulVec,
      ← aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, h, map_zero]
  · rw [aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, ← k, mulVec_mulVec, ← m.a, ← mulVec_mulVec, ← aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, h, map_zero]
theorem aux_sym_7754 (hy : y ∈ D.X) : (∀ a ∈ μ.O y, aux_sym_9184 μ y (μ.ξ x a) 0) ↔ D.pm y *ᵥ x = 0 := by
  rw [← aux_lem_1767 ch aux_sym_1524 hy, ← K.aux_sym_1303.2, ← mulVec_mulVec]
  refine ⟨fun h => by rw [funext fun p => (of_complex_lem_379 hy x p).2.symm.trans (h _ ((μ.hom y hy).2.1 p).1).2]; exact mulVec_zero _,
    fun h a m => ?_⟩
  have := K.op.2.2.2.1 (h.trans (mulVec_zero _).symm)
  rw [μ.ch]
  simpa only [mul_comm] using aux_sym_9184.sum_lem_43 hy fun p => ⟨mem_of_complex_lem_68 hy m (K.Bᵀ p), (congrArg (aux_sym_9184 μ y _) (congrFun this p)).mp (of_complex_lem_379 hy x p)⟩
theorem aux_lem_3757 (sp : auxDef_12405) (hy : y ∈ D.X) (h : ∀ z, D.aux_sym_905 y *ᵥ z = -I • z → D.pm y *ᵥ D.e2 z *ᵥ x = 0) : aux_sym_2312 D x :=
  sp D x (.inl fun y' m => (aux_lem_1767 (D := aux_sym_10665.P.aux_sym_8370 hy) ch aux_sym_1524 ((aux_sym_10665.P.aux_eq_lem_1843 hy).ge m)).1 (h _ (by
    change D.aux_sym_905 y *ᵥ -D.co y y' = -I • -D.co y y'
    rw [← (((ch D).1 _ hy).2 y' m).1, mulVec_neg, smul_neg]; exact congrArg _ (eq_of_complex_lem_819 (aux_mem_lem_2691 hy) _))))

theorem aux_sym_3864 (sp : auxDef_12405) : auxDef_1437 := fun D K μ n c => by
  have aux_sym_8905 : ∀ x y, D.aux_sym_905 y *ᵥ x = 0 → D.pm y *ᵥ x = 0 := fun x y h => by simp [aux_eq_lem_4368, h]
  have z : ∀ x, aux_sym_2312 D x → ∀ (w : List (Fin n)) a, w.foldr (c.δ · ·) (μ.ξ x a) = 0 := fun x h w a => by
    rw [μ.ch, sum_eq_zero fun p _ => mul_eq_zero_of_left (((μ.hom _ aux_sym_10665.P.aux_sym_4150).2.2.2 _ (of_complex_lem_379 aux_sym_10665.P.aux_sym_4150 x p).1).2.2.2.2.1
      (eventually_mem_nhdsWithin.mono fun y hy => ((aux_sym_7754 ch aux_sym_1524 hy).2 (aux_sym_8905 x y (h y hy)) _ ((μ.hom y hy).2.1 p).1).2)) _]
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih, map_zero]
  refine ⟨fun x h w b => (aux_eq_lem_12431 c w b x).trans (z x h w _), fun y r => ?_⟩
  have hy := r.1
  have t := fun x b => mem_of_complex_lem_68 hy (r.2 b).1 x
  have d := fun i => (r.2 i).2
  have ex : ∀ x, (∀ b, aux_sym_9184 μ y (μ.ξ x (c.t b)) 0) → D.pm y *ᵥ x = 0 := fun x h => (aux_sym_7754 ch aux_sym_1524 hy).1 fun a m => by
    rw [c.ch]; simpa only [mul_comm] using aux_sym_9184.sum_lem_43 hy fun b => ⟨d b a m, h b⟩
  have aux_sym_1028 : ∀ x z b, μ.ξ (ad D.L ℂ z *ᵥ x) (c.t b) = ∑ i, c.δ i (μ.ξ z (c.t b)) * μ.ξ x (c.t i) +
      -∑ i, μ.ξ z (c.t i) * c.δ i (μ.ξ x (c.t b)) := fun x z b => by
    simp only [mul_comm (c.δ _ _), ← c.ch]
    linear_combination μ.aux_sym_1028 z x (c.t b)
  have s0 : ∀ x, c.AuxNs6495 y 1 x → D.pm y *ᵥ x = 0 ∧ ∀ z, D.pm y *ᵥ ad D.L ℂ z *ᵥ x = 0 := fun x h =>
    have h := (list_iff_lem_8 r).1 h
    ⟨ex x fun b => h [] b zero_le_one, fun z => ex _ fun b => by
      simpa only [aux_sym_1028, neg_zero, add_zero, List.foldr] using (aux_sym_9184.sum_lem_43 hy fun i => ⟨d i _ (t z b), h [] i zero_le_one⟩).add hy
        ((aux_sym_9184.sum_lem_43 hy fun i => ⟨t z i, h [i] b le_rfl⟩).aux_sym_191 hy)⟩
  have aux_sym_5336 : ∀ x, (∀ b, aux_sym_9184 μ y (μ.ξ x (c.t b)) 0 ∧ ∀ i, aux_sym_9184 μ y (c.δ i (μ.ξ x (c.t b))) 0) → c.AuxNs6495 y 1 x := fun x h =>
    (list_iff_lem_8 r).2 fun w b l => match w, l with
      | [], _ => (h b).1
      | [i], _ => (h b).2 i
  have one : ∀ x (s : ℂ), D.pm y *ᵥ x = 0 → (∀ z, D.pm y *ᵥ (ad D.L ℂ z *ᵥ x + s • z) = 0) → ∀ i b,
      aux_sym_9184 μ y (c.δ i (μ.ξ x (c.t b)) + -(s • c.δ i (c.t b))) 0 := fun x s h h' i b => by
    rw [c.sp i (μ.ξ _ _), c.sp i (c.t b), smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    simp only [← mul_smul_comm, ← mul_neg, ← mul_add]
    refine aux_sym_9184.sum_lem_43 hy fun p => ⟨d i _ ((μ.hom y hy).2.1 p).1, ?_⟩
    have := ((aux_sym_7754 ch aux_sym_1524 hy).2 h _ (t (K.Bᵀ p) b)).add hy (((aux_sym_7754 ch aux_sym_1524 hy).2 (h' (K.Bᵀ p)) _ (r.2 b).1).aux_sym_191 hy)
    rw [neg_zero, add_zero, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply] at this
    exact (congrArg (aux_sym_9184 μ y · 0) (by linear_combination μ.aux_sym_1028 (K.Bᵀ p) x (c.t b))).mpr this
  have aux_sym_3044 := aux_sym_8728 (aux_mem_lem_2691 hy)
  have mp : ∀ x, D.pm y *ᵥ D.aux_sym_68 y *ᵥ x = 0 := fun x => by
    rw [aux_eq_lem_4368, eq_of_complex_lem_411 (aux_mem_lem_2691 hy), sub_eq_zero.2 (by rw [mulVec_smul, eq_of_complex_lem_411 (aux_mem_lem_2691 hy)]), smul_zero]
  have h_step_38612 : ∀ x z, D.pm y *ᵥ ad D.L ℂ z *ᵥ D.aux_sym_68 y *ᵥ x = 0 := fun x z => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change aux_sym_298.MatrixDetNs28.aux_decl_12 D _ _ = 0
      rw [aux_sym_298.MatrixDetNs28.eq_of_complex_lem_231, aux_eq_lem_10312, map_neg, aux_sym_298.MatrixDetNs28.complex_eq_lem_383, mulVec_mulVec, aux_sym_10665.P.aux_sym_1303 hy (eq_of_complex_lem_411 (aux_mem_lem_2691 hy) x), zero_mulVec]
      simp)))
  refine ⟨fun x => ⟨⟨fun h => ex x fun b => (list_iff_lem_8 r).1 h [] b le_rfl, fun h => (list_iff_lem_8 r).2 fun w b l =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 l) ▸ (aux_sym_7754 ch aux_sym_1524 hy).2 h _ (r.2 b).1⟩, ⟨fun h => aux_lem_3757 ch aux_sym_1524 sp hy fun u e => ?_,
      fun h w b l => ?_⟩, fun h => aux_lem_3757 ch aux_sym_1524 sp hy fun u _ => ?_, fun h => (list_iff_lem_8 r).2 fun w b _ =>
        (z x h w _).symm ▸ aux_sym_9184.aux_sym_256 hy⟩, fun i b => ?_⟩
  · obtain ⟨h0, h1⟩ := s0 x h
    have a0 : D.aux_sym_905 y *ᵥ (x - D.aux_sym_68 y *ᵥ x) = 0 := by
      rw [aux_eq_lem_4368, smul_eq_zero_iff_right (by simp), sub_eq_zero] at h0
      rw [mulVec_sub, eq_of_complex_lem_411 (aux_mem_lem_2691 hy), complex_eq_lem_656, ← h0, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul, I_mul_I]
      simp
    have a1 : ad D.L ℂ u *ᵥ (x - D.aux_sym_68 y *ᵥ x) = 0 := by
      rw [← eq_of_complex_lem_754 ((shift e _).trans (by rw [show ad D.L ℂ (aux_sym_135 y) *ᵥ _ = 0 from a0, mulVec_zero, zero_add])), mulVec_sub,
        mulVec_sub, h1, h_step_38612, sub_zero]
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, aux_sym_8905 _ _ a0]
  · rw [← sub_add_cancel x (D.aux_sym_68 y *ᵥ x), dotProduct_add, ← (of_complex_list_lem r w b _).2, z _ h, (aux_sym_9184.aux_sym_256 hy).2, zero_add]
    exact aux_sym_5336 _ (fun b => ⟨(aux_sym_7754 ch aux_sym_1524 hy).2 (mp x) _ (r.2 b).1, fun i => by
      simpa using one _ 0 (mp x) (fun z => by rw [zero_smul, add_zero, h_step_38612]) i b⟩) w b l
  · obtain ⟨h0, h1⟩ := s0 x fun w b l => h w b (l.trans one_le_two)
    have h := (list_iff_lem_8 r).1 h
    have h2 := (s0 _ (aux_sym_5336 (ad D.L ℂ u *ᵥ x) fun b => ⟨(aux_sym_7754 ch aux_sym_1524 hy).2 (h1 u) _ (r.2 b).1, fun j => by
      simp only [aux_sym_1028, map_add, map_neg, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
        fun i => mul_comm (μ.ξ x (c.t i)), fun i => mul_comm (c.δ i (μ.ξ x (c.t b)))]
      simpa only [neg_zero, add_zero, List.foldr] using ((aux_sym_9184.sum_lem_43 hy fun i => ⟨d i _ (t u b), h [j] i one_le_two⟩).add hy
          (aux_sym_9184.sum_lem_43 hy fun i => ⟨d j _ (d i _ (t u b)), h [] i zero_le_two⟩)).add hy (((aux_sym_9184.sum_lem_43 hy fun i =>
            ⟨t u i, h [j, i] b le_rfl⟩).add hy (aux_sym_9184.sum_lem_43 hy fun i => ⟨d j _ (t u i), h [i] b one_le_two⟩)).aux_sym_191 hy)⟩)).2 u
    simp only [AuxStruct54.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, h0, h1, h2, smul_zero,
      add_zero]
  · have := (one (aux_sym_135 y) (-I) (aux_sym_8905 _ _ (funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (aux_eq_lem_10312 (aux_sym_135 y) (aux_sym_135 y)) k))) (fun z => by
      rw [aux_eq_lem_10312, aux_eq_lem_4368]
      simp only [AuxStruct54.aux_sym_905, mulVec_add, mulVec_neg, mulVec_smul, aux_sym_3044]
      match_scalars <;> ring_nf <;> simp) i b).add hy (aux_sym_9184.smul hy (-I) (a := c.δ i (c.t b)) (z := if i = b then 1 else 0) (by
        rw [c.dt]; split_ifs; exacts [aux_sym_9184.aux_sym_62 hy, aux_sym_9184.aux_sym_256 hy]))
    rw [neg_add_cancel_right] at this
    exact (of_complex_list_lem r [i] b _).2.symm.trans (this.2.trans (by split_ifs <;> simp))

end aux_sym_6671.aux_sym_7961.P
