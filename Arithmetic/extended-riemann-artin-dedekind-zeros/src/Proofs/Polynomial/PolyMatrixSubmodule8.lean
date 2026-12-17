module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyMatrixDetEq34
public import Proofs.Polynomial.PolyFinsetCoeff15
public import Proofs.Submodule.SubmoduleFinsetSumIff2
public import Proofs.Matrix.MatrixLinearMapLocalization
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq7
public import Proofs.Measure.MeasureMatrixEventuallyMem2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

variable {A : aux_sym_279} {k : ℕ} (node : Fin k → ℤ)

def auxDef_7908 (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * (2 * b)) × Fin k) :=
  auxDef_7028 fun v (m : Fin (2 * (2 * b))) =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤

namespace PolyMatrixNs9

open PolyFinsetNs5

def auxDef_1512 {N : ℕ} (c s : ℕ) (h : c + s = N) : (Fin c × Fin k) ⊕ (Fin s × Fin k) ≃ Fin N × Fin k where
  toFun := Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun p => (⟨p.1.val + c, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < c then .inl (⟨q.1.val, hq⟩, q.2)
    else .inr (⟨q.1.val - c, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro (⟨j, i⟩ | ⟨j, i⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < c
    · simp [hq]
    · simp [hq]
      omega

def auxDef_1271 (b : ℕ) :
    ((Fin b × Fin k) ⊕ (Fin (2 * b) × Fin k)) ⊕ (Fin b × Fin k) ≃ Fin (2 * (2 * b)) × Fin k where
  toFun := Sum.elim (Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
      (fun p => (⟨p.1.val + b, by have := p.1.isLt; omega⟩, p.2)))
    (fun p => (⟨p.1.val + 3 * b, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < b then .inl (.inl (⟨q.1.val, hq⟩, q.2))
    else if hq' : q.1.val < 3 * b then .inl (.inr (⟨q.1.val - b, by omega⟩, q.2))
    else .inr (⟨q.1.val - 3 * b, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩)
    · simp
    · have := j.isLt
      simp [show ¬ (j.val + b < b) by omega, show j.val + b < 3 * b by omega]
    · have := j.isLt
      simp [show ¬ (j.val + 3 * b < b) by omega, show ¬ (j.val + 3 * b < 3 * b) by omega]
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < b
    · simp [hq]
    · by_cases hq' : j < 3 * b
      · simp [hq, hq']
        omega
      · simp [hq, hq']
        omega

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

def sumDef_184 {N : ℕ} (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) : W :=
  ∑ p, (aux_sym_6077 node n v p.1 p.2 : ℚ) • x p

theorem aux_eq_zero_lem_895 {N : ℕ} (n : ℕ) (v : Fin k) : sumDef_184 node (0 : Fin N × Fin k → W) n v = 0 := by
  simp [sumDef_184]

theorem aux_eq_lem_994 (b : ℕ) (x : Fin (2 * b) × Fin k → W) (m : Fin (2 * b)) (v : Fin k) :
    aux_sym_47 W (aux_sym_9362 ℚ (aux_sym_2849 node b)) x (m, v) = sumDef_184 node x m v := by
  rw [aux_sym_9294]
  rfl

theorem sum_eq_lem_635 {N c s : ℕ} (h : c + s = N) (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) :
    sumDef_184 node x n v = sumDef_184 node (x ∘ auxDef_1512 c s h ∘ Sum.inl) n v +
      ∑ p : Fin s × Fin k, (aux_sym_6077 node n v (p.1 + c) p.2 : ℚ) • x (auxDef_1512 c s h (.inr p)) := by
  unfold sumDef_184
  rw [← (auxDef_1512 (k := k) c s h).sum_comp, Fintype.sum_sum_type]
  rfl

theorem sum_eq_lem_671 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) (n : ℕ) (v : Fin k) :
    sumDef_184 node x n v = sumDef_184 node (x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inl) n v +
      ∑ p : Fin (2 * b) × Fin k, (aux_sym_6077 node n v (p.1 + b) p.2 : ℚ) • x (auxDef_1271 b (.inl (.inr p))) +
      ∑ p : Fin b × Fin k, (aux_sym_6077 node n v (p.1 + 3 * b) p.2 : ℚ) • x (auxDef_1271 b (.inr p)) := by
  unfold sumDef_184
  rw [← (auxDef_1271 (k := k) b).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem finset_sum_mem_lem_3 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (aux_sym_6077 node n v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (aux_decl_444 node s q v : ℚ) • sumDef_184 node y (n - q) v := by
  simp_rw [finset_sum_mem_lem_67 node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold sumDef_184
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem finset_sum_mem_lem_40 {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (aux_sym_6077 node (n + s) v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (aux_decl_444 node s (s + q) v : ℚ) • sumDef_184 node y (n - q) v := by
  simp_rw [finset_sum_mem_lem_17 node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold sumDef_184
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem aux_eq_zero_lem_368 (hinj : Function.Injective node) (b c s : ℕ) (h : c + s = 2 * b)
    (y : Fin s × Fin k → A.M.W) (hy : ∀ n < s, ∀ v, sumDef_184 node y n v = 0) : y = 0 := by
  let x : Fin (2 * b) × Fin k → A.M.W := Sum.elim 0 y ∘ (auxDef_1512 c s h).symm
  have hx : aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2849 node b)) x = aux_sym_47 A.M.W (aux_sym_9362 ℚ (aux_sym_2849 node b)) 0 := by
    rw [map_zero]
    funext mv
    rw [aux_eq_lem_994, sum_eq_lem_635 node h, Pi.zero_apply]
    have hl : x ∘ auxDef_1512 c s h ∘ Sum.inl = 0 := by
      funext p
      simp [x]
    have hr : ∀ p, x (auxDef_1512 c s h (.inr p)) = y p := fun p => by simp [x]
    simp only [hl, hr, aux_eq_zero_lem_895, zero_add]
    rw [finset_sum_mem_lem_3]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    by_cases hqc : q < c
    · rw [aux_eq_zero_lem_2097 node _ hqc, Int.cast_zero, zero_smul]
    · have := mv.1.isLt
      rw [hy _ (by omega), _root_.smul_zero]
  have h0 : x = 0 := AuxNs4840.injective_of_matrix_lem_2 (matrix_injective_lem_17 node hinj b) hx
  funext p
  have := congrFun h0 (auxDef_1512 c s h (.inr p))
  simpa [x] using this

def auxDef_12359 (z : A.M.F) (b m : ℕ) : A.M.Sub Unit :=
  if m < b then ⊥ else if m < 3 * b then z.step (2 * (b : ℝ) - m) else ⊤

theorem aux_eq_lem_14609 (z : A.M.F) {b m : ℕ} (h : m < b) : auxDef_12359 z b m = ⊥ := by
  simp [auxDef_12359, h]

theorem aux_eq_lem_2587 (z : A.M.F) {b n : ℕ} (h : n < 2 * b) : auxDef_12359 z b (n + b) = z.step ((b : ℝ) - n) := by
  rw [auxDef_12359, if_neg (by omega), if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem aux_eq_lem_10118 (z : A.M.F) {b m : ℕ} (h : 3 * b ≤ m) : auxDef_12359 z b m = ⊤ := by
  rw [auxDef_12359, if_neg (by omega), if_neg (by omega)]

theorem aux_lem_4262 (z : A.M.F) (hz : A.AuxNs1526 z) (b m : ℕ) : A.AuxNs457 (auxDef_12359 z b m) := by
  unfold auxDef_12359
  split_ifs
  · exact aux_sym_9692
  · exact hz.2 _
  · exact aux_sym_5968

theorem aux_iff_lem_1417 (b : ℕ) (U : Fin k → Fin (2 * b) → A.M.Sub Unit)
    (x : Fin (2 * b) × Fin k → A.M.W) :
    x ∈ (pull node b (auxDef_7028 U)).1 ↔
      ∀ v (m : Fin (2 * b)), (fun _ : Unit => sumDef_184 node x m v) ∈ (U v m).1 := by
  unfold pull auxDef_7028
  simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxStruct26.Sub.aux_sym_46, aux_sym_10005.aux_iff_lem_857, aux_eq_lem_994]

def submoduleLinearMapComapDef (z : A.M.F) (b n : ℕ) : Submodule ℚ A.M.W :=
  (z.step ((b : ℝ) - n)).1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)

theorem aux_iff_lem_214 (z : A.M.F) (b n : ℕ) (y : A.M.W) :
    y ∈ submoduleLinearMapComapDef z b n ↔ (fun _ : Unit => y) ∈ (z.step ((b : ℝ) - n)).1 := Iff.rfl

theorem aux_mono_lem_65 (z : A.M.F) (b : ℕ) : Monotone (submoduleLinearMapComapDef z b) := fun n n' h =>
  Submodule.comap_mono (AuxStruct26.Sub.aux_iff_lem_16.mp (z.anti (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith)))

theorem aux_iff_lem_1407 (b : ℕ) (z : Fin k → A.M.F) (y : Fin (2 * b) × Fin k → A.M.W) :
    y ∈ (pull node b (aux_sym_2956 z b)).1 ↔ ∀ v, ∀ n < 2 * b, sumDef_184 node y n v ∈ submoduleLinearMapComapDef (z v) b n := by
  rw [show aux_sym_2956 z b = auxDef_7028 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) from rfl,
    aux_iff_lem_1417]
  simp only [aux_iff_lem_214]
  exact forall_congr' fun v => Fin.forall_iff

theorem aux_iff_lem_570 (b : ℕ) (z : Fin k → A.M.F) (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (auxDef_7908 z b)).1 ↔
      ∀ v, ∀ m < 2 * (2 * b), (fun _ : Unit => sumDef_184 node x m v) ∈ (auxDef_12359 (z v) b m).1 := by
  rw [auxDef_7908, aux_iff_lem_1417]
  exact forall_congr' fun v => Fin.forall_iff

theorem aux_eq_lem_6569 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) {n : ℕ} (hn : n < b) (v : Fin k) :
    sumDef_184 node x n v = sumDef_184 node (x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inl) n v := by
  have hm : ∑ p : Fin (2 * b) × Fin k, (aux_sym_6077 node n v (p.1 + b) p.2 : ℚ) •
      x (auxDef_1271 b (.inl (.inr p))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [aux_eq_zero_lem_1998 node v _ (by omega), Int.cast_zero, zero_smul]
  have hh : ∑ p : Fin b × Fin k, (aux_sym_6077 node n v (p.1 + 3 * b) p.2 : ℚ) • x (auxDef_1271 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [aux_eq_zero_lem_1998 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [sum_eq_lem_671, hm, hh, add_zero, add_zero]

theorem finset_sum_eq_lem_48 (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W)
    (hL : x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inl = 0) {n : ℕ} (hn : n < 2 * b) (v : Fin k) :
    sumDef_184 node x (n + b) v = ∑ q ∈ Finset.range (n + 1),
      (aux_decl_444 node b (b + q) v : ℚ) • sumDef_184 node (x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inr) (n - q) v := by
  have hh : ∑ p : Fin b × Fin k, (aux_sym_6077 node (n + b) v (p.1 + 3 * b) p.2 : ℚ) •
      x (auxDef_1271 b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [aux_eq_zero_lem_1998 node v _ (by omega), Int.cast_zero, zero_smul]
  rw [sum_eq_lem_671, hL, aux_eq_zero_lem_895, hh, zero_add, add_zero]
  exact finset_sum_mem_lem_40 node (x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inr) n b v

theorem aux_iff_lem_1289 (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F)
    (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (auxDef_7908 z b)).1 ↔
      x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inl = 0 ∧
        x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inr ∈ (pull node b (aux_sym_2956 z b)).1 := by
  have hc : ∀ v, ((fun q => (aux_decl_444 node b (b + q) v : ℚ)) 0) ≠ 0 := fun v => by
    simpa using aux_ne_zero_lem_826 node hinj v b
  rw [aux_iff_lem_570, aux_iff_lem_1407]
  constructor
  · intro hx
    have aux_sym_8976 : ∀ n < b, ∀ v, sumDef_184 node (x ∘ auxDef_1271 b ∘ Sum.inl ∘ Sum.inl) n v = 0 := by
      intro n hn v
      have := hx v n (by omega)
      rw [aux_eq_lem_14609 _ hn, aux_sym_10005.aux_sym_334] at this
      rw [← aux_eq_lem_6569 node b x hn]
      exact congrFun this ()
    have hL := aux_eq_zero_lem_368 node hinj b b b (by ring) _ aux_sym_8976
    refine ⟨hL, fun v => ?_⟩
    refine (SubmoduleFinsetNs2.finset_sum_iff_of_submodule_lem (submoduleLinearMapComapDef (z v) b) (aux_mono_lem_65 (z v) b)
      (fun q => (aux_decl_444 node b (b + q) v : ℚ)) (hc v) _ _).mp ?_
    intro n hn
    have := hx v (n + b) (by omega)
    rw [aux_eq_lem_2587 _ hn, finset_sum_eq_lem_48 node b x hL hn] at this
    exact this
  · rintro ⟨hL, hM⟩ v m hm
    rcases lt_or_ge m b with h1 | h1
    · rw [aux_eq_lem_14609 _ h1, aux_sym_10005.aux_sym_334, aux_eq_lem_6569 node b x h1, hL, aux_eq_zero_lem_895]
      rfl
    · rcases lt_or_ge m (3 * b) with h2 | h2
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + b := ⟨m - b, by omega⟩
        rw [aux_eq_lem_2587 _ (by omega), finset_sum_eq_lem_48 node b x hL (by omega)]
        exact (SubmoduleFinsetNs2.finset_sum_iff_of_submodule_lem (submoduleLinearMapComapDef (z v) b) (aux_mono_lem_65 (z v) b)
      (fun q => (aux_decl_444 node b (b + q) v : ℚ)) (hc v) _ _).mpr
          (hM v) n (by omega)
      · rw [aux_eq_lem_10118 _ h2]
        exact Submodule.mem_top

theorem aux_lem_29389 (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F) :
    pull node (2 * b) (auxDef_7908 z b) =
      aux_decl_290 (auxDef_1271 b) (aux_decl_764 (aux_decl_764 (⊥ : A.M.Sub (Fin b × Fin k)) (pull node b (aux_sym_2956 z b))) ⊤) := by
  refine (AuxNs4840.aux_eq_lem_14786 _ fun x => ?_).symm
  rw [aux_iff_lem_1289 node hinj, aux_sym_10005.aux_iff_lem_229, aux_sym_10005.aux_iff_lem_229, aux_sym_10005.aux_sym_334]
  simp only [AuxStruct26.Sub.aux_eq_lem_252, Submodule.mem_top, and_true]
  rfl

theorem aux_lem_5320 (b : ℕ) {z : Fin k → A.M.F} (hz : ∀ v, A.AuxNs1526 (z v)) :
    A.AuxNs457 (pull node b (aux_sym_2956 z b)) :=
  of_matrix_lem_107 _ (aux_lem_31152 fun v => aux_lem_25029 fun m => (hz v).2 _)

theorem sum_eq_lem_312 (d : AuxNs273 A) (b : ℕ) (z : A.M.F) :
    ∑ m : Fin (2 * (2 * b)), d.deg (auxDef_12359 z b m) = ∑ n : Fin (2 * b), d.deg (z.step ((b : ℝ) - n)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => d.deg (auxDef_12359 z b m)),
    Fin.sum_univ_eq_sum_range (fun n => d.deg (z.step ((b : ℝ) - n))),
    show 2 * (2 * b) = b + (2 * b + b) by ring]
  simp only [Finset.sum_range_add]
  have h1 : ∑ m ∈ Finset.range b, d.deg (auxDef_12359 z b m) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [aux_eq_lem_14609 _ (Finset.mem_range.mp hm), d.aux_lem_32774]
  have h3 : ∑ m ∈ Finset.range b, d.deg (auxDef_12359 z b (b + (2 * b + m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [aux_eq_lem_10118 _ (by omega), d.aux_eq_zero_lem_858]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [add_comm b n, aux_eq_lem_2587 _ (Finset.mem_range.mp hn)]

end PolyMatrixNs9

open PolyMatrixNs9 PolyFinsetNs5

theorem aux_eq_lem_10073 (d : AuxNs273 A) (hinj : Function.Injective node) {b : ℕ} (hb : 1 ≤ b)
    {z : Fin k → A.M.F} (hz : ∀ v, A.AuxNs1526 (z v)) :
    d.deg (pull node (2 * b) (auxDef_7908 z b)) = d.deg (pull node b (aux_sym_2956 z b)) ∧
      d.deg (auxDef_7908 z b) = d.deg (aux_sym_2956 z b) := by
  constructor
  · have hΓ := aux_lem_5320 node b hz
    rw [aux_lem_29389 node hinj, d.reindex _ _ (aux_lem_33532 (aux_lem_33532 aux_sym_9692 hΓ) aux_sym_5968),
      d.aux_sym_6126 _ _ (aux_lem_33532 aux_sym_9692 hΓ) aux_sym_5968, d.aux_sym_6126 _ _ aux_sym_9692 hΓ, d.aux_lem_32774, d.aux_eq_zero_lem_858,
      zero_add, add_zero]
  · have hV : aux_sym_2956 z b = auxDef_7028 fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) := rfl
    have hD : auxDef_7908 z b = auxDef_7028 fun v (m : Fin (2 * (2 * b))) => auxDef_12359 (z v) b m := rfl
    rw [hD, hV, auxDef_7028, auxDef_7028,
      d.sum_eq_lem_175 fun v => aux_lem_25029 fun (m : Fin (2 * (2 * b))) => aux_lem_4262 (z v) (hz v) b m,
      d.sum_eq_lem_175 fun v => aux_lem_25029 fun (m : Fin (2 * b)) => (hz v).2 _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [d.sum_eq_lem_266 fun (m : Fin (2 * (2 * b))) => aux_lem_4262 (z v) (hz v) b m,
      d.sum_eq_lem_266 fun (m : Fin (2 * b)) => (hz v).2 _]
    exact sum_eq_lem_312 d b (z v)

theorem aux_eq_zero_lem_732 (d : AuxNs273 A) (hinj : Function.Injective node) :
    AuxNs5395 node d 1 (auxDef_7028 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) = 0 := by
  have hw : ∀ m : Fin (2 * 1), A.AuxNs457 (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) := fun m => by
    split_ifs
    · exact aux_sym_9692
    · exact aux_sym_5968
  have aux_sym_8921 : ∀ m : Fin (2 * 1), d.deg (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) = 0 := fun m => by
    split_ifs
    · exact d.aux_lem_32774
    · exact d.aux_eq_zero_lem_858
  have h1 : d.deg (auxDef_7028 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤ :
      A.M.Sub (Fin (2 * 1) × Fin k)) = 0 := by
    rw [auxDef_7028, d.sum_eq_lem_175 fun v => aux_lem_25029 hw]
    exact Finset.sum_eq_zero fun v _ => by
      rw [d.sum_eq_lem_266 hw]
      exact Finset.sum_eq_zero fun m _ => aux_sym_8921 m
  have hsplit : ∀ x : Fin (2 * 1) × Fin k → A.M.W, ∀ v,
      sumDef_184 node x 0 v = sumDef_184 node (x ∘ auxDef_1512 1 1 rfl ∘ Sum.inl) 0 v := fun x v => by
    rw [sum_eq_lem_635 node (c := 1) (s := 1) rfl x 0 v, Finset.sum_eq_zero, add_zero]
    intro p _
    rw [aux_eq_zero_lem_1998 node v _ (by omega), Int.cast_zero, zero_smul]
  have aux_sym_3375 : pull node 1 (auxDef_7028 fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) =
      aux_decl_290 (auxDef_1512 1 1 rfl) (aux_decl_764 (⊥ : A.M.Sub (Fin 1 × Fin k)) ⊤) := by
    refine (AuxNs4840.aux_eq_lem_14786 _ fun x => ?_).symm
    rw [aux_iff_lem_1417, aux_sym_10005.aux_iff_lem_229, aux_sym_10005.aux_sym_334]
    simp only [AuxStruct26.Sub.aux_eq_lem_252, Submodule.mem_top, and_true]
    constructor
    · intro hL v m
      by_cases hm : (m : ℕ) = 0
      · rw [if_pos hm, aux_sym_10005.aux_sym_334, hm, hsplit]
        change (fun _ : Unit => sumDef_184 node ((fun i => x (auxDef_1512 1 1 rfl i)) ∘ Sum.inl) 0 v) = 0
        rw [hL, aux_eq_zero_lem_895]
        rfl
      · rw [if_neg hm]
        exact Submodule.mem_top
    · intro hx
      refine aux_eq_zero_lem_368 node hinj 1 1 1 rfl _ fun n hn v => ?_
      obtain rfl : n = 0 := by omega
      have := hx v ⟨0, by norm_num⟩
      rw [if_pos rfl, aux_sym_10005.aux_sym_334] at this
      exact (hsplit x v).symm.trans (congrFun this ())
  rw [AuxNs5395, h1, aux_sym_3375, d.reindex _ _ (aux_lem_33532 aux_sym_9692 aux_sym_5968), d.aux_sym_6126 _ _ aux_sym_9692 aux_sym_5968,
    d.aux_lem_32774, d.aux_eq_zero_lem_858]
  norm_num

end AuxNs6776

end aux_sym_10207.aux_sym_4778
