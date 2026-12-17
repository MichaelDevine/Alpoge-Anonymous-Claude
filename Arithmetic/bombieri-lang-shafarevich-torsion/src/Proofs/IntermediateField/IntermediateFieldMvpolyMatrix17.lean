module
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEqZero
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
open MvPolynomial Filter Topology

namespace AuxNs4317

variable [Algebra aux_sym_7787 ℂ] {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E]
  [Algebra aux_sym_7787 E] {x : aux_sym_10374 g M → E} {J : Type} {z : J → Fin g → ℂ}

def aux_sym_7374 (hM : 0 < M) (D : ℕ) (P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787) :
    MvPolynomial (aux_sym_10374 g M) aux_sym_7787 :=
  mvpolyCoeffFinsuppDef_14 (fun _ => ()) (fun _ : Unit => aux_sym_5276 hM) (fun _ => D) P

theorem aeval_ne_zero_of_mvpoly_lem_17 {K : Type} [Field K] [Algebra aux_sym_7787 K] (D : ℕ) (P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787)
    (hD : P.totalDegree ≤ D) :
    (∀ y : aux_sym_10374 g M → K, y (aux_sym_5276 hM) ≠ 0 → aeval y (aux_sym_7374 hM D P) =
      y (aux_sym_5276 hM) ^ D * aeval (fun c => y c / y (aux_sym_5276 hM)) P) ∧
    (aux_sym_7374 hM D P).IsHomogeneous D := by
  obtain ⟨h1, -, h3⟩ := aux_lem_5938 (aux_sym_10374 g M) Unit aux_sym_7787 K (fun _ => ())
    (fun _ => aux_sym_5276 hM) (fun _ => D) P (fun _ => rfl)
    (fun m hm _ => (mvpoly_le_lem_62 _ _ hm).trans hD)
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y fun _ => hy
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    exact this
  · have := h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact this

theorem aux_iff_lem_739 (hx : intermediateFieldMvpolyMatrixDef τ hM x) (hz : AuxNs4328 M τ z)
    (h0 : ∀ j, aux_sym_3667 M τ (z j) (aux_sym_5276 hM) ≠ 0) (j : J)
    (P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787) :
    aeval x P = 0 ↔ aeval (auxDef_13540 hM τ (z j)) P = 0 := by
  obtain ⟨hE, -⟩ := aeval_ne_zero_of_mvpoly_lem_17 (hM := hM) (K := E) _ P le_rfl
  obtain ⟨hC, hhom⟩ := aeval_ne_zero_of_mvpoly_lem_17 (hM := hM) (K := ℂ) _ P le_rfl
  have hx1 : aeval x (aux_sym_7374 hM P.totalDegree P) = aeval x P := by
    rw [hE x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hrel := hx.2.2 _ _ hhom
  rw [alg_hom_complex_iff_of_mvpoly_lem_2, hx1] at hrel
  have h_step_281 := hC (fun c => aux_sym_3667 M τ (z j) c) (h0 j)
  constructor
  · intro h
    have := hrel.1 h (z j)
    rw [h_step_281] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h0 j))
  · intro h
    refine hrel.2 fun w => ?_
    rcases hz (rename (fun c => (j, c)) (aux_sym_7374 hM P.totalDegree P)) with h' | h'
    · simpa [aeval_rename, Function.comp_def, matrixComplexDef_6] using h' fun _ => w
    · exfalso
      apply h'
      simp only [aeval_rename, Function.comp_def, matrixComplexDef_6]
      rw [h_step_281]
      exact mul_eq_zero_of_right _ h

theorem alg_hom_lem_17 (hx : intermediateFieldMvpolyMatrixDef τ hM x) (hz : AuxNs4328 M τ z)
    (h0 : ∀ j, aux_sym_3667 M τ (z j) (aux_sym_5276 hM) ≠ 0) (j : J) :
    ∃ ev : E →ₐ[aux_sym_7787] ℂ, ∀ P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787, ev (aeval x P) = aeval (auxDef_13540 hM τ (z j)) P :=
  alg_hom_complex_eq_of_intermediate_field_lem_2 x hx.1 _ (aux_iff_lem_739 hx hz h0 j)

theorem of_mvpoly_alg_hom_lem_24 (hx : intermediateFieldMvpolyMatrixDef τ hM x) {w : Fin g → ℂ}
    (hw : aux_sym_3667 M τ w (aux_sym_5276 hM) ≠ 0) {ev : E →ₐ[aux_sym_7787] ℂ}
    (aux_sym_398 : ∀ P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787, ev (aeval x P) = aeval (auxDef_13540 hM τ w) P) : AuxNs1041 τ x w ev := by
  unfold AuxNs1041 ringHomComplexDef_4
  refine ⟨aux_sym_3667 M τ w (aux_sym_5276 hM), funext fun c => ?_⟩
  have := aux_sym_398 (X c)
  rw [aeval_X, aeval_X] at this
  show _ = aux_sym_3667 M τ w (aux_sym_5276 hM) * ev (x c)
  rw [this, auxDef_13540]
  field_simp

theorem aeval_eq_zero_of_mvpoly_lin_indep_lem (hx : intermediateFieldMvpolyMatrixDef τ hM x) (hτ : AuxNs1904 τ)
    (aux_sym_8036 : ∀ w, aux_sym_3667 M τ w ≠ 0) (h_step_39047 : DenseRange (aux_sym_5201 τ))
    (hd : ∀ c : aux_sym_10374 g M, Differentiable ℂ fun w => aux_sym_3667 M τ w c)
    [Fintype J] [DecidableEq J] (hz : AuxNs4328 M τ z)
    (h0 : ∀ j, aux_sym_3667 M τ (z j) (aux_sym_5276 hM) ≠ 0) (j : J) {n : ℕ}
    (A : Fin n → MvPolynomial {p : J × aux_sym_10374 g M // p.1 ≠ j} aux_sym_7787)
    (P : Fin n → MvPolynomial (aux_sym_10374 g M) aux_sym_7787) (hP : LinearIndependent aux_sym_7787 fun i => aeval x (P i))
    (hsum : ∑ i, aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => auxDef_13540 hM τ (z p.1.1) p.1.2) (A i) *
      aeval (auxDef_13540 hM τ (z j)) (P i) = 0) (i : Fin n) :
    aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => auxDef_13540 hM τ (z p.1.1) p.1.2) (A i) = 0 := by
  set c0 := aux_sym_5276 (g := g) hM with hc0
  set D := ∑ k, (P k).totalDegree
  set D' := ∑ k, (A k).totalDegree
  let h_step_42040 : {p : J × aux_sym_10374 g M // p.1 ≠ j} → {b : J // b ≠ j} := fun p => ⟨p.1.1, p.2⟩
  let h_step_37086 : {b : J // b ≠ j} → {p : J × aux_sym_10374 g M // p.1 ≠ j} := fun b => ⟨(b.1, c0), b.2⟩
  let aux_sym_3475 : Fin n → MvPolynomial (aux_sym_10374 g M) aux_sym_7787 := fun k => aux_sym_7374 hM D (P k)
  let h_step_51938 : Fin n → MvPolynomial {p : J × aux_sym_10374 g M // p.1 ≠ j} aux_sym_7787 :=
    fun k => mvpolyCoeffFinsuppDef_14 h_step_42040 h_step_37086 (fun _ => D') (A k)
  have h_step_42762 : ∀ k, (P k).totalDegree ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => (P k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hDA : ∀ k, ∀ m ∈ (A k).support, ∀ b, finsetSumDef_7 h_step_42040 b m ≤ D' := fun k m hm b =>
    (mvpoly_le_lem_62 h_step_42040 b hm).trans
      (Finset.single_le_sum (f := fun k => (A k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hA := fun k => aux_lem_5938 _ _ aux_sym_7787 ℂ h_step_42040 h_step_37086 (fun _ => D') (A k) (fun _ => rfl) (hDA k)
  have h_step_15700 : ∀ k, aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (z p.1.1) p.1.2) (h_step_51938 k) =
      (∏ b : {b : J // b ≠ j}, aux_sym_3667 M τ (z b.1) c0 ^ D') *
        aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => auxDef_13540 hM τ (z p.1.1) p.1.2) (A k) :=
    fun k => (hA k).1 _ fun b => h0 b.1
  have h_step_22719 : ∀ k (w : Fin g → ℂ), aux_sym_3667 M τ w c0 ≠ 0 →
      aeval (fun c => aux_sym_3667 M τ w c) (aux_sym_3475 k) = aux_sym_3667 M τ w c0 ^ D * aeval (auxDef_13540 hM τ w) (P k) :=
    fun k w hw => (aeval_ne_zero_of_mvpoly_lem_17 (K := ℂ) D (P k) (h_step_42762 k)).1 _ hw
  have hPx : ∀ k, aeval x (aux_sym_3475 k) = aeval x (P k) := fun k => by
    rw [(aeval_ne_zero_of_mvpoly_lem_17 (K := E) D (P k) (h_step_42762 k)).1 x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have h_step_53092 : ∀ k, (aux_sym_3475 k).IsHomogeneous D := fun k => (aeval_ne_zero_of_mvpoly_lem_17 (K := ℂ) D (P k) (h_step_42762 k)).2
  let G : MvPolynomial (J × aux_sym_10374 g M) aux_sym_7787 :=
    ∑ k, rename Subtype.val (h_step_51938 k) * rename (fun c => (j, c)) (aux_sym_3475 k)
  have h_step_4985 : ∀ w : J → Fin g → ℂ, aeval (matrixComplexDef_6 M τ w) G = ∑ k,
      aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (w p.1.1) p.1.2) (h_step_51938 k) *
        aeval (fun c => aux_sym_3667 M τ (w j) c) (aux_sym_3475 k) := fun w => by
    simp only [G, map_sum, map_mul, aeval_rename]
    rfl
  have hG : ∀ w, aeval (matrixComplexDef_6 M τ w) G = 0 := by
    refine (hz G).resolve_right (not_not.2 ?_)
    rw [h_step_4985]
    have : ∀ k, aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (z p.1.1) p.1.2) (h_step_51938 k) *
        aeval (fun c => aux_sym_3667 M τ (z j) c) (aux_sym_3475 k) =
        ((∏ b : {b : J // b ≠ j}, aux_sym_3667 M τ (z b.1) c0 ^ D') * aux_sym_3667 M τ (z j) c0 ^ D) *
          (aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => auxDef_13540 hM τ (z p.1.1) p.1.2) (A k) *
            aeval (auxDef_13540 hM τ (z j)) (P k)) := fun k => by
      rw [h_step_15700 k, h_step_22719 k (z j) (h0 j)]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hsum, mul_zero]
  have h_step_44887 : ∀ q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ), ∀ k,
      aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (aux_sym_5201 τ (q (h_step_42040 p))) p.1.2) (h_step_51938 k) =
        0 := by
    intro q
    have hq := fun b => hτ.2 M (q b) hM
    simp only [ringHomComplexDef_4] at hq
    choose y κ h_step_2287 using hq
    have hκ : ∀ b, κ b ≠ 0 := fun b hb => aux_sym_8036 (aux_sym_5201 τ (q b)) (by rw [h_step_2287 b, hb, zero_smul])
    let α : Fin n → aux_sym_7787 := fun k => aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => y (h_step_42040 p) p.1.2) (h_step_51938 k)
    have aux_sym_3318 : ∀ k, aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} =>
        aux_sym_3667 M τ (aux_sym_5201 τ (q (h_step_42040 p))) p.1.2) (h_step_51938 k) = (∏ b, κ b ^ D') * algebraMap aux_sym_7787 ℂ (α k) := fun k => by
      have e : (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (aux_sym_5201 τ (q (h_step_42040 p))) p.1.2) =
          fun p => κ (h_step_42040 p) * (algebraMap aux_sym_7787 ℂ ∘ fun p => y (h_step_42040 p) p.1.2) p := by
        funext p
        rw [h_step_2287]
        rfl
      rw [e, (hA k).2.1 κ (algebraMap aux_sym_7787 ℂ ∘ fun p => y (h_step_42040 p) p.1.2), aeval_algebraMap_apply]
    have h_step_1239 : ∀ aux_sym_6643 : Fin g → ℂ,
        ∑ k, algebraMap aux_sym_7787 ℂ (α k) * aeval (fun c => aux_sym_3667 M τ aux_sym_6643 c) (aux_sym_3475 k) = 0 := by
      intro aux_sym_6643
      let w : J → Fin g → ℂ := fun b' => if h : b' = j then aux_sym_6643 else aux_sym_5201 τ (q ⟨b', h⟩)
      have := hG w
      rw [h_step_4985] at this
      have aux_sym_8790 : (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (w p.1.1) p.1.2) =
          fun p => aux_sym_3667 M τ (aux_sym_5201 τ (q (h_step_42040 p))) p.1.2 := funext fun p => by
        show aux_sym_3667 M τ (w p.1.1) p.1.2 = aux_sym_3667 M τ (aux_sym_5201 τ (q ⟨p.1.1, p.2⟩)) p.1.2
        rw [show w p.1.1 = aux_sym_5201 τ (q ⟨p.1.1, p.2⟩) from dif_neg p.2]
      have e2 : w j = aux_sym_6643 := by simp [w]
      simp only [aux_sym_8790, aux_sym_3318, e2, mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))
    let Q : MvPolynomial (aux_sym_10374 g M) aux_sym_7787 := ∑ k, α k • aux_sym_3475 k
    have h_step_24317 : Q ∈ mvpolyMatrixIdealDef_10 aux_sym_7787 (algebraMap aux_sym_7787 ℂ) τ M := (alg_hom_complex_iff_of_mvpoly_lem_2 Q).2 fun aux_sym_6643 => by
      simp only [Q, map_sum, map_smul]
      simp only [Algebra.smul_def]
      exact h_step_1239 aux_sym_6643
    have h_step_36084 : Q.IsHomogeneous D :=
      IsHomogeneous.sum _ _ _ fun k _ => by rw [smul_eq_C_mul]; exact (h_step_53092 k).C_mul _
    have hQx : aeval x Q = 0 := (hx.2.2 Q D h_step_36084).2 h_step_24317
    have hα : ∀ k, α k = 0 := by
      refine Fintype.linearIndependent_iff.1 hP α ?_
      simpa [Q, map_sum, map_smul, hPx] using hQx
    intro k
    rw [aux_sym_3318 k, hα k, map_zero, mul_zero]
  have aux_sym_3246 : ∀ k (v : {b : J // b ≠ j} → Fin g → ℂ),
      aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (v (h_step_42040 p)) p.1.2) (h_step_51938 k) = 0 := by
    intro k
    have hp : ∀ p : {p : J × aux_sym_10374 g M // p.1 ≠ j},
        Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => aux_sym_3667 M τ (v (h_step_42040 p)) p.1.2 := fun p => by
      have h1 : Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => v (h_step_42040 p) := differentiable_apply _
      exact (hd p.1.2).comp h1
    have hcont : Continuous fun v : {b : J // b ≠ j} → Fin g → ℂ =>
        aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (v (h_step_42040 p)) p.1.2) (h_step_51938 k) :=
      (complex_deriv_of_mvpoly_lem (X := {b : J // b ≠ j} → Fin g → ℂ)
        (fun p v => aux_sym_3667 M τ (v (h_step_42040 p)) p.1.2) hp (h_step_51938 k)).continuous
    have hD : DenseRange fun q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ) => fun b => aux_sym_5201 τ (q b) :=
      DenseRange.piMap fun _ => h_step_39047
    intro v
    exact congrFun (hD.equalizer hcont continuous_const (funext fun q => h_step_44887 q k)) v
  have := (aux_sym_3246 i fun b => z b.1 :
    aeval (fun p : {p : J × aux_sym_10374 g M // p.1 ≠ j} => aux_sym_3667 M τ (z p.1.1) p.1.2) (h_step_51938 i) = 0)
  rw [h_step_15700 i] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b.1))

theorem aux_lem_282 (hx : intermediateFieldMvpolyMatrixDef τ hM x) (hτ : AuxNs1904 τ)
    (aux_sym_8036 : ∀ w, aux_sym_3667 M τ w ≠ 0) (h_step_39047 : DenseRange (aux_sym_5201 τ))
    (hd : ∀ c : aux_sym_10374 g M, Differentiable ℂ fun w => aux_sym_3667 M τ w c)
    [Fintype J] [DecidableEq J] (hz : AuxNs4328 M τ z)
    (h0 : ∀ j, aux_sym_3667 M τ (z j) (aux_sym_5276 hM) ≠ 0) (ev : J → E →ₐ[aux_sym_7787] ℂ)
    (aux_sym_398 : ∀ j (P : MvPolynomial (aux_sym_10374 g M) aux_sym_7787), ev j (aeval x P) = aeval (auxDef_13540 hM τ (z j)) P) :
    AuxNs348 (E := fun _ : J => E) ev := by
  intro j n a ha
  set Φ : MvPolynomial {p : J × aux_sym_10374 g M // p.1 ≠ j} aux_sym_7787 →ₐ[aux_sym_7787] ℂ :=
    aeval fun p => auxDef_13540 hM τ (z p.1.1) p.1.2 with hΦ
  have hK : IntermediateField.adjoin aux_sym_7787 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) ≤
      IntermediateField.adjoin aux_sym_7787 (Set.range Φ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ hu
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨j', hj', y, rfl⟩ := hu
    obtain ⟨P, Q, rfl⟩ := aux_lem_25788 x hx.1 y
    rw [map_div₀, aux_sym_398, aux_sym_398]
    refine div_mem (IntermediateField.subset_adjoin _ _
      ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × aux_sym_10374 g M // p.1 ≠ j})) P, ?_⟩)
      (IntermediateField.subset_adjoin _ _
        ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × aux_sym_10374 g M // p.1 ≠ j})) Q, ?_⟩) <;>
      rw [hΦ, aeval_rename] <;> rfl
  rw [Fintype.linearIndependent_iff]
  intro cf hcf
  have hrep : ∀ k, ∃ A B, (cf k : ℂ) = Φ A / Φ B ∧ Φ B ≠ 0 := fun k => by
    obtain ⟨A, B, h⟩ := eq_of_intermediate_field_mvpoly_lem_3 Φ (hK (cf k).2)
    by_cases hB : Φ B = 0
    · exact ⟨0, 1, by rw [h, hB, div_zero, map_zero, zero_div], by rw [map_one]; exact one_ne_zero⟩
    · exact ⟨A, B, h, hB⟩
  choose A B hAB hB0 using hrep
  have h_step_1653 : ∀ k, ∃ P Q : MvPolynomial (aux_sym_10374 g M) aux_sym_7787,
      a k = aeval x P / aeval x Q ∧ aeval x Q ≠ 0 := fun k => by
    obtain ⟨P, Q, h⟩ := aux_lem_25788 x hx.1 (a k)
    refine ⟨P, Q, h, fun hQ => ha.ne_zero k ?_⟩
    rw [h, hQ, div_zero]
  choose P Q hPQ h_step_17208 using h_step_1653
  set d : E := ∏ l, aeval x (Q l) with h_step_42880
  set h_step_10505 : ℂ := ∏ l, Φ (B l) with h_step_24057
  have aux_sym_6653 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => h_step_17208 l
  have h_step_14363 : h_step_10505 ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  let P' : Fin n → MvPolynomial (aux_sym_10374 g M) aux_sym_7787 := fun k => P k * ∏ l ∈ Finset.univ.erase k, Q l
  let A' : Fin n → MvPolynomial {p : J × aux_sym_10374 g M // p.1 ≠ j} aux_sym_7787 :=
    fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  have hP' : ∀ k, aeval x (P' k) = a k * d := fun k => by
    simp only [P', map_mul, map_prod, hPQ k, h_step_42880]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval x (Q l)) (Finset.mem_univ k)]
    field_simp [h_step_17208 k]
  have hA' : ∀ k, Φ (A' k) = cf k * h_step_10505 := fun k => by
    simp only [A', map_mul, map_prod, hAB k, h_step_24057]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => Φ (B l)) (Finset.mem_univ k)]
    field_simp [hB0 k]
  have aux_sym_8385 : LinearIndependent aux_sym_7787 fun k => aeval x (P' k) := by
    rw [Fintype.linearIndependent_iff] at ha ⊢
    intro c hc
    apply ha c
    simp only [hP', ← smul_mul_assoc, ← Finset.sum_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right aux_sym_6653
  have h2 : ∑ k, (cf k : ℂ) * ev j (a k) = 0 := by
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul] using hcf
  have hsum : ∑ k, Φ (A' k) * aeval (auxDef_13540 hM τ (z j)) (P' k) = 0 := by
    have h1 : ∀ k, aeval (auxDef_13540 hM τ (z j)) (P' k) = ev j (a k) * ev j d := fun k => by
      rw [← aux_sym_398, hP', map_mul]
    simp only [hA', h1]
    calc ∑ k, (cf k : ℂ) * h_step_10505 * (ev j (a k) * ev j d)
        = (h_step_10505 * ev j d) * ∑ k, (cf k : ℂ) * ev j (a k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  intro k
  have := aeval_eq_zero_of_mvpoly_lin_indep_lem hx hτ aux_sym_8036 h_step_39047 hd hz h0 j A' P' aux_sym_8385 hsum k
  rw [← hΦ, hA' k] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_right h_step_14363)

end AuxNs4317

open AuxNs4317 in
public theorem aux_sym_10241 : auxDef_946 := by
  intro h_step_13802 _ g M hM τ hEven hτ E _ _ x hx
  obtain ⟨aux_sym_8036, -, -, h_step_39047, -, hdc⟩ := h_step_13802 g M hM τ hEven hτ
  refine ⟨of_intermediate_field_lem_32 x hx.1, fun J _ => ?_⟩
  classical
  filter_upwards [complex_eventually_of_matrix_lem (J := J) τ fun c => (hdc c).1] with z hz
  have h0 : ∀ j, aux_sym_3667 M τ (z j) (aux_sym_5276 hM) ≠ 0 := fun j => hz.ne_zero_of_matrix_complex_lem_12 (hdc _).2 j
  choose ev aux_sym_398 using fun j => alg_hom_lem_17 hx hz h0 j
  exact ⟨ev, fun j => of_mvpoly_alg_hom_lem_24 hx (h0 j) (aux_sym_398 j),
    aux_lem_282 hx hτ aux_sym_8036 h_step_39047 (fun c => (hdc c).1) hz h0 ev aux_sym_398⟩

end aux_sym_5167.aux_sym_6953.Dual
