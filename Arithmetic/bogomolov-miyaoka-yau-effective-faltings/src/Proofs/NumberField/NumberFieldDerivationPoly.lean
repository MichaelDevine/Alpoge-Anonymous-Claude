module
public import Proofs.NumberField.NumberFieldPolyRingHom6
public import Proofs.NumberField.NumberFieldMatrixFinrankEq23
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEq24
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff14
public import Proofs.Derivation.DerivationPolyRingHomEq
public import Proofs.Matrix.MatrixDetFinrankEq11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157 Polynomial AuxNs4718
open scoped Polynomial.Bivariate

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
  {x y : ∀ o, K o} {G : (AuxNs2579 F H)[X][Y]}

private def polyCoeffSumDef_5 {R : Type*} [CommRing R] (G : R[X]) (n : ℕ) : R[X] :=
  X ^ n + ∑ j : Fin n, C (G.coeff j) * X ^ (j : ℕ)

private theorem poly_lem_83 {R : Type*} [CommRing R] (G : R[X]) (n : ℕ) : (polyCoeffSumDef_5 G n).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

private theorem poly_eq_of_ring_hom_lem_3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : R[X])
    (hG : (G.map f).Monic) : (polyCoeffSumDef_5 G (G.map f).natDegree).map f = G.map f := by
  conv_rhs => rw [hG.as_sum]
  simp [polyCoeffSumDef_5, Polynomial.map_sum, Finset.sum_range]

private theorem aux_lem_2581 {R : Type*} [CommRing R] {α : Type*} [Fintype α] (P : α → R[X][Y]) :
    ∃ B : ℕ, ∀ p j i, ((P p).coeff j).coeff i ≠ 0 → j < B ∧ i < B := by
  classical
  refine ⟨∑ p, ((P p).natDegree + ∑ j ∈ (P p).support, ((P p).coeff j).natDegree + 1), fun p j i h => ?_⟩
  have hj : j ∈ (P p).support := mem_support_iff.2 fun h0 => h (by simp [h0])
  have h1 := le_natDegree_of_ne_zero (mem_support_iff.1 hj)
  have h2 := le_natDegree_of_ne_zero h
  have h3 := Finset.single_le_sum (f := fun j => ((P p).coeff j).natDegree) (fun _ _ => Nat.zero_le _) hj
  have h4 := Finset.single_le_sum
    (f := fun p => (P p).natDegree + ∑ j ∈ (P p).support, ((P p).coeff j).natDegree + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  constructor <;> omega

private theorem coeff_sum_eq_of_poly_lem_15 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (x y : A) {D : ℕ}
    {q : R[X][Y]} (hq : AuxNs5989 D q) :
    aevalAeval x y q = ∑ p : Fin (D + 1) × Fin (D + 1), (q.coeff p.2).coeff p.1 • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hi : ∀ j, (q.coeff j).natDegree < D + 1 := fun j => by
    by_cases h : q.coeff j = 0
    · simp [h]
    · have := hq _ j (leadingCoeff_ne_zero.2 h)
      omega
  have hj : q.natDegree < D + 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    · have := hq _ _ (leadingCoeff_ne_zero.2 (leadingCoeff_ne_zero.2 h0))
      omega
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hj]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
  simp_rw [aeval_eq_sum_range' (hi _), Finset.sum_mul, smul_mul_assoc]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_range]

private theorem alg_hom_eq_lem_179 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x y : A)
    (i j : ℕ) (a : R) : aevalAeval x y (monomial j (monomial i a)) = algebraMap R A a * x ^ i * y ^ j := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_monomial]

namespace AuxNs1696

variable (hG : ∀ o, AuxNs2547 (x o) (y o) (G.map (mapRingHom (AuxNs2579.aux_sym_42 o))))
include hG

theorem matrix_lem_41 {ι : Type} [Fintype ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ AuxNs1696 F H x y) :
    ∃ (n : ℕ) (M : Matrix (Fin n) ι (AuxNs2579 F H)), ∀ o (c : ι → F o),
      ∑ i, c i • u i o = 0 ↔ (M.map (AuxNs2579.aux_sym_42 o)).mulVec c = 0 := by
  classical
  obtain ⟨P, Q, hPQ⟩ := aux_lem_13370 u hu
  let k : Ω → Fin (G.natDegree + 1) := fun o =>
    ⟨(G.map (mapRingHom (AuxNs2579.aux_sym_42 o))).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩
  let R : ι × Fin (G.natDegree + 1) → (AuxNs2579 F H)[X][Y] := fun p => P p.1 %ₘ polyCoeffSumDef_5 G p.2
  obtain ⟨B, hB⟩ := aux_lem_2581 R
  let ind : Fin (G.natDegree + 1) → AuxNs2579 F H := fun m =>
    ⟨fun o => if k o = m then 1 else 0, AuxNs2579.aux_mem_lem_2311 (fun _ : Unit => 1) fun o => by
      by_cases h : k o = m <;> simp [h]⟩
  let e := Fintype.equivFin (Fin (G.natDegree + 1) × Fin B × Fin B)
  refine ⟨_, Matrix.of fun r i => ind (e.symm r).1 * ((R (i, (e.symm r).1)).coeff (e.symm r).2.1).coeff (e.symm r).2.2,
    fun o c => ?_⟩
  set φ := mapRingHom (AuxNs2579.aux_sym_42 (F := F) (H := H) o)
  have h_step_16576 := (hG o).monic
  have hR : ∀ i, (R (i, k o)).map φ = (P i).map φ %ₘ G.map φ := fun i => by
    rw [← poly_eq_of_ring_hom_lem_3 φ G h_step_16576]
    exact map_modByMonic φ (poly_lem_83 G _)
  have aux_sym_398 : ∀ i, u i o * ringHomAlgHomDef_58 x y o Q = aevalAeval (x o) (y o) ((R (i, k o)).map φ) := fun i => by
    rw [(hPQ o).2 i, aux_eq_lem_9822, hR i]
    conv_lhs => rw [← modByMonic_add_div ((P i).map φ) (G.map φ)]
    rw [map_add, map_mul, (hG o).aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ i, c i • (R (i, k o)).map φ
  have hS : (∑ i, c i • u i o) * ringHomAlgHomDef_58 x y o Q = aevalAeval (x o) (y o) S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, aux_sym_398, map_sum, map_smul]
  have aux_sym_8921 : S.degree < (G.map φ).natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [hR i, ← degree_eq_natDegree h_step_16576.ne_zero]
    exact degree_modByMonic_lt _ h_step_16576
  have h1 : ∑ i, c i • u i o = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact (hG o).eq_zero_of_poly_lem_7 aux_sym_8921 (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ i, c i • u i o) * ringHomAlgHomDef_58 x y o Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right (hPQ o).1
  have hc : ∀ j a, (S.coeff j).coeff a = ∑ i, c i * (((R (i, k o)).coeff j).coeff a).1 o := fun j a => by
    simp [S, finsetSum_coeff, coeff_map, φ]
  have h2 : S = 0 ↔ ∀ j a, ∑ i, c i * (((R (i, k o)).coeff j).coeff a).1 o = 0 := by
    constructor
    · intro h0 j a
      rw [← hc, h0]
      simp
    · intro h0
      ext j a
      rw [hc, h0]
      simp
  rw [h1, h2, funext_iff]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, AuxNs2579.aux_eq_lem_5229,
    Pi.zero_apply, Subring.coe_mul, Pi.mul_apply]
  constructor
  · intro h r
    generalize e.symm r = t
    obtain ⟨m, j, a⟩ := t
    by_cases hm : k o = m
    · subst hm
      simpa [ind, mul_comm] using h j a
    · simp [ind, hm]
  · intro h j a
    by_cases h_step_6138 : j < B ∧ a < B
    · simpa [ind, mul_comm] using h (e ⟨k o, ⟨j, h_step_6138.1⟩, ⟨a, h_step_6138.2⟩⟩)
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [show ((R (i, k o)).coeff j).coeff a = 0 from by_contra fun aux_sym_8036 => h_step_6138 (hB _ _ _ aux_sym_8036)]
      simp

theorem sum_lem_116 {ι : Type} [Fintype ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ AuxNs1696 F H x y)
    {w : ∀ o, K o} (hw : w ∈ AuxNs1696 F H x y)
    (h : ∀ o, w o ∈ Submodule.span (F o) (Set.range fun i => u i o)) :
    ∃ c : ι → AuxNs2579 F H, ∀ o, w o = ∑ i, (c i).1 o • u i o := by
  classical
  obtain ⟨n, M, hM⟩ := matrix_lem_41 hG (Option.elim' w u) fun i => by cases i <;> simp [hw, hu]
  have hrel : ∀ o (c : ι → F o), w o = ∑ i, c i • u i o ↔
      ((M.submatrix id some).map (AuxNs2579.aux_sym_42 o)).mulVec c = fun r => (M r none).1 o := fun o c => by
    have := hM o (Option.elim' (-1) c)
    simp only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, neg_one_smul] at this
    rw [neg_add_eq_zero] at this
    rw [this, funext_iff, funext_iff]
    refine forall_congr' fun r => ?_
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Option.elim'_none, Option.elim'_some, AuxNs2579.aux_eq_lem_5229, Pi.zero_apply, mul_neg, mul_one]
    rw [neg_add_eq_zero, eq_comm]
  obtain ⟨c, hc⟩ := AuxNs2579.aux_eq_lem_12345 (M.submatrix id some) (fun r => M r none) fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (F o)).1 (h o)
    exact ⟨c, (hrel o c).1 hc.symm⟩
  refine ⟨c, fun o => (hrel o _).2 ?_⟩
  funext r
  have := congrArg (fun v => AuxNs2579.aux_sym_42 o (v r)) hc
  simpa [RingHom.map_mulVec, Function.comp_def] using this

theorem submodule_sum_iff_lem_3 {ι κ : Type} [Fintype ι] [Finite κ] (u : κ → ι → ∀ o, K o)
    (hu : ∀ j i, u j i ∈ AuxNs1696 F H x y) :
    ∃ z : ι → ι → AuxNs2579 F H, ∀ o (c : ι → F o), (∀ j, ∑ i, c i • u j i o = 0) ↔
      c ∈ Submodule.span (F o) (Set.range fun a i => (z a i).1 o) := by
  obtain ⟨_⟩ := nonempty_fintype κ
  choose n M hM using fun j => matrix_lem_41 hG (u j) (hu j)
  obtain ⟨z, hz⟩ := AuxNs2579.submodule_linear_map_eq_of_matrix_lem (Matrix.of fun (p : Σ j, Fin (n j)) i => M p.1 p.2 i)
  refine ⟨z, fun o c => ?_⟩
  rw [hz o, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  simp only [hM]
  exact ⟨fun h => funext fun p => congr_fun (h p.1) p.2, fun h j => funext fun r => congr_fun h ⟨j, r⟩⟩

omit hG in
theorem aux_lem_44 {ι : Type} [Finite ι] (u : ι → ∀ o, K o) (hu : ∀ i, u i ∈ AuxNs1696 F H x y) {r : ℕ}
    (hr : ∀ o, Module.finrank (F o) (Submodule.span (F o) (Set.range fun i => u i o)) = r) :
    ∃ b : Fin r → ∀ o, K o, (∀ a, b a ∈ AuxNs1696 F H x y) ∧ ∀ o,
      LinearIndependent (F o) (fun a => b a o) ∧
        Submodule.span (F o) (Set.range fun a => b a o) = Submodule.span (F o) (Set.range fun i => u i o) := by
  choose J aux_sym_5952 using fun o => submodule_lin_indep_eq_of_finrank_lem (k := F o) (fun i => u i o) (hr o)
  exact ⟨fun a o => u (J o a) o, fun a => aux_lem_25495 u hu fun o => J o a, aux_sym_5952⟩

theorem aux_lt_lem_325 {u v w : ∀ o, K o} (hu : u ∈ AuxNs1696 F H x y)
    (aux_sym_6589 : v ∈ AuxNs1696 F H x y) (hw : w ∈ AuxNs1696 F H x y) {n D : ℕ}
    (h : ∀ o, ∃ q : (F o)[X][Y], q.degree < n ∧ AuxNs5989 D q ∧ w o = aevalAeval (u o) (v o) q) :
    ∃ q : (AuxNs2579 F H)[X][Y], q.degree < n ∧ AuxNs5989 D q ∧ ∀ o, w o = ringHomAlgHomDef_58 u v o q := by
  classical
  let cond : Fin (D + 1) × Fin (D + 1) → Prop := fun p => (p.1 : ℕ) + p.2 ≤ D ∧ (p.2 : ℕ) < n
  let m : Fin (D + 1) × Fin (D + 1) → ∀ o, K o := fun p o =>
    if cond p then u o ^ (p.1 : ℕ) * v o ^ (p.2 : ℕ) else 0
  have hm : ∀ p, m p ∈ AuxNs1696 F H x y := fun p => by
    by_cases hp : cond p
    · simp only [m, hp, ite_true]
      exact mul_mem (pow_mem hu _) (pow_mem aux_sym_6589 _)
    · simp only [m, hp, ite_false]
      exact zero_mem _
  obtain ⟨c, hc⟩ := sum_lem_116 hG m hm hw fun o => by
    obtain ⟨q, h_step_8192, h_step_45902, hq⟩ := h o
    rw [hq, coeff_sum_eq_of_poly_lem_15 _ _ h_step_45902]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hp : cond p
    · have hmem : (fun p => m p o) p ∈ Submodule.span (F o) (Set.range fun p => m p o) :=
        Submodule.subset_span ⟨p, rfl⟩
      simp only [m, hp, ite_true] at hmem
      exact Submodule.smul_mem _ _ hmem
    · have h0 : (q.coeff p.2).coeff p.1 = 0 := by
        by_contra aux_sym_8036
        refine hp ⟨h_step_45902 _ _ aux_sym_8036, ?_⟩
        by_contra hlt
        exact aux_sym_8036 (by rw [coeff_eq_zero_of_degree_lt (h_step_8192.trans_le (by exact_mod_cast not_lt.1 hlt))]; simp)
      simp [h0]
  let g : Fin (D + 1) × Fin (D + 1) → AuxNs2579 F H := fun p => if cond p then c p else 0
  refine ⟨∑ p, monomial (p.2 : ℕ) (monomial (p.1 : ℕ) (g p)), ?_, ?_, fun o => ?_⟩
  · rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [coeff_monomial]
    split_ifs with hpj
    · have hp : ¬ cond p := fun hp => by omega
      simp [g, hp]
    · rfl
  · intro i j aux_sym_8036
    rw [finsetSum_coeff, finsetSum_coeff] at aux_sym_8036
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
    rw [coeff_monomial] at hp
    split_ifs at hp with h1
    · rw [coeff_monomial] at hp
      split_ifs at hp with h2
      · have hcp : cond p := by
          by_contra hcp
          exact hp (by simp [g, hcp])
        omega
      · exact absurd rfl hp
    · simp at hp
  · rw [hc o, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [aux_eq_lem_9822, Polynomial.map_monomial, coe_mapRingHom, Polynomial.map_monomial,
      alg_hom_eq_lem_179]
    by_cases hp : cond p <;> simp [m, g, hp, Algebra.smul_def, mul_assoc]

theorem mem_of_derivation_lem_54 (d : ∀ o, Derivation (F o) (K o) (K o)) {w : ∀ o, K o}
    (hw : w ∈ AuxNs1696 F H x y) : (fun o => d o (w o) / d o (x o)) ∈ AuxNs1696 F H x y := by
  classical
  have h_step_266 : (fun o => d o (x o) / d o (x o)) ∈ AuxNs1696 F H x y := by
    have h := aux_lem_25495 (F := F) (H := H) (x := x) (y := y) (fun b : Bool => if b then (1 : ∀ o, K o) else 0)
      (fun b => by cases b <;> simp [one_mem, zero_mem]) (fun o => decide (d o (x o) ≠ 0))
    convert h using 1
    funext o
    by_cases h0 : d o (x o) = 0 <;> simp [h0]
  have h_step_52789 : ∀ o, ringHomAlgHomDef_58 x y o (derivative G) ≠ 0 := fun o h0 => by
    have h_step_16576 := (hG o).monic
    rw [aux_eq_lem_9822, ← derivative_map] at h0
    have hd := (hG o).eq_zero_of_poly_lem_7 (by
      rw [← degree_eq_natDegree h_step_16576.ne_zero]
      exact degree_derivative_lt h_step_16576.ne_zero) h0
    exact (hG o).poly_lt_lem.ne' (derivative_eq_zero.1 hd)
  have hY : (fun o => d o (y o) / d o (x o)) ∈ AuxNs1696 F H x y := by
    have hm := mul_mem (neg_mem (aux_lem_535 (aux_lem_80 (x := x) (y := y) (aux_decl_624 G))
      (aux_lem_80 (x := x) (y := y) (derivative G)))) h_step_266
    convert hm using 1
    funext o
    have hc := eq_of_derivation_poly_lem_4 (d o) (x o) (y o) (G.map (mapRingHom (AuxNs2579.aux_sym_42 o)))
    rw [(hG o).aeval_eq_zero, map_zero, eq_of_poly_ring_hom_lem_60, derivative_map, ← aux_eq_lem_9822,
      ← aux_eq_lem_9822] at hc
    have h2 : ringHomAlgHomDef_58 x y o (derivative G) * (ringHomAlgHomDef_58 x y o (aux_decl_624 G) / ringHomAlgHomDef_58 x y o (derivative G)) =
        ringHomAlgHomDef_58 x y o (aux_decl_624 G) := mul_div_cancel₀ _ (h_step_52789 o)
    have hdy : d o (y o) = -(ringHomAlgHomDef_58 x y o (aux_decl_624 G) / ringHomAlgHomDef_58 x y o (derivative G)) * d o (x o) := by
      apply mul_left_cancel₀ (h_step_52789 o)
      linear_combination (-1 : K o) * hc + d o (x o) * h2
    simp only [Pi.mul_apply, Pi.neg_apply, hdy]
    ring
  have aux_sym_1264 : ∀ P Q : (AuxNs2579 F H)[X][Y],
      (fun o => d o (ringHomAlgHomDef_58 x y o P) / d o (x o)) ∈ AuxNs1696 F H x y →
      (fun o => d o (ringHomAlgHomDef_58 x y o Q) / d o (x o)) ∈ AuxNs1696 F H x y →
      (fun o => d o (ringHomAlgHomDef_58 x y o (P + Q)) / d o (x o)) ∈ AuxNs1696 F H x y := fun P Q hP hQ => by
    convert add_mem hP hQ using 1
    funext o
    simp only [map_add, add_div, Pi.add_apply]
  have hmul : ∀ P Q : (AuxNs2579 F H)[X][Y],
      (fun o => d o (ringHomAlgHomDef_58 x y o P) / d o (x o)) ∈ AuxNs1696 F H x y →
      (fun o => d o (ringHomAlgHomDef_58 x y o Q) / d o (x o)) ∈ AuxNs1696 F H x y →
      (fun o => d o (ringHomAlgHomDef_58 x y o (P * Q)) / d o (x o)) ∈ AuxNs1696 F H x y := fun P Q hP hQ => by
    convert add_mem (mul_mem (aux_lem_80 (x := x) (y := y) P) hQ) (mul_mem (aux_lem_80 (x := x) (y := y) Q) hP) using 1
    funext o
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
    ring
  have hC : ∀ a : (AuxNs2579 F H)[X],
      (fun o => d o (ringHomAlgHomDef_58 x y o (C a)) / d o (x o)) ∈ AuxNs1696 F H x y := fun a => by
    induction a using Polynomial.induction_on with
    | C c =>
      convert zero_mem (AuxNs1696 F H x y) using 1
      funext o
      simp
    | add p q hp hq => rw [C_add]; exact aux_sym_1264 _ _ hp hq
    | monomial n c h =>
      rw [pow_succ, ← mul_assoc, C_mul]
      exact hmul _ _ h (by simpa only [aux_eq_lem_5027] using h_step_266)
  have key : ∀ P : (AuxNs2579 F H)[X][Y],
      (fun o => d o (ringHomAlgHomDef_58 x y o P) / d o (x o)) ∈ AuxNs1696 F H x y := fun P => by
    induction P using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact aux_sym_1264 _ _ hp hq
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc]
      exact hmul _ _ h (by simpa only [aux_eq_lem_13576] using hY)
  obtain ⟨P, Q, h⟩ := id hw
  convert aux_lem_535 (sub_mem (key P) (mul_mem hw (key Q))) (aux_lem_80 (x := x) (y := y) Q) using 1
  funext o
  have h1 : d o (w o) * ringHomAlgHomDef_58 x y o Q + w o * d o (ringHomAlgHomDef_58 x y o Q) = d o (ringHomAlgHomDef_58 x y o P) := by
    rw [← (h o).2, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [← h1, eq_div_iff (h o).1]
  ring

end AuxNs1696

end aux_sym_5167.aux_sym_3096
