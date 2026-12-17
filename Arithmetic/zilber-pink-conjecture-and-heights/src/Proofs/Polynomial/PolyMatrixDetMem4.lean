module
public import Proofs.Measure.MeasureMvpolyPoly20
public import Proofs.Matrix.MatrixDetFinsetIff
public import Proofs.Polynomial.PolyMatrixDetLt5

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_10033
namespace AuxNs5490
open AuxStruct26.Sub aux_sym_3844
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_of_matrix_lem_29 (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (aux_sym_3244 fun _ : ι => S).1) :
    aux_sym_47 M.W t x ∈ (aux_sym_3244 fun _ : κ => S).1 := by
  refine (aux_iff_lem_857 _ _).2 fun j => ?_
  rw [show (fun _ : Unit => aux_sym_47 M.W t x j) = ∑ i, t j i • fun _ : Unit => x i by
    funext; simp [aux_sym_9294, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((aux_iff_lem_857 _ _).1 hx i)

theorem mem_of_matrix_det_lem_4 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : aux_sym_47 M.W t x ∈ (aux_sym_3244 fun _ : ι => S).1) : x ∈ (aux_sym_3244 fun _ : ι => S).1 := by
  have h := mem_of_matrix_lem_29 t⁻¹ hx
  rwa [aux_sym_2966, Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht), aux_sym_324] at h

theorem le_of_matrix_lem_64 (t : Matrix κ ι K) (A : M.Sub ι) : aux_sym_6360 (M := M) (A.map t) ≤ aux_sym_6360 A := by
  linarith [eq_of_matrix_lem_354 t A, aux_le_lem_9167 (A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥)]

theorem le_of_matrix_lem_114 (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    aux_sym_6360 A ≤ aux_sym_6360 (M := M) (A ⊓ Z.aux_sym_254 t) + aux_sym_6360 B := by
  have h₂ := eq_of_matrix_lem_354 t (A ⊓ Z.aux_sym_254 t)
  rw [AuxStruct26.Sub.eq_of_matrix_lem_378, inf_assoc, inf_eq_right.2 (AuxStruct26.Sub.aux_lem_427 t bot_le)] at h₂
  linarith [eq_of_matrix_lem_354 t A, aux_eq_lem_14465 (A.map t) Z, aux_eq_lem_14465 B Z, aux_le_lem_9167 (B ⊓ Z),
    aux_le_lem_1915 (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

theorem le_of_matrix_det_lem_4 {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : AuxNs231.aux_sym_140 g A e ≤ AuxNs231.aux_sym_140 g' A e := by
  have hl : polyMatrixDef_9 g 0 = C c * polyMatrixDef_9 g' 0 := by
    simp only [polyMatrixDef_9, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := AuxNs231.le_of_poly_matrix_lem_2 g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir => hA hir) fun i hi => ⟨C c ^ i * polyMatrixDef_9 g 1 ^ (e - 1 - i), AuxNs231.lt_of_poly_lem_9 ?_, ?_⟩
  · rwa [AuxNs231.poly_linear_map_eq_lem, AuxStruct26.Sub.aux_lem_78] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact AuxNs231.poly_le_of_matrix_lem_3 g 1 _
  · rw [LinearMap.id_apply, AuxNs231.aux_decl_33, hl, mul_pow, id]; ring

theorem sum_le_lem_203 {a : AuxStruct302 M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).aux_sym_254 (auxDef_4167 p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    aux_sym_6360 (a e) ≤ ∑ r ∈ Finset.range e, aux_sym_6360 (M := M) ((a (r + 1)).map (aux_sym_8762 p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, aux_eq_zero_lem_1398]
  | succ e ih =>
    have hk : a (e + 1) ⊓ aux_sym_254 (aux_sym_8762 p (e + 1)) ⊥ =
        (aux_sym_254 (auxDef_4167 p.2 (-p.1) e) (a (e + 1))).map (auxDef_4167 p.2 (-p.1) e) := by
      rw [aux_eq_lem_10214 hp, inf_comm, ← AuxStruct26.Sub.eq_of_matrix_lem_378, top_inf_eq]
    have h₁ := eq_of_matrix_lem_354 (aux_sym_8762 p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [le_of_matrix_lem_64 (auxDef_4167 p.2 (-p.1) e) (aux_sym_254 (auxDef_4167 p.2 (-p.1) e) (a (e + 1))),
      aux_le_lem_1915 (h e)]

theorem eq_of_poly_lem_177 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    aux_sym_8762 (s, 1) e' * polyMatrixCoeffDef_3 q e e' = q.eval s • aux_sym_8762 (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, aux_sym_8762, polyMatrixCoeffDef_3, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : AuxStruct29 M k)

def polyProdDef_6 (i : ℕ) : K[X] := ∏ v, polyMatrixDef_9 (D.g v) 0 ^ i

theorem poly_card_le_of_finset_lem (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, polyMatrixDef_9 (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ => AuxNs231.poly_le_of_matrix_lem_3 (D.g v) 0 i

theorem poly_le_lem_129 (i : ℕ) : (polyProdDef_6 D i).natDegree ≤ k * i := by
  simpa [polyProdDef_6] using poly_card_le_of_finset_lem D Finset.univ i

def aux_sym_8248 (S : M.Sub Unit) (i : ℕ) : AuxStruct302 M := fun e =>
  (D.aux_decl_973 (k * i + e) ⊓ aux_sym_3244 fun _ => S).aux_sym_254 (polyMatrixCoeffDef_3 (polyProdDef_6 D i) e (k * i + e))

theorem aux_mem_lem_1692 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (aux_sym_3244 fun _ => S).1)
    (hx : ∀ v, x ∈ (AuxNs231.aux_sym_140 (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (aux_sym_8248 D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, mem_of_matrix_lem_29 _ hS⟩
  rw [AuxStruct29.aux_decl_973, ← Finset.inf_univ_eq_iInf, AuxStruct26.Sub.eq_of_finset_lem_127, Finset.inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := AuxNs231.le_of_poly_matrix_lem_2 (D.g v) (D.det v)
    (A := fun r => (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ => (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (polyProdDef_6 D i)) (e := e) (e' := k * i + e) (fun r => i + r)
    (fun r j hj => (D.z v).anti (by gcongr))
    fun r hr => ⟨(∏ w ∈ Finset.univ.erase v, polyMatrixDef_9 (D.g w) 0 ^ i) * polyMatrixDef_9 (D.g v) 1 ^ (e - 1 - r),
      AuxNs231.lt_of_poly_lem_9 ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (poly_card_le_of_finset_lem D _ i)
      (AuxNs231.poly_le_of_matrix_lem_3 (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, polyProdDef_6, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), AuxNs231.aux_decl_33,
      pow_add]; ring

private theorem eq_of_poly_lem_26 {u v : K[X]} {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') :
    polyMatrixCoeffDef_3 v e' e'' * polyMatrixCoeffDef_3 u e e' = polyMatrixCoeffDef_3 (v * u) e e'' := by
  rw [AuxNs231.linear_map_eq_of_poly_lem, AuxNs231.linear_map_eq_of_poly_lem, AuxNs231.linear_map_eq_of_poly_lem,
    AuxNs231.eq_of_poly_linear_map_lem_3 _ _ _ fun i hi => AuxNs231.lt_of_poly_lem le_rfl (AuxNs231.poly_lt_lem_14 hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem aux_lem_23348 : ∃ s : K, ∀ v, (polyMatrixDef_9 (D.g v) 0).eval s ≠ 0 := by
  have aux_sym_8036 : ∏ v, polyMatrixDef_9 (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ aux_sym_6589 => D.det v (by
    have h₀ := congrArg (coeff · 0) aux_sym_6589
    have h₁ := congrArg (coeff · 1) aux_sym_6589
    simp [polyMatrixDef_9] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact aux_sym_8036 (Polynomial.funext fun s => by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

theorem finset_sum_le_lem_81 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    aux_sym_6360 (aux_sym_8248 D S i e) ≤ ∑ r ∈ Finset.range e, aux_sym_6360 (M := M) (S ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := aux_lem_23348 D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (polyProdDef_6 D i).eval s ≠ 0 := by simp [polyProdDef_6, eval_prod, Finset.prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.aux_sym_10349 (-s, -1) := ⟨by simp,
    fun v aux_sym_6589 => hs v (by
      simp only [AuxStruct29.aux_sym_378] at aux_sym_6589
      simp [polyMatrixDef_9]
      linear_combination -aux_sym_6589)⟩
  have h_step_32556 : ∀ e, (aux_sym_8248 D S i (e + 1)).aux_sym_254 (auxDef_4167 1 (-s) e) ≤ aux_sym_8248 D S i e := fun e => by
    have hc : polyMatrixCoeffDef_3 (polyProdDef_6 D i) (e + 1) (k * i + e + 1) * auxDef_4167 1 (-s) e =
        auxDef_4167 1 (-s) (k * i + e) * polyMatrixCoeffDef_3 (polyProdDef_6 D i) e (k * i + e) := by
      rw [aux_sym_1805, aux_sym_1805,
        eq_of_poly_lem_26 _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        eq_of_poly_lem_26 _ (by linarith [poly_le_lem_129 D i]), mul_comm (polyProdDef_6 D i)]
    rw [aux_sym_8248, aux_sym_8248, ← add_assoc, AuxStruct26.Sub.aux_eq_lem_255, hc, ← AuxStruct26.Sub.aux_eq_lem_255, AuxStruct26.Sub.eq_of_matrix_lem_9,
      D.aux_eq_lem_15587 hoff,
      AuxStruct302.aux_lem_29467 S 1 (-s) (k * i + e) fun h => one_ne_zero (congrArg Prod.fst h)]
  refine (sum_le_lem_203 hq h_step_32556 e).trans (Finset.sum_le_sum fun r _ => ?_)
  set n := k * i + (r + 1) with hn
  set b : AuxNs4727 M := (D.aux_sym_7152 n).aux_decl_208 (AuxNs4727.const S)
  have aux_sym_1515 : (aux_sym_8248 D S i (r + 1)).map (aux_sym_8762 (s, 1) (r + 1)) ≤ b.aux_sym_347 (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e => (b.b e).map (aux_sym_8762 (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (aux_sym_47 M.W (aux_sym_8762 (s, 1) (r + 1)) f), ← aux_eq_lem_12521,
      ← eq_of_poly_lem_177 s (by linarith [poly_le_lem_129 D i] : r + 1 + _ ≤ n), ← aux_sym_2966]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.aux_le_lem_2179 le_rfl) : D.aux_decl_973 n ⊓ _ ≤ _) hf, rfl⟩
  have h_step_23817 : b.aux_sym_347 p ≤ S ⊓ (D.aux_sym_228.aux_sym_347 p).step (D.aux_sym_5734 - (k * i + r : ℕ)) := by
    have hidx : D.aux_sym_204 ((D.aux_sym_5734 : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [AuxStruct29.aux_sym_204, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.aux_eq_lem_9634, hidx, inf_comm]
    exact le_inf (AuxNs4727.aux_le_lem_53 (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_left) p)
      ((AuxNs4727.aux_le_lem_53 (AuxNs4727.aux_iff_lem_16.2 fun _ => inf_le_right) p).trans (AuxNs4727.aux_eq_lem_3140 S p).le)
  calc _ ≤ aux_sym_6360 (b.aux_sym_347 (s, 1)) := aux_le_lem_1915 aux_sym_1515
    _ = aux_sym_6360 (b.aux_sym_347 p) := by rw [AuxNs4727.aux_sym_5305 b hq, AuxNs4727.aux_sym_5305 b hp]
    _ ≤ _ := aux_le_lem_1915 h_step_23817

end AuxNs5490
end aux_sym_4249.aux_sym_10033
