import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
set_option autoImplicit false

namespace MatrixLinearNs2554.MatrixLinearNs540
end MatrixLinearNs2554.MatrixLinearNs540
namespace CoreArithmeticNs1970.MatrixLinearNs540
open MatrixLinearNs2554 MatrixLinearNs2554.MatrixLinearNs540
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs Matrix MatrixLinearNs2160 PolynomialRingsNs1172
open Fintype (card)
noncomputable section
attribute [local irreducible] PolynomialRingsNs1172.absDef_436
theorem abs_sum_le_lem_246 {n : ℕ} (u : Fin n → ArtinGaloisStruct462) : affineHeight (Fin.cons 1 u : Fin (n + 1) → ArtinGaloisStruct462) ≤ ∑ i, affineHeight ![1, u i] := by
  induction n with
  | zero => exact ((congrArg affineHeight (_root_.funext (Fin.cases rfl (·.elim0)) : (Fin.cons 1 u : Fin 1 → ArtinGaloisStruct462) = _)).trans (log_height_abs_eq_zero_lem_2 1)).le
  | succ n ih =>
    have := MatrixLinearNs70.log_height_abs_exists_lem_2 (fun p : Fin 2 × Fin (n + 1) => ![1, u 0] p.1 * (Fin.cons 1 (Fin.tail u) : Fin (n + 1) → ArtinGaloisStruct462) p.2)
      (Fin.cons (0, 0) (Fin.cons (1, 0) fun i : Fin n => (0, i.succ)) : Fin (n + 2) → _)
    rw [witt_subspace_eq_lem_3026 (fun e => one_ne_zero (congrFun e 0)) fun e => one_ne_zero (congrFun e 0)] at this
    rw [Fin.sum_univ_succ]
    exact ((congrArg affineHeight (_root_.funext (Fin.cases (one_mul _).symm (Fin.cases (mul_one _).symm fun _ =>
      (one_mul _).symm)))).trans_le this).trans (add_le_add_right (ih _) _)
theorem core_arithmetic_eq_lem_15176 {n : ℕ} {u v : Fin n → ArtinGaloisStruct462} (p : ∀ i, u i ≠ 0) (q : ∀ i, v i ≠ 0) :
    affineHeight (fun i => (u i)⁻¹ * v i) ≤ ∑ j, ∑ i, affineHeight ![v j * u i, u j * v i] := by
  cases n with
  | zero => exact ((congrArg affineHeight (Subsingleton.elim _ _)).trans (log_height_abs_eq_zero_lem_2 1)).le
  | succ n =>
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => witt_subspace_le_lem_930 _) (Finset.mem_univ 0))
    rw [← witt_subspace_eq_lem_554 _ (div_ne_zero (p 0) (q 0))]
    refine ((MatrixLinearNs70.log_height_abs_exists_lem_2 (Fin.cons 1 _ : Fin (n + 2) → ArtinGaloisStruct462) Fin.succ).trans (abs_sum_le_lem_246 _)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← witt_subspace_eq_lem_554 _ (mul_ne_zero (q 0) (p i))]
    have := p i
    have := q 0
    exact congrArg affineHeight (_root_.funext (Fin.forall_fin_two.2 ⟨mul_one _, by simp; field_simp⟩))
variable {M κ δ k g g' e r : ℕ} {D : PolynomialRingsNs2078 M κ δ} {H H' : ArtinGaloisNs1316 M ArtinGaloisStruct462} {Y : Set (MatrixLinearStruct196 M)}
theorem card_le_of_mvpoly_poly_lem_20 {m : Fin r → ArtinGaloisNs1316 M ArtinGaloisStruct462} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin r → ArtinGaloisStruct462, ∑ l, C (a l) * m l ∈ D.I → a = 0) :
    r ≤ (e + 1) ^ (M + 1) := by
  simpa using (Fintype.linearIndependent_iff.2 fun a z => congrFun (i a (by
    rw [MvPolynomial.ext (∑ l, C (a l) * m l) 0 fun α => ?_]
    · exact zero_mem _
    by_cases d : α.degree = e
    · simpa [coeff_sum] using congrFun z fun i => ⟨α i, Nat.lt_succ_of_le (d ▸ α.le_degree i)⟩
    · exact (IsHomogeneous.sum _ _ _ fun l _ => (h l).C_mul _).coeff_eq_zero d)) : LinearIndependent ArtinGaloisStruct462 fun l
      (μ : Fin (M + 1) → Fin (e + 1)) => (m l).coeff (Finsupp.equivFunOnFinite.symm fun i => μ i)).fintype_card_le_finrank
theorem matrix_linear_eq_lem_1968 (h : D.MatrixLinearNs2764 g H) (l : g ≤ g') : D.MatrixLinearNs2764 g' H := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem matrix_linear_eq_lem_13824 (h : D.MatrixLinearNs2764 g H) (h' : D.MatrixLinearNs2764 g' H') : D.MatrixLinearNs2764 (g + g') (H * H') :=
  let ⟨_, a, b⟩ := h.2; let ⟨_, c, d⟩ := h'.2
  ⟨fun m => (D.prime.mem_or_mem m).elim h.1 h'.1, _, add_le_add a c, b.mul d⟩
theorem prod_eq_lem_78 {ι : Type} [Fintype ι] {H : ι → ArtinGaloisNs1316 M ArtinGaloisStruct462} (h : ∀ i, D.MatrixLinearNs2764 g (H i)) : D.MatrixLinearNs2764 (card ι * g) (∏ i, H i) := by
  choose e a b using fun i => (h i).2
  have := D.prime
  exact ⟨fun m => let ⟨i, _, m⟩ := Ideal.IsPrime.prod_mem_iff.1 m; (h i).1 m, _, Finset.sum_le_card_nsmul _ _ _ fun i _ => a i,
    .prod _ _ _ fun i _ => b i⟩
theorem matrix_linear_eq_lem_3834 (h : D.MatrixLinearNs2764 g H) : D.MatrixLinearNs2764 (δ * g) (bind₁ D.F H) :=
  let ⟨_, a, b⟩ := h.2
  ⟨fun m => h.1 (TensorLiouvilleTellNs.matrix_linear_prop_of_mvpoly_poly_lem_2 D.prime D.hom D.artin_galois_eq_lem_1890 (by have := D.two; omega) D.maps D.nd m), _, Nat.mul_le_mul_left _ a, b.aeval _ D.artin_galois_eq_lem_1890⟩
theorem artin_galois_eventually_lem_124 (x : MatrixLinearStruct196 M) : eval x (bind₁ D.F H) = eval (matrix_linear_exists_lem_20 D.F x) H := aeval_bind₁ (R := ArtinGaloisStruct462) x D.F H
theorem matrixDef_10 {p : Fin r → ArtinGaloisNs1316 M ArtinGaloisStruct462} (h : ∀ l, (p l).IsHomogeneous e) (i : ∀ a : Fin r → ArtinGaloisStruct462, ∑ l, C (a l) * p l ∈ D.I → a = 0)
    (d : D.CoreArithmeticNs3878 k Y) (o : D.MatrixLinearNs2764 g H) (l : e + g ≤ k) :
    ∃ y : Fin r → MatrixLinearStruct196 M, (∀ i, y i ∈ Y ∧ eval (y i) H ≠ 0) ∧ (of fun i l => eval (y i) (p l)).det ≠ 0 := by
  obtain ⟨f, m, -, n⟩ := Submodule.exists_fun_fin_finrank_span_eq ArtinGaloisStruct462 ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0})
  have t : Submodule.span ArtinGaloisStruct462 ((fun x l => eval x (p l)) '' {x ∈ Y | eval x H ≠ 0}) = ⊤ := by_contra fun t => by
    obtain ⟨φ, z, u⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
    obtain ⟨x, a, b⟩ := d _ (matrix_linear_eq_lem_1968 (matrix_linear_eq_lem_13824 (g := e) ⟨fun q => z (LinearMap.pi_ext' fun l => LinearMap.ext_ring (congrFun
      (i (fun l => φ (Pi.single l 1)) q) l)), e, le_rfl, .sum _ _ _ fun l _ => (h l).C_mul _⟩ o) l)
    rw [map_mul, mul_ne_zero_iff] at b
    refine b.1 (Eq.trans ?_ ((congrArg φ (pi_eq_sum_univ' fun l => eval x (p l)).symm).trans (u (Submodule.subset_span ⟨x, ⟨a, b.2⟩, rfl⟩))))
    simp only [map_sum, map_mul, eval_C, map_smul, smul_eq_mul, mul_comm]
  have c := (congrArg (fun V : Submodule ArtinGaloisStruct462 _ => Module.finrank ArtinGaloisStruct462 V) t).trans ((finrank_top _ _).trans (Module.finrank_fin_fun _))
  choose y a b using fun i => m (Fin.cast c.symm i)
  exact ⟨y, a, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ((_root_.funext b).symm ▸
    n.comp _ (Fin.cast_injective c.symm) : LinearIndependent ArtinGaloisStruct462 fun i l => eval (y i) (p l)))).ne_zero⟩
variable (A : MatrixLinearNs42 D.I) {N : ℕ}
abbrev MatrixLinearNs2220 (N : ℕ) := (Σ a, Fin (A.r a)) ⊕ Option (Bool × Fin N)
def ψ (a : Fin 2) (z : MatrixLinearStruct196 M) (l : Fin (A.r a)) : ArtinGaloisStruct462 := eval z (A.P a l)
variable {A}
def matrix_linear_exists_lem (b : MatrixLinearNs2220 A N → MatrixLinearStruct196 M) (a : Fin 2) : Matrix (Fin (A.r a)) (Fin (A.r a)) ArtinGaloisStruct462 := of fun i => ψ A a (b (.inl ⟨a, i⟩))
def val_iff_lem_160 (b : MatrixLinearNs2220 A N → MatrixLinearStruct196 M) (a : Fin 2) (t : Option (Bool × Fin N)) : Fin (A.r a) → ArtinGaloisStruct462 := (matrix_linear_exists_lem b a)ᵀ.adjugate *ᵥ ψ A a (b (.inr t))
theorem witt_subspace_lt_lem_168 (b : MatrixLinearNs2220 A N → MatrixLinearStruct196 M) (a i t) : (of fun l => ψ A a (b (if l = i then .inr t else .inl ⟨a, l⟩))).det = val_iff_lem_160 b a t i := by
  rw [val_iff_lem_160, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
  exact congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [matrix_linear_exists_lem, updateRow_apply, e])
structure CombinatoricsGraphNs1088 (m : Fin N → ArtinGaloisNs1316 M ArtinGaloisStruct462) (b : MatrixLinearNs2220 A N → MatrixLinearStruct196 M) : Prop where
  fr : ∀ a, (matrix_linear_exists_lem b a)ᵀ.adjugate.det ≠ 0
  val_iff_lem_160 : ∀ a t i, val_iff_lem_160 b a t i ≠ 0
  im : ∀ s, b (.inr (some (true, s))) = matrix_linear_exists_lem_20 D.F (b (.inr (some (false, s)))) ∧ D.I ≤ polyIdealPrimeDef ArtinGaloisStruct462 (b (.inr (some (false, s))))
  deriv_norm_integral_le_lem_2 : (of fun s l => eval (b (.inr (some (false, s)))) (m l)).det ≠ 0
theorem core_arithmetic_eq_lem_17920 {G G' j : ℕ} {m : Fin N → ArtinGaloisNs1316 M ArtinGaloisStruct462} (h : ∀ l, (m l).IsHomogeneous e) (i : ∀ a : Fin N → ArtinGaloisStruct462, ∑ l, C (a l) * m l ∈ D.I → a = 0)
    (ok : D.ConvexMeasureSitesNs2 k G) (le : A.e + A.r 0 + A.r 1 ≤ j) (o : D.MatrixLinearNs2764 g H) (l : e + (g + j * (j + 2) + δ * (g + j * (j + 2))) ≤ G)
    (l' : δ * G' ≤ G) :
    ∃ b : MatrixLinearNs2220 A N → MatrixLinearStruct196 M, CombinatoricsGraphNs1088 m b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : ArtinGaloisStruct462, c • b t ∈ D.P G' := by
  have matrix_linear_eq_lem_6810 := D.norm_sum_le_lem ((Nat.le_mul_of_pos_left G' (two_pos.trans_le D.two)).trans l')
  have iA : ∀ a (c : Fin (A.r a) → ArtinGaloisStruct462), ∑ l, C (c l) * A.P a l ∈ D.I → c = 0 := fun a c q => _root_.funext
    (Fintype.linearIndependent_iff.1 (A.ind a) c (Eq.trans (by
      simp only [C_mul', ← Ideal.Quotient.mkₐ_eq_mk ArtinGaloisStruct462, map_sum, map_smul]) (Ideal.Quotient.eq_zero_iff_mem.2 q)))
  have := A.ne
  have := Nat.le_mul_of_pos_left (j + 2) (show 0 < j by omega)
  choose y core_arithmetic_le_lem_1694 y2 using fun a => matrixDef_10 (A.hom a) (iA a) ok.dense o (by omega)
  have f : ∀ a, (of fun i => ψ A a (y a i))ᵀ.adjugate.det ≠ 0 := fun a => by
    rw [det_adjugate, det_transpose]; exact pow_ne_zero _ (y2 a)
  have matrix_linear_le_lem_2040 := matrix_linear_eq_lem_1968 (matrix_linear_eq_lem_13824 o (prod_eq_lem_78 (g := j + 2) (H := fun t : Σ a, Fin (A.r a) =>
    ∑ l, C ((of fun i => ψ A t.1 (y t.1 i))ᵀ.adjugate t.2 l) * A.P t.1 l) fun t => ⟨fun q => f t.1 (det_eq_zero_of_row_eq_zero t.2
      (congrFun (iA _ _ q))), _, by omega, .sum _ _ _ fun l _ => (A.hom t.1 l).C_mul _⟩)) (g' := g + j * (j + 2))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simp; omega)) _)
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := ok.dense _ (matrix_linear_eq_lem_1968 matrix_linear_le_lem_2040 (by omega))
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrixDef_10 h i ok.dense (matrix_linear_eq_lem_13824 matrix_linear_le_lem_2040 (matrix_linear_eq_lem_3834 matrix_linear_le_lem_2040)) l
  let w : Option (Bool × Fin N) → MatrixLinearStruct196 M := fun t => t.elim x fun t => cond t.1 (matrix_linear_exists_lem_20 D.F (z t.2)) (z t.2)
  have abelianHeightsDef_260 : ∀ t, eval (w t) _ ≠ 0 ∧ ∃ c : ArtinGaloisStruct462, c • w t ∈ D.P G' := Option.forall.2 ⟨⟨core_arithmetic_le_lem_5742, 1, (one_smul ArtinGaloisStruct462 x).symm ▸ matrix_linear_eq_lem_6810 x1⟩, Prod.forall.2
    (Bool.forall_bool.2 ⟨fun s => ⟨left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (matrix_linear_mem_lem_1776 s).2), 1, (one_smul ArtinGaloisStruct462 (z s)).symm ▸ matrix_linear_eq_lem_6810 (matrix_linear_mem_lem_1776 s).1⟩,
      fun s => ⟨(artin_galois_eventually_lem_124 _).symm.trans_ne (right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (matrix_linear_mem_lem_1776 s).2)), ok.next (D.norm_sum_le_lem l' (matrix_linear_mem_lem_1776 s).1)⟩⟩)⟩
  simp only [map_mul, map_prod, map_sum, eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at abelianHeightsDef_260
  exact ⟨Sum.elim (fun t => y t.1 t.2) w, ⟨f, fun a t i => (abelianHeightsDef_260 t).1.2 ⟨a, i⟩ (Finset.mem_univ _), fun s => ⟨rfl, (matrix_linear_mem_lem_1776 s).1.2.1⟩, matrix_linear_ne_zero_lem_38⟩,
    Sum.forall.2 ⟨fun t => ⟨(core_arithmetic_le_lem_1694 _ _).2, 1, (one_smul ArtinGaloisStruct462 (y t.1 t.2)).symm ▸ matrix_linear_eq_lem_6810 (core_arithmetic_le_lem_1694 _ _).1⟩, fun t => ⟨(abelianHeightsDef_260 t).1.1, (abelianHeightsDef_260 t).2⟩⟩⟩
theorem log_card_sum_le_lem {j n G' : ℕ} {Θ : ℝ} (K : CoreArithmeticNs1482 D j n G' Θ) {B : Type} [Fintype B] [Nonempty B] {Q : (B → MatrixLinearStruct196 M) → Prop}
    (h : ∀ H, D.MatrixLinearNs2764 (card B ^ n * G') H → ∃ b, Q b ∧ ∀ t, eval (b t) H ≠ 0 ∧ ∃ c : ArtinGaloisStruct462, c • b t ∈ D.P G') (l : ℕ) (u : l ≤ n) :
    ∃ b : Fin l → B → MatrixLinearStruct196 M, (∀ i, Q (b i)) ∧ ∀ s : Fin l → B, K.ArtinGaloisNs636 l fun i => b i (s i) := by
  classical
  induction l with
  | zero => exact ⟨Fin.elim0, (·.elim0), fun s => (congrArg (K.ArtinGaloisNs636 0) (Subsingleton.elim _ _)).mp K.nil⟩
  | succ l ih =>
    obtain ⟨b, q, p⟩ := ih (Nat.le_of_succ_le u)
    choose H o v using fun s => K.snoc l u _ (p s)
    obtain ⟨b', q', p'⟩ := h _ (matrix_linear_eq_lem_1968 (prod_eq_lem_78 o) (Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_succ_le u))))
    refine ⟨Fin.snoc b b', Fin.lastCases (by simpa using q') (by simpa using q), fun s => ?_⟩
    obtain ⟨z, c, m⟩ := p' (s (.last l))
    have c0 : c ≠ 0 := fun t => m.1 (by rw [t, zero_smul])
    obtain ⟨e, -, d⟩ := (o (Fin.init s)).2
    rw [map_prod] at z
    convert K.smul _ _ (Fin.snoc 1 c⁻¹) (Fin.lastCases (by simpa using c0) (by simp)) (v _ _ m ((ArtinGaloisNs842.polynomial_rings_eq_of_mvpoly_poly_lem_560 d c _).trans_ne
      (mul_ne_zero (pow_ne_zero _ c0) (Finset.prod_ne_zero_iff.1 z _ (Finset.mem_univ _))))) using 2 with i
    induction i using Fin.lastCases <;> simp [c0, Fin.init]
theorem card_le_lem_14 (det : IsFinrankEqPred8) {j n G' : ℕ} {Θ : ℝ} (K : CoreArithmeticNs1482 D j n G' Θ) (t0 : 0 ≤ Θ) {m : Fin N → ArtinGaloisNs1316 M ArtinGaloisStruct462} {b : Fin n → MatrixLinearNs2220 K.A N → MatrixLinearStruct196 M}
    (q : ∀ l, CombinatoricsGraphNs1088 m (b l)) (p : ∀ s : Fin n → _, K.ArtinGaloisNs636 n fun l => b l (s l)) (a t i i') :
    ∑ l, affineHeight ![val_iff_lem_160 (b l) a t i * val_iff_lem_160 (b l) a none i', val_iff_lem_160 (b l) a none i * val_iff_lem_160 (b l) a t i'] ≤ 2 * j * (Θ + n * j) := by
  let ν : Fin 2 × Fin (K.A.r a) → MatrixLinearNs2220 K.A N := fun u => if u = (0, i) then .inr t else if u = (1, i') then .inr none else .inl ⟨a, u.2⟩
  have e : ∀ k, ν (0, k) = (if k = i then .inr t else .inl ⟨a, k⟩) ∧ ν (1, k) = (if k = i' then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (0, k)) = (if k = i then .inr none else .inl ⟨a, k⟩) ∧
      ν (Equiv.swap (0, i) (1, i') (1, k)) = if k = i' then .inr t else .inl ⟨a, k⟩ := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i' <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det _ n (K.C a) (fun l u => ψ K.A a (b l (ν u))) (fun _ => Equiv.swap (0, i) (1, i')) Θ (K.det a) (fun l => by
    simp only [Fin.forall_fin_two, e, witt_subspace_lt_lem_168]
    exact ⟨⟨(q l).val_iff_lem_160 _ _ _, (q l).val_iff_lem_160 _ _ _⟩, (q l).val_iff_lem_160 _ _ _, (q l).val_iff_lem_160 _ _ _⟩) t0 fun u => K.ht _ (p fun l => ν (u l)) a
  simp only [Fin.prod_univ_two, e, witt_subspace_lt_lem_168] at this
  have r : (K.A.r a : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by have := K.le; omega) a)
  exact this.trans (by gcongr)
theorem sumDef (det : IsFinrankEqPred8) : CoreArithmeticNs3844 := fun M κ δ D k G ok j n G' Θ polynomial_rings_le_lem_1506 n0 hG t0 K => by
  classical
  obtain ⟨N, m, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := ArtinGaloisNs842.MatrixLinearStruct10 D.I (T 10 j)
  have := ok.le
  have le := K.le
  have hN : N ≤ T 13 j := (card_le_of_mvpoly_poly_lem_20 m1 log_sum_prod_exists_lem).trans (tensorLiouvilleDef_134 3 10 (((Le.coreArithmeticDef_56 le_rfl).add Le.abelian_heights_le_lem_14).pow ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 10)).add Le.abelian_heights_le_lem_14)))
  obtain ⟨b, q, p⟩ := log_card_sum_le_lem K (B := MatrixLinearNs2220 K.A N) (fun H o => core_arithmetic_eq_lem_17920 m1 log_sum_prod_exists_lem ok le o (le_trans (by
    have c : Le 7 (T 13 (j + n + G')) (card (MatrixLinearNs2220 K.A N) ^ n * G' + j * (j + 2)) := ((((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 13 (a := j))).add ((Le.mul Le.abelian_heights_le_lem_14
      (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 hN))).add Le.abelian_heights_le_lem_14)).core_arithmetic_le_lem_78 (b := j + (2 * N + 1)) (by simp; omega)).pow (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 13))).mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 13))
        |>.add ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 13)).mul ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 13)).add Le.abelian_heights_le_lem_14))
    exact tensorLiouvilleDef_134 10 13 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_1264 le_rfl)).add ((c.mono (k := 8)).add ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 13)).mul c)))) hG)
      (le_trans (tensorLiouvilleDef_134 1 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)).mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)))) hG)) n le_rfl
  let S := fun l (u : Fin 2 × Bool × Fin N) => ∑ i, ∑ i', affineHeight ![val_iff_lem_160 (b l) u.1 (some u.2) i * val_iff_lem_160 (b l) u.1 none i',
    val_iff_lem_160 (b l) u.1 none i * val_iff_lem_160 (b l) u.1 (some u.2) i']
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  obtain ⟨l, -, s⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (f := fun l => ∑ u, S l u)
      (g := fun _ => (T 20 j : ℕ) * (Θ / n + 1)) (by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ (j * (j * (2 * j * (Θ + n * j)))) fun u _ => ?_).trans ?_
    · have r : (K.A.r u.1 : ℝ) ≤ j := Nat.cast_le.2 ((Fin.forall_fin_two (p := fun a => K.A.r a ≤ j)).2 (by omega) _)
      rw [Finset.sum_comm]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_comm.trans_le (Finset.sum_le_card_nsmul _ _ _ fun i' _ =>
        card_le_lem_14 det K t0 q p _ _ i i')).trans ?_
      simp only [Finset.card_fin, nsmul_eq_mul]
      gcongr
    · have a : Le 0 (T 13 j) j := .coreArithmeticDef_56 (core_arithmetic_le_lem_5026 13)
      have c : ((4 * N * (j * (j * (2 * j * (j + 1)))) : ℕ) : ℝ) ≤ (T 20 j : ℕ) := Nat.cast_le.2 (tensorLiouvilleDef_134 5 13 ((Le.mul Le.abelian_heights_le_lem_14 (.coreArithmeticDef_56 hN)).mul
        ((a.mono (k := 3)).mul ((a.mono (k := 2)).mul ((Le.mul Le.abelian_heights_le_lem_14 a).mul (a.add Le.abelian_heights_le_lem_14))))))
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm (n : ℝ), mul_add (n : ℝ), mul_div_cancel₀ _ n1.ne']
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c (by positivity))
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast
      have : 0 ≤ (N : ℝ) * j * j * j * (j * Θ + n) := by positivity
      nlinarith)
  refine ⟨K.A, fun a => diagonal (fun i => (val_iff_lem_160 (b l) a none i)⁻¹) * (matrix_linear_exists_lem (b l) a)ᵀ.adjugate, Finset.univ.image fun s =>
    b l (.inr (some (false, s))), le, Finset.card_image_le.trans ((Finset.card_fin N).trans_le (core_arithmetic_le_lem_1264 hN)), fun a => ?_, fun H o => ?_,
      Finset.forall_mem_image.2 fun t _ => ⟨((q l).im t).2, fun a z h => ?_⟩⟩
  · rw [det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((q l).val_iff_lem_160 _ _ _)) ((q l).fr a)
  · by_contra! c
    obtain ⟨x, x1, -⟩ := ok.dense H (matrix_linear_eq_lem_1968 o ((core_arithmetic_le_lem_1264 le_rfl).trans hG))
    obtain ⟨i, core_arithmetic_le_lem_5742⟩ := Function.ne_iff.1 x1.1
    obtain ⟨e, e1, e2⟩ := o.2
    obtain ⟨a, w⟩ := abelian_heights_eq_lem_2914 _ (Nat.sub_add_cancel e1 ▸ (isHomogeneous_X_pow i (T 10 j - e)).mul e2)
    obtain rfl := eq_zero_of_mulVec_eq_zero (q l).deriv_norm_integral_le_lem_2 (v := a) (_root_.funext fun t => by
      simpa [c _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)), polyIdealPrimeDef, mulVec, dotProduct, mul_comm, aeval_eq_eval] using ((q l).im t).2 w)
    refine (D.prime.mem_or_mem (by simpa using w)).elim (fun h => core_arithmetic_le_lem_5742 ?_) o.1
    simpa [polyIdealPrimeDef] using x1.2.1 (D.prime.mem_of_pow_mem _ h)
  · obtain ⟨β, rfl⟩ : ∃ β, z = b l (.inr (some (β, t))) := h.elim (⟨false, ·⟩) fun h => ⟨true, h.trans ((q l).im t).1.symm⟩
    rw [← mulVec_mulVec]
    exact ((congrArg affineHeight (_root_.funext (mulVec_diagonal _ _))).trans_le (core_arithmetic_eq_lem_15176 ((q l).val_iff_lem_160 a none) ((q l).val_iff_lem_160 a (some (β, t))))).trans
      ((Finset.single_le_sum (f := S l) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => witt_subspace_le_lem_930 _)
        (Finset.mem_univ (a, β, t))).trans s)
end
end CoreArithmeticNs1970.MatrixLinearNs540
