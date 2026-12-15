import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104
import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphLePart3

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem combinatorics_graph_eq_zero_lem_506 : IsPolynomialRingsIffPred48 (0 : Γ) = 0 := by simp [IsPolynomialRingsIffPred48]
section
variable (S : CoreArithmeticNs212 2 K F D) (d : S.Dir) {g : F} {Y : Γ}
theorem matrix_linear_mem_lem_1976 (hY : IsPolynomialRingsIffPred48 Y = 0) (h : S.w d g ≤ Y) : S.polynomial_rings_lt_lem_158 g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have IsPolynomialRingsExistsPred146 : Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [artin_galois_le_of_val_lem (by simpa) IsPolynomialRingsExistsPred146] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.prop_fld_810]⟩
theorem artin_galois_iff_lem_36 (hY : IsPolynomialRingsIffPred48 Y = 0) (h : Y ≤ S.w d g) : Y ≤ S.polynomial_rings_lt_lem_158 g := by
  rcases eq_or_ne Y 0 with rfl | IsPolynomialRingsExistsPred146
  · exact zero_le'
  have n : g ≠ 0 := fun z => IsPolynomialRingsExistsPred146 (by simpa [z] using h)
  rw [artin_galois_le_of_val_lem IsPolynomialRingsExistsPred146 (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.prop_fld_810]⟩
theorem core_arithmetic_eq_zero_lem_950 (hY : IsPolynomialRingsIffPred48 Y = 0) (h : S.polynomial_rings_lt_lem_158 g < Y) : S.w d g < Y := lt_of_not_ge fun z => h.not_ge (artin_galois_iff_lem_36 S d hY z)
theorem abs_eq_zero_lem_10 (hY : IsPolynomialRingsIffPred48 Y = 0) (h : S.polynomial_rings_lt_lem_158 g ≤ Y) (h' : 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)) : S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (core_arithmetic_eq_zero_lem_950 S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (artin_galois_le_of_val_lem (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.prop_fld_810]⟩)
theorem val_mem_lem (h : IsPolynomialRingsIffPred48 (S.w d g) = 0) : S.w d g = S.polynomial_rings_lt_lem_158 g := le_antisymm (artin_galois_iff_lem_36 S d h le_rfl) (matrix_linear_mem_lem_1976 S d h le_rfl)
theorem core_arithmetic_lt_lem_44 (c : K) : S.w d (algebraMap K F c) = S.polynomial_rings_lt_lem_158 (algebraMap K F c) := val_mem_lem S d (S.const d c)
theorem sum_ne_zero_of_abs_lem {h : F} (a : S.polynomial_rings_lt_lem_158 (h - g) < S.polynomial_rings_lt_lem_158 g) : S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d a)
theorem core_arithmetic_eq_zero_lem_1012 (h : ∀ d, 0 ≤ IsPolynomialRingsIffPred48 (S.w d g)) : IsPolynomialRingsIffPred48 (S.w d g) = 0 := combinatorics_graph_eq_zero_of_supp_sum_lem (S.fin g) h (S.sum g).le d
theorem flat (f : S.Dir → F) (hY : IsPolynomialRingsIffPred48 Y = 0) (h1 : ∀ d', S.polynomial_rings_lt_lem_158 (f d' - f d) < S.polynomial_rings_lt_lem_158 (f d)) (h2 : ∀ d', S.w d' (f d') ≤ Y)
    (h3 : S.w d (f d) = Y) (d' : S.Dir) : S.w d' (f d') = Y := by
  have e : S.polynomial_rings_lt_lem_158 (f d) = Y := (val_mem_lem S d (h3 ▸ hY)).symm.trans h3
  have n : f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [sum_ne_zero_of_abs_lem S d' (h1 d'), val_mem_lem S d' (core_arithmetic_eq_zero_lem_1012 S d' fun c => ?_), e]
  have := h2 c
  rw [sum_ne_zero_of_abs_lem S c (h1 c), ← e, artin_galois_le_of_val_lem (by simpa) (by simpa), S.size, S.prop_fld_810] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem core_arithmetic_prop_lem_3816 : ConvexMeasureNs14 2 S.polynomial_rings_lt_lem_158 (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d (h := (2 : ℕ) * (g * h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d (h := (2 : ℕ) * (2 : ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem core_arithmetic_prop_lem_1628 {q : F → F} (h : CombinatoricsGraphStruct30 (S.w d) (S.δ d) q) : CombinatoricsGraphStruct30 S.polynomial_rings_lt_lem_158 (S.δ d) q where
  bound g := (CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d ((h.bound g).trans_eq (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d this
theorem core_arithmetic_exists_lem_94 (d' : S.Dir) : ∃ φ, ∀ g, S.polynomial_rings_lt_lem_158 (S.δ d' g - S.δ d g - φ * D g) ≤ S.polynomial_rings_lt_lem_158 2 * S.polynomial_rings_lt_lem_158 g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.polynomial_rings_lt_lem_158.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.polynomial_rings_lt_lem_158 (by ring)).trans_le this
end
theorem core_arithmetic_lt_lem_690 (w : Valuation F Γ) {a x y : F} {n : ℕ} (h : w (a * (y - x) ^ n) < w (a * x ^ n)) :
    w (a * y ^ n - a * x ^ n) < w (a * x ^ n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0 : 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0 : 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : CombinatoricsGraphNs340 D B T)
abbrev MatrixLinearRingNs4 : Type := Σ x, (C.S x).Dir
abbrev W (e : MatrixLinearRingNs4 C) : Valuation F Γ := (C.S e.1).w e.2
abbrev matrixDef_2 (e : MatrixLinearRingNs4 C) : F → F := (C.S e.1).δ e.2
abbrev WittSubspaceNs282 (e : MatrixLinearRingNs4 C) : Set F := T (matrixDef_2 C e) (C.q e.1 e.2)
theorem poly_coeff_eq_lem_48 {e e' : MatrixLinearRingNs4 C} (he : C.Edge e e') {g : F} (hg : g ∈ WittSubspaceNs282 C e) (h : IsPolynomialRingsIffPred48 (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact combinatorics_graph_iff_lem_46 (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem core_arithmetic_iff_lem_620 {e e' : MatrixLinearRingNs4 C} (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h : x / y ∈ WittSubspaceNs282 C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem val_eq_lem_290 (c : K) (h : ∀ e, algebraMap K F c ∈ WittSubspaceNs282 C e) (x y : C.V) :
    (C.S y).polynomial_rings_lt_lem_158 (algebraMap K F c) = (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F c) :=
  C.MatrixLinearNs2798 (fun y => (C.S y).polynomial_rings_lt_lem_158 (algebraMap K F c) = (C.S x).polynomial_rings_lt_lem_158 (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← core_arithmetic_lt_lem_44 _ e.2, ← core_arithmetic_lt_lem_44 _ e'.2]; exact poly_coeff_eq_lem_48 C he (h e) ((C.S e.1).const _ _)) rfl y
theorem core_arithmetic_eq_zero_lem_474 (f : MatrixLinearRingNs4 C → F) {Y : Γ} (IsPolynomialRingsExistsPred146 : Y ≠ 0) (hY : IsPolynomialRingsIffPred48 Y = 0) (hT : ∀ e, f e = 0 ∨ f e ∈ WittSubspaceNs282 C e)
    (hE : ∀ e e', C.Edge e e' → f e' = f e)
    (hC : ∀ x d d', Y < (C.S x).polynomial_rings_lt_lem_158 (f ⟨x, d⟩) → (C.S x).polynomial_rings_lt_lem_158 (f ⟨x, d'⟩ - f ⟨x, d⟩) < (C.S x).polynomial_rings_lt_lem_158 (f ⟨x, d⟩))
    (hN : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ IsPolynomialRingsIffPred48 (W C e (f e)) = 0 := by
  have key : ∀ e : MatrixLinearRingNs4 C, f e ≠ 0 → (Y < (C.S e.1).polynomial_rings_lt_lem_158 (f e) ↔ matrixLinearDef_900 Y < matrixLinearDef_900 (W C e (f e))) := fun e n => by
    rw [combinatorics_graph_iff_lem_280 IsPolynomialRingsExistsPred146 (by simpa), (C.S e.1).size, hY, (C.S e.1).prop_fld_810]; simp
  have ev : ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      matrixLinearDef_900 (W C e' (f e')) = matrixLinearDef_900 (W C e (f e)) - l * IsPolynomialRingsIffPred48 (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.core_arithmetic_lt_lem_230 he ((hT e).resolve_left (by simpa using n)) n
  by_cases h : ∃ e : MatrixLinearRingNs4 C, Y < (C.S e.1).polynomial_rings_lt_lem_158 (f e)
  · obtain ⟨e0, h⟩ := h
    have n0 : f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, MatrixLinearSysNs, IsConvexMeasureExistsPred82⟩ := C.max (fun e => W C e (f e)) (fun r => matrixLinearDef_900 Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => sum_ne_zero_of_abs_lem (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg matrixLinearDef_900 (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg IsPolynomialRingsIffPred48 (c d')).trans (core_arithmetic_eq_zero_lem_1012 _ _ fun d'' => (z d'').trans_eq (congrArg IsPolynomialRingsIffPred48 (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg IsPolynomialRingsIffPred48 (IsConvexMeasureExistsPred82 e)).trans MatrixLinearSysNs⟩
    exact (lt_of_not_ge fun z => h.not_ge (matrix_linear_mem_lem_1976 _ _ hY z)).trans_eq ((IsConvexMeasureExistsPred82 e0).trans (IsConvexMeasureExistsPred82 e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n : W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b : ¬ 0 ≤ IsPolynomialRingsIffPred48 (W C e (f e)) := fun c => z.not_ge (abs_eq_zero_lem_10 _ _ hY (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, convexMeasureDef_642, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have mvpoly_poly_eq_lem_1986 : matrixLinearDef_900 Y ≤ matrixLinearDef_900 (W C e (f e)) := ((combinatorics_graph_iff_lem_280 IsPolynomialRingsExistsPred146 n).1 z).elim le_of_lt fun c => c.1.le
    have polynomial_rings_eq_lem_4406 : ((IsPolynomialRingsIffPred48 (W C e (f e)) : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure MatrixLinearNs626 (IsMvpolyPolyCardExistsPred10 : C.V → Prop) (A : MatrixLinearRingNs4 C → Prop) : Prop where
  edge : ∀ e e', C.Edge e e' → A e → A e'
  inner : ∀ x, ¬ IsMvpolyPolyCardExistsPred10 x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex : ∃ e : MatrixLinearRingNs4 C, IsMvpolyPolyCardExistsPred10 e.1
variable {C} {IsMvpolyPolyCardExistsPred10 : C.V → Prop} {A : MatrixLinearRingNs4 C → Prop} (R : MatrixLinearNs626 C IsMvpolyPolyCardExistsPred10 A) (f : (F → F) → F) {Y : Γ} (IsPolynomialRingsExistsPred146 : Y ≠ 0)
  (hY : IsPolynomialRingsIffPred48 Y = 0) (hT : ∀ e, f (matrixDef_2 C e) ∈ WittSubspaceNs282 C e)
include R hY hT
include IsPolynomialRingsExistsPred146 in
theorem MatrixLinearNs626.le (hC : ∀ x, ¬ IsMvpolyPolyCardExistsPred10 x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d)) →
      (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d)))
    (hB : ∀ e : MatrixLinearRingNs4 C, IsMvpolyPolyCardExistsPred10 e.1 → A e → (C.S e.1).polynomial_rings_lt_lem_158 (f (matrixDef_2 C e)) ≤ Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e (f (matrixDef_2 C e)))) (e : MatrixLinearRingNs4 C) (h : A e) :
    W C e (f (matrixDef_2 C e)) ≤ Y := by
  have b : ∀ e : MatrixLinearRingNs4 C, IsMvpolyPolyCardExistsPred10 e.1 → (C.S e.1).polynomial_rings_lt_lem_158 (if A e then f (matrixDef_2 C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases core_arithmetic_eq_zero_lem_474 C (fun e => if A e then f (matrixDef_2 C e) else 0) IsPolynomialRingsExistsPred146 hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb : ¬ IsMvpolyPolyCardExistsPred10 x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a : A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z => Or.inr (by simp [z, combinatorics_graph_eq_zero_lem_506]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((val_mem_lem _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem MatrixLinearNs626.top (hC : ∀ x, ¬ IsMvpolyPolyCardExistsPred10 x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d)) →
      (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).polynomial_rings_lt_lem_158 (f ((C.S x).δ d)))
    (h : ∀ e, A e → W C e (f (matrixDef_2 C e)) ≤ Y) : MatrixLinearNs626 C IsMvpolyPolyCardExistsPred10 fun e => A e ∧ W C e (f (matrixDef_2 C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((poly_coeff_eq_lem_48 C he (hT e) ((congrArg IsPolynomialRingsIffPred48 a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (artin_galois_iff_lem_36 _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem MatrixLinearNs626.ArtinGaloisNs2444 {e : MatrixLinearRingNs4 C} (h : A e) : ∃ e', IsMvpolyPolyCardExistsPred10 e'.1 ∧ A e' := by
  by_contra c
  have nb : ∀ e', A e' → ¬ IsMvpolyPolyCardExistsPred10 e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.MatrixLinearNs2798 (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0

end Arithmetic2.CoreArithmeticNs862
