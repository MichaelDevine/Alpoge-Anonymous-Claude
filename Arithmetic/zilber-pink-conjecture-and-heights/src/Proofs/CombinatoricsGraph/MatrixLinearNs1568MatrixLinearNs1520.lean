import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.MatrixLinearNs1568
open Set Pointwise

variable {G A : Type} [Group G] [MulAction G A]
section
variable (C S : Set A → Prop) (K : ℕ → Set A → Prop)
def MatrixLinearNs1520 (W : Set A) : Prop := C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def complex_analytic_eq_lem_4 (W : Set A) : Set ℕ := {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, MatrixLinearNs1520 C (c i) ∧ c i ⊆ W}
def polynomial_rings_prop_lem_664 (W : Set A) : ℤ := (sInf {m | ∃ Y, S Y ∧ W ⊆ Y ∧ sSup (complex_analytic_eq_lem_4 C Y) = m} : ℕ) - ((sSup (complex_analytic_eq_lem_4 C W) : ℕ) : ℤ)
def CoreArithmeticNs112 (V W : Set A) : Prop := MatrixLinearNs1520 C W ∧ W ⊆ V ∧ ∀ W', MatrixLinearNs1520 C W' → W ⊂ W' → W' ⊆ V → polynomial_rings_prop_lem_664 C S W < polynomial_rings_prop_lem_664 C S W'
def CombinatoricsGraphNs356 (F : ℕ → ℕ) : Prop := ∀ V, C V → (∃ δ, K δ V) ∧ ∀ δ, K δ V → {W | CoreArithmeticNs112 C S V W}.Finite ∧ {W | CoreArithmeticNs112 C S V W}.ncard ≤ F δ ∧
  ∀ W, CoreArithmeticNs112 C S V W → ∃ Z, K (F δ) Z ∧ Maximal (fun Y => MatrixLinearNs1520 C Y ∧ Y ⊆ Z) W
structure CoreArithmeticNs3552 : Prop where
  IsNormNormLePred : ∀ {δ V}, K δ V → C V
  coreArithmeticDef_926 : ∀ {V}, C V → ∃ δ, K δ V
  km : ∀ {δ δ' V}, δ ≤ δ' → K δ V → K δ' V
end
def IsNormAbsLtPred (Λ : Subgroup G) (W : Set A) : Set A := {y | ∃ γ ∈ Λ, ∃ y' ∈ W, y = γ • y'}
structure MatrixLinearNs972 (Λ : Subgroup G) (T : Finset G) (j : ℕ) (C C' S S' : Set A → Prop) (K K' : ℕ → Set A → Prop) : Prop where
  c : CoreArithmeticNs3552 C K
  c' : CoreArithmeticNs3552 C' K'
  emp : C ∅
  un : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, C Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  t : ∀ t ∈ T, t ∈ Λ
  fin : ∀ γ ∈ Λ, ∃ t ∈ T, ∀ Y, C Y → γ • Y = t • Y
  IsCoreArithmeticLePred110 : ∀ {δ V}, K' δ V → K δ V
  matrix_linear_eq_lem_7212 : ∀ {δ} {𝒱 : Set (Set A)}, 𝒱.Nonempty → (∀ V ∈ 𝒱, K δ V) → K δ (⋂₀ 𝒱)
  matrixLinearDef_800 : ∀ {δ V}, K δ V → (∀ γ ∈ Λ, K δ (γ • V)) ∧ K' (j * δ) (IsNormAbsLtPred Λ V)
  inv : ∀ {V}, C' V → IsNormAbsLtPred Λ V ⊆ V
  sp : ∀ Y, S' Y ↔ ∃ Y₀, S Y₀ ∧ Y = IsNormAbsLtPred Λ Y₀
  polynomialRingsDef_692 : ∀ {Y}, S Y → C Y ∧ ∀ γ ∈ Λ, S (γ • Y)
variable {Λ : Subgroup G} {T : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop} {K K' : ℕ → Set A → Prop} {V W W' Y Z : Set A} {γ : G} {F F' : ℕ → ℕ}
theorem CombinatoricsGraphNs356.mono (c : CoreArithmeticNs3552 C K) (h : CombinatoricsGraphNs356 C S K F) (l : ∀ δ, F δ ≤ F' δ) : CombinatoricsGraphNs356 C S K F' := fun V a => ⟨(h V a).1, fun δ b =>
  have := (h V a).2 δ b; ⟨this.1, this.2.1.trans (l δ), fun W o => (this.2.2 W o).imp fun _ z => ⟨c.km (l δ) z.1, z.2⟩⟩⟩
theorem complex_analytic_subset_lem_8 : W ⊆ IsNormAbsLtPred Λ W := fun x h => ⟨1, one_mem _, x, h, (one_smul _ _).symm⟩
theorem combinatorics_graph_mem_lem_284 (h : W ⊆ Y) : IsNormAbsLtPred Λ W ⊆ IsNormAbsLtPred Λ Y := fun _ ⟨γ, a, y, b, e⟩ => ⟨γ, a, y, h b, e⟩
theorem matrix_linear_mem_lem_608 (g : γ ∈ Λ) : IsNormAbsLtPred Λ (γ • W) = IsNormAbsLtPred Λ W := Subset.antisymm (by
  rintro _ ⟨μ, a, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨μ * γ, mul_mem a g, y, b, (mul_smul _ _ _).symm⟩) (by
  rintro _ ⟨μ, a, y, b, rfl⟩; exact ⟨μ * γ⁻¹, mul_mem a (inv_mem g), _, smul_mem_smul_set b, by simp [mul_smul]⟩)
theorem matrix_iff_lem {t : G} (e : IsNormAbsLtPred Λ Y ⊆ Y) (u : t⁻¹ * γ ∈ Λ) : γ • Y = t • Y := by
  rw [← mul_inv_cancel_left t γ, mul_smul]
  exact congrArg _ (((complex_analytic_subset_lem_8.trans_eq (matrix_linear_mem_lem_608 u)).trans e).antisymm (subset_smul_set_iff.2 ((complex_analytic_subset_lem_8.trans_eq (matrix_linear_mem_lem_608 (inv_mem u))).trans e)))
namespace MatrixLinearNs972
variable (q : MatrixLinearNs972 Λ T j C C' S S' K K')
include q
theorem matrix_deriv_coeff_eq_lem (g : γ ∈ Λ) (h : C Y) : C (γ • Y) := (q.c.coreArithmeticDef_926 h).elim fun _ k => q.c.IsNormNormLePred ((q.matrixLinearDef_800 k).1 γ g)
theorem co (h : C Y) : C' (IsNormAbsLtPred Λ Y) := (q.c.coreArithmeticDef_926 h).elim fun _ k => q.c'.IsNormNormLePred (q.matrixLinearDef_800 k).2
theorem mvpoly_poly_eq_lem_10 (h : C' Y) : C Y := (q.c'.coreArithmeticDef_926 h).elim fun _ k => q.c.IsNormNormLePred (q.IsCoreArithmeticLePred110 k)
theorem torusFourierDef (h : C Y) (k : C Z) : C (Y ∩ Z) := by
  obtain ⟨a, h⟩ := q.c.coreArithmeticDef_926 h
  obtain ⟨b, k⟩ := q.c.coreArithmeticDef_926 k
  rw [← sInter_pair]
  exact q.c.IsNormNormLePred (q.matrix_linear_eq_lem_7212 (δ := max a b) (insert_nonempty _ _) (by
    rintro _ (rfl | rfl); exacts [q.c.km (le_max_left a b) h, q.c.km (le_max_right a b) k]))
theorem IsCoreArithmeticExistsPred526 (w : MatrixLinearNs1520 C W) (h : C Y) (l : W ⊆ IsNormAbsLtPred Λ Y) : ∃ t ∈ T, W ⊆ t • Y := by
  classical
  have : ∀ s ⊆ T, C (⋃ t ∈ s, t • Y) ∧ (W ⊆ ⋃ t ∈ s, t • Y → ∃ t ∈ T, W ⊆ t • Y) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨q.emp, fun e => (w.2.1.ne_empty e).elim⟩
    | insert a s _ ih =>
      intro m
      rw [Finset.insert_subset_iff] at m
      rw [Finset.set_biUnion_insert]
      have c := q.matrix_deriv_coeff_eq_lem (q.t a m.1) h
      exact ⟨q.un _ _ c (ih m.2).1, fun l => (w.2.2 _ _ c (ih m.2).1 l).elim (fun l => ⟨a, m.1, l⟩) (ih m.2).2⟩
  refine (this T subset_rfl).2 (l.trans ?_)
  rintro _ ⟨γ, g, y, b, rfl⟩
  obtain ⟨t, m, e⟩ := q.fin γ g
  exact mem_biUnion m (e Y h ▸ smul_mem_smul_set b)
theorem convex_measure_eq_lem_4656 (g : γ ∈ Λ) (h : C Y) (l : Y ⊆ γ • Y) : γ • Y ⊆ Y := by
  obtain ⟨_, ⟨μ, m, rfl⟩, k⟩ := q.wf ((· • Y) '' (Λ : Set G)) ⟨_, γ, g, rfl⟩ (by rintro _ ⟨μ, m, rfl⟩; exact q.matrix_deriv_coeff_eq_lem m h)
  have := k ⟨μ * γ⁻¹, mul_mem m (inv_mem g), mul_smul _ _ _⟩ (smul_set_mono (subset_smul_set_iff.1 l))
  exact smul_set_subset_iff_subset_inv_smul_set.2 (smul_set_subset_smul_set_iff.1 this)
theorem combinatorics_graph_eq_lem_582 (g : γ ∈ Λ) (w : MatrixLinearNs1520 C W) : MatrixLinearNs1520 C (γ • W) := ⟨q.matrix_deriv_coeff_eq_lem g w.1, w.2.1.smul_set, fun Y Z a b l => by
  simp only [smul_set_subset_iff_subset_inv_smul_set, smul_set_union] at l ⊢
  exact w.2.2 _ _ (q.matrix_deriv_coeff_eq_lem (inv_mem g) a) (q.matrix_deriv_coeff_eq_lem (inv_mem g) b) l⟩
theorem sbo (w : MatrixLinearNs1520 C W) : MatrixLinearNs1520 C' (IsNormAbsLtPred Λ W) := ⟨q.co w.1, w.2.1.mono complex_analytic_subset_lem_8, fun _ _ a b l =>
  (w.2.2 _ _ (q.mvpoly_poly_eq_lem_10 a) (q.mvpoly_poly_eq_lem_10 b) (complex_analytic_subset_lem_8.trans l)).imp (fun l => (combinatorics_graph_mem_lem_284 l).trans (q.inv a)) fun l => (combinatorics_graph_mem_lem_284 l).trans (q.inv b)⟩
theorem inj (w : MatrixLinearNs1520 C W') (h : C W) (l : W ⊆ W') (o : IsNormAbsLtPred Λ W' ⊆ IsNormAbsLtPred Λ W) : W' ⊆ W :=
  (q.IsCoreArithmeticExistsPred526 w h (complex_analytic_subset_lem_8.trans o)).elim fun t k => k.2.trans (q.convex_measure_eq_lem_4656 (q.t t k.1) h (l.trans k.2))
theorem core_arithmetic_le_lem_36 (w : MatrixLinearNs1520 C W') (h : C W) (l : W ⊂ W') : IsNormAbsLtPred Λ W ⊂ IsNormAbsLtPred Λ W' := ⟨combinatorics_graph_mem_lem_284 l.1, fun o => l.2 (q.inj w h l.1 o)⟩
theorem val_mem_lem (w : MatrixLinearNs1520 C' W) : ∃ Y, MatrixLinearNs1520 C Y ∧ IsNormAbsLtPred Λ Y = W := by
  obtain ⟨Y, ⟨a, rfl⟩, m⟩ := q.wf {Y | C Y ∧ IsNormAbsLtPred Λ Y = W} ⟨W, q.mvpoly_poly_eq_lem_10 w.1, (q.inv w.1).antisymm complex_analytic_subset_lem_8⟩ fun _ => And.left
  have k : ∀ Z, C Z → IsNormAbsLtPred Λ Y ⊆ IsNormAbsLtPred Λ (Y ∩ Z) → Y ⊆ Z := fun Z c l =>
    (m ⟨q.torusFourierDef a c, (combinatorics_graph_mem_lem_284 inter_subset_left).antisymm l⟩ inter_subset_left).trans inter_subset_right
  refine ⟨Y, ⟨a, w.2.1.elim fun _ ⟨_, _, y, b, _⟩ => ⟨y, b⟩, fun Z Z' c c' l =>
    (w.2.2 _ _ (q.co (q.torusFourierDef a c)) (q.co (q.torusFourierDef a c')) ?_).imp (k Z c) (k Z' c')⟩, rfl⟩
  exact fun _ ⟨γ, g, y, b, e⟩ => (l b).imp (fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩) fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩
theorem deriv_norm_integral_le_lem_2 (w : MatrixLinearNs1520 C' W) (h : C Y) (l : W ⊆ IsNormAbsLtPred Λ Y) : ∃ y, MatrixLinearNs1520 C y ∧ y ⊆ Y ∧ IsNormAbsLtPred Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.val_mem_lem w
  obtain ⟨t, m, b⟩ := q.IsCoreArithmeticExistsPred526 a h (complex_analytic_subset_lem_8.trans l)
  exact ⟨_, q.combinatorics_graph_eq_lem_582 (inv_mem (q.t t m)) a, subset_smul_set_iff.1 b, matrix_linear_mem_lem_608 (inv_mem (q.t t m))⟩
theorem core_arithmetic_mem_lem_778 (h : C Y) : complex_analytic_eq_lem_4 C' (IsNormAbsLtPred Λ Y) = complex_analytic_eq_lem_4 C Y := by
  have : ∀ n (d : Fin n → Set A) Y, C Y → Monotone d → (∀ i, MatrixLinearNs1520 C' (d i) ∧ d i ⊆ IsNormAbsLtPred Λ Y) →
      ∃ c : Fin n → Set A, Monotone c ∧ ∀ i, (MatrixLinearNs1520 C (c i) ∧ c i ⊆ Y) ∧ IsNormAbsLtPred Λ (c i) = d i := fun n => by
    induction n with
    | zero => exact fun d _ _ m _ => ⟨d, m, fun i => i.elim0⟩
    | succ n ih =>
      intro d Y h m s
      obtain ⟨y, a, b, e⟩ := q.deriv_norm_integral_le_lem_2 (s (.last n)).1 h (s _).2
      obtain ⟨c, c1, c2⟩ := ih (d ∘ Fin.castSucc) y a.1 (m.comp Fin.strictMono_castSucc.monotone) fun i => ⟨(s _).1, e ▸ m (Fin.le_last _)⟩
      refine ⟨Fin.snoc c y, fun i l k => ?_, fun i => ?_⟩
      · induction l using Fin.lastCases <;> induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [le_rfl, (c2 _).1.2, absurd k (Fin.castSucc_lt_last _).not_ge, c1 (Fin.castSucc_le_castSucc_iff.1 k)]
      · induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [⟨⟨a, b⟩, e⟩, ⟨⟨(c2 _).1.1, (c2 _).1.2.trans b⟩, (c2 _).2⟩]
  refine Subset.antisymm (fun m ⟨d, a, b⟩ => ?_) fun m ⟨c, a, b⟩ =>
    ⟨fun i => IsNormAbsLtPred Λ (c i), fun i l k => q.core_arithmetic_le_lem_36 (b l).1 (b i).1.1 (a k), fun i => ⟨q.sbo (b i).1, combinatorics_graph_mem_lem_284 (b i).2⟩⟩
  obtain ⟨c, c1, c2⟩ := this _ d Y h a.monotone b
  exact ⟨c, c1.strictMono_of_injective fun i l e => a.injective (by rw [← (c2 i).2, e, (c2 l).2]), fun i => (c2 i).1⟩
theorem abelian_heights_eq_zero_of_mvpoly_poly_lem_4 (w : MatrixLinearNs1520 C W) : polynomial_rings_prop_lem_664 C' S' (IsNormAbsLtPred Λ W) = polynomial_rings_prop_lem_664 C S W := by
  rw [polynomial_rings_prop_lem_664, polynomial_rings_prop_lem_664, q.core_arithmetic_mem_lem_778 w.1]
  congr 3
  refine Subset.antisymm ?_ fun m ⟨Y, a, b, e⟩ => ⟨_, (q.sp _).2 ⟨Y, a, rfl⟩, combinatorics_graph_mem_lem_284 b, by rwa [q.core_arithmetic_mem_lem_778 (q.polynomialRingsDef_692 a).1]⟩
  rintro _ ⟨_, a', b, rfl⟩
  obtain ⟨Y, a, rfl⟩ := (q.sp _).1 a'
  obtain ⟨t, m, b⟩ := q.IsCoreArithmeticExistsPred526 w (q.polynomialRingsDef_692 a).1 (complex_analytic_subset_lem_8.trans b)
  exact ⟨_, (q.polynomialRingsDef_692 a).2 t (q.t t m), b, by rw [← q.core_arithmetic_mem_lem_778 (q.matrix_deriv_coeff_eq_lem (q.t t m) (q.polynomialRingsDef_692 a).1), matrix_linear_mem_lem_608 (q.t t m)]⟩
theorem coreArithmeticDef_352 (k : K δ V) {B : Finset G} (l : B ⊆ T) (n : B.Nonempty) : K δ (⋂₀ ((· • V) '' (B : Set G))) :=
  q.matrix_linear_eq_lem_7212 (n.to_set.image _) (by rintro _ ⟨t, m, rfl⟩; exact (q.matrixLinearDef_800 k).1 t (q.t t (l m)))
theorem sum_eq_lem_20 (k : K δ V) (w : MatrixLinearNs1520 C W) (l : W ⊆ V) : ∃ B ⊆ T, B.Nonempty ∧ W ⊆ ⋂₀ ((· • V) '' (B : Set G)) ∧
    ∀ Y, MatrixLinearNs1520 C' Y → IsNormAbsLtPred Λ W ⊆ Y → Y ⊆ IsNormAbsLtPred Λ (⋂₀ ((· • V) '' (B : Set G))) → ∃ y, MatrixLinearNs1520 C y ∧ W ⊆ y ∧ y ⊆ V ∧ IsNormAbsLtPred Λ y = Y := by
  classical
  have a : ∀ γ ∈ Λ, W ⊆ γ • V → γ • V ∈ (· • V) '' (T.filter (W ⊆ · • V) : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m.1, m.2 V (q.c.IsNormNormLePred k) ▸ l⟩), (m.2 V (q.c.IsNormNormLePred k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have n : (T.filter (W ⊆ · • V)).Nonempty := o.imp fun _ => And.left
  have c := q.c.IsNormNormLePred (q.coreArithmeticDef_352 k (Finset.filter_subset _ _) n)
  refine ⟨_, Finset.filter_subset _ _, n, subset_sInter (by rintro _ ⟨t, m, rfl⟩; exact (Finset.mem_filter.1 m).2), fun Y s b d => ?_⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, rfl⟩ := q.val_mem_lem s
  obtain ⟨t, m, e⟩ := q.IsCoreArithmeticExistsPred526 w core_arithmetic_le_lem_1694.1 (complex_analytic_subset_lem_8.trans b)
  obtain ⟨μ, m', e'⟩ := q.IsCoreArithmeticExistsPred526 (q.combinatorics_graph_eq_lem_582 (q.t t m) core_arithmetic_le_lem_1694) c (complex_analytic_subset_lem_8.trans ((matrix_linear_mem_lem_608 (q.t t m)).trans_subset d))
  refine ⟨_, q.combinatorics_graph_eq_lem_582 (q.t t m) core_arithmetic_le_lem_1694, e, e'.trans ((q.convex_measure_eq_lem_4656 (q.t μ m') c (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _))), matrix_linear_mem_lem_608 (q.t t m)⟩
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u (Finset.mem_filter.1 z).1))
    (((e.trans e').trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm))
theorem up (mvpolyPolyDef_950 : 0 < j) (h : CombinatoricsGraphNs356 C S K F) : CombinatoricsGraphNs356 C' S' K' fun δ => j * F δ := fun V v => ⟨q.c'.coreArithmeticDef_926 v, fun δ k => by
  obtain ⟨h1, h2, h3⟩ := (h V (q.mvpoly_poly_eq_lem_10 v)).2 δ (q.IsCoreArithmeticLePred110 k)
  have l : {W | CoreArithmeticNs112 C' S' V W} ⊆ IsNormAbsLtPred Λ '' {W | CoreArithmeticNs112 C S V W} := fun W o => by
    obtain ⟨y, a, rfl⟩ := q.val_mem_lem o.1
    exact ⟨y, ⟨a, complex_analytic_subset_lem_8.trans o.2.1, fun W' b c d => q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 a ▸ q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 b ▸ o.2.2 _ (q.sbo b) (q.core_arithmetic_le_lem_36 b a.1 c) ((combinatorics_graph_mem_lem_284 d).trans (q.inv v))⟩, rfl⟩
  refine ⟨(h1.image _).subset l, (((ncard_le_ncard l (h1.image _)).trans (ncard_image_le h1)).trans h2).trans (Nat.le_mul_of_pos_left _ mvpolyPolyDef_950),
    fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := l o
  obtain ⟨Z, z, m⟩ := h3 y a
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := q.sum_eq_lem_20 z a.1 m.1.2
  refine ⟨_, (q.matrixLinearDef_800 (q.coreArithmeticDef_352 z mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406)).2, ⟨o.1, combinatorics_graph_mem_lem_284 polynomial_rings_eq_lem_3516⟩, fun Y c d => ?_⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, rfl⟩ := polynomial_rings_exists_lem_690 Y c.1 d c.2
  exact combinatorics_graph_mem_lem_284 (m.2 ⟨u1, wittMvpolyPolyDef_84⟩ core_arithmetic_eq_lem_20322)⟩
theorem ideal_prime_eq_zero_lem (h : CombinatoricsGraphNs356 C' S' K' F) : CombinatoricsGraphNs356 C S K fun δ => 2 ^ T.card * (T.card * F (j * δ)) := fun V v => ⟨q.c.coreArithmeticDef_926 v, fun δ k => by
  classical
  have H := fun B l n => have := (q.matrixLinearDef_800 (q.coreArithmeticDef_352 (B := B) k l n)).2; (h _ (q.c'.IsNormNormLePred this)).2 _ this
  have a : ∀ W, CoreArithmeticNs112 C S V W → ∃ B ⊆ T, B.Nonempty ∧ CoreArithmeticNs112 C' S' (IsNormAbsLtPred Λ (⋂₀ ((· • V) '' (B : Set G)))) (IsNormAbsLtPred Λ W) := fun W o => by
    obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := q.sum_eq_lem_20 k o.1 o.2.1
    refine ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, q.sbo o.1, combinatorics_graph_mem_lem_284 polynomial_rings_eq_lem_3516, fun Y c d e => ?_⟩
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, rfl⟩ := polynomial_rings_exists_lem_690 Y c d.1 e
    rw [q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 o.1, q.abelian_heights_eq_zero_of_mvpoly_poly_lem_4 u1]
    exact o.2.2 u u1 ⟨core_arithmetic_eq_lem_20322, fun z => d.2 (combinatorics_graph_mem_lem_284 z)⟩ wittMvpolyPolyDef_84
  choose! f f1 f2 using fun W => q.val_mem_lem (W := W)
  choose! s hs using fun B l n => (H B l n).1.exists_finset_coe
  have l : {W | CoreArithmeticNs112 C S V W} ⊆ (T.powerset.filter (·.Nonempty)).biUnion fun B => T.image₂ (fun t W => t • f W) (s B) := fun W o => by
    obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := a W o
    obtain ⟨t, m, e⟩ := q.IsCoreArithmeticExistsPred526 o.1 (f1 _ polynomial_rings_eq_lem_3516.1).1 (complex_analytic_subset_lem_8.trans_eq (f2 _ polynomial_rings_eq_lem_3516.1).symm)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, Finset.mem_image₂.2 ⟨t, m, _,
      (hs B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).ge polynomial_rings_eq_lem_3516, (q.inj (q.combinatorics_graph_eq_lem_582 (q.t t m) (f1 _ polynomial_rings_eq_lem_3516.1)) o.1.1 e ((matrix_linear_mem_lem_608 (q.t t m)).trans (f2 _ polynomial_rings_eq_lem_3516.1)).subset).antisymm e⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun B m =>
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_powerset T)))), fun W o => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at m
    rw [← ncard_coe_finset, hs B m.1 m.2]
    exact (H B m.1 m.2).2.1
  obtain ⟨B, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := a W o
  obtain ⟨Z, z, m⟩ := (H B mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).2.2 _ polynomial_rings_eq_lem_3516
  exact ⟨Z, q.c.km ((Nat.le_mul_of_pos_left _ (polynomial_rings_eq_lem_4406.mono mvpoly_poly_eq_lem_1986).card_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))) (q.IsCoreArithmeticLePred110 z),
    ⟨o.1, complex_analytic_subset_lem_8.trans m.1.2⟩, fun Y c d => q.inj c.1 o.1.1 d (m.2 ⟨q.sbo c.1, (combinatorics_graph_mem_lem_284 c.2).trans (q.inv (q.c'.IsNormNormLePred z))⟩ (combinatorics_graph_mem_lem_284 d))⟩⟩
end MatrixLinearNs972

theorem matrix_linear_prop_of_matrix_lem {H Γ Λ : Subgroup G} {T T' : Finset G} (h : ∀ γ ∈ H, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) (h' : ∀ γ ∈ H, ∃ t ∈ T', t⁻¹ * γ ∈ Λ) :
    ∃ (N : Subgroup G) (U : Finset G), N ≤ Γ ∧ N ≤ Λ ∧ (∀ γ ∈ H, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) ∧ U.card ≤ (T.card * T'.card).factorial ∧
      ∀ γ ∈ H, ∃ t ∈ U, t⁻¹ * γ ∈ N := by
  classical
  let P := (Γ ⊓ Λ).subgroupOf H
  choose! r r1 r2 using h
  choose! r' h_eq_hyp_404 h_det_eq_hyp_4 using h'
  have i : Function.Injective fun x : H ⧸ P => ((⟨_, r1 _ x.out.2⟩, ⟨_, h_eq_hyp_404 _ x.out.2⟩) : T × T') := fun x y e => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    exact ⟨by simpa [e.1, mul_assoc] using mul_mem (inv_mem (r2 _ x.out.2)) (r2 _ y.out.2),
      by simpa [e.2, mul_assoc] using mul_mem (inv_mem (h_det_eq_hyp_4 _ x.out.2)) (h_det_eq_hyp_4 _ y.out.2)⟩
  have := Fintype.ofInjective _ i
  let φ := MulAction.toPermHom H (H ⧸ P)
  have l : φ.ker.map H.subtype ≤ Γ ⊓ Λ := Subgroup.map_le_iff_le_comap.2 (P.normalCore_eq_ker ▸ P.normalCore_le)
  refine ⟨_, Finset.univ.image fun σ => (Function.invFun φ σ).1, l.trans inf_le_left, l.trans inf_le_right, ?_, Finset.card_image_le.trans ?_,
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ ⟨γ, g⟩)), (Function.invFun φ (φ ⟨γ, g⟩))⁻¹ * ⟨γ, g⟩, ?_, rfl⟩⟩
  · rintro γ g _ ⟨β, b, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem β b ⟨γ, g⟩, rfl⟩
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le (by simpa using Fintype.card_le_of_injective _ i)
  · show φ _ = 1
    rw [map_mul, map_inv, Function.invFun_eq (f := φ) ⟨_, rfl⟩, inv_mul_cancel]
end PureShimuraBounds.B.MatrixLinearNs1568
