import Proofs.NumberField.NumberFieldMatrixTrace13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix19

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2832.aux_sym_7288 (aux_sym_10014 aux_sym_9860 complexDef_631 aux_sym_638 ht aux_sym_7939 auxDef_6)
open aux_sym_2859 (aux_decl_845 aux_sym_3395)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem card_le_of_number_field_complex_lem (h0 : auxDef_6) {κ : Type} [Fintype κ] {k : aux_sym_7288.AuxStruct297} [NumberField k] {x : κ → ℂ} (ne : x ≠ 0) {y : κ × κ → k}
    (hy : ∀ i, (y i : ℂ) = aux_sym_638 x i) : 0 ≤ ht y ∧ complexDef_631 (aux_sym_638 x) ≤ 2 * Fintype.card (κ × κ) * ht y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨(Real.sInf_nonneg fun t h => ((h0.1 _ x).1 t h).2).trans ((h0.1 _ x).2.2.2 k y ne hy).1,
    ((h0.1 _ (aux_sym_638 x)).2.2.2 k (fun p => y p.1 / y p.2) (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩) fun p => by
      rw [IntermediateField.coe_div, hy, hy]; rfl).1.trans ?_⟩
  rw [ht, ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun p => Height.logHeight₁ (y p.1) + Height.logHeight₁ (y p.2))
    fun p _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · rw [div_eq_mul_inv, ← Height.logHeight₁_inv (y p.2)]
    exact Height.logHeight₁_mul_le _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

theorem number_field_finrank_le_lem_37 (h0 : auxDef_6) (h1 : AuxNs474) {M : ℕ} {𝒯} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) : ∃ a : ℕ, ∀ (T : aux_sym_3628 (g + r)) (k : aux_sym_7288.AuxStruct297) [NumberField k]
    y (γ : aux_sym_5458 (g + r)) (X : ℕ), aux_sym_7939 M T k y → AuxNs3229 γ → aux_sym_47 γ.1 T ∈ aux_sym_10858 g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', finrankDef_28 M (aux_sym_47 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨e, e0, aux_sym_1403⟩ := aux_sym_9404.mono
  refine ⟨e + 2 * Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M), fun T k _ y γ X ⟨hT, aux_sym_10749, hy⟩ hγ hT' hX => ?_⟩
  obtain ⟨π, ζ, aux_sym_7014, -, aux_sym_1403⟩ := aux_sym_1403 γ hγ
  obtain ⟨s, -, aux_sym_1403⟩ := aux_sym_1403 T hT
  replace aux_sym_1403 : ∀ i, ∃ j, co M (aux_sym_47 γ.1 T) i = s * ζ j * co M T j := fun i =>
    ⟨(i.1, (π i.1).symm i.2), by rw [← aux_sym_1403, Equiv.apply_symm_apply]⟩
  choose ρ aux_sym_1403 using aux_sym_1403
  obtain ⟨c, hc⟩ := (aux_sym_9404.off _ hT').2 none
  have n1 := mul_ne_zero_iff.1 (aux_sym_1403 _ ▸ hc)
  have ne : co M T ≠ 0 := Function.ne_iff.2 ⟨_, n1.2⟩
  have q : ∀ i j, co M (aux_sym_47 γ.1 T) i / co M (aux_sym_47 γ.1 T) j = ζ (ρ i) / ζ (ρ j) * aux_sym_638 (co M T) (ρ i, ρ j) := fun i j => by
    rw [aux_sym_1403, aux_sym_1403, mul_assoc, mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul n1.1), mul_div_mul_comm, aux_sym_638]
  obtain ⟨k', _, le, hz, d⟩ := finrank_le_lem_22 k e0
  have : NeZero e := ⟨e0.ne'⟩
  have aux_sym_5578 : ∀ j, ζ j ∈ k' := fun j => by
    obtain ⟨i, -, h⟩ := (aux_lem_30912 e0).eq_pow_of_pow_eq_one (aux_sym_7014 j)
    exact h ▸ pow_mem hz i
  have rk : aux_sym_9152 k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨aux_sym_3129, b⟩ := card_le_of_number_field_complex_lem h0 ne hy
  have aux_sym_6691 := ((h1.1 _ _ (aux_sym_638 (co M (aux_sym_47 γ.1 T))) _ 0 (aux_lem_17471 fun p => ⟨_, e, _, e0.ne', by
    rw [div_pow, aux_sym_7014, aux_sym_7014, div_one], q p.1 p.2⟩)).2 (of_complex_lem_357 h0 rk ne) (Function.ne_iff.2 ⟨((none, c), (none, c)),
      div_ne_zero hc hc⟩)).2
  replace d : (Module.finrank ℚ k' : ℝ) ≤ e * Module.finrank ℚ k := by exact_mod_cast d
  refine ⟨aux_sym_3129, k', hT', inferInstance, le aux_sym_10749, fun i j => q i j ▸ mul_mem (div_mem (aux_sym_5578 _) (aux_sym_5578 _)) (le (rk _ _)), ?_⟩
  push_cast at aux_sym_6691 ⊢
  have p1 := Nat.cast_nonneg (α := ℝ) e
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (aux_sym_3063 g r M × aux_sym_3063 g r M))
  have aux_sym_838 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  clear * - p1 p2 aux_sym_838 b aux_sym_6691 d aux_sym_3129 hX
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX p1, mul_le_mul_of_nonneg_left hX p2, mul_nonneg p1 aux_sym_3129,
    mul_nonneg p2 aux_sym_3129, mul_nonneg p1 aux_sym_838, mul_nonneg p2 aux_sym_838]

theorem card_le_lem_110 {p q : aux_sym_2832.aux_sym_8656 g r ℝ} {a b : ℝ} (hp : ∀ i j, |p i j| ≤ a) (hq : ∀ i j, |q i j| ≤ b) (i j : Fin r) :
    |(pᵀ * J (Fin g) ℝ * q) i j| ≤ Fintype.card (aux_sym_6975 g) ^ 2 * (a * b) :=
  (card_le_lem_32 (f := (pᵀ * J (Fin g) ℝ) i) (fun l => card_le_lem_32 (f := pᵀ i) (g := fun m => J (Fin g) ℝ m l) (b := 1)
    (fun m => hp m i) fun m => by
      rcases l with l | l <;> rcases m with m | m <;> simp [J, one_apply] <;> split_ifs <;> simp)
    fun l => hq l j).trans_eq (by ring)

theorem card_le_lem_149 {c : ℝ} {T : aux_sym_3628 (g + r)} (h : auxDef_12497 c T) {q p : ℕ} (q0 : 0 < q) {v : aux_sym_2832.aux_sym_8656 g r ℤ} (aux_sym_6589 : ∀ i j, |v i j| ≤ p)
    (i j : Fin r) : |(aux_decl_399 T (aux_sym_8277 q v) i j).re| ≤ (1 + Fintype.card (aux_sym_6975 g) ^ 2 * p : ℕ) := by
  have b : ∀ i j, |aux_sym_4062 (aux_sym_8277 q v) i j| ≤ p := fun i j => by
    rw [show aux_sym_4062 (aux_sym_8277 q v) i j = (q : ℝ)⁻¹ * v i j by simp [aux_sym_4062, aux_sym_8277], abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q0))).trans
      (by exact_mod_cast aux_sym_6589 i j)
  have a1 := abs_le.1 (card_le_lem_110 b h.2.2.1 i j)
  have a2 := abs_le.1 (card_le_lem_110 h.2.2.1 b i j)
  have a3 := abs_le.1 (h.2.2.2 i j)
  rw [show (aux_decl_399 T (aux_sym_8277 q v) i j).re = (aux_sym_9323 T i j).re + 2⁻¹ * (((aux_sym_4028 T)ᵀ * J (Fin g) ℝ * aux_sym_4062 (aux_sym_8277 q v)) i j -
    ((aux_sym_4062 (aux_sym_8277 q v))ᵀ * J (Fin g) ℝ * aux_sym_4028 T) i j) from rfl, abs_le]
  push_cast
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem of_submodule_lem_14 {U : Submodule ℚ (AuxNs196 g ℚ)} {X : ℝ} {Y : ℕ} (h : aux_sym_2859.aux_sym_270 (U : Set (AuxNs196 g ℚ)) X) (le : X ≤ Y) : AuxNs4273 U Y :=
  fun _ hx => Submodule.span_mono (fun _ h => And.intro h.1 (h.2.imp fun _ h =>
    And.intro (fun i j => by exact_mod_cast (h.2 i j).trans le) h.1.symm)) (h hx)

theorem aux_lem_18543 (x : Ext) {γ : aux_sym_5458 (g + r)} (hγ : AuxNs3229 γ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {N : ℕ}
    (h : AuxNs4273 (aux_sym_10014 ⊥ (aux_sym_47 γ.1 T)).toSubmodule N) : aux_sym_1601 (aux_sym_10014 ⊥ T) N := by
  obtain ⟨f, -, -, ⟨-, aux_sym_1112, -, -, aux_sym_8362, aux_sym_4723, -⟩, -⟩ := x
  have aux_sym_9366 := ((aux_sym_1112 g r).2.2.1 γ hγ).1
  have u := SymplecticGroup.symplectic_det aux_sym_9366.1
  have c := aux_lem_9751 aux_sym_8362 aux_sym_4723 aux_sym_9366 ((aux_sym_4723 g r _ aux_sym_9366).2.2.1 ⊥ T hT)
  rw [← (f.hL2 _).1] at c
  refine ((aux_sym_4723 g r _ (aux_sym_4723 g r _ aux_sym_9366).1).2.2.2 (aux_sym_10014 ⊥ (aux_sym_47 γ.1 T)) _ fun A => ?_).1 γ⁻¹ (inv_eq_left_inv (by
    rw [← aux_sym_7320.T.aux_sym_2869, ← Submonoid.coe_mul, inv_mul_cancel]; exact aux_sym_7320.T.aux_eq_lem_9282)) N ⟨1, fun j => one_mulVec _,
      h.trans (Submodule.span_mono fun A h => And.intro h.1 (h.2.imp fun B h => And.intro h.1 ?_))⟩
  · refine Iff.trans ?_ (c _).symm
    simp only [nonsing_inv_nonsing_inv _ u, mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    rfl
  · rw [inv_one, show aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 from aux_sym_7320.T.aux_eq_lem_9282, one_mul, mul_one]
    exact h.2

theorem aux_lem_20865 : auxDef_10745 := by
  intro x h0 h1 aux_sym_3362 beta c2 aux_sym_642 aux_sym_1047 aux_sym_3486 aux_sym_10153 g
  have f := x.fr
  obtain ⟨m1, aux_sym_1112, aux_sym_9946, -, aux_sym_8362, aux_sym_4723, -⟩ := x.aux_sym_2765
  obtain ⟨c, c0, red⟩ := f.aux_sym_5178 g
  refine aux_lem_6749 (aux_lem_9112 (aux_lem_9112 (aux_sym_10153 g c c0) (beta g)) (x.b.2.2.2.1 g)) ?_
  rintro M - ⟨⟨aux_sym_10153, beta⟩, c', 𝒯, aux_sym_1573⟩ r
  obtain ⟨a, pr⟩ := number_field_finrank_le_lem_37 h0 h1 (x.b.2.2.2.2.1 g r M c' 𝒯 aux_sym_1573)
  obtain ⟨e₁, aux_sym_10153⟩ := aux_sym_10153 r
  obtain ⟨e₂, c2⟩ := c2 g r
  obtain ⟨e₃, beta⟩ := beta r
  obtain ⟨e₄, aux_sym_3362⟩ := aux_sym_3362 (r * r)
  obtain ⟨e₅, aux_sym_3486⟩ := aux_sym_3486 g r
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (aux_sym_6975 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ := aux_sym_207.aux_lem_29 (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW aux_sym_5944 hY hp; fun_prop)
  refine ⟨e, fun T k _ y hy => ?_⟩
  obtain ⟨γ, hγ, hr⟩ := (aux_sym_9946 g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨aux_sym_3129, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, aux_lem_18543 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr aux_sym_3129 aux_sym_1573 red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize aux_sym_47 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace aux_sym_5944 := congrFun aux_sym_5944 X
  replace hW := congrFun hW X
  beta_reduce at hp hY aux_sym_5944 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, aux_sym_8407, aux_sym_6691, aux_sym_5404, mU⟩ := aux_sym_10153 T' k' X hr hk
  clear aux_sym_10153
  rw [← hp] at aux_sym_8407 aux_sym_5404
  replace aux_sym_6691 : ∀ i j, |v₀ i j| ≤ p := fun i j => (aux_sym_6691 i j).trans_eq (by exact_mod_cast hp.symm)
  have aux_sym_1632 : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p aux_sym_5404
  obtain ⟨n, n0, aux_sym_8874, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (of_matrix_lem_315 aux_sym_5404 (by omega))
    (aux_lem_5212 f.aux_sym_2854 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, aux_sym_7216, hK⟩ := finrank_card_le_lem_2 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * aux_decl_399 T' (aux_sym_8277 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := aux_sym_3362 K Z _ (Nat.cast_le.2 (aux_sym_7216.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta aux_sym_3362 hK aux_sym_7216
  obtain ⟨q', s₀, L, aux_sym_1323, d1, d2, d3, aux_sym_3102⟩ := c2 (aux_decl_399 T' (aux_sym_8277 q v₀)) W n n0 (by omega) (((aux_sym_9946 g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (card_le_lem_149 hr q0 aux_sym_6691 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := aux_sym_1047 g r _ 𝔩 U L hl ⟨((f.aux_sym_2854 g).2.2.2.2 _ hr.2.1.1).1.2.1, aux_sym_3102.2.1, mU.1, aux_sym_3102.2.2.1⟩
  obtain ⟨𝔢, h_step_2810⟩ : ∃ 𝔢 : Submodule ℚ (AuxNs196 g ℚ), (𝔢 : Set (AuxNs196 g ℚ)) = aux_decl_845 (-aux_sym_822 (aux_sym_358 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (aux_sym_212 (aux_sym_9078.aux_decl_364 (aux_sym_358 T')))), Set.ext fun a => (aux_iff_lem_1634 f hr.2.1.1 a).symm⟩
  rw [← h_step_2810] at A2 s2
  refine aux_sym_3486 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (of_submodule_lem_14 s1' aux_sym_1632) (of_submodule_lem_14 s2 aux_sym_1632) (of_matrix_lem_315 aux_sym_5404 (by omega))
    (of_matrix_lem_315 d3 (by omega)) q0 (by omega) aux_sym_1323 (by omega) (fun i j => (aux_sym_6691 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [aux_sym_8277, aux_sym_1323.ne'] using aux_sym_3102.1.apply i j
  · rw [aux_sym_10014, aux_lem_18736 m1]
    exact (aux_lem_9751 aux_sym_8362 aux_sym_4723 (aux_lem_4942 aux_sym_1112 _ aux_sym_3102.1) (aux_sym_642 g r T' hr.1 _ U _ L mU aux_sym_3102) A).trans (A2 _)

end aux_sym_2832.aux_sym_2594
