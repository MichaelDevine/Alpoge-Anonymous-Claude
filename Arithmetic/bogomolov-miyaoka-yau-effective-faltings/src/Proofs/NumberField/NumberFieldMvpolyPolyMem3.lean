module
public import Proofs.NumberField.NumberFieldMvpolyPoly53
public import Proofs.NumberField.NumberFieldPolySubmodule2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace82
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq41
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe16
public import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq3
public import Proofs.Polynomial.PolyRingHomSubalgebra

@[expose] public section

noncomputable section

open NumberField Polynomial aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs2579

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem aux_lem_304 (q : ℚ) : (fun o => (q : F o)) ∈ AuxNs2579 F H := by
  have h1 := intCast_mem (AuxNs2579 F H) q.num
  have h2 := aux_lem_242 (_root_.natCast_mem (AuxNs2579 F H) q.den)
  convert (AuxNs2579 F H).mul_mem h1 h2 using 1
  funext o
  simp [Rat.cast_def, div_eq_mul_inv]

theorem mvpoly_aeval_mem_lem_15 {ι : Type} (b : ι → ∀ o, F o) (hb : ∀ i, b i ∈ AuxNs2579 F H) (p : MvPolynomial ι ℚ) :
    (fun o => MvPolynomial.aeval (fun i => b i o) p) ∈ AuxNs2579 F H := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    convert aux_lem_304 (F := F) (H := H) q using 1
    funext o
    simp
  | add p q hp hq =>
    convert (AuxNs2579 F H).add_mem hp hq using 1
    funext o
    simp
  | mul_X p i hp =>
    convert (AuxNs2579 F H).mul_mem hp (hb i) using 1
    funext o
    simp

theorem coeff_mem_lem_41 (D : (AuxNs2579 F H)[X]) (N i : ℕ) :
    (fun o => (polyDef_12 N (D.map (aux_sym_42 o))).coeff i) ∈ AuxNs2579 F H := by
  refine aux_mem_lem_2311 (α := Fin (D.natDegree + 1) × Fin (D.natDegree + 1))
    (fun aux_sym_1303 => ⟨fun o => (D.coeff aux_sym_1303.1).1 o * ((D.coeff aux_sym_1303.2).1 o)⁻¹,
      (AuxNs2579 F H).mul_mem (D.coeff aux_sym_1303.1).2 (aux_lem_242 (D.coeff aux_sym_1303.2).2)⟩) fun o => ?_
  rw [polyDef_12, coeff_X_pow_mul', coeff_mul_C]
  split_ifs with h
  · by_cases hk : i - (N - (D.map (aux_sym_42 o)).natDegree) ≤ D.natDegree
    · refine Or.inr ⟨(⟨_, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (aux_sym_42 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, coeff_map]
      rfl
    · refine Or.inl ?_
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (not_le.1 hk)), zero_mul]
  · exact Or.inl rfl

theorem coeff_mem_of_poly_lem_5 {r : ℕ} (B : ∀ o, (F o)[X]) (hB : ∀ o, (B o).Monic) (hr : ∀ o, (B o).natDegree = r)
    (hc : ∀ i, (fun o => (B o).coeff i) ∈ AuxNs2579 F H) :
    (∀ j, (fun o => (polyDef_189 r (B o)).coeff j) ∈ AuxNs2579 F H) ∧
      ∀ i, (fun o => polyEvalDef_6 r (B o) i) ∈ AuxNs2579 F H := by
  obtain ⟨p, a, hpa⟩ := mvpoly_poly_eq_lem_84 r
  refine ⟨fun j => ?_, fun i => ?_⟩
  · convert mvpoly_aeval_mem_lem_15 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (p j) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).1 j
  · convert mvpoly_aeval_mem_lem_15 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (a i) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).2 i

end AuxNs2579

theorem aux_iff_lem_1528 {N : ℕ} (p : Fin N → Fin N → Prop) :
    ∃ (r : ℕ) (first : Fin r → Fin N), ∀ (K : Type) (v : Fin N → K), (∀ i j, p i j ↔ v i = v j) →
      Function.Injective (fun k => v (first k)) ∧ ∀ i, ∃ k, v (first k) = v i := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter fun i => ∀ j, p j i → i ≤ j
  refine ⟨T.card, fun k => (T.equivFin.symm k).1, fun K v aux_sym_6589 => ⟨fun k k' h_step_3248 => ?_, fun i => ?_⟩⟩
  · have h1 := (Finset.mem_filter.1 (T.equivFin.symm k).2).2
    have h2 := (Finset.mem_filter.1 (T.equivFin.symm k').2).2
    have hle := h2 _ ((aux_sym_6589 _ _).2 h_step_3248)
    have aux_sym_1561 := h1 _ ((aux_sym_6589 _ _).2 h_step_3248.symm)
    exact T.equivFin.symm.injective (Subtype.ext (le_antisymm aux_sym_1561 hle))
  · have aux_sym_8036 : (Finset.univ.filter fun j => p j i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (aux_sym_6589 i i).2 rfl⟩⟩
    set j := (Finset.univ.filter fun j => p j i).min' aux_sym_8036
    have hj : p j i := (Finset.mem_filter.1 (Finset.min'_mem _ aux_sym_8036)).2
    have h_step_23378 : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j' hj' => Finset.min'_le (Finset.univ.filter fun j => p j i) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (aux_sym_6589 _ _).2 (((aux_sym_6589 _ _).1 hj').trans ((aux_sym_6589 _ _).1 hj))⟩)⟩
    refine ⟨T.equivFin ⟨j, h_step_23378⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (aux_sym_6589 _ _).1 hj

namespace aux_sym_2482

variable {g d c : ℕ} {X : aux_sym_2482 g d} {α : Type} [Fintype α] {e : α → X.K} {la : Fin 3 → α → Fin (c + 1)}
  {G : X.F[X][Y]}

theorem AuxNs6201.poly_eq_lem_189 (hg : 2 ≤ g) (h : X.AuxNs6201 e la G) :
    (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) G)).Monic ∧
      (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) G)).natDegree = 2 * (8 * g - 8) ^ 2 := by
  have hc : AuxNs5568 _ _ _ := h
  obtain ⟨-, aux_sym_6184, h_step_14542, -⟩ := hc.aux_sym_3472.poly_alg_hom_ne_zero_lem_18 (h.poly_eq_lem_2 hg) (h.aux_sym_7283 hg) rfl
  exact ⟨aux_sym_6184, h_step_14542⟩

theorem AuxNs6201.alg_hom_aeval_le_lem (hg : 2 ≤ g) (h : X.AuxNs6201 e la G) {ι : Type} {a : ι → X.F}
    (ha : ∀ i, ∃ k, a k = polyEvalDef_6 (2 * (8 * g - 8) ^ 2)
      (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) G)) i) :
    AuxNs5820 (2 * (8 * g - 8) ^ 2).factorial
        (polyDef_189 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) G))) ∧
      ∀ t : X.L, t = algebraMap X.K X.L (aeval (auxDef_2065 (auxDef_11738 e la))
        (polyDef_189 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) G)))) →
      ∀ P : aux_sym_360 X.aux_sym_354 X.L, P.1 (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la))) ≤ 1 →
        (∀ i, P.ev t ≠ algebraMap X.F X.aux_sym_354 (a i)) → P.aux_sym_61 (t - algebraMap X.aux_sym_354 X.L (P.ev t)) = 1 := by
  have hc : AuxNs5568 _ _ _ := h
  have hp := hc.aux_sym_3472
  rw [show auxDef_2065 (fun i => algebraMap X.K X.L (auxDef_11738 e la i)) = algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la))
      from (map_div₀ _ _ _).symm,
    show auxDef_13601 (fun i => algebraMap X.K X.L (auxDef_11738 e la i)) = algebraMap X.K X.L (auxDef_13601 (auxDef_11738 e la))
      from (map_div₀ _ _ _).symm] at hp
  obtain ⟨-, -, -, h_step_1237, h_step_28935, hspec⟩ := hp.poly_alg_hom_ne_zero_lem_18 (h.poly_eq_lem_2 hg) (h.aux_sym_7283 hg) rfl
  refine ⟨of_poly_lem_180 h_step_1237 h_step_28935, fun t ht P hx ha' => ?_⟩
  have h_step_49339 : (G.map (mapRingHom (algebraMap X.F X.aux_sym_354))).natDegree = 8 * g - 8 := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.aux_sym_354).injective), h.poly_eq_lem_2 hg]
  have hae : aeval (algebraMap X.K X.L (auxDef_2065 (auxDef_11738 e la)))
      ((polyDef_189 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) G))).map
        (algebraMap X.F X.aux_sym_354)) = t := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ht]
  have key := hp.alg_hom_aeval_eq_of_poly_lem_3 (a := fun i => algebraMap X.F X.aux_sym_354
    (polyEvalDef_6 (2 * (8 * g - 8) ^ 2) (polyDef_12 (2 * (8 * g - 8) ^ 2) (polyDef_142 (8 * g - 8) G)) i))
    (fun b hb => hspec b (by rwa [h_step_49339] at hb)) hx (fun i => by
      obtain ⟨k, hk⟩ := ha i
      rw [hae, ← hk]
      exact ha' k)
  rw [hae] at key
  exact key.2.2

end aux_sym_2482

theorem aux_sym_2482.eq_of_poly_alg_hom_lem_2 {s : AuxNs1294} {d : ℕ} {X : aux_sym_2482 s.σ.g d}
    {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (γ : s.σ.Γ → aux_sym_6503 s.σ.g d) (h_step_206 : ∀ c, ∃ G, X.AuxNs6201 e (γ c) G)
    {G₀ G₁ : X.F[X][Y]} (h₀ : X.AuxNs6201 e (γ s.σ.aux_decl_918) G₀) (h₁ : X.AuxNs6201 e (γ (s.σ.base 1)) G₁)
    (hcov : X.AuxNs295 e (γ (s.σ.base 0)) (γ (s.σ.base 1)) G₀ G₁)
    (h_step_32982 : ∀ P : aux_sym_360 X.aux_sym_354 X.L,
      P.aux_sym_61 (algebraMap X.K X.L (auxDef_11738 e (γ s.σ.aux_decl_918) 0)) + X.aux_sym_7840 P ≤ 1)
    (hd : s.β.d = (2 * (8 * s.σ.g - 8) ^ 2).factorial) (hr : 2 ≤ s.β.r) {a : Fin s.β.r → X.F}
    (ha : Function.Injective a)
    (aux_sym_1515 : ∀ i, ∃ k, a k = polyEvalDef_6 (2 * (8 * s.σ.g - 8) ^ 2)
      (polyDef_12 (2 * (8 * s.σ.g - 8) ^ 2) (polyDef_142 (8 * s.σ.g - 8) G₀)) i)
    (h_step_20624 : ∀ l (hl : l ∉ X.S), ∃ c c' : s.σ.Γ, X.polyAlgHomAevalDef_19 e (X.place l hl) (γ c) (γ c')) :
    ∃ C : AuxNs3311 γ X e, C.π = polyDef_189 (2 * (8 * s.σ.g - 8) ^ 2)
      (polyDef_12 (2 * (8 * s.σ.g - 8) ^ 2) (polyDef_142 (8 * s.σ.g - 8) G₀)) ∧ C.a = a := by
  classical
  choose G hG using h_step_206
  have hG₀ : G (s.σ.base 0) = G₀ := (hG _).aux_lem_11925.aux_lem_392 h₀.aux_lem_11925
  have hG₁ : G (s.σ.base 1) = G₁ := (hG _).aux_lem_11925.aux_lem_392 h₁.aux_lem_11925
  obtain ⟨h_step_16576, h_step_42392⟩ := h₀.alg_hom_aeval_le_lem s.σ.two_le aux_sym_1515
  refine ⟨⟨G, polyDef_189 (2 * (8 * s.σ.g - 8) ^ 2)
      (polyDef_12 (2 * (8 * s.σ.g - 8) ^ 2) (polyDef_142 (8 * s.σ.g - 8) G₀)), a,
    fun l => if hl : l ∈ X.S then (s.σ.aux_decl_918, s.σ.aux_decl_918) else
      ((h_step_20624 l hl).choose, (h_step_20624 l hl).choose_spec.choose), hG, ?_, h_step_32982, ?_, hr, ha, h_step_42392, fun l hl => ?_⟩,
    rfl, rfl⟩
  · rw [hG₀, hG₁]
    exact hcov
  · rw [hd]
    exact h_step_16576
  · simp only [hl, ↓reduceDIte]
    exact (h_step_20624 l hl).choose_spec.choose_spec

end aux_sym_5167.aux_sym_3096
