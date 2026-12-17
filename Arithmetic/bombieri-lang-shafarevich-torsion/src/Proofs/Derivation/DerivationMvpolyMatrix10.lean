import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65

noncomputable section

open MvPolynomial

namespace aux_sym_4033
namespace aux_sym_10759
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {n d r p : ℕ}

def aux_sym_5701 (A : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (Q : ValuationSubring E → E → ℕ → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → A) (b : A),
    (b ≠ 0 ∧ ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ β, ‖φ (a β)‖ ^ 2) ∧
      ∀ (O : ValuationSubring E) (w : E) (m : ℕ) (β : κ), O.valuation (w * (b : E) ^ m) ≤ O.valuation (a β : E) ^ m → Q O w m

theorem matrix_det_eq_of_ring_hom_lem {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (g : Fin p → Fin p → A) :
    f (Matrix.of g).det = (Matrix.of fun i j => f (g i j)).det := f.map_det _

theorem aux_sym_7565 (A A' : Subalgebra k E) (W : (A →ₐ[k] ℂ) → ℝ) (b : A) (N : E) (h0 : (b : E) * N ≠ 0) {q : ℕ} (y : Fin q → A)
    (B : ℝ) (hy : ∀ i, (y i : E) ∈ A') (hB : ∀ φ : A →ₐ[k] ℂ, W φ * ‖φ b‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2) :
    aux_sym_5701 A W fun O w m => (∀ a ∈ A', a ∈ O) → O.valuation (b * N) = 1 → O.valuation w ≤ O.valuation N ^ m := by
  refine ⟨Fin q, inferInstance, y, b, ⟨fun h => h0 (by simp [h]), B, hB⟩, fun O w m β h hO h1 => ?_⟩
  have h2 : O.valuation (w * (b : E) ^ m) ≤ 1 := h.trans (pow_le_one' ((O.valuation_le_one_iff _).2 (hO _ (hy β))) m)
  calc O.valuation w = O.valuation (w * (b : E) ^ m) * O.valuation N ^ m := by
        rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul O.valuation (b : E), h1, one_pow, mul_one]
    _ ≤ O.valuation N ^ m := mul_le_of_le_one_left' h2

theorem aux_decl_300 (aux_sym_6682 : derivationMvpolyMatrixDef_4) (ib : matrixDetComplexDef_66) {c : ℝ} {θ : aux_sym_7951 n → aux_sym_7951 n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)}
    (aux_sym_7426 : LinearMapComplexEuclideanStruct d r c θ) (e : AuxNs5078 n d) (l : Fin e.s) (A : Subalgebra k E) (δ : Fin p → Derivation k E E)
    (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : MvPolynomial (Fin n) A)
    (hG : G.IsHomogeneous d) (G₀ : MvPolynomial (Fin n) E) (e0 : map (A.val : A →+* E) G = G₀) (h0 : val G₀ (e.φ l) ≠ 0) :
    aux_sym_5701 A (aux_sym_18 θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (val G₀ (e.φ l)) = 1 → ∃ α : Fin p → AuxNs408 n,
      O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, B, hB⟩ := ib n d r p c θ e l aux_sym_7426
  obtain ⟨-, -, -, -, -, aux_sym_2697, -, -, -, h_step_21469⟩ := aux_sym_6682 n A G
  have aux_sym_6589 : val G₀ (e.φ l) = (val G (e.φ l) : A) := e0 ▸ (aux_sym_2697 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option (finsetDef_141 n d) → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → finsetDef_141 n d) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j))).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option (finsetDef_141 n d) × (Fin p → finsetDef_141 n d), inferInstance, fun x => u x.1 ^ a * μ x.2, val G (e.φ l) ^ p,
    ⟨pow_ne_zero _ fun h => h0 (by rw [aux_sym_6589, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB (map (φ : A →+* ℂ) G) (fun i => map (φ : A →+* ℂ) (aux_decl_520 (δ' i) G)) ‖φ (u o)‖ (hG.map _)
      (fun i => ((h_step_21469 k _).2.1 d hG).map _) (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
        rw [coeff_map]
        by_cases h : α ∈ finsetDef_141 n d
        · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
          rw [u1] at this
          exact this
        · rw [hG.coeff_eq_zero fun h' => h (by simpa [finsetDef_141, Finsupp.degree_eq_sum] using h'), map_zero, norm_zero]
          exact norm_nonneg _)
    have h2 : ∀ α : Fin p → finsetDef_141 n d,
        (Matrix.of fun i j => (map (φ : A →+* ℂ) (aux_decl_520 (δ' i) G)).coeff (α j)).det = φ (μ α) := fun α => by
      rw [hμ]
      refine Eq.trans ?_ (matrix_det_eq_of_ring_hom_lem (φ : A →+* ℂ) _).symm
      simp only [coeff_map, fun i => (h_step_21469 k (δ' i)).1]
    simp only [h2] at h1
    rw [(aux_sym_2697 ℂ (φ : A →+* ℂ)).2.2.2.1, mul_assoc] at h1
    rw [map_pow]
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_pow, norm_mul, norm_pow]
    ring
  · rintro O w m ⟨o, α⟩ h hO h1
    refine ⟨fun b => α b, ?_⟩
    have e1 : (μ α : E) = (Matrix.of fun b a => δ a (G₀.coeff (α b))).det := by
      rw [hμ, ← Matrix.det_transpose (Matrix.of fun b a => δ a (G₀.coeff (α b)))]
      refine (matrix_det_eq_of_ring_hom_lem (A.val : A →+* E) _).trans (congrArg Matrix.det ?_)
      ext i j
      exact (hδ _ _).trans (congrArg (δ i) (hc _).symm)
    have e2 : O.valuation (u o : E) ≤ 1 := (O.valuation_le_one_iff _).2 (by
      cases o with
      | none => rw [u0]; exact O.one_mem
      | some β => rw [u1, ← hc]; exact hO _)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow] at h
    rw [← aux_sym_6589, h1, one_pow, one_pow, mul_one, e1] at h
    exact h.trans (pow_le_pow_left' (mul_le_of_le_one_left' (pow_le_one' e2 a)) m)

omit [Algebra k ℂ] in
theorem ring_hom_eq_of_subalgebra_lem (A : Subalgebra k E) (h : GL (Fin n) E) (h1 : ∀ i j, h.val i j ∈ A) (h2 : ∀ i j, (h⁻¹).val i j ∈ A) :
    ∃ g : GL (Fin n) A, g.val.map (A.val : A →+* E) = h.val := by
  have inj : Function.Injective ((A.val : A →+* E).mapMatrix : Matrix (Fin n) (Fin n) A → _) :=
    Matrix.map_injective Subtype.val_injective
  exact ⟨⟨Matrix.of fun i j => ⟨_, h1 i j⟩, Matrix.of fun i j => ⟨_, h2 i j⟩,
    inj (by rw [map_mul, map_one]; exact h.mul_inv), inj (by rw [map_mul, map_one]; exact h.inv_mul)⟩, rfl⟩

omit [Algebra k ℂ] in
theorem aux_sym_303 {O : ValuationSubring E} (hO : Over k O) {x : k} (hx : x ≠ 0) : O.valuation (algebraMap k E x) = 1 := by
  refine ((O.valuation_le_one_iff _).2 (hO x)).antisymm ?_
  have := mul_le_of_le_one_right' (a := O.valuation (algebraMap k E x)) ((O.valuation_le_one_iff _).2 (hO x⁻¹))
  rwa [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one] at this

end aux_sym_10759

open aux_sym_10759 in
theorem aux_lem_11131 : AuxNs643 → auxDef_9113 → derivationMvpolyMatrixDef_4 → mvpolyCoeffDef_21 → intermediateFieldDerivationAlgHomDef_6 → AuxNs99 → aux_sym_368 → derivationComplexDef_3 → matrixDetComplexDef_66 →
    AuxNs1271 → auxDef_13230 → intermediateFieldDerivationMatrixDef_4 → derivationAlgHomSubalgebraDef_2 → Core := by
  intro hm aux_sym_2758 aux_sym_6682 gi aux_sym_572 st aux_sym_6979 pi ib aux_sym_3044 sp aux_sym_4565 aux_sym_2220 n d p k E J _ _ _ _ _ τ δ F h hd hp fg tb hδ hF aux_sym_10448 inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, c, θ, aux_sym_7426⟩ := hm n d (by omega)
  obtain ⟨e⟩ := aux_sym_2758 n d
  have aux_sym_7769 : ∀ (A : Type) [CommRing A] [Algebra k A] (G : MvPolynomial (Fin n) A) (D : Derivation k A A) α,
      (aux_decl_520 D G).coeff α = D (G.coeff α) := fun A _ _ G D => ((aux_sym_6682 n A G).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨h_step_46182, f₇, h₇⟩ := aux_sym_3044 n d r p c θ k E F aux_sym_7426 (by omega) hF aux_sym_10448
  obtain ⟨h_step_56182, h_step_2270, h₈⟩ := sp n d p k E F (fun a => aux_decl_520 (δ a) F) (by omega) hF aux_sym_10448 fun v Y aux_sym_6589 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    have z := inj (∑ a, v a • δ a) Y (Eq.trans (MvPolynomial.ext _ _ fun α => by
      rw [aux_sym_7769, ap, coeff_sum]
      simp only [coeff_smul, aux_sym_7769, smul_eq_mul]) aux_sym_6589)
    funext b
    have := ap (τ b)
    rw [z] at this
    simpa [hδ] using this.symm
  obtain ⟨q, A', ε, D, z, lc, aux_sym_5928⟩ := aux_sym_4565 k E p τ h_step_46182 fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((aux_sym_572 k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, aux_sym_5055, fr, hT, δ', aux_sym_5513⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin n × Fin n => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_step_56182) δ fg
    ((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union h_step_2270)
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, aux_sym_9222⟩, aux_sym_8421⟩, aux_sym_9739⟩, aux_sym_7625⟩, aux_sym_1493⟩, t8⟩ := hT
  obtain ⟨F', aux_sym_8653⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, aux_sym_9739 hx⟩, rfl⟩
  have hF' : F'.IsHomogeneous d := IsHomogeneous.of_map (f := (A.val : A →+* E)) Subtype.val_injective (aux_sym_8653 ▸ hF)
  obtain ⟨aux_sym_8008, ind⟩ := h₈ A F' (fun a => aux_decl_520 (δ' a) F') t8 aux_sym_8653 fun a => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, aux_sym_7769, aux_sym_7769, ← aux_sym_8653, coeff_map]
    exact aux_sym_5513 _ _
  choose h' aux_sym_8600 using fun j => ring_hom_eq_of_subalgebra_lem A (h j) (fun a b => aux_sym_7625 (j, a, b)) fun a b => aux_sym_1493 (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0}, aux_sym_5701 A (aux_sym_18 θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (subst (h x.1.1).val F).coeff α ∈ O) → O.valuation (val (subst (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → AuxNs408 n, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((subst (h x.1.1).val F).coeff (α b))).det ^ m) := by
    rintro (ν | ⟨⟨j, l⟩, hx⟩)
    · obtain ⟨q', y, B, hy, hB⟩ := h₇ (A' ν) A (ε ν) (D ν) δ' (Matrix.of fun b a => ⟨_, aux_sym_9222 (ν, b, a)⟩) F' (lc ν).1
        (hg ν ▸ Algebra.adjoin_le (t1 ν)) (t2 ν) aux_sym_8653 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [aux_sym_5513]; rfl)
      have aux_sym_7311 : (Matrix.of fun b i => D ν b (z ν i) / z ν i).det =
          ((Matrix.of fun b a => (⟨_, aux_sym_9222 (ν, b, a)⟩ : A)).det : A) * (Matrix.of fun b a => δ a (z ν b) / z ν b).det := by
        rw [← Matrix.det_transpose (Matrix.of fun b a => δ a (z ν b) / z ν b)]
        refine Eq.trans ?_ (congrArg (· * _) (matrix_det_eq_of_ring_hom_lem (A.val : A →+* E) _).symm)
        rw [← Matrix.det_mul]
        congr 1
        ext b i
        rw [Matrix.of_apply, ex, Matrix.mul_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
      have := aux_sym_7565 A (A' ν) _ _ _ (aux_sym_7311 ▸ (lc ν).2.2) y B hy hB
      rw [← aux_sym_7311] at this
      exact this
    · have := aux_decl_300 aux_sym_6682 ib aux_sym_7426 e l A δ δ' aux_sym_5513 (subst (h' j).val F') ((aux_sym_6682 n A F').2.2.1 _ d hF') (subst (h j).val F)
        (by rw [((aux_sym_6682 n A F').2.2.2.2.2.1 E _).1, aux_sym_8600, aux_sym_8653]) hx
      rw [pi n d r p c θ k A δ' F' (h' j) aux_sym_7426 hF' aux_sym_8008] at this
      exact this
  choose κ h_step_49178 a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.s // val (subst (h x.1).val F) (e.φ x.2) ≠ 0})
  obtain ⟨m, s, m0, s0, hs⟩ := aux_sym_2220 k E _ p A (fun i => ⟨τ i, aux_sym_8421 i⟩) δ' (aux_sym_18 θ δ' F') κ a b hp aux_sym_5055 tb
    (fun i j => Subtype.ext (by
      rw [aux_sym_5513, hδ]
      split_ifs <;> rfl)) (fun i => ⟨δ i, aux_sym_5513 i⟩) (aux_sym_6979 n d r p c θ k A δ' F' aux_sym_7426.toComplexNormStruct3 hF' aux_sym_8008 ind) hb
  refine ⟨m, s, m0, s0, fun O hO i => ?_⟩
  have aux_sym_5086 : ((aux_sym_62 (fun i => (⟨τ i, aux_sym_8421 i⟩ : A)) i : A) : E) = aux_sym_62 τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [aux_sym_5086] at hq
  refine ⟨?_, fun j aux_sym_1573 => ?_⟩
  · obtain ⟨ν, u, v⟩ := aux_sym_5928 O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (gi n d e E O _ ((aux_sym_6682 n E F).2.2.1 _ d hF) (by
      rw [← map_natCast (algebraMap k E)]
      exact aux_sym_303 hO (Nat.cast_ne_zero.2 (by omega)))).1 aux_sym_1573
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end aux_sym_4033
