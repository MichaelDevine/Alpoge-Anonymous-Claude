import Proofs.General.AuxDefs6
import Proofs.Derivation.DerivationMvpolyMatrix10

noncomputable section

open MvPolynomial aux_sym_4033
open aux_sym_4033.aux_sym_10759 (aux_sym_5701 matrix_det_eq_of_ring_hom_lem aux_sym_7565 ring_hom_eq_of_subalgebra_lem)

namespace aux_sym_7646
namespace aux_sym_10759
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {s N n d p : ℕ}

theorem aux_decl_727 (tb : submoduleCoeffDef_2) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : aux_sym_6570 s N A) :
    aux_sym_10091 f (aux_sym_6351 d F) = aux_sym_6351 d (map f F) := by
  obtain ⟨⟨e, -, he⟩, -⟩ := tb s N d
  exact _root_.funext fun β => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (by rw [he, he, coeff_map])

theorem aux_decl_300 (aux_sym_6682 : derivationMvpolyMatrixDef_5) (ib : matrixDetComplexDef_66) {a₀ b₀ : ℕ} {c : ℝ} {θ : aux_sym_318 N (AuxStruct7 s N d)}
    (aux_sym_7426 : ComplexNormStruct3 n d a₀ b₀ c θ) (e : AuxNs5078 s N (N - (n + 1)) d) (l : Fin e.t) (A : Subalgebra k E) [Algebra.FiniteType k A]
    (δ : Fin p → Derivation k E E) (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : aux_sym_6570 s N A)
    (hG : auxDef_4469 d G) (aux_sym_425 : auxDef_2101 n d a₀ b₀ (aux_sym_6351 d G)) (G₀ : aux_sym_6570 s N E) (e0 : map (A.val : A →+* E) G = G₀)
    (h0 : mvpolyRingHomCoeffDef G₀ (e.φ l) ≠ 0) :
    aux_sym_5701 A (aux_sym_18 d θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (mvpolyRingHomCoeffDef G₀ (e.φ l)) = 1 →
      ∃ α : Fin p → aux_sym_384 s N →₀ ℕ, O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, a', B, hB⟩ := ib s N n d a₀ b₀ p c θ e aux_sym_7426
  replace hB := fun φ R => hB k A δ' G φ l R hG aux_sym_425
  replace hG : G.support ⊆ finsetSumDef_19 s N d := hG
  generalize finsetSumDef_19 s N d = S at hB hG
  have aux_sym_6589 : mvpolyRingHomCoeffDef G₀ (e.φ l) = (mvpolyRingHomCoeffDef G (e.φ l) : A) := e0 ▸ ((aux_sym_6682 s N A G).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option S → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → S) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j).1)).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option S × (Fin p → S), inferInstance, fun x => u x.1 ^ a * μ x.2, mvpolyRingHomCoeffDef G (e.φ l) ^ a',
    ⟨pow_ne_zero _ fun h => h0 (by rw [aux_sym_6589, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB φ ‖φ (u o)‖ (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
      by_cases h : α ∈ S
      · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
        rw [u1] at this
        exact this
      · rw [notMem_support_iff.1 fun h' => h (hG h'), map_zero, norm_zero]
        exact norm_nonneg _)
    rw [mul_assoc] at h1
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hμ, map_mul, map_pow, norm_mul, norm_pow]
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

end aux_sym_10759

theorem aux_lem_11131 : AuxStruct206 → auxDef_9113 → aux_sym_4033.intermediateFieldDerivationAlgHomDef_6 → aux_sym_4033.AuxNs99 → aux_sym_368 → derivationComplexDef_3 → matrixDetComplexDef_66 → AuxNs1271 →
    aux_sym_4033.intermediateFieldDerivationMatrixDef_4 → derivationAlgHomSubalgebraDef_2 → Core := by
  intro aux_sym_6199 aux_sym_2758 aux_sym_572 st aux_sym_6979 pi ib aux_sym_3044 aux_sym_4565 aux_sym_2220 s N n d a₀ b₀ c θ 𝒞 aux_sym_7426 p k E J _ _ _ _ _ τ δ F h hp fg tb hδ hP inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have aux_sym_6682 := aux_sym_6199.aux_sym_6299
  obtain ⟨e⟩ := aux_sym_2758 s N (N - (n + 1)) d
  obtain ⟨hF, aux_sym_425, -⟩ := 𝒞.basic E F hP
  obtain ⟨h_step_46182, f₇, h₇⟩ := aux_sym_3044 s N n d a₀ b₀ p c θ k E F aux_sym_7426 aux_sym_425
  obtain ⟨h_step_56182, h_step_2270, h₈⟩ := 𝒞.inj p k E F δ hP fun v Y aux_sym_6589 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj _ Y aux_sym_6589] at this
    simpa [hδ] using this.symm
  obtain ⟨h_step_14243, h_step_27356, h₉⟩ := aux_sym_6199.fld_2355 N n d a₀ b₀ E _ _ aux_sym_425
  choose T f hT' using fun j => aux_sym_6199.fld_2355 N n d a₀ b₀ E _ _ (𝒞.basic E _ (𝒞.move E F (h j) hP)).2.1
  obtain ⟨q, A', ε, D, z, lc, aux_sym_5928⟩ := aux_sym_4565 k E p τ h_step_46182 fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((aux_sym_572 k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, aux_sym_5055, fr, hT, δ', aux_sym_5513⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_step_56182 ∪ h_step_14243 ∪ ⋃ j, T j) δ fg
    ((((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      h_step_2270).union h_step_27356).union (Set.finite_iUnion f))
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, aux_sym_9222⟩, aux_sym_8421⟩, aux_sym_9739⟩, aux_sym_7625⟩, aux_sym_1493⟩, t8⟩, t9⟩, t10⟩ := hT
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 aux_sym_5055
  obtain ⟨F', aux_sym_8653⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, aux_sym_9739 hx⟩, rfl⟩
  have hF' : auxDef_4469 d F' := fun α hα => hF (by
    rwa [← aux_sym_8653, support_map_of_injective F' (f := (A.val : A →+* E)) Subtype.val_injective])
  have h_step_36667 : auxDef_2101 n d a₀ b₀ (aux_sym_6351 d F') := h₉ A (A.val : A →+* E) _ Subtype.val_injective (fun x hx => ⟨⟨x, t9 hx⟩, rfl⟩)
    ((aux_sym_10759.aux_decl_727 aux_sym_6199.aux_sym_6351 _ _).trans (congrArg _ aux_sym_8653))
  choose h' aux_sym_8600 using fun j => ring_hom_eq_of_subalgebra_lem A (h j) (fun a b => aux_sym_7625 (j, a, b)) fun a b => aux_sym_1493 (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.t // mvpolyRingHomCoeffDef (aux_sym_6299 (h x.1).val F) (e.φ x.2) ≠ 0}, aux_sym_5701 A (aux_sym_18 d θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (aux_sym_6299 (h x.1.1).val F).coeff α ∈ O) → O.valuation (mvpolyRingHomCoeffDef (aux_sym_6299 (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → aux_sym_384 s N →₀ ℕ, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((aux_sym_6299 (h x.1.1).val F).coeff (α b))).det ^ m) := by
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
    · have em : map (A.val : A →+* E) (aux_sym_6299 (h' j).val F') = aux_sym_6299 (h j).val F := by
        rw [((aux_sym_6682 s N A F').2.2.2.2.2.1 E _).1, aux_sym_8600, aux_sym_8653]
      have fj : auxDef_2101 n d a₀ b₀ (aux_sym_6351 d (aux_sym_6299 (h' j).val F')) := hT' j A (A.val : A →+* E) _ Subtype.val_injective
        (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((aux_sym_10759.aux_decl_727 aux_sym_6199.aux_sym_6351 _ _).trans (congrArg _ em))
      have := aux_sym_10759.aux_decl_300 aux_sym_6682 ib aux_sym_7426 e l A δ δ' aux_sym_5513 (aux_sym_6299 (h' j).val F') (((aux_sym_6682 s N A F').2.2.2.1 d hF').1 _) fj _ em hx
      rw [pi s N n d a₀ b₀ p c θ k A δ' F' (h' j) aux_sym_7426 hF' h_step_36667 fj] at this
      exact this
  choose κ h_step_49178 a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.t // mvpolyRingHomCoeffDef (aux_sym_6299 (h x.1).val F) (e.φ x.2) ≠ 0})
  have aux_sym_3552 : ∀ i j, δ' i (⟨τ j, aux_sym_8421 j⟩ : A) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [aux_sym_5513, hδ]
    split_ifs <;> rfl)
  obtain ⟨m, t, m0, t0, hs⟩ := aux_sym_2220 k E _ p A (fun i => ⟨τ i, aux_sym_8421 i⟩) δ' (aux_sym_18 d θ δ' F') κ a b hp aux_sym_5055 tb aux_sym_3552
    (fun i => ⟨δ i, aux_sym_5513 i⟩) (aux_sym_6979 s N n d a₀ b₀ p c θ k A _ δ' F' aux_sym_7426 h_step_36667 aux_sym_3552 (h₈ A F' δ' aux_sym_5055 t8 aux_sym_8653 aux_sym_5513)) hb
  refine ⟨m, t, m0, t0, fun O hO i => ?_⟩
  have aux_sym_5086 : ((aux_sym_62 (fun i => (⟨τ i, aux_sym_8421 i⟩ : A)) i : A) : E) = aux_sym_62 τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [aux_sym_5086] at hq
  refine ⟨?_, fun j aux_sym_1573 => ?_⟩
  · obtain ⟨ν, u, v⟩ := aux_sym_5928 O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (e.good E O _ (((aux_sym_6682 s N E F).2.2.2.1 d hF).1 _)).1 aux_sym_1573
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end aux_sym_7646
