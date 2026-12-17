import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.MvPolynomial.MvpolyMatrixRingHomEq10
import Proofs.Matrix.MatrixDetSubmoduleNonempty
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 Matrix

namespace aux_sym_7646.B
open AuxNs630

theorem aux_lem_16240 : AlgHomStruct → auxDef_6631 → matrixSubringCoeffDef → derivationRingHomAlgHomDef_18 → derivationMatrixCoeffDef_3 := by
  intro o el aux_sym_4045 aux_sym_3644 N n d p E R J H _ _ _ _ _ _ τ δ G x bs tr ge gt va aux_sym_1403 hp inj
  classical
  have aux_sym_4565 := o.fld_2293
  have cl := o.fld_1985
  have aux_sym_6360 := o.fld_2479
  have aux_sym_4982 := o.fld_1463
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 E).injective
  obtain ⟨_⟩ : Nonempty (Algebra aux_sym_4014 ℂ) := aux_sym_240
  obtain ⟨e⟩ := el N (N - (n + 1)) d J
  obtain ⟨W, all⟩ : ∃ W : Finset (Fin N →₀ ℕ), ∀ h (Q : E → Prop), Q 0 → (∀ u : J × W, Q ((G h u.1).coeff u.2.1)) →
      ∀ j α, Q ((G h j).coeff α) := by
    refine ⟨Finset.univ.biUnion fun u : Option H × J => (G u.1 u.2).support, fun h Q q0 k j α => ?_⟩
    by_cases m : α ∈ (G h j).support
    · exact k (j, ⟨α, Finset.mem_biUnion.2 ⟨(h, j), Finset.mem_univ _, m⟩⟩)
    · rw [notMem_support_iff.1 m]
      exact q0
  have ind : ∀ h (v : Fin p → E), (∀ j α, ∑ a, v a * δ a ((G h j).coeff α) = 0) → v = 0 := fun h v aux_sym_6589 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation aux_sym_4014 E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation aux_sym_4014 E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj h _ fun j α => (ap _).trans (aux_sym_6589 j α)] at this
    simpa [bs.dual] using this.symm
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', aux_sym_7426, h_step_36667, aux_sym_10448, rings⟩ :=
    aux_sym_3644 N n d p E R J H τ δ G x bs tr ge gt va aux_sym_1403
  obtain ⟨h_step_46182, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ aux_sym_4014 E G' aux_sym_7426 h_step_36667
  obtain ⟨q₀, A', ε, D, z, lc, aux_sym_5928⟩ := aux_sym_4565 aux_sym_4014 E p τ h_step_46182 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation aux_sym_4014 E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.aux_sym_7306 aux_sym_4014 E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : Option H → (Fin p → J × W) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((G j (α b).1).coeff (α b).2.1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, G₀, G₁, P, B, h_step_19898, ring, hT, hδ, h_step_37178, hh, aux_sym_2926⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (Option H × (Fin p → J × W)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪ h_step_46182)
    (((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union f₇)
  subst h_step_19898
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨t1, t2⟩, aux_sym_9222⟩, aux_sym_8421⟩, t8⟩ := hT
  have aux_sym_6786 := (hh none).2.1
  have h_step_6235 := aux_sym_6360 aux_sym_4014 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q')
  obtain ⟨M, M0, aux_sym_1090, M2⟩ : ∃ M : Option (Fin q₀ ⊕ Option H × Fin e.t × (Fin p → J × W)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, aux_sym_9222 (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, aux_sym_8421 ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), auxDef_4412 ϑ ν δ₁ G₁ (P none) (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (aux_sym_2921 (G x.1) (e.φ x.2.1)) = 1 ∧ ∀ j α, (G x.1 j).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((G x.1 j).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) h_step_37178
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, h_step_6235 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' aux_sym_6786 hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) h_step_37178 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, aux_sym_1090])
      exact ⟨w, a, 1, h_step_6235 (Fin w) u u' θ ϑ ν (G₀ none) G₁ (P none) _ a B' aux_sym_6786 hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := aux_sym_4045 aux_sym_4014 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ J (Fin q') u u' θ ϑ ν e
        (G₀ none) (G₀ j) G₁ (P none) (P j) t (M (some (.inr (j, t, α)))) aux_sym_6786 (hh j).2.1 aux_sym_10448 (hh j).2.2
      have hc : ∀ i β, (((G₀ j i).coeff β : A) : E) = (G j i).coeff β := fun i β => by
        rw [← (hh j).1]
        exact (coeff_map (A.val : A →+* E) _ _).symm
      have aux_sym_6589 : ((aux_sym_2921 (G₀ j) (e.φ t) : A) : E) = aux_sym_2921 (G j) (e.φ t) := by
        rw [← (hh j).1]
        exact (aux_sym_2246.aux_sym_5955 (A.val : A →+* E) _ _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun i' β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc i' β)).mpr (hO.2 i' β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 i' β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc i' β))) :)
      · rw [Subalgebra.coe_pow, aux_sym_6589, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, h_step_47251, hs⟩ := aux_sym_4982 aux_sym_4014 E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ J
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (G₀ none) G₁ (P none) M a b B hp aux_sym_6786 aux_sym_2926 fb ⟨none, M0, hQ none⟩
  have aux_sym_5086 : ∀ i, ((aux_sym_62 τ₁ i : A) : E) = aux_sym_62 (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, h_step_47251, fun O hO => ⟨?_, fun j aux_sym_1573 => ?_⟩⟩
  · obtain ⟨μ, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_5928 O hO
    obtain ⟨R₁, hR, iR⟩ := aux_decl_130 O (of fun b i => D μ b (z μ i) / z μ i) aux_sym_8753 aux_sym_10939
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R₁ * of fun a b => D μ a (τ₁ b), ?_, fun i => aux_decl_118 O π _ R₁ _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ aux_sym_5336 aux_sym_5555 i I
      simp only [aux_sym_1090, aux_sym_5086] at this
      exact this
  · obtain ⟨u1, t, aux_sym_8753⟩ := (e.good E O _ (aux_sym_1403 j).1.1).1 aux_sym_1573
    obtain ⟨α, v1, v2⟩ := aux_sym_7269 O (fun a (β : J × W) => δ a ((G j β.1).coeff β.2.1)) fun v aux_sym_6589 =>
      ind j v (all j (fun x => ∑ a, v a * δ a x = 0) (by simp) aux_sym_6589)
    rw [hL] at v1 v2
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := hQ (some (.inr (j, t, α))) O ⟨aux_sym_8753, fun i' β => ⟨u1 i' β,
      all j (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 i' β⟩⟩
    refine ⟨fun b => ((α b).1, (α b).2.1), L j α, v1, fun i I => ?_⟩
    have := hs O hO _ aux_sym_5336 aux_sym_5555 i I
    simp only [M2, aux_sym_5086] at this
    exact this

end aux_sym_7646.B
