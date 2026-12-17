import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMvpolyMatrixEq21
import Proofs.Matrix.MatrixDetSubmoduleNonempty
set_option autoImplicit false

noncomputable section

open MvPolynomial aux_sym_4033 Matrix
open aux_sym_4033.aux_sym_10759 (ring_hom_eq_of_subalgebra_lem)

namespace aux_sym_7646
namespace AuxNs630
variable {k E : Type} [Field k] [Field E] [Algebra k E] {s N n d p a b : ℕ}

theorem aux_lem_7290 {J : Type} {G : J → aux_sym_123 N E} (h : auxDef_2101 n d a b G) : auxDef_2101 n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by rw [zero_mul]; exact isHomogeneous_one _ _, fun k _ φ x x0 hx => ?_⟩
  obtain ⟨w, c, li, sp, -⟩ := h3 k φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun l S => by simp⟩

theorem eq_zero_of_matrix_lem_43 (g : Matrix (Fin N) (Fin N) E) : aux_sym_6299 g (0 : aux_sym_6570 s N E) = 0 := map_zero (aeval _)

attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem all {G : aux_sym_6570 s N E} (hG : auxDef_4469 d G) (Q : E → Prop) (q0 : Q 0) (h : ∀ α : finsetSumDef_19 s N d, Q (G.coeff α.1)) (α) :
    Q (G.coeff α) := by
  by_cases m : α ∈ finsetSumDef_19 s N d
  · exact h ⟨α, m⟩
  · rw [notMem_support_iff.1 fun h' => m (hG h')]
    exact q0

theorem aux_sym_294 (aux_sym_6682 : derivationMvpolyMatrixDef_5) {τ : Fin p → E} {δ : Fin p → Derivation k E E} (bs : AuxNs311 τ δ) {F : aux_sym_6570 s N E}
    (inj : ∀ (D : Derivation k E E) Y, derivationCoeffSumDef D F = mvpolyMatrixSumDef_6 Y F → D = 0) (g : GL (Fin N) E) (v : Fin p → E)
    (aux_sym_6589 : ∀ α, ∑ a, v a * δ a ((aux_sym_6299 g.val F).coeff α) = 0) : v = 0 := by
  have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
    have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
    exact (congrFun this x).trans (Finset.sum_apply _ _ _)
  generalize (∑ a, v a • δ a : Derivation k E E) = D at ap
  obtain ⟨c1, -, -, c2⟩ := (aux_sym_6682 s N E (aux_sym_6299 g.val F)).2.2.2.2.2.2.2.2.2 k D
  have z : derivationCoeffSumDef D (aux_sym_6299 g.val F) = 0 := MvPolynomial.ext _ _ fun α => (c1 α).trans ((ap _).trans (aux_sym_6589 α))
  have e := c2 g⁻¹
  rw [z, eq_zero_of_matrix_lem_43, zero_add, (aux_sym_6682 s N E F).2.1, Units.mul_inv, (aux_sym_6682 s N E F).1] at e
  funext b
  have := ap (τ b)
  rw [inj _ _ e] at this
  simpa [bs.dual] using this.symm

end AuxNs630
open AuxNs630
attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem aux_lem_23220 : AuxStruct3 → AuxNs2660 → derivationRingHomAlgHomDef_12 → derivationMatrixRingHomDef_2 → sum_aux_2 → sumDef_187 → auxDef_8913 → matrixCoeffDef_4 := by
  intro o aux_sym_4565 aux_sym_3644 cl aux_sym_6360 aux_sym_4045 aux_sym_4982 s N n d a₀ b₀ p E _ _ τ δ F a0 aux_sym_3389 bs aux_sym_3431 inj J _ h hp
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 E).injective
  obtain ⟨_⟩ : Nonempty (Algebra aux_sym_4014 ℂ) := aux_sym_240
  have := Fintype.ofFinite J
  have aux_sym_6682 := o.aux_sym_6299
  obtain ⟨e⟩ := o.fld_1699 s N (N - (n + 1)) d
  obtain ⟨N', d', r, q, e', q', u, u', l, S, c, θ, ϑ, ν, G', aux_sym_7426, h_step_36667, rings⟩ := aux_sym_3644 s N n d a₀ b₀ p E τ δ F a0 aux_sym_3389 bs aux_sym_3431 inj
  obtain ⟨h_step_46182, f₇, h₇⟩ := cl N' (r * n) d' p (Fin q') c θ aux_sym_4014 E G' aux_sym_7426 h_step_36667
  have gj := fun j => (((o.fld_484 s N n d a₀ b₀ E F).1 aux_sym_3431).1 (h j)).1
  choose T f hT' using fun j => o.fld_2355 N n d 0 0 E _ _ (aux_lem_7290 (gj j).nice.1)
  obtain ⟨q₀, A', ε, D, z, lc, aux_sym_5928⟩ := aux_sym_4565 aux_sym_4014 E p τ h_step_46182 bs.fg bs.basis f₇
  have ex : ∀ (D : Derivation aux_sym_4014 E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((o.aux_sym_7306 aux_sym_4014 E).2.2 E).2 p τ δ bs.basis bs.dual D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun μ => (lc μ).1
  obtain ⟨L, hL⟩ : ∃ L : J → (Fin p → finsetSumDef_19 s N d) → Matrix (Fin p) (Fin p) E,
      ∀ j α, (of fun a b => δ a ((aux_sym_6299 (h j).val F).coeff (α b).1))⁻¹ = L j α := ⟨_, fun _ _ => rfl⟩
  obtain ⟨m, A, τ₁, y, δ₁, F₁, G₁, P, B, h_step_19898, ring, hT, hδ, aux_sym_8653, h_step_37178, aux_sym_6786, aux_sym_2926⟩ := rings ((⋃ μ, (g μ : Set E)) ∪
    (Set.range fun μ => (ε μ)⁻¹) ∪ (Set.range fun x : Fin q₀ × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪
    (Set.range fun x : (J × (Fin p → finsetSumDef_19 s N d)) × Fin p × Fin p => L x.1.1 x.1.2 x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ h_step_46182 ∪ ⋃ j, T j)
    ((((((((Set.finite_iUnion fun μ => (g μ).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union f₇).union (Set.finite_iUnion f))
  subst h_step_19898
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, aux_sym_9222⟩, aux_sym_8421⟩, aux_sym_7625⟩, aux_sym_1493⟩, t8⟩, t10⟩ := hT
  have hF' : auxDef_4469 d F₁ := fun α hα => aux_sym_3431.aux_sym_3079 (by
    rwa [← aux_sym_8653, support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective])
  choose h' aux_sym_8600 using fun j => ring_hom_eq_of_subalgebra_lem A (h j) (fun a b => aux_sym_7625 (j, a, b)) fun a b => aux_sym_1493 (j, a, b)
  have em : ∀ j, MvPolynomial.map (A.val : A →+* E) (aux_sym_6299 (h' j).val F₁) = aux_sym_6299 (h j).val F := fun j => by
    rw [((aux_sym_6682 s N A F₁).2.2.2.2.2.1 E _).1, aux_sym_8600, aux_sym_8653]
  have h_step_6235 := aux_sym_6360 aux_sym_4014 E p m A τ₁ δ δ₁ y bs ring hδ ⟨N, n, d, N', d', r, q, e', l, S⟩ (AuxStruct7 s N d) (Fin q')
  obtain ⟨M, M0, aux_sym_1090, M2⟩ : ∃ M : Option (Fin q₀ ⊕ J × Fin e.t × (Fin p → finsetSumDef_19 s N d)) → Matrix (Fin p) (Fin p) A,
      M none = 1 ∧ (∀ μ a b, (M (some (.inl μ)) a b : E) = D μ a (τ₁ b)) ∧
        ∀ j t α a b, (M (some (.inr (j, t, α))) a b : E) = L j α a b :=
    ⟨fun x => x.elim 1 (Sum.elim (fun μ => of fun a b => ⟨_, aux_sym_9222 (μ, a, b)⟩)
      fun x => of fun a b => ⟨_, aux_sym_8421 ((x.1, x.2.2), a, b)⟩), rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have key : ∀ x, ∃ (w : ℕ) (a : Fin w → A) (b : A), auxDef_4412 ϑ ν δ₁ G₁ P (M x) a b ∧ x.elim (IsUnit b) fun x =>
      ∀ O : ValuationSubring E, x.elim (fun μ => ∀ a ∈ A' μ, a ∈ O) (fun x =>
        O.valuation (mvpolyRingHomCoeffDef (aux_sym_6299 (h x.1).val F) (e.φ x.2.1)) = 1 ∧ ∀ α, (aux_sym_6299 (h x.1).val F).coeff α ∈ O ∧
          ∀ i, ∑ c, L x.1 x.2.2 i c * δ c ((aux_sym_6299 (h x.1).val F).coeff α) ∈ O) →
        (∀ β, (a β : E) ∈ O) ∧ O.valuation (b : E) = 1 := by
    rintro (_ | μ | ⟨j, t, α⟩)
    · obtain ⟨w, a, B', -, hB⟩ := h₇ A A 1 δ δ₁ (M none) G₁ ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, ring.gen.symm⟩,
        A.one_mem, one_ne_zero, fun t ht => A.mul_mem A.one_mem (t8 ht), fun b => ⟨ring.keep b, by simp⟩⟩ le_rfl (by simp) h_step_37178
        fun b x => ((Finset.sum_eq_single b (fun a _ n => by rw [M0, one_apply_ne' n]; simp) (by simp)).trans
          (by rw [M0, one_apply_eq, hδ]; simp)).symm
      exact ⟨w, a, 1, h_step_6235 (Fin w) u u' θ ϑ ν (aux_sym_6351 d F₁) G₁ P _ a B' aux_sym_6786 hB, isUnit_one⟩
    · obtain ⟨w, a, B', hy, hB⟩ := h₇ (A' μ) A (ε μ) (D μ) δ₁ (M (some (.inl μ))) G₁ (lc μ)
        (hg μ ▸ Algebra.adjoin_le (t1 μ)) (t2 μ) h_step_37178 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hδ, aux_sym_1090])
      exact ⟨w, a, 1, h_step_6235 (Fin w) u u' θ ϑ ν (aux_sym_6351 d F₁) G₁ P _ a B' aux_sym_6786 hB, fun O hO => ⟨fun β => hO _ (hy β), map_one _⟩⟩
    · obtain ⟨w, a, ha, fb⟩ := aux_sym_4045 aux_sym_4014 E p m A τ₁ δ δ₁ y bs ring hδ s N n d N' d' r q e' l S (Fin q') u u' θ ϑ ν e F₁ G₁ P
        (h' j) t (M (some (.inr (j, t, α)))) aux_sym_6786 hF' (hT' j A (A.val : A →+* E) _ Subtype.val_injective
          (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((aux_sym_10759.aux_decl_727 o.aux_sym_6351 _ _).trans (congrArg _ (em j))))
      have hc : ∀ β, (((aux_sym_6299 (h' j).val F₁).coeff β : A) : E) = (aux_sym_6299 (h j).val F).coeff β := fun β =>
        em j ▸ (coeff_map (A.val : A →+* E) _ _).symm
      have aux_sym_6589 : ((mvpolyRingHomCoeffDef (aux_sym_6299 (h' j).val F₁) (e.φ t) : A) : E) = mvpolyRingHomCoeffDef (aux_sym_6299 (h j).val F) (e.φ t) :=
        em j ▸ (((aux_sym_6682 s N A _).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _).symm
      refine ⟨w, a, _, fb, fun O hO => ⟨ha (O.toSubring.comap (A.val : A →+* E)) fun β => ⟨?_, fun i => ?_⟩, ?_⟩⟩
      · exact (congrArg (· ∈ O) (hc β)).mpr (hO.2 β).1
      · refine (congrArg (· ∈ O) ((map_sum (A.val : A →+* E) _ _).trans (Finset.sum_congr rfl fun c _ => ?_))).mpr
          ((hO.2 β).2 i)
        exact (congrArg₂ (· * ·) (M2 j t α i c) ((hδ c _).trans (congrArg (δ c) (hc β))) :)
      · rw [Subalgebra.coe_pow, aux_sym_6589, map_pow, hO.1, one_pow]
  choose w a b fb hQ using key
  obtain ⟨m', π, h_step_47251, hs⟩ := aux_sym_4982 aux_sym_4014 E p m A τ₁ δ δ₁ y bs ring hδ inferInstance ⟨N, n, d, N', d', r, q, e', l, S⟩ (AuxStruct7 s N d)
    (Fin q') _ (fun x => Fin (w x)) u u' θ ϑ ν (aux_sym_6351 d F₁) G₁ P M a b B hp aux_sym_6786 aux_sym_2926 fb ⟨none, M0, hQ none⟩
  have aux_sym_5086 : ∀ i, ((aux_sym_62 τ₁ i : A) : E) = aux_sym_62 (fun i => (τ₁ i : E)) i := fun i => Fin.cases rfl (fun _ => rfl) i
  refine ⟨m', π, h_step_47251, fun O hO => ⟨?_, fun j aux_sym_1573 => ?_⟩⟩
  · obtain ⟨μ, u1, aux_sym_8753, aux_sym_10939⟩ := aux_sym_5928 O hO
    obtain ⟨R, hR, iR⟩ := aux_decl_130 O (of fun b i => D μ b (z μ i) / z μ i) aux_sym_8753 aux_sym_10939
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := hQ (some (.inl μ)) O u1
    refine ⟨z μ, R * of fun a b => D μ a (τ₁ b), ?_, fun i => aux_decl_118 O π _ R _ iR fun I => ?_⟩
    · rw [Matrix.mul_assoc, ← hR]
      congr 1
      ext b i
      rw [mul_apply, of_apply, ex, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
    · have := hs O hO _ aux_sym_5336 aux_sym_5555 i I
      simp only [aux_sym_1090, aux_sym_5086] at this
      exact this
  · obtain ⟨u1, t, aux_sym_8753⟩ := (e.good E O _ (gj j).aux_sym_3079).1 aux_sym_1573
    obtain ⟨α, v1, v2⟩ := aux_sym_7269 O (fun a (β : finsetSumDef_19 s N d) => δ a ((aux_sym_6299 (h j).val F).coeff β.1)) fun v aux_sym_6589 =>
      aux_sym_294 aux_sym_6682 bs inj (h j) v (all (gj j).aux_sym_3079 (fun x => ∑ a, v a * δ a x = 0) (by simp) aux_sym_6589)
    rw [hL] at v1 v2
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := hQ (some (.inr (j, t, α))) O ⟨aux_sym_8753, fun β => ⟨u1 β,
      all (gj j).aux_sym_3079 (fun x => ∀ i, ∑ c, L j α i c * δ c x ∈ O) (fun i => by simp) v2 β⟩⟩
    refine ⟨fun b => (α b).1, L j α, v1, fun i I => ?_⟩
    have := hs O hO _ aux_sym_5336 aux_sym_5555 i I
    simp only [M2, aux_sym_5086] at this
    exact this

end aux_sym_7646
