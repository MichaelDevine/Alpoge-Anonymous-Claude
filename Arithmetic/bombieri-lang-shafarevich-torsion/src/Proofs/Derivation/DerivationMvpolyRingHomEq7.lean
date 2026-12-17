import Proofs.General.AuxDefs4

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace aux_sym_7646.DerivationMvpolyNs24
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem fin {σ : Type} (f : MvPolynomial σ E) : (range f.coeff).Finite :=
  ((f.support.finite_toSet.image f.coeff).insert 0).subset (range_subset_iff.2 fun m =>
    (eq_or_ne (f.coeff m) 0).imp id fun h => ⟨m, mem_support_iff.2 h, rfl⟩)

theorem lift {σ : Type} (A : Subalgebra k E) (f : MvPolynomial σ E) (h : range f.coeff ⊆ A) : ∃ g : MvPolynomial σ A, map (A.val : A →+* E) g = f :=
  ⟨∑ m ∈ f.support, monomial m ⟨f.coeff m, h ⟨m, rfl⟩⟩, by
    rw [map_sum]
    exact (Finset.sum_congr rfl fun m _ => map_monomial _ _ _).trans f.as_sum.symm⟩

theorem aux_sym_81 (A : Subalgebra k E) (δ : Derivation k E E) (h : ∀ x ∈ A, δ x ∈ A) : ∃ δ' : Derivation k A A, ∀ x : A, (δ' x : E) = δ x :=
  ⟨Derivation.mk' { toFun := fun x => ⟨δ x, h x x.2⟩, map_add' := fun a b => Subtype.ext (map_add δ (a : E) b), map_smul' := fun c a => Subtype.ext (δ.map_smul c (a : E)) }
    fun a b => Subtype.ext (δ.leibniz (a : E) b), fun _ => rfl⟩

theorem aux_lem_7290 {N n d a b : ℕ} {A J : Type} [CommRing A] {G : J → aux_sym_123 N A} (h : auxDef_2101 n d a b G) : auxDef_2101 n d 0 0 G := by
  obtain ⟨h1, h2, e, γ, -, h3⟩ := h
  refine ⟨h1, h2, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one (Fin N) A, fun K _ φ x x0 hx => ?_⟩
  obtain ⟨w, -, li, sp, -⟩ := h3 K φ x x0 hx
  exact ⟨w, 1, li, sp, one_ne_zero, fun _ _ => by simp⟩

theorem eq_of_ring_hom_lem_418 (tb : submoduleCoeffDef_2) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : aux_sym_6570 s N A) : aux_sym_10091 φ (aux_sym_6351 d F) = aux_sym_6351 d (map φ F) := by
  obtain ⟨⟨ε, -, hε⟩, -⟩ := tb s N d
  funext β
  ext α
  rw [aux_sym_10091, hε, coeff_map, coeff_map, hε]

theorem aux_sym_373 {x z ψ w B R v : ℝ} {u u₁ p : ℕ} (hx : 0 ≤ x) (hψ : 0 ≤ ψ) (hw : 0 ≤ w) (h1 : ψ * w = 1) (h2 : w ≤ R)
    (h : x * ψ ^ (u * 1) ≤ (B * R ^ u₁ * (p * v * R)) ^ 1 * z) : x ≤ B * p * R ^ (u₁ + u + 1) * v * z := by
  rw [mul_one, pow_one] at h
  calc x = x * ψ ^ u * w ^ u := by rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    _ ≤ B * R ^ u₁ * (p * v * R) * z * R ^ u :=
      mul_le_mul h (pow_le_pow_left₀ hw h2 u) (pow_nonneg hw u) ((mul_nonneg hx (pow_nonneg hψ u)).trans h)
    _ = _ := by ring
end aux_sym_7646.DerivationMvpolyNs24

namespace aux_sym_7646
open DerivationMvpolyNs24
attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192 aux_sym_6351

theorem aux_lem_8882 : AuxStruct3 → aux_sym_10866 → AuxNs6593 → AuxNs934 → auxDef_9781 → auxDef_12062 → auxDef_9342 → auxDef_6296 → auxDef_12282 → mvpolyComplexDerivDef_4 → algHomComplexNormDef_2 → aux_sym_388 → derivationRingHomAlgHomDef_12 := by
  intro o aux_sym_6589 aux_sym_10007 aux_sym_5923 pa aux_sym_6886 aux_sym_2030 pu pm sl aux_sym_3428 aux_sym_2926 s N n d a b p E _ _ τ δ F ha hb base aux_sym_3431 inj _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap aux_sym_4014 E).injective
  obtain ⟨u, u', aux_sym_6589⟩ := aux_sym_6589 N n d
  obtain ⟨el⟩ := o.fld_1699 s N (N - (n + 1)) d
  obtain ⟨u₁, aux_sym_3428⟩ := aux_sym_3428 s N n d u u' el
  obtain ⟨t, ht⟩ := ((el.good E ⊤ F aux_sym_3431.aux_sym_3079).1 ((o.fld_484 s N n d a b E F).1 aux_sym_3431).2.2).2
  have aux_sym_2052 : mvpolyRingHomCoeffDef F (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨T₀, f₀, sp⟩ := o.fld_2355 N n d a b E _ _ aux_sym_3431.nice.1
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := aux_sym_5923 aux_sym_4014 E p τ δ (insert (mvpolyRingHomCoeffDef F (el.φ t))⁻¹ (T₀ ∪ (range F.coeff ∪ ⋃ i, δ i '' range F.coeff))) base
    ((f₀.union ((fin F).union (finite_iUnion fun i => (fin F).image _))).insert _)
  have aux_sym_10926 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have aux_sym_425 : ∀ A : Subalgebra aux_sym_4014 E, A₀ ≤ A → ∃ F₁ : aux_sym_6570 s N A, map (A.val : A →+* E) F₁ = F ∧ aux_sym_10091 (A.val : A →+* E) (aux_sym_6351 d F₁) = aux_sym_6351 d F ∧ auxDef_2101 n d a b (aux_sym_6351 d F₁) := fun A h => by
    obtain ⟨F₁, e⟩ := lift A F fun x m => h (aux_sym_10926 (hy (.inr (.inr (.inl m)))))
    have e' := (eq_of_ring_hom_lem_418 o.aux_sym_6351 (d := d) _ F₁).trans (congrArg _ e)
    exact ⟨F₁, e, e', sp A _ _ Subtype.val_injective (fun x m => ⟨⟨x, h (aux_sym_10926 (hy (.inr (.inl m))))⟩, rfl⟩) e'⟩
  obtain ⟨F₀, -, g₀, -, -, e₀, γ₀, can⟩ := aux_sym_425 A₀ le_rfl
  choose δ₀ hδ₀ using fun i => aux_sym_81 A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, aux_sym_10926 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, aux_sym_10926 ⟨i, rfl⟩⟩
  obtain ⟨κ, aux_sym_2926⟩ := aux_sym_2926 aux_sym_4014 E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, l₀, S₀, x, D, ω, aux_sym_5421⟩ := aux_sym_10007 s N n d a b p E τ δ F ha hb base aux_sym_3431 inj m e₀ κ y A₀ _ γ₀ r₀ g₀ can
  obtain ⟨N', d', q, e, q', l, S, G', P, z, aux_sym_2072⟩ := pa aux_sym_4014 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aux_sym_3431.nice.1.1 can aux_sym_5421
  obtain ⟨T₁, f₁, aux_sym_6886⟩ := aux_sym_6886 aux_sym_4014 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aux_sym_3431.nice.1.1 can aux_sym_5421 N' d' q e q' l S G' P z aux_sym_2072
  obtain ⟨T₂, f₂, aux_sym_2030⟩ := aux_sym_2030 aux_sym_4014 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aux_sym_3431.nice.1.1 can aux_sym_5421 N' d' q e q' l S G' P z aux_sym_2072
  obtain ⟨T₃, f₃, pu⟩ := pu aux_sym_4014 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aux_sym_3431.nice.1.1 can aux_sym_5421 N' d' q e q' l S G' P z aux_sym_2072
  obtain ⟨h_step_29162, f₄, pm⟩ := pm aux_sym_4014 E L _ N n d a b e₀ r m p κ τ δ y A₀ _ _ _ γ₀ l₀ S₀ x D ω ha base r₀ g₀ (fun _ _ => rfl) aux_sym_3431.nice.1.1 can aux_sym_5421 N' d' q e q' l S G' P z aux_sym_2072
  obtain ⟨c, θ, ϑ, ν, aux_sym_4290, iter⟩ := aux_sym_6589 ⟨N, n, d, N', d', r, q, e, l, S⟩ (AuxStruct7 s N d) (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', aux_sym_4290, aux_sym_2072.aux_sym_425, fun T aux_sym_3610 => ?_⟩
  obtain ⟨Δ, A, h_step_1397, r₁, hT⟩ := (aux_sym_5923 aux_sym_4014 E p τ δ ((T ∪ (T₁ ∪ T₂ ∪ (T₃ ∪ h_step_29162))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ β, range (P.h β).coeff) ∪
    ((⋃ β, range (P.u β).coeff) ∪ ⋃ β, ⋃ i, ⋃ j, range (P.ψ β i j).coeff))) base ((aux_sym_3610.union ((f₁.union f₂).union (f₃.union f₄))).union
      (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, aux_sym_9222, aux_sym_8421⟩, ⟨c1, c2⟩, aux_sym_10146, aux_sym_10046⟩ := hT
  have eA : A = Algebra.adjoin aux_sym_4014 (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  obtain ⟨F₁, aux_sym_8653, g₁, h_step_48786⟩ := aux_sym_425 A h
  choose δ₁ hδ₁ using fun i => aux_sym_81 A (δ i) (r₁.keep i)
  choose G₁ h_step_37178 using fun j => lift A _ (c1 j)
  choose aux_sym_3475 aux_sym_8600 using fun β => lift A _ (c2 β)
  choose aux_sym_2591 aux_sym_538 using fun β => lift A _ (aux_sym_10146 β)
  choose h_step_16880 h_step_11656 using fun β i j => lift A _ (aux_sym_10046 β i j)
  let P₁ : AuxNs4935 ⟨N, n, d, N', d', r, q, e, l, S⟩ A := ⟨aux_sym_3475, aux_sym_2591, h_step_16880⟩
  have aux_sym_2418 : P₁.aux_sym_10091 (A.val : A →+* E) = P := by simp only [AuxNs4935.aux_sym_10091, P₁, aux_sym_8600, aux_sym_538, h_step_11656]
  have h_step_44077 : aux_sym_10091 (A.val : A →+* E) G₁ = G' := funext h_step_37178
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have aux_sym_6886 := aux_sym_6886 A τ₁ y₁ _ G₁ P₁ fg t1 (fun _ => rfl) (fun _ => rfl) g₁ h_step_44077 aux_sym_2418
  have aux_sym_6786 : ComplexStruct5 aux_sym_4014 u u' θ ϑ ν (aux_sym_6351 d F₁) G₁ P₁ := ⟨iter, aux_lem_7290 h_step_48786, aux_sym_6886.1, aux_sym_6886.2, aux_sym_2030 A τ₁ y₁ _ G₁ P₁ fg t2 (fun _ => rfl) (fun _ => rfl) g₁ h_step_44077 aux_sym_2418⟩
  have m1 : aux_sym_6299 (1 : GL (Fin N) A).val F₁ = F₁ := (o.aux_sym_6299 s N A F₁).1
  obtain ⟨B₁, aux_sym_3428⟩ := aux_sym_3428 aux_sym_4014 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν F₁ G₁ P₁ 1 aux_sym_6786
    ((support_map_of_injective F₁ (f := (A.val : A →+* E)) Subtype.val_injective).ge.trans (aux_sym_8653.symm ▸ aux_sym_3431.aux_sym_3079)) (m1.symm ▸ aux_lem_7290 h_step_48786)
  rw [m1] at aux_sym_3428
  obtain ⟨B, hB⟩ := aux_sym_2926 Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ P₁ (B₁ * p) h_step_1397 eA (fun U Φ sh => (sl aux_sym_4014 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) aux_sym_6786
    (pu A τ₁ y₁ _ G₁ P₁ fg aux_sym_9222 (fun _ => rfl) (fun _ => rfl) g₁ h_step_44077 aux_sym_2418) (pm A τ₁ y₁ _ G₁ P₁ fg aux_sym_8421 (fun _ => rfl) (fun _ => rfl) g₁ h_step_44077 aux_sym_2418) fun φ R v aux_sym_6736 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ α, (F₁.coeff α : E) = F.coeff α := fun α => aux_sym_8653 ▸ (coeff_map (A.val : A →+* E) F₁ α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [complex_aux_5, MultilinearMap.map_coord_zero _ 0 (by simp [aux_decl_308])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : mvpolyRingHomCoeffDef F₁ (el.φ t) * ⟨(mvpolyRingHomCoeffDef F (el.φ t))⁻¹, h (aux_sym_10926 (hy (.inl rfl)))⟩ = 1 := Subtype.ext (by
        have := ((o.aux_sym_6299 s N A F₁).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 (el.φ t)
        rw [aux_sym_8653] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ aux_sym_2052))
      refine aux_sym_373 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ (hy (.inl rfl)))
        (aux_sym_3428 φ t 1 ![v] R (p * ‖v‖ * R) aux_sym_6736 (by have := norm_pos_iff.2 v0; positivity) fun α => ⟨le _ (hy (.inr (.inr (.inl ⟨α, (cf α).symm⟩)))), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (hy (.inr (.inr (.inr (mem_iUnion.2 ⟨j, _, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)))))) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, aux_sym_8653, h_step_44077, aux_sym_6786, hB⟩

end aux_sym_7646
