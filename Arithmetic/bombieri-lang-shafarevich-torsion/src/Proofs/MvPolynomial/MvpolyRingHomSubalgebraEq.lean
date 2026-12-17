import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.Derivation.DerivationMvpolyRingHomEq7

set_option autoImplicit false
noncomputable section

open MvPolynomial Set

namespace aux_sym_7646.B
open DerivationMvpolyNs24

theorem aux_sym_8862.aux_sym_5955 {N : ℕ} {A E J : Type} [CommRing A] [CommRing E] (f : A →+* E) (G : J → aux_sym_123 N A) (q : MvPolynomial (J × (Fin N →₀ ℕ)) ℤ) : aux_sym_2921 (aux_sym_10091 f G) q = f (aux_sym_2921 G q) :=
  RingHom.congr_fun (show aux_sym_2921 (aux_sym_10091 f G) = f.comp (aux_sym_2921 G) from MvPolynomial.ringHom_ext (fun c => by simp) fun u => by simp [aux_sym_2921, aux_sym_10091, coeff_map]) q

theorem aux_lem_12525 : AlgHomStruct → complexDef_233 → derivationAlgHomSubalgebraDef → auxDef_12908 → auxDef_10511 → auxDef_10515 → auxDef_11024 → auxDef_2917 → auxDef_6631 → algHomComplexNormDef_4 → derivationRingHomAlgHomDef_18 := by
  intro o aux_sym_6589 aux_sym_10007 pa aux_sym_6886 aux_sym_2030 pm pu el aux_sym_3428 N n d p E R J H _ _ _ _ _ _ τ δ G x₀ base dim aux_sym_3431 gt va aux_sym_1403 _
  obtain ⟨u, u', aux_sym_6589⟩ := aux_sym_6589 N n d
  obtain ⟨el⟩ := el N (N - (n + 1)) d J
  obtain ⟨u₁, aux_sym_3428⟩ := aux_sym_3428 N n d u u' J el
  choose T₀ f₀ sp using fun h => o.fld_2355 N n d 0 0 E _ _ (aux_sym_1403 h).1
  obtain ⟨t, ht⟩ := ((el.good E ⊤ _ (aux_sym_1403 none).1.1).1 (by
    have s : Function.Surjective (⊤ : ValuationSubring E).subtype := fun a => ⟨⟨a, ValuationSubring.mem_top a⟩, rfl⟩
    choose G₀ e using fun j => map_surjective _ s (G none j)
    refine ⟨G₀, funext e, fun K _ φ x h => ?_⟩
    obtain ⟨ι, κ, g, -, w⟩ := (sp none _ _ G₀ Subtype.val_injective (fun a _ => s a) (funext e)).2.1 K φ x h
    exact ⟨ι, κ, right_ne_zero_of_mul (eval₂_mul φ x ▸ w)⟩)).2
  have aux_sym_2052 : aux_sym_2921 (G none) (el.φ t) ≠ 0 := fun q => zero_ne_one (((congrArg _ q).trans (map_zero _)).symm.trans ht)
  obtain ⟨⟨m, y, A₀, r₀, hy⟩, -⟩ := o.rings aux_sym_4014 E p τ δ (insert (aux_sym_2921 (G none) (el.φ t))⁻¹ ((⋃ h, T₀ h) ∪ ((⋃ h, ⋃ j, range (G h j).coeff) ∪ ⋃ i, ⋃ j, δ i '' range (G none j).coeff))) base
    (((finite_iUnion f₀).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union (finite_iUnion fun i => finite_iUnion fun _ => (fin _).image _))).insert _)
  simp only [insert_subset_iff, union_subset_iff, iUnion_subset_iff] at hy
  obtain ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := hy
  have aux_sym_10926 : range y ⊆ A₀ := r₀.gen ▸ Algebra.subset_adjoin
  have aux_sym_425 : ∀ A : Subalgebra aux_sym_4014 E, A₀ ≤ A → ∀ h, ∃ F₁ : J → aux_sym_123 N A, aux_sym_10091 (A.val : A →+* E) F₁ = G h ∧ auxDef_2101 n d 0 0 F₁ := fun A l h => by
    choose F₁ e using fun j => lift A (G h j) fun x m => l (aux_sym_10926 (h_step_28263 h j m))
    exact ⟨F₁, funext e, sp h A _ _ Subtype.val_injective (fun x m => ⟨⟨x, l (aux_sym_10926 (y2 h m))⟩, rfl⟩) (funext e)⟩
  choose δ₀ hδ₀ using fun i => aux_sym_81 A₀ (δ i) (r₀.keep i)
  let τ₀ : Fin p → A₀ := fun i => ⟨τ i, aux_sym_10926 (r₀.mem ⟨i, rfl⟩)⟩
  let y₀ : Fin m → A₀ := fun i => ⟨y i, aux_sym_10926 ⟨i, rfl⟩⟩
  obtain ⟨κ, aux_sym_2926⟩ := o.bounded aux_sym_4014 E p m A₀ τ₀ δ δ₀ y₀ base r₀ hδ₀ (u₁ + u' + 1)
  obtain ⟨r, L, _, _, _, _, η, D, ω, x, aux_sym_6762, aux_sym_7136, int⟩ := aux_sym_10007 N n d p E R J H τ δ G x₀ base dim aux_sym_3431 gt va aux_sym_1403 m κ y A₀ r₀ fun j α => aux_sym_10926 (h_step_28263 none j ⟨α, rfl⟩)
  obtain ⟨N', d', q, e, q', l, S, G', P, z, aux_sym_2072⟩ := pa aux_sym_4014 E L J n r m p κ τ δ y A₀ η D ω base r₀ aux_sym_6762 N d (Option H) G x aux_sym_7136
  choose T₁ f₁ aux_sym_6886 using fun h h' => aux_sym_6886 aux_sym_4014 E L J n r m p κ τ δ y A₀ η D ω base r₀ aux_sym_6762 N d N' d' q e q' l S (G h) (x h) (x h') G' (P h) (P h') z (aux_sym_7136 h) (aux_sym_2072 h) (aux_sym_2072 h')
  choose T₂ f₂ aux_sym_2030 using fun h => aux_sym_2030 aux_sym_4014 E L J n r m p κ τ δ y A₀ η D ω base r₀ aux_sym_6762 N d N' d' q e q' l S (G h) (x h) (x h) G' (P h) (P h) z (aux_sym_7136 h) (aux_sym_2072 h) (aux_sym_2072 h)
  obtain ⟨T₃, f₃, pu⟩ := pu aux_sym_4014 E L J n r m p κ τ δ y A₀ η D ω base r₀ aux_sym_6762 N d N' d' q e q' l S _ _ _ G' _ _ z (aux_sym_7136 none) (aux_sym_2072 none) (aux_sym_2072 none)
  obtain ⟨h_step_29162, f₄, pm⟩ := pm aux_sym_4014 E L J n r m p κ τ δ y A₀ η D ω base r₀ aux_sym_6762 N d N' d' q e q' l S _ _ _ G' _ _ z (aux_sym_7136 none) (aux_sym_2072 none) (aux_sym_2072 none)
  obtain ⟨c, θ, ϑ, ν, aux_sym_4290, iter, aux_sym_1626⟩ := aux_sym_6589 ⟨N, n, d, N', d', r, q, e, l, S⟩ J (Fin q') rfl rfl rfl
  refine ⟨N', d', r, q, e, q', u, u', l, S, c, θ, ϑ, ν, G', aux_sym_4290, (aux_sym_2072 none).aux_sym_425, aux_sym_1626, fun T aux_sym_3610 => ?_⟩
  obtain ⟨Δ, A, h_step_1397, r₁, hT⟩ := (o.rings aux_sym_4014 E p τ δ ((T ∪ (((⋃ h, ⋃ h', T₁ h h') ∪ ⋃ h, T₂ h) ∪ (T₃ ∪ h_step_29162))) ∪ (((⋃ j, range (G' j).coeff) ∪ ⋃ h, ⋃ β, range ((P h).h β).coeff) ∪
    ((⋃ h, ⋃ β, range ((P h).u β).coeff) ∪ ⋃ h, ⋃ β, ⋃ i, ⋃ j, range ((P h).ψ β i j).coeff))) base ((aux_sym_3610.union (((finite_iUnion fun h => finite_iUnion (f₁ h)).union (finite_iUnion f₂)).union
      (f₃.union f₄))).union (((finite_iUnion fun _ => fin _).union (finite_iUnion fun _ => finite_iUnion fun _ => fin _)).union ((finite_iUnion fun _ => finite_iUnion fun _ => fin _).union
        (finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => finite_iUnion fun _ => fin _))))).2 m y A₀ r₀
  simp only [union_subset_iff, iUnion_subset_iff] at hT
  obtain ⟨⟨t0, ⟨t1, t2⟩, aux_sym_9222, aux_sym_8421⟩, ⟨c1, c2⟩, aux_sym_10146, aux_sym_10046⟩ := hT
  have eA : A = Algebra.adjoin aux_sym_4014 (insert (aeval τ Δ)⁻¹ (A₀ : Set E)) := by
    rw [r₁.gen, Fin.range_cons, r₀.gen, Algebra.adjoin_insert_adjoin]
  have h : A₀ ≤ A := fun w m => eA ▸ Algebra.subset_adjoin (.inr m)
  have fg : A.FG := Subalgebra.fg_def.2 ⟨_, finite_range _, r₁.gen.symm⟩
  choose F₁ g₁ h_step_48786 using aux_sym_425 A h
  choose δ₁ hδ₁ using fun i => aux_sym_81 A (δ i) (r₁.keep i)
  choose G₁ h_step_37178 using fun j => lift A _ (c1 j)
  choose aux_sym_3475 aux_sym_8600 using fun g β => lift A _ (c2 g β)
  choose aux_sym_2591 aux_sym_538 using fun g β => lift A _ (aux_sym_10146 g β)
  choose h_step_16880 h_step_11656 using fun g β i j => lift A _ (aux_sym_10046 g β i j)
  let P₁ : Option H → AuxNs4935 ⟨N, n, d, N', d', r, q, e, l, S⟩ A := fun g => ⟨aux_sym_3475 g, aux_sym_2591 g, h_step_16880 g⟩
  have aux_sym_2418 : ∀ g, (P₁ g).aux_sym_10091 (A.val : A →+* E) = P g := fun g => by simp only [AuxNs4935.aux_sym_10091, P₁, aux_sym_8600, aux_sym_538, h_step_11656]
  have h_step_44077 : aux_sym_10091 (A.val : A →+* E) G₁ = G' := funext h_step_37178
  let τ₁ : Fin p → A := fun i => Subalgebra.inclusion h (τ₀ i)
  let y₁ : Fin m → A := fun i => Subalgebra.inclusion h (y₀ i)
  let y₂ : Fin (m + 1) → A := fun i => ⟨(Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) i, r₁.gen.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have aux_sym_6886 := fun g g' => aux_sym_6886 g g' A τ₁ y₁ _ G₁ _ _ fg (t1 g g') (fun _ => rfl) (fun _ => rfl) (g₁ g) h_step_44077 (aux_sym_2418 g) (aux_sym_2418 g')
  have aux_sym_6786 : ∀ g, ComplexStruct5 aux_sym_4014 u u' θ ϑ ν (F₁ g) G₁ (P₁ g) := fun g =>
    ⟨iter, h_step_48786 g, (aux_sym_6886 g g).1, (aux_sym_6886 g g).2.1, aux_sym_2030 g A τ₁ y₁ _ G₁ _ _ fg (t2 g) (fun _ => rfl) (fun _ => rfl) (g₁ g) h_step_44077 (aux_sym_2418 g) (aux_sym_2418 g)⟩
  obtain ⟨B₁, aux_sym_3428⟩ := aux_sym_3428 aux_sym_4014 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ N' d' r q e l S (Fin q') θ ϑ ν _ G₁ _ (aux_sym_6786 none)
  obtain ⟨B, hB⟩ := aux_sym_2926 Δ A h δ₁ _ _ _ u u' θ ϑ ν _ G₁ _ (B₁ * p) h_step_1397 eA (fun U Φ sh => (o.aux_sym_4492 aux_sym_4014 E p (m + 1) A τ₁ δ δ₁ y₂ base r₁ hδ₁ U Φ sh).1) (aux_sym_6786 none)
    (pu A τ₁ y₁ _ G₁ _ _ fg aux_sym_9222 (fun _ => rfl) (fun _ => rfl) (g₁ none) h_step_44077 (aux_sym_2418 none) (aux_sym_2418 none) ⟨aux_sym_425 A₀ le_rfl none, int⟩)
    (pm A τ₁ y₁ _ G₁ _ _ fg aux_sym_8421 (fun _ => rfl) (fun _ => rfl) (g₁ none) h_step_44077 (aux_sym_2418 none) (aux_sym_2418 none)) fun φ R v aux_sym_6736 hR => by
      have le : ∀ w : A, (w : E) ∈ range y → ‖φ w‖ ≤ R := fun w ⟨i, e⟩ => (show y₁ i = w from Subtype.ext e) ▸ hR i
      have cf : ∀ j α, ((F₁ none j).coeff α : E) = (G none j).coeff α := fun j α => g₁ none ▸ (coeff_map (A.val : A →+* E) (F₁ none j) α).symm
      rcases eq_or_ne v 0 with rfl | v0
      · rw [complex_aux_5, MultilinearMap.map_coord_zero _ 0 (by simp [aux_decl_308])]
        simp
      have p0 : 0 < p := Nat.pos_of_ne_zero fun e => v0 (funext fun i => (e ▸ i : Fin 0).elim0)
      have w : aux_sym_2921 (F₁ none) (el.φ t) * ⟨(aux_sym_2921 (G none) (el.φ t))⁻¹, h (aux_sym_10926 aux_sym_2778)⟩ = 1 := Subtype.ext (by
        have := aux_sym_8862.aux_sym_5955 (A.val : A →+* E) (F₁ none) (el.φ t)
        rw [g₁] at this
        exact (congrArg (· * _) this.symm).trans (mul_inv_cancel₀ aux_sym_2052))
      refine aux_sym_373 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (by rw [← norm_mul, ← map_mul, w, map_one, norm_one]) (le _ aux_sym_2778)
        (aux_sym_3428 φ t 1 ![v] R (p * ‖v‖ * R) aux_sym_6736 (by have := norm_pos_iff.2 v0; positivity) fun g α => ⟨le _ (h_step_28263 none g ⟨α, (cf g α).symm⟩), fun i => ?_⟩)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖v‖ * R) fun j _ => ?_).trans_eq (by simp [mul_assoc]))
      rw [norm_mul, Subsingleton.elim i 0]
      exact mul_le_mul (norm_le_pi_norm v j) (le _ (aux_sym_9215 j g ⟨_, ⟨α, rfl⟩, by rw [hδ₁, cf]⟩)) (norm_nonneg _) (norm_nonneg _)
  exact ⟨m + 1, A, τ₁, y₂, δ₁, F₁, G₁, P₁, B, rfl, r₁, t0, hδ₁, h_step_44077, fun g => ⟨g₁ g, aux_sym_6786 g, (aux_sym_6886 none g).2.2⟩, hB⟩

end aux_sym_7646.B
