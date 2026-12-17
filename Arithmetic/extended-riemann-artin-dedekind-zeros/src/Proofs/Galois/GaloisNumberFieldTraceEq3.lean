module

public import Proofs.Galois.GaloisNumberFieldPlace33

@[expose] public section

namespace aux_sym_10207.AuxNs135

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem complex_card_eq_of_finset_lem {α β : Type*} [DecidableEq α] (T : Finset (α × β)) (hT : T.Nonempty)
    (f : β → ℂ) (c : ℂ) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ a ∈ T.image Prod.fst,
      ∑ x ∈ T with x.1 = a, f x.2 = n * c ∧ (T.filter (fun x => x.1 = a)).card = n) :
    (∑ x ∈ T, f x.2) / (T.card : ℂ) = c := by
  have aux_sym_5060 : ∀ x ∈ T, x.1 ∈ T.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to aux_sym_5060, Finset.card_eq_sum_card_fiberwise aux_sym_5060,
    Finset.sum_congr rfl (fun a ha => (h a ha).1), Finset.sum_congr rfl (fun a ha => (h a ha).2)]
  have aux_sym_8036 : ((T.image Prod.fst).card : ℂ) ≠ 0 := by
    exact_mod_cast (hT.image Prod.fst).card_pos.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [Finset.sum_const, nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp

theorem mem_of_ideal_lem_28 {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    {Q : Ideal (𝓞 L)} (hQ : Q.IsPrime) (hσ : algHomDef_140 v σ Q) {r : 𝓞 L} (hr : r ∈ Q) :
    σ • r ∈ Q := by
  have hq : Nat.card (𝓞 K ⧸ v.asIdeal) ≠ 0 := by
    intro h0
    have h := hσ 0
    rw [h0, pow_zero, smul_zero, zero_sub, neg_mem_iff] at h
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
  have h2 : r ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q := Q.pow_mem_of_mem hr _ (Nat.pos_of_ne_zero hq)
  simpa using Q.add_mem (hσ r) h2

theorem card_mem_of_ideal_lem_2 {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)} {Q : Ideal (𝓞 L)}
    (hσ : algHomDef_140 v σ Q) (j : ℕ) (y : 𝓞 L) :
    (σ ^ j) • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' σ j, mul_smul, pow_succ (Nat.card (𝓞 K ⧸ v.asIdeal)) j, pow_mul]
    have h2 : ((σ ^ j) • y) ^ Nat.card (𝓞 K ⧸ v.asIdeal) -
        (y ^ Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ^ Nat.card (𝓞 K ⧸ v.asIdeal) ∈ Q := by
      rw [← Ideal.Quotient.eq, map_pow, map_pow, Ideal.Quotient.eq.mpr (ih y)]
    simpa using Q.add_mem (hσ ((σ ^ j) • y)) h2

theorem card_iff_of_ideal_lem_2 {v : HeightOneSpectrum (𝓞 K)} {σ : Gal(L/K)}
    {Q : Ideal (𝓞 L)} (hσ : algHomDef_140 v σ Q) (j : ℕ) (g : Gal(L/K)) :
    (∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      g * (σ ^ j)⁻¹ ∈ Q.inertia Gal(L/K) := by
  rw [Ideal.mem_inertia]
  constructor
  · intro hg z
    have e : (g * (σ ^ j)⁻¹) • z - z =
        (g • ((σ ^ j)⁻¹ • z) - ((σ ^ j)⁻¹ • z) ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j)) -
        ((σ ^ j) • ((σ ^ j)⁻¹ • z) - ((σ ^ j)⁻¹ • z) ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j)) := by
      rw [mul_smul, smul_inv_smul]; ring
    rw [e]
    exact Q.sub_mem (hg _) (card_mem_of_ideal_lem_2 hσ j _)
  · intro hg y
    have e : g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) =
        ((g * (σ ^ j)⁻¹) • ((σ ^ j) • y) - (σ ^ j) • y) +
        ((σ ^ j) • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j)) := by
      rw [mul_smul, inv_smul_smul]; ring
    rw [e]
    exact Q.add_mem (hg _) (card_mem_of_ideal_lem_2 hσ j y)

theorem iff_of_ideal_lem_22 {N : ℕ} {Q : Ideal (𝓞 L)} (τ g : Gal(L/K)) :
    (∀ y : 𝓞 L, g • y - y ^ N ∈ τ • Q) ↔ ∀ y : 𝓞 L, (τ⁻¹ * g * τ) • y - y ^ N ∈ Q := by
  simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow']
  constructor
  · intro h y
    simpa [mul_smul] using h (τ • y)
  · intro h y
    simpa [mul_smul] using h (τ⁻¹ • y)

theorem eq_of_complex_lem_1102 {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (τ g : Gal(L/K)) :
    complexDef_448 ρ (τ⁻¹ * g * τ) = complexDef_448 ρ g := by
  have h : ρ τ * ρ τ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp only [complexDef_448, map_mul]
  rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc, h, mul_one]

open scoped Classical in
theorem trace_linear_map_mem_of_ideal_lem {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    (σ : Gal(L/K)) (hσ : algHomDef_140 v σ Q) (A : Module.End ℂ (submoduleIdealAlgHomDef ρ Q))
    (hA : ∀ x : submoduleIdealAlgHomDef ρ Q, (A x : V) = ρ σ x) (j : ℕ) :
    ∑ g ∈ Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q), complexDef_448 ρ g =
      ((Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q)).card : ℂ) *
        LinearMap.trace ℂ (submoduleIdealAlgHomDef ρ Q) (A ^ j) := by
  have aux_sym_8919 : ∀ f : Gal(L/K) → ℂ, ∑ g ∈ Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q), f g =
      ∑ h : Q.inertia Gal(L/K), f ((h : Gal(L/K)) * σ ^ j) := by
    intro f
    refine (Finset.sum_nbij' (fun g => g * (σ ^ j)⁻¹) (fun h => h * σ ^ j) ?_ ?_ ?_ ?_ ?_).trans
      (Finset.sum_subtype (Finset.univ.filter (· ∈ Q.inertia Gal(L/K))) (by simp)
        (fun h => f (h * σ ^ j)))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact (card_iff_of_ideal_lem_2 hσ j g).mp hg
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact (card_iff_of_ideal_lem_2 hσ j _).mpr (by simpa using hh)
    · intro g _
      simp
    · intro h _
      simp
    · intro g _
      simp
  have hcard : ((Finset.univ.filter (fun g : Gal(L/K) =>
        ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q)).card : ℂ) =
      Fintype.card (Q.inertia Gal(L/K)) := by
    simpa using aux_sym_8919 (fun _ => 1)
  rw [aux_sym_8919, hcard]
  obtain ⟨S, h_step_38171⟩ : ∃ S : Module.End ℂ V, S = ∑ h : Q.inertia Gal(L/K), ρ (h : Gal(L/K)) :=
    ⟨_, rfl⟩
  have hS : ∀ x, S x ∈ submoduleIdealAlgHomDef ρ Q := by
    intro x
    rw [submoduleIdealAlgHomDef, Representation.mem_invariants]
    intro h'
    simp only [h_step_38171, LinearMap.sum_apply, map_sum, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype]
    exact Fintype.sum_equiv (Equiv.mulLeft h') _ _ (fun h => by simp [map_mul])
  have hS2 : ∀ x ∈ submoduleIdealAlgHomDef ρ Q, S x = (Fintype.card (Q.inertia Gal(L/K)) : ℂ) • x := by
    intro x hx
    rw [submoduleIdealAlgHomDef, Representation.mem_invariants] at hx
    rw [h_step_38171, LinearMap.sum_apply, Finset.sum_congr rfl (fun h _ => by simpa using hx h),
      Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have h_step_7165 : ∀ k : ℕ, ∀ x : submoduleIdealAlgHomDef ρ Q, ((A ^ k) x : V) = ρ (σ ^ k) x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, hA, ih, pow_succ', map_mul, Module.End.mul_apply]
  let π : V →ₗ[ℂ] submoduleIdealAlgHomDef ρ Q := S.codRestrict (submoduleIdealAlgHomDef ρ Q) hS
  have aux_sym_6793 : ρ (σ ^ j) * S = (submoduleIdealAlgHomDef ρ Q).subtype ∘ₗ ((A ^ j) ∘ₗ π) := by
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      h_step_7165]
    rfl
  have aux_sym_4295 : π ∘ₗ (submoduleIdealAlgHomDef ρ Q).subtype =
      (Fintype.card (Q.inertia Gal(L/K)) : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Submodule.coe_smul, π, LinearMap.codRestrict_apply]
    exact hS2 x x.2
  simp only [complexDef_448, map_mul]
  rw [← map_sum (LinearMap.trace ℂ V), ← Finset.sum_mul, ← h_step_38171, LinearMap.trace_mul_comm, aux_sym_6793,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc, aux_sym_4295, LinearMap.comp_smul, LinearMap.comp_id,
    map_smul, smul_eq_mul]

theorem trace_linear_map_eq_of_galois_lem [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (𝓞 L)) (hQ : Q.IsPrime) (h_step_40344 : Q.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    (σ : Gal(L/K)) (hσ : algHomDef_140 v σ Q) (A : Module.End ℂ (submoduleIdealAlgHomDef ρ Q))
    (hA : ∀ x : submoduleIdealAlgHomDef ρ Q, (A x : V) = ρ σ x) (j : ℕ) (hj : 1 ≤ j) :
    complexSumDef_3 (complexDef_448 ρ) v j = LinearMap.trace ℂ (submoduleIdealAlgHomDef ρ Q) (A ^ j) := by
  classical
  have h_step_11660 : ∀ Q' : Ideal (𝓞 L), Q'.IsPrime →
      Q'.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal → ∃ τ : Gal(L/K), τ • Q = Q' := by
    intro Q' hQ' h_step_15984
    haveI : Q.LiesOver v.asIdeal := ⟨h_step_40344.symm⟩
    haveI : Q'.LiesOver v.asIdeal := ⟨h_step_15984.symm⟩
    exact Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal Q Q' Gal(L/K)
  have hfin : (idealAlgHomCardDef_3 (L := L) v j).Finite := by
    refine (Set.finite_range (fun p : Gal(L/K) × Gal(L/K) => (p.1 • Q, p.2))).subset ?_
    rintro ⟨Q', g⟩ ⟨hQ', h_step_15984, -⟩
    obtain ⟨τ, hτ⟩ := h_step_11660 Q' hQ' h_step_15984
    exact ⟨(τ, g), by simp [hτ]⟩
  rw [complexSumDef_3, finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]
  let F : Ideal (𝓞 L) → Finset Gal(L/K) := fun Q' => Finset.univ.filter
    (fun g : Gal(L/K) => ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q')
  have h_step_735 : ∀ Q' g, g ∈ F Q' ↔
      ∀ y : 𝓞 L, g • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ Q' := by
    intro Q' g
    simp [F]
  have h_step_6372 : σ ^ j ∈ F Q := (h_step_735 _ _).mpr (card_mem_of_ideal_lem_2 hσ j)
  refine complex_card_eq_of_finset_lem _ ⟨(Q, σ ^ j), hfin.mem_toFinset.mpr ⟨hQ, h_step_40344, card_mem_of_ideal_lem_2 hσ j⟩⟩
    (complexDef_448 ρ) _ (F Q).card (Finset.card_ne_zero_of_mem h_step_6372) ?_
  intro a ha
  obtain ⟨⟨a', aux_sym_6713⟩, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨aux_sym_4153, aux_sym_2090, -⟩ := hfin.mem_toFinset.mp hx
  obtain ⟨τ, rfl⟩ := h_step_11660 a' aux_sym_4153 aux_sym_2090
  have h_step_23817 : hfin.toFinset.filter (fun x => x.1 = τ • Q) = (F (τ • Q)).image (Prod.mk (τ • Q)) := by
    ext ⟨b, g⟩
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_image, Prod.mk.injEq,
      h_step_735]
    constructor
    · rintro ⟨⟨-, -, hg⟩, rfl⟩
      exact ⟨g, hg, rfl, rfl⟩
    · rintro ⟨g', hg', rfl, rfl⟩
      exact ⟨⟨aux_sym_4153, aux_sym_2090, hg'⟩, rfl⟩
  have hconj : ∀ g, g ∈ F (τ • Q) ↔ τ⁻¹ * g * τ ∈ F Q := fun g => by
    rw [h_step_735, h_step_735, iff_of_ideal_lem_22]
  have h_step_14939 : ∀ g ∈ F Q, τ * g * τ⁻¹ ∈ F (τ • Q) := fun g hg => by
    rw [hconj, show τ⁻¹ * (τ * g * τ⁻¹) * τ = g by group]
    exact hg
  have h_step_4355 : ∑ g ∈ F (τ • Q), complexDef_448 ρ g = ∑ g ∈ F Q, complexDef_448 ρ g :=
    Finset.sum_nbij' (fun g => τ⁻¹ * g * τ) (fun g => τ * g * τ⁻¹) (fun g hg => (hconj g).mp hg)
      h_step_14939 (fun g _ => by group) (fun g _ => by group) (fun g _ => (eq_of_complex_lem_1102 ρ τ g).symm)
  have h_step_19443 : (F (τ • Q)).card = (F Q).card :=
    Finset.card_nbij' (fun g => τ⁻¹ * g * τ) (fun g => τ * g * τ⁻¹) (fun g hg => (hconj g).mp hg)
      h_step_14939 (fun g _ => by group) (fun g _ => by group)
  rw [h_step_23817, Finset.sum_image (fun x _ y _ h => Prod.mk_right_injective _ h),
    Finset.card_image_of_injective _ (Prod.mk_right_injective _)]
  refine ⟨?_, h_step_19443⟩
  dsimp only
  rw [h_step_4355]
  exact trace_linear_map_mem_of_ideal_lem ρ v Q σ hσ A hA j

end aux_sym_10207.AuxNs135
