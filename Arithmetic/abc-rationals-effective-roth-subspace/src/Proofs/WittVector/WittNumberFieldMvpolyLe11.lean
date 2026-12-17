import Proofs.WittVector.WittNumberFieldMvpoly55
import Proofs.WittVector.WittMvpolySubmoduleEq52
import Proofs.WittVector.WittNumberFieldMvpolyEq7
import Proofs.WittVector.WittPrime2

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

private theorem aux_le_lem_5842 {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ} {ω : ν → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p (fun _ : ν => n) K ω γ ≤ submoduleDef_45 p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem aux_le_lem_3350 (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (r : aux_sym_3628 p κ (AuxStruct4 K
        fun _ : ν => n)) : aux_sym_5167.aux_sym_8787 p K n k r ≤ aux_sym_5167.aux_sym_8787 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (aux_le_lem_5842 (by exact_mod_cast hk)))

private theorem aux_le_lem_808 (k : ℕ) : k ≤ auxDef_10304 k :=
  (Nat.le_self_pow two_ne_zero k).trans (aux_le_lem_1225 k)

private theorem le_of_witt_prime_lem_3 (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (submoduleDef_45 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (wittRingHomAlgHomDef_4 p K ι d n c).toLinearMap ≤
        submoduleDef_45 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [submoduleDef_45, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show aux_sym_377 p _ b = _ from hb).trans_le ha)
    (mem_of_witt_prime_lem_4 p K ι d n c ω a)

private theorem prod_exists_of_witt_mvpoly_lem (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, wittRingHomAlgHomDef_4 p K ι d n (fun q a => δ * w q a)
        (∏ i, aux_sym_2528 p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • aux_sym_2528 p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have aux_sym_8159 : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [coeff_sum_of_witt_lem_2, hφ]
  rw [← map_prod, aux_sym_8159, map_smul]

private theorem witt_sum_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (aux_sym_8282 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (aux_sym_1256.aux_sym_7932 p)) = σ x := by
  have hu := aux_sym_4781.AuxNs265.aux_lem_16232 p (aux_sym_1256.aux_sym_7932 p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← aux_sym_8282, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

theorem of_witt_number_field_lem_3 {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))} (hT : NumberFieldPolyFinrankStruct F d θ f Δ co)
    (h_step_53245 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (aux_sym_8921 : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (aux_sym_45 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p)))
    (h_step_17180 : mvpolyPrimeAevalDef_20 p n s (auxDef_10304 k) ρ'
      (fun q => τ q.1 + auxDef_4297 k) (fun j => γ j + auxDef_4297 k * k)
      (numberFieldMvpolyEvalDef_7 co Nf z u) g (fun q => co (z q.1) q.2)) :
    wittNumberFieldMvpolyDef_9 p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (aux_sym_1256.aux_sym_7932 p) := fun q a =>
    Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ auxDef_10304 k := by exact_mod_cast aux_le_lem_808 k
  have hδ : 0 ≤ auxDef_4297 k := by unfold auxDef_4297; positivity
  have aux_sym_5060 := le_of_witt_prime_lem_3 p (K := aux_sym_1256.aux_sym_7932 p) (ι := ι) (n := n) c
  have hD : (submoduleDef_45 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) 1 k).map
      (wittRingHomAlgHomDef_4 p _ ι d n c).toLinearMap ≤
      submoduleDef_45 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) 1 (auxDef_10304 k) :=
    (aux_sym_5060 (fun _ => 1) k).trans (aux_le_lem_5842 hk)
  have hB : ∀ j < s, (submoduleDef_45 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) 1 k ⊓
      submoduleDef_45 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (fun q => τ q.1) (γ j)).map
        (wittRingHomAlgHomDef_4 p _ ι d n c).toLinearMap ≤
      submoduleDef_45 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) 1 (auxDef_10304 k) ⊓
        submoduleDef_45 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (fun q => τ q.1 + auxDef_4297 k)
          (γ j + auxDef_4297 k * k) := by
    intro j _
    have e := le_of_prime_lem_10 p (aux_sym_1256.aux_sym_7932 p) (ι × Fin d) n k (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (aux_sym_5060 (fun _ => 1) k) (aux_sym_5060 τ (γ j))).trans e
  have h0 := (le_of_witt_ring_hom_lem p k (wittRingHomAlgHomDef_4 p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (aux_sym_1256.aux_sym_7932 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (ρ q.1))
    (fun i => aeval (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' i))
    (witt_ring_hom_of_number_field_lem n k θ Δ ρ' ρ p σ hp aux_sym_8921 hrel)).trans
      (aux_le_lem_3350 p n (aux_le_lem_808 k) _)
  have hN := sum_prod_eq_of_witt_lem θ Nf p σ h_step_53245 hσ
  have hU : ∀ j < s, ∀ _ : Unit, wittRingHomAlgHomDef_4 p _ ι d n c
      ((∏ i, aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (X (u j, i))) ^ g j) ∈
      Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)
        (map (Int.castRingHom _) (numberFieldMvpolyEvalDef_7 co Nf z u j)) ^ g j} := by
    intro j _ _
    obtain ⟨t, ht⟩ := prod_exists_of_witt_mvpoly_lem p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have aux_sym_6589 := h_step_17180 _ (le_of_submodule_alg_hom_lem p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have aux_sym_2202 : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)) (c q.2 a) *
        wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, wittDef_21]
    exact witt_sum_eq_of_number_field_lem hp hT.aux_sym_684 (σ q.2) (z q.1)
  rw [← aux_sym_2202, ← witt_alg_hom_of_prime_lem]
  exact aux_sym_6589

end aux_sym_4781.AuxNs4956
