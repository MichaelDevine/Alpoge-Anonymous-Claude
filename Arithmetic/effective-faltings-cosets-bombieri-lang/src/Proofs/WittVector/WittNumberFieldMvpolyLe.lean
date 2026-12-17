module

public import Proofs.WittVector.WittNumberFieldMvpoly27

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
namespace WittNumberFieldNs
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem le_of_mvpoly_submodule_lem {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem aux_mem_lem_718 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep}
    (h : Q ∈ submoduleDef_85 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun b hb => (aux_iff_lem_956.1 h b hb).le.trans hγ

theorem aux_lem_17059 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : AuxStruct4 K dep}
    (h : Q ∈ submoduleDef_45 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun b hb => (aux_sym_6919.1 h b hb).trans hγ

theorem aux_le_lem_3350 (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : aux_sym_3628 p κ (AuxStruct4 K fun _ : ν => n)) : aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := by
  unfold aux_sym_8787
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => aux_lem_17059 hQ ?_)
  exact_mod_cast hk

end Gen

theorem aux_le_lem_1299 (k : ℕ) : k ≤ aux_sym_10515 k := (Nat.le_self_pow two_ne_zero k).trans (aux_le_lem_1841 k)

section h_step_11505
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem mvpoly_coeff_of_witt_lem_2 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end h_step_11505

theorem witt_mvpoly_mem_of_number_field_lem (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (aux_sym_1256.aux_sym_7932 p)))) (h_step_22260 : wittPrimeCoeffDef_25)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (X (u j, i))) ^ e) ∈
      Submodule.span (aux_sym_1256.aux_sym_7932 p) {aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom _) (numberFieldMvpolyEvalDef_11 co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ)))) (aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (X (u j, i))) =
      aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => h_step_22260 p (aux_sym_1256.aux_sym_7932 p) ι d n _ (u j, i)
  have hA : (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ)))) (∏ i, aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)),
      mvpoly_coeff_of_witt_lem_2 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, aux_sym_2947⟩ : ∃ E : ℤ, numberFieldMvpolyEvalDef_11 co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom _) (numberFieldMvpolyEvalDef_11 co Nf z u j)) =
      (E : (aux_sym_1256.aux_sym_7932 p)) • aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have aux_sym_3652 : (E : (aux_sym_1256.aux_sym_7932 p)) * (E : (aux_sym_1256.aux_sym_7932 p)) = 1 := by rw [← Int.cast_mul, aux_sym_2947, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (aux_sym_1256.aux_sym_7932 p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, aux_sym_3652, one_pow, mul_one]

theorem aux_sym_10726 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (aux_sym_1256.aux_sym_7932 p))) (h_step_3224 : ¬ (p : ℤ) ∣ Δ)
    (aux_sym_8282 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)) (Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (aux_sym_1256.aux_sym_7932 p))) = σ x := by
  have aux_sym_5060 : ∀ w : (WittVector p (aux_sym_1256.aux_sym_7932 p)), WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))).coeff 0 = (Δ : (aux_sym_1256.aux_sym_7932 p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (aux_sym_1256.aux_sym_7932 p))) Δ
    rw [h0]
    intro h
    exact h_step_3224 ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p Δ).1 h)
  simp only [aux_sym_5060]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (aux_sym_1256.aux_sym_7932 p))) =
        Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [aux_sym_8282 x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end WittNumberFieldNs

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

theorem aux_lem_4268 : auxDef_4378 := by
  intro h_step_28045 h_step_54047 h_step_22260 h_step_1423 h_step_7717 aux_sym_6804 h_step_32495 h_step_53849 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ h_step_46611 _hn h_step_53245 hρ hrel h_step_3224 hσ h_step_17180 G hG
  have hN := h_step_53849 F d θ f Δ co Nf p σ hθ h_step_53245 hσ
  have aux_sym_6589 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (fun q : ι × Fin d => co (z q.1) q.2)) ((wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine h_step_17180 _ (h_step_1423 p (aux_sym_1256.aux_sym_7932 p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (aux_sym_10515 k) s (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + auxDef_4297 k) γ (fun j => γ j + auxDef_4297 k * k)
      (fun j _ => (∏ i, aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (X (u j, i))) ^ g j)
      (fun j _ => aux_sym_2528 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom _) (numberFieldMvpolyEvalDef_11 co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine WittNumberFieldNs.le_of_mvpoly_submodule_lem _ _ _ fun P hP a ha => ?_
      have hd := h_step_28045 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine WittNumberFieldNs.aux_mem_lem_718 hd ?_
      have h1 : aux_sym_377 p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := aux_sym_6919.1 hP a ha
      exact h1.trans (by exact_mod_cast WittNumberFieldNs.aux_le_lem_1299 k)
    · intro j _
      refine WittNumberFieldNs.le_of_mvpoly_submodule_lem _ _ _ fun P hP a ha => ?_
      have hP1 : aux_sym_377 p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        aux_sym_6919.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : aux_sym_377 p (fun q : ι × Fin d => τ q.1) a ≤ γ j := aux_sym_6919.1 (Submodule.mem_inf.1 hP).2 a ha
      have aux_sym_1538 := WittNumberFieldNs.aux_mem_lem_718 (h_step_28045 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have aux_sym_5488 := WittNumberFieldNs.aux_mem_lem_718 (h_step_28045 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ auxDef_4297 k := by unfold auxDef_4297; positivity
      have h3 := h_step_7717 p (aux_sym_1256.aux_sym_7932 p) (ι × Fin d) n k (fun q => τ q.1) (auxDef_4297 k) (γ j) hδ (Submodule.mem_inf.2 ⟨aux_sym_1538, aux_sym_5488⟩)
      exact Submodule.mem_inf.2 ⟨WittNumberFieldNs.aux_lem_17059 aux_sym_1538 (by exact_mod_cast WittNumberFieldNs.aux_le_lem_1299 k), h3⟩
    · exact (aux_sym_6804 p (aux_sym_1256.aux_sym_7932 p) (ι × Fin d) κ d n k (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p)) (ρ' i))
        (h_step_32495 F d ι κ n k θ f Δ co ρ' ρ p σ hθ h_step_3224 hρ hrel)).trans
        (WittNumberFieldNs.aux_le_lem_3350 p n (WittNumberFieldNs.aux_le_lem_1299 k) _)
    · intro j _ _
      exact WittNumberFieldNs.witt_mvpoly_mem_of_number_field_lem p n θ Δ co Nf z u σ h_step_22260 hN j (g j)
  have hE := h_step_54047 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ))) (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (fun q : ι × Fin d => co (z q.1) q.2))
  have aux_sym_2202 : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p)) ((fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => WittNumberFieldNs.aux_sym_10726 p θ Δ co (σ q.2) h_step_3224 hθ.coord (z q.1)
  have key : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (wittRingHomAlgHomDef_4 p (aux_sym_1256.aux_sym_7932 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (aux_sym_1256.aux_sym_7932 p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n)) aux_sym_2202.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact aux_sym_6589)

end aux_sym_5167
