import Proofs.MvPolynomial.MvpolyMatrixFinrank16

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

theorem eq_of_finrank_lem_4 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem finrank_le_lem_62 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem aux_subset_lem_45 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : aux_sym_3628 g) : aux_sym_179 𝔩 τ ⊆ aux_sym_179 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem lt_of_ring_hom_complex_lem (c0 : AuxNs195) {ρ : ℂ ≃+* ℂ} {a b : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 ρ a b u) :
    ∀ N, 0 < N → ∃ v, AuxNs1940 N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem finrank_le_lem_59 (c0 : AuxNs195) (aux_sym_10146 : aux_sym_6164) {ρ : ℂ ≃+* ℂ} {a b : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 ρ a b u)
    {𝔩 h_step_24355 : Lie g} (c : AuxNs339 u h_step_24355 𝔩) : Module.finrank ℚ h_step_24355 ≤ Module.finrank ℚ 𝔩 :=
  (aux_sym_10146 g u m.aux_sym_6375 (lt_of_ring_hom_complex_lem c0 m) h_step_24355.toSubmodule 𝔩.toSubmodule c).1
theorem of_ring_hom_complex_lem_78 {ρ : ℂ ≃+* ℂ} {a b x y : aux_sym_3628 g} {u v : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 ρ a b u) (mv : AuxNs1714 ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : AuxNs1940 N' (v N') (u N')) : AuxNs1940 N (v N) (u N) :=
  aux_sym_10467 (mv.aux_sym_6375 N N' h0 d) (aux_sym_10467 (aux_sym_7137 d c) (aux_lem_27892 (m.aux_sym_6375 N N' h0 d)))

theorem aux_sym_1626 (h2 : AuxNs459) (h_step_256 : aux_sym_10759) (h_step_42554 : AuxNs5713) (h12 : aux_sym_11004) (aux_sym_3939 : compactDef_3) {𝔩 𝔪 : Lie g} {τ x : aux_sym_3628 g}
    {Γ : Subgroup (aux_sym_5458 g)} (ht : AuxNs458 𝔩 τ) (hm : aux_sym_5787 𝔪 x) (s : aux_sym_179 𝔩 τ ⊆ aux_sym_1032 Γ (aux_sym_179 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, aux_sym_8668 (aux_sym_345 γ.1) 𝔪 𝔩 ∧
      aux_sym_47 γ.1 '' aux_sym_179 𝔪 x = aux_sym_179 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((aux_sym_3939 g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨h_step_6904, c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = h_step_6904 := eq_of_finrank_lem_4 (((h_step_42554 g 𝔩 τ).2 ht).2.2 h_step_6904 _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((h_step_256 g 𝔩 _ (n hm)).2.1 τ (h (h_step_256 g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem aux_sym_6317 (h2 : AuxNs459) (h_step_256 : aux_sym_10759) (h_step_42554 : AuxNs5713) (h12 : aux_sym_11004) (aux_sym_3939 : compactDef_3) (alg : auxDef_11124) (c0 : AuxNs195) (c1 : AuxNs335) (aux_sym_10146 : aux_sym_6164)
    (aux_sym_10046 : aux_sym_8862) (aux_sym_6327 : aux_sym_10324) (tr : F.aux_sym_10769) : aux_sym_6541 := by
  intro g M σ τ τ' u 𝔩 aux_sym_8248 aux_sym_6313 mk ht
  obtain ⟨𝒯, l⟩ := aux_sym_8248.2 M aux_sym_8248.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := aux_sym_8248.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (aux_sym_2561 σ.symm u' (2 * M ^ 2)) = aux_sym_2561 σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨h_step_4254, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := aux_sym_6327 g M σ.symm τ' τ u' 𝔩 τ aux_sym_8248 aux_sym_6313 mk' ht
  obtain ⟨h_step_32465, x₂, y₂, aux_sym_2424, t₂, -, m₂, k₂, s₂⟩ := aux_sym_6327 g M σ τ τ' u h_step_4254 x₁ aux_sym_8248 aux_sym_6313 mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have aux_sym_5944 := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have h_step_36164 := (alg g M 𝒯 l).1 h_step_4254 x₁ t₁.1
  have s₀ : aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ) ⊆ F.aux_sym_4418 (flip (aux_sym_2561 σ u (2 * M ^ 2))) (aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 h_step_4254 x₁)) := by
    intro p hp
    rw [← (co.2 _ aux_sym_5944.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := finrank_le_lem_59 c0 aux_sym_10146 m₁ k₁
  have r₂ := finrank_le_lem_59 c0 aux_sym_10146 m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := aux_sym_1626 h2 h_step_256 h_step_42554 h12 aux_sym_3939 ht t₂.1 (((subset_of_subgroup_lem_4 h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← aux_eq_lem_8051 h2 hγ (aux_subset_lem_81 h_step_32465 x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ h_step_36164.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : aux_sym_5355 h_step_4254 x₁ = aux_sym_5355 𝔩 τ := by
    rw [← aux_sym_5944.2, ← h_step_36164.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, aux_sym_10976⟩ := aux_sym_10046 g M σ τ τ' u h_step_4254 x₁ (aux_sym_179 𝔩 τ) aux_sym_8248 mk t₁.1 (h_step_256 g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨h_step_53088, l'⟩ := aux_sym_8248.2 M' a b; (alg g M' h_step_53088 l').2 𝔩 τ ht.1)
    fun p hp => s₀ (subset_of_subgroup_lem_4 h2 _ _ hp)
  obtain ⟨h_step_24355, -, r', h'⟩ := move h2 h12 δ h_step_4254
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ aux_sym_10976
  obtain ⟨-, e₂, d₂⟩ := (h_step_256 g h_step_24355 _ (t t₁).1).2.1 τ' hδ
  exact ⟨h_step_24355, ((h_step_42554 g h_step_24355 _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ aux_sym_10976⟩

theorem aux_sym_4986 (h2 : AuxNs459) (h_step_256 : aux_sym_10759) (h_step_42554 : AuxNs5713) (h12 : aux_sym_11004) (aux_sym_3939 : compactDef_3) (c0 : AuxNs195) (c2 : aux_sym_2246) (aux_sym_10146 : aux_sym_6164) (aux_sym_6327 : aux_sym_10324) :
    aux_sym_2359 := by
  intro g M σ τ τ' u 𝔩 h_step_24355 aux_sym_8248 aux_sym_6313 mk ht ht' rk aux_sym_10976
  have p0 : 0 < 2 * M ^ 2 := by have := aux_sym_8248.1; positivity
  have hX' := aux_subset_lem_81 h_step_24355 τ'
  constructor
  · obtain ⟨𝔪, x'', x, aux_sym_2424, t₂, gen, m₂, k₂, s₂⟩ := aux_sym_6327 g M σ τ τ' u h_step_24355 τ' aux_sym_8248 aux_sym_6313 mk ht'
    obtain ⟨γ, -, aux_sym_4629, e, -⟩ := aux_sym_1626 h2 h_step_256 h_step_42554 h12 aux_sym_3939 ht t₂.1 (Γ := aux_sym_472 g M)
      (fun p hp => let ⟨q, hq, r⟩ := aux_sym_10976 _ p0 p hp; s₂ ⟨q, subset_of_subgroup_lem_4 h2 _ _ hq, r⟩)
      ((finrank_le_lem_59 c0 aux_sym_10146 m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := aux_sym_10976 N hN (aux_sym_47 γ.1 x'') (e ▸ ⟨x'', (h_step_256 g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x aux_sym_2424 m₂).2 γ q u₁ m₁
    have aux_sym_3044 := (c2 g h_step_24355 τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, aux_eq_lem_14113, one_mul, mul_assoc, aux_eq_lem_14113, mul_one]
    obtain ⟨B, hB, aux_sym_519⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((aux_sym_4629 _).2 (by
      rw [aux_eq_lem_16242, ← aux_sym_2869, ← aux_sym_2869, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (aux_sym_3044 _).1 hB
      rwa [aux_eq_lem_16242, ← aux_sym_2869, ← aux_sym_2869] at this
    · have e1 := aux_sym_4059.1 c₁
      have e2 := aux_sym_4059.1 (cβ N hN)
      have aux_sym_7858 := aux_sym_4059.1 aux_sym_519
      have aux_sym_755 := congrArg (aux_sym_3555 N) (aux_eq_lem_14113 γ)
      have aux_sym_6595 := congrArg (aux_sym_3555 N) (aux_eq_lem_1484 β)
      have aux_sym_8197 := congrArg (aux_sym_3555 N) eA
      rw [aux_sym_4059]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize aux_sym_3555 N (γ⁻¹).1 * aux_sym_3555 N A * aux_sym_3555 N γ.1 = A' at *
      calc aux_sym_3555 N (u N) * aux_sym_3555 N A = aux_sym_3555 N (u N) * aux_sym_3555 N γ.1 * A' * aux_sym_3555 N (γ⁻¹).1 := by
            rw [← aux_sym_8197]; simp only [mul_assoc]
        _ = aux_sym_3555 N β.1 * (aux_sym_3555 N (aux_sym_2424 N) * A') * aux_sym_3555 N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = aux_sym_3555 N β.1 * aux_sym_3555 N B * (aux_sym_3555 N (β⁻¹).1 * aux_sym_3555 N β.1) * aux_sym_3555 N (aux_sym_2424 N) * aux_sym_3555 N (γ⁻¹).1 := by
            rw [aux_sym_7858, aux_sym_6595]; simp only [mul_assoc, one_mul, mul_one]
        _ = aux_sym_3555 N β.1 * aux_sym_3555 N B * aux_sym_3555 N (β⁻¹).1 * (aux_sym_3555 N β.1 * aux_sym_3555 N (aux_sym_2424 N)) * aux_sym_3555 N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, aux_sym_755, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := aux_sym_10976 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := aux_sym_10126 ((aux_sym_3939 g h_step_24355 τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : aux_sym_5458 g, aux_sym_47 (β⁻¹).1 '' aux_sym_179 h_step_24355 τ' = Y ∧ ∃ q ∈ aux_sym_179 h_step_24355 τ', ∃ v, AuxNs1714 σ τ₁ q v ∧
        (∀ K, 0 < K → AuxNs1940 K (v K) (β.1 * u₀ K)) ∧ AuxNs1940 n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, of_ring_hom_complex_lem_78 mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := aux_sym_10976 n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [aux_sym_324 h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, aux_eq_lem_2164 h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : aux_sym_5458 g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have aux_sym_2364 : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', h_step_56152, c', d'⟩ := h (4 * N) aux_sym_2364
    have key : ∀ K, 0 < K → K ∣ 4 * N → AuxNs1940 K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine aux_sym_10467 (c K hK) ?_
      have := aux_sym_10034 (aux_sym_7878 K (β * β'⁻¹).1) (aux_sym_10467 (aux_lem_27892 (c' K hK)) (of_ring_hom_complex_lem_78 mk h_step_56152 aux_sym_2364 hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := lt_of_ring_hom_complex_lem c0 mk 4 (by norm_num)
      have a := aux_sym_10034 (aux_sym_10467 (aux_lem_27892 d) (key 4 (by norm_num) (Dvd.intro N rfl))) (aux_sym_7878 4 w)
      have b := aux_sym_10034 (aux_sym_7878 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact aux_sym_10467 (aux_lem_27892 b) (aux_sym_10467 (aux_lem_27892 a) hw)
    · have := aux_eq_lem_12731 h2 hX' e
      rw [inv_inv] at this
      rw [aux_eq_lem_5628 h2 _ _ hX', e', this]

theorem conj : auxDef_12731 := by
  intro lv aux_sym_6313 h4 h_step_256 h_step_42554 h_step_11541 h_step_8262 h_step_17156 c0 aux_sym_10146 aux_sym_6317 aux_sym_4986 aux_sym_9575 g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := aux_sym_6313 g
  have aux_sym_8248 : AuxNs4472 g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have h_step_38290 : complexDef_74 g (M₀ * M₁) := l₁ _ aux_sym_8248.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ aux_sym_5808 g, aux_sym_7570 (aux_decl_364 τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have aux_sym_8482 : ∀ σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u → ∃ h_step_20775 h_step_7456 𝔥 : Lie g, aux_sym_5787 h_step_20775 τ ∧ aux_sym_179 h_step_20775 τ = aux_sym_179 (aux_decl_364 τ) τ ∧
      AuxNs458 h_step_7456 τ' ∧ AuxNs339 u h_step_20775 h_step_7456 ∧ aux_sym_7570 𝔥 τ' ∧ aux_sym_179 h_step_7456 τ' ⊆ aux_sym_179 𝔥 τ' ∧ aux_sym_5355 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, aux_sym_3558, -⟩ := (h_step_11541 g τ).2.1 _ (adm τ mk.src)
    obtain ⟨h_step_20775, -, t, e, -⟩ := (h_step_42554 g _ τ).1 n
    obtain ⟨h_step_7456, t', r, d, aux_sym_10976⟩ := aux_sym_6317 g _ σ τ τ' u h_step_20775 aux_sym_8248 h_step_38290 mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, h_step_8262 g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := aux_sym_10976 1 one_pos x (by rw [e, ← aux_sym_3558]; exact hx)
    obtain ⟨n', e', d'⟩ := (h_step_256 g h_step_7456 τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (h_step_11541 g x').2.2.1 h_step_7456 n'
    obtain ⟨aux_sym_10014, aux_sym_1602, -, aux_sym_9766, -⟩ := (h_step_11541 g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (h_step_256 g h_step_7456 τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (h_step_256 g 𝔥 x' aux_sym_10014).2.1 τ' (aux_sym_1602 ▸ mem)
    have z := (h_step_17156 g).2 x' (aux_sym_9575 g σ x x' v mv cm)
    have le : aux_sym_5355 h_step_20775 τ ≤ sd τ := (((h_step_256 g h_step_20775 τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨h_step_20775, h_step_7456, 𝔥, t.1, e, t', (aux_sym_4986 g _ σ τ τ' u h_step_20775 h_step_7456 aux_sym_8248 h_step_38290 mk t t' r aux_sym_10976).1, (aux_sym_9766 τ').1 mem,
      by rw [e₂, ← aux_sym_1602]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : aux_sym_3628 g) u, AuxNs1714 σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := aux_sym_8482 σ τ τ' u mk
    ((h_step_11541 g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have aux_sym_4847 : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨aux_sym_4847, fun 𝔩 t => ?_⟩
  obtain ⟨h_step_24355, t', r, d, aux_sym_10976⟩ := aux_sym_6317 g _ σ τ τ' u 𝔩 aux_sym_8248 h_step_38290 mk t
  obtain ⟨k, last⟩ := aux_sym_4986 g _ σ τ τ' u 𝔩 h_step_24355 aux_sym_8248 h_step_38290 mk t t' r aux_sym_10976
  refine ⟨h_step_24355, t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨h_step_20775, h_step_7456, 𝔥, n₀, e₀, t₀, k₀, a, s, aux_sym_1602⟩ := aux_sym_8482 σ τ τ' u mk
  have n' := ((h_step_11541 g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : aux_sym_179 (aux_decl_364 τ') τ' = aux_sym_179 𝔥 τ' :=
    (((h_step_256 g _ τ' n').2.2.2.1 𝔥 ((h_step_11541 g τ').2.1 𝔥 a).1).2
      (aux_subset_lem_45 (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (aux_sym_1602.trans aux_sym_4847.ge)
  have l1 : h_step_7456 ≤ aux_decl_364 τ' := ((h_step_42554 g h_step_7456 τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have aux_sym_1247 : 𝔩 ≤ h_step_20775 := ((h_step_42554 g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ aux_subset_lem_45 hl τ)
  have k₁ : AuxNs339 u 𝔩 (h_step_24355 ⊓ h_step_7456 : Lie g) :=
    (aux_sym_10146 g u mk.aux_sym_6375 (lt_of_ring_hom_complex_lem c0 mk) 𝔩.toSubmodule h_step_24355.toSubmodule k).2.1 h_step_7456.toSubmodule
      fun N hN A hA => k₀ N hN A (aux_sym_1247 hA)
  have := eq_of_finrank_lem_4 (inf_le_left : h_step_24355 ⊓ h_step_7456 ≤ h_step_24355) (r.le.trans (finrank_le_lem_59 c0 aux_sym_10146 mk k₁))
  exact this ▸ inf_le_right.trans l1

end aux_sym_918
end aux_sym_9078
