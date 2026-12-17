import Proofs.Scheme.SchemeIntermediateFieldMvpoly2

set_option autoImplicit false
noncomputable section
namespace AuxNs893.S
open aux_sym_9078.F aux_sym_3620 aux_sym_3620.AuxNs317 aux_sym_3620.aux_sym_4146 aux_sym_3620.aux_sym_8411 MvPolynomial IntermediateField
open aux_sym_9078 (aux_sym_5591)

theorem mvpoly_complex_ne_zero_of_scheme_lem (f : aux_sym_4831) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {aux_sym_1043 : Set A → Prop}
    {sp : A → Set A} {AuxStruct232 : Set A → ℕ → Prop} {ζ : ℂ} (hM : AuxNs400 X θ 𝒯) (hS : Spec X θ aux_sym_1043 sp AuxStruct232 ζ) (hζ : ζ ∈ aux_sym_4014)
    {S : Set A} (h : aux_sym_1043 S) {w n : ℕ} (hw : dim X (aux_sym_4243 θ) S = w)
    (hn : ∀ (c₀ : κ) (j : Fin w → κ) (s : Fin w → ℂ),
      (aux_sym_138 θ c₀ '' {τ ∈ S | θ τ c₀ ≠ 0 ∧ aux_sym_138 θ c₀ τ ∘ j = s}).Countable → ∀ Q : Finset A,
      (∀ p ∈ Q, p ∈ S ∧ θ p c₀ ≠ 0 ∧ aux_sym_138 θ c₀ p ∘ j = s) → (∀ p ∈ Q, ∀ q ∈ Q, aux_sym_5591 (θ p) (θ q) → p = q) → Q.card ≤ n)
    (c : Fin (w + 2) → κ) : ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ AuxNs781 aux_sym_4014 ((w + 1) * n + 1) P ∧
      ∀ τ ∈ S, eval (θ τ ∘ c) P = 0 := by
  classical
  have hac : IsAlgClosed aux_sym_4014 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : Countable aux_sym_4014 := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hN := f.fld_1254 A X (aux_sym_4243 θ) (f.fld_1818 A κ X θ 𝒯 hM).1
  obtain ⟨aux_sym_8367, aux_sym_3724⟩ := hS.sub S h
  have cl := ((f.fld_560 A κ X θ).1 S aux_sym_8367.1).2.1 _ aux_sym_3724
  have sub : S ⊆ X := by obtain ⟨T, -, e⟩ := cl; rw [e]; exact Set.sep_subset _ _
  have aux_sym_2767 : ∀ τ ∈ S, aux_decl_367 X θ aux_sym_4014 τ ⊆ S := fun τ hτ y hy => by
    obtain ⟨T, hT, e⟩ := cl
    rw [e] at hτ ⊢
    exact ⟨hy.1, fun u hu => hy.2 u (hT hu) (hτ.2 u hu)⟩
  have p2 := fun τ hτ => ((f.fld_1557 A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 aux_sym_4014 hac τ (sub hτ)).2
  obtain ⟨p, hp, hl⟩ := (f.fld_1557 A κ X θ 𝒯 hM).1 S aux_sym_4014 aux_sym_8367 (Set.countable_coe_iff.1 hK)
  have alg : ∀ c₀ (j : Fin w → κ) s, AlgebraicIndependent aux_sym_4014 s → ∀ τ ∈ S, θ τ c₀ ≠ 0 → aux_sym_138 θ c₀ τ ∘ j = s → ∀ a,
      aux_sym_138 θ c₀ τ a ∈ algebraicClosure (aux_sym_991 aux_sym_4014 1 s) ℂ := fun c₀ j s hs τ hτ hc e a => by
    refine complex_mem_of_subfield_lem (K := aux_sym_4014) s
      (fun k hk => isAlgebraic_algebraMap (⟨k, le_of_complex_lem_56 s hk⟩ : aux_sym_991 aux_sym_4014 1 s)) (mem_of_complex_lem_114 _) hs _ fun hi => ?_
    have h1 := ((p2 τ hτ c₀ hc).2 _).2 ⟨Fin.cons a j, by rw [Fin.comp_cons, e]; exact hi⟩
    have h2 := hN.2.2.2.1 _ _ (aux_sym_2767 τ hτ)
    omega
  have deg : ∀ c₀ (j : Fin w → κ), θ p c₀ ≠ 0 → AlgebraicIndependent aux_sym_4014 (aux_sym_138 θ c₀ p ∘ j) →
      AuxNs823 (aux_sym_991 aux_sym_4014 1 (aux_sym_138 θ c₀ p ∘ j)) n (θ p) := fun c₀ j hc hs => by
    have hE := of_complex_lem_437 (K := aux_sym_4014) (ζ := 1) (aux_sym_138 θ c₀ p ∘ j)
    obtain ⟨d, σ, s1, -, ⟨L, a1, a2, a3⟩, s2⟩ := (f.fld_2850 _ hE).2.2 κ (θ p) (hM.ne p (sub hp)) fun c₁ a => by
      rw [← aux_sym_122.eq_of_complex_lem_428 hc]
      exact mem_algebraicClosure_iff.1 (div_mem (alg c₀ j _ hs p hp hc rfl a) (alg c₀ j _ hs p hp hc rfl c₁))
    have z := fun i => s1 i ζ (le_of_complex_lem_56 _ hζ)
    choose q hq _ using fun i => hS.aux_sym_7594 (σ i) (z i) p (sub hp)
    have inj : ∀ i i', aux_sym_5591 (θ (q i)) (θ (q i')) → i = i' := fun i i' e =>
      s2 i i' (of_complex_lem_831 (hq i).2.2 (hq i').2.2 e)
    refine ⟨L, a1, a2.trans ?_, a3⟩
    have := hn c₀ j (aux_sym_138 θ c₀ p ∘ j) ((Set.countable_pi (s := fun _ : κ =>
        ((algebraicClosure (aux_sym_991 aux_sym_4014 1 (aux_sym_138 θ c₀ p ∘ j)) ℂ).toSubfield : Set ℂ))
        fun _ => Set.countable_coe_iff.1 (complex_of_subfield_lem_5 _)).mono (by
          rintro _ ⟨τ, b, rfl⟩ a
          exact alg c₀ j _ hs τ b.1 b.2.1 b.2.2 a)) (Finset.univ.image q)
      (Finset.forall_mem_image.2 fun i _ => by
        obtain ⟨a, a0, e⟩ := (hq i).2.2
        have e' : ∀ c, θ (q i) c = a * σ i (θ p c) := fun c => by simpa using congrFun e c
        refine ⟨(((((f.fld_2746 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ hM hS).2.2 (σ i) (z i)).2 p (q i) (hq i)).2 _
          fun y hy => s1 i y (le_of_complex_lem_56 _ hy)).2 S cl).1.1 hp, ?_, funext fun k => ?_⟩
        · rw [e']; exact mul_ne_zero a0 ((map_ne_zero _).2 hc)
        · have := s1 i _ (mem_of_complex_lem_114 (K := aux_sym_4014) (ζ := 1) (aux_sym_138 θ c₀ p ∘ j) k)
          simp only [Function.comp, aux_sym_138, map_div₀] at this ⊢
          rw [e', e', mul_div_mul_left _ _ a0, this])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ e => congrArg q (inj i i' e))
    rwa [Finset.card_image_of_injective _ fun i i' e => inj i i' ⟨1, one_ne_zero, by rw [e, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin] at this
  have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) aux_sym_4014), P ≠ 0 ∧ k ≤ (w + 1) * n + 1 ∧
      P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap aux_sym_4014 ℂ) (rename c P)) = 0 := by
    by_cases hc : θ p (c 0) = 0
    · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
    obtain ⟨R, r1, r2, aux_sym_1252⟩ := aux_ne_zero_lem_520 (A := aux_sym_4014) (n := 1 * n) (aux_sym_138 θ (c 0) p)
      (((p2 p hp _ hc).2 w).1 (hw.ge.trans (hN.2.2.2.1 _ _ hl))) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := deg _ j hc hj
        exact of_subfield_complex_lem_13 (of_intermediate_field_complex_lem_3 one_pos (one_pow 1) _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap aux_sym_4014 _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
      (c ∘ Fin.succ)
    obtain ⟨P, p1, aux_sym_838, aux_sym_2364⟩ := aux_lem_83 R r1
    refine ⟨_, P, p1, (r2.trans (by rw [one_mul])).trans (Nat.le_succ _), aux_sym_838, ?_⟩
    rw [← aux_sym_122.eval_iff_of_mvpoly_complex_lem_2 (aux_sym_838.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← aux_sym_1252, ← aux_sym_2364]
    congr 2
    funext i
    exact Fin.cases (div_self hc) (fun _ => rfl) i
  obtain ⟨k, P, p1, aux_sym_838, aux_sym_2364, aux_sym_7726⟩ := this
  refine ⟨map (algebraMap aux_sym_4014 ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap aux_sym_4014 ℂ).injective)).2 p1,
    ⟨⟨k, aux_sym_838, aux_sym_2364.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
  rw [← eval_rename, ← map_rename]
  exact (hl hτ).2 _ ⟨k, _, aux_sym_2364.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ aux_sym_7726

end AuxNs893.S
