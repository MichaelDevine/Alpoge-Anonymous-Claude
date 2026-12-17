module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq31
public import Proofs.MvPolynomial.MvpolyRingHomAlgHom38
public import Proofs.Derivation.DerivationMvpolyAlgHom6
public import Proofs.Derivation.DerivationMvpolyPolyEq25
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq35
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly89
public import Proofs.Matrix.MatrixSubmoduleRingHomEq6
public import Proofs.Derivation.DerivationMvpolySubmoduleEqZero2
public import Proofs.Derivation.DerivationMvpolyPolyEq19
public import Proofs.MvPolynomial.MvpolyPolyRingHom49
public import Proofs.Polynomial.PolyRingHomCardEq
public import Proofs.MvPolynomial.MvpolyPolyIdealEq14
public import Proofs.MvPolynomial.MvpolyPolyMatrix92

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4625
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem ne_zero_of_poly_alg_hom_lem_4 (h_step_38211 : AuxNs4208) (h_step_50854 : AuxNs5537) {G G' G'' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G')
    (hJ' : AuxNs156 1 G' G'') (hT : AuxNs210 G) (h_step_52494 : AuxNs2489 G G') (h_step_5210 : aux_decl_773 G) (h_step_23698 : AuxNs4747 G)
    (aux_sym_3059 : AuxNs1276 G) (h_step_8240 : matrixSubmoduleRingHomDef_2 G) (S : AuxNs1802) (g : ℕ) (θ : S.k) (hS : S.AuxNs3915 g θ)
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (P : S.G.AuxStruct13 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1)))
    (Ψ : S.AuxNs1184 g P o ξ T) (σ : S.E ≃ₐ[S.k] S.E) (h_step_10905 : ∀ t ∈ Ψ.V, σ t = t)
    (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree) (h0 : Φ.coeff 0 ≠ 0)
    (hΦs : aux_decl_931 g Φ) (x : S.G.AuxStruct13 S.E) (w : Fin (S.r + 1) → S.E) (hxw : x.AuxNs346 w)
    (hgen : AuxNs1889 (G'' g) ξ T w) (h_step_34320 : Polynomial.aeval (S.aux_sym_47 σ) Φ x ∈ Ψ.H) :
    ∃ (q : S.G.AuxStruct13 S.E) (N : ℕ), x - q ∈ Ψ.H ∧ N ≠ 0 ∧ N ∣ (G'' g).factorial ∧ (S.aux_sym_47 σ ^ N) q = q := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hG : aux_sym_8606 G := aux_sym_5952.1
  have hG' : aux_sym_8606 G' := hJ'.1
  have hGG' : ∀ b, G b ≤ G' b := fun b => (hG.aux_sym_5424 b).trans (by simpa using aux_sym_5952.2 b)
  obtain ⟨_, ⟨h_step_34185, hμ, -, h_step_47391, -, h_step_39204, -, -⟩, -⟩ := id hS
  set n := Φ.natDegree with h_step_51294
  have hng : n ≤ g := hΦs.1
  have hpg : Ψ.p ≤ g := Ψ.constants.2.1
  let aux_sym_7894 : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) → S.E := fun j =>
    j.elim (algebraMap S.k S.E θ) (Sum.elim (fun aux_sym_10261 => Ψ.lam aux_sym_10261.1 aux_sym_10261.2) fun aux_sym_3428 => (σ ^ (aux_sym_3428.1 : ℕ)) (w aux_sym_3428.2))
  have h_step_10088 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) =
      Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 := by simp
  obtain ⟨m, Ω₁, _, _, _, W, T', hgm, h_step_40784, hspec, hbasis, hsize, h_step_7366⟩ :=
    h_step_52494 (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) _ S.E aux_sym_7894 (by omega)
  let _ : Algebra S.k Ω₁ := ((algebraMap S.E Ω₁).comp (algebraMap S.k S.E)).toAlgebra
  have : IsScalarTower S.k S.E Ω₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω₁ := charZero_of_injective_algebraMap (algebraMap S.E Ω₁).injective
  have aux_sym_7610 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) ≤ m := by omega
  have h_step_15236 : g ≤ m := by omega
  have hrm : S.r + 1 ≤ m := by omega
  have h_step_13203 : Fintype.card T' ≤ m := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T').trans aux_sym_7610
  have h_step_44813 : 2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g ≤ G'^[6] g := by
    rw [h_step_10088]
    have h1 : Ψ.p * S.ω.g ≤ G'^[1] g := hG'.aux_sym_351 (i := 0) hpg h_step_39204
    have h2 : (n + 1) * (S.r + 1) ≤ G'^[2] g :=
      hG'.aux_sym_351 (i := 1) (by have := hG'.aux_le_lem_9459 1 g; omega) (by have := hG'.aux_le_lem_9459 1 g; omega)
    have h3 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) ≤ G'^[3] g := hG'.aux_sym_266 (hG'.up h1 (by norm_num)) h2
    have h4 : Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1 ≤ G'^[4] g :=
      hG'.aux_sym_266 h3 (by have := hG'.aux_le_lem_9459 3 g; omega)
    have h5 : 2 * (Ψ.p * S.ω.g + (n + 1) * (S.r + 1) + 1) ≤ G'^[5] g :=
      hG'.aux_sym_351 (by have := hG'.aux_le_lem_9459 4 g; omega) h4
    exact hG'.aux_sym_266 h5 (hG'.aux_sym_582 5 g)
  have h_step_9677 : m ≤ G'^[7] g := by
    have h1 := hG.aux_sym_582 50 m
    have h2 : G' (2 * Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) + g) ≤
        G'^[7] g := by
      have := hG'.1 h_step_44813
      rwa [← Function.iterate_succ_apply' G' 6 g] at this
    omega
  have h_step_25556 : ∀ k b, G^[k] b ≤ G'^[k] b := by
    intro k
    induction k with
    | zero => intro b; exact le_rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hGG' _).trans (hG'.1 (ih b))
  have hbound : ∀ k, k ≤ 80 → G^[k] m ≤ G'' g := by
    intro k hk
    have h1 : G^[k] m ≤ G'^[k + 7] g := by
      rw [Function.iterate_add_apply]; exact (h_step_25556 k m).trans (hG'.aux_sym_3857 le_rfl h_step_9677)
    have h2 : G'^[k + 7] g ≤ aux_sym_5167.V.aux_sym_7037.aux_sym_1727 G' g :=
      hG'.aux_le_lem_5661 (by have := hG'.aux_le_lem_9459 99 g; have := hG'.aux_sym_582 99 g; omega)
    exact h1.trans (h2.trans (by simpa using hJ'.2 g))
  have hrel : ∀ h : MvPolynomial _ ℤ, aux_sym_388 (G^[50] m) h → aeval aux_sym_7894 h = 0 → aeval W h = 0 :=
    fun h hb h0 => by_contra fun aux_sym_8036 => h_step_7366 h hb aux_sym_8036 h0
  have h_step_15053 : AlgebraicIndependent S.E fun t : T' => W t := hbasis.1
  have h_step_36468 : AlgebraicIndependent ℚ fun t : T' => W t := (S.aux_iff_lem_1309 _).1 h_step_15053
  have h_step_41713 : g ≤ G^[50] m := h_step_15236.trans (hG.aux_sym_582 50 m)
  have h_step_15602 : W none = algebraMap S.k Ω₁ θ := by
    rw [alg_hom_eq_of_mvpoly_aeval_lem_3 W aux_sym_7894 hspec hrel none (by
      obtain ⟨μ, hμ0, h_step_34433, h_step_37279⟩ := hμ
      refine ⟨μ, hμ0, h_step_34433.mono h_step_41713, ?_⟩
      change aeval (algebraMap S.k S.E ∘ fun _ : Unit => θ) μ = 0
      rw [aeval_algebraMap_apply, h_step_37279, map_zero])]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω₁ θ).symm
  have h_step_45875 : ∀ b a, W (some (Sum.inl (b, a))) = algebraMap S.E Ω₁ (Ψ.lam b a) := fun b a =>
    alg_hom_eq_of_mvpoly_aeval_lem_3 W aux_sym_7894 hspec hrel _
      ((Ψ.constants.1.2 _ (Ψ.constants.2.2 b a)).mono h_step_41713)
  let aux_sym_2944 : Fin (n + 1) → Fin (S.r + 1) → Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    fun i l => some (Sum.inr (i, l))
  have hwo : S.ω.auxDef_5983 o w := aux_lem_5089 S Ψ.sized.1 hgen.1
  have h_step_51372 : ∀ i, S.ω.auxDef_5983 o fun l => aux_sym_7894 (aux_sym_2944 i l) := fun i => of_alg_hom_lem_196 S (σ ^ (i : ℕ)) hwo
  have h_step_51250 : ∀ i, S.ω.auxDef_5983 o fun l => W (aux_sym_2944 i l) := fun i =>
    of_mvpoly_alg_hom_lem_5 S hS W aux_sym_7894 (by have := hG.aux_le_lem_9459 50 m; omega) hrel none h_step_15602 rfl (aux_sym_2944 i) (h_step_51372 i)
  have h_step_6079 : ∀ i, ∃ Z : S.G.AuxStruct13 Ω₁, Z.AuxNs346 fun l => W (aux_sym_2944 i l) := fun i =>
    AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous (h_step_51250 i).2.2 ⟨o, (h_step_51250 i).1, by rw [(h_step_51250 i).2.1]; exact one_ne_zero⟩
  choose aux_sym_3628 h_step_26073 using h_step_6079
  have aux_sym_2202 : ∀ i : Fin (n + 1), ((S.aux_sym_47 σ ^ (i : ℕ)) x).AuxNs346 fun l => aux_sym_7894 (aux_sym_2944 i l) := fun i => by
    rw [aux_lem_631]; exact of_alg_hom_lem_151 S _ hxw
  have h_step_28567 : ∑ i : Fin (n + 1), Φ.coeff i • (S.aux_sym_47 σ ^ (i : ℕ)) x ∈ Ψ.H := by
    have e : Polynomial.aeval (S.aux_sym_47 σ) Φ x = ∑ i : Fin (n + 1), Φ.coeff i • (S.aux_sym_47 σ ^ (i : ℕ)) x := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Fin.sum_univ_eq_sum_range
        (fun i => Φ.coeff i • (S.aux_sym_47 σ ^ i) x)]
      simp only [LinearMap.smul_apply]
      rfl
    exact e ▸ h_step_34320
  have h_step_24344 : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin Ψ.p),
      ∑ i : Fin (n + 1), (Φ.coeff i : Ω₁) * ∑ a, Ψ.lam b a • S.derivationDef_128 D (aux_sym_3628 i) a = 0 :=
    fun D b => sum_eq_zero_of_derivation_mvpoly_lem h_step_38211 hG h_step_23698 aux_sym_3059 S g θ hS Ψ W T' aux_sym_7894 m h_step_15053 hsize hspec h_step_7366 aux_sym_7610 h_step_15236
      (by omega) aux_sym_3628 (fun i => (S.aux_sym_47 σ ^ (i : ℕ)) x) aux_sym_2944 h_step_26073 aux_sym_2202 (fun i => Φ.coeff i)
      (fun i => (hΦs.2 i).trans h_step_15236) h_step_28567 D b
  let a : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun aux_sym_3428 => (aux_sym_3428.1.castSucc, aux_sym_3428.2))
  let b : Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1)) →
      Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1)) :=
    Option.map (Sum.map id fun aux_sym_3428 => (aux_sym_3428.1.succ, aux_sym_3428.2))
  have hab : ∀ j, aux_sym_7894 (b j) = σ.toRingEquiv (aux_sym_7894 (a j)) := by
    rintro (_ | (aux_sym_10261 | aux_sym_3428))
    · exact (σ.commutes θ).symm
    · exact (h_step_10905 _ (Ψ.constants.2.2 _ _)).symm
    · change (σ ^ ((aux_sym_3428.1.succ : Fin (n + 1)) : ℕ)) (w aux_sym_3428.2) = σ ((σ ^ ((aux_sym_3428.1.castSucc : Fin (n + 1)) : ℕ)) (w aux_sym_3428.2))
      rw [Fin.val_succ, Fin.val_castSucc, pow_succ', AlgEquiv.mul_apply]
  have h_step_24126 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤ m := by
    have : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) =
        Ψ.p * S.ω.g + n * (S.r + 1) + 1 := by simp
    rw [this]; rw [h_step_10088] at aux_sym_7610; nlinarith
  obtain ⟨s₀, hs₀⟩ := aux_lem_3381 hG h_step_5210 W T' h_step_36468 m hsize h_step_13203 h_step_24126 aux_sym_7894 hspec hrel σ.toRingEquiv a b hab
  have h_step_12793 : s₀ (algebraMap S.k Ω₁ θ) = algebraMap S.k Ω₁ θ := by rw [← h_step_15602]; exact hs₀ none
  have h_step_53052 : ∀ c : S.k, s₀ (algebraMap S.k Ω₁ c) = algebraMap S.k Ω₁ c := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := h_step_34185 ▸ IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_step_12793
    | algebraMap x => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let s : Ω₁ ≃ₐ[S.k] Ω₁ := AlgEquiv.ofRingEquiv (f := s₀) h_step_53052
  obtain ⟨τ, hτ⟩ := aux_lem_17797 (E := S.E) s₀
  have h_step_38603 : ∀ b a, τ (Ψ.lam b a) = Ψ.lam b a := fun b' a' => (algebraMap S.E Ω₁).injective (by
    rw [← hτ, ← h_step_45875]; exact hs₀ (some (Sum.inl (b', a'))))
  have hshift : ∀ i : Fin n, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (aux_sym_3628 i.castSucc) = aux_sym_3628 i.succ := fun i =>
    AuxNs3590.AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (h_step_26073 i.castSucc)) (by
      convert h_step_26073 i.succ using 1
      funext l
      exact hs₀ (some (Sum.inr (i, l))))
  have hV := derivation_poly_eq_of_ring_hom_lem S Ψ.lam Φ hn aux_sym_3628 s τ hτ h_step_38603 hshift h_step_24344
  obtain ⟨h_step_565, Q₀, h_step_38679, h_step_25532, h_step_47954, h_step_12634, hframe, h_step_7201, h_step_15757⟩ := aux_lem_9416 hG hT h_step_23698 S g Ψ W T' aux_sym_7894 m
    h_step_15053 hsize hspec h_step_7366 aux_sym_7610 h_step_15236 hrm (aux_sym_2944 0) (aux_sym_3628 0) (h_step_26073 0) (h_step_51250 0) x w hxw (fun l => by simp [aux_sym_7894, aux_sym_2944])
    (hbound 1 (by norm_num)) hgen
  obtain ⟨q, e, h_step_16659, h_step_36868, h_step_42657, h_step_26873, hquot⟩ := derivation_mvpoly_ne_zero_of_alg_hom_lem hG hT S hS (W ∘ a) (fun t : T' => W t) h_step_36468 m
    h_step_15236 (by
      have h1 : Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin n × Fin (S.r + 1))) ≤
          Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [h_step_10088]; simp
      have h2 : Fintype.card T' ≤ Fintype.card (Option (Fin Ψ.p × Fin S.ω.g ⊕ Fin (n + 1) × Fin (S.r + 1))) := by
        rw [Fintype.card_coe]; exact Finset.card_le_univ T'
      omega) (fun j => hsize (a j)) none h_step_15602 Ψ.lam (fun b' a' => some (Sum.inl (b', a'))) (fun b' a' => h_step_45875 b' a')
    o (fun i : Fin n => aux_sym_3628 i.castSucc) (fun i l => some (Sum.inr (i, l))) (fun i => h_step_26073 i.castSucc)
    (fun i => h_step_51250 i.castSucc)
  have h_step_41092 : (⟨0, hn⟩ : Fin n).castSucc = 0 := Fin.ext rfl
  have h_step_19592 : ∀ l, IsAlgebraic (gen fun aux_sym_1530 : Fin q × (Fin n × Fin Ψ.p) => e aux_sym_1530.1 aux_sym_1530.2) (h_step_565 l) := fun l =>
    of_derivation_submodule_lem_2 h_step_50854 S hn Ψ.lam (fun i : Fin n => aux_sym_3628 i.castSucc) (by simpa [h_step_41092] using hframe) e h_step_16659 h_step_36868
      h_step_26873 (h_step_565 l) fun D hD => h_step_12634 D (by simpa [h_step_41092] using hD) l
  obtain ⟨aux_sym_2079, M, hxq, aux_sym_7333, h_step_33150, hMq⟩ := card_ne_zero_of_mvpoly_matrix_lem hG hT h_step_8240 S W T' aux_sym_7894 m h_step_36468 hsize hspec h_step_7366 aux_sym_7610
    hrm σ s₀ a b hab hs₀ (AuxNs2606.aux_decl_775 Φ Ψ.p) (AuxNs2606.of_poly_coeff_lem_30 Ψ.p h0) _ hV e
    h_step_16659 h_step_36868 h_step_42657 h_step_26873 hquot (aux_sym_2944 0) (aux_sym_3628 0) (h_step_26073 0) h_step_565 Q₀ h_step_38679 h_step_25532 Ψ.H h_step_47954 T h_step_7201 h_step_15236 h_step_15757 h_step_19592 x
    (by simpa [aux_sym_7894, aux_sym_2944] using hxw)
  refine ⟨aux_sym_2079, M, hxq, aux_sym_7333, h_step_33150.trans ?_, hMq⟩
  have h_step_10881 : Fintype.card (Fin n × Fin Ψ.p) ≤ G^[1] m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.aux_sym_351 (i := 0) (hng.trans h_step_15236) (hpg.trans h_step_15236)
  have h1 : G (Fintype.card (Fin n × Fin Ψ.p)) ≤ G^[30] m := hG.up (hG.aux_le_lem_6 h_step_10881) (by norm_num)
  have h2 : G (Fintype.card (Fin n × Fin Ψ.p)) + G^[30] m ≤ G'' g :=
    (hG.aux_sym_266 h1 le_rfl).trans (hbound 31 (by norm_num))
  exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial h2)

end AuxNs3019.AuxNs3294.AuxNs4625
