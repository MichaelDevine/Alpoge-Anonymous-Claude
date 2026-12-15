import Proofs.WittSubspace.WittSubspaceNs612EvalMvpolyPoly554
import Proofs.WittSubspace.WittSubspaceNs360FinPlaceLog
import Proofs.WittSubspace.WittSubspaceWeightsNs12WittSubspacePred14
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem
import Proofs.WittSubspace.ExplicitBoundsMvpolyPoly56

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 NumberField Module _root_.AbcStatement Height

private theorem fin_place_log_supp_eq_lem {F φ : Type} [Field F] [NumberField F]
    [Finite φ] (x : φ → F) (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F ↦ Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f ↦ Function.mulSupport fun w : FinitePlace F ↦ w (x f))
    fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw ↦ Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem witt_subspace_eq_of_inf_place_fin_place_lem_10 {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x y : φ → F) (hx : ∀ f, x f ≠ 0) (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    infPlaceFinPlaceDef_2 (fun f ↦ x f ^ m * y f ^ k) a b = m * infPlaceFinPlaceDef_2 x a b + k * infPlaceFinPlaceDef_2 y a b := by
  have key (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
      Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t := by
    rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
      (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs (z : φ → F) (c : ℝ) (hz : ∀ f, z f ≠ 0) :
      (Function.support fun w : FinitePlace F ↦ c * Real.log (w (z (b w)))).Finite :=
    (fin_place_log_supp_eq_lem z hz b).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) +
        k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
      (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [infPlaceFinPlaceDef_2]
  rw [e1, e2]
  ring

theorem witt_subspace_exists_of_mvpoly_poly_lem_14 (family : WittSubspaceWeightsNs12.IsAbelianHeightsExistsPred40)
    (product : IsMvpolyPolyIdealLtPred8 fun _ ↦ True) (γ Φ B : Type) [Finite γ] [Finite Φ] [Finite B]
    (s : ℕ) (𝓜 : WittSubspaceNs940.ArtinGaloisNs3096 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hI : IsMvpolyPolyPropPred122 𝓜 I) (hI' : IsMvpolyPolyPropPred108 𝓜 I) (n k : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ e : ℕ, ∀ (𝒞 : Set (WittSubspaceNs338 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite →
      IsMvpolyPolyPropPred184 𝓜 I 𝒞 l D n k p₀ →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
            (a : InfinitePlace F → WittSubspaceNs338 Φ B s) (b : FinitePlace F → WittSubspaceNs338 Φ B s),
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → IsMvpolyPolyPropPred66 I c →
            (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
            (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
            mvpolyPolyDef_56 c t 𝓜.dl ≠ 0 → mvpolyPolyDef_1012 c t ϑ 𝓜.W = 0 →
            (∀ f, mvpolyPolyDef_56 c t 𝓜.dl * v f = mvpolyPolyDef_1012 c t ϑ (𝓜.el f)) →
            (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) →
            (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
            d * J ≤ infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs338 Φ B s ↦ κ.wittSubspaceDef_534 𝓜 l D v u) a b →
            IsMvpolyPolyInfPlaceExistsPred10 e (r * J) t := by
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite B
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hI hI' n hn
  set tensorPower : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with h_step_hyp_55388
  obtain ⟨e, he⟩ := hD' k tensorPower
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 h_step_hyp_44314 r hr ↦ ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, h_step_hyp_35400, formHeight, h_step_hyp_29500⟩ :=
    witt_prime_prop_lem γ Φ B s 𝓜 𝒞 (fun f ↦ { f.1 with N := tensorPower * f.1.N }) (tensorPower * l) (tensorPower * D + D')
  have h_mem_hyp_342 : 𝒜.SchemesCurvesNs68 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, h_step_hyp_43780, h_step_hyp_37974, hR₀⟩ := h_step_hyp_44314 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ h_step_hyp_43780 h_step_hyp_37974
    have hR (i : Fin m) (f : 𝒞) : ∃ R, R ∈ IsSubmoduleAbsLePred p _ _ 1 e ∧
        WittSubspaceNs338.PolynomialRingsNs232 𝓜 { f.1 with N := tensorPower * f.1.N } (tensorPower * l) (tensorPower * D + D') p n c (Q i) R := by
      obtain ⟨R₀, h_step_hyp_24014, h_step_hyp_47318⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h_step_hyp_24014 h_step_hyp_47318
    choose R h_step_hyp_58844 h_poly_hyp_88 using hR
    refine ⟨m, Q, A, R, h, hh, IsPolyCoeffNatDegLePred6, h_step_hyp_40868, fun i ↦ ⟨WittSubspaceNs1048.witt_subspace_mem_lem_182 (hA i).1 ?_,
      fun f ↦ ⟨WittSubspaceNs1048.witt_subspace_mem_lem_182 (h_step_hyp_58844 i f) ?_,
        formHeight p n c f (Q i) (R i f) (h_poly_hyp_88 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, h_eq_hyp_8450⟩ := product γ (Fin s) Bool (TowerConstants Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn
    (h_step_hyp_35400 I hI) h_mem_hyp_342 1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg val_fld_2606 core_arithmetic_eq_lem_15176 hu hdl hW h_le_hyp_4608 ha hb horder
  have matrix_eq_zero_lem_168 : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, witt_subspace_prop_of_mvpoly_poly_lem_138, -, -⟩ := hI F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW h_le_hyp_4608
  have abs_sum_le_lem_246 (g : Φ) : v g ≠ 0 := fun h0 ↦ by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_hyp_11244 (κ : WittSubspaceNs338 Φ B s) (l₀ D₀ : ℕ) : κ.wittSubspaceDef_534 𝓜 l₀ D₀ v u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (abs_sum_le_lem_246 _)) (pow_ne_zero _ (abs_sum_le_lem_246 _))) (Units.ne_zero _)
  obtain ⟨hD0, h_prod_ne_zero_hyp_6, hz, hβ⟩ := h_step_hyp_29500 F c t ϑ v u hdl hW h_le_hyp_4608
  have hle (x : ℝ) (hx : x ≤ max (max C C') 0) : x * J ≤ max (max C C') 0 * J :=
    mul_le_mul_of_nonneg_right hx matrix_eq_zero_lem_168
  let a' : InfinitePlace F → 𝒞 := fun w ↦ ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w ↦ ⟨b w, (hb w).1⟩
  have h_eq_hyp_9734 : (fun f : 𝒞 ↦ mvpolyPolyDef_1012 c (Sum.elim t fun j ↦ (u j : F)) ϑ (𝒜.β f) /
      mvpolyPolyDef_56 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) =
      fun f : 𝒞 ↦ f.1.wittSubspaceDef_534 𝓜 l D v u ^ tensorPower * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [WittSubspaceNs338.wittSubspaceDef_534, Units.val_pow_eq_pow_val]
    ring
  have hsum := witt_subspace_eq_of_inf_place_fin_place_lem_10 (fun f : 𝒞 ↦ f.1.wittSubspaceDef_534 𝓜 l D v u) (fun f : 𝒞 ↦ v f.1.top)
    (fun f ↦ h_step_hyp_11244 _ _ _) (fun f ↦ abs_sum_le_lem_246 _) tensorPower D' a' b'
  have hS : infPlaceFinPlaceDef_2 (fun f : 𝒞 ↦ f.1.wittSubspaceDef_534 𝓜 l D v u) a' b' =
      infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs338 Φ B s ↦ κ.wittSubspaceDef_534 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ infPlaceFinPlaceDef_2 (fun f : 𝒞 ↦ v f.1.top) a' b' := by
    have := WittSubspaceNs360.fin_place_log_height_le_of_inf_place_lem_4 v abs_sum_le_lem_246 (fun w ↦ (a w).top) (fun w ↦ (b w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg (g : Φ) : logHeight₁ (v g) ≤ d * (max C 0 * J) := by
      have h1 := core_arithmetic_eq_lem_15176 g
      rw [AbcStatement.ht, hd, div_le_iff₀ core_arithmetic_exists_lem_828] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) matrix_eq_zero_lem_168
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 core_arithmetic_exists_lem_828.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ ↦ hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_eq_hyp_6708 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ tensorPower := by
    rw [h_step_hyp_55388]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have h_step_hyp_30152 : 1 * J ≤ infPlaceFinPlaceDef_2 (fun f : 𝒞 ↦ mvpolyPolyDef_1012 c (Sum.elim t fun j ↦ (u j : F)) ϑ
      (𝒜.β f) / mvpolyPolyDef_56 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) a' b' := by
    rw [h_eq_hyp_9734, hsum, hS]
    have h_le_hyp_3272 : 0 ≤ (d : ℝ) * J := mul_nonneg core_arithmetic_exists_lem_828.le matrix_eq_zero_lem_168
    have h1 : (tensorPower : ℝ) * (d * J) ≤
        tensorPower * infPlaceFinPlaceDef_2 (fun κ : WittSubspaceNs338 Φ B s ↦ κ.wittSubspaceDef_534 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * infPlaceFinPlaceDef_2 (fun f : 𝒞 ↦ v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ tensorPower * (d * J) :=
      mul_le_mul_of_nonneg_right h_eq_hyp_6708 h_le_hyp_3272
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast (show 0 < d by exact_mod_cast core_arithmetic_exists_lem_828)
    have h5 : J ≤ d * J := le_mul_of_one_le_left matrix_eq_zero_lem_168 core_arithmetic_eq_lem_3242
    linarith
  exact h_eq_hyp_8450 F hd J c (Sum.elim t fun j ↦ (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i ↦ match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← witt_subspace_prop_of_mvpoly_poly_lem_138 i]
        exact (core_arithmetic_eq_lem_15176 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (val_fld_2606.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 h_prod_ne_zero_hyp_6
    (fun f h0 ↦ h_step_hyp_11244 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i ↦ by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i ↦ by rw [hz (a' w) i]; exact (ha w).2 i) h_step_hyp_30152

end ExplicitBounds.WittSubspaceNs612

end
