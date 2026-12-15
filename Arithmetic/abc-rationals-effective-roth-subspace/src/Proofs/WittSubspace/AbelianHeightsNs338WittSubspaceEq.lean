import Proofs.WittSubspace.AbelianHeightsNs338DerivSumEq

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2 MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V PolynomialRingsNs1930.WittSubspaceNs138 Arithmetic2.V.EffectiveForm
  WittSubspaceNs526
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem witt_subspace_eq_lem_1236 {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ}
    (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) :
        β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) =
      (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂

theorem card_le_lem_790 : IsWittSubspaceEqPred240 := by
  classical
  intro hS _ h_step_hyp_36448 h_step_hyp_18126 hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl h_eq_hyp_5914 p _ hp c hc
      Ω _ _ T Θ v matrix_linear_exists_lem_288 hinj
  have h_card_hyp_20 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have ConvexMeasureNs670 : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have h_le_hyp_8842 : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans ConvexMeasureNs670
  have MatrixLinearNs360 : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have h_card_hyp_4 : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W :=
      (Nat.mul_le_mul h_card_hyp_20 (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (AlgClosureLoc6 p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := h_eq_hyp_5914 _ _ T Θ v (witt_subspace_eq_of_mvpoly_poly_lem_422 φ hc) matrix_linear_exists_lem_288
  obtain ⟨⟨b₁, -, b₃, b₄, h_le_hyp_11920, b₆⟩, ⟨-, -, h_le_hyp_15390, -, b₈, h_le_hyp_10398⟩, -⟩ :=
    h_eq_hyp_5914 _ _ _ _ _ (witt_subspace_eq_of_mvpoly_poly_lem_422 cc (witt_subspace_eq_of_mvpoly_poly_lem_422 φ hc)) (witt_subspace_eq_lem_3208 cc matrix_linear_exists_lem_288)
  simp only [WittSubspaceNs788.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ h_le_hyp_11920 b₆ h_le_hyp_15390 b₈ h_le_hyp_10398
  set x : ArtinGaloisNs1088 p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have core_arithmetic_eq_lem_15206 : ∀ P, WittSubspaceNs940.wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) x (MatrixLinearNs1236.PolynomialRingsNs14.subst (c ∘ j) P) =
      mvpolyPolyDef_56 (φ ∘ c ∘ j) x P := mvpoly_poly_abs_lt_lem_14 φ _ x
  obtain ⟨Q, hQ⟩ := h_step_hyp_36448 p (AlgClosureLoc6 p) σ (Fin r)
      (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (c ∘ j) (𝓛.ρ i)) K δ l y
      (by simpa using hr) h_card_hyp_20
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← witt_subspace_eq_of_mvpoly_poly_lem_2, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (AlgClosureLoc6 p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
      Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have h_step_hyp_60470 := h_step_hyp_18126 p (2 ^ l) (AlgClosureLoc6 p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => MatrixLinearNs1236.PolynomialRingsNs14.subst (c ∘ j) (P i)) x
        (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [core_arithmetic_eq_lem_15206] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(polynomial_rings_eq_of_mvpoly_poly_lem_294 _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval
          (fun l => (x l).coeff 0) (MatrixLinearNs1236.PolynomialRingsNs14.subst
              (WittVector.constantCoeff ∘ c ∘ j) P) =
          mvpolyPolyDef_56 ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := mvpoly_poly_abs_lt_lem_14 _ _ _
      simp only [IsMvpolyPolyPropPred238, witt_subspace_eq_of_mvpoly_poly_lem_2, deriv_eq_of_mvpoly_poly_lem_6, e]
      refine ⟨?_, fun w h₀ h => polynomial_rings_eq_zero_of_matrix_deriv_lem b₄
        (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero (v := fun i => w (.inl i))
            (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(polynomial_rings_eq_of_mvpoly_poly_lem_294 _ _ _).trans (h_le_hyp_11920 i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i)
              (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hi]
          exact (deriv_sum_eq_of_mvpoly_poly_lem_94 _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i,
          .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (ConvexMeasureNs106 fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) =>
        2 ^ l + 1) → ConvexMeasureNs106 fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _))))
            (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [deriv_eq_of_mvpoly_poly_lem_6, core_arithmetic_eq_lem_15206]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (deriv_sum_eq_of_mvpoly_poly_lem_70 cc _ _ _)).trans
          ((deriv_sum_eq_of_mvpoly_poly_lem_94 _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (deriv_sum_eq_of_mvpoly_poly_lem_70 cc _ _ _)).trans
            (h_le_hyp_15390 k i))
  obtain ⟨Q', h_step_hyp_55038, h_step_hyp_47526, hR⟩ := hT p (2 ^ l) (AlgClosureLoc6 p) Ω σ _ r' r D W l' _ Q x
      (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (core_arithmetic_eq_lem_15206 _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans
          ((matrix_det_eq_of_mvpoly_poly_lem_20 _ _ _ _).trans (matrix_det_eq_of_mvpoly_poly_lem_20 (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) h_step_hyp_60470
    (fun i a => by
      simp only [deriv_eq_of_mvpoly_poly_lem_6, core_arithmetic_eq_lem_15206, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (sum_eq_lem_274 h_le_hyp_10398)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (AlgClosureLoc6 p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, WittSubspaceNs626.WittSubspaceCharPNs p (AlgClosureLoc6 p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) :=
      fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, h_step_hyp_63050, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', h_step_hyp_55038, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h_step_hyp_63050 a ha).trans ?_, e₁ ▸ h_step_hyp_47526, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.artin_galois_eq_lem_7100 f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, h_step_hyp_25496, sumDef_264⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.artin_galois_exists_lem_16 D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [ComplexAnalyticNs64.artin_galois_exists_lem_16, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [if_pos h] at e0⟩, rfl, rfl⟩),
        .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', h_step_hyp_46766, hR'⟩ := witt_exists_of_prime_lem hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) h_step_hyp_25496
  refine ⟨R', supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h_step_hyp_46766 a ha).trans (Nat.cast_le.2 ?_),
      fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W h_card_hyp_20)
    linarith
  clear h_step_hyp_60470 hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ h_le_hyp_11920 b₆ h_le_hyp_15390 b₈ h_le_hyp_10398 mem core_arithmetic_eq_lem_15206 hinj hy hl
      h_step_hyp_36448 h_step_hyp_18126 hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (AlgClosureLoc6 p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := witt_subspace_eq_of_mvpoly_poly_lem_422 χ (witt_subspace_eq_of_mvpoly_poly_lem_422 φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := h_eq_hyp_5914 _ _ _ _ _ sat (witt_subspace_eq_lem_3208 χ matrix_linear_exists_lem_288)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, h_step_hyp_28846, h_eq_hyp_7308, -, h_eq_hyp_1488⟩, h_eq_hyp_7838⟩ :=
    h_eq_hyp_5914 _ _ _ _ _ (witt_subspace_eq_of_mvpoly_poly_lem_422 cc' sat) (witt_subspace_eq_lem_3208 cc' (witt_subspace_eq_lem_3208 χ matrix_linear_exists_lem_288))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨h_step_hyp_9240, -, h_step_hyp_40588⟩ := h_eq_hyp_7838 f
  rw [hκ] at reg hβ hE h_step_hyp_9240 h_step_hyp_40588
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := witt_subspace_eq_of_sum_lem_2 κ _ h_step_hyp_9240 _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω'))
      (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (h_step_hyp_40588 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ h_step_hyp_28846 h_eq_hyp_7308 h_eq_hyp_1488
      obtain ⟨b, b', h⟩ := sum_eq_lem_274 h_eq_hyp_1488 fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (polynomial_rings_eq_zero_of_matrix_deriv_lem d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← mul_assoc _ _ (b _), ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, h_step_hyp_28846 _ i, h_eq_hyp_7308 _ i, zero_mul, Finset.sum_const_zero,
          add_zero, sub_zero]
  simp only [← core_arithmetic_eq_lem_8834 cc', WittSubspaceNs788.map, ← name cc', ← name χ] at ad
  have hx : ArtinGaloisNs1088.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x :=
      funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, h_exp_le_hyp_114⟩ : ∃ E, E = 𝒩.classes.wittSubspaceDef_20 (χ ∘ v) u f := ⟨_, rfl⟩
  have h_step_hyp_398 : ∀ i, (𝒩.classes.z f i).elim 0 (prodDef_142 (χ ∘ v) u) = E i := fun i => by rw [h_exp_le_hyp_114]; rfl
  simp only [h_step_hyp_398] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by
    simpa [ComplexAnalyticNs64.wittSubspaceDef_20] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [ComplexAnalyticNs64.wittSubspaceDef_20] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [ComplexAnalyticNs64.wittSubspaceDef_20, ComplexAnalyticNs64.wittSubspaceDef_534, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ h_step_hyp_28846 h_eq_hyp_7308 h_eq_hyp_1488 h_eq_hyp_7838 c₂ h_step_hyp_9240 h_step_hyp_40588 h_eq_hyp_5914 hS name h_step_hyp_398 sat h_step_hyp_55038 h_step_hyp_63050 h_step_hyp_25496 h_step_hyp_46766 two ConvexMeasureNs670 K1 D2
      h_le_hyp_8842 MatrixLinearNs360 h_card_hyp_4 h_card_hyp_20 hK hr
  clear h_step_hyp_47526 e0 L₁ L₂ L₃ matrix_linear_exists_lem_288 hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' :=
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have matrix_linear_exists_of_deriv_nat_deg_lem : ∀ j : Fin r, κ.wittSubspaceDef_14 z (j.natAdd s).castSucc * (U ^ κ.polynomialRingsDef_106 (s + j) : _ˣ) * π
      (some j) = κ.wittSubspaceDef_14 z (j.natAdd s).succ * (U ^ κ.polynomialRingsDef_106 (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.polynomialRingsDef_106 (s + j + 1)) (κ.polynomialRingsDef_106 (s + j)), zpow_add, Units.val_mul,
      ← mul_assoc (κ.wittSubspaceDef_14 z (j.natAdd s).succ), ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁, WittSubspaceNs138.mvpolyPolyDef_66, hR', sumDef_264 Ω' (fun l => E (.inl (.inl (.inl (some l)))))
    (fun l => E (.inl (.inl (.inr l)))) U (𝒩.classes.wittSubspaceDef_534 (χ ∘ v) u f)
        (fun q => E (.inl (.inr q))) π (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, h_exp_le_hyp_114, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.polynomialRingsDef_106 (s + j + 1)).isUnit
      rw [← matrix_linear_exists_of_deriv_nat_deg_lem] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [ComplexAnalyticNs64.wittSubspaceDef_20] using hE (.inl (.inr (none, .inl a)))
    · simpa [ComplexAnalyticNs64.wittSubspaceDef_20, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (CombinatoricsGraphNs42 _ _ _) (funext fun o =>
        (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) =>
        κ.wittSubspaceDef_14 z ⟨s + j, by omega⟩ * (U ^ κ.polynomialRingsDef_106 (s + j) : _ˣ)) _ matrix_linear_exists_of_deriv_nat_deg_lem
    change κ.wittSubspaceDef_14 z ⟨s, _⟩ * (U ^ κ.polynomialRingsDef_106 s : _ˣ) * _ =
        κ.wittSubspaceDef_14 z (Fin.last _) * (U ^ κ.polynomialRingsDef_106 (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact witt_subspace_eq_lem_1236 (reg.2.2 _) this hβ

end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
