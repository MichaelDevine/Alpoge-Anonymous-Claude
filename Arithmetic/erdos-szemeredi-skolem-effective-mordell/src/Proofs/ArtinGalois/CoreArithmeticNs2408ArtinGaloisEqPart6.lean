module
public import Proofs.ArtinGalois.ArtinGaloisNs68ProdLe130
public import Proofs.ArtinGalois.ArtinGaloisNs68ArtinGaloisEq

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual IntermediateField Filter
open scoped NNReal

namespace ArtinGaloisNs68

variable {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F]

theorem artin_galois_eq_lem_6592 (G : PointBounds F) {ν : F →ₐ[ArtinGaloisStruct462] F} {q : ℕ} (hν : G.pt ν = q • G.pt (AlgHom.id ArtinGaloisStruct462 F))
    {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (x : F →ₐ[ArtinGaloisStruct462] Ω) (n : ℕ) :
    G.pt (x.comp (ν ^ n)) = q ^ n • G.pt x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have h : x.comp (ν ^ (n + 1)) = (x.comp ν).comp (ν ^ n) := by
      rw [pow_succ', AlgHom.comp_assoc]; rfl
    rw [h, ih, ← G.map_pt, hν, map_nsmul, G.map_pt, AlgHom.comp_id, smul_smul, ← pow_succ]

theorem artin_galois_eq_lem_9996 (G : PointBounds F) {Ψ : Type} [Field Ψ] [Algebra ArtinGaloisStruct462 Ψ] (τ : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) (c : F →ₐ[ArtinGaloisStruct462] Ψ)
    (D : G.P Ψ) (hc : G.pt ((τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c) = G.pt c + D) (hD : G.map (τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ) D = D) (k : ℕ) :
    G.pt (((τ ^ k : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c) = G.pt c + k • D := by
  induction k with
  | zero =>
    have h : ((τ ^ 0 : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c = c := by ext y; simp
    rw [h, zero_smul, add_zero]
  | succ k ih =>
    have h : ((τ ^ (k + 1) : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c =
        (τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (((τ ^ k : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c) := by
      ext y; simp [pow_succ', AlgEquiv.mul_apply]
    rw [h, ← G.map_pt, ih, map_add, G.map_pt, hc, map_nsmul, hD, succ_nsmul]
    abel

theorem matrix_linear_eq_lem_3250 {Ψ : Type} [Field Ψ] [Algebra ArtinGaloisStruct462 Ψ] (W : Valuation Ψ ℝ≥0) (τ : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) {ρ : ℝ≥0}
    (hρ : ρ < 1) (h : ∀ f, W (τ f - f) ≤ ρ * W f) (k : ℕ) (y : Ψ) : W ((τ ^ k) y) = W y := by
  have one : ∀ y, W (τ y) = W y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hlt : W (τ y - y) < W y := (h y).trans_lt (mul_lt_of_lt_one_left (W.pos_iff.2 hy) hρ)
      calc W (τ y) = W ((τ y - y) + y) := by rw [sub_add_cancel]
        _ = W y := W.map_add_eq_of_lt_right hlt
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, one, ih]

theorem artin_galois_eq_lem_680 (hR : ArtinGaloisStruct374) (hL : ArtinGaloisStruct110) : IsCoreArithmeticEqPred48 := by
  intro K hP prop_fld_480 h_step_hyp_61286 hT hC F _ _ G s g Ω _ _ w₀ a a' ν m η hm hν hfix hch ha ha' h_step_hyp_47216 f hf
  obtain ⟨T, h_mem_hyp_1064⟩ := hch
  have basis := h_mem_hyp_1064.frame.basis
  obtain ⟨Ψ, _, _, W, c, e, τ, ρ, hW, h_eq_hyp_1750, h_supp_mem_hyp_54, hcc, h_step_hyp_1286, h_eq_hyp_2388, hρ, h_step_hyp_35584⟩ := h_step_hyp_47216
  have h_step_hyp_56976 : ∀ n z, η ((ν ^ n) z) = η z := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, ih]; exact DFunLike.congr_fun hfix z
  have h_step_hyp_44124 : ∀ z, W (e z) = w₀ z := fun z => DFunLike.congr_fun h_eq_hyp_1750 z
  have h_step_hyp_23420 : ∀ y : F →ₐ[ArtinGaloisStruct462] Ω, mvpolyPolyDerivDef_50 w₀ y = η → ∀ n, mvpolyPolyDerivDef_50 w₀ (y.comp (ν ^ n)) = η := fun y hy n =>
    Valuation.ext fun z => (DFunLike.congr_fun hy ((ν ^ n) z)).trans (h_step_hyp_56976 n z)
  have h_step_hyp_30222 : ∀ (k : ℕ) z, (τ ^ k) (e z) = e z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, h_step_hyp_1286]
  have h_step_hyp_29574 : ∀ (k : ℕ) (y : F →ₐ[ArtinGaloisStruct462] Ω), ((τ ^ k : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (e.comp y) = e.comp y :=
    fun k y => AlgHom.ext fun z => h_step_hyp_30222 k (y z)
  have h_step_hyp_46066 : G.pt ((τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp c) = G.pt c + (G.pt (e.comp a') - G.pt (e.comp a)) := by
    rw [h_eq_hyp_2388, map_sub, G.map_pt, G.map_pt]
  have hD : G.map (τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ) (G.pt (e.comp a') - G.pt (e.comp a)) = G.pt (e.comp a') - G.pt (e.comp a) := by
    rw [map_sub, G.map_pt, G.map_pt]
    rw [show (τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (e.comp a') = e.comp a' from h_step_hyp_29574 1 a',
      show (τ : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (e.comp a) = e.comp a from h_step_hyp_29574 1 a]
  obtain ⟨Φ, _, _, γ, α, h_ne_hyp_318⟩ := (hP F F).1 g T basis
  obtain ⟨ι, hι⟩ := G.neg
  have h_step_hyp_54982 : ∀ {Ω' : Type} [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (x : F →ₐ[ArtinGaloisStruct462] Ω'), G.pt (x.comp ι) = -G.pt x := by
    intro Ω' _ _ x; rw [← G.map_pt, hι, map_neg, G.map_pt, AlgHom.comp_id]
  have h_step_hyp_28142 : ∀ y, ι (ι y) = y := fun y =>
    DFunLike.congr_fun (G.injective (ι.comp ι) (AlgHom.id ArtinGaloisStruct462 F) (by rw [h_step_hyp_54982, hι, neg_neg])) y
  have h_eq_hyp_7230 := ((hP F F).2 Φ γ α).2.1.1 h_ne_hyp_318
  have h_eq_hyp_9788 := ((hP F F).2 Φ γ α).1 h_eq_hyp_7230.1
  have h_step_hyp_44776 : PolynomialRingsNs102 (α.comp ι) γ := by
    intro n x hx
    exact h_eq_hyp_9788 n (ι ∘ x) (hx.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))
  have IsMatrixLinearLePred72 : Set.range (α.comp ι) = Set.range α := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨ι z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨ι z, by simp [h_step_hyp_28142]⟩
  have h_step_hyp_12718 : IsArtinGaloisPropPred150 (α.comp ι) γ :=
    ((hP F F).2 Φ (α.comp ι) γ).2.1.2 ⟨h_step_hyp_44776, by rw [IsMatrixLinearLePred72, Set.union_comm]; exact h_eq_hyp_7230.2⟩
  obtain ⟨τ₀, -, h_step_hyp_31666, h_step_hyp_15398⟩ := hT F G s g T F Φ (α.comp ι) γ (AlgHom.id ArtinGaloisStruct462 F) basis h_step_hyp_12718
  have h_step_hyp_54836 : G.pt ((τ₀ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp (α.comp ι)) = G.pt γ - G.pt α := by
    rw [h_step_hyp_15398, h_step_hyp_54982, AlgHom.comp_id]; abel
  have gen : adjoin ArtinGaloisStruct462 (Set.range ((τ₀ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp (α.comp ι)) ∪ Set.range γ) = ⊤ :=
    (((hP F F).2 Φ _ γ).2.1.1 h_step_hyp_31666).2
  have lift : ∀ y : F →ₐ[ArtinGaloisStruct462] Ω, ∃ l : Φ →ₐ[ArtinGaloisStruct462] Ψ, l.comp γ = c ∧ l.comp α = e.comp y := fun y =>
    ((hP F F).2 Ψ c (e.comp y)).2.2 Φ γ α h_ne_hyp_318
      ((prop_fld_480 F F Ψ c (e.comp y) s W hW fun n x h e' => h_supp_mem_hyp_54 n x h (y ∘ e')).2.2 g hcc)
  choose L h_step_hyp_20260 h_eq_hyp_7582 using lift
  have key : ∀ y : F →ₐ[ArtinGaloisStruct462] Ω, mvpolyPolyDerivDef_50 w₀ y = η → IsArtinGaloisExistsPred20 s (mvpolyPolyDerivDef_50 W (L y)) ∧ WittSubspaceNs64 s (mvpolyPolyDerivDef_50 W (L y)) γ α ∧
      mvpolyPolyDerivDef_50 (mvpolyPolyDerivDef_50 W (L y)) γ = mvpolyPolyDerivDef_50 W c ∧ mvpolyPolyDerivDef_50 (mvpolyPolyDerivDef_50 W (L y)) α = η := by
    intro y hy
    have h_card_le_hyp_420 : ∀ z, L y (γ z) = c z := fun z => DFunLike.congr_fun (h_step_hyp_20260 y) z
    have h_step_hyp_37860 : ∀ z, L y (α z) = e (y z) := fun z => DFunLike.congr_fun (h_eq_hyp_7582 y) z
    refine ⟨⟨fun c' => (congrArg W ((L y).commutes c')).trans (hW.1 c'), fun x => hW.2 (L y x)⟩, ?_,
      Valuation.ext fun z => congrArg W (h_card_le_hyp_420 z),
      Valuation.ext fun z => (congrArg W (h_step_hyp_37860 z)).trans ((h_step_hyp_44124 _).trans (DFunLike.congr_fun hy z))⟩
    intro n x hx e'
    have h1 := h_supp_mem_hyp_54 n x (fun cc => (congrArg W (h_card_le_hyp_420 _)).symm.trans (hx cc)) (y ∘ e')
    show W (L y (∑ i, γ (x i) * α (e' i))) = Finset.univ.sup fun i => W (L y (α (e' i)))
    simp only [map_sum, map_mul, h_card_le_hyp_420, h_step_hyp_37860]
    exact h1
  have IsCoreArithmeticLePred80 : ∀ y : F →ₐ[ArtinGaloisStruct462] Ω, mvpolyPolyDerivDef_50 w₀ y = η → mvpolyPolyDerivDef_50 W (L y) = mvpolyPolyDerivDef_50 W (L a) := by
    intro y hy
    have matrixLinearDef_800 := key a ha
    have matrix_linear_eventually_of_submodule_lem_4 := key y hy
    exact h_step_hyp_61286 F F Φ γ α s (mvpolyPolyDerivDef_50 W (L a)) matrixLinearDef_800.1 g (mvpolyPolyDerivDef_50 W (L y)) matrix_linear_eventually_of_submodule_lem_4.1 h_ne_hyp_318 (by rw [matrixLinearDef_800.2.2.1]; exact hcc) matrixLinearDef_800.2.1
      matrix_linear_eventually_of_submodule_lem_4.2.1 (by rw [matrix_linear_eventually_of_submodule_lem_4.2.2.1, matrixLinearDef_800.2.2.1]) (by rw [matrix_linear_eventually_of_submodule_lem_4.2.2.2, matrixLinearDef_800.2.2.2])
  have h_card_le_hyp_420 : ∀ (y : F →ₐ[ArtinGaloisStruct462] Ω) z, L y (γ z) = c z := fun y z => DFunLike.congr_fun (h_step_hyp_20260 y) z
  have h_step_hyp_37860 : ∀ (y : F →ₐ[ArtinGaloisStruct462] Ω) z, L y (α z) = e (y z) := fun y z => DFunLike.congr_fun (h_eq_hyp_7582 y) z
  have lval : ∀ n, mvpolyPolyDerivDef_50 W (L (a.comp (ν ^ n))) = mvpolyPolyDerivDef_50 W (L a) := fun n => IsCoreArithmeticLePred80 _ (h_step_hyp_23420 a ha n)
  have h_step_hyp_10692 : ∀ n, mvpolyPolyDerivDef_50 W (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (L (a'.comp (ν ^ n)))) =
      mvpolyPolyDerivDef_50 W (L a) := fun n => (Valuation.ext fun z =>
        matrix_linear_eq_lem_3250 W τ hρ h_step_hyp_35584 ((s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) z)).trans (IsCoreArithmeticLePred80 _ (h_step_hyp_23420 a' ha' n))
  have h_step_hyp_10556 : ∀ k : Φ →ₐ[ArtinGaloisStruct462] Ψ, G.pt (k.comp ((τ₀ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp (α.comp ι))) =
      G.pt (k.comp γ) - G.pt (k.comp α) := fun k => by rw [← G.map_pt, h_step_hyp_54836, map_sub, G.map_pt, G.map_pt]
  have agree : ∀ n z, (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (L (a'.comp (ν ^ n))))
      ((τ₀ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp (α.comp ι) z) = L (a.comp (ν ^ n)) ((τ₀ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp (α.comp ι) z) := by
    intro n z
    refine DFunLike.congr_fun (G.injective
      ((((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (L (a'.comp (ν ^ n)))).comp
        ((τ₀ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp (α.comp ι)))
      ((L (a.comp (ν ^ n))).comp ((τ₀ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp (α.comp ι))) ?_) z
    rw [h_step_hyp_10556, h_step_hyp_10556, AlgHom.comp_assoc, h_step_hyp_20260, AlgHom.comp_assoc, h_eq_hyp_7582, h_step_hyp_29574, h_step_hyp_20260, h_eq_hyp_7582, artin_galois_eq_lem_9996 G τ c _ h_step_hyp_46066 hD,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, artin_galois_eq_lem_6592 G hν, artin_galois_eq_lem_6592 G hν, smul_sub]
    abel
  have conv := hL Φ Ψ W (mvpolyPolyDerivDef_50 W (L a)) (fun n => L (a.comp (ν ^ n)))
    (fun n => ((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (L (a'.comp (ν ^ n))))
    _ lval h_step_hyp_10692 gen (by
      rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩) ε hε
      · exact Eventually.of_forall fun n => by
          beta_reduce
          rw [agree n z, sub_self, map_zero]
          exact zero_le
      · have hcz : W (c z) + 1 ≠ 0 := by positivity
        obtain ⟨n₀, hn₀⟩ := hC Ψ s W τ ρ (ε / (W (c z) + 1)) hW hρ (div_pos hε (by positivity)) h_step_hyp_35584
        refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
        have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (L (a'.comp (ν ^ n)))) (γ z) =
            (τ ^ s.p ^ (m * n)) (c z) := by
          rw [pow_mul]
          show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (γ z)) = _
          rw [h_card_le_hyp_420]
        beta_reduce
        rw [e2, h_card_le_hyp_420]
        calc _ ≤ ε / (W (c z) + 1) * W (c z) := hn₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm)) (c z)
          _ ≤ ε / (W (c z) + 1) * (W (c z) + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
          _ = ε := div_mul_cancel₀ ε hcz)
  have close : ∀ᶠ n in atTop, ∀ i, w₀ (a ((ν ^ n) (T i)) - a' ((ν ^ n) (T i))) < 1 := by
    rw [eventually_all]; intro i
    filter_upwards [conv (α (T i)) (1 / 2) (by norm_num)] with n hn
    have e1 : L (a.comp (ν ^ n)) (α (T i)) = e (a ((ν ^ n) (T i))) := h_step_hyp_37860 _ _
    have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[ArtinGaloisStruct462] Ψ) : Ψ →ₐ[ArtinGaloisStruct462] Ψ).comp (L (a'.comp (ν ^ n)))) (α (T i)) =
        e (a' ((ν ^ n) (T i))) := by
      show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (α (T i))) = _
      rw [h_step_hyp_37860]; exact h_step_hyp_30222 _ _
    beta_reduce at hn
    rw [e1, e2, ← map_sub, h_step_hyp_44124] at hn
    rw [Valuation.map_sub_swap]
    exact hn.trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := close.exists
  have matrix_linear_dvd_of_ideal_prime_lem : ArtinGaloisNs1820 s.v η (fun i => (ν ^ n) (T i)) := by
    intro P
    rw [← MvPolynomial.comp_aeval_apply, h_step_hyp_56976]
    exact h_mem_hyp_1064.matrix_linear_dvd_of_ideal_prime_lem P
  have indep : AlgebraicIndependent ArtinGaloisStruct462 (fun i => (ν ^ n) (T i)) := by
    rw [algebraicIndependent_iff]
    intro P hP0
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have h := matrix_linear_dvd_of_ideal_prime_lem P
    rw [hP0, map_zero] at h
    have hle : s.v (P.coeff d) ≤ 0 :=
      (Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)).trans h.symm.le
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  exact hR F Ω s η w₀ a a' g _ (((K.core_arithmetic_eq_lem_16476 ArtinGaloisStruct462 F g T).2.2 basis).2.1 _ indep) matrix_linear_dvd_of_ideal_prime_lem ha hn f hf

end ArtinGaloisNs68

public theorem artin_galois_eq_lem_3304 : IsCoreArithmeticEqPred48 := ArtinGaloisNs68.artin_galois_eq_lem_680 ArtinGaloisNs68.artin_galois_eq_lem_8690 ArtinGaloisNs68.artin_galois_eq_lem_1972

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
