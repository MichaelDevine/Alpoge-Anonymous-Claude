module
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe4
public import Proofs.IntermediateField.IntermediateFieldValuationAlgHom2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual IntermediateField Filter
open scoped NNReal

namespace AuxNs324

variable {F : Type} [Field F] [Algebra aux_sym_7787 F]

theorem eq_of_alg_hom_lem_188 (G : AuxNs395 F) {ν : F →ₐ[aux_sym_7787] F} {q : ℕ} (hν : G.pt ν = q • G.pt (AlgHom.id aux_sym_7787 F))
    {Ω : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (x : F →ₐ[aux_sym_7787] Ω) (n : ℕ) :
    G.pt (x.comp (ν ^ n)) = q ^ n • G.pt x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have h : x.comp (ν ^ (n + 1)) = (x.comp ν).comp (ν ^ n) := by
      rw [pow_succ', AlgHom.comp_assoc]; rfl
    rw [h, ih, ← G.map_pt, hν, map_nsmul, G.map_pt, AlgHom.comp_id, smul_smul, ← pow_succ]

theorem alg_hom_eq_lem_392 (G : AuxNs395 F) {Ψ : Type} [Field Ψ] [Algebra aux_sym_7787 Ψ] (τ : Ψ ≃ₐ[aux_sym_7787] Ψ) (c : F →ₐ[aux_sym_7787] Ψ)
    (D : G.P Ψ) (hc : G.pt ((τ : Ψ →ₐ[aux_sym_7787] Ψ).comp c) = G.pt c + D) (hD : G.map (τ : Ψ →ₐ[aux_sym_7787] Ψ) D = D) (k : ℕ) :
    G.pt (((τ ^ k : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp c) = G.pt c + k • D := by
  induction k with
  | zero =>
    have h : ((τ ^ 0 : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp c = c := by ext y; simp
    rw [h, zero_smul, add_zero]
  | succ k ih =>
    have h : ((τ ^ (k + 1) : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp c =
        (τ : Ψ →ₐ[aux_sym_7787] Ψ).comp (((τ ^ k : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp c) := by
      ext y; simp [pow_succ', AlgEquiv.mul_apply]
    rw [h, ← G.map_pt, ih, map_add, G.map_pt, hc, map_nsmul, hD, succ_nsmul]
    abel

theorem aux_eq_lem_3947 {Ψ : Type} [Field Ψ] [Algebra aux_sym_7787 Ψ] (W : Valuation Ψ ℝ≥0) (τ : Ψ ≃ₐ[aux_sym_7787] Ψ) {ρ : ℝ≥0}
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

theorem aux_lem_2311 (hR : valuationAlgHomNnrealDef_15) (hL : valuationAlgHomEventuallyDef) : auxDef_403 := by
  intro K hP aux_sym_2575 h_step_54226 hT hC F _ _ G s g Ω _ _ w₀ a a' ν m η hm hν hfix hch ha ha' h_step_41736 f hf
  obtain ⟨T, h_step_13241⟩ := hch
  have basis := h_step_13241.frame.basis
  obtain ⟨Ψ, _, _, W, c, e, τ, ρ, hW, h_step_10076, h_step_31574, hcc, h_step_1097, h_step_13612, hρ, h_step_31378⟩ := h_step_41736
  have h_step_50432 : ∀ n z, η ((ν ^ n) z) = η z := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, ih]; exact DFunLike.congr_fun hfix z
  have h_step_38980 : ∀ z, W (e z) = w₀ z := fun z => DFunLike.congr_fun h_step_10076 z
  have h_step_20728 : ∀ y : F →ₐ[aux_sym_7787] Ω, aux_sym_6637 w₀ y = η → ∀ n, aux_sym_6637 w₀ (y.comp (ν ^ n)) = η := fun y hy n =>
    Valuation.ext fun z => (DFunLike.congr_fun hy ((ν ^ n) z)).trans (h_step_50432 n z)
  have h_step_26672 : ∀ (k : ℕ) z, (τ ^ k) (e z) = e z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, h_step_1097]
  have h_step_26133 : ∀ (k : ℕ) (y : F →ₐ[aux_sym_7787] Ω), ((τ ^ k : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp (e.comp y) = e.comp y :=
    fun k y => AlgHom.ext fun z => h_step_26672 k (y z)
  have h_step_40661 : G.pt ((τ : Ψ →ₐ[aux_sym_7787] Ψ).comp c) = G.pt c + (G.pt (e.comp a') - G.pt (e.comp a)) := by
    rw [h_step_13612, map_sub, G.map_pt, G.map_pt]
  have hD : G.map (τ : Ψ →ₐ[aux_sym_7787] Ψ) (G.pt (e.comp a') - G.pt (e.comp a)) = G.pt (e.comp a') - G.pt (e.comp a) := by
    rw [map_sub, G.map_pt, G.map_pt]
    rw [show (τ : Ψ →ₐ[aux_sym_7787] Ψ).comp (e.comp a') = e.comp a' from h_step_26133 1 a',
      show (τ : Ψ →ₐ[aux_sym_7787] Ψ).comp (e.comp a) = e.comp a from h_step_26133 1 a]
  obtain ⟨Φ, _, _, γ, α, h_step_39214⟩ := (hP F F).1 g T basis
  obtain ⟨ι, hι⟩ := G.neg
  have h_step_48673 : ∀ {Ω' : Type} [Field Ω'] [Algebra aux_sym_7787 Ω'] (x : F →ₐ[aux_sym_7787] Ω'), G.pt (x.comp ι) = -G.pt x := by
    intro Ω' _ _ x; rw [← G.map_pt, hι, map_neg, G.map_pt, AlgHom.comp_id]
  have h_step_24882 : ∀ y, ι (ι y) = y := fun y =>
    DFunLike.congr_fun (G.injective (ι.comp ι) (AlgHom.id aux_sym_7787 F) (by rw [h_step_48673, hι, neg_neg])) y
  have h_step_41506 := ((hP F F).2 Φ γ α).2.1.1 h_step_39214
  have h_step_55914 := ((hP F F).2 Φ γ α).1 h_step_41506.1
  have h_step_39526 : AuxNs412 (α.comp ι) γ := by
    intro n x hx
    exact h_step_55914 n (ι ∘ x) (hx.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))
  have aux_sym_4391 : Set.range (α.comp ι) = Set.range α := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨ι z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨ι z, by simp [h_step_24882]⟩
  have h_step_11234 : ringHomAlgHomDef_68 (α.comp ι) γ :=
    ((hP F F).2 Φ (α.comp ι) γ).2.1.2 ⟨h_step_39526, by rw [aux_sym_4391, Set.union_comm]; exact h_step_41506.2⟩
  obtain ⟨τ₀, -, h_step_27923, h_step_13602⟩ := hT F G s g T F Φ (α.comp ι) γ (AlgHom.id aux_sym_7787 F) basis h_step_11234
  have h_step_48551 : G.pt ((τ₀ : Φ →ₐ[aux_sym_7787] Φ).comp (α.comp ι)) = G.pt γ - G.pt α := by
    rw [h_step_13602, h_step_48673, AlgHom.comp_id]; abel
  have gen : adjoin aux_sym_7787 (Set.range ((τ₀ : Φ →ₐ[aux_sym_7787] Φ).comp (α.comp ι)) ∪ Set.range γ) = ⊤ :=
    (((hP F F).2 Φ _ γ).2.1.1 h_step_27923).2
  have lift : ∀ y : F →ₐ[aux_sym_7787] Ω, ∃ l : Φ →ₐ[aux_sym_7787] Ψ, l.comp γ = c ∧ l.comp α = e.comp y := fun y =>
    ((hP F F).2 Ψ c (e.comp y)).2.2 Φ γ α h_step_39214
      ((aux_sym_2575 F F Ψ c (e.comp y) s W hW fun n x h e' => h_step_31574 n x h (y ∘ e')).2.2 g hcc)
  choose L h_step_17918 h_step_43449 using lift
  have key : ∀ y : F →ₐ[aux_sym_7787] Ω, aux_sym_6637 w₀ y = η → valuationAlgHomNnrealDef s (aux_sym_6637 W (L y)) ∧ aux_sym_311 s (aux_sym_6637 W (L y)) γ α ∧
      aux_sym_6637 (aux_sym_6637 W (L y)) γ = aux_sym_6637 W c ∧ aux_sym_6637 (aux_sym_6637 W (L y)) α = η := by
    intro y hy
    have h_step_54714 : ∀ z, L y (γ z) = c z := fun z => DFunLike.congr_fun (h_step_17918 y) z
    have h_step_33441 : ∀ z, L y (α z) = e (y z) := fun z => DFunLike.congr_fun (h_step_43449 y) z
    refine ⟨⟨fun c' => (congrArg W ((L y).commutes c')).trans (hW.1 c'), fun x => hW.2 (L y x)⟩, ?_,
      Valuation.ext fun z => congrArg W (h_step_54714 z),
      Valuation.ext fun z => (congrArg W (h_step_33441 z)).trans ((h_step_38980 _).trans (DFunLike.congr_fun hy z))⟩
    intro n x hx e'
    have h1 := h_step_31574 n x (fun cc => (congrArg W (h_step_54714 _)).symm.trans (hx cc)) (y ∘ e')
    show W (L y (∑ i, γ (x i) * α (e' i))) = Finset.univ.sup fun i => W (L y (α (e' i)))
    simp only [map_sum, map_mul, h_step_54714, h_step_33441]
    exact h1
  have aux_sym_2083 : ∀ y : F →ₐ[aux_sym_7787] Ω, aux_sym_6637 w₀ y = η → aux_sym_6637 W (L y) = aux_sym_6637 W (L a) := by
    intro y hy
    have aux_sym_5702 := key a ha
    have aux_sym_10871 := key y hy
    exact h_step_54226 F F Φ γ α s (aux_sym_6637 W (L a)) aux_sym_5702.1 g (aux_sym_6637 W (L y)) aux_sym_10871.1 h_step_39214 (by rw [aux_sym_5702.2.2.1]; exact hcc) aux_sym_5702.2.1
      aux_sym_10871.2.1 (by rw [aux_sym_10871.2.2.1, aux_sym_5702.2.2.1]) (by rw [aux_sym_10871.2.2.2, aux_sym_5702.2.2.2])
  have h_step_54714 : ∀ (y : F →ₐ[aux_sym_7787] Ω) z, L y (γ z) = c z := fun y z => DFunLike.congr_fun (h_step_17918 y) z
  have h_step_33441 : ∀ (y : F →ₐ[aux_sym_7787] Ω) z, L y (α z) = e (y z) := fun y z => DFunLike.congr_fun (h_step_43449 y) z
  have lval : ∀ n, aux_sym_6637 W (L (a.comp (ν ^ n))) = aux_sym_6637 W (L a) := fun n => aux_sym_2083 _ (h_step_20728 a ha n)
  have h_step_9393 : ∀ n, aux_sym_6637 W (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp (L (a'.comp (ν ^ n)))) =
      aux_sym_6637 W (L a) := fun n => (Valuation.ext fun z =>
        aux_eq_lem_3947 W τ hρ h_step_31378 ((s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) z)).trans (aux_sym_2083 _ (h_step_20728 a' ha' n))
  have h_step_9273 : ∀ k : Φ →ₐ[aux_sym_7787] Ψ, G.pt (k.comp ((τ₀ : Φ →ₐ[aux_sym_7787] Φ).comp (α.comp ι))) =
      G.pt (k.comp γ) - G.pt (k.comp α) := fun k => by rw [← G.map_pt, h_step_48551, map_sub, G.map_pt, G.map_pt]
  have agree : ∀ n z, (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp (L (a'.comp (ν ^ n))))
      ((τ₀ : Φ →ₐ[aux_sym_7787] Φ).comp (α.comp ι) z) = L (a.comp (ν ^ n)) ((τ₀ : Φ →ₐ[aux_sym_7787] Φ).comp (α.comp ι) z) := by
    intro n z
    refine DFunLike.congr_fun (G.injective
      ((((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp (L (a'.comp (ν ^ n)))).comp
        ((τ₀ : Φ →ₐ[aux_sym_7787] Φ).comp (α.comp ι)))
      ((L (a.comp (ν ^ n))).comp ((τ₀ : Φ →ₐ[aux_sym_7787] Φ).comp (α.comp ι))) ?_) z
    rw [h_step_9273, h_step_9273, AlgHom.comp_assoc, h_step_17918, AlgHom.comp_assoc, h_step_43449, h_step_26133, h_step_17918, h_step_43449, alg_hom_eq_lem_392 G τ c _ h_step_40661 hD,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, eq_of_alg_hom_lem_188 G hν, eq_of_alg_hom_lem_188 G hν, smul_sub]
    abel
  have conv := hL Φ Ψ W (aux_sym_6637 W (L a)) (fun n => L (a.comp (ν ^ n)))
    (fun n => ((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp (L (a'.comp (ν ^ n))))
    _ lval h_step_9393 gen (by
      rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩) ε hε
      · exact Eventually.of_forall fun n => by
          beta_reduce
          rw [agree n z, sub_self, map_zero]
          exact zero_le
      · have hcz : W (c z) + 1 ≠ 0 := by positivity
        obtain ⟨n₀, hn₀⟩ := hC Ψ s W τ ρ (ε / (W (c z) + 1)) hW hρ (div_pos hε (by positivity)) h_step_31378
        refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
        have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp (L (a'.comp (ν ^ n)))) (γ z) =
            (τ ^ s.p ^ (m * n)) (c z) := by
          rw [pow_mul]
          show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (γ z)) = _
          rw [h_step_54714]
        beta_reduce
        rw [e2, h_step_54714]
        calc _ ≤ ε / (W (c z) + 1) * W (c z) := hn₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm)) (c z)
          _ ≤ ε / (W (c z) + 1) * (W (c z) + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
          _ = ε := div_mul_cancel₀ ε hcz)
  have close : ∀ᶠ n in atTop, ∀ i, w₀ (a ((ν ^ n) (T i)) - a' ((ν ^ n) (T i))) < 1 := by
    rw [eventually_all]; intro i
    filter_upwards [conv (α (T i)) (1 / 2) (by norm_num)] with n hn
    have e1 : L (a.comp (ν ^ n)) (α (T i)) = e (a ((ν ^ n) (T i))) := h_step_33441 _ _
    have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[aux_sym_7787] Ψ) : Ψ →ₐ[aux_sym_7787] Ψ).comp (L (a'.comp (ν ^ n)))) (α (T i)) =
        e (a' ((ν ^ n) (T i))) := by
      show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (α (T i))) = _
      rw [h_step_33441]; exact h_step_26672 _ _
    beta_reduce at hn
    rw [e1, e2, ← map_sub, h_step_38980] at hn
    rw [Valuation.map_sub_swap]
    exact hn.trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := close.exists
  have aux_sym_3533 : AuxNs4021 s.v η (fun i => (ν ^ n) (T i)) := by
    intro P
    rw [← MvPolynomial.comp_aeval_apply, h_step_50432]
    exact h_step_13241.aux_sym_3533 P
  have indep : AlgebraicIndependent aux_sym_7787 (fun i => (ν ^ n) (T i)) := by
    rw [algebraicIndependent_iff]
    intro P hP0
    by_contra aux_sym_8036
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 aux_sym_8036
    have h := aux_sym_3533 P
    rw [hP0, map_zero] at h
    have hle : s.v (P.coeff d) ≤ 0 :=
      (Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)).trans h.symm.le
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  exact hR F Ω s η w₀ a a' g _ (((K.aux_sym_7109 aux_sym_7787 F g T).2.2 basis).2.1 _ indep) aux_sym_3533 ha hn f hf

end AuxNs324

public theorem aux_sym_3694 : auxDef_403 := AuxNs324.aux_lem_2311 AuxNs324.aux_lem_27411 AuxNs324.aux_lem_6302

end aux_sym_5167.aux_sym_6953.AuxNs4104
