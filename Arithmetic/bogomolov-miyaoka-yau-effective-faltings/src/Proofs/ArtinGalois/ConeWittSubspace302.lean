import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.PolynomialRings.PolynomialRingsNs548ArtinGalois576
import Proofs.ArtinGalois.ArtinGaloisNs1446ArtinGaloisMem
import Proofs.CoreArithmetic.CoreArithmeticNs1866PolynomialRingsLt

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966


section
variable {n : ℕ}

private theorem witt_subspace_prop_lem_302 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, ⟨hB.1.trans h, hB.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem artin_galois_prop_lem_932 {g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : g ≤ g')
    (hz : CoreArithmeticNs2844 g z) : CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => witt_subspace_prop_lem_302 h (hw l), hgen⟩

private theorem artin_galois_prop_lem_860 {X : CoreArithmeticNs2252 n} {r g g' : ℕ} {e : Fin r → X.K} (h : g ≤ g') (he : X.ConvexMeasureNs1988 g e) :
    X.ConvexMeasureNs1988 g' e := ⟨he.1.trans h, fun i => witt_subspace_prop_lem_302 h (he.2 i)⟩

private theorem artin_galois_eq_of_mvpoly_poly_lem_224 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem artin_galois_exists_lem_166 {A C : Type} [Field A] [Field C] [CharZero C] (f : A →+* C)
    {K : IntermediateField ℚ C} (h : Set.range f = (K : Set C)) {y : C} (hy : y ∈ K) : ∃ b, f b = y := by
  have : y ∈ Set.range f := by rw [h]; exact hy
  exact this

private theorem polynomial_rings_le_lem_804 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h := hG.2 b
  have : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)
  omega

private theorem core_arithmetic_le_lem_262 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (polynomial_rings_le_lem_804 hG b).trans (ih (G b))

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j b : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact core_arithmetic_le_lem_262 hG d _

end


theorem artin_galois_eq_lem_4644 : IsWittSubspaceEqPred418 := by
  intro h_step_hyp_26678 h_step_hyp_21286 h_step_hyp_18910 G G' h_step_hyp_58680 h_step_hyp_17684 hSub h_step_hyp_24266 h_step_hyp_12804 s n Q X x h_eq_hyp_746 h_eq_hyp_862 h_step_hyp_47454
  have hG := h_step_hyp_58680.1
  obtain ⟨hQs, h_step_hyp_59518, h_step_hyp_18126, h_step_hyp_53930⟩ := id h_step_hyp_47454
  obtain ⟨h_step_hyp_29500, -, -, ⟨p₀, hp₀, hx₀⟩, hτ⟩ := id h_step_hyp_18126
  have hxF : X.ConvexMeasureNs1988 s x := (h_step_hyp_53930 _ (h_eq_hyp_746.point X.K x h_step_hyp_29500).1).1
  have h_prod_ne_zero_hyp_6 : 0 < Q.W := h_eq_hyp_746.weights.1
  have hWs : Q.W ≤ s := by have := hQs.1; omega
  have h_supp_mem_hyp_60 : Q.N + 1 ≤ s := by have := hQs.1; omega
  have hns : n ≤ s := h_step_hyp_59518.2.1
  obtain ⟨i, F, hi, hF0, h_mem_hyp_3276, h_step_hyp_29686⟩ := h_step_hyp_18910 Q n s (s * ((n + 5) * Q.E + 1)) X x h_eq_hyp_746 h_eq_hyp_862 h_step_hyp_18126
  obtain ⟨prop_fld_1538, he0, h_exp_hyp_50, h_step_hyp_44938, h_step_hyp_56250, hsum⟩ := CoreArithmeticNs1866.core_arithmetic_le_lem_1374 hG (i := i) hQs hns hi h_prod_ne_zero_hyp_6
  set M := (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + (n + 5) * Q.E + 1) * Q.W with hM
  set e := (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + i) * Q.W with he
  set s₁ := G^[10] s with hs₁
  have h_le_hyp_6126 : ∀ k ≤ 10, G^[k] s ≤ s₁ := fun k hk => combinatorics_graph_le_lem_1586 hG hk
  have h_le_hyp_2962 : Q.pow x p₀ = 1 := by simp [System.pow, hp₀, hx₀]
  let K₀ : IntermediateField ℚ X.K := ⨅ a : {a : X.K // a ≠ 0}, gen (Q.tensorLiouvilleDef_6 (a : X.K)⁻¹ x)
  have h_step_hyp_61976 : ∀ y, (∀ a : X.K, a ≠ 0 → y ∈ gen (Q.tensorLiouvilleDef_6 a⁻¹ x)) → y ∈ K₀ := fun y hy => by
    show y ∈ (K₀ : Set X.K)
    rw [IntermediateField.coe_iInf]
    exact Set.mem_iInter.2 fun a => hy a a.2
  have h_mem_hyp_3540 : ∀ y ∈ K₀, ∀ a : X.K, a ≠ 0 → y ∈ gen (Q.tensorLiouvilleDef_6 a⁻¹ x) := fun y hy a ha => by
    have : y ∈ (K₀ : Set X.K) := hy
    rw [IntermediateField.coe_iInf] at this
    exact Set.mem_iInter.1 this ⟨a, ha⟩
  have h_step_hyp_6942 : ∀ a : X.K, a ≠ 0 → ∀ p k, Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.tensorLiouvilleDef_6 a⁻¹ x) :=
    fun a ha p k => ArtinGaloisNs1446.artin_galois_mem_lem_1096 h_step_hyp_21286 h_eq_hyp_746 h_step_hyp_29500 hp₀ hx₀ ha p k
  have h_mem_hyp_2192 : ∀ p, Q.pow x p ∈ K₀ := fun p => h_step_hyp_61976 _ fun a ha => by
    simpa using h_step_hyp_6942 a ha p 0
  have h_mem_hyp_3024 : ∀ l, X.τ l ∈ K₀ := fun l => by
    obtain ⟨p, hp⟩ := hτ l; rw [← hp]; exact h_mem_hyp_2192 p
  obtain ⟨B, ιB, h_mem_hyp_868, h_subset_hyp_210⟩ := (h_step_hyp_26678 n X).2 K₀ h_mem_hyp_3024
  choose core_arithmetic_lt_lem_170 h_mem_hyp_1420 using fun p => artin_galois_exists_lem_166 ιB h_subset_hyp_210 (h_mem_hyp_2192 p)
  obtain ⟨IsFinrankExistsPred178, h_step_hyp_48964⟩ := artin_galois_exists_lem_166 ιB h_subset_hyp_210 (h_step_hyp_61976 F fun a ha => h_mem_hyp_3276 a ha)
  have h_step_hyp_44922 : ∀ g b, AlgOfSize g B.τ b ↔ AlgOfSize g X.τ (ιB b) := fun g b =>
    (((h_step_hyp_26678 n X).1 B ιB h_mem_hyp_868).2.2.1 g b).symm
  have h_step_hyp_26090 : ∀ p, AlgOfSize (G s) X.τ (Q.pow x p) := PolynomialRingsNs548.artin_galois_prop_lem_2916 h_step_hyp_17684 hWs hxF.2
  have haS : ∀ a, AlgOfSize s X.τ a → ∀ p, AlgOfSize s₁ X.τ (Q.pow x p * a ^ e) := fun a ha p =>
    witt_subspace_prop_lem_302 h_step_hyp_56250 (PolynomialRingsNs548.polynomial_rings_prop_lem_556 h_step_hyp_17684 hWs hxF.2 ha p e)
  let mvpolyPolyDef_1274 : Set (ComplexAnalyticNs64 B) := {C | CoreArithmeticNs2844 s₁ C.Y.τ ∧ C.Y.ConvexMeasureNs1988 s₁ C.t ∧ AlgOfSize s₁ C.Y.τ C.a ∧ C.a ≠ 0 ∧
    ∀ i, C.Y.CoreArithmeticNs2582 C.t M (C.a * C.ι (core_arithmetic_lt_lem_170 i * IsFinrankExistsPred178))}
  let h_step_hyp_23168 : Set (ComplexAnalyticNs64 B) := {C | C ∈ mvpolyPolyDef_1274 ∧ ∀ i, C.Y.IsValExistsPred52 C.t M (C.a * C.ι (core_arithmetic_lt_lem_170 i * IsFinrankExistsPred178))}
  have h_step_hyp_24418 : ∀ p a (r : ℕ) (t : Fin r → X.K), Q.pow x p ≠ 0 → a ≠ 0 → AlgOfSize s X.τ a →
      X.ConvexMeasureNs1988 (G s) t → (∀ O, SchemesCurvesSchemeNs O t → Q.Below x O a) →
      (⟨X, ιB, h_mem_hyp_868, r, t, Q.pow x p * a ^ e⟩ : ComplexAnalyticNs64 B) ∈ mvpolyPolyDef_1274 := by
    intro p a r t hp ha convex_measure_prop_lem_1812 ht h_subset_hyp_228
    refine ⟨artin_galois_prop_lem_932 (h_le_hyp_6126 0 (by norm_num)) h_step_hyp_59518, artin_galois_prop_lem_860 (h_le_hyp_6126 1 (by norm_num)) ht, haS a convex_measure_prop_lem_1812 p,
      mul_ne_zero hp (pow_ne_zero _ ha), fun i' O hO hc => ?_⟩
    obtain ⟨u, hu⟩ := (h_step_hyp_29686 p i').1 O a ha hO (h_subset_hyp_228 O hc)
    refine ⟨u, ?_⟩
    have : Q.pow x p * a ^ e * ιB (core_arithmetic_lt_lem_170 i' * IsFinrankExistsPred178) =
        Q.pow x p * Q.pow x i' * a ^ ((s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + i) * Q.W) * F := by
      rw [map_mul, h_mem_hyp_1420, h_step_hyp_48964]; ring
    show X.Le O M _ u
    rw [this]; exact hu

  have h_step_hyp_31028 : ∀ p a (z : Fin Q.r × (Fin Q.N → X.K)) l, Q.pow x p ≠ 0 → a ≠ 0 → AlgOfSize s X.τ a →
      z ∈ Q.forms x → aeval (Q.tensorLiouvilleDef_6 a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : CoreArithmeticNs2252 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (κ : B.K →+* Y.K) (hκ : κ ∘ B.τ = Y.τ) (IsAbsLePred194 : Y.K),
        Q.IsArtinGaloisPropPred8 ι x a z l x' z' ∧ gen (Fin.append x' z') = ⊤ ∧ (∀ b, ι (κ b) = ιB b) ∧
        ι IsAbsLePred194 = Q.pow x p * a ^ e ∧
        (⟨Y, κ, hκ, Q.N + 1, Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z', IsAbsLePred194⟩ : ComplexAnalyticNs64 B) ∈ h_step_hyp_23168 := by
    intro p a z l hp ha convex_measure_prop_lem_1812 hz hδ
    have hsub : ∀ y ∈ gen (Q.tensorLiouvilleDef_6 a⁻¹ x), y ∈ gen (Fin.append (Q.tensorLiouvilleDef_6 a⁻¹ x) (Q.tensorLiouvilleDef_6 a⁻¹ z.2)) := by
      intro y hy
      refine IntermediateField.adjoin.mono _ _ _ ?_ hy
      rintro _ ⟨q, rfl⟩
      exact ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩
    have hτ₁ : ∀ l, X.τ l ∈ gen (Fin.append (Q.tensorLiouvilleDef_6 a⁻¹ x) (Q.tensorLiouvilleDef_6 a⁻¹ z.2)) := fun l =>
      hsub _ (h_mem_hyp_3540 _ (h_mem_hyp_3024 l) a ha)
    obtain ⟨Y, ι, h_eq_hyp_6040, h_step_hyp_59806⟩ := (h_step_hyp_26678 n X).2 _ hτ₁
    have h_exists_hyp_164 : ∀ q, ∃ b, ι b = Q.tensorLiouvilleDef_6 a⁻¹ x q := fun q => artin_galois_exists_lem_166 ι h_step_hyp_59806
      (IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩)
    have h_exists_hyp_130 : ∀ q, ∃ b, ι b = Q.tensorLiouvilleDef_6 a⁻¹ z.2 q := fun q => artin_galois_exists_lem_166 ι h_step_hyp_59806
      (IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ q, Fin.append_right _ _ q⟩)
    choose x' hx' using h_exists_hyp_164
    choose z' hz' using h_exists_hyp_130
    obtain ⟨IsAbsLePred194, h_step_hyp_60828⟩ := artin_galois_exists_lem_166 ι h_step_hyp_59806 (hsub _ (h_step_hyp_6942 a ha p (s * ((n + 5) * Q.E + 1) * Q.artinGaloisDef_40 s + i)))
    obtain ⟨κ, h_card_le_hyp_96⟩ := ArtinGaloisNs1446.artin_galois_eq_lem_9056 ιB ι (by
      rintro _ ⟨b, rfl⟩
      have : ιB b ∈ K₀ := by
        have : ιB b ∈ Set.range ιB := ⟨b, rfl⟩
        rw [h_subset_hyp_210] at this; exact this
      rw [h_step_hyp_59806]; exact hsub _ (h_mem_hyp_3540 _ this a ha))
    have hκ : κ ∘ B.τ = Y.τ := funext fun l => ι.injective (by
      rw [Function.comp_apply, h_card_le_hyp_96]
      exact (congrFun h_mem_hyp_868 l).trans (congrFun h_eq_hyp_6040 l).symm)
    have h_step_hyp_9114 : ι ∘ x' = Q.tensorLiouvilleDef_6 a⁻¹ x := funext hx'
    have h_step_hyp_15114 : ι ∘ z' = Q.tensorLiouvilleDef_6 a⁻¹ z.2 := funext hz'
    have prop_fld_1140 : ι (aeval z' (Q.δ z.1 l)) = aeval (Q.tensorLiouvilleDef_6 a⁻¹ z.2) (Q.δ z.1 l) := by
      rw [artin_galois_eq_of_mvpoly_poly_lem_224, h_step_hyp_15114]
    have h_step_hyp_58940 : Q.IsArtinGaloisPropPred8 ι x a z l x' z' := ⟨h_eq_hyp_6040, ha, hz, h_step_hyp_9114, h_step_hyp_15114, fun h => hδ (by rw [← prop_fld_1140, h, map_zero])⟩
    have hTY : ∀ g b, AlgOfSize g Y.τ b ↔ AlgOfSize g X.τ (ι b) := fun g b =>
      (((h_step_hyp_26678 n X).1 Y ι h_eq_hyp_6040).2.2.1 g b).symm
    obtain ⟨h_step_hyp_3496, h_le_hyp_6056⟩ := PolynomialRingsNs548.polynomial_rings_prop_lem_812 hG h_step_hyp_17684 h_eq_hyp_746 hQs (h_step_hyp_53930 z hz).1.2 convex_measure_prop_lem_1812
    have hreg : ∀ i', Y.IsValExistsPred52 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') M (IsAbsLePred194 * κ (core_arithmetic_lt_lem_170 i' * IsFinrankExistsPred178)) := by
      intro i'
      refine (h_step_hyp_29686 p i').2 Y ι a z l x' z' _ h_step_hyp_58940 ?_
      rw [map_mul, h_step_hyp_60828, h_card_le_hyp_96, map_mul, h_mem_hyp_1420, h_step_hyp_48964, he]
      ring
    refine ⟨Y, ι, x', z', κ, hκ, IsAbsLePred194, h_step_hyp_58940, ArtinGaloisNs1446.artin_galois_eq_lem_3730 ι _ _ x' z' h_step_hyp_59806 h_step_hyp_9114 h_step_hyp_15114, h_card_le_hyp_96, h_step_hyp_60828, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg⟩
    · exact artin_galois_prop_lem_932 (h_le_hyp_6126 1 (by norm_num)) (hSub s n Y X ι h_eq_hyp_6040 h_step_hyp_59518)
    · refine ⟨h_supp_mem_hyp_60.trans (h_le_hyp_6126 0 (by norm_num)), fun q => ?_⟩
      dsimp only
      refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, hTY, map_inv₀, prop_fld_1140]
        exact witt_subspace_prop_lem_302 (h_le_hyp_6126 4 (by norm_num)) (h_le_hyp_6056 _ _)
      · rw [Fin.cons_succ, hTY, hz' q]
        exact witt_subspace_prop_lem_302 (h_le_hyp_6126 4 (by norm_num)) (h_step_hyp_3496 q)
    · rw [hTY, h_step_hyp_60828]; exact haS a convex_measure_prop_lem_1812 p
    · intro h
      exact mul_ne_zero hp (pow_ne_zero e ha) (by rw [← h_step_hyp_60828]; exact (congrArg ι (show IsAbsLePred194 = 0 from h)).trans (map_zero ι))
    · intro i' O hO hc
      obtain ⟨u, -, hu⟩ := hreg i' O hO hc
      exact ⟨u, hu⟩

  have matrix_linear_le_lem_796 : AlgOfSize s X.τ 1 := hx₀ ▸ hxF.2 p₀
  obtain ⟨l₀, hl₀⟩ := h_step_hyp_29500.2
  have h_step_hyp_3336 : Q.tensorLiouvilleDef_6 (1 : X.K)⁻¹ x = x := funext fun q => by simp [System.tensorLiouvilleDef_6]
  have coeff_ne_zero_of_val_lem : h_step_hyp_23168.Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := h_step_hyp_31028 p₀ 1 (Q.base, x) l₀ (by rw [h_le_hyp_2962]; exact one_ne_zero)
      one_ne_zero matrix_linear_le_lem_796 (h_eq_hyp_746.point X.K x h_step_hyp_29500).1 (by rw [h_step_hyp_3336]; exact hl₀)
    exact ⟨_, hC⟩
  let P : PolynomialRingsNs108 n :=
    { B := B, N := Q.N, y := core_arithmetic_lt_lem_170, m := M, log := mvpolyPolyDef_1274, reg := h_step_hyp_23168
      one := ⟨p₀, ιB.injective (by rw [h_mem_hyp_1420, h_le_hyp_2962, map_one])⟩
      basis := fun l => by
        obtain ⟨p, hp⟩ := hτ l
        exact ⟨p, ιB.injective (by rw [h_mem_hyp_1420, hp]; exact (congrFun h_mem_hyp_868 l).symm)⟩
      sub := fun C hC => hC.1
      nonempty := coeff_ne_zero_of_val_lem
      ne := fun C hC => hC.2.2.2.1
      cover := fun O hO => by
        obtain ⟨O', h_eq_hyp_4800⟩ := ((h_step_hyp_26678 n X).1 B ιB h_mem_hyp_868).2.2.2 O
        obtain ⟨a, r, c, ha0, convex_measure_prop_lem_1812, -, h_step_hyp_26408, core_arithmetic_eq_lem_15176, h_subset_hyp_228, -⟩ :=
          h_step_hyp_24266 s n Q X x O'.ValueGroup (fun y => O'.valuation y) h_eq_hyp_746 h_step_hyp_47454
        refine ⟨_, h_step_hyp_24418 p₀ a r _ (by rw [h_le_hyp_2962]; exact one_ne_zero) ha0 convex_measure_prop_lem_1812 h_step_hyp_26408 h_subset_hyp_228, O', ⟨fun q => ?_, fun k => ?_⟩, h_eq_hyp_4800⟩
        · have : ((q : B.K)) ∈ O.comap (RingHom.id _) := hO q
          rw [← h_eq_hyp_4800] at this
          simpa using this
        · show a / c k ∈ O'
          rw [← O'.valuation_le_one_iff, map_div₀]
          have hc : O'.valuation (c k) ≠ 0 := (Valuation.ne_zero_iff _).2 (core_arithmetic_eq_lem_15176 k).1
          exact (div_le_one₀ (zero_lt_iff.2 hc)).2 (core_arithmetic_eq_lem_15176 k).2 }
  have h_step_hyp_114 : P.PolynomialRingsNs10 s₁ := ⟨artin_galois_prop_lem_932 (h_le_hyp_6126 1 (by norm_num)) (hSub s n B X ιB h_mem_hyp_868 h_step_hyp_59518),
    ⟨(Nat.le_succ _).trans (h_supp_mem_hyp_60.trans (h_le_hyp_6126 0 (by norm_num))),
      fun p => (h_step_hyp_44922 _ _).2 (by rw [h_mem_hyp_1420]; exact witt_subspace_prop_lem_302 (h_le_hyp_6126 1 (by norm_num)) (h_step_hyp_26090 p))⟩,
    h_step_hyp_44938, fun C hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩⟩
  have h_ne_zero_hyp_592 : IsFinrankExistsPred178 ≠ 0 := fun h => hF0 (by rw [← h_step_hyp_48964, h, map_zero])
  have h_step_hyp_44152 : ∀ k, P.CoreArithmeticNs3540 1 (P.y k * IsFinrankExistsPred178) := fun k =>
    ⟨fun C hC => by simpa only [mul_one, pow_one] using hC.2.2.2.2 k,
      fun C hC => by simpa only [mul_one, pow_one] using hC.2 k⟩
  obtain ⟨L, F', h_le_hyp_4022, h_le_hyp_10150, h_mvpoly_poly_hyp_30, h_step_hyp_40552, h_step_hyp_55580⟩ := h_step_hyp_12804 s₁ n P IsFinrankExistsPred178 h_step_hyp_114 h_ne_zero_hyp_592 h_step_hyp_44152
  have val_fld_4274 : L ≤ G^[11] s := by
    have : G^[11] s = G s₁ := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact h_le_hyp_10150
  refine ⟨M * L, e * L, L, ιB F', Nat.mul_pos prop_fld_1538 h_le_hyp_4022, Nat.mul_pos he0 h_le_hyp_4022, h_le_hyp_4022, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsum L val_fld_4274).trans ((combinatorics_graph_le_lem_1586 hG (by norm_num : 14 ≤ 99)).trans (h_step_hyp_58680.2 s))
  · calc s * (M * L) = s * M * L := by ring
      _ ≤ (s + 1) * e * L := Nat.mul_le_mul_right _ h_exp_hyp_50
      _ = (s + 1) * (e * L) := by ring
  · exact fun h => h_mvpoly_poly_hyp_30 (ιB.injective (by rw [h, map_zero]))
  · refine witt_subspace_prop_lem_302 ?_ ((h_step_hyp_44922 _ _).1 h_step_hyp_40552)
    have : G s₁ = G^[11] s := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact (combinatorics_graph_le_lem_1586 hG (by norm_num : 11 ≤ 99)).trans (h_step_hyp_58680.2 s)
  · intro p a ha hp convex_measure_prop_lem_1812
    refine ⟨fun r t ht h_subset_hyp_228 => ?_, fun z hz l hδ => ?_⟩
    · have hC := h_step_hyp_24418 p a r t hp ha convex_measure_prop_lem_1812 (artin_galois_prop_lem_860 (polynomial_rings_le_lem_804 hG s) ht) h_subset_hyp_228
      have h := h_step_hyp_55580.1 _ hC
      have : (Q.pow x p * a ^ e) ^ L * ιB F' = Q.pow x p ^ L * a ^ (e * L) * ιB F' := by ring
      rw [← this]; exact h
    · obtain ⟨Y, ι, x', z', κ, hκ, IsAbsLePred194, h_step_hyp_58940, hgen, h_card_le_hyp_96, h_step_hyp_60828, hC⟩ := h_step_hyp_31028 p a z l hp ha convex_measure_prop_lem_1812 hz hδ
      refine ⟨Y, ι, x', z', IsAbsLePred194 ^ L * κ F', h_step_hyp_58940, hgen, ?_, h_step_hyp_55580.2 _ hC⟩
      rw [map_mul, map_pow, h_step_hyp_60828, h_card_le_hyp_96]; ring

end Arithmetic2.MilnorWood.Cone
