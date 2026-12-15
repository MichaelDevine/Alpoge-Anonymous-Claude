module
public import Proofs.ArtinGalois.LocMvpolyPolyPrime
public import Proofs.WittSubspace.CombinatoricsGraphNs30WittWittLt2
public import Proofs.WittSubspace.WittSubspaceClearNsClearWittSubspaceMem
public import Proofs.WittSubspace.LocMvpolyPoly340

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc.Sized2
open Polynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V.CombinatoricsGraphNs30

def IsWittTeichmullerDerivEqZeroPred (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, ArtinGaloisNs544 p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    ArtinGaloisNs544 p K n x c (WittVector.teichmuller p (θ.coeff 0)) → ArtinGaloisNs544 p K n x c (WittVector.teichmuller p u) →
    ArtinGaloisNs544 p K n x c' θ

def IsWittPrimeCardLePred (δ n coreArithmeticDef_2748 : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (inf_place_fld_8 k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : AbelianHeightsNs136 (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : CoreArithmeticNs16 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.ConvexMeasureSitesNs2 (coreArithmeticDef_2748 * inf_place_fld_8) (linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k) → T.vp.coeff 0 ≠ 0 →
    T.forms ⊆ Set.range r → R ∈ IsSubmoduleAbsLePred p _ K 1 k → R ∈ IsSubmoduleAbsLePred p _ K (Sum.elim 0 1) inf_place_fld_8 →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ Arithmetic2.V.CombinatoricsGraphNs30.wittSubmoduleWittDef_2 p K n r (2 * linear_recurrence_eq_lem_500 coreArithmeticDef_2748 inf_place_fld_8 k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem submodule_coeff_abs_eq_lem_4 (hs : IsWittPrimeMonoMemPred) (G c n : ℕ) : IsWittTeichmullerDerivEqZeroPred G c n (polynomial_rings_eq_lem_3634 G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg witt_subspace_prop_of_mvpoly_poly_lem_138 hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_step_hyp_33792, -, int, h_step_hyp_21174, mulI, -⟩ := hs p K n η S x
  have h_step_hyp_44996 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → ArtinGaloisNs544 p K n x a z → ArtinGaloisNs544 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_step_hyp_15828 : ∀ a : ℕ, ArtinGaloisNs544 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_step_hyp_56294 : ∀ {a : ℕ} {z : WittVector p S}, ArtinGaloisNs544 p K n x a z → ∀ m : ℕ,
      ArtinGaloisNs544 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have val_fld_6130 : ∀ {a : ℝ} {y : S}, y ∈ wittSubmoduleWittDef_2 p K n x a → ∀ m : ℕ, y ^ m ∈ wittSubmoduleWittDef_2 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_step_hyp_33792 _ _ _ _ ih hy
  have h_step_hyp_57568 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, ArtinGaloisNs544 p K n x C (f k)) →
      ArtinGaloisNs544 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (ArtinGaloisNs544 p K n x C) (fun a b ha hb => (h_step_hyp_21174 C a b ha hb).1) (h_step_hyp_15828 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ wittSubmoduleWittDef_2 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := val_fld_6130 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ wittSubmoduleWittDef_2 p K n x (polynomial_rings_eq_lem_3634 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show polynomial_rings_eq_lem_3634 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_step_hyp_27092 : ArtinGaloisNs544 p K n x (polynomial_rings_eq_lem_3634 G c i) (polynomialRingsDef_204 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [polynomialRingsDef_204, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast mono_le_lem_98 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [polynomialRingsDef_204, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : ArtinGaloisNs544 p K n x (c + G * polynomial_rings_eq_lem_3634 G c i : ℕ) (g.eval (polynomialRingsDef_204 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_step_hyp_57568 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_step_hyp_44996 (by gcongr) (mulI _ _ _ _ (hg k) (h_step_hyp_56294 h_step_hyp_27092 k))
      have coreArithmeticDef_2274 := deriv_coeff_eq_of_witt_lem (j := i + 1) g θ (by omega)
      rw [witt_subspace_prop_of_mvpoly_poly_lem_138] at coreArithmeticDef_2274
      simp only [WittVector.zero_coeff] at coreArithmeticDef_2274
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_coeff_hyp_60 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (polynomialRingsDef_204 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * coreArithmeticDef_2274.symm - θ.coeff (i + 1) * hD
      rw [h_coeff_hyp_60]
      refine Submodule.neg_mem _ ?_
      have hm := h_step_hyp_33792 _ _ _ _ (hu0 (i + 1) hj) (matrix_linear_eq_of_mvpoly_poly_lem_12 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * polynomial_rings_eq_lem_3634 G c i) ≤ polynomial_rings_eq_lem_3634 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * polynomial_rings_eq_lem_3634 G c i
        nlinarith [Nat.zero_le (polynomial_rings_eq_lem_3634 G c i)]
      calc _ = ((c + (c + G * polynomial_rings_eq_lem_3634 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast mono_le_lem_98 G c hj.le) (main j hj)

open Arithmetic2.WittSubspaceWeightNs10.Loc.WittSubspaceClearNs in
theorem witt_subspace_prop_lem_894 (val_fld_5846 : IsWittPrimeMonoMemPred) (h_step_hyp_22550 : IsWittTeichmullerPrimeLtPred) (h_step_hyp_12178 : SumProdStruct) (h_step_hyp_44922 : SubmoduleMonoCardStruct) {δ n c₁ c₂ : ℕ}
    (hc₁ : IsWittTeichmullerDerivEqZeroPred δ 2 n c₁) (hc₂ : IsWittTeichmullerDerivEqZeroPred 1 (3 + δ * c₁) n c₂) : IsWittPrimeCardLePred δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ inf_place_fld_8 k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE h_step_hyp_2238 hvp h_step_hyp_44314 h_mem_hyp_4110 h_step_hyp_36194 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set h_coeff_eq_hyp_8 := T.vp.coeff 0 with h_coeff_ne_zero_hyp_28
  set k₂ := linear_recurrence_eq_lem_500 (c₂ + 1) inf_place_fld_8 k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.artin_galois_le_lem_2710 a] (Sum.elim (T.y · a) fun v => ![T.mvpolyPolyDef_720 v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := mvpolyPolyAbsDef r t
  let u : A → Ω := fun _ => h_coeff_eq_hyp_8⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, ArtinGaloisNs544 p K n x 1 (x l) := (val_fld_5846 p K n _ _ x).2.2.2.1
  have hx' : ∀ o, ArtinGaloisNs544 p K n x' 1 (x' o) := (val_fld_5846 p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, ArtinGaloisNs544 p K n x' c a → ArtinGaloisNs544 p K n x' c' b →
      ArtinGaloisNs544 p K n x' (c + c' : ℕ) (a * b) := (val_fld_5846 p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, ArtinGaloisNs544 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have h_step_hyp_15174 : ∀ j, ArtinGaloisNs544 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : ArtinGaloisNs544 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, ArtinGaloisNs544 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * h_coeff_eq_hyp_8⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (h_step_hyp_15174 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => wittCoeffWittDef fun a => T.mvpolyPolyDef_720 i (T.s i a)
  have h_step_hyp_36806 : ∀ i a, proj a (Θ i) = T.mvpolyPolyDef_720 i (T.s i a) := fun i a => witt_coeff_eq_lem_14 _ a
  have diff_deriv_eq_lem_12 : ∀ i τ, (derivative (∏ σ, (X - C (T.mvpolyPolyDef_720 i σ)))).eval (T.mvpolyPolyDef_720 i τ) = T.g' i τ := fun i τ => by
    have := h_step_hyp_12178 _ _ (T.mvpolyPolyDef_720 i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, AbelianHeightsNs136.g', ← this]
    simp
  have hΘ : ∀ i, ArtinGaloisNs544 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.mvpolyPolyDef_720 i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * h_coeff_eq_hyp_8⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((card_nat_deg_prod_le_lem _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hconst l) (by norm_num)
    · refine witt_eq_lem_226 fun a => ?_
      rw [witt_eq_lem_74, map_zero, h_step_hyp_36806, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (h_step_hyp_2238.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_eq_lem_2, derivative_map, witt_eq_lem_74, h_step_hyp_36806, diff_deriv_eq_lem_12]
      show (T.ia i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (h_step_hyp_15174 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let h_step_hyp_34734 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.norm_le_lem_1096 i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (h_step_hyp_34734 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (h_step_hyp_34734 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => wittCoeffWittDef fun a => T.z i (T.s i a)
  have h_step_hyp_57490 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => witt_coeff_eq_lem_14 _ a
  have h_step_hyp_58898 : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [witt_eq_lem_74, h_step_hyp_36806]; exact h_step_hyp_12178 _ _ (T.mvpolyPolyDef_720 i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [witt_eq_lem_74, h_step_hyp_36806]; exact h_step_hyp_12178 _ _ (T.mvpolyPolyDef_720 i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, ArtinGaloisNs544 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    witt_subspace_prop_of_witt_coeff_lem_22 val_fld_5846 x' _ (natDegree_map_le.trans ((card_nat_deg_sum_le_lem _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, ArtinGaloisNs544 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    witt_subspace_prop_of_witt_coeff_lem_22 val_fld_5846 x' _ (natDegree_map_le.trans ((card_nat_deg_sum_le_lem _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have IsConvexMeasureExistsPred82 : ∀ i, ArtinGaloisNs544 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = h_coeff_eq_hyp_8 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (h_step_hyp_2238.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * h_coeff_eq_hyp_8⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (((val_fld_5846 p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (witt_sum_mem_lem val_fld_5846 x' 0) (by push_cast; positivity)
    · refine witt_eq_lem_226 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_step_hyp_58898, hpL, h_step_hyp_57490]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, witt_coeff_eq_lem_2, h_step_hyp_58898, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * h_coeff_eq_hyp_8⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, witt_coeff_eq_lem_2 (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * h_coeff_eq_hyp_8⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * h_coeff_eq_hyp_8⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hmul' _ _ _ _ (hinv _) (witt_teichmuller_coeff_prop_lem_6 (hL i))) (by push_cast; linarith)
    · exact witt_subspace_prop_of_witt_lem_82 val_fld_5846 (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have core_arithmetic_eq_lem_15176 : ArtinGaloisNs544 p K n x 1 (WittVector.teichmuller p fun _ : A => h_coeff_eq_hyp_8) := hx (.inr (.inl 1))
  have h_step_hyp_50840 := witt_subspace_prop_of_witt_teichmuller_lem_4 val_fld_5846 h_step_hyp_22550 hn x (fun _ => h_coeff_eq_hyp_8) u (funext fun _ => mul_inv_cancel₀ hvp) core_arithmetic_eq_lem_15176 Y (fun j => hx _)
    Z c₂ IsConvexMeasureExistsPred82 R k inf_place_fld_8 h_mem_hyp_4110 h_step_hyp_36194
  have h_eq_hyp_3954 := witt_subspace_mem_of_witt_lem val_fld_5846 (coeff_mem_of_witt_prime_lem_2 hn (hx (.inr (.inl 2)))) q
  have h_eq_hyp_9068 := witt_subspace_mem_of_witt_lem val_fld_5846 (coeff_mem_of_witt_prime_lem_2 hn core_arithmetic_eq_lem_15176) (inf_place_fld_8 * q)
  rw [witt_subspace_lt_of_prime_lem_4] at h_eq_hyp_3954
  rw [Nat.cast_mul, mul_assoc, witt_subspace_lt_of_prime_lem_4, mul_one] at h_eq_hyp_9068
  have hW := (val_fld_5846 p K n _ _ x).2.2.1 _ _ _ _ ((val_fld_5846 p K n _ _ x).2.2.1 _ _ _ _ h_eq_hyp_3954 h_eq_hyp_9068) h_step_hyp_50840
  obtain ⟨ArtinGaloisNs2586, hQW, h_step_hyp_38784⟩ := Submodule.mem_map.1 (witt_subspace_mem_of_witt_lem_2 val_fld_5846 hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, linear_recurrence_eq_lem_500]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) inf_place_fld_8,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * inf_place_fld_8)]))
  have h_analytic_hyp_30 : ∀ a, ev K _ x ArtinGaloisNs2586 a = (T.artin_galois_le_lem_2710 a).coeff 0 ^ q * h_coeff_eq_hyp_8 ^ (inf_place_fld_8 * q) * (h_coeff_eq_hyp_8 ^ (c₂ * inf_place_fld_8 * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_step_hyp_38784 a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, witt_subspace_eq_lem_2214]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, mvpolyPolyAbsDef, witt_teichmuller_coeff_eq_lem_2, t, st]
    · exact h_step_hyp_57490 i a
  have htrace := sum_prop_of_witt_card_lem val_fld_5846 h_step_hyp_44922 hn r t (fun a => (T.tensor_liouville_eq_lem a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have mvpoly_poly_coeff_eq_lem_106 : (∏ a, (X - C (T.polynomialRingsDef_766 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.tensor_liouville_eq_lem a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← mvpoly_poly_coeff_eq_lem_106, coeff_map, ← hl]
      exact coeff_mem_of_witt_prime_lem_2 hn ((val_fld_5846 p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_step_hyp_44314 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.tensor_liouville_eq_lem a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.polynomialRingsDef_766 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_mem_of_witt_prime_lem_2 hn ((val_fld_5846 p K n _ _ r).2.2.2.1 l)) ArtinGaloisNs2586 k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_step_hyp_44314 (Or.inl rfl)
  have h_eq_hyp_8556 := witt_subspace_mem_of_witt_lem val_fld_5846 (coeff_mem_of_witt_prime_lem_2 hn ((val_fld_5846 p K n _ _ r).2.2.2.1 l₀)) q
  rw [witt_subspace_lt_of_prime_lem_4, hl₀] at h_eq_hyp_8556
  refine ⟨T.matrixDef_726.coeff 0 ^ q * ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ (q * k₂) * ev K _ x ArtinGaloisNs2586 a,
    witt_subspace_mem_of_witt_lem_2 val_fld_5846 ((val_fld_5846 p K n _ _ r).2.2.1 _ _ _ _ h_eq_hyp_8556 htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.artin_galois_le_lem_2710 a).coeff 0 * T.β.coeff 0 * h_coeff_eq_hyp_8 ^ ((c₂ + 1) * inf_place_fld_8 + 1) := fun a => by
    rw [← (h_step_hyp_2238.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_eq_of_witt_prime_lem_8]
  have h_step_hyp_842 : h_coeff_eq_hyp_8 = T.matrixDef_726.coeff 0 * ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff h_step_hyp_2238.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * h_coeff_eq_hyp_8 ^ q * ev K _ x ArtinGaloisNs2586 a := fun a => by
    rw [h_analytic_hyp_30 a, hc₀ a, hbe a]
    ring
  have h_coeff_sum_eq_hyp_2 : (∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ k₂) ^ q = ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * h_coeff_eq_hyp_8 ^ q = c₀ * (T.matrixDef_726.coeff 0 ^ q * ∑ a, (T.tensor_liouville_eq_lem a).coeff 0 ^ (q * k₂)) by
    rw [h_step_hyp_842, mul_pow, h_coeff_sum_eq_hyp_2]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open Arithmetic2.WittSubspaceWeightNs10.Core in
theorem witt_subspace_eq_lem_1740 (h_step_hyp_58114 : WittSubspaceNs230) {δ n coreArithmeticDef_2748 : ℕ} (h_step_hyp_61688 : IsWittPrimeCardLePred δ n coreArithmeticDef_2748) : IsMvpolyPolyPrimeEqPred4 δ n coreArithmeticDef_2748 := by
  intro γ σ ν η ζ φ _ _ 𝒜 inf_place_fld_8 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_norm_le_hyp_160 h_eq_hyp_6184 h_step_hyp_59388 hR1 h_le_hyp_668 sumDef_264 hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (MatrixLinearNs370.AlgClosureLoc6 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (core_arithmetic_eq_lem_15082 (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ core_arithmetic_eq_lem_15082
  have hcomp : (mvpolyPolyDef_454 c x).comp up = mvpolyPolyDef_454 c x' := mvpoly_poly_prop_lem_340 c x core_arithmetic_eq_lem_15082
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (mvpolyPolyDef_454 c x) t = zmodDef_250 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_log_le_hyp_870 : (mvpolyPolyDef_878 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_step_hyp_31700 : ∀ i, (mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i = (𝒜.witt_subspace_eq_lem_2366 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_hyp_3598 : ∀ i, (mvpolyPolyDef_878 𝒜 δ f).mvpolyPolyDef_720 i = (𝒜.mvpolyPolyDef_720 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_step_hyp_34022 : ∀ i, (mvpolyPolyDef_878 𝒜 δ f).submoduleDef_176 i = (𝒜.submoduleDef_176 (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_eq_hyp_934 : ∀ j, (mvpolyPolyDef_878 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_eq_hyp_6296 : (mvpolyPolyDef_878 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have h_coeff_ne_zero_hyp_14 : mvpolyPolyDef_454 c x (mvpolyPolyDef_878 𝒜 δ f).D = mvpolyPolyDef_454 c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_step_hyp_41848 : mvpolyPolyDef_454 c x (mvpolyPolyDef_878 𝒜 δ f).β = x (artinGaloisDef_450 f (.inr (.inr 1))) := mvpoly_poly_eq_lem_2400 c x _
  have hunit : IsUnit (mvpolyPolyDef_454 c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_step_hyp_36800, h_step_hyp_54472, h_step_hyp_57942, h_step_hyp_47044⟩ := (h_eq_hyp_6184 (WittVector p Ω) (mvpolyPolyDef_454 c x)).1 hunit
  have h_step_hyp_59710 : IsUnit (mvpolyPolyDef_454 c x' 𝒜.D) := h_coeff_ne_zero_hyp_14 ▸ h_step_hyp_36800
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_step_hyp_58114 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_step_hyp_40052 : ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).Monic := by
    rw [h_log_le_hyp_870]
    exact (𝒜.monic.1.map up).map _
  have h_step_hyp_15612 : ∀ i, (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).Monic := by
    intro i
    rw [h_step_hyp_31700]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_step_hyp_30930⟩ := roots _ h_step_hyp_40052 h_step_hyp_57942
  choose ρ hρ h_integrable_hyp_104 using fun i => roots _ (h_step_hyp_15612 i) (h_step_hyp_47044 i)
  have h_nat_deg_eq_hyp_34 : ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_log_le_hyp_870, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_step_hyp_14150 : ∀ i, (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).natDegree = (𝒜.witt_subspace_eq_lem_2366 (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_step_hyp_31700, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).natDegree) := ⟨⟨0, by rw [h_nat_deg_eq_hyp_34]; exact hW⟩⟩
  have h_step_hyp_10440 : ∀ a, zmodDef_250 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_log_le_hyp_870, matrix_linear_eq_of_mvpoly_poly_lem_444] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvpolyPolyDef_878 𝒜 δ f).mvpolyPolyDef_720 i).eval₂ (mvpolyPolyDef_454 c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).eval (((mvpolyPolyDef_878 𝒜 δ f).mvpolyPolyDef_720 i).eval₂ (mvpolyPolyDef_454 c x) (Θ a)) = 0 := by
      rw [eval_map, h_step_hyp_31700, h_step_hyp_3598, matrix_linear_eq_of_mvpoly_poly_lem_444, matrix_linear_eq_of_mvpoly_poly_lem_444]
      exact (h_step_hyp_59388 (WittVector p Ω) x' (Θ a) h_step_hyp_59710 (h_step_hyp_10440 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvpolyPolyDef_878 𝒜 δ f).ConvexMeasureNs1308 (mvpolyPolyDef_454 c x) (Fin ((mvpolyPolyDef_878 𝒜 δ f).W.map (mvpolyPolyDef_454 c x)).natDegree)
      (fun i => Fin (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_step_hyp_30930, h_integrable_hyp_104⟩, prod_mem_of_submodule_lem_12 := ⟨hΘ, hρ⟩, mvpolyPolyDef_720 := hs }
  obtain ⟨T, r', h_step_hyp_20162, h_step_hyp_7150, hr', hrange⟩ := ((h_eq_hyp_6184 (WittVector p Ω) (mvpolyPolyDef_454 c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_step_hyp_48314, h_step_hyp_55652, h_step_hyp_17190, h_step_hyp_35408⟩ := h_step_hyp_20162
  have h_eq_hyp_2206 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_step_hyp_44314 : T.forms ⊆ Set.range r := by
    rw [← h_eq_hyp_2206, hrange]
  have h_coeff_ne_zero_hyp_28 : T.vp.coeff 0 ≠ 0 := by
    rw [h_step_hyp_48314]
    exact coeff_ne_zero_of_prime_lem_2 h_step_hyp_54472
  have hcard : ∀ i, Fintype.card (Fin (((mvpolyPolyDef_878 𝒜 δ f).witt_subspace_eq_lem_2366 i).map (mvpolyPolyDef_454 c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_step_hyp_14150]
    exact h_norm_le_hyp_160 i
  have h_eq_hyp_1326 : ∀ a, ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine sumDef_264 Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (coeff_prop_of_witt_prime_lem h_step_hyp_59710) (fun j _ => by rw [h_step_hyp_10440 a]) ?_ ?_ ?_
    · intro j
      have h := (h_step_hyp_35408 a).2.2 j
      rw [h_coeff_ne_zero_hyp_14, h_eq_hyp_934, matrix_linear_eq_of_mvpoly_poly_lem_444] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : mvpolyPolyDef_454 c x' 𝒜.D * T.z i (T.s i a) =
          zmodDef_250 c x' (zmodDef_250 c x' (Θ a) (𝒜.mvpolyPolyDef_720 (f.getD 𝒜.inf) i)) (𝒜.submoduleDef_176 (f.getD 𝒜.inf) i) := by
        have h := (h_step_hyp_17190 i (T.s i a)).2.2
        rw [h_coeff_ne_zero_hyp_14] at h
        rw [h, hTs]
        show ((mvpolyPolyDef_878 𝒜 δ f).submoduleDef_176 i).eval₂ (mvpolyPolyDef_454 c x) (ρ i (s i a)) = _
        rw [← hs i a, h_step_hyp_34022, h_step_hyp_3598, matrix_linear_eq_of_mvpoly_poly_lem_444, matrix_linear_eq_of_mvpoly_poly_lem_444]
      exact fun j _ => by rw [e]
    · have h := (h_step_hyp_35408 a).2.1
      rw [h_coeff_ne_zero_hyp_14, h_eq_hyp_6296, matrix_linear_eq_of_mvpoly_poly_lem_444] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := h_step_hyp_61688 p (MatrixLinearNs370.AlgClosureLoc6 p) Ω inf_place_fld_8 k η ζ _ (Fin M) _ T r
    (ev (MatrixLinearNs370.AlgClosureLoc6 p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_step_hyp_7150 h_coeff_ne_zero_hyp_28 h_step_hyp_44314 hR1 h_le_hyp_668 h_eq_hyp_1326
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_step_hyp_55652, h_step_hyp_41848]
  rfl

def IsWittSubspaceLePred34 (δ n : ℕ) : ℕ := polynomial_rings_eq_lem_3634 1 (3 + δ * polynomial_rings_eq_lem_3634 δ 2 n) n + 1

theorem witt_subspace_le_lem_128 {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    polynomial_rings_eq_lem_3634 G c n ≤ polynomial_rings_eq_lem_3634 G' c' n' := by
  refine le_trans ?_ (mono_le_lem_98 G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem witt_subspace_le_lem_182 {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : IsWittSubspaceLePred34 δ n ≤ IsWittSubspaceLePred34 g g :=
  Nat.succ_le_succ (witt_subspace_le_lem_128 le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (witt_subspace_le_lem_128 hδ le_rfl hn)) 3) hn)

theorem witt_subspace_prop_lem_832 (val_fld_5846 : IsWittPrimeMonoMemPred) (h_step_hyp_22550 : IsWittTeichmullerPrimeLtPred) (h_step_hyp_12178 : SumProdStruct) (h_step_hyp_44922 : SubmoduleMonoCardStruct) (hW : WittSubspaceNs230) (δ n : ℕ) :
    IsMvpolyPolyPrimeEqPred4 δ n (IsWittSubspaceLePred34 δ n) :=
  witt_subspace_eq_lem_1740 hW (witt_subspace_prop_lem_894 val_fld_5846 h_step_hyp_22550 h_step_hyp_12178 h_step_hyp_44922 (submodule_coeff_abs_eq_lem_4 val_fld_5846 _ _ _) (submodule_coeff_abs_eq_lem_4 val_fld_5846 _ _ _))

end Arithmetic2.WittSubspaceWeightNs10.Loc.Sized2
