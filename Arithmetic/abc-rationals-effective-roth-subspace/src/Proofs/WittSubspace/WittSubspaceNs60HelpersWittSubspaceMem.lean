import Proofs.ArtinGalois.WittSubspaceNs60WittCoeff4
import Proofs.CoreArithmetic.ExplicitBoundsWittMvpolyPoly
import Proofs.MatrixLinear.WittSubspaceNs1048SuppSumMem

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open ExplicitBounds.WittSubspaceNs940 (WittMvpolyPolyStruct12 SubmoduleCoeffStruct4 matrixLinearDef_40 coeffDef_18 coeffDef_4 wittMvpolyPolyDef_6
    wittSubspaceDef_40 submoduleDef_168)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem witt_subspace_mem_lem_182 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : WittMvpolyPolyStruct12 K n ι}
    (h : A ∈ IsSubmoduleAbsLePred p _ K ω x) (hxy : x ≤ y) : A ∈ IsSubmoduleAbsLePred p _ K ω y :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hxy

theorem prod_mem_lem_110 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → WittMvpolyPolyStruct12 K n ι)
    (h : ∀ j, A j ∈ IsSubmoduleAbsLePred p _ K ω γ) : ∏ j, A j ∈ IsSubmoduleAbsLePred p _ K ω (a * γ) := by
  simpa using ExplicitBounds.WittSubspaceNs1048.sum_prod_mem_lem_224 Finset.univ A (fun _ => γ) fun j _ => h j

theorem matrix_linear_mem_of_submodule_lem_122 {ι : Type} {M : Submodule K (WittMvpolyPolyStruct12 K n ι)} {c c' : ℝ}
    {x y : WittMvpolyPolyStruct12 K n ι} (hx : x ∈ M * IsSubmoduleAbsLePred p _ K 1 c) (hy : y ∈ IsSubmoduleAbsLePred p _ K 1 c') :
    x * y ∈ M * IsSubmoduleAbsLePred p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (witt_subspace_mem_lem_190 hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem artin_galois_le_lem_1672 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (WittMvpolyPolyStruct12 K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    Arithmetic2.submoduleAbsDef_20 p K n b r * IsSubmoduleAbsLePred p _ K 1 c ≤ Arithmetic2.submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    witt_subspace_mem_lem_182 h (by exact_mod_cast hb))) fun _ h => witt_subspace_mem_lem_182 h hc

private def wittSubspaceDef_16 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, j), h⟩

theorem artin_galois_ne_zero_lem_418 {ι : Type} (hn : 0 < n) (l : ι) :
    wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have hu : (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = (X (wittSubspaceDef_16 l 0 hn) : WittMvpolyPolyStruct12 K n ι) :=
    dite_eq_left hn
  rw [wittMvpolyPolyDef_44, hu, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [val_iff_lem_160, wittSubspaceDef_16, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem coeff_eq_lem_712 {α β : Type} (a : α) (j : ℕ) :
    matrixLinearDef_40 p K n (Sum.inl : α → α ⊕ β) ((threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j) =
      (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = X (wittSubspaceDef_16 a j h) := dite_eq_left h
    rw [e, matrixLinearDef_40, ev, aeval_X]
    rfl
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem prod_prop_of_witt_mvpoly_lem {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → WittMvpolyPolyStruct12 K n (α ⊕ β))
    (g : WittMvpolyPolyStruct12 K n (α ⊕ β)) (h : ∀ j, SubmoduleCoeffStruct4 p K n den num (P j - g * R j)) :
    SubmoduleCoeffStruct4 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem artin_galois_prop_of_witt_mvpoly_lem_8 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : WittMvpolyPolyStruct12 K n (α ⊕ β)} (a : ℕ)
    (h : SubmoduleCoeffStruct4 p K n den num (Y - Z)) :
    SubmoduleCoeffStruct4 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem artin_galois_prop_lem_2182 {α β : Type} (u : α) :
    coeffDef_4 p K n (β := β) u = matrixLinearDef_40 p K n Sum.inl (wittMvpolyPolyDef_44 p K n u) := by
  rw [wittMvpolyPolyDef_44, map_pow, coeff_eq_lem_712]
  rfl

theorem artin_galois_prop_of_witt_mvpoly_lem_14 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    coeffDef_18 p K n (β := β) den =
      matrixLinearDef_40 p K n Sum.inl ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, coeffDef_18]
  congr 1
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.map (matrixLinearDef_40 p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K)) =
        wittMvpolyPolyDef_6 p K fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittMvpolyPolyDef_6, comp_eval₂Hom, wittMvpolyPolyDef_6]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (coeff_eq_lem_712 a j)
  rw [← mvpoly_poly_coeff_eq_lem_106, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem artin_galois_prop_of_witt_mvpoly_lem_20 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    coeffDef_18 p K n (β := β) den ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 N := by
  have key : coeffDef_18 p K n (β := β) den = ((wittCoeffDef_4 p n (WittMvpolyPolyStruct12 K n (α ⊕ β))).comp
      (wittMvpolyPolyDef_6 p K fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittMvpolyPolyDef_6, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittCoeffDef_4 p n (WittMvpolyPolyStruct12 K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (WittMvpolyPolyStruct12 K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (WittMvpolyPolyStruct12 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, coeff_eq_of_witt_lem_56, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182
    (ExplicitBounds.WittSubspaceNs1048.sum_prod_mem_lem_224 _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => abs_mem_lem_232 (artin_galois_ne_zero_lem_418 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem witt_mvpoly_poly_le_lem (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → coeffDef_18 p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → IsAbelianHeightsExistsPred40 p K n den num e u τ γ κ k →
      WittSubspaceNs468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_step_hyp_40868 hτ sumDef_588
  classical
  obtain ⟨m, P, R, A, h, hPR, infPlaceFinPlaceDiscrDef, hhom, hY⟩ := sumDef_588
  obtain ⟨h_step_hyp_1168, -, -, h_step_hyp_21922, -⟩ := witt_mvpoly_poly_lt_lem_2 p K n
  obtain ⟨T, h_step_hyp_29252, val_fld_5822, h_deg_eq_hyp_8, h_step_hyp_5728⟩ := h_step_hyp_1168 α β den num N 1 hn one_pos hden hnum h_step_hyp_40868
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := coeffDef_18 p K n (β := β) den
  set H : WittMvpolyPolyStruct12 K n (α ⊕ β) := IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h)
  set coreArithmeticDef_2134 : WittMvpolyPolyStruct12 K n (α ⊕ β) := coeffDef_4 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have matrix_linear_le_lem_796 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 N := artin_galois_prop_of_witt_mvpoly_lem_20 hn hden
  have hH : H ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact supp_iff_lem_50.2 fun c hc => le_of_eq (supp_iff_lem_32.1 h1 c hc)
  have h_mem_hyp_408 : coreArithmeticDef_2134 ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 1 := artin_galois_ne_zero_lem_418 hn (Sum.inl u : α ⊕ β)
  have analyticMatrixDef : ∀ (c : ℝ) (x : WittMvpolyPolyStruct12 K n α), x ∈ IsSubmoduleAbsLePred p _ K 1 c →
      matrixLinearDef_40 p K n Sum.inl x ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (h_step_hyp_21922 Sum.inl Sum.inl_injective).1 1 c x hx
  have h_mem_hyp_2734 : ∀ x : WittMvpolyPolyStruct12 K n (α ⊕ β), x ∈ IsSubmoduleAbsLePred p _ K 1 (a * k) → T x ∈ IsSubmoduleAbsLePred p _ K 1 k' := by
    refine fun x hx => witt_subspace_mem_lem_182 (h_deg_eq_hyp_8 1 1 _ x zero_le_one matrix_linear_le_lem_796 hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have h_step_hyp_10362 : ∀ c : ℕ, submoduleDef_168 p K n ((1 : ℕ) : ℝ) c (wittSubspaceDef_40 p K n den num) =
      Arithmetic2.submoduleAbsDef_20 p K n c (wittSubspaceDef_40 p K n den num) :=
    fun c => by simp only [submoduleDef_168, Arithmetic2.submoduleAbsDef_20, Nat.cast_one]
  let 𝒳 : Submodule K (WittMvpolyPolyStruct12 K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, infPlaceFinPlaceDiscrDef, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_mem_hyp_2734 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_deg_eq_hyp_8 τ t₀ _ _ ht₀ hτ (prod_mem_lem_110 _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * B) ∈
          Arithmetic2.submoduleAbsDef_20 p K n k' (wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_mem_hyp_2734 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_mem_hyp_1406 := prod_prop_of_witt_mvpoly_lem (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) coreArithmeticDef_2134 fun j => (hPR (f j)).2.2.2.2
      have IsPolyCoeffNatDegLePred6 : ∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j) ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (witt_subspace_mem_lem_182 (prod_mem_lem_110 _ fun j => (hPR (f j)).2.1) ?_)
          (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_408 a)
            (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
      have h_mem_hyp_672 : T (∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, artin_galois_prop_lem_2182, ← map_pow, h_step_hyp_29252]
      rw [h_step_hyp_10362, h_mem_hyp_672] at hT
      have hmul := matrix_linear_mem_of_submodule_lem_122 hT (abs_mem_lem_232 hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine artin_galois_le_lem_1672 _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : WittMvpolyPolyStruct12 K n (α ⊕ β) := ∑ i, matrixLinearDef_40 p K n Sum.inl (A i) * P i with h_step_hyp_54166
    have h_step_hyp_52078 : Y ^ a =
        ∑ f : Fin a → Fin m, matrixLinearDef_40 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_step_hyp_54166, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => matrixLinearDef_40 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have h_mem_hyp_1406 : SubmoduleCoeffStruct4 p K n den num ((D * H) ^ a - Y ^ a) := artin_galois_prop_of_witt_mvpoly_lem_8 a hY
    have h_log_le_hyp_598 : Y ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => witt_subspace_mem_lem_190 (analyticMatrixDef _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have IsPolyCoeffNatDegLePred6 : (D * H) ^ a - Y ^ a ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (witt_subspace_mem_lem_182 (abs_mem_lem_232 (witt_subspace_mem_lem_190 hD hH) a) ?_)
        (witt_subspace_mem_lem_182 (abs_mem_lem_232 h_log_le_hyp_598 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
    rw [h_step_hyp_10362] at hT
    have h_le_hyp_12488 : (D * H) ^ a = matrixLinearDef_40 p K n Sum.inl
        (((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          IsPolynomialRingsExistsPred102 p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_step_hyp_21922 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← artin_galois_prop_of_witt_mvpoly_lem_14]
      rfl
    have h_step_hyp_53968 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_le_hyp_12488, h_step_hyp_29252, val_fld_5822, ← h_le_hyp_12488]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, matrixLinearDef_40 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_step_hyp_52078, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_step_hyp_29252 _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (matrixLinearDef_40 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, h_step_hyp_53968, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        Arithmetic2.submoduleAbsDef_20 p K n k' (wittSubspaceDef_40 p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine artin_galois_le_lem_1672 _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hD _)
        (analyticMatrixDef _ _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
