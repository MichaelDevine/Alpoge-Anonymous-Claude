module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

namespace ArtinGaloisNs1204
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem witt_subspace_mem_lem_182 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixLinearNs166 K n ι} (h : A ∈ IsSubmoduleAbsLePred p _ K ω x) (hxy : x ≤ y) :
    A ∈ IsSubmoduleAbsLePred p _ K ω y := supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans hxy

theorem sum_prod_mem_lem_224 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatrixLinearNs166 K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ IsSubmoduleAbsLePred p _ K ω (d i)) : ∏ i ∈ s, A i ∈ IsSubmoduleAbsLePred p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact witt_subspace_mem_lem_190 (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod_mem_lem_110 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatrixLinearNs166 K n ι)
    (h : ∀ j, A j ∈ IsSubmoduleAbsLePred p _ K ω γ) : ∏ j, A j ∈ IsSubmoduleAbsLePred p _ K ω (a * γ) := by
  have := sum_prod_mem_lem_224 Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem matrix_linear_mem_of_submodule_lem_122 {ι : Type} {M : Submodule K (MatrixLinearNs166 K n ι)} {c c' : ℝ} {x y : MatrixLinearNs166 K n ι}
    (hx : x ∈ M * IsSubmoduleAbsLePred p _ K 1 c) (hy : y ∈ IsSubmoduleAbsLePred p _ K 1 c') : x * y ∈ M * IsSubmoduleAbsLePred p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (witt_subspace_mem_lem_190 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem artin_galois_le_lem_1672 {ι κ : Type} (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    submoduleAbsDef_20 p K n b r * IsSubmoduleAbsLePred p _ K 1 c ≤ submoduleAbsDef_20 p K n k r * IsSubmoduleAbsLePred p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => witt_subspace_mem_lem_182 h (by exact_mod_cast hb)))
    fun _ h => witt_subspace_mem_lem_182 h hc

def wittSubspaceDef_16 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, j), h⟩

def wittMvpolyPolyDef_44 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixLinearNs166 K n ι :=
  (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittCoeffPrimeDef (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_eq_of_witt_lem_88 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittCoeffPrimeDef p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem artin_galois_ne_zero_lem_418 {ι : Type} (hn : 0 < n) (l : ι) : wittMvpolyPolyDef_44 p K n l ∈ IsSubmoduleAbsLePred p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0 = (X (wittSubspaceDef_16 l 0 hn) : MatrixLinearNs166 K n ι) := dif_pos hn
  rw [wittMvpolyPolyDef_44, hu, X_pow_eq_monomial]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [val_iff_lem_160, wittSubspaceDef_16, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem coeff_eq_lem_712 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j) =
      (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = X (wittSubspaceDef_16 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (threeSiteGhzOrWittVar p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem prod_prop_of_witt_mvpoly_lem {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatrixLinearNs166 K n (α ⊕ β)) (g : MatrixLinearNs166 K n (α ⊕ β))
    (h : ∀ j, IsMvpolyPolyNeZeroPred8 p K n den num (P j - g * R j)) :
    IsMvpolyPolyNeZeroPred8 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem artin_galois_prop_of_witt_mvpoly_lem_8 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatrixLinearNs166 K n (α ⊕ β)} (a : ℕ) (h : IsMvpolyPolyNeZeroPred8 p K n den num (Y - Z)) :
    IsMvpolyPolyNeZeroPred8 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem artin_galois_prop_lem_2182 {α β : Type} (u : α) :
    coeffDef_60 p K n (β := β) u = pull p K n Sum.inl (wittMvpolyPolyDef_44 p K n u) := by
  rw [wittMvpolyPolyDef_44, map_pow, coeff_eq_lem_712]
  rfl

theorem artin_galois_prop_of_witt_mvpoly_lem_14 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    coeffDef_64 p K n (β := β) den =
      pull p K n Sum.inl ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, coeffDef_64]
  congr 1
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K)) = wittMvpolyPolyDef_6 p K fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittMvpolyPolyDef_6, comp_eval₂Hom, wittMvpolyPolyDef_6]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact coeff_eq_lem_712 a j
  rw [← mvpoly_poly_coeff_eq_lem_106, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem artin_galois_prop_of_witt_mvpoly_lem_20 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : coeffDef_64 p K n (β := β) den ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 N := by
  have key : coeffDef_64 p K n (β := β) den =
      ((wittCoeffPrimeDef p n (MatrixLinearNs166 K n (α ⊕ β))).comp (wittMvpolyPolyDef_6 p K fun a => threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittMvpolyPolyDef_6, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((wittCoeffPrimeDef p n (MatrixLinearNs166 K n (α ⊕ β))).comp (WittVector.map (algebraMap K (MatrixLinearNs166 K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatrixLinearNs166 K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, coeff_eq_of_witt_lem_88, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_subspace_mem_lem_182 (sum_prod_mem_lem_224 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => abs_mem_lem_232 (artin_galois_ne_zero_lem_418 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end ArtinGaloisNs1204

open ArtinGaloisNs1204 in
theorem artin_galois_exists_lem_318 : IsWittSubspaceEqPred476 := by
  intro core_arithmetic_eq_lem_14920 n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h_step_hyp_40868 hτ sumDef_588
  classical
  obtain ⟨m, P, R, A, h, hPR, infPlaceFinPlaceDiscrDef, hhom, hY⟩ := sumDef_588
  obtain ⟨h_step_hyp_1168, -, -, h_step_hyp_21922, -⟩ := core_arithmetic_eq_lem_14920 p K n
  obtain ⟨T, h_step_hyp_29252, val_fld_5822, h_deg_eq_hyp_8, h_step_hyp_5728⟩ := h_step_hyp_1168 α β den num N 1 hn one_pos hden hnum h_step_hyp_40868
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := coeffDef_64 p K n (β := β) den with h_step_hyp_8568
  set H : MatrixLinearNs166 K n (α ⊕ β) := IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) with h_step_hyp_47006
  set coreArithmeticDef_2134 : MatrixLinearNs166 K n (α ⊕ β) := coeffDef_60 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have matrix_linear_le_lem_796 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 N := artin_galois_prop_of_witt_mvpoly_lem_20 hn hden
  have hH : H ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := witt_subspace_mem_of_mvpoly_poly_lem_142 (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact supp_iff_lem_50.2 fun c hc => le_of_eq (supp_iff_lem_32.1 h1 c hc)
  have h_mem_hyp_408 : coreArithmeticDef_2134 ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 1 := artin_galois_ne_zero_lem_418 hn (Sum.inl u : α ⊕ β)
  have h_step_hyp_54104 : ∀ x : MatrixLinearNs166 K n α, x ∈ IsSubmoduleAbsLePred p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h_step_hyp_21922 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h_mem_hyp_2734 : ∀ x : MatrixLinearNs166 K n (α ⊕ β), x ∈ IsSubmoduleAbsLePred p _ K 1 (a * k) → T x ∈ IsSubmoduleAbsLePred p _ K 1 k' := fun x hx =>
    witt_subspace_mem_lem_182 (h_deg_eq_hyp_8 1 1 _ x zero_le_one matrix_linear_le_lem_796 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (MatrixLinearNs166 K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h_step_hyp_10362 : ∀ c : ℕ, IsConvexMeasureLePred100 p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = submoduleAbsDef_20 p K n c (rel p K n den num) :=
    fun c => by simp only [IsConvexMeasureLePred100, submoduleAbsDef_20, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, infPlaceFinPlaceDiscrDef, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_mem_hyp_2734 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h_deg_eq_hyp_8 τ t₀ _ _ ht₀ hτ (prod_mem_lem_110 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * B) ∈
          submoduleAbsDef_20 p K n k' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h_mem_hyp_2734 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have h_mem_hyp_1406 := prod_prop_of_witt_mvpoly_lem (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) coreArithmeticDef_2134
        fun j => (hPR (f j)).2.2.2.2
      have IsPolyCoeffNatDegLePred6 : ∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j) ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (witt_subspace_mem_lem_182 (prod_mem_lem_110 _ fun j => (hPR (f j)).2.1) ?_)
          (witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_408 a) (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
      rw [h_step_hyp_10362] at hT
      have h_mem_hyp_672 : T (∏ j, P (f j) - coreArithmeticDef_2134 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, artin_galois_prop_lem_2182, ← map_pow, h_step_hyp_29252]
      rw [h_mem_hyp_672] at hT
      have hmul := matrix_linear_mem_of_submodule_lem_122 hT (abs_mem_lem_232 hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - coreArithmeticDef_2134 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine artin_galois_le_lem_1672 _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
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
      have e : D ^ (n * (b - 1) + n + a) * (x + y - coreArithmeticDef_2134 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - coreArithmeticDef_2134 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - coreArithmeticDef_2134 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - coreArithmeticDef_2134 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - coreArithmeticDef_2134 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : MatrixLinearNs166 K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with h_step_hyp_54166
    have h_step_hyp_52078 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h_step_hyp_54166, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have h_mem_hyp_1406 : IsMvpolyPolyNeZeroPred8 p K n den num ((D * H) ^ a - Y ^ a) := artin_galois_prop_of_witt_mvpoly_lem_8 a hY
    have h_log_le_hyp_598 : Y ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => witt_subspace_mem_lem_190 ((h_step_hyp_21922 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have IsPolyCoeffNatDegLePred6 : (D * H) ^ a - Y ^ a ∈ IsSubmoduleAbsLePred p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (witt_subspace_mem_lem_182 (abs_mem_lem_232 (witt_subspace_mem_lem_190 hD hH) a) ?_) (witt_subspace_mem_lem_182 (abs_mem_lem_232 h_log_le_hyp_598 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := h_step_hyp_5728 b _ hb1 IsPolyCoeffNatDegLePred6 h_mem_hyp_1406
    rw [h_step_hyp_10362] at hT
    have h_le_hyp_12488 : (D * H) ^ a = pull p K n Sum.inl
        (((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * IsPolynomialRingsExistsPred102 p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h_step_hyp_21922 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← artin_galois_prop_of_witt_mvpoly_lem_14]
      rfl
    have h_step_hyp_53968 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h_le_hyp_12488, h_step_hyp_29252, val_fld_5822, ← h_le_hyp_12488]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h_step_hyp_52078, map_sum]
      exact Finset.sum_congr rfl fun f _ => h_step_hyp_29252 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h_step_hyp_53968, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        submoduleAbsDef_20 p K n k' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k' ≤ (𝒳 ⊔ submoduleAbsDef_20 p K n k' (rel p K n den num)) * _) ?_
      refine artin_galois_le_lem_1672 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine witt_subspace_mem_lem_182 (witt_subspace_mem_lem_190 (abs_mem_lem_232 hD _) (h_step_hyp_54104 _ (prod_mem_lem_110 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

end Arithmetic2.V.WittSubspaceNs60
