module
public import Proofs.WittVector.WittMvpolySubmodule74

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs2274
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243 WittMvpolyNs3

variable {α β σ φ : Type} {κ : ℕ}

def aux_sym_6542 (β σ : Type) (κ : ℕ) (a : α) : AuxNs4472 α β σ κ := .inl (.inl a)
def aux_sym_5630 (j : Fin 3) : AuxNs4472 α β σ κ := .inr (.inl j)
def aux_decl_268 (b : auxDef_4999 σ κ) : AuxNs4472 α β σ κ := .inr (.inr (.inl b))
def aux_sym_8248 (b i : auxDef_4999 σ κ) : AuxNs4472 α β σ κ := .inr (.inr (.inr (.inl (b, i))))
def aux_decl_309 (b i : auxDef_4999 σ κ) : AuxNs4472 α β σ κ := .inr (.inr (.inr (.inr (b, i))))

def aux_sym_359 (κ : ℕ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α) (E : ℕ) :
    aux_sym_3505 β σ κ → MvPolynomial (AuxNs4472 α β σ κ) ℤ
  | .inl w => rename (aux_sym_6542 β σ κ) den * X (.inl (.inr w)) - rename (aux_sym_6542 β σ κ) (num w)
  | .inr (.inl j) => if j = 0 then X (aux_sym_5630 0) - rename (aux_sym_6542 β σ κ) den else X (aux_sym_5630 2) - (1 + X (aux_sym_5630 1) * X (aux_sym_5630 0) ^ E)
  | .inr (.inr (b, i)) => X (aux_decl_309 b i) - (X (aux_decl_268 b) * rename (aux_sym_6542 β σ κ ∘ e) (monomial i.1 1) + X (aux_sym_5630 2) * X (aux_sym_8248 b i))

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def aux_sym_9980 (p : ℕ) [Fact p.Prime] (n : ℕ) (ι : Type) : MvPolynomial ι ℤ →+* AuxNs536 (aux_sym_1256.aux_sym_7932 p) n ι :=
  (aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p)).toRingHom.comp (MvPolynomial.map (Int.castRingHom _))

theorem aux_sym_3106 {ι : Type} (F : MvPolynomial ι ℤ) :
    aux_sym_9980 p n ι F = aux_sym_2528 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) (MvPolynomial.map (Int.castRingHom _) F) := rfl

theorem aux_eq_lem_13847 {ι : Type} (l : ι) : aux_sym_9980 p n ι (X l) = auxDef_7583 p (aux_sym_1256.aux_sym_7932 p) n l := by
  rw [aux_sym_3106, map_X, aux_sym_2528, aeval_X, auxDef_7583]

theorem of_mvpoly_lem_132 {ι : Type} (F : MvPolynomial ι ℤ) : aux_sym_9980 p n ι F = aeval (auxDef_7583 p (aux_sym_1256.aux_sym_7932 p) n) F := by
  have : aux_sym_9980 p n ι = (aeval (auxDef_7583 p (aux_sym_1256.aux_sym_7932 p) n) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [aux_eq_lem_13847]
  exact DFunLike.congr_fun this F

theorem aux_lem_15830 {ι : Type} {K : Type} [Field K] {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) :
    submoduleDef_45 p (fun _ : ι => n) K ω x ≤ submoduleDef_45 p (fun _ : ι => n) K ω y := fun _ hA => aux_mem_lem_26 hA h

theorem aux_le_lem_2744 {ι κ' : Type} {K : Type} [Field K] {k k' : ℕ} (h : k ≤ k') (r : aux_sym_3628 p κ' (AuxNs536 K n ι)) :
    aux_sym_8787 p K n k r ≤ aux_sym_8787 p K n k' r := Submodule.map_mono (inf_le_inf_left _ (aux_lem_15830 (Nat.cast_le.2 h)))

theorem aux_mem_lem_94 {ι : Type} {K : Type} [Field K] {τ : ι → ℝ} {t₀ c : ℝ} {A : AuxNs536 K n ι} (h₀ : 0 ≤ t₀) (hτ : ∀ l, τ l ≤ t₀)
    (h : A ∈ submoduleDef_45 p _ K 1 c) : A ∈ submoduleDef_45 p _ K τ (t₀ * c) := by
  refine aux_sym_6919.2 fun a ha => (aux_lem_31732 hτ a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (aux_sym_6919.1 h a ha) h₀)
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem coeff_sum_eq_of_mvpoly_lem_70 [Fintype (auxDef_4999 σ κ)] {K : Type} [CommRing K] {h : MvPolynomial σ K} (hh : h.IsHomogeneous κ) :
    h = ∑ i : auxDef_4999 σ κ, h.coeff i.1 • monomial i.1 (1 : K) := by
  classical
  ext a
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases ha : a.degree = κ
  · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun i _ hi => if_neg fun e => hi (Subtype.ext e)) (by simp), if_pos rfl]
  · rw [hh.coeff_eq_zero ha]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun e : i.1 = a => ha (e ▸ i.2)).symm

theorem of_witt_lem_2 {S : Type} [CommRing S] {x y : WittVector p S}
    (h : WittVector.truncate n x = WittVector.truncate n y) : AuxNs4661 n x y := fun j hj => by
  simpa only [WittVector.coeff_truncate] using congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h

theorem eq_of_mvpoly_lem_68 (hB : mvpolyPrimeCoeffDef_6) [Fintype α] [Fintype β] (hn : 0 < n) (den : MvPolynomial α ℤ) :
    aux_sym_5221 p (aux_sym_1256.aux_sym_7932 p) n (β := β) (up p den) = aux_sym_9980 p n _ (rename .inl den) := by
  rw [aux_sym_3106, (hB p _ _ n hn).1, aux_sym_5221, aeval_eq_of_witt_mvpoly_lem_4, aeval_rename]
  rfl

theorem mvpoly_coeff_ne_zero_of_submodule_lem (hT : AuxNs210) (h3 : submodulePrimeDef_3) (hB : mvpolyPrimeCoeffDef_6) [Fintype α] [Fintype β] [Fintype (auxDef_4999 σ κ)]
    (hn : 0 < n) {k a t E k' aux_sym_8232 : ℕ} (hk : 0 < k) {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α}
    {u : φ → α} (hden : den.totalDegree ≤ k) {P : AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (α ⊕ β)}
    {𝒳 : Submodule (aux_sym_1256.aux_sym_7932 p) (AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (α ⊕ β))}
    (out : MvpolySubmoduleStruct2 p (aux_sym_1256.aux_sym_7932 p) n (up p den) (fun l => up p (num l)) e u a t κ E k' P 𝒳)
    {τ : AuxNs4472 α β σ κ → ℝ} {γ₀ : ℝ} {γ : ℕ → ℝ} (hτ : ∀ l, 0 ≤ τ (.inl l) ∧ τ (.inl l) ≤ k) (h_step_41139 : 0 ≤ γ₀)
    (hP : P ∈ submoduleDef_45 p _ _ (τ ∘ .inl) γ₀) (aux_sym_6713 : γ 0 = k * k') (g1 : γ 1 = a * γ₀ + k * t) (g2 : 0 ≤ γ 2)
    (hy : ∀ b i, τ (aux_decl_309 b i) ≤ γ 2) (aux_sym_7198 : 2 * (k' + k * E + κ + 1) + 2 ≤ aux_sym_8232) :
    ∃ h : MvPolynomial σ (aux_sym_1256.aux_sym_7932 p), h ≠ 0 ∧ h.IsHomogeneous κ ∧ ∀ b,
      ∑ i : auxDef_4999 σ κ, h.coeff i.1 • aux_sym_9980 p n _ (X (aux_decl_309 b i)) ∈
        null p (aux_sym_1256.aux_sym_7932 p) n aux_sym_8232 (fun i => aeval (aux_sym_3790 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p)) (aux_sym_359 κ den num e E i)) τ γ
          (aux_sym_7738 (aux_sym_9980 p n _ (X (aux_sym_5630 2))) fun f => aux_sym_9980 p n _ (X (aux_sym_6542 β σ κ (u f))) ^ a) 3 := by
  obtain ⟨-, -, -, h_step_19381, -⟩ := hT p (aux_sym_1256.aux_sym_7932 p) n
  obtain ⟨pd, -, -, pb, aux_sym_2030⟩ := h_step_19381 (Sum.inl : α ⊕ β → AuxNs4472 α β σ κ) Sum.inl_injective
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := hB p (aux_sym_1256.aux_sym_7932 p) (AuxNs4472 α β σ κ) n hn
  obtain ⟨h, h0, hh, htop⟩ := out.top
  set π := pull p (aux_sym_1256.aux_sym_7932 p) n (Sum.inl : α ⊕ β → AuxNs4472 α β σ κ) with hπ
  set r : aux_sym_3628 p (aux_sym_3505 β σ κ) (AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (AuxNs4472 α β σ κ)) :=
    fun i => aeval (aux_sym_3790 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p)) (aux_sym_359 κ den num e E i) with hr
  set aux_sym_1691 := k' + k * E + κ + 1 with h_step_33949
  have aux_sym_2730 : (k' : ℝ) ≤ aux_sym_1691 := Nat.cast_le.2 (by omega)
  have h_step_35451 : ∀ i, aux_sym_9980 p n _ (aux_sym_359 κ den num e E i) ∈ aux_sym_8787 p _ n aux_sym_1691 r := fun i => by
    rw [aux_sym_3106, aux_sym_8407]
    exact aux_sym_6691 _ r aux_sym_1691 i (by omega)
  have h_step_31906 : ∀ F, π (aux_sym_9980 p n _ F) = aux_sym_9980 p n _ (rename .inl F) := fun F => by
    rw [aux_sym_3106, pb, aux_sym_3106, map_rename]
  have h_step_38092 : π (aux_sym_5221 p _ n (up p den)) = aux_sym_9980 p n _ (rename (aux_sym_6542 β σ κ) den) := by
    rw [eq_of_mvpoly_lem_68 hB hn, h_step_31906, rename_rename]
    rfl
  have aux_sym_2015 : ∀ l, π (coeffDef_24 p _ n l) = aux_sym_9980 p n _ (X (aux_sym_6542 β σ κ l)) := fun l => by
    have : coeffDef_24 p (aux_sym_1256.aux_sym_7932 p) n (β := β) l = aux_sym_9980 p n _ (X (.inl l)) := (aux_eq_lem_13847 _).symm
    rw [this, h_step_31906, rename_X]
    rfl
  have h_step_46802 : ∀ {A}, A ∈ submoduleDef_45 p _ _ 1 k' → π A ∈ submoduleDef_45 p _ _ 1 aux_sym_1691 := fun hA => aux_mem_lem_26 (pd 1 _ _ hA) aux_sym_2730
  have h_step_40600 : (aux_sym_8787 p _ n k' (rel p _ n (up p den) fun l => up p (num l))).map π.toLinearMap ≤ aux_sym_8787 p _ n aux_sym_1691 r := by
    refine (aux_sym_2030 Sum.inl _ r k' Sum.inl_injective fun w => ?_).trans (aux_le_lem_2744 (by omega) r)
    refine of_witt_lem_2 ?_
    have tr : ∀ l, WittVector.truncate n (WittVector.map π.toRingHom (aux_sym_3790 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) l)) =
        WittVector.truncate n (aux_sym_3790 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) (.inl l : AuxNs4472 α β σ κ)) := fun l =>
      witt_lem_63 (dep := fun _ => n) (fun s => aux_sym_3790 p (fun _ => n) (aux_sym_1256.aux_sym_7932 p) (.inl s : AuxNs4472 α β σ κ)) l
    simp only [hr, rel, aux_sym_359, aeval_eq_of_witt_mvpoly_lem_4, map_sub, map_mul, aeval_X, aeval_rename, aeval_of_mvpoly_lem_11, tr]
    rfl
  have h_step_17479 : ∀ {N : Submodule (aux_sym_1256.aux_sym_7932 p) _} {N' : Submodule (aux_sym_1256.aux_sym_7932 p) _} {A}, A ∈ N * submoduleDef_45 p _ _ 1 k' → N.map π.toLinearMap ≤ N' → π A ∈ N' * submoduleDef_45 p _ _ 1 aux_sym_1691 := by
    intro N N' A hA hN
    have := Submodule.mem_map_of_mem (f := π.toLinearMap) hA
    rw [Submodule.map_mul] at this
    refine mul_le_mul' hN ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact h_step_46802 hx
  have h_step_55021 : ∀ l, aux_sym_9980 p n (AuxNs4472 α β σ κ) (X l) ∈ submoduleDef_45 p _ _ 1 1 := fun l => aux_eq_lem_13847 (p := p) (n := n) l ▸ aux_mem_lem_1315 hn l
  have aux_sym_5336 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h_step_30473 : aux_sym_9980 p n _ (rename (aux_sym_6542 β σ κ) den) ∈ submoduleDef_45 p _ _ 1 k := by
    rw [of_mvpoly_lem_132]
    exact aeval_mem_of_mvpoly_lem_9 hn ((totalDegree_rename_le _ _).trans hden)
  have h_step_36098 : π (aux_sym_2528 p _ _ (rename (fun s => Sum.inl (e s)) h)) =
      ∑ i : auxDef_4999 σ κ, h.coeff i.1 • aux_sym_9980 p n _ (rename (aux_sym_6542 β σ κ ∘ e) (monomial i.1 1)) := by
    rw [pb, rename_rename]
    conv_lhs => rw [coeff_sum_eq_of_mvpoly_lem_70 hh]
    simp only [map_sum, map_smul, aux_sym_3106, map_rename, map_monomial, map_one]
    rfl
  refine ⟨h, h0, hh, fun b => h3 p _ _ _ φ n aux_sym_1691 aux_sym_8232 r τ γ _ (aux_sym_9980 p n _ (X (aux_sym_5630 1)))
    (aux_sym_9980 p n _ (rename (aux_sym_6542 β σ κ) den) ^ E) (π (aux_sym_2528 p _ _ (rename (fun s => Sum.inl (e s)) h)))
    (aux_sym_9980 p n _ (X (aux_decl_268 b))) (∑ i : auxDef_4999 σ κ, h.coeff i.1 • aux_sym_9980 p n _ (X (aux_sym_8248 b i))) _ _ (𝒳.map π.toLinearMap) aux_sym_7198
    (by omega) ?_ (h_step_55021 _) ?_ (h_step_55021 _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have aux_sym_6612 := h_step_35451 (.inr (.inl 0))
    have r1 := h_step_35451 (.inr (.inl 1))
    simp only [aux_sym_359, if_true, one_ne_zero, if_false, map_sub, map_add, map_one, map_mul, map_pow] at aux_sym_6612 r1
    have aux_sym_3431 := (Commute.all (aux_sym_9980 p n (AuxNs4472 α β σ κ) (X (aux_sym_5630 0))) (aux_sym_9980 p n _ (rename (aux_sym_6542 β σ κ) den))).geom_sum₂_mul E
    have hS : aux_sym_9980 p n (AuxNs4472 α β σ κ) (X (aux_sym_5630 1)) * ∑ i ∈ Finset.range E, aux_sym_9980 p n _ (X (aux_sym_5630 0)) ^ i *
        aux_sym_9980 p n _ (rename (aux_sym_6542 β σ κ) den) ^ (E - 1 - i) ∈ submoduleDef_45 p _ _ 1 aux_sym_1691 := by
      refine aux_mem_lem_26 (aux_sym_3570 (h_step_55021 _) (Submodule.sum_mem _ fun i hi => aux_mem_lem_26 (y := (k * E : ℕ))
        (aux_sym_3570 (aux_mem_lem_1507 (aux_mem_lem_26 (h_step_55021 _) aux_sym_5336) i) (aux_mem_lem_1507 h_step_30473 _)) ?_)) (by exact_mod_cast (by omega : 1 + k * E ≤ aux_sym_1691))
      have : i * k + (E - 1 - i) * k ≤ k * E := by
        rw [← add_mul, mul_comm]
        exact Nat.mul_le_mul_left k (by have := Finset.mem_range.1 hi; omega)
      exact_mod_cast this
    have one : (1 : AuxNs536 (aux_sym_1256.aux_sym_7932 p) n (AuxNs4472 α β σ κ)) ∈ submoduleDef_45 p _ _ 1 aux_sym_1691 :=
      aux_mem_lem_26 (by simpa using aux_mem_lem_1507 (h_step_55021 (aux_sym_5630 0)) 0) (Nat.cast_nonneg _)
    convert add_mem (Submodule.mul_mem_mul r1 one) (Submodule.mul_mem_mul aux_sym_6612 hS) using 1
    linear_combination (-aux_sym_9980 p n (AuxNs4472 α β σ κ) (X (aux_sym_5630 1))) * aux_sym_3431
  · exact aux_mem_lem_26 (aux_mem_lem_1507 h_step_30473 E) (by exact_mod_cast (by rw [mul_comm]; omega : E * k ≤ aux_sym_1691))
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_55021 _)
  · rw [h_step_36098]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [of_mvpoly_lem_132]
    refine aeval_mem_of_mvpoly_lem_9 hn ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_))
    have : i.1.sum (fun _ => id) = κ := i.2
    omega
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_55021 _)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have := aux_sym_5404 (X (aux_decl_309 b i)) τ (γ 2) g2 fun l hl => by
      rw [vars_X, Finset.mem_singleton] at hl
      exact hl ▸ hy b i
    rw [aux_sym_3106, map_X]
    simpa using this
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => h_step_46802 (out.deg hx)
  · exact Submodule.map_le_iff_le_comap.2 fun _ hx => g1 ▸ pd τ _ _ (out.tau _ k γ₀ (Nat.cast_nonneg _) hτ h_step_41139 hP hx)
  · rintro f _ ⟨x, hx, rfl⟩
    obtain ⟨B, hB1, aux_sym_4104, aux_sym_8842⟩ := out.loc f x hx
    have e1 : π.toLinearMap x - aux_sym_9980 p n _ (X (aux_sym_6542 β σ κ (u f))) ^ a * π B = π (x - coeffDef_24 p _ n (u f) ^ a * B) := by
      rw [map_sub, map_mul, map_pow, aux_sym_2015]
      rfl
    have d1 := sub_mem (out.deg hx) aux_sym_4104
    refine ⟨π B, h_step_46802 hB1, e1 ▸ h_step_46802 d1, e1 ▸ aux_sym_6713 ▸ pd τ _ _ (aux_mem_lem_94 (Nat.cast_nonneg _) (fun l => (hτ l).2) d1), ?_⟩
    rw [e1, ← h_step_38092, ← map_pow, ← map_mul]
    exact h_step_17479 aux_sym_8842 h_step_40600
  · rw [← h_step_38092, ← map_pow, ← map_mul]
    exact h_step_17479 htop ((Submodule.map_sup _ _ _).trans_le (sup_le_sup_left h_step_40600 _))
  · rw [h_step_36098, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (h.coeff i.1) (h_step_35451 (.inr (.inr (b, i))))
    simpa only [aux_sym_359, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm] using this

end aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs2274
