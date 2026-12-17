import Proofs.Galois.GaloisNumberFieldMatrix2

set_option autoImplicit false

noncomputable section

namespace aux_sym_2832.aux_sym_7888.GaloisIntermediateFieldNs19
open NumberField Finset

section gen
variable {K : Type} [Field K]

theorem sum_le_of_finset_lem_97 {ι : Type} (v : AbsoluteValue K ℝ) (aux_sym_6589 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux_sym_6589 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem aux_eq_lem_13099 (v : AbsoluteValue K ℝ) (u : ℤˣ) (p : K) : v (u • p) = v p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def]; simp

theorem det_prod_le_of_matrix_lem_9 {r : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ r.factorial * ∏ j, M j := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin r), v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ j, M j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [aux_eq_lem_13099, map_prod]
        exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)
    _ = r.factorial * ∏ j, M j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem det_prod_le_of_matrix_lem_7 {r : ℕ} (v : AbsoluteValue K ℝ) (aux_sym_6589 : IsNonarchimedean v)
    (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ ∏ j, M j := by
  rw [Matrix.det_apply]
  refine sum_le_of_finset_lem_97 v aux_sym_6589 _ _ _ (Finset.prod_nonneg fun j _ => hM j) fun σ _ => ?_
  rw [aux_eq_lem_13099, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)

theorem i_sup_prod_le_lem_2 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (f : Fin r → R) : v (∏ j, x j (f j)) ≤ ∏ j, ⨆ a, v (x j a) := by
  rw [map_prod]
  exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _)
    (fun j _ => le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) (f j))

theorem i_sup_prod_le_lem_3 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (aux_sym_8036 : ∀ j, ∃ a, x j a ≠ 0) : ∃ f : Fin r → R, ∏ j, ⨆ a, v (x j a) ≤ v (∏ j, x j (f j)) := by
  have hm : ∀ j, ∃ a, ∀ a', v (x j a') ≤ v (x j a) := by
    intro j
    obtain ⟨a0, -⟩ := aux_sym_8036 j
    haveI : Nonempty R := ⟨a0⟩
    exact Finite.exists_max (fun a => v (x j a))
  choose f hf using hm
  refine ⟨f, ?_⟩
  rw [map_prod]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · obtain ⟨a0, -⟩ := aux_sym_8036 j
    exact (v.nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) a0)
  · obtain ⟨a0, -⟩ := aux_sym_8036 j
    haveI : Nonempty R := ⟨a0⟩
    exact ciSup_le (hf j)

theorem i_sup_lt_lem_6 {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (y : R → K) (a0 : R) (h : y a0 ≠ 0) :
    0 < ⨆ a, v (y a) := (v.pos h).trans_le (le_ciSup (Finite.bddAbove_range (fun a => v (y a))) a0)

theorem prod_le_lem_26 {α : Type} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : 1 ≤ ∏ᶠ a, f a :=
  finprod_induction (fun t => 1 ≤ t) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) h

theorem number_field_place_lem [NumberField K] (g : AbsoluteValue K ℝ → ℝ) :
    ((NumberField.multisetInfinitePlace K).map g).prod =
      ∏ w : InfinitePlace K, g w.1 ^ w.mult := by
  simp only [NumberField.multisetInfinitePlace, Multiset.map_bind, Multiset.prod_bind,
    Multiset.map_replicate, Multiset.prod_replicate]
  rfl

theorem card_le_lem_144 {G H : Type} [Group G] [Fintype G] [Group H] [DecidableEq H]
    (s : G →* H) (σ : H) :
    ((Finset.univ : Finset G).filter fun e => s e = σ).card ≤ Nat.card s.ker := by
  classical
  rcases ((Finset.univ : Finset G).filter fun e => s e = σ).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  · have hk : Nat.card s.ker = ((Finset.univ : Finset G).filter fun e => s e = 1).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => MonoidHom.mem_ker)
    rw [hk]
    refine card_le_card_of_injOn (fun e => e₀⁻¹ * e) ?_ ?_
    · intro e he
      simp only [mem_coe, Finset.mem_univ, true_and, mem_filter] at he₀ he ⊢
      rw [map_mul, map_inv, he₀, he, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab

end gen

section aux_sym_7594
variable {K : IntermediateField ℚ ℂ} [NumberField K]

def aux_sym_240 (τ : K ≃ₐ[ℚ] K) : K →+* ℂ := (K.val : K →+* ℂ).comp (τ : K →+* K)

theorem place_complex_eq_of_alg_hom_lem (τ : K ≃ₐ[ℚ] K) (y : K) :
    (InfinitePlace.mk (aux_sym_240 τ)).1 y = ‖((τ y : K) : ℂ)‖ :=
  InfinitePlace.apply _ _

theorem place_alg_hom_of_galois_lem [IsGalois ℚ K] (g : AbsoluteValue K ℝ → ℝ) :
    ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (aux_sym_240 τ)).1 =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
  classical
  have hinj : Function.Injective (aux_sym_240 : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) := by
    intro τ τ' h
    exact AlgEquiv.ext fun y => Subtype.ext (RingHom.congr_fun h y)
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Fintype.card (K →+* ℂ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card]
  have hb : Function.Bijective (aux_sym_240 : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  calc ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (aux_sym_240 τ)).1
      = ∑ φ : K →+* ℂ, g (InfinitePlace.mk φ).1 :=
        hb.sum_comp (fun φ => g (InfinitePlace.mk φ).1)
    _ = ∑ w : InfinitePlace K, ∑ φ ∈ (Finset.univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
          g (InfinitePlace.mk φ).1 :=
        (Finset.sum_fiberwise Finset.univ InfinitePlace.mk _).symm
    _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2], Finset.sum_const,
          nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

end aux_sym_7594

end aux_sym_2832.aux_sym_7888.GaloisIntermediateFieldNs19

namespace aux_sym_2832.aux_sym_7888.GaloisIntermediateFieldNs19

def aux_sym_4419 (r : ℕ) (R : Type) : Option (Fin r) → Type := fun o => Option.elim o (Fin r → R) (fun _ => R)

instance h_step_32974 (r : ℕ) (R : Type) [Fintype R] : ∀ o, Fintype (aux_sym_4419 r R o)
  | none => inferInstanceAs (Fintype (Fin r → R))
  | some _ => inferInstanceAs (Fintype R)

def aux_sym_3591 {K : Type} {r : ℕ} {R : Type} (Y : (Fin r → R) → K) (x : Fin r → R → K) : ∀ o, aux_sym_4419 r R o → K
  | none => Y
  | some j => x j

def aux_sym_5380 (r : ℕ) : Option (Fin r) → ℤ := fun o => Option.elim o 1 (fun _ => -1)

end aux_sym_2832.aux_sym_7888.GaloisIntermediateFieldNs19

namespace aux_sym_2832.aux_sym_7888

open NumberField Finset aux_sym_2832.aux_sym_7888.GaloisIntermediateFieldNs19
open aux_sym_2832.aux_sym_7288 (complexDef_631)

theorem aux_lem_24437 : aux_sym_2832.aux_sym_7288.auxDef_6 → aux_sym_2832.aux_sym_7288.aux_sym_3199 := by
  intro h_step_8519 K _ _ G R _ _ _ s d r x A η γ aux_sym_8921 aux_sym_6395 hη hA hx hσ
  classical
  obtain ⟨D, hD⟩ : ∃ D : K, D = A.det := ⟨_, rfl⟩
  rw [← hD] at aux_sym_6395 hσ
  set aux_sym_1489 : AbsoluteValue K ℝ := (InfinitePlace.mk (aux_sym_240 (1 : K ≃ₐ[ℚ] K))).1
  have aux_sym_8036 : ∀ j, ∃ a, x j a ≠ 0 := by
    intro j
    by_contra hc
    push_neg at hc
    apply aux_sym_6395
    rw [hD]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have h1 : aux_sym_1489 (A i j) ≤ 0 :=
      (hA i j aux_sym_1489).trans (Real.iSup_le (fun a => by rw [hc a, map_zero]) le_rfl)
    exact (AbsoluteValue.eq_zero aux_sym_1489).mp (le_antisymm h1 (aux_sym_1489.nonneg _))
  set n : ℕ := Module.finrank ℚ K with h_step_51294
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨Y, h_step_47949⟩ : ∃ Y : (Fin r → R) → K, Y = fun f => ∏ j, x j (f j) := ⟨_, rfl⟩
  obtain ⟨W, h_step_33335⟩ : ∃ W : (Fin r → R) → K, W = fun f => D⁻¹ * Y f := ⟨_, rfl⟩
  have hsup : ∀ (v : AbsoluteValue K ℝ) j, 0 < ⨆ a, v (x j a) := fun v j => by
    obtain ⟨a, ha⟩ := aux_sym_8036 j
    exact i_sup_lt_lem_6 v (x j) a ha
  have hY : ∀ v : AbsoluteValue K ℝ, ∃ f, ∏ j, ⨆ a, v (x j a) ≤ v (Y f) := fun v => by
    rw [h_step_47949]; exact i_sup_prod_le_lem_3 v x aux_sym_8036
  have h_step_36684 : ∀ (v : AbsoluteValue K ℝ) f, v (Y f) ≤ ∏ j, ⨆ a, v (x j a) := fun v f => by
    rw [h_step_47949]; exact i_sup_prod_le_lem_2 v x f
  have h_step_51217 : ∀ v : AbsoluteValue K ℝ, ⨆ f, v (Y f) = ∏ j, ⨆ a, v (x j a) := by
    intro v
    obtain ⟨aux_sym_1305, aux_sym_706⟩ := hY v
    haveI : Nonempty (Fin r → R) := ⟨aux_sym_1305⟩
    exact le_antisymm (ciSup_le (h_step_36684 v)) (aux_sym_706.trans (le_ciSup (Finite.bddAbove_range (fun f => v (Y f))) aux_sym_1305))
  have h_step_6397 : ∀ v : AbsoluteValue K ℝ, 0 < ∏ j, ⨆ a, v (x j a) :=
    fun v => Finset.prod_pos fun j _ => hsup v j
  have h_step_32150 : Y ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := hY aux_sym_1489
    rw [congrFun h0 f] at hf
    have := h_step_6397 aux_sym_1489
    simp only [Pi.zero_apply, map_zero] at hf
    linarith
  have h_step_38058 : ∀ v : AbsoluteValue K ℝ, 0 < v D := fun v => v.pos aux_sym_6395
  have h_step_19053 : W ≠ 0 := by
    intro h0
    apply h_step_32150
    funext f
    have h1 := congrFun h0 f
    rw [h_step_33335] at h1
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1 ⊢
    exact h1.resolve_left aux_sym_6395
  have hWY : ∀ (v : AbsoluteValue K ℝ) f, v (W f) = v (Y f) / v D := by
    intro v f
    rw [h_step_33335]
    simp only [map_mul, map_inv₀]
    ring
  have hB : complexDef_631 (fun f => (Y f : ℂ)) ≤ ∑ j, complexDef_631 (fun a => (x j a : ℂ)) := by
    have aux_sym_5417 : ∀ v : AbsoluteValue K ℝ,
        ∑ o, (aux_sym_5380 r o : ℝ) * Real.log (⨆ k, v (aux_sym_3591 Y x o k)) ≤ 0 := by
      intro v
      rw [Fintype.sum_option]
      simp only [aux_sym_5380, aux_sym_3591, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
        Finset.sum_neg_distrib]
      change Real.log (⨆ f : Fin r → R, v (Y f)) + -∑ j, Real.log (⨆ a, v (x j a)) ≤ 0
      rw [h_step_51217 v, Real.log_prod (fun j _ => (hsup v j).ne')]
      linarith
    have h2 := h_step_8519.2 K (Option (Fin r)) (aux_sym_4419 r R) (aux_sym_3591 Y x) (aux_sym_5380 r) 0
      (fun o => by
        cases o with
        | none => exact h_step_32150
        | some j =>
          intro h
          obtain ⟨a, ha⟩ := aux_sym_8036 j
          exact ha (congrFun h a))
      aux_sym_5417 (fun v _ => aux_sym_5417 v)
    rw [Fintype.sum_option] at h2
    simp only [aux_sym_5380, aux_sym_3591, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at h2
    change complexDef_631 (fun f : Fin r → R => (Y f : ℂ)) + -∑ j, complexDef_631 (fun a => (x j a : ℂ)) ≤ 0 at h2
    linarith
  have h_step_31056 : complexDef_631 (fun f => (Y f : ℂ)) = Height.logHeight W / n := by
    refine ((h_step_8519.1 (Fin r → R) (fun f => (Y f : ℂ))).1 (Height.logHeight W / n)
      ⟨K, inferInstance, W, (D : ℂ), by exact_mod_cast aux_sym_6395, h_step_19053, fun f => ?_, ?_⟩).1
    · have e : D * W f = Y f := by rw [h_step_33335]; exact mul_inv_cancel_left₀ aux_sym_6395 _
      show ((Y f : K) : ℂ) = (D : ℂ) * ((W f : K) : ℂ)
      rw [← e]
      norm_cast
    · rw [div_mul_cancel₀]
      exact_mod_cast hn.ne'
  have h_step_6016 : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ f, v (W f) := by
    intro v
    obtain ⟨aux_sym_1305, aux_sym_706⟩ : ∃ f, W f ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h_step_19053 (funext hc)
    exact i_sup_lt_lem_6 v W aux_sym_1305 aux_sym_706
  have h_step_53224 : ∀ v : AbsoluteValue K ℝ,
      ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) ≤ Real.log (⨆ f, v (W f)) := by
    intro v
    obtain ⟨f, hf⟩ := hY v
    rw [← Real.log_prod (fun j _ => (hsup v j).ne'), ← Real.log_div (h_step_6397 v).ne' (h_step_38058 v).ne']
    apply Real.log_le_log (div_pos (h_step_6397 v) (h_step_38058 v))
    calc (∏ j, ⨆ a, v (x j a)) / v D ≤ v (Y f) / v D := div_le_div_of_nonneg_right hf (h_step_38058 v).le
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → 1 ≤ ⨆ f, v (W f) := by
    intro v aux_sym_6589
    obtain ⟨f, hf⟩ := hY v
    have h_step_19628 : v D ≤ ∏ j, ⨆ a, v (x j a) := by
      rw [hD]; exact det_prod_le_of_matrix_lem_7 v aux_sym_6589 A _ (fun j => (hsup v j).le) (fun i j => hA i j v)
    calc (1 : ℝ) ≤ v (Y f) / v D := by rw [le_div_iff₀ (h_step_38058 v), one_mul]; linarith
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have h_step_12701 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) ≤
      Height.logHeight W := by
    unfold Height.logHeight
    rw [Height.mulHeight_eq h_step_19053]
    have e : (Height.AdmissibleAbsValues.archAbsVal : Multiset (AbsoluteValue K ℝ)) =
      NumberField.multisetInfinitePlace K := rfl
    rw [e, number_field_place_lem]
    have hP : 0 < ∏ w : InfinitePlace K, (⨆ f, w.1 (W f)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (h_step_6016 _) _
    have hF : 1 ≤ ∏ᶠ v : (Height.AdmissibleAbsValues.nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ⨆ f, (v : AbsoluteValue K ℝ) (W f) :=
      prod_le_lem_26 _ fun v => hnon v (Height.AdmissibleAbsValues.isNonarchimedean _ v.2)
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (h_step_6016 _) _).ne')]
    have := Real.log_nonneg hF
    simp only [Real.log_pow]
    linarith
  obtain ⟨aux_sym_7260, hGf⟩ : ∃ aux_sym_7260 : AbsoluteValue K ℝ → ℝ,
      aux_sym_7260 = fun v => ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) := ⟨_, rfl⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_31584 : ∑ τ : K ≃ₐ[ℚ] K, aux_sym_7260 (InfinitePlace.mk (aux_sym_240 τ)).1 ≤ n * (r * η) := by
    rw [place_alg_hom_of_galois_lem]
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * aux_sym_7260 w.1
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (by rw [hGf]; exact h_step_53224 w.1) (Nat.cast_nonneg _)
      _ ≤ Height.logHeight W := h_step_12701
      _ = n * complexDef_631 (fun f => (Y f : ℂ)) := by rw [h_step_31056]; field_simp
      _ ≤ n * (r * η) := by
          refine mul_le_mul_of_nonneg_left (hB.trans ?_) (Nat.cast_nonneg _)
          calc ∑ j, complexDef_631 (fun a => (x j a : ℂ)) ≤ ∑ _j : Fin r, η := Finset.sum_le_sum fun j _ => hx j
            _ = r * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_step_12771 : Real.log ((r : ℝ) ^ r) = r * Real.log r := Real.log_pow _ _
  have h_step_54435 : (0 : ℝ) < (r : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp
    · exact pow_pos (by exact_mod_cast h) _
  have h_step_37180 : ∀ v : AbsoluteValue K ℝ, 0 ≤ aux_sym_7260 v + r * Real.log r := by
    intro v
    have h1 := det_prod_le_of_matrix_lem_9 v A (fun j => ⨆ a, v (x j a)) (fun i j => hA i j v)
    rw [← hD] at h1
    have h2 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have h3 : v D ≤ (r : ℝ) ^ r * ∏ j, ⨆ a, v (x j a) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (h_step_6397 v).le)
    have h4 := Real.log_le_log (h_step_38058 v) h3
    rw [Real.log_mul h_step_54435.ne' (h_step_6397 v).ne', h_step_12771, Real.log_prod (fun j _ => (hsup v j).ne')] at h4
    rw [hGf]
    linarith
  have hγ : ∀ e : G, γ e ≤ aux_sym_7260 (InfinitePlace.mk (aux_sym_240 (s e))).1 + r * Real.log r := by
    intro e
    have h1 := hσ e
    have hp : 0 < ∏ j, ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      have := h_step_6397 (InfinitePlace.mk (aux_sym_240 (s e))).1
      simpa only [place_complex_eq_of_alg_hom_lem] using this
    have h_step_13365 : 0 < ‖((s e D : K) : ℂ)‖ := by
      have := h_step_38058 (InfinitePlace.mk (aux_sym_240 (s e))).1
      simpa only [place_complex_eq_of_alg_hom_lem] using this
    have hsj : ∀ j, 0 < ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      intro j
      have := hsup (InfinitePlace.mk (aux_sym_240 (s e))).1 j
      simpa only [place_complex_eq_of_alg_hom_lem] using this
    have h4 := Real.log_le_log h_step_13365 h1
    rw [Real.log_mul (mul_pos h_step_54435 (Real.exp_pos _)).ne' hp.ne',
      Real.log_mul h_step_54435.ne' (Real.exp_pos _).ne', Real.log_exp, h_step_12771,
      Real.log_prod (fun j _ => (hsj j).ne')] at h4
    rw [hGf]
    simp only [place_complex_eq_of_alg_hom_lem]
    linarith
  set Q : (K ≃ₐ[ℚ] K) → ℝ := fun τ => aux_sym_7260 (InfinitePlace.mk (aux_sym_240 τ)).1 + r * Real.log r
    with hQ
  have h_step_17208 : ∀ τ, 0 ≤ Q τ := fun τ => h_step_37180 _
  have h_step_23817 : ∑ e, Q (s e) ≤ Nat.card s.ker * ∑ τ, Q τ := by
    rw [← sum_fiberwise (Finset.univ : Finset G) s (fun e => Q (s e)), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have : ∑ e ∈ (Finset.univ : Finset G) with s e = τ, Q (s e) =
        ((Finset.univ : Finset G).filter fun e => s e = τ).card * Q τ := by
      rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_lem_144 s τ) (h_step_17208 τ)
  have h_step_52935 : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) = n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have h_step_39897 : ∑ τ, Q τ ≤ n * (r * (η + Real.log r)) := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_52935]
    linarith [h_step_31584]
  have hGcard : Nat.card G = Nat.card s.ker * Nat.card s.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have h_step_40890 : ((Nat.card s.ker : ℝ) * n) ≤ d * Nat.card G := by
    have : Nat.card s.ker * n ≤ d * Nat.card G := by
      rw [hGcard]
      calc Nat.card s.ker * n ≤ Nat.card s.ker * (d * Nat.card s.range) := Nat.mul_le_mul_left _ aux_sym_8921
        _ = d * (Nat.card s.ker * Nat.card s.range) := by ring
    exact_mod_cast this
  have hr0 : 0 ≤ (r : ℝ) * (η + Real.log r) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη (Real.log_natCast_nonneg r))
  calc ∑ e, γ e ≤ ∑ e, Q (s e) := Finset.sum_le_sum fun e _ => hγ e
    _ ≤ Nat.card s.ker * ∑ τ, Q τ := h_step_23817
    _ ≤ Nat.card s.ker * (n * (r * (η + Real.log r))) :=
        mul_le_mul_of_nonneg_left h_step_39897 (Nat.cast_nonneg _)
    _ = (Nat.card s.ker * n) * (r * (η + Real.log r)) := by ring
    _ ≤ d * Nat.card G * (r * (η + Real.log r)) := mul_le_mul_of_nonneg_right h_step_40890 hr0

end aux_sym_2832.aux_sym_7888

end
